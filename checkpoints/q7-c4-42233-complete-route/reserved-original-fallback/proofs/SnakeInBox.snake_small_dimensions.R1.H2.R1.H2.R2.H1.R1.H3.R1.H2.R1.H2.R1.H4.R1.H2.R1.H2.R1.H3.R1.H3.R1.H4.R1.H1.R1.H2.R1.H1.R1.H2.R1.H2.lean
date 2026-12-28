import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2223612 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 138552693194836) (lf 548883) (lf 548883)) (lf 11879702699) (lf 1761367) (lf 8658067577)) (node (lf 401425) (lf 106115288703145) (lf 6241869909) (lf 3547567)) (node (lf 101715094446217) (lf 55531042021443) (lf 125909316706469) (lf 1187973)) (node (lf 125905424130211) (lf 15906480331) (lf 140753461969072) (lf 14630469649))) (node (node (node (lf 565253) (lf 15435907174) (lf 565253) (lf 565253)) (lf 12953460909) (lf 5973401685) (lf 3195139)) (node (lf 14161207443) (lf 1548349) (lf 139103053766813) (lf 3490135)) (node (lf 4093878293) (lf 1630279) (lf 1071983720075411622) (lf 868357)) (node (lf 15503532199) (lf 13893198023) (lf 1851602) (lf 125354526933016))) (node (node (lf 110512261243017) (lf 103915996881045) (lf 8120901657) (lf 3326221)) (node (lf 99516339658901) (lf 106115557138589) (lf 14967070927) (lf 3457383)) (node (lf 10805829787) (lf 8486466157489704943750) (lf 1941613) (lf 13422362631)) (node (lf 828759099802173576) (lf 5704933443) (lf 8120901689) (lf 109963242962996))) (node (node (lf 253969) (lf 66524279119913) (lf 1117012018828214424) (lf 3424553)) (node (lf 10671546515) (lf 1153027620096901280) (lf 6778806307) (lf 3506553)) (node (lf 1335331) (lf 58829979623499) (lf 61030076833871) (lf 16912449543)) (node (lf 11611234469) (lf 102762974726248130400632900) (lf 114852565098911132447113276) (lf 136352327729216)))) (node (node (node (node (lf 1597573) (lf 14362165334) (lf 1597573) (lf 1597573)) (lf 16040452267) (lf 103367511405016791359471638) (lf 17249050873)) (node (lf 1450129) (lf 136901614280873) (lf 68725718605909) (lf 3211601)) (node (lf 7969822186296669536392) (lf 112713432342723) (lf 125909249589412) (lf 12885991488)) (node (lf 125905692598437) (lf 14832738501) (lf 958547) (lf 15435874321))) (node (node (node (lf 1613957) (lf 16912449642) (lf 1613957) (lf 1613957)) (lf 3557187603) (lf 8120901719) (lf 3482023)) (node (lf 46732801122323) (lf 68723839311917) (lf 995415378645057692) (lf 3440987)) (node (lf 10537361557) (lf 113812943986883) (lf 8121016393) (lf 16912449541)) (node (lf 15503581351) (lf 16040845519) (lf 8121131061) (lf 138548666662936))) (node (node (lf 368657) (lf 101167217803412) (lf 119311441764505) (lf 3195157)) (node (lf 6641530511650192507012) (lf 139100905971885) (lf 1004422578034032798) (lf 3342701)) (node (lf 14966579355) (lf 114912455614661) (lf 68726792429645) (lf 14362001415)) (node (lf 1342097980676988962) (lf 5839151123) (lf 17181909176) (lf 125356405981236))) (node (node (lf 1302673) (lf 66524816023577) (lf 104576584825608357357961242) (lf 3309873)) (node (lf 1253401) (lf 4765294659) (lf 7181459491) (lf 3375485)) (node (lf 15235063971) (lf 120410282221763) (lf 1958095) (lf 11274616849)) (node (lf 12685025453) (lf 102762974726248130400518164) (lf 140754468831452) (lf 119860189937736)))) (node (node (node (node (lf 1335443) (lf 126458467762266) (lf 1335443) (lf 1335443)) (lf 35737416622121) (lf 122609976631447) (lf 17249018049)) (node (lf 1812111379) (lf 136902151184537) (lf 6241820701) (lf 3424597)) (node (lf 1270031589472165906) (lf 125908377182403) (lf 108203214782563297027211302) (lf 14362001413)) (node (lf 8412490009117514285188) (lf 5436465227) (lf 974899) (lf 16643981329))) (node (node (lf 581639) (lf 33538661834773) (lf 66526426882073) (lf 3178761)) (node (lf 46732801187861) (lf 12953559221) (lf 1826911) (lf 3408225)) (node (lf 12684894365) (lf 127007486189767) (lf 8120999977) (lf 10200743943)) (node (lf 3288670217) (lf 12396576851988690042896) (lf 7852564565) (lf 117659019165736))) (node (node (lf 1417361) (lf 12349390998) (lf 136903762026697) (lf 3375385)) (node (lf 47830433718291) (lf 1581121) (lf 12987084340327049003088) (lf 3391859)) (node (lf 4362346525) (lf 119311039013061) (lf 15906676941) (lf 15301640199)) (node (lf 95669055742114) (lf 14295916691) (lf 8389615723) (lf 138550545711156))) (node (node (lf 1695879) (lf 12416622745) (lf 122610245066907) (lf 3522869)) (node (lf 84628054252200188107194376) (lf 13624729795) (lf 15504007363) (lf 3473789)) (node (lf 1017906985415508131) (lf 5436448843) (lf 17248936173) (lf 12885426193)) (node (lf 15906349229) (lf 117112149942421) (lf 139104060407996) (lf 136352864600136)))) (node (node (node (node (lf 1089541) (lf 126459138850916) (lf 1089541) (lf 1089541)) (lf 106114751783081) (lf 972895731106496662) (lf 17249050817)) (node (lf 10134659219) (lf 1540250) (lf 121510733455565) (lf 3359063)) (node (lf 14698143899) (lf 125908377247941) (lf 130857387704518) (lf 15301640197)) (node (lf 11342766243) (lf 7449862223) (lf 811059) (lf 109961363914776))) (node (node (lf 1630343) (lf 93091568007182266614972436) (lf 66526426865737) (lf 3195149)) (node (lf 99516071190675) (lf 16980091061) (lf 6376054863) (lf 3539297)) (node (lf 14832607389) (lf 127008023044291) (lf 109412288176133265261609034) (lf 12080021511)) (node (lf 101716705222823) (lf 941365585509941392) (lf 8121147479) (lf 11275157544))) (node (node (lf 1417373) (lf 35737953542185) (lf 1117012018962530504) (lf 3522841)) (node (lf 118207768879251) (lf 106115557171377) (lf 12987084339227268874272) (lf 3408249)) (node (lf 106113677893785) (lf 972888033719779464) (lf 139104127590605) (lf 868359)) (node (lf 4094009381) (lf 14698569923) (lf 68726792364093) (lf 119859653066816))) (node (node (lf 927837191354318982) (lf 16711688377) (lf 999920078253801626) (lf 3408193)) (node (lf 119307280507029) (lf 8338874188302428700867) (lf 59930162520133) (lf 1089543)) (node (lf 55528894308389) (lf 6241755205) (lf 140753462198480) (lf 14227767313)) (node (lf 7449485359) (lf 990910679573217428) (lf 2097374) (lf 125358553464916))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 119861129461846) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11879702695) (lf 103367511432038939215151174) (lf 70926889590849)) (node (lf 663569) (lf 106115288703129) (lf 6241869901) (lf 3342661)) (node (lf 119309428007061) (lf 55531042054213) (lf 130307497435301) (lf 10201636888)) (node (lf 125905692565667) (lf 14027432133) (lf 140753327751344) (lf 14630920282))) (node (node (node (lf 1122437) (lf 136354877866086) (lf 1122437) (lf 1122437)) (lf 12953460905) (lf 48934106603593) (lf 3219847)) (node (lf 14161240211) (lf 35738221977645) (lf 139103053717709) (lf 3539287)) (node (lf 6241361941) (lf 56630687899719) (lf 8121016421) (lf 1089642)) (node (lf 11745419427) (lf 14966972619) (lf 8389599349) (lf 126454038577176))) (node (node (lf 6198790635083801870468) (lf 846777897163456660) (lf 66526426767385) (lf 3162383)) (node (lf 117108525703317) (lf 139101174472885) (lf 14967070879) (lf 3359083)) (node (lf 10805829783) (lf 1646665) (lf 68726792478821) (lf 13422878792)) (node (lf 828759099802157192) (lf 5704933395) (lf 113643749955258445950812216) (lf 116560312827956))) (node (node (lf 385041) (lf 66524279119897) (lf 1794139) (lf 3457321)) (node (lf 14429642899) (lf 1153027620096835744) (lf 7181492323) (lf 3539321)) (node (lf 87650737709102135901454371) (lf 58829979639883) (lf 1958119) (lf 16912539772)) (node (lf 12684992683) (lf 102762089264516544363790356) (lf 114852675792886373586534460) (lf 138551351017536)))) (node (node (node (node (lf 1204359) (lf 136353804124246) (lf 1204359) (lf 1204359)) (lf 16040452263) (lf 103367511432038389123694614) (lf 2105597)) (node (lf 1712273) (lf 136901614280857) (lf 68725718605853) (lf 3342673)) (node (lf 7969822190145161576584) (lf 117111478853827) (lf 1062975421309026468) (lf 13422862408)) (node (lf 125906229469349) (lf 15906480325) (lf 958515) (lf 15436226662))) (node (node (node (lf 73735) (lf 138555109113976) (lf 73735) (lf 73735)) (lf 1482805) (lf 5973401625) (lf 3514795)) (node (lf 29139004497941) (lf 68723839311901) (lf 1135028616763703452) (lf 3490139)) (node (lf 12684861595) (lf 118210990497987) (lf 8121016361) (lf 16912523388)) (node (lf 8486285992611741450374) (lf 1712209) (lf 8389566565) (lf 98967321215016))) (node (node (lf 630801) (lf 103366241058964) (lf 136903762043081) (lf 3227925)) (node (lf 7822122132367603810436) (lf 139100905971869) (lf 6376104025) (lf 3285391)) (node (lf 14966579351) (lf 119310502125765) (lf 68726792429613) (lf 14362402902)) (node (lf 11745468587) (lf 14430150867) (lf 140754200232120) (lf 126455917625396))) (node (node (lf 1433745) (lf 66524279021593) (lf 104576584816600607743361050) (lf 3391797)) (node (lf 84628054252200188107210772) (lf 13356277955) (lf 15504023779) (lf 3391869)) (node (lf 11476983971) (lf 120410416439491) (lf 1958063) (lf 11275477032)) (node (lf 15906250925) (lf 121510599237843) (lf 140754468831420) (lf 125357748158536)))) (node (node (node (node (lf 1597587) (lf 14630600794) (lf 1597587) (lf 1597587)) (lf 35737416605737) (lf 122609976533143) (lf 2105537)) (node (lf 3422724115) (lf 136901614182553) (lf 8389369933) (lf 3473749)) (node (lf 10671595675) (lf 117111747322053) (lf 131407143526599) (lf 14362386518)) (node (lf 8412526040113556504708) (lf 5436465223) (lf 1007715) (lf 16644186232))) (node (node (lf 1122439) (lf 93089501971846011145191444) (lf 5973385289) (lf 3211529)) (node (lf 83417800140907063963435012) (lf 16980123837) (lf 6376087639) (lf 3440993)) (node (lf 14832378013) (lf 127008023060679) (lf 6778593321) (lf 10201653272)) (node (lf 89462576903014139050622984) (lf 114912858317001) (lf 7852564533) (lf 119858042454056))) (node (node (lf 1679505) (lf 12349390998) (lf 119311307448473) (lf 3408153)) (node (lf 47830836387863) (lf 96718788228421268288241696) (lf 12987084340327049003040) (lf 3424627)) (node (lf 4362346521) (lf 972891882211819716) (lf 15906676909) (lf 15301927012)) (node (lf 3288703019) (lf 14698602707) (lf 8389615707) (lf 109964048269376))) (node (node (lf 1433759) (lf 16711622837) (lf 122610245001371) (lf 3277117)) (node (lf 88520954929301) (lf 14161600707) (lf 15504007331) (lf 3506557)) (node (lf 1351717) (lf 6241755211) (lf 16040730801) (lf 12886089792)) (node (lf 1433647) (lf 121510599237781) (lf 17248936159) (lf 138551887888456)))) (node (node (node (node (lf 73733) (lf 15301689444) (lf 73733) (lf 73733)) (lf 11879702697) (lf 999917878962077846) (lf 17249018049)) (node (lf 10403094675) (lf 12617859226) (lf 139103053766869) (lf 3408215)) (node (lf 14698111123) (lf 7822338331541218279556) (lf 130857387704486) (lf 15301910628)) (node (lf 127004935774371) (lf 14027448519) (lf 679987) (lf 116558433779736))) (node (node (lf 1122313) (lf 93091568025198314593222676) (lf 66526426865689) (lf 3244301)) (node (lf 117108257235091) (lf 16980091053) (lf 6376054815) (lf 3391845)) (node (lf 1302559) (lf 127008023109831) (lf 109412288176133265261609002) (lf 12080701492)) (node (lf 6789194545579406164104) (lf 1728595) (lf 7986798679) (lf 136350717116456))) (node (node (lf 1679517) (lf 35737953542169) (lf 977398781112287384) (lf 3244315)) (node (lf 10671562903) (lf 141300197728441) (lf 1859683) (lf 3424633)) (node (lf 725166411895472272) (lf 972891882211819656) (lf 139104127590573) (lf 1106026)) (node (lf 7315234853) (lf 14698569875) (lf 114852675792889672658419804) (lf 125357211287616))) (node (node (lf 1187857) (lf 12416524441) (lf 990912328639266970) (lf 3440961)) (node (lf 119307817394327) (lf 1613893) (lf 107598678076771388835266596) (lf 1106053)) (node (lf 55528894341157) (lf 7315497029) (lf 140753462198448) (lf 14228267092)) (node (lf 4228243499) (lf 972894631594852500) (lf 17181819102) (lf 126458065109076))))) (node (node (node (node (node (lf 1204357) (lf 125358687682646) (lf 1204357) (lf 1204357)) (lf 16040468655) (lf 103366625961301253300994070) (lf 8658067521)) (node (lf 1187977) (lf 136902151184565) (lf 8389369947) (lf 3162443)) (node (lf 6789122479188201341064) (lf 55531042086981) (lf 129757741859012) (lf 11275378728)) (node (lf 125906229436579) (lf 14832771277) (lf 974965) (lf 15301640209))) (node (node (node (lf 1220741) (lf 138553901154406) (lf 1220741) (lf 1220741)) (lf 7084346957107568115856) (lf 66526426882133) (lf 3416479)) (node (lf 945840594210685075) (lf 35738221977629) (lf 139103053717661) (lf 3359067)) (node (lf 6241624093) (lf 56630687883331) (lf 6913040457) (lf 16643981317)) (node (lf 127005338427555) (lf 14966972615) (lf 8121131109) (lf 10201415704))) (node (node (lf 7379382255801213173892) (lf 103366442524836) (lf 119311441764553) (lf 3211535)) (node (lf 117110136316053) (lf 139101174472877) (lf 14967038159) (lf 3391851)) (node (lf 14966595743) (lf 44535120453701) (lf 68726792478797) (lf 14227767303)) (node (lf 1400875) (lf 6107619411) (lf 141303956054201) (lf 117659824472116))) (node (node (lf 647185) (lf 35737953443865) (lf 52233044189259) (lf 3162411)) (node (lf 14429708439) (lf 1153027619828400288) (lf 6913024035) (lf 3187075)) (node (lf 11208532131) (lf 58829979607107) (lf 16040911055) (lf 10200743953)) (node (lf 15906218155) (lf 102762974726248130400632852) (lf 141304224522429) (lf 116561655005256)))) (node (node (node (node (lf 1335431) (lf 138552827412566) (lf 1335431) (lf 1335431)) (lf 1071953480082866342) (lf 122610110881991) (lf 17249050817)) (node (lf 1204243) (lf 106115288604825) (lf 6241820749) (lf 3375445)) (node (lf 7969822190145161560200) (lf 125907571876035) (lf 129757741613220) (lf 14227767301)) (node (lf 125906229502117) (lf 15906611405) (lf 1007735) (lf 868369))) (node (node (lf 188423) (lf 33538930286643) (lf 66526426882121) (lf 3547567)) (node (lf 46731190542357) (lf 68723570810909) (lf 1135028616763637916) (lf 3318163)) (node (lf 14832345243) (lf 127007083520195) (lf 6912811049) (lf 1187847)) (node (lf 1384489) (lf 5436465225) (lf 8389566549) (lf 105564391079976))) (node (node (lf 9887797121271134814212) (lf 1507494) (lf 119311441666201) (lf 3277077)) (node (lf 7822230220957683957892) (lf 9298023808193998979228) (lf 6376103969) (lf 3482023)) (node (lf 4362346527) (lf 110514274869385) (lf 13429720636300764741676) (lf 14630469639)) (node (lf 11611234467) (lf 14698586323) (lf 16711876792) (lf 12080463924))) (node (node (lf 1695889) (lf 12953526453) (lf 122610379350227) (lf 3424565)) (node (lf 84628054252196339615170568) (lf 13624713411) (lf 15369789635) (lf 3416479)) (node (lf 15235080355) (lf 113263389532354) (lf 16040911055) (lf 12080021521)) (node (lf 12684992677) (lf 119311307530437) (lf 140754468700348) (lf 126457259802696)))) (node (node (node (node (lf 1597603) (lf 136354072559706) (lf 1597603) (lf 1597603)) (lf 11215841098488869093392) (lf 999917878962176198) (lf 17249050873)) (node (lf 3422740499) (lf 9150449853405299277976) (lf 8389369885) (lf 3490133)) (node (lf 14698127515) (lf 125907840344261) (lf 131407143526567) (lf 14630469637)) (node (lf 1368103) (lf 6376005711) (lf 1007699) (lf 16912449553))) (node (node (lf 1237127) (lf 93091568025198314593337380) (lf 8120901717) (lf 3326217)) (node (lf 83418980732527781374738436) (lf 12685058221) (lf 6376087631) (lf 3490145)) (node (lf 12684861589) (lf 118211393151171) (lf 8120770601) (lf 11274616839)) (node (lf 97318121824421) (lf 14027448521) (lf 7852433461) (lf 125355600674856))) (node (node (lf 1286277) (lf 1360022) (lf 136903762026649) (lf 3424537)) (node (lf 10256524826167014998022) (lf 96718788228421268019740704) (lf 12987084340327048937504) (lf 3252619)) (node (lf 106113677910173) (lf 7969930299079227113608) (lf 16980484301) (lf 15435874311)) (node (lf 3288703013) (lf 14430134467) (lf 8255266907) (lf 116561118134336))) (node (node (lf 1695903) (lf 12953526441) (lf 999920078253867210) (lf 3309887)) (node (lf 84122774184073) (lf 15235342531) (lf 1035953273856082082) (lf 3539325)) (node (lf 29139809902627) (lf 5436448837) (lf 17248919729) (lf 13422362641)) (node (lf 3288719403) (lf 121510330671253) (lf 17181819102) (lf 117661971955796)))) (node (node (node (node (lf 172037) (lf 136354743648356) (lf 172037) (lf 172037)) (lf 12953460911) (lf 999917328870719638) (lf 3162371)) (node (lf 14161191059) (lf 12617859226) (lf 121510733455517) (lf 3424599)) (node (lf 981871590655615122) (lf 8412634141899923931268) (lf 127008761233574) (lf 15435874309)) (node (lf 11745435815) (lf 14966989007) (lf 111830139851395718072385586) (lf 117657945423896))) (node (node (lf 40134926082057) (lf 103916265447589) (lf 8120901705) (lf 3260685)) (node (lf 99516339626131) (lf 16980091037) (lf 52232909938719) (lf 3457381)) (node (lf 2214846487) (lf 7896134315035445444742) (lf 109411845445267746617638954) (lf 12885426183)) (node (lf 792726454291169416) (lf 5839167571) (lf 2039929) (lf 138549740404776))) (node (node (lf 1679533) (lf 66524816023605) (lf 1117012018962530456) (lf 3359011)) (node (lf 118208171548823) (lf 869298094524989600) (lf 7181475939) (lf 3449251)) (node (lf 864779649745649808) (lf 972891882211803272) (lf 1135037413527748780) (lf 16643981319)) (node (lf 7315365933) (lf 8043744303020015894674) (lf 114852675792889672658419772) (lf 126456722931776))) (node (node (lf 139273) (lf 16711622825) (lf 999919527894007962) (lf 3506497)) (node (lf 101715094462601) (lf 46734143692867) (lf 130307497681093) (lf 1187845)) (node (lf 88253503491431971867082756) (lf 13758980293) (lf 130857723101360) (lf 14362001425)) (node (lf 4228243495) (lf 990909030104334484) (lf 1949918) (lf 14227947604))))) (node (node (node (node (node (lf 1335429) (lf 126458199326806) (lf 1335429) (lf 1335429)) (lf 11745452199) (lf 103367511432038939215151126) (lf 8658034753)) (node (lf 1319057) (lf 101716973658265) (lf 6241869853) (lf 3178833)) (node (lf 7969714099905612644488) (lf 97926681079912863791333380) (lf 129757741858980) (lf 12080685108)) (node (lf 99517413531813) (lf 15906513101) (lf 1007733) (lf 15302008932))) (node (node (node (lf 1351813) (lf 16643981418) (lf 1351813) (lf 1351813)) (lf 3557187619) (lf 5973401673) (lf 3449251)) (node (lf 1220629) (lf 68723839311925) (lf 1135028616763703500) (lf 3391835)) (node (lf 10805813403) (lf 56630687948871) (lf 6913040425) (lf 16644087928)) (node (lf 15503515811) (lf 16040714439) (lf 8121131093) (lf 136349643374616))) (node (node (lf 237585) (lf 103366442524820) (lf 136903762043093) (lf 3293455)) (node (lf 117110136348821) (lf 139101174472861) (lf 14967038111) (lf 3457387)) (node (lf 10671579287) (lf 48933166964805) (lf 68726792478765) (lf 14228185172)) (node (lf 25841543503907) (lf 5839151171) (lf 17181909208) (lf 119858847760436))) (node (node (lf 9961593105864873607174) (lf 66524816023593) (lf 104576584825608357357961290) (lf 3211569)) (node (lf 7895918115861830975622) (lf 9445602263833815416992) (lf 7181459523) (lf 3219847)) (node (lf 11476967587) (lf 12175256455500821782594) (lf 16040911023) (lf 10201735192)) (node (lf 11879686309) (lf 102762974708232082422267924) (lf 139104127525053) (lf 117661166649416)))) (node (node (node (node (lf 1597575) (lf 125358956118106) (lf 1597575) (lf 1597575)) (lf 1450033) (lf 122610110881943) (lf 2105593)) (node (lf 1543675923) (lf 136902151184553) (lf 8389369941) (lf 3391829)) (node (lf 1269787) (lf 125907840311491) (lf 1892455) (lf 14228168788)) (node (lf 6641602578041397330052) (lf 8707854109071898132676) (lf 974931) (lf 1187946))) (node (node (lf 319495) (lf 31339638579221) (lf 48934106505241) (lf 3383707)) (node (lf 46732801155093) (lf 11658630518499183001628) (lf 1135028616360984732) (lf 3375457)) (node (lf 10805813397) (lf 118211393167559) (lf 8121000009) (lf 1187975)) (node (lf 3288670245) (lf 5436448841) (lf 8389566517) (lf 109962437656616))) (node (node (lf 1286289) (lf 1507478) (lf 136903762043033) (lf 3162391)) (node (lf 1237015) (lf 174826577051678) (lf 6376071201) (lf 3359091)) (node (lf 35736342732825) (lf 119311039013063) (lf 16980484325) (lf 14630838362)) (node (lf 11745452195) (lf 14295916739) (lf 140754200232120) (lf 136351522422836))) (node (node (lf 1433735) (lf 12416622761) (lf 122610379350171) (lf 3506485)) (node (lf 84628054252200188107210760) (lf 15235326147) (lf 15369789603) (lf 3441021)) (node (lf 15235113123) (lf 119860593524939) (lf 16040911023) (lf 12080783412)) (node (lf 15906218149) (lf 121510330785989) (lf 1153060608667254972) (lf 13422641224)))) (node (node (node (node (lf 873787397950718084) (lf 138553095848026) (lf 873787397950718084) (lf 873787397950718084)) (lf 11879702701) (lf 999917878962176150) (lf 141304224751809)) (node (lf 3422773267) (lf 1540266) (lf 68725718556749) (lf 3539285)) (node (lf 10671579283) (lf 125908377215173) (lf 131407143297191) (lf 14630821978)) (node (lf 56628003266595) (lf 6375989323) (lf 1007667) (lf 16912621692))) (node (node (lf 1368199) (lf 93091568025198314593337364) (lf 5973385241) (lf 3178765)) (node (lf 83418980840616371454885892) (lf 12685058205) (lf 6376087583) (lf 3514795)) (node (lf 14832345237) (lf 127007486173379) (lf 59930565173323) (lf 11275395112)) (node (lf 101716168335525) (lf 14027432137) (lf 8121147495) (lf 126455112319016))) (node (node (lf 1679493) (lf 1515577) (lf 136903761928345) (lf 3490073)) (node (lf 10268893331) (lf 96718788228420168508112928) (lf 12987084340326780502048) (lf 3375481)) (node (lf 106113677910169) (lf 936859236700815496) (lf 16980484269) (lf 15436144742)) (node (lf 7315267629) (lf 14430134419) (lf 2072701) (lf 117660629778496))) (node (node (lf 1695919) (lf 12953526425) (lf 999920078253867162) (lf 3350935)) (node (lf 101715094462613) (lf 14161633475) (lf 1876069) (lf 3383707)) (node (lf 29140078370853) (lf 6241787981) (lf 15906513073) (lf 13422960712)) (node (lf 4228259887) (lf 990910679573217476) (lf 2097390) (lf 119860995244116)))) (node (node (node (node (lf 303109) (lf 138553766936676) (lf 303109) (lf 303109)) (lf 106114751766697) (lf 1777753) (lf 3187075)) (node (lf 10403111059) (lf 1392794) (lf 139103053766861) (lf 3473751)) (node (lf 4093911069) (lf 8412670172895966150788) (lf 130857387475110) (lf 15436128358)) (node (lf 127005338443943) (lf 16040730831) (lf 1859795) (lf 119856968712216))) (node (node (lf 79791760605864921497911300) (lf 103916265447573) (lf 5973286937) (lf 3293453)) (node (lf 117110136283283) (lf 106115557138605) (lf 14967070935) (lf 3424615)) (node (lf 6375858207) (lf 8486430125394151096454) (lf 109412288176133265261412394) (lf 12886007872)) (node (lf 828755251310133384) (lf 6107603027) (lf 8121147481) (lf 105565196386356))) (node (node (lf 918828892453732484) (lf 31339638497305) (lf 1117012018962432152) (lf 3227941)) (node (lf 14429659287) (lf 1153027620096901296) (lf 6778806339) (lf 3473785)) (node (lf 864779649745617040) (lf 1663051) (lf 1957999) (lf 16644104312)) (node (lf 11879686315) (lf 1744981) (lf 114852675792889672658288700) (lf 12885770304))) (node (node (lf 270353) (lf 16711622809) (lf 1810525) (lf 3522881)) (node (lf 119309428007063) (lf 46734412128323) (lf 130307497681061) (lf 1089553)) (node (lf 99517145063587) (lf 14832738507) (lf 1153052362329948336) (lf 14362484822)) (node (lf 7449600047) (lf 990910679573102740) (lf 2105473) (lf 136353669906516))))))
set_option maxRecDepth 524288 in
private def p2223612 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13ac48d44598b4211643c98609109613ac426c9310f0d212e3bd877f08420ef4036872f0e021e2c2dd884b09da13bc1a08017109a1ddc22d832308061a64317868d1282029c06b80a4909b022c044808506ae13f42c1484b8f161dec3bf84210d1f1e1c425868f0eed212e2dd83bd06460c0c201884b07c11a3e04580850c3e0bd417783568c3f022c042806d0e5e014c3808341063e0d5a22cc7730ef61dfc2108089010a16f430384590c3e22d444b876f04ae099c3b581c30382062c0d0884c8c3f16e421083bd0116021436b86d90c5e189434c868f08060f84190861e90b31cbc38084f110b1257627585a092b316042c185630a9e21363c585230f0d1b6e4ae877b0efe25643c9884d096211fc029804f095e1b6c3b9808b0112021c2c185e705c51b6e21285b90b4e021c04286070db525763bd877f12b21e4c21285b90b4e2134258847f010e0214029804f0bfe12bc30687730db7189c3b3810b020e095c05385c311b22502313c26902a6170c26986270db52566029804f095e22ae30485c6909b1dfc3bd84b108fe014c02780cf095e108442687930c1222ac2e5876f12b2095c2da8767015e09e44a087730d1e054c312865301d521363bf8421019e0ef40458087010a169c2dc884d080e029c34c895f0c5e1dbc34686d7015e0f8445a876705f61dcc086828d12b925660438085009e1c0406b827f019a0432455c95912be22ac3c9495f819e1dfc1de85a70b72109420386990c5e1a341f082fb12be25843bb83030f0e09240c585350ed52586045808506b9257e045808504de25763b5853512b70d743bb4959819e1dfc05388ab0f261094426c3bd0b4e16e44264957919e1b5a4aac1d1053d11b62368053009e12a24a9c3bd07c12546258894f8c1e17e24a6c78b10f70224042827d10f524c627b860f123617243c585271261252e3b9894984f224b24a3c2790ee52516307858292870a242e44941877a0f9249fc1a70a4124f60d3851c91f3022c042853311f124ee1b6847c9273182c2f549378c1617a248fc91f0f2524d630a85828cff13d42d0462d8c5a19fa499c15301d524c613e876a925f022404281c2925b0224043861105c924ae1398244923f13dc291891e9253148c3c542e784da0b9a493c5a50ba2249a1e3c3c70c39249e3018922924b09c412449238a861772490c2b90495247e48d878a8c431b9c310491d86660d5a31cc63900cd246e045808900a601442b1890d03b315742be41d583b2075416b4919856617aa48bc49b0991245625f85fc92270a240e149118c0e1dca487c55f0bed243604580890c16214231bc6370099242e044808704ae0b72484c1a111d9241e1de8905815e0f92481c5630af9187e17d83568c3b187c30e49018646100a47fc6e10c560f9247ec2e50ee523ee15386030bbd23e61ab87768d0b1b9434248f7879a11da47ac61911e60b1c2aa888691e717b42f584a5115123c613a887b83420702163c2c710f50e1e1c383830a0923be2b381a50a3523b613a824c91c30cec47048eb80a2014c045855d0b0523a601380290e1614b4299871f0e361ebe27585088c8b19143f685330f6d191629285270f5d1286250864491cf0cc428c48e5819e21fa45ac5a904ba22d2471c19904a123862b2851891bf150428248dd834e094246dc7210a861c6246cc8750db1235e0f6805e91ab09fc2e548d385161722468c0cf049d1a7636e869c919f1bdc34c489b8502226a466c6070b85232e158824491931a3c37686b0918f0a8417048c5856617b2461c15301e12306175833e917f09cc2e648bd82360a7a45dc55100bd22e616185ec8cc31b7433048b7862e1412454c555115122d63038896907b20f433648b3907a1a42458c1a10a3522be13985c8915b043c44f46278c4e1aca455c2730b9519ae376866a8d771bb435d48a98aae017a453c6e10caf1adc32b48a5862e1422451c6270db50fa636d86dd0cf50f8e1f1858907d122862d185c2913f0a8414c489d8b52170a44dc22305c9226615c8298912f16e42e142418482142a44ac021003a0ef41f3466384e6093a314c6290cc5224e2ad805e91230a3c2e4488f84ea094a446c5630bed222e0d08254911309d41274887894617a2442c6ed0dd5220e31286eb0bbd220622385cc90ff09b412746718c5a19c243ec5630be921ee162805e8d2b09bc128462b8c561a5243cc23910ef1a5435b866e90eb1bb4347487385121732438c18b0489162e25f841c847709e42e442338466162c11d486f8ac6147a436c2790b9521ae199886090d30c5c1ae486788a2171a142c28510cb186c2e4486386661472430c3cb088a1062428c5630b0107d6428866a839307d40e4485f8a12141c1c5855300bd21762b783a700f11b0e37486f70d85216e30785f490b313cc00b4857839e0a7a42ac4ef0b41214e2b4860b0be9214637686d88d831b3436048419082000a427c11b08ed1af631486bc909b101c1f2884b8d3218bc3464645893e017a31cc6450c47013431186388c3b187400148498c861b94343484785620a62422c5a90469210e15385dc9083019c31086e70c8920fe3228066907b189c377483b84f6042a0cdc19b0a3920e606f8418906f068428e4835818a0fea419c0c5049120c6214843d0fcd20be2148804905b20b421a84290fe920b63ff84211015) (ReplayFast.packedGroup 6 0x1b9c32446658dca1992327c6e50c9d167636e859c8d4b1bb436846a18dda1a9a320c6f70c81058e37b81628d031bdc35246598d02196232ec6b70d55191e35b86a08b3b1b4c2ce46418d9e16720b1c65d02c5019e3238066809b1904026463b8c76013231ec63d009923c61ed88f08c4f181c31342ad8b5e0ab247dc5af11f523be2d58922916b09dc4e1485d8c1624a21d8c4f311dd0c1e21488b4842b00e442e417d8102085205ac01d016902de00e80b6803f007c0be40d5805a0352010c021060d00fe04183b08037006c01f40b3803a02ca48cc617123123062278970877300e4460434180720d0219ec03906790cfe01c833e844b022c1dc40c9804a0322065c0250195033601280cc83a70224112415f810e057a021c0330085011601980448393074c0e4415b810e056a073c03501cd0c6e014831a82bb021c0ae41ab806e06aa18fc029063d0c76014831c8327009c0c94191804e06420c7c027031d049e0438126935b0df44d644af827212bc4f7c05d05991b3619d8520873f15ec1cf85828d8f1b3436346eb8dd6170a4f6c041021919b636e866c8d8b1bb436249eb862a1432375c6eb0db127a60a482988c87190c03349e783ca0742156c495055a177a31fc04d0d5a18fa4f2c4850fed1886442869a8007188400145cf88ae173a4f1c16b052d278627788ea93bf174c24285da8dd71bb437585dc93bb078414b4849876205064248066824f0504093815a914f229c07747e58a521f924edc3c50fed232e13a818b1195276618a850493af0ac416e48bb8aa622ea4eac1a10499274e0d3825493a31bbc35984950bbe047c269493d89e624f22cbc20903a107d62c685970b8607d442249cf894a128c02f49cd8972135c1c9840293970b6c12649c98c1e171a4e3c42112a527161248245026a032a4e1c0db049d270630289888da31b442ce49b38c1e22324d8c27d0b91214e429860f136626c44dfc56b0bed214e2628852937b086c2b585809377009401483fa9373112c2e349b78b6a16cc3fc49b58796111c1fc49b38c1e26d42e3844b13661dda4dac60f0bed26ce2b185690ad626c449a878b0a4a1e1a4d8c9b1006a00dc12a49b180f226be26385f888f31d7c03c42f788ee11e417b836c8c871b9432149ad85da0db24d5c025026a22a24d4c02500520ff24d2c3211349269e14682e4934b033c20449a38f1e26862e885430bb523f6045808506420c8c47e486988a221a2348c6dd0d21267e15c82468cab1b7432a499d8c0a252a4cdc6110b9525ae035805112d526663c785430f0d265e30585f8932b13b42d049938ac617f24c8c3d30b41263e04f829890fb182c43e498d81160214397806d06b60d741858340931714a4434877693130a9c2d785de930f062c3b7486981160214434498591b20f824c0c3cb0b4124d62a7808b011224d24bfc4eb12f3062c2844959802200541ee493b819e0412456c5df115a11a2494c08b0112256244ec2631139245e30685f888b3116431285f88d6b1adc35a48fd86aa1dda312c62500a6013c30584ad095e0f3414b806b00a207440b785a08d871b0c29d46258bca014402786250c260b32478c013023624ea312c04f00a6179425784ad079a1e5c15085ff08b211fc2fe85a10c1e1e4c2d185630f161e3c2db85d10bbe1bac31286d911e2095c1388979114123c63c58089010a01ac397824d02da06ac29181c303161e1a475c1d1052d220e4bf84d2906725243c946998ed618be478878a88b312c448b87971106183c3c985a30c261dcc23f88fd12521dfc2dc86270ece01a403684c908de11642f9862f00a2013c13889808c5f1e5c2d187730efe16e431387670852014402788330dae1b6431786250d321bac4758981859a0a62475c0c5049e091c06782a1080e16542ef48338f2e168c3bf8429011602240298051112e22d42be82670ede1dac419818b0ab9220e47e891712521dfc22c847f11061dcc4758793011602242e385c90b02114413e85630eee1dac296878a91d71e5c04580890b4617dc2b1878b0f1e17442c188eb0a82176c37586250db226044c1c5290eed26060458085062e0d7420f8453112e09a43b3497f919e1aba4bec5d10f1d220e3cb8089010e0b94171825704f209dc15087930ece168c21888970f1e1b642e8888291fb245c3cb88fd128f18043c948fd8bfe245c3cb8089010e251c30288fc928f245c4a38796922f24a422c806d00d2245a4a3c605128d25ee04580850a620d7418b878692f311043b3497781160214297895a92eb134c2ef8973910a1ac24b8c087010a037c13f810a8cc319843594929809e014c25f84ad0116022430589290b05189e22086269253013c02984bf095a153c3c389710f2624344944971809e014c25f84ad0c1625b422c496f8c16022c044858292db111c2e3496b82de074222cc053009e116425f84a892d3022c04486150b01259e22585cc92cb10dc0a984d2923702bc11c46bf8dba1afa36dc0df02151a3e2d3843b04d2170a22cc053009e12bc3bd84590b4e16d43c9876f08db1824457445988da1684034806d099211bc36d84b108fe0224043872f0e021164306891b0d1e13b4277801712ca1174172810301fe02924b2c27912c718344b0c089010e0b92347c78b0ef61dfc21084b108fe1a3a4afc011002613d248dc5a11097)) (q (ReplayFast.packedGroup 6 0x1c6c291871f04ae0024003800513aa2ac629886aa88130ef42044aaf93aa1c12556c2b104852aae29084130bf92a9e21a86d4952b109444b46cb8c2622322bbc029004e1ebc0048007000a2aac36a8577154e1b7430186e50d9617fc54a45778aee1c9c555c029004e183c2e487af04fa2a52552c20b03552a8e2ee8a8f910a19e22bbc009000e00142bb8a8f0d552a5600385f70bf213842b5814b0356095249dc5d10bbd1c8e30985f68aef002400380050aee1b2c372470f92761022365c275150515de003800500122aac36785a9154a1adc2db825d0e46107c2bb827b0d9610ec2188aa28aef001c002800915561b3c2d48aa50d6e16dc12e8723083e00a40128023004e2a5428481c30b3e15dc3874aab804a009c554c26f04911c8e0048005000e009401387230542092c36782a70dba2a9e2a78a948e4700a401387230a821432552c029004e1eba391c009000e001454a854f0e461b742e886ea8da71bb43694a558ba22952551c01713761b9a550c5ad153f12242e985de93ff27fc0594a9d877e12241f24177854605dc11a4a178c0e214c39340798ada01e24d4c5b5054a285a315c2a70b5e02bc2478437046e19bc336862b0dde0f942ca89c08e570024003800513521caa54dc209053d2a6622389ba80af0154014802500ae0fec22183cd095920f62d7883d0bb92a3e01480270a562a3a54bc8a112ae102254ac029004e1432549c029004a126c548c3cd07f926ee1e589ba935300240038005091e26a41e686e68ce718342fb42af8c7a19cc1574a8f8f5e1c7a511c60114452a3615982969517169c4a04125824a04844a04a89889a105a543c60d0bd501e62b78078950b067412949a98012001c002847f091e26a4373470f87f60d7438784390e1513e644285db10ea1a9427c83e09507008c0138223038513862b5856900f1137e26f84e10c39289e0128023144d2a06086810902860572464c8c909a50e8e1d1847a94ff0094011815701b60412480c5bb120129f62d1826b112d29ee02d80590ab9210e2d7884294f30bcc1cd834090830c94193884094ef0b24165805e91af17ac2f485070272235a53ac2eb068129ce096829c94e30a640f1829e94df062c2834a6d84e609c438b4a6b89c2089c3524a6984e60932533c4c50ada17f209fc13f107d29960d0827d037d08ee30d823a94c701041ac4a61801a003c01a4443804a00a41ff442f888610bc4054a5f8632141252ec3bf08d1286e2128a1a94b70bec05383e6912715644494a5987960fe252bc031005a102252ac4e30d49294e026868a92e725cc2ed4a51889a282a527c2ed06fa0c72526c97309a9292e1df83e08247054409184d294930f2c22283f6907b20f411b4a47889e1732522c3bd0805290e22b85cc8d5f1a043574a4188a22892001c0a9000528fe1ed85a0947b13ac2a7850686ef135c1bb84d29477282c3d14a398252026c0644a378ede002c007800d0d9d279624789e4946b13ac45b4a33862e1eba518c133021928be13b865a807b00f40774a2d801a1b52515c44111390ebe24983ae94530c5c2864a2781be0422512c31707ed0f0e18883f681530f0c05483e48007190c001883e944710d445042ff8bda17ac2ad84a0800718dc17f800294430bec2844a1f81be1134199841887830f0c05488fe85ff0f0417f83e091831d9c460877e943b115c2e34a1b877a101a50cc3bd0b39285e0588236942b003c0058036942713ac2834a11874626b247fc8ff0b8521e60578879120b10dc4824a0f8f121d5431c434782a603ba1a2c347068a1342506c3cb0892282e06f8416875f0ebc2684a0984c2170a503c5090a0a07bc0c74387870e089232dc0df049d192e325865a940b0e9c19e4a0389d61462500c3cf06220be246ac45511a927fe325863a93fb020c03f84d693f72014259880e8f071e0c007800b001a1a9a4fcc27f0b9127de246830507c127d63fb84b30fe91efe1e284068f5b1eb4133825d0f551eb63d682610f7d27ce242881493e31314263800e93870e741d2835a92e30d442be4929818e0b04123492382920472477c3190a151d8e104820b02e11d7e0d285208eb7054c26a4757874a0d023a9c5d30ba2204a3a7c027004a09223a5c14b01cd1cce399843d08821e62399c7a7087e1fc238bc7330e2d1d1e27885188e8711043d0473f87f604dc1fb473b87a2168239bc0e3049d1cce21484410f391cbe21480168e5712143534717901610ac3d34701807200dc29046f782ce1bda37dc15304ca0b5a37bc1e1031d1bb62e888ee802f1c4c00b46e78e1e1b9a372c7090dc91b7639586dc8dab1c9c36a46d38e461b4a368c70b0da11b3e38386ce8d971c0c36546b78e3e1ada356c71b0d591aae38286aa8d4f1c5c35340798e0201e233bc7010ced00ce01180328087008c02140458046011200dc07d0056006a03cc6fb00f1003e0078078801b003403c400b801601e200bc74b002d1b9e3a380168dcb1cfc00b46dd8ec6005a36ac75f002d1b4e3ad80168da31d0c00b46cf8e76005a365c733002d1ade3ab80168d5b1d4c00b46ab8e6e005a353c74f002d19de397801680df01bc00b40398072005a01bc037002d00ce019801680e301c400b4035806a005a026c677009918d633b863480cf1ab4033463d8d9618f232fc6d50cbd192e36a864a8c93) (ReplayFast.packedGroup 6 0x7c402f4693852e0a7c09589228ce70e3409c805e875f17b42f482bd0549055630d83af05c2055402f43af8c360eb611082de823f0ebc26884d3075a047c31c46718c222242267c6190997088c2c143e98b46133c2ef84cd09960b4c1f488a0899f1bbc37a88a30c5a170c26782d28c67031412343a3879a0e8c47b40a181421d2a318c1510922134a30bc35d14f20d622ccc5f90e9609522bbc089010a06f22b9c06b00d201b41dd83cd080612cc3c14005800a29da270c00514c1128600288928887001446b42ff800a0bfa1eec005142901be002806e806b001401a4071800a01c201bc005006d00e60028038872b00143804315800a273a182c00511750b4600289c4858f001447942a5800a22a2151c00511e908e600282c6836300142504179800a217a02fc00500bd053e13a8962827f0e2c18e407988a6032202bc31907f900a6099815a804f0e5409f4025854e178a00cc31506ad00260028037006a0952002c0050032001e2ff888c800b009c0128401003217fc0048007000a00a436a8607155e1b9413b8275122e1d2c2fb8aa504a900a602b80270052009420080190bfe15dc0048007000a13842e384f508a216844cb84c307b9015e00c80558bfe17da014c70b0aee1c6c0048007000a00a429786d48053001c00280090aee1c6c01485330d5500a600c85ff1361009e00c8009000e001436e80270c0a1c22013c005000e002436e80190bfe180439382791506093403c824e804b00642ff8009000e001400b80270dba180430287270dca09e40128aba804f00140048007002e00640138a170e11009e0028009000e005c48b84c709c219ca012c0e5049d006600c8009000e00140128aa7004a00640048007000a10dc2108703002e09fc51340258032002400380050dce107c0048007000a26ec3978713004e00943934027883e002400380050e5e185c3934025883e10ac381827f10d900660028009000e15dc38d802500321c0c13d86ab04fe14c436a40238c1617da00cc005000e002401280190e0e09cc36a85770e3609bc5584019800a002400380190dce15dc38d85b315821c7c559802900ae1b7401188a3029e001400480070dce00240038005004d008e35980050012001c00c86e70052015c36e8a930d4e009401182a100aa2a6438984b302a6134c23f84430b8a17b202ac005000e002407480190dce015c36e8a9305a208ac560871f004a015414a81a1053209540a3811c80470014004800700321b9c01480570dba2b0438f8023004f299445586ab08a223a2011c67b01d20b441158ac10e3e00945598023004e0a540d081bd041e054c16b40578aee1c6c0048007000a0a9c02b86ef0da5015e560871f0aee1c6c2d98ab30012001c00288a300ae053e36a88970a5e254400b40578bae0024003800514ca1aac474845100ad00a60028009000e15dc38d8029004900662bb871b004a00240038005003200a643286e4803302bc2bb871b0b662acc0048007000a00641518ac50cd619e436c85730d56084c37d401985a202bc2bb871b0b6608ac074802515661bfc0048007003200140a781ad02f20a5401486930d2e1af433882390466166415082a5054e1b7418285770e3613ec2a086150bd500a6560871f015e053c1688025045603a40d68295005215dc38d85b303620f9a014c5770e3600240038005077a005c01485330e1506c655980af0aee1c6c0a781790c6219e432982d1004a08ac07481ad052a16cc560871f0012001c00283030da200a4389890708fe18cc2e2872b02a61b7407885ed054206c416b46338aee1c6c2d98ab3029e0b44012822b01d206b414a8009000a001c3a788ab0db900a601480230666112c1ac46318aee1c6c2d986ff003221d433582390466166c15283e7060b0c1455e414f8aee1c6c2d98ac10e3e00945598009000e0014382827d0daa15cc36c86e10cae053a2b9c009000e0014012827d0daa2b0438f81a1156615dc38d8a950a5e005c3688301866621ba0a7c705015e15dc38d85b30dfe006443a866b029e26a41808875034215dc38d85b30052008c0048007000a009c1f383bd0a5e005c3688333037a0d5c2b9851e86030c1418186230c66006c461414f815e15dc38d86ff0032166c1f3830506060c0437c86310c6e006c0a780f0958b0a8c0bd8232958315dc38d8009000e00140128ac104fa2b12563c33f08392b1629186d49587165c14b4ac1800a002400385770e36149c3554abd86021be431b4a7f81ca09524a8c6d1088a26ea432c2790daa09d45584025804a0024003800510ca254456040798bee17e40a5807892a31844127800514fe2542432cabd0e4e21940124abd957a1c2a37cc6f9003208a4113861c957b15dc297871a8d9f15ac2fe4025800a001c0048ac1004a008c367870310da2af408280db0c1e2aea367c007000a0024367474f891e1d3a4a8c5cb08961d2c2fc474f8c56166c48246cf8e9e1b3c38489510dba18242e449518aee1c6c0048007000a0a9c39586d302a61bcc35a895109a52b0636a8aaf8aee1c6c2918531155e1c7a55fc3c50966101a55ec0fb049d21b602a802500462a0230bc86d0c2e015a513c44f144d2ace5598ab90e4d01e60038079154929fe53f8611157713842fb4ab984ae2ade30785c8956b123c4a94a658046009c5324ab38aee))) (q (q (ReplayFast.packedGroup 6 0x21743c3831100a600f44bc885d0f0e0c441e782e307fa0fdc00987270f16013c064845313050b8e42e878706221c9c3c585b700a600f44328509131a114c3b389870c020b8c37788a314550b8e23f86010b4600942f187730542189417148658e4e260c3c5472780a60684393485f8316244a42cc45510b1014e42e8787007a1dac42f878b10ca1e4c30085350eee25ec0298333083e114c190877f0ece16e453e86d7119e15cc2d048658ed6217c2ae878a90bf21743c3852b0a5a1e4c434877690bb24c448f4859852617320c8c1670321214620f8435085211643bd877f018a29622c5c3d30b15213e0cc824c8dff01ac034806d091e121437f877a82fb0b4c16b81f702f9199e16982d70c4607dc333817c909b1e0c1e6810690970a8417148338c1a22e23c7c4590c1a23123b7c2b90be11cbe1eb83d50ced1576307855c8e4f00f438fc5630a351be613686f883af075c0ee82d68e0f096c3a746ff879a1e0a34cc165032117162d082f187b60f6433b41c3811202140e1816503810436178833e8217022404285290a6a1a62066c087010a013c086810b013203322bbc27f0b991576045808910a1144e0b5829e8a1f0f6c427440d87b60f640658677053b0614125422d85f614120c9c5db05f6237a083c03d0b41023617a834080a7022c042831706ad00f60298797007a21743c9405388b2023401e87930bae167c02981070ef60fdc0c987870e16148c3c585c50819064e01e879309d604964c5878a820f041c0468193007a1e4c2cf812509d613b4277878b0cee026420b850e824b02341ef803d0f26014c3c3872712ed041e01e8793020e1d9c092825704c609a43b787730562091a092c1070ece064c046859f07f21dec247803d0f2610d42d1870700d601a40368053024a1dfc1de8a950db221d41f0822d053a15dc1b6871e853b02343bd82fb011602143c3830312b508b617d808b010a13b417a878706aa0c0c3bb4125807a1e4c0c9808d0b3e0fe43bd84350e0e105c09286d9114216dc3c580e310b104960c9808d0b3e105417a8417020e1d9c1fc877b091e00f43c984350b461c1c035806900da22140928677013e11dc3c185d30aee26642ed4125807a1e4c2d187070459041e0c98087011a167c1fc877b091e00f43c984350b461c1c042810d020e095c06780d710b21e2c2db85c30db22214092877f082a0bd433b822d89de268c3c34125807a1e4c2d187070b6e170c36c8875077a2a5c37f8952811b064c2cf806b00d201b4029841f0a2613b4277836d0cee11d43c1829d0efe1cbc3b3808d0ef602ec2ae83fc811b1d9c1e284ed09de19dc046878f0ba200f43c984eb0f1616dc2d1870700f61bf4244822d1066170c47f86d910ea221452a8953153e176c1bd81250462151c4ff4833810e021412b86d381ae0412116c489007a1e4c2d1870709b601ac034806d014e02e454e88ff146e1a34369822d0c811cbe289803d0f260224042872f00d201ac036859f0326014c28984ed06da11d43c184ef0cee01440e8841f0aee1dec2ae83fd01360a7a2aec03d0f2613ac3c5831713050a76034806b00da167c0c980530a2613b41b684750f061e3c2e8803d0f2613ac3c585b709de19dc02881d1083e168c383855d0ece20cc2e185770db21dec4428445067e121420e85df013e0a8414e4833807a1e4c04480850e5f095c131826b0ede1afe3b5861f8316070a2bbc3bf091200f43c984eb0f1616dc2d187070b8623fc36c80a7015e22143b78a9f0542092c0c5852b0ed515762cf844d01b22b1a289c787007a1e4c291884b0f15103601e87930116022404285230afa0d6c289878a8327175c0288053032617143c585770eee1574045808509da13f41ab835d081a1d5a2e2c05100a613ac2ae4577807a14a43c944ff94a600fa27bc689007d064e04580890afa17cc2c1403d83261e1c275803d0eee022c04284ed00da2724225834106ae13f40ec403d83261e1c27581d90a821e3c49a87970ba213b40368343067e272420f87070b3e13dc3bf8447089e1dec3b385ad091e176c37786f30d22195435a860f129217243b9825702a61d3c269876f0962250c20e876b019e00f227bc08b011213dc307858089ef064c3c384eb0f160c8c2dd840103b213f427f85410f1e24d43cb85d1068613bc27686771392116438384db00d601a4036855f0ae225243b984f7146e210c37786bf0a2214b40ca857689ef167c469845b017e0ff20ecc08b011225120c9c4f71392014c0ec84510eee1c2c29281930f15076627b89c901160214029872703261e2c29287770896187a0c9c4f71392022404284f303b2145428988f90ed6064c2e281c083b3022c044805100a625a40ec461f8c3e0bd41ab45778aee1daa395ca8f05a51c9e177831e8e3f11d43c1471b823611ea389c6090f2d1c2e177831c85c7022404382e28e0f1c1c3cb870b0f2624d4426413f85de04fa0c9c0511286064c2bb470b92221c1c3cb896b15191c2641987728e0f26744a34701811202140d0827b0381143e287808b010a01b429487010eed1c1601f84d68e0703141fc470186b629d41ae46ff85f623f237cc089010e275a36ac26d048d1b4e2d685df0dde1a44451859d07ca08bc2e146a78492091409a86a68d7b0ad415b805e8d5713bc12482450a0e142409a838b0d4f) (ReplayFast.packedGroup 6 0x1442838505031e0bec0b280850db221d421f83e0810b01b40358069009e28dc13085a91412225c2db877f010e1e2a03dc1110eee21743c3803d116d013e027807b0f2602143b586f904ce1dca042c04f04ae21743c38089010a187a03dc1110eee013c12b82e30ed6290c2e4876704ca18443b9404f809e01ea04ec26d0499021e0888777007a218a027c04f083e021c45f8792810f11044288766809f013c42e878702221ddc18b803d0b421cec1e7867700a70614284404f80a61e5c013854110ba1e1c01e8087009e141a043c77b04221e4c2d386070efe225c36c887503e9014e10887930ef6169c303885d0f0e00f4035806900da021c3bf80cd13221e0c240809d0b861b6443a83e105f6014c282409d82221ddc01e85b70f160ccc2d0893d0e5d021e108840102221ddc045808500da021c138845d06ba0d6c4868a74810f1dec3c985a70c0e225c36c88750dae233c1de85b902221ddc42e87870116021c04281c303b2061404e840314360c84067835714b604120ecc85d0f0e00f42848a5b0491070e3c9877b0b4e181c44b86e10d6a21743c3876703b2054c0e1421190ba1e1c088877710d209cc3bd85c912ce290c2ff877f0ece054c0ec81c30d661a4438981f590ba1e1c01e80270b5a123c2a0822d138d0766008818505a1070e01e806b00d201b404e84d3090217143c1411180a604440ec87928223014c04580890a520442092c05312dd0446481878a8217184c2c1410784ba0a9c0fa88fa813b01ac034806d0139033601e843e813b12cc04e8782815b1e3c3b9409d807a171203dc6f90ee5014e42e87870a82153c0138796809f06140274027804e1be40664027819a014c3bd85ad091e21743c3808b010a1dcc302810702161bbc34888a3004e1e4c21a8a23152a163c2db877f07c21e2c17d897f0ed614d448e8776804f042c37a862d0de61ad437486810dde1a4408387730c0a033411580530ef616b4247885d0f0e00f4035806900da009c0c2807b0efe0ef421083e50b420bc43c185d3096618c42698a5d02a6053404880b30c96044203dc03d009f1cbc2d0402785c61dac3b9877b007a1cb403d86fd12560a842d083bb009e09241458767086e054c37d83e507c2136426982d30422084c05683750c46009a027c3bb0ef6013c053823f013a0f94065843314861dda085c1070ee6181406680530ef616b4247804f10ba1e1c01e806b00d201b42ed89df0bc616342ca8783054204940858793051610342d0410b854218142d6848f10ba1e1c01e843511fe029c085824a824b21743c3803d0249041e3b98605019a014c3bd85ad091e21743c3803d00d601a40368257020e277c2f1878305420496122810b830a1712083c2570ee621743c38089010a041c3c982670d7d041e377869104ae1dcc42e878700d60b8c3b58265118210844a080a704920614126855d03550336029877b0b5a123c043808500d601a40368a37024a095c0e1810b051e1dcc12c810704b61dac3778767118221ec348869d019a115c1de842112821e2c3bb80a706461c3a147c9490217070c12b806d00d601a451b80530ef616b4247808b010e02143c9843504c609743b38773019a0a3c37786910d3a042c3bb844d0efe0ef454589c7014e0bec08289a506ad0a3e12e87730c02014c3bd85ad091e178c150890a838701b40358069146e022404281c30f26098412e85b70ed618bc3b941c380da01ac0348a3700a6070c3b3825b1295070e12b806d00d601a451b8573019a1dcc22782590efe1dac2dd894c824b01b40358069146e014c3bd85ad091e04943c98459038616342c78591120a1d9c14786ef0cda15cc3b982a7046a05cc369827f01991b4e2c7885d0f0e00f420f8a2107c115ce148892c851f014c3bd85ad091e041c2ed85e10ee617fc42541c3824a1e4c22c80530ef60a3c21b842103851166036806b00d228dc029877b0b5a123c34886ef020e252a147c1250f2601b40358069146e014c3bd85ad091e00f414786ef020e1dcc30885a112c20eec14889050ecd0a3e092879300da01ac0348a3700a61dec2d6848f007a1a74147877f120e25044e38767014e0bec22c85a10bae014402782f104fe252416689e3049911663bf885d0f0e00f4043808500d601a40368783157e033c0828293140e25642d0428f80da01ac0348a3700a61dec2d6848f007a0a3c482843f87761682147c401038704944608792824b014c3bd84350c0201b40358069146e16b4247885d0f0e00f44be85db0dde1a4445188a1152a163c2db877f120a0f843c5876705f61c0406f89d3140d041e302802480a725f442e8787024a1e4c22c86d300a626d43bf87270f1616ec43487770646041c42e878710d21ddc42c8767087e01b4035806905c628dc37f83cf07a215cc33b869b0386221414789c10ee51b4e092879300a62164171803d009e1cec06442e390ba1e1c044808510bd0496034806b00da168c30087270f1616dc17187670882049451b889d0db222144ef884c85c7014c13d885d0f0e0b8c0298865030219dc05d8087010a1b4a432c05304f624bc02943ed818a0a1c124412590ba1e1c1f6872702491896137824487db00f431283ed0b41189642e878700a6062c01e850885c7014c42e8787007a013c0098311079e0b8c22c83f707fa11244bc80c885c7)) (q (ReplayFast.packedGroup 6 0xb8243dc2b5098a002a170ca7f04aa19dc42c886d05c200d241bc4eb106d21a637086b509ad0b8619c8520856b038c1eb841c83d716042bc81eb03a500a601482b5098e0394127826f04aa01cc2fe85f90ac615c40d5816d02ca141c0aa42b5805216dc2dc8807056a203443e814911310ad601485b9056a1f5c43f826d02860ac417048658ac6184c2fd42e18c260b8215ac5b900520ad43ce85bd0b0a163430188650bfa12c40a484c30e2e200c0a9848509a61ac4442889f0bbd21962dc85b70ac6201a366c26f13a9049e0d384f3001a15b4366406b90a210741eb86b680d3003c005800d002d0156303806a8053049c15a85b704aa01a401481a9009e15b402a4069824e093c137825510fe0ad42db85b910ca12c403487a3100e1f7426284bf009e20441038153088216dc449829680d306a4027856d098a1ec4298806909d62012432c12710ca0952034c53511c201a43f348658bfa1abe2b4840c824f0ad42db886501c621a43d184410052049c3ee815310f612c42078411097e20444498299021e0474094812d0d5e12041fc87fa8d5f163c2c684d30d5e11a2449c5850b1a0a8415c8825112312144ba487b90f217f2093c26d108e0ac41268127052e278c16e820703be0742014c6010c0e20943ee826d005120ce30988790bf51836160815a80530b0c419860d00520b8243cc56b0ad2138243bc40d0bf90e9e1d385fc90d32194071885910d221b455547d38fd61fcc3f789270fa521b627984f1006921a643280e30352299c27048658b6e16e4403885910ca1f9c434880509d6146c0d4806890d321943f385310f6209bc0d0872d10ba15ca432c52f0a6a20143d884eb04de1be2431c39b0679217e0c2824890bb06a412648598ada15bc2b948518e760f5420e42b58b6e16e4138824d049e196c06d80d7100e06a40d3804f0ada17f42608851056a0adc08e895490a30a5c14c811d00b20742426c12d053121064df85f70ad215ca2f3c5e71081212e06082469083091c06082a488d71224235479785820afc02f4793886a10a43b387fa8f1f11443c3c27d0b99155616385550f0d1e2e22889c88f0f17ac2f484a300091e0e2f685e90aab155400247778a36281428e43ef87de0b24165877687df1e0c25083ee8f07031c125477f8306141a1f7c59f0a160c641f785f1057b0af415d805e8ef717b42f482bd09411dde2cf805f094223ba3b9c60b0ee60b1c15d83148ee7182c1d7476b849a17f412a827b0e951b0e26e86ed0a861b0a3b3c3cb0ed61d9c403476b87960f441e780170b3e14a429585230fce1ec44028181830222923b3c3cb07a20f3c00b859f034e1c7a3b1c59f0ebf15b42fe83a50a411d3e2d585af0f9105560aa87b50a5620620aac5230a621eda013c02702a919ce01386728d4f009c35343af804e0eba355c0270d550016013800489c3009c27044a1804e128217fc02705fd0036013800c8017009c005400f804e003a39dc02713e10c560138314860b009c182472f804e26aa163c027058d0a9601382a48547009c1514239804e08e20d8c02703610856013821482f3009c0bc4043804e010a022c0270089017e013805e855f0774157472d8aca0cc428f4727804e013c005800f001a00e428f46db84f61b6a24ec027093a126402f4713878a12cc480470f879611241fd4709853e04ac08e470784f6196a380c1ef04951bfe013800f145911e601384c1098611e237ec59f07160e341fe46f9804e062c537850907161a9a35ec0270d79048e268812309fd04fe247813e8dd7009c002854f13b11b962fb840d04a91b7614b82090bf91b4e24c847a8887009c2a789d908851afe0138317144a1414284873f071a07bc02f467781c60952325c1810ec518c60398077067a18be00980e68c5715bc2fe461f865e10522fac5690be9178e0f682968b8b108425984d08ae7009c00584e08abb0dfc1b644fd839e0a5a27cc43702a623240a744ab833a09320afc0af04b624ca0aec15d02be04bc0208108894f04d4166445984fa0a7c0b581aa887f009c006800f00161b7218fc35906b60e0c18f440d8416013e013804e87bb009c26389f1001a002c00441078b5e041a1e0c5b50e0d0e86253805b09550e562d884f8820f180c08342f18b722a5a171c5a30dd50b4e018884085a316d443c428f8b6a0f02116c71d141d084e2da891a8423096c31540258b5e00920bbc25902ed07d62a88a5e83b316cc53541c3886229f20a7c5b5120904fe2d589a0824b109454541118b5a2a72086c5a71529042e2dc8a1a815316d4054410589e61d7a066c275150902b62768a00810f0e84086408589fa04fa03dc35907360d72036c027001a002c00786b680d7009c006800b001e1b92034c8e7004e002c007800d0729014613f827b0f6216e43dd404f801a0f72013c027024a1e5a01ec6590d2d009e013854100f61dec01e885d0f0e141c0b980870ece123c036806b00d2013c51b85af010a1814056879304ba014421a876b020e1c04377878b114616dc45040ad82221ddc045c27f1485021e042806d00d601a40278a37054e16bc12d80af046621dc3a740858e121dcc042876b010e053c3cb408985f61432043c0270a82022c044810a810b02b43cb8051804e150403d877b091e10d4300806d00d601a40278a37035a16a442e8787007a) (q (ReplayFast.packedGroup 6 0x16b43fc431b87060c6a1bbc76714490dc60a3829e869b000c21a88cc86770b242ab85ea866b0f341d189ad08f50cbe02f879710950c061c4879685a30f1425984290805061e0c38242859f105420b833b01ba15ca0d7c675059d05de062870e80d313ac28d40298666147a00bc60b0aa9000e2dc85910b1e16142c68029002e000c0d787c50e221df43d88261000e158c16884b10e461f5c18085f70c162034153832f100a146c28c81a9074a01a42618803090a262437786e90de619b434086b502ee08dc233833509a214d41b8839102450cd62de841f106220b43b386be865f16e40d780170a621ec2180c5b9035e005c3d8800309d60bd6298880485a3264c00142b581ae0a52108c4eb0d7d078e0a4829f13d206f60f181d0835f000c01dc03b0193131402885f307ba01ae0d4825505c2104c08240518bee00ec262856f07b900ee01d82b50bfa145c33b403b8bfa18ac44989d3112e214401b8254800716dc0288825000600ec2dc8807002e00a42de85fd0bf215ac2b48613091e01b43fd80e5141a0a5412740518076265a001c03b0b6e162c2db803b042216dc01d806b0b72201c001881107a600a43e580170f6e09842c8858d054e262437786f50cda18b44228535035e1fb437d8a510f45000e01d85b700d6014425b84b505a208442db803b00d616e440380c900521f2c00b87b704c21e243aa871d0b2216142c682a713121bbc37a86910cda18b40bb884502ea06bc16b86fb02a21e8c50681bd0ff607cc00142d18b6e00ec2c5406b8c02181c41289170fb901462db85b9100e00ec06480510f46265c412806b0d62134c0a982118fba083e30985f880a301442db85b9100e00ec00b81bd81be1edc29a81550fda113420d8a0b06560cbc2cf83d70d6e01b453f81650bfa17e40b4c5710a0d032620f84410f2628ea028c6cf007700a42db87cb0b72201c2c7858d0962131c26284bf00da204402888250c02121403586b101921e8c06f8a2f0fba2624374868108d2043c01d829e8193110426984d102a60eac3ee856b0c2608742c0406b8b1e16142c688850d4222b2028c5b70b72201c26284c7004601b2022c481029d00ee1038254804715ac01140178b6e16e40288017100e1fec3b3803b008a131c26284bf00da0c0435b85a102de1a4a022c03b0b7216dc02880170ff61d9c4038029141a01143f68445024e105420b80e501c601b443b86b70b4217f40648169040a0d340de4045807616e42db8017100e0d0c022807500e6039444c833f00d501162dc85b7002e201c02887fb141a0d0c022803b0ece06ec19f806d056a067435b85a10bfa05a410281bc837715a42fe4127888a187a01dc5b7002e16e4403803b0fba049c39d817b833a23b2093c5b7002e16e440380510ff605ec0098767037500ee2db80170b72201c02887fb024e08444cb85b700a2005c3fd817b002616e43b3880700521f2c26384bf0e76067401d889f147204742d084a505de0ff201dc5b70f46054c303844104c616e4403859105a21acc35c86550cda18b442282d702e6083c0de803b008a03bc067886085a316dc2dc88070e7612c40a986070882135c1d5860b1379084600b85b70b72201c02887fb024e1e8c0bd80130ece00a43e585850b1a209430082a7037612c425f88110882054c44841bb883a17f4072887882f716dc00b85b900a21fec17a821081930fec39f80c8824f037c506827b150a1cea066c3fd01f20fda055c27b10f9005e2dc80cd024e001c0d081ad037623b43eb82d109e213ac4048017100a22742dc825501ae21643ce85fd0bee12c4452825d0b721df438885910b1a0a9c37685430dde1bcc37a883d0cda1ad431680ab108a05ec2df815306ee199a168c051024e16e43fa82118ece16820ddc051024e16e43fa876709e61682066c0290b721f1402887c3034206ec4c04051805216dc2dc80510f8a1f2c0d080cd037713cc17040cd805201442db87cb03421c7a028c05104ae2754028826304ba16dc2dc88070fba28bc3d140518b6e16e42c88051100e033406780df01ca038c3d1843b0376265c412821110661f720ddc0af0b22163c2c284c5097e01b4408819d09020f94168869702e619640af80ed0fba00ec13a8219037503362dc85b700a2201c066833500260c041d382b5098e21ea1d3c33f098a0e9a19ac5b700a203342dc880707be16f419a84c711321adc1ea84170e0e118244cc19914fd0cd62db8051113216e42db8051100e0cd427cc19d04a90cd6007833510a103362db8051019a13e444cc6b70332095227cc5b90b6e0144403830109f216e42db8051100e131c2c887070e6e1e8c13a87dd0422162e4cb882489f3002c197887a8603067433b40cd8b7216dc403858f07aa0cac20c841d10a2162c22684b1019a20443d187dd0902181c27c4051834209542dc88990602068439680510ade01a40a580db0f3a23b43eb85f90b72164445448b994420f9a028c1a111321cb42dc8301035a164428f851b065a13cc00b889d00d2217447685f700a21f5c3ce88a984222296305880c913b038412a430183420c0244cc1a111320954070886d0e3d226609381a1035a0954126885900a2039c009851f067a0e942fe487d81b6094a093c87d034229fc093856f09e6148412a84130c55225e19c80389127039442c487d8342) (ReplayFast.packedGroup 6 0x130c497858d0ac621f439387470e1601bc08d86d2863b18ac18e8a4f066e0f620d2c1a504290cde2788336842b18ac2fe856d112613820d2c4c10986069410a89528933209c40e854310550a6e24e849908de072c10b822512960a6a10ac4c3098212ac27581ef0a12247c43e88c3031e003c10a819f00d1254e41984c10986069425583cd0986130454883f708be02ec4a98479024614bc356495380de13c42d0491f8982130c4a9459989e20cf22bbc06f09c112ae307859888ab11542bb42538982130c2558252801f1304261800e8067002c00780328b3321dc48f85f711aa01cc2068209117a17e425f859892a70cf443e4951823225224a7c5630e4d253626084e0820b0054006833d0ade04120d2c4f3001a15bc0d245198ade01bc1968746866f15b419b8518929712442be48918352147a257c8f1095e22424a4c073121524be1d8800c88e70e941d4851885f311cc17c490b92160a7a1bfc11b06fe143a17bc4af05ee23c602d89ee86ff0dfc4784037806e00e428e47b7801e003449741a58a3606940b587b70e4d251e13e89d490fb1474206851890c3218414b829f03d221f24a2c1f1052d250e271853a86d30da41c7464589da13bc037449f8c8a1fac24f8818927f074c0ef81e9052d24d600a8a06926307bc282838100bd07be28481ef0a091c860c6824a8263087409846398e421d643c686388e331c643a887850c7124be01c80350839086e10d892d833a0702493c3851247160c2bc820503a51b9e27684ef0dcd238e29987f28f9b150c3e6455d81ca15ca23ec47d0aba11da0f8c1f105990b9606f88e282630b9416f813102b5247e48184e0923b183c4a1491b8c1e22ba044c5410111244e2a889d8922301640c68178921b1af4397805e921729c40e849078c1e26c2482c8850049240e26185f891ff257c51f48fd8c1226c222cc24f08b2095247cc7dd0c1e21dc4a784c309c1064e2478875110a064c47a433b8c26083c4df84788363182c19d81b10f0500761c9801c8da30a4422b899a8247002c007800d0da1007600e812287d3000c1f448f5884223d2235c3bf08d5048e4fe8122823f27f408f48c3879a230a1f4c60107d101ae2b7806a83c701cc0f143dd898a0f72171c00305c50a3e001828e91ef16c44fb479d80ba1e7247ac5ad15691b0e2e886c288d7174c235415f886e057a2e2c4810b89189e001862691e709c432d430187960c02417c423105d0b4600182d0869b169c1a64045877e0112477c4f3127d049e1e581268c9713bc3254713884e1c4a369c3cd0da523a60018a2a9143000c511468f80061a3a37ac0031141170e00185c2830713bc0c146738b7a1bd20fac4eb03e9028620880a0892307c433940b18162124409248e780fe020416b48e18976053426948df8bfa093c2b585690e9d1aae2c1839f04490f1e1e483c685270614355428b93f2116a094c28b1485032e1498a428137026c09480ca91af0e341c28582893f14b43da42ff85fe127c00246ad80161ab2469c165006d127e2ac849f0bd1233621d8a191015060e2ad81830a1523260c58aa8918b09c4073421f843e0b72461c18d093a212a1bfc37f08f9230630989be8d5b003400786ac90b3016442c47038852201a180c1770e060c041d3412f825e04c4123470388a61c0a397c1150531126e24d82c70bd20a94397812b066a2a4245dc08300fe1362449c11914e2224a456c4410ec922a600285f0914b07a40e9489f93fa10d43bc419183c2064244ec0bf152120d622988349133035c01a4835879a20d242cc3cd018e2162449c49d11ed22461b683da90fb0454166487b8c42270243bc4c10be9218614f820d0232003242cc49d07f90cbe141832e8dff002c37f45e38bc6063a425c3f707fa031422f436b86d6003a422c4ed09de00d21ecc3d9001e046423e483d8fc20a9c3e7470f936e1f0c2d887c88b03160438787fe906711bc538849c88731fbc3fe8821101210e4417c3bd12011f7630789be89fb13f4006457f8ad6184c2bf437d88ea11dc1be811500bd1ede08c829e8a430e941d485208f3b1af44ee85f28f330ac41d347938fb6150c3ef4789863217ca0b8c17100191c6e38d880c8e9f036c2b940f7849a03dc12a46f58dea10bc21887e684a7013c2b982528e77027c01a471d8346095221fc601087d131e26382ed10551c6e24787f48e23026401a470f8b4a1fe22c5c4e1033a093412a827b0b1516ce40e85b30f9d0ad612a824d056a00d237dc80d104a24043f946f58f3a10b43cc46b983520952270c00b09c2013c12a46b78f4e10dc3ff431d949e0c741c484748aff08742bf46938cea20ac30387e28ceb180430287e0826f04dc09c824a8ccf16a42d387c28cab10a4406461f883620742d5882a8be71af412545bf8b5216943e440718a1e01c423a43db87b61c6a2dcc5b9100216d43e845b98b5e16b43e142ed8b4e168c4004071935a0bb403845b78e9e207c2d987d08b1f000c2a182e28b1b0bac19e458b813e039a2c0c5b10b4e20722abc3d907b601ba21cc7ef08721ff228bc5170aab168c2d787ce8a2f20ac2d487d082e3073c0b844c78b4616b43ff43918722207c2d8880088f720c43f88427101510ee001843b101511863fe84e30ff510ee00185bb1045106e2d185a5103d0e9e1418632874720bc40e43918b56))))) (q (q (q (ReplayFast.packedGroup 6 0x1e400e86ff12a2046409f829f05420adc0e2816702de24ec37885fd0d8e157c4a181790931027e00e8992810f002c09e84c7105a01e400e85fd0ac615a42708951023204fc00a829f08fa0a8417b82b70682059c0b5816f0776046c0bc824d08ba027c12b826f0b86010c36c831f10ea2214043848f0fa60f841818114827f046414c413d803a265a09ac1e103a1047e0d080688237036c0914103806200b4204874880f30074367407182f2062402f406f849a231412a401d803a130c4a6401d91821f7400e8343097e01e421d800b105a07cc2588023098e01bc3ae8791104e202c3f088230ffe20ac271848f077a174408187cf00e2207409f86ef0de61a4434e86b511ee291426888e1064e2122081c48f1046202c3c8875d0e4a10ec4c486ef0de61a7446686b502062912037c00b0046131c00e8079097e20b4037880710121f5c38d880d0ba202d43e28071020b148c40240b584ba15b44c4406f803a12fc03c856b00de0414038819e813f1fec29187f880e30414322891312222432037c00b0046131c25f8079087620b425880b500de00e4086825704a501be00584b1097e20b403c843b0046131c05a83bd003a0d0c0f986d90dae1b8443a88cf0d6a29140858a57113e01bc24788f509a2134c09a8393007e04f40a0406f80f212fc21d80230016131c258882d016a1b5c4678a450216033c190801d104a148c40f84c1040201c438e809f04aa01bc103830d05f20a7a081c325064e08a411382d30c3a23840a68687091a1c1205ac70d0ef21d143fe84610faa1fec3e18801054e097418385d105c61b6436b86e31146151c2a2866b119e18b44e8863d0c7e18dc3268669016a19042018229044e0c9430e40b58b360f241e38235046e05d405a815302f90076005811b0362131c03c84bf105a07cc2588103003a1c943ae882710161f8441187f11056123c41785d10d361a7444286b30bbe2384154811e803b01e425f81e50206046c00581b1098e08ac25f8079087620b426084b1034a007408682570526126c45e8297053e191403786bd08de0e1c2a8830f06d100761de86d90dae1b844518875110a233c35a88950872291437d889f091e23d42e889d11276176c2688941026a0d142a3801d055d06962b787ed032714bc40c4103801601e4081411b80f212fc258800b0206008c263811b104e202c41187f1105620f4417848f0c4224ea08dc4bf00f213040f2809f0016008c26384bf105a15ac0c9811b0071064e26081a50402002c01184c7096212fc03c8103105a1b6436b88cf032610e2100c09f0c89079640385290fcd064e25f84b1077a1bec2e88192834b01e419a8079097e15ac47f819f82aa046e0ce876a82071ffc3f287fa80f301e408183b10a3204162b5811b117a0a6410086bd076e15f4248838107b5040e25f81a9049a01e435c82710ad618c428f40cd8ffe1ff43fc88010ba2163a03cc4c100f20ec428c809f8026002c08d8023095e0a6203cc4bf098613040828557033e06a42d084f1056901c623888570aad01b60778764801f10fc19d400b801e127400581028067079c2be400f879a002c23b809f001617f2006c45314c5002e00684c10986002c0078a1107b6127410b8071062e15ac47f81a90a3e08341a481e50af9003e0068033001e227405f849d05360de201cc7ad0b8500ce26084c3001a002c2b58071079a003c44e80bf093a0fec14d821711fe06a4019886e801f20cc26084c3001a003c0054033869e15f2007c013063a01c408d83db05320db41db83810afe23c2006c4c3098201c4255800f062e0c2c0198479009e003435680390a4621bc036403380e2003c189830b00f2130c26081a4801f01e426184c100e221641b5800f009e003401c803310de0d5c1db805f019a0dd21bcc18d0a190dd61e684f50b410dae4198079152201c441a84bf0e96093c12a823f0347081c14b40798986130403884ab00f20c5c0d184790d5a148c4a7806c834715ac391807900e20c2c037856b09820c740e781a310c1086e13d8041043501e6419807900e10a6e248870083df13ac0f7425187b214fa0d2c06f0d7a13f209ac37906ea134203cca91026a0f341fb80791521048e138824e822b127c40c40cd831a154c2864071819a01c4081849c80e301c425580cd079a11dc08c86cf03761bfa038c071093a0334081c5fd14e2027e2b5856902321382043c56f104901c606681a5079a11d423b808700e2107404f814710f22452038c3cd019a11dc23a811502060f34527807106fa0c14277877e82070f340668475024611dc08c836b022a143c255884b05360c1454883f71262143451c8103108a234c128429b879a033423b8119034a0a6c2fe456f8a46127e29487ea853715a42b741238d9e033626080cd0956130c091829b0dfd048e0d280cd02460a6e260856b05350cd640e87f10a4a208a066c4c309820f340668a11066a0f6c24f831110aa15da24fc1a5097e130c260858b093d15be2b586ad0a4601b209ac115026a0a622b6c6ef1146170a29ec2870df1048e26184c100da14a409140cd895612fc1e68a9107ee117c0668103049d13d626184c1001e003427a449b840e093210ac81f0a621ef20d2c1a5097e08521ecc5930a790c76305849a833f15bc0cf851b0b32147a0d2c3cd034a2574527831d0982) (ReplayFast.packedGroup 6 0xafc013812e85cf0d4c11c836304be0d44110c7cd0f9104be30d82bf044204bc17343538f521ef413287e304d6126430d825f0fa2095c1a982bf07590d4e3de87a904be1f4413287e306a30ac41a9823906a20d8e3d285430f410d4e3de87a906a309ac24c8a690d3224aa1a7c3b50af10d161a2814700210d1639d814700250b1605782c4868305940c7403d87be00141f3803d01d90a4e37c88c905260cf627680088677121419cc4b311061c4a0fcc39903f2190a0a1c2230c2621fc16f889b0286183216fc27505bd0cd61f78185017d000643a80010221013e4df872304ea17e42b4824f0296013a18fc27b089a057218ec4450d7d07660ec83e481e70f7c07940b58b4602d217ec5a705f902462718090822f045c4a4411d879e0f0a05fc3cf0239002605f8008822f045c00440e381c6002205dc0bb001102e605c80088147028c004411d87a20022009c01302390046008811c81cf0044073431b849e0a6c1eb800b01ca09340b5870913c50c3e020883a861b205c259880c86131f8c0a987a8829f123c0a742fd884a0ef44c2810c85f3031449242f78522184412685f90bee22d41d4840c84ff09fc12740d981b221b2179c27f01be0bcc46e829a85e709fc2278a0b10721cdc44b841313a50bb60628a8085bb0ce43a342d980160384129c75304a620a2162c9e5046b08d44c442bb898a17d2129c5d5102d06d60da82530c121dea070c61501c20eba052c0a500110a96270813f0ad6216a070c2bb054a04b42488298806b038401a42898512091a15dc6150bd217ac15e86150b92017446b84a3070a0b641298922826301cc09842398f72150c3da413d8bda04f42f5409f813e0d5a00cc0c11461001600c80050b620e4438785a708da207200cc239000a16b42d38019105508e600780050b6a169c3e786150a9e17a42f582bb04720b141c483850a1a141426784ef031d0aee2a786150bd617a415d82bd04a6249a0e9c1d30af9003e3058120800b003c17685bd0b02153c00240b381820bca002c0b3001e16f42c082ed0cce0b7449c89370c1600141c483850a1a062c49142f384e2091a16ec00f05da199c02e80591152002c25440b3801e0bb433382c3150e003c2de80b30b0102f605e80088517153c3758938803b0d2418d400f8ffe003c00cc91b0b71003e3ff8019115618541d7846d04a61c3c275854f003a24642f5800f1149006600c87fe81330ea409f40198c1e171c00c88530131006600c828a813322bc2dc4019813223e422b844b008622bc38785b90a9e24dc4cb8939088604e427684a90eae0edc00c409981320e44236870e813326c4304827d0b72232437c86e70132198a169c3a50296138205bc50107f9023e07780f1011e02da15ac75f0a3a1ddc2c68934855f005400888d30a0d0a6e1eb83d50011094e47c88fd074108de359869d11a22afa11ac8b30221056e27587af0a0e0e2c353412f825e056a0c0c3d1079e00242cf818084630c2c1a94087810e08c43d3895d07a20f3c1e58009085e061451987f08463021c4ae83d1079e0f2c0048673030a28ca043c0870d6d08a6239887c843f255c2e142178ffe122440a41f38ace1594270415d8082282c06f86db028a05720eec42909a505d621886f482b309cc1234121857217ac2f6884d0941047e3bb82f30a39013e2b9804f111d03ee07d810c8167153c17640a983e6292c40b4037906e0ce40d084eb0ebe047c33b803713a6192c2ae40938586153c543409186c6158429c402180161e02000c88510ea174c1df8aa10bb60f840ee812106f618dc31e804d0c9a1a0c3648091000202cc11880a902ea1a92000c00101260e54010409190ea0efc1f0837b0ba61a8418182fd0a9a02a4059809301221a9429b846a815321d41f0837b0152056430e420d80160802102c80d090a200a0f2c00b01ad078619e886300ee079206bc1e101ae1fd2100c80f102e150c40941f38fe60c0c40f41eb8ac6280a0f2c56503d5078606b89da83b300f407841bb94e2129c14c41b58c12111c13e85ca836305943bb41a58a9e22da0cfc31708a229041ff859f014e14240b98232830f279440b8481100105d626f84e70a9905660ec82270a9a13a4352414d829604fa0a0c05f0942276207cc3b701f215941c5857c80df01bc43f413f8016132209ec38d095104660ac89ec81f7255c08540f381ae04fc1f240d7877e0ef4401406f81b601bc146804101e604f407d85730652035c08c40fb851a01040a640f380de0a3402080b9018203cc0a0871101f60d641948573029b08644964141802a046207dc71106121e5c10f805e81f30cc41d9835680df03ec22680f9051a0ac4121829905ba263c0a381b500dd04fe4f28481102d04f6146804113da0d6c1ac815907061e5c0c3805e823300d408ac17f033206fa007c01d0a0a01dc102800f0af10076282839f0b06003e1a88386801723e400e800b0bfe1a4c48189bf10ee003a02ac157134d007647c800b0bfe240c00e89170982008c2b986e4803b002c2ff890310ee26fc02a86fe801723e4005801d0375027e17d83e2810f110421a879a80f30374544400b80160f4c03c801d06fe1edc08c8951002a11f2005c00b003a083a005c13d00f200740058087013e208c2fe85690dfe045408c82f7027d045641588270ba2002c3ff848f098e)) (q (ReplayFast.packedGroup 6 0x10842478973117505062d782a704b2181455188e68183019403180610096011c2a08a13057d021e07082850f2a01e63028770800f001c48d8790800f0124025806100c60194023822900f21e5400380a7010e01f403f84eb0c02056c12b86f50dc2195c0bc80f101821d9203cc007014e021c03e807f046a05042ff86070ee20b0c12282830eca03c432988750a621e1427582ff0f0201e40028779077e22e203cc0c701a601e20a0c235000e021c02480650096018c0238061028208a211ac25704ce09141618770828313ac053807d00fe0504370865701e21d9406084a10a0d05062e18535000a06943ba4007800e1e5412582c9059614c429a87850eea13ac0a04007800e08d43b2826b010e0124032804b00c6011c03086390ba2092c15082e30a82284c0004235810e08d43b8823912421e5211cc60704ce1bd4371862d11ce0a841388242846b0a0c55642298a621c62043c5bd0a621e14043827102b5088621a843d088210a43bc87750eca0c043be41938c0220520bbc00b0e99002605f844502ee29241fd873f0086002402f832b0325087619a831701a60ff408a80c7094209042f7421b83c617e20f9c85d0e9e093a0ddc0bb07f5064e1c2835482b3029c0ac418382a60994077415180d211441088317017e05943d7412f8a1205945034127819e043c052411b947206ea069c3150592034a08ac4ef0679034e18a818d04960c540c684a509420fd42858183067902de2508559018e17cc05b85a080f312842f74035814619fa000c5d700021264114819306a6175c0008499006a1e2c21b8368806b064c1a985d70002126401a878b06d100d610e87930c0a175c000849911f2080424482d9043a1e4c01a80af046900d62eb800104721262013c3c5097a034c2034001804e05540c983530002110421a842906c60da4097876704360f74093807909c100062eb800b04021214129821d0f26180c0c98353016a088401a836300020a1c020821b022a046c270824f076a2264194835a800308743c985d70016080424282530c0602d4110803506c60a1c0c983530b46000c0f988db08a611340a88369025e12c429187510f0a093c00080cf0d36042a01ac5d70016080424285a3043a1e4c31384b70069054610e87930bae002c100848504a6180c05a8221050e237a01ac5d7001608042428151043a1e4c30185a30326236c01a826902a6189c37a84b50dc21b8c17b86b50c5a018c26c81d709fd054610e87930c06175c00582530556168c100848b0bbe1bbc45181510dea107c0f9852303260d4c01381550b7a1d0c1d188a108520da43b3827b02b908c614382ec82a307cc29185d7004e168c10e87930c06002c12982ab0402122c2ef81550de61ad413485c106c60544269870713f5083619582308327175c1a18027041a064c24c42a584e218ca13fc72b0bbd08364e485d700160804106812f05b208743c9841f088e113c1b483630c0a0b1411cc91b04410836213819b06c608743c981f30bae18140a9833b041908a60cd8362843b175c0a2823b0931037606e82a5029a052422c417581760422006c32b061600320a2c20f0bae002c100848504a6184c0ba854104520eac1ce8145025e0f7410e856b0af5051625885a3080210a409f84d1028a1acc35888a3110a1bd42ef8257118d08a630980270a8208a20f9c02705b905d62eb823b0c02126206ec7dd013f0aec4d784e0806b15242a2881a804f26cc2eb800b0402094c01d812f0ac6009c24c842d0e4622343c985ff090a02d411086cd0a6a08e2014c1a10a3d009e2a083530052009c03b8565069e0ed42be8613127d009e1a98027065a0d42013c027006a07cc44884e0806b24f408b402786a60c8406e8035013e04bc2eb8029004e09fc2eb84990c0210a41b586f481bb0c841a9809f025e175c014802706c6037424c860102ea0dae36b88cf05a2083206ec09f025e246c110878b01b90cc61e2848510f6100a06ec2d906d20ef4247814f0d221bbc4e086cb0f2500d604f812f0bae00a4013803506420cc419680dd0f260dac1b1836d0932246c11082d9019e04bc2eb842b11f2080425983c5090a21ec202436d819e175c301843105e20f14106436b81b624bc44c40dd806a0cc404f814d10c900d649e80dd006a0d462b1874681bb24f40f9851f0e8e06a439d890a813f0ccc49e809f01ca037204fc5d700520ccc49e829b143e010c1b1802710d6107420c800506d212c420f844b0932180424788a10c4e1b64370879310ea1ad443f84d104420eac057809e8053158c01481a1116213cc278803504a900a60d0872d09c207cc014813f0c55064e2b7819285bb20642a188208453132c0aa41d9815e07620cdc60f13f103760f982dd01c503660cd8419082a037406c82288337167c0cd829a85ef0afc40d854b0c710afe2a385430e31009e15f8026825f20242a18804804f0d44013812f0472088413082f709310da63fe85430ff10d4e3f785430fd50d460978027103e1ef415f87d104c2126436888e285cf002c0c342bf825e184c12b8027025e21fc45a824d11e60afc2b48722857f10340a685fa825f095c15f87bd025e1f8a15fc25704720afc09787da857f08e412b85430fbe04be1338ab70931009e1a9823906c609943c9835306c608e412f822104d6126412b82e700ba) (q (ReplayFast.packedGroup 6 0x102c35186590d3621d401585c7083e26c439a852d0e82022c3c587310e8a01140c18739050a1cf2017c00b0e9a00c43ae82d10eba148c3a885bb00161d342958735009e1d84025875909c600ba025c5d30b460f1401680310bfe184c39e82d1085212cc24283310d360bc439c888504ae177c1508870805f16ec01780310095013e29187510a561cd429487410b76100401780310c16153c2f4844309b601243a284250206012e34f86c1121e1442024ca2903120c52023c6c10a21008e27784ed037500861ee82ce800f008404280810f2a01f43be804f00c2018c0248065008e012c03c822d00461e44003876900fe020c23185d3029e121426a842b0d661ac419c8691110a1dd43c780050ef2177c02280f3054205643b640858eca02043ca807d0efa013c030806300920194023804b00f208b40118791000e1da403f802101961dd4213833a8103008c070879080fb008c3c880070ed209f40118791110201f43b8804f00461e4400387690ef223e43c08481010a1dd4219808111761e1435986b1036a1a44442879502222a842e989c1014e0a84144876c810b008c4b3879081030184031804900ca011c02580790a4a08b203ec0230f22001c3388768809f008c3c882390bfe001c3b48605009e1dc203cc0230f22001c4a3876880df111418b81810e7d01b62cf82af053501562cf811e806713bc0dd40238046001c3b48033083e110421e843508521d943ba87790efa09ec1e5815c8067008c3b8860700de1db42d48081000e1da403e807f0b8601b437086e30962053c32b86b50c5a1df445d88e7006611fc150879505321c1c51c876501de03c406780af0ef20f2c1fe83f90be2168420e834b0109008e037876d0b520204003876900461df4043814f00da17fc30087950042088c151805500f21d92036c08100fe020c43485c28047021c003876904ea01bc3b685a9010201f403f80230f2a18042e186e1049e196c32b80cf00d9008e01183dd122d021e003876908521df438388ac80df001c3b4806500c6018402580470092024c043877100de1dd4060852f0e3103060038769010e232c3b8408781260204303808701061b8437186b50c5a239c15082a511e61de43be85c50041021e003876904de021c3038081069a170c3bc85a505261e12049c087000e1da4040807d00fe1d9406087851192029c07886570dc205043bc88a1069a1e5404987708183019403180610096011c02480c10a4608b20a7c4b30041050613782928183001c3668768810f22b404384290ef9021e20f80070ed209bc172829b044210f40ae87748103001c3b4825701021dc4134825d0eca1db4043841f085210f421a877d0eea1de400e815c810f02043b8860704ae000c03f80830042021c3be84b3046e135a043c0810ee209743b6826911e61d92040c0070ed2088c040876d04c61d9404387950c3201562fc80230bee015405ec3dd0131021e040876d0b5218040038769044601fc04186130bf20b7c01084b1054212142e98a4d0bbd020630980070ed2050c43f88b5108100761f6817f017d001e030806300920194023804b000e08b400e852b0f21007600e823880f301f403f80050ef20efc240843703b100ce15388e6803b08d4030806300920194023804b000e08b400e825704ca1d945218032803b00743b68605000e06b403c88e7054224ac5348165034606aa03cc60500c2018c0248065008e012c003822d0cfa1ad429687751392175c03f8083083e114417384d8803b1e3415382590c0a239c33c88850cf619b42eb806100c6012403280470096001c11685d102820afc4c4801d006714b43ba401d88fe067c47c8186800f0124032804b00c6011c03080070e3200742988790803b0b64024804b00c2018c0328047000e1c6431c807d00fe2ae4299877501c21e5415f85ab0066194c03c85c713722874433841f0efa1d943bc80f102b602bc00e407981c21e5416c861b12361dc40a0876c806703843ca8875110a00cc2ff861b123617743b882a70ed900ce070879513722874433877d0eca1de41de815b029e0076043876c800f00743c8800702e603843ca807909d6020403e807f0106158c55b89c90042146c12b841f090a065401984d880f31b2c03c401d803a14d43ba401d803a07aa019c66103650076196800709d606b405e8791123603042b1851b025e0594281801d0066063a060c86702a215c451a40bd89d603040d287950c02030451a830509d606943ca831706661df41968321000e06b4010871f078a059450380bd017e0fec1fe8229083e04b417880cf014903062758007122606b43bc80c10f2a153c145824100be07b449c424180b2063c0b2871e818313ac0038913065a05cc040807d01821db40c6818500be02f411488a10dbe18a40d9819500d108a612b8267048e0b043b840c189d6001c0b9808100fa098411486df0c5206cc0ca871e800f03043c88531000e1e12034c56300d108a613088a0800f0124032804b00c6011c030863901821e44003876d04c216a411487950ba213ac0bc8a130f5e150429a8775062e1de445086d9110a18042ee85db054212243978780845303043c8804900ca012c031804700c228f411440c1818208e607087948183001c3b682d9009201940258063008e018431c80c1028208d611d877082b7) (ReplayFast.packedGroup 6 0x1418b805307f6045435f407f806e168c04585a5103e001418b85bd0a2e01fc029808307f9014e029800480ff01fc23180370b460014222830d101a114c20f8093011616f428b835f08fe0e341f983eb092212b409686d50b46169440f85bd0a2e00142c2830903ba1acc34e824b05a22afc0c280868127022c2d185a5006e207c00283170b7a145c03f8463012602941fe838d0d2612b40968846814b001418b851700a7167c02980be8127145c0028083818e0c12004c0090a2e1a4c3cb86d4801317fc0028517010628d418b805d0126167c27684ef022a00241fe83fb070a114c02183570eae17e2049c8b70009022e2d18037000a169440f8a35104a16f428b80830a561ef2043c321019e02b40524083831628a201bc60b0106001401b808681130c5c52440878bd60af44438004810b0c642ac838e810716fc040c017000901fe005807f0b521f1c04080050b4a203c069876e810301fc2d485a5000a002c3e3880f01a60cd405b407f8b46002c40b407d89da13bc05c40798f4210c4402406b8002176a033c855022d019640584b300162052031c81112021fa2006c0610055001e003800d03f10186006861c809f0034003883e809b001c0068642809700340038066808b001c31f4031800e0132017c0070c7500b600386228057001c31b40218f7620742938822803b0ae4539813c801b00ac010802f0eba00343aa801d0e6209ac3668734803b00ac018801d0f321cf2015c021003a1cf4017875d001a1d5439c826112121cd2010c04f004200b4022804a804300bc3ae802b0ec2180401086d9110a168c4ef8176809f008436b88cf005e1d740018429009d012e0158761003a1cf401781450eb900860258735005e1d7401587610b4618042e1844100421cc2025c02d005e1d7401587610b4614c43a880450c0210a42e1402d809600b439a404b8e8200bc29a875c808b00bc3ae80310ece1d24006875509d60c7201bc55b062a1dea016c01d0e7a00344848754804300bc3ae800d0eaa10a4010402b803a1cf4151803080431d2421e803d0e810076017875d006200843b38003005600b4214804f0d46196400e873104d20d1a00ec02f0eba00c40108767000610a402786470dc20c1c39c80bf018a09c400e885f008a1cd2010c00d0eaa00c4017875d00c21cc4010825704ce097439a873903420be434a80ab10ba05fc01b84e0804300843a4804b005e1d7400184290c0e087c0274061809600bc030875c8043012c017875d00421cc4030c26900c50086006875500621124506806b0041012e017875d001a1d542d2895d0ea10116017875d0a621d4201dc4eb12262444197403180621d24006803b0ea900f6199844d01b100c62008745005e1d7400184250206191c3708031021a17fc006888d0ea900c6017875d001a1d5401e80310e7900f612b800d0eaa00bc3ae8909049e093439a81a704d61cc40f98037866e2262018c26704ba1cd43668738805f00b401880370e9200bc46780450e8a0ef4210803c808b00bc46780370e9200b4018800b0e9a0f14259840508561154398402f80961cf4346802f0e82002c14286110e9a1ce44338745008a1cc414885ce809f00b455f81768097012c3a28651001a1d540178741006e1d24015802d0842013c39c81290e62060c4a38734809f012c3a28651005e1d04016815f01161cc2025c651005e1d0401b8749005600b43c784550e6a1cc42158182805f00bc01b8749001a1d54015802d0062109c005860f156e1d3446a8257078a12cc39884050d46196407781530d961cf201ec405096605da017c02f03361cc2017c343006e03a4017825708b61732017c0370e921d14211804b0ea200bc1de800d0eaa00ac01680af01da00f4329865105f619ac46787af14ae05cc2c88212809703a401b87490e8a108c1de8343005600b4181803d015e1ce4299873508b621ca01bc0370ea2183c4dc8741009600344a38754809714cc39a40378c1e00dc13c873d04e61ce4006875505e61cc4016896d0e8a057c3298875078203843b0403782ee00343aa85cd148e1cc44408745083e00ac016804b0d2e196448d8739015e03b412f80370e69012e022802f92361ce2006c02f0e92012c00689b90e8214b44d88734809700343ae804b000a168c2d485a50ec21ce43a8821d00c1012e0178749009e1cc4517804f0e621d74025802f0e9209ec18d831f00c314a43a0404f8eba013c030873d00c700ac01684410c0e054c45385c280c314ac39a800d01d200bc3a482750262027a027c0e904c609a413587390e7a050c39a403384f60b92006c033001a1ce4307875d0a5214ac29187410e6a1d440c5828110e21e5c2a889ea8067183c3ae804b009e1d44006873900661d840c582b90c49013e30785230eb900ce307875d0a461cf400687390c1e1d74017874900661d4402787450e7a002c3a68489077e174c307875d0b46003439c85ff0a561cd40c5834d086a1b6443a888507c202242ed404f8c1e1d742918751001a1ce40a0804b8a561cd2019c26900950036307875d00161d34309860b0e7a1d84242825d0ba623ec37788a30c1e1d742ff85230ea216a4017874911d2170c4508731083e10f429587450e821cd43b386bf062e0034019404b91e61cc2017c02f0c1e002c3a683c50b7600b4018802f0966)))) (q (q (ReplayFast.packedGroup 6 0x1bd436b88cf0db222140018025019e101c2ca83bb108625741004025932612c4064880300a2205402080af0fb2035c3e38025102e0a9c0c9803b0dea1b6444289d3017e257406e880e804b014440b8193102a00ec37a86e10d6a1b5c46786d9110a21d438a87f7030e02c41e080d902160a3c012810711c203540ed864f0055035e3ec8051102a264c0648041015e205c0c9803b0dea1b5c46785a3100612c406b87f7030e042c31380cf02461e7a06bc6cd00be1eca057c60b1119024e14b808d815e0a7a044c1fb00ab14ec12884e706e60e5c02a836680fb203c03dc5231021017e02888150a6a14ac29887e9102201a4407403b80f600ec044880e8077014440a807b0f66099c3ec805f0562017c028881500f61ecc13387d904d61e7c0c982570b46175c0468247054a029c3fb865b100603cc46c803a80f7017c03d880f0316014440a825711961f64134879f00fa14f203dc25700a2205429189d51021017e02888150f8e097413082630f661e7c06b87d901c2114c049805f02ae01ea070c7d901c2014440a85290fd1035e028881504c61e7c12b865b00a2205413087b304ba1f6406b80e19212204206bc0d710061fdc028881504c21ecc12e87d90b46175c0c981871026094c27180e10dde177c15082230c260b7a070c0030d22167411781248077014440a87b303861e7c070826704c21f643e385350a561fa401d881081c3014440a86f5021a10b43fb852b0fd201a4408408d80a2205421a84410fee0e9c3cf4023862e008c18e4031900602342fe84b1006102364018051102a10a4115856301a620442fc8997064617fc3098571102e094c3f487d9054e02d412e82e308fe27940008317116e02942cf811b07f900c639187d900a2205418386e10d6a1b6444288a30c0e0c8421488130b521c542fb860b102e094c05a89d11086279424985410002151c0188a030d16204419183270fd200fc05284d7009f054c3cf404780a22054214881300061c5425884bb097217f42fc89970abe158c2ff8613102e094c40887d9054e0234271825d060e0fa402786df03fa011a06ec6ed102503662128603092e097417e86f506f6241436c406989d616840c0831703de1ebc06c834100d1036618b80bf030a1eba052c4530149034e2b48099029a05240f1851304a900763c1800b02420ae449c813d0bce007409b82870321032e00285e10016085a063c1f705ad012e02581ae80fb01f4124403388821c0c21e87a30fda0c7c019829a818711141bb40ab82360fe405583fa8183062451440ab871202ac256409f937e027a042c60f0bf2223404240bb8016094a05cc0830bf902de27683d50b4102be09583448127030c04940ab82722132052c317116e167c011409d868a093a049c28d0231010621480928033010414380190461024e2de882d0ece1c5c418841f0126027418b821107f601bc08080f5049d027617a87b08127024c2de882d0e2e20c420f809d00bd024e2de87171062010413d882d083e030c049810902660ffc185884f1131017e020827b00be13840ce81c1043203dc540409d8b7a1c5c4188041105a107c06d888b100e01bc082407b81b60c3a02fc04104f6027402f807b061602940cc889902e902960df81e70381027618983b306b9024e13d89ec811b09742d485c3016a1b8c2498495099a18b4016808b8552075c171408980a2205429887b280a3014448387b3101e149c4d9881080a3183c02840878dee178a028c5f9010a13ac23985f700a202640a689d3043502162fb83a90fba0372041c07700e604fa040c4eb0362141a03fc29f040e242a037c31706b20d741cd808d0c2e1afa02ac68500550126044806f09420122029c445041900de03b856903a5002602a80090a9e01540048005006e0b1c2f484a3062a07b40f48a290d5500de00480370bca24e201bc5ff006e01fc02987cf00aa00241af80050be20a8415e82b300160c6404287e1102a141428683ab0b3e13b4277817307fa0fdc05380bb083e1e9c12d8153046619bc35a84d708ca136203fc0e100110156004803700a603842d9405381020026004861f123616da004c07f000a024c2aa8141012600dc00287bb00121fc4296882312ba02fc1e581a700a90026049807f0aaa001400480c7022a0c1445b4009806e024c002807f0aaa020c22987a7088a0194405841f062e014c1fe847f013a06340c2849d102a021c282800909da0294269815301161f82052c5890b0a161c35986b10d3a1a84203812708d1021e23f80370aaa0d7c00285890b0a12441c686d5095a1f8433a812d02a6134c359869d0806021c203409d800a0c5c02983fd145212441254093920e08ec4e4807f000a111c22885af0c1e22bc3d587c10a5a1f2c27582b50ac604bc501831103c101fe01b8005105601fc41280930f0e1ef4296878b0fe5024e01b882b00fe209400284510fe614b448387bc80ff00dc415800500fe16dc40f809308a21fcc299891d0f79024e45f85b680ff00dc4158947123613ac00289c908a2111c15a812f062207ac0028451088e08ec30781e0806f00142de85a30b4a00dc28b881f00fe1fcc29a81410f79022e002826d12520c1404e88c90daa217c0458797017e0ff40fa83850afe06aa045c00506321e5c390805e80ff168c2d28037103e16f428b807f0107) (ReplayFast.packedGroup 6 0x33c05d80090dea168c36c86d7110a233c012820500190096067800b157e001a006c5df05420a642b4814709c10026042800b000e1c94413880b13e601941e287bf0d361a74350800f08d2119c00485470a6e1a944e8809700190076042841f0e2e20b423d80fd00d201ba00dc0850016005c1268257019e001c05d84b102960f7416984e10132039c47785f704ee09c407e80ff087617fc00d880b13e61f843e789c10dde1a743df89c308f5006e00580070176010437a86d7119e1efc3eb87c5040a02d2001c0850016001c4158003003a00942fe85f70bfe006c00881cf02d60f7412a824d0caa203407380cf04ee09c413d8abf0a2e255c01c401b804e095403f80270036021441584f90f7a09540d4852b1049006e01380250bfa007427083a5073a00a414b812b14060c1400d4029804a17f400e84e1073a009c00581d113ce016400d801301462572013c00b0032021406780250bee17fc2fe84b1003a20ac0058093040e093412b802705321cec1a2812d016e203431780fb01fe047440040278016024c103824d039600942fb85fd1396009c16682710142168427680e30105009e04280250bee002c03b8093040e272c3f1824d04ae033c2ff85fd096220ac02d8139056e0dbc28b80291132037c07f811d004d00a604284b11056002c3d480830c4e038c20980ad030d009e40680fb1001009600e8025004e00a454d890a8053002c1a2805902562b0a013c6af04a9009600e800b004a004614b8011053d009600e8209004715a4270401d801601cc011814b028e024c2fe85f9121600740b781688047095401185fd03c60524289402384aa008c08b816d02ca05ac14f811302f1008e2b1801503c617e4127825500e606ac2b8861304f606dc002850d05d6214200fc0850a4620aa00dc24f04aa06ac0dc857c800b02144158005035a1ea43f18269101a10c400187290016001c1e2869306120c342e186270dae1b8437184870906120446786570d6a18b40138407139a0b4426b80d10642008c4128901064a007c01f81d50d0e1a24345804d00c2192431a84e5032e071c0b1801b044e023a011c5630051001604280050a2e050420d401d82ce04d200cc90b068a016409588ea802f05ac04689e2801f2214350848513be00262c4800908cd00361b283610019001e00e8051102a005c3e380070032205c305809f10061dcc3fb8435001e1b5c46785950006011c201401d802e1f1c00c88170c16027c0184017802e1ecc0288815004a14ac4084017802e006440b826f133d005e053802f0fb2014440a801d0f3e09a40a980170fee10d4303868f0dc2195c07580cf0136093c11f8298803b005c00c801d102d005e00c8017102d007e01684f680331d4c003400f80a2205401787d904ba16a4303834d060e23a42e187f710061e7c21e805f0fd21ecc01e804900f9001e01187c700c6203c0078817004a204400c86d9110a014440a85a3005e1f64303803b0f3e001c0c385df0c4e0a842588297053217f404d879d053a165a003c03b0f3e008c3e38063101e003c40b80251022006436c888500a220542d1802f0fb2181c00385a1003e04541fe879d08fe177c31382a109621b744f0403b80461f1c031880f001e205c012881100321b8432b86d9110a00ec02888150b4600bc3ec860700f609c415086bd049e177c067847f030e013c0038056803f04542808788803300ec0288815005e1f64303834d003e1fdc20f843d0882015429587e90f3e00643d9400f80461f1c031800f101d01ee13880b3013a0a6200ec60b0039018e0288815004a01ea003c007017d013e01787d900a2205405380c50f3e110449940238046205c022c60b132e027c06985f68047204c031802f0fb2014440a8607004a2044040880f008a0c1c00f88e910061d9c20f843d0f3e008c3f44045805e1f64153802510220204407806300a2205412e86070e2a1b6437188850c5a262442182ad092615042a380450cd214a429587e902fa0294027408180a2148c40a40638bae014440a802f0fb2181c3fb8187086a02d202ac051102a10f4020842901861fa2017c02f0c261c8c06985f8805f184c10789bf07b900ae23f83f7030d007e028881500761bd2003c81302c2014440a80030e2a0eec1e5876700821dcc40b82530b4600ec0c986f50db21b5c44288cf015e1f6402a84950926001c203840300c6177442182a9005600bc32f801f0102203a00fc6bb00a22054001871509ba1a9404a806105d213ec02f801e810302bc3ec8051102a0f2c0208773102e064c01d86f50db22214129806310861f1c2d185dd0542167c14e818507e21422031c71500a220540b088130ece0f2c0208773102e094c01d8193015e1f6402a80070dea1b5c46783bb0b3e00542a08201116e02040314007897212ec0034055815e1f640288815079601043b98817032600ec37a86d9110a168c129859f102601ac2ed893b1382150415087c7053a06141f8850a800f1bd4371862d0db21b1424a8493099a022c0158665009a02c42ec808905aa001c0e48054811307fc04440b1818e0fa2057c0af0962083a057c051102a0f2c0208773102e064c01d86f50dae233c3b383bb0006101c20188e500621f1a008c12b002100963658993096203244018051102a010405787d901ae1f1c40b81930076)) (q (ReplayFast.packedGroup 5 0x6400b824d00220a642ff82a104ae00340b785a1000a071400180bb003e09c405085fd0abe005427080e512b21d9c0008214803f021400580090032005c126801105320b6c006816f0b4200140b38003052a036c0b880158ec60552008c00b0012006400b824d001a05bc2d0800502ce07340018147068a05c453d85690bfa02841ce8277006d0016002801505310016427827b014217e42ff85fd0abe095c005801711da00340b781c502ce000c05d82a1002203944ac801b0ece0014000c00105c601e421886c30f49006e042882b104e1b0c40e4015909e09ec05085fd0016005c006816f02ce051c008c56902e100260048003049e09bc44482550332006c0dc801103c60f740698015027d006e53d89e71289004604288890d26093c13d826f04aa068412b80030c3e002c00385fd0abe15a4270813b003600044ef86ef1146007441e8010803b1bd43a185230065006e40f801f1049004604286930c3e002c00380bb1056209c40e849910461f844f987a70bba1b0c0a986f104fe1b1c0fd80910095002612a800b003600240b58011053e05242fe85710bf100260428003003629ec2a0824f04ae095430f800b000e02ec48581ab13ce043c0048563111a1b2c14b85a10bfa17fc2ba81f1054212c40f183dd027e09c411f86bd14da010c37e80f903ca061c06684690d52197434888a30de602a437a80ca8037095400d85a102da06ac2788515022e17f4393839d0d9624fc2be401b810a000c00481550041002600589d31216028c00d81d1052e04ac004401b93a6002c02c80098026078c4c940038012095400189e3052e081c4f381d100ba01640ef8255003a01c42cf84ed00ce13842b485fd002b0e742be400380120954001816b040e06f2001c29f0256002412a800300160c1400d8023004a00741ee801513a60594008850d00ea01b420e841706960cfa012c0030012006c0958305049e095403b871d0416080c14d80270afa14341c18025044a0d2420c4027847a021a012c38312e20892011c2550046007410580b88047095427782ae803b06ac2b18a030bfa0e940f18726803702140958305021e0a841278255001602ec27c81a104de09ec4448199036e145c2868693059a0bec00d8717003a02fc060845f01550076005800713ca07942ef86ef0dd21a4434083e113ea11a200dc3dd0536105c2fe841d069615a41dc40098016024c004800b003608242fe808301c610444ca401b9216074402c83448013002c00681cf001100361b880108013000c00d85fd001203940114009810a002c00b824d0006006c2fe85f90ac617fc00e843b0016005c126825702c2) (q (ReplayFast.packedGroup 3 0x4039800504aa1c7410381a9052e0a7c01a812b002500160428001137e17fc001861f001602ec04982070412073c12685fd04ae12c400280e305c2037c14d85a1081e0bbc003802b001201ac0aa86ef02f6228c00e4009810a000c30f87a90c4e1f8c4768214800f021400180010016024c0e7800501c608242fe80df096226fc2ff8007017620ac24c87a713e6003c35887230fc2054c4b2875b09a61ffc1d580530e650016000800b0126082405c4001801200042fb85f9029602f2000c08500220a64150800900160064006816f0b4200140e28017000617fc000801b0abe17f41ee814d0a420082000c00b0012) (ReplayFast.packedGroup 0 0x2280030016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2223612 : (runProg 6 (evenMask 217) (s2223612,get4 s2223612 0) p2223612).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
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
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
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
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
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
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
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
  intro h48 h52 h91 h93 h117 h120 h122 h127
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u29 := (R u93 Z1428 93)
  have u95 := (R u127 (R u93 (R u91 Z1573 91) 93) 127)
  have u112 := (R u48 Z2435 48)
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u127 (R u121 (R u91 Z3038 91) 121) 127)
  have u125 := (R u127 (R u121 (R u93 Z3144 93) 121) 127)
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u93 (R u91 Z1255 91) 93) 121)
  have good : Claims4 f s2223612 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z4121,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u71 Z1139 71),Z2170,(R u48 Z3276 48)⟩,⟨(R u7 (R u6 Z318 6) 7),Z1412,(R u48 Z2330 48),Z3620⟩,⟨Z567,Z1701,Z2577,Z3902⟩,⟨Z875,(R u70 Z1941 70),(R u120 (R Z2910 u116 116) 120),Z3997⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z4153 u117 117),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u120 Z1204 120),(R u48 Z2224 48),Z3319⟩,⟨(R u65 Z409 65),Z1481,Z2365,Z3722⟩,⟨(R u6 Z650 6),Z1746,(R Z2646 u123 123),(R Z3929 u117 117)⟩,⟨(R u91 Z933 91),(R u71 Z1997 71),(R (R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123) u125 125),Z4025⟩⟩,⟨⟨Z187,Z1312,(R u48 Z2242 48),Z3380⟩,⟨Z459,Z1519,(R u127 Z2422 127),Z3789⟩,⟨(R u71 Z714 71),Z1798,Z2753,Z3955⟩,⟨(R Z1002 u116 116),(R u57 Z2072 57),(R u52 Z3072 52),Z4051⟩⟩,⟨⟨(R u7 Z285 7),Z1390,(R Z2275 u112 112),Z3510⟩,⟨(R u91 Z512 91),(R Z1636 u95 95),(R u57 Z2497 57),Z3863⟩,⟨Z792,Z1860,Z2818,Z3975⟩,⟨(R u70 Z1089 70),Z2138,Z3183,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4127 u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u71 Z1152 71),Z2194,(R u127 Z3291 127)⟩,⟨(R u71 (R u70 Z344 70) 71),Z1416,Z2335,Z3690⟩,⟨Z577,Z1720,(R (R Z2591 u116 116) u122 122),Z3914⟩,⟨Z884,(R u70 Z1949 70),(R u57 Z2917 57),Z4003⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z4160 u117 117),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u57 Z1226 57),(R u48 Z2229 48),Z3335⟩,⟨Z431,Z1496,(R Z2377 u112 112),Z3737⟩,⟨(R u70 Z664 70),Z1773,(R u52 Z2655 52),Z3935⟩,⟨(R u91 Z942 91),(R u71 Z2004 71),(R u57 Z2950 57),Z4030⟩⟩,⟨⟨(R u6 Z256 6),(R (R Z1319 u89 89) u122 122),Z2253,Z3413⟩,⟨Z468,Z1525,(R Z2430 u112 112),Z3817⟩,⟨(R u71 Z727 71),Z1826,Z2770,Z3959⟩,⟨(R (R Z1025 u5 5) u29 29),(R u57 Z2080 57),(R (R (R Z3100 u116 116) u122 122) u123 123),Z4056⟩⟩,⟨⟨(R u71 Z301 71),Z1394,Z2299,Z3550⟩,⟨Z527,(R u1 Z1644 1),(R u57 Z2506 57),Z3873⟩,⟨(R u65 Z828 65),Z1883,(R u127 (R u120 Z2840 120) 127),Z3981⟩,⟨(R u70 Z1097 70),Z2143,(R (R Z3205 u122 122) u125 125),Z4104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4134,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1168,Z2209,(R u127 Z3297 127)⟩,⟨(R u1 Z373 1),Z1420,(R u48 Z2342 48),Z3710⟩,⟨(R (R Z601 u5 5) u29 29),Z1727,Z2620,Z3919⟩,⟨Z894,(R u7 Z1962 7),(R u57 Z2922 57),Z4009⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1275,Z2233,Z3351⟩,⟨Z440,(R u93 Z1508 93),Z2382,Z3759⟩,⟨(R u70 Z673 70),Z1778,(R u52 Z2662 52),Z3943⟩,⟨(R u52 Z970 52),(R Z2034 u56 56),(R u57 Z2954 57),Z4038⟩⟩,⟨⟨(R u70 Z272 70),(R (R u91 (R Z1372 u89 89) 91) u123 123),Z2263,Z3432⟩,⟨Z478,Z1587,(R u48 Z2456 48),Z3835⟩,⟨(R u48 Z755 48),Z1836,(R u120 Z2791 120),Z3965⟩,⟨(R (R Z1053 u69 69) u117 117),(R u121 Z2100 121),(R u57 Z3110 57),Z4061⟩⟩,⟨⟨(R u71 Z310 71),(R u91 Z1404 91),Z2315,Z3570⟩,⟨Z553,(R u65 Z1679 65),(R u121 Z2528 121),Z3877⟩,⟨(R Z840 u89 89),(R u6 Z1909 6),(R u120 Z2887 120),Z3989⟩,⟨(R u70 Z1103 70),Z2152,(R (R Z3209 u122 122) u125 125),Z4110⟩⟩⟩,⟨⟨⟨⟨Z35,Z4147,Z35,Z35⟩,Z1194,(R Z2220 u123 123),(R u120 Z3305 120)⟩,⟨(R u65 Z396 65),(R (R (R u93 (R Z1477 u89 89) 93) u95 95) u125 125),Z2360,Z3716⟩,⟨(R u93 Z622 93),Z1736,(R (R Z2641 u116 116) u123 123),Z3925⟩,⟨(R u91 Z926 91),(R u7 Z1978 7),(R u57 Z2927 57),Z4020⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1293,Z2237,Z3373⟩,⟨Z450,(R u93 Z1514 93),(R u48 Z2387 48),Z3764⟩,⟨(R u70 Z679 70),Z1786,Z2721,Z3947⟩,⟨Z982,(R Z2059 u112 112),(R u57 Z3002 57),(R Z4043 u117 117)⟩⟩,⟨⟨(R u70 Z277 70),Z1386,(R Z2270 u112 112),Z3439⟩,⟨Z504,Z1624,(R u48 Z2461 48),Z3859⟩,⟨Z777,(R Z1849 u116 116),Z2796,(R Z3969 u117 117)⟩,⟨(R u6 Z1074 6),(R u121 Z2107 121),Z3178,Z4093⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u91 Z1408 91),(R Z2326 u125 125),Z3615⟩,⟨Z557,Z1687,Z2547,Z3897⟩,⟨Z860,(R u6 Z1923 6),(R u120 (R Z2906 u116 116) 120),Z3993⟩,⟨(R u7 Z1120 7),(R Z2166 u122 122),(R u127 (R (R (R Z3260 u95 95) u123 123) u125 125) 127),Z4116⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4123,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u71 Z1142 71),Z2191,Z3277⟩,⟨(R u7 (R u6 Z319 6) 7),Z1413,(R u48 Z2331 48),Z3641⟩,⟨Z569,Z1707,Z2586,Z3904⟩,⟨Z878,(R u70 Z1944 70),(R u120 (R Z2911 u116 116) 120),Z3998⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4155,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u120 Z1207 120),Z2225,Z3320⟩,⟨(R u65 Z412 65),Z1492,Z2372,Z3724⟩,⟨(R u6 Z651 6),Z1754,(R u52 Z2649 52),(R Z3930 u117 117)⟩,⟨(R u91 Z935 91),(R u71 Z1999 71),(R u57 Z2947 57),Z4026⟩⟩,⟨⟨Z188,(R Z1316 u89 89),Z2243,Z3382⟩,⟨Z460,Z1520,(R u127 Z2424 127),Z3801⟩,⟨(R u71 Z717 71),Z1799,Z2758,Z3956⟩,⟨(R Z1003 u116 116),(R u57 Z2074 57),Z3075,Z4052⟩⟩,⟨⟨(R u7 Z286 7),Z1391,Z2276,Z3512⟩,⟨(R u91 Z516 91),(R Z1637 u95 95),(R u57 Z2499 57),Z3864⟩,⟨Z814,Z1866,(R u127 (R u120 Z2837 120) 127),Z3976⟩,⟨(R u70 Z1091 70),Z2139,Z3184,Z4100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4129,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u71 Z1155 71),Z2196,(R u127 (R u120 Z3292 120) 127)⟩,⟨(R u71 (R u70 Z345 70) 71),Z1417,Z2339,Z3696⟩,⟨Z578,Z1721,(R Z2592 u122 122),Z3916⟩,⟨Z886,(R u70 Z1950 70),(R u57 Z2918 57),Z4004⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4165,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1269,(R u48 Z2230 48),Z3337⟩,⟨Z433,Z1497,(R Z2378 u112 112),Z3739⟩,⟨(R u70 Z667 70),Z1774,(R u52 Z2656 52),Z3936⟩,⟨Z947,Z2011,(R u57 Z2951 57),Z4032⟩⟩,⟨⟨(R u6 Z257 6),(R (R Z1320 u89 89) u122 122),Z2257,Z3415⟩,⟨Z469,Z1526,(R u48 Z2436 48),Z3823⟩,⟨(R u71 Z730 71),Z1827,Z2771,Z3960⟩,⟨(R u93 Z1032 93),(R u121 Z2093 121),(R (R Z3101 u122 122) u123 123),Z4057⟩⟩,⟨⟨(R u71 Z302 71),Z1395,Z2301,Z3564⟩,⟨Z550,(R u65 Z1670 65),(R u121 Z2516 121),Z3874⟩,⟨(R u65 Z830 65),Z1889,(R u127 (R u120 Z2841 120) 127),Z3982⟩,⟨(R u70 Z1099 70),Z2144,(R (R Z3206 u122 122) u125 125),Z4106⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4135 u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1174,Z2214,(R u127 (R u120 Z3299 120) 127)⟩,⟨(R u1 Z376 1),Z1421,(R u48 Z2343 48),Z3712⟩,⟨(R u93 Z609 93),Z1730,Z2632,Z3920⟩,⟨Z896,(R u7 Z1965 7),(R u57 Z2923 57),Z4010⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1290,(R u48 Z2234 48),Z3352⟩,⟨Z442,(R u93 Z1511 93),(R u48 Z2383 48),Z3760⟩,⟨(R u70 Z674 70),Z1780,(R u52 Z2663 52),Z3944⟩,⟨Z972,Z2038,(R u57 Z2955 57),Z4039⟩⟩,⟨⟨(R u70 Z273 70),(R (R (R u91 Z1373 91) u95 95) u123 123),Z2264,Z3433⟩,⟨Z481,Z1610,(R u48 Z2458 48),Z3837⟩,⟨(R u48 Z758 48),(R Z1846 u116 116),(R u120 Z2792 120),Z3966⟩,⟨(R u6 Z1060 6),(R u121 Z2102 121),(R u57 Z3111 57),Z4090⟩⟩,⟨⟨(R u71 Z311 71),(R u91 Z1405 91),Z2317,Z3602⟩,⟨Z554,(R u65 Z1681 65),(R u121 Z2529 121),Z3878⟩,⟨Z845,(R u6 Z1914 6),(R u120 Z2895 120),Z3990⟩,⟨Z1110,Z2156,(R u127 Z3245 127),Z4111⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z4148 u117 117),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u120 Z1196 120),(R Z2221 u123 123),(R u120 Z3308 120)⟩,⟨(R u65 Z399 65),(R (R (R u93 Z1478 93) u95 95) u125 125),Z2361,Z3718⟩,⟨(R u93 Z625 93),Z1741,(R (R Z2642 u116 116) u123 123),Z3926⟩,⟨Z928,(R u71 Z1991 71),(R u57 Z2928 57),Z4021⟩⟩,⟨⟨Z141,Z1295,Z2239,Z3375⟩,⟨Z451,(R u93 Z1516 93),(R u48 Z2389 48),Z3776⟩,⟨Z686,Z1789,Z2722,Z3948⟩,⟨Z998,Z2064,(R u57 Z3013 57),Z4045⟩⟩,⟨⟨(R u70 Z278 70),Z1387,(R Z2271 u112 112),Z3445⟩,⟨(R u91 Z506 91),Z1626,Z2488,Z3860⟩,⟨(R Z787 u112 112),(R Z1850 u116 116),Z2797,(R Z3970 u117 117)⟩,⟨(R u6 Z1076 6),(R u121 Z2109 121),Z3179,Z4095⟩⟩,⟨⟨Z315,(R u91 Z1409 91),(R Z2327 u125 125),Z3616⟩,⟨Z560,Z1693,Z2566,Z3898⟩,⟨Z863,(R u6 Z1924 6),(R u120 (R Z2907 u116 116) 120),Z3994⟩,⟨(R u7 Z1124 7),(R Z2167 u122 122),(R u127 (R (R Z3261 u95 95) u125 125) 127),Z4117⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4125,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u71 Z1146 71),Z2192,(R u48 Z3280 48)⟩,⟨(R u71 (R u70 Z342 70) 71),Z1414,(R u48 Z2332 48),Z3661⟩,⟨Z574,Z1710,(R (R Z2588 u116 116) u122 122),Z3906⟩,⟨Z880,(R u70 Z1946 70),(R u57 Z2914 57),Z4001⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4156,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1210,Z2226,Z3331⟩,⟨(R Z417 u89 89),Z1493,Z2374,Z3733⟩,⟨(R u6 Z653 6),Z1760,(R u52 Z2650 52),Z3933⟩,⟨Z937,(R u71 Z2002 71),(R u57 Z2948 57),(R Z4027 u117 117)⟩⟩,⟨⟨Z189,(R (R Z1317 u89 89) u122 122),Z2251,Z3384⟩,⟨Z463,Z1522,(R u127 Z2425 127),Z3803⟩,⟨(R u71 Z721 71),Z1800,Z2761,Z3957⟩,⟨Z1004,(R u57 Z2076 57),Z3097,Z4053⟩⟩,⟨⟨(R u7 Z287 7),Z1392,Z2278,Z3517⟩,⟨(R u91 Z519 91),(R Z1638 u95 95),(R u57 Z2503 57),Z3866⟩,⟨(R u65 Z821 65),Z1869,(R u120 Z2838 120),Z3979⟩,⟨(R u70 Z1093 70),Z2140,Z3200,Z4102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4130,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1158 u95 95),Z2201,(R u127 Z3294 127)⟩,⟨Z368,Z1418,(R u48 Z2340 48),Z3707⟩,⟨Z579,Z1722,(R (R Z2593 u116 116) u122 122),Z3917⟩,⟨Z889,(R u70 Z1951 70),(R u57 Z2919 57),(R Z4005 u117 117)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1270,Z2231,Z3339⟩,⟨Z434,Z1500,(R Z2379 u112 112),Z3756⟩,⟨(R u70 Z668 70),Z1775,(R u52 Z2657 52),Z3940⟩,⟨Z951,(R u48 Z2016 48),(R u57 Z2952 57),Z4035⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R (R (R u91 (R Z1370 u89 89) 91) u95 95) u123 123),Z2258,Z3417⟩,⟨Z472,Z1533,(R u48 Z2439 48),Z3830⟩,⟨(R u48 Z749 48),Z1829,(R Z2776 u56 56),Z3961⟩,⟨(R u93 Z1035 93),(R u121 Z2096 121),(R (R (R Z3102 u116 116) u122 122) u123 123),(R Z4058 u117 117)⟩⟩,⟨⟨(R u71 Z303 71),(R u91 Z1402 91),Z2303,Z3566⟩,⟨Z551,(R u65 Z1673 65),(R u121 Z2522 121),Z3875⟩,⟨(R u65 Z834 65),(R (R Z1901 u69 69) u117 117),(R u127 Z2849 127),Z3983⟩,⟨(R u70 Z1100 70),Z2145,(R (R Z3207 u122 122) u125 125),Z4107⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4137,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1186 u56 56),(R Z2217 u123 123),(R u120 Z3301 120)⟩,⟨(R u1 Z382 1),Z1427,(R u48 Z2345 48),Z3713⟩,⟨(R u93 Z616 93),Z1731,Z2633,Z3921⟩,⟨Z898,(R u7 Z1967 7),(R u57 Z2924 57),Z4011⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1291,(R u48 Z2235 48),Z3359⟩,⟨Z443,(R u93 Z1512 93),(R u48 Z2384 48),Z3762⟩,⟨(R u70 Z676 70),Z1783,(R u52 Z2667 52),Z3945⟩,⟨Z978,(R u120 Z2043 120),(R u57 Z2956 57),Z4041⟩⟩,⟨⟨(R u70 Z274 70),(R (R (R u91 (R Z1374 u89 89) 91) u95 95) u123 123),Z2265,Z3434⟩,⟨(R Z495 u27 27),Z1612,(R u48 Z2459 48),Z3854⟩,⟨Z768,Z1847,(R u120 Z2793 120),Z3967⟩,⟨(R u6 Z1069 6),(R u121 Z2104 121),(R u57 Z3122 57),Z4091⟩⟩,⟨⟨(R u71 Z312 71),(R u91 Z1406 91),(R Z2323 u125 125),Z3611⟩,⟨Z555,(R u65 Z1682 65),(R Z2537 u117 117),Z3879⟩,⟨Z847,(R u6 Z1918 6),(R u120 Z2900 120),Z3991⟩,⟨(R u7 Z1113 7),Z2161,(R u127 (R (R Z3258 u123 123) u125 125) 127),Z4113⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4150,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u120 Z1198 120),(R Z2222 u123 123),Z3317⟩,⟨(R u65 Z403 65),(R (R u93 (R Z1479 u89 89) 93) u125 125),Z2362,Z3719⟩,⟨(R Z628 u69 69),Z1742,(R (R Z2644 u116 116) u123 123),Z3927⟩,⟨(R u91 Z929 91),(R u71 Z1993 71),(R u57 Z2929 57),Z4022⟩⟩,⟨⟨Z161,Z1306,(R u48 Z2240 48),Z3376⟩,⟨Z453,(R u93 Z1517 93),Z2395,Z3780⟩,⟨(R u7 Z691 7),Z1794,Z2723,Z3953⟩,⟨(R Z1000 u116 116),(R u57 Z2067 57),Z3052,Z4046⟩⟩,⟨⟨(R u70 Z279 70),Z1388,(R Z2272 u112 112),Z3477⟩,⟨Z507,(R Z1634 u95 95),(R u57 Z2493 57),Z3861⟩,⟨(R Z789 u112 112),(R Z1851 u116 116),(R Z2804 u117 117),Z3973⟩,⟨(R u6 Z1077 6),Z2112,Z3180,Z4096⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u91 Z1410 91),(R Z2328 u125 125),Z3618⟩,⟨Z561,Z1695,Z2573,Z3900⟩,⟨Z866,(R u70 Z1938 70),(R u120 (R Z2908 u116 116) 120),Z3995⟩,⟨(R u7 Z1127 7),(R Z2168 u122 122),(R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127),(R Z4118 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4126,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u71 Z1148 71),Z2193,(R u48 Z3283 48)⟩,⟨(R u71 (R u70 Z343 70) 71),Z1415,(R u48 Z2333 48),Z3689⟩,⟨Z575,Z1716,(R (R Z2589 u116 116) u122 122),Z3908⟩,⟨Z882,(R u70 Z1947 70),(R u57 Z2915 57),Z4002⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z4159 u117 117),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u57 Z1225 57),(R u48 Z2228 48),Z3333⟩,⟨Z421,Z1494,(R Z2376 u112 112),Z3735⟩,⟨(R u70 Z661 70),Z1763,(R u52 Z2651 52),Z3934⟩,⟨(R u91 Z939 91),(R u71 Z2003 71),(R u57 Z2949 57),Z4029⟩⟩,⟨⟨(R u6 Z255 6),(R (R Z1318 u89 89) u122 122),Z2252,Z3388⟩,⟨Z466,Z1523,(R u127 Z2427 127),Z3806⟩,⟨(R u71 Z723 71),Z1801,Z2762,Z3958⟩,⟨Z1005,(R u57 Z2078 57),(R (R (R Z3099 u116 116) u122 122) u123 123),Z4054⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z1393,Z2297,Z3546⟩,⟨Z522,Z1639,(R u57 Z2505 57),Z3868⟩,⟨(R u65 Z824 65),(R Z1874 u5 5),(R u120 Z2839 120),Z3980⟩,⟨(R u70 Z1095 70),Z2141,Z3204,Z4103⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4133,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1163,Z2203,(R u127 (R u120 Z3295 120) 127)⟩,⟨(R u1 Z370 1),Z1419,(R u48 Z2341 48),Z3708⟩,⟨Z580,Z1725,Z2594,Z3918⟩,⟨Z892,Z1952,(R u57 Z2921 57),(R Z4006 u117 117)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1272,Z2232,Z3341⟩,⟨Z437,(R Z1502 u29 29),(R Z2381 u112 112),Z3758⟩,⟨(R u70 Z670 70),Z1777,(R u52 Z2661 52),Z3942⟩,⟨(R u52 Z964 52),(R u48 Z2022 48),(R u57 Z2953 57),Z4036⟩⟩,⟨⟨(R u70 Z271 70),(R (R (R u91 (R Z1371 u89 89) 91) u95 95) u123 123),Z2259,Z3422⟩,⟨Z474,(R (R (R Z1560 u27 27) u29 29) u63 63),(R u48 Z2442 48),Z3833⟩,⟨Z751,Z1830,(R u120 Z2790 120),Z3962⟩,⟨(R u93 Z1041 93),(R u121 Z2098 121),(R (R Z3103 u116 116) u123 123),Z4060⟩⟩,⟨⟨(R u71 Z309 71),(R u91 Z1403 91),Z2306,Z3569⟩,⟨Z552,(R u65 Z1676 65),(R u121 Z2523 121),Z3876⟩,⟨(R u65 Z837 65),(R (R Z1902 u69 69) u117 117),(R u127 Z2850 127),Z3984⟩,⟨(R u70 Z1102 70),Z2148,(R Z3208 u125 125),(R Z4108 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4138,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u120 Z1193 120),(R Z2219 u123 123),Z3303⟩,⟨(R u1 Z385 1),(R (R (R u93 (R Z1476 u89 89) 93) u95 95) u125 125),Z2346,Z3715⟩,⟨(R u93 Z618 93),Z1733,Z2639,Z3922⟩,⟨Z911,(R u7 Z1973 7),(R u57 Z2925 57),Z4012⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1292,(R u48 Z2236 48),Z3372⟩,⟨Z446,(R u93 Z1513 93),(R u48 Z2386 48),Z3763⟩,⟨(R u70 Z677 70),Z1784,Z2706,Z3946⟩,⟨Z979,(R u120 Z2049 120),(R u57 Z3001 57),Z4042⟩⟩,⟨⟨(R u70 Z276 70),Z1375,Z2269,Z3437⟩,⟨(R u91 Z503 91),Z1613,(R u48 Z2460 48),Z3858⟩,⟨Z771,(R Z1848 u116 116),(R u120 Z2794 120),Z3968⟩,⟨(R u6 Z1073 6),(R u121 Z2106 121),Z3158,Z4092⟩⟩,⟨⟨(R u71 Z313 71),(R u91 Z1407 91),(R Z2325 u125 125),Z3613⟩,⟨Z556,(R u65 Z1684 65),Z2541,Z3881⟩,⟨Z856,(R u6 Z1920 6),(R u120 Z2901 120),Z3992⟩,⟨(R u7 Z1118 7),(R Z2164 u122 122),(R u127 (R (R (R Z3259 u95 95) u123 123) u125 125) 127),Z4114⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4151,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1200,Z2223,Z3318⟩,⟨(R u65 Z405 65),(R (R (R u93 (R Z1480 u89 89) 93) u95 95) u125 125),Z2363,Z3721⟩,⟨(R u6 Z647 6),Z1744,(R (R Z2645 u116 116) u123 123),Z3928⟩,⟨Z931,(R u71 Z1994 71),(R u121 Z2942 121),Z4023⟩⟩,⟨⟨Z164,Z1307,(R u48 Z2241 48),Z3378⟩,⟨Z457,Z1518,(R u127 Z2420 127),Z3787⟩,⟨(R u7 Z706 7),Z1795,Z2724,Z3954⟩,⟨(R Z1001 u116 116),(R u57 Z2070 57),(R u52 Z3060 52),Z4050⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z1389,(R Z2274 u112 112),Z3491⟩,⟨(R u91 Z510 91),(R Z1635 u95 95),(R u57 Z2496 57),Z3862⟩,⟨(R Z790 u112 112),Z1852,Z2806,Z3974⟩,⟨(R u70 Z1086 70),Z2117,Z3181,(R Z4097 u117 117)⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u91 Z1411 91),Z2329,Z3619⟩,⟨Z563,Z1698,Z2574,Z3901⟩,⟨Z873,(R u70 Z1940 70),(R u120 Z2909 120),Z3996⟩,⟨(R u7 Z1130 7),(R Z2169 u122 122),Z3264,Z4120⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2223612 ok2223612)
