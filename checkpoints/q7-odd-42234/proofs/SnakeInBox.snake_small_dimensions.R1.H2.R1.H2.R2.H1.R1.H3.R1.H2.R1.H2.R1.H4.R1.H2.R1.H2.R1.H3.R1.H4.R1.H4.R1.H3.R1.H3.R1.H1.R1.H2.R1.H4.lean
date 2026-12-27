import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s2463847 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 105565599039546) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11879702695) (lf 101553901350691461298487312) (lf 132507192107217)) (node (node (lf 663569) (lf 128658162139236) (lf 663569) (lf 663569)) (lf 35737953542169) (lf 123709622493337) (lf 8389533761)) (node (lf 102814874558611) (lf 12953575599) (lf 123710025212121) (lf 16107217008)) (node (lf 125906229469349) (lf 3837319128084159971336) (lf 131957033566376) (lf 16107044881))) (node (node (node (lf 1122437) (lf 123158187999296) (lf 1122437) (lf 1122437)) (lf 106114751783081) (lf 5704933395) (lf 958547)) (node (lf 46732801155093) (lf 105565532782744) (lf 120960977551514) (lf 3178765)) (node (lf 14832345243) (lf 7121298999747529801888) (lf 7181492323) (lf 13422362631)) (node (lf 3837174995301750325284) (lf 8560262142083443769480) (lf 68727060930667) (lf 125354526933016))) (node (node (node (lf 110512261243017) (lf 138551887888456) (lf 110512261243017) (lf 110512261243017)) (lf 3691405331) (lf 120960776315076) (lf 7852433461)) (node (lf 1237015) (lf 68723839311925) (lf 121510733455517) (lf 3162443)) (node (lf 12819095703) (lf 55531042021443) (lf 129757741613220) (lf 16107044871)) (node (lf 58827831877675) (lf 5167996997) (lf 139104127639725) (lf 11275124776))) (node (node (node (lf 385041) (lf 983126) (lf 385041) (lf 385041)) (lf 279253966913945638) (lf 48934106603545) (lf 4612235521360850026556)) (node (lf 119307817394327) (lf 139101174472877) (lf 1826911) (lf 11275378728)) (node (lf 11208532131) (lf 8412670172895966150788) (lf 66527500754985) (lf 12886089792)) (node (lf 11879686315) (lf 6375989319) (lf 62129856897103) (lf 131953475846196)))) (node (node (node (node (lf 1204359) (lf 119859250413626) (lf 1204359) (lf 1204359)) (lf 12819226795) (lf 132505178595529) (lf 132507191877809)) (node (node (lf 1712273) (lf 15704342630) (lf 1712273) (lf 1712273)) (lf 66524279119897) (lf 123159866671256) (lf 8120967233)) (node (lf 120407194820755) (lf 864796144299262110) (lf 123710025113761) (lf 16912523388)) (node (lf 8412526040113556504708) (lf 128107668906183) (lf 4501501009324950700106) (lf 16912449553))) (node (node (node (lf 1105927) (lf 131954281152576) (lf 1105927) (lf 1105927)) (lf 132503030833321) (lf 1744981) (lf 811091)) (node (lf 99516071190675) (lf 105016045559963) (lf 68725987057755) (lf 3211535)) (node (lf 12684861589) (lf 869299194036617376) (lf 57731139018789) (lf 704519)) (node (lf 97318121824421) (lf 12175328519692063703115) (lf 68727060930661) (lf 10201530392))) (node (node (node (lf 237585) (lf 125358553464916) (lf 237585) (lf 237585)) (lf 4279914871868140961812) (lf 120960574849172) (lf 8120901689)) (node (lf 47832446984211) (lf 106115557187765) (lf 139103322218709) (lf 3342685)) (node (lf 1318945) (lf 112713432342723) (lf 495453140528414758) (lf 16912539772)) (node (lf 129204227498147) (lf 13758980293) (lf 139104396091597) (lf 138549740404776))) (node (node (node (lf 1433745) (lf 14630568026) (lf 1433745) (lf 1433745)) (lf 1515577) (lf 66526426882121) (lf 16980345020)) (node (lf 119309428007061) (lf 7084401006900703232156) (lf 52232909938719) (lf 12885991488)) (node (lf 1351717) (lf 56630687899719) (lf 62129454227497) (lf 14228267092)) (node (lf 11879686309) (lf 14966989007) (lf 16175194347) (lf 12885426230)))) (node (node (node (node (lf 1597587) (lf 128655343566906) (lf 1597587) (lf 1597587)) (lf 16040583343) (lf 132506252353741) (lf 1085498367919587536)) (node (node (lf 10403094675) (lf 131957099724906) (lf 10403094675) (lf 10403094675)) (lf 66524279021593) (lf 122610379350219) (lf 3187075)) (node (lf 981871590655615122) (lf 106115691421881) (lf 1013431976714764496) (lf 10201653272)) (node (lf 56628540203047) (lf 128107668906181) (lf 131407411765419) (lf 10200989720))) (node (node (node (lf 581639) (lf 13422477384) (lf 581639) (lf 581639)) (lf 8855234388183685070992) (lf 3394597273064513765396) (lf 8121131109)) (node (lf 99516339658901) (lf 104466222637210) (lf 68725718556701) (lf 3178785)) (node (lf 1302559) (lf 3615931174303144902723) (lf 4280113054993776934948) (lf 15033171975)) (node (lf 128104984289417) (lf 129206375243971) (lf 132507057873125) (lf 102265856147496))) (node (node (node (lf 1286289) (lf 14228062292) (lf 1286289) (lf 1286289)) (lf 103916265447573) (lf 423386749323591702) (lf 8389615675)) (node (lf 86871553228934) (lf 103916399665325) (lf 139103053717709) (lf 3219847)) (node (lf 123708011454623) (lf 125908377182403) (lf 62129454243941) (lf 11275477032)) (node (lf 129205167055019) (lf 14832771277) (lf 9298240007368016167116) (lf 109963242962996))) (node (node (node (lf 1695879) (lf 138553095848026) (lf 1695879) (lf 1695879)) (lf 66524279136309) (lf 66526963769429) (lf 1958079)) (node (lf 7969822190145161576596) (lf 1564735) (lf 15101321423) (lf 14630821978)) (node (lf 88253503491431971867082756) (lf 109964519030918) (lf 66528037642313) (lf 14630920282)) (node (lf 15906218149) (lf 16040714443) (lf 16175194287) (lf 14630469686)))) (node (node (node (node (lf 73733) (lf 109964048269376) (lf 73733) (lf 73733)) (lf 91882494649641645491191824) (lf 8855446076609906966672) (lf 1085498367650955440)) (node (node (lf 29138736029715) (lf 138554572243056) (lf 29138736029715) (lf 29138736029715)) (lf 106115288604825) (lf 122060556427466) (lf 3350935)) (node (lf 6241361941) (lf 106115691389089) (lf 1013431976446263456) (lf 12080701492)) (node (lf 95668720124038) (lf 8560262142083443769540) (lf 129758144315562) (lf 116558433779736))) (node (node (node (lf 1630343) (lf 13422608456) (lf 1630343) (lf 1630343)) (lf 3557187619) (lf 121510599237829) (lf 8389566549)) (node (lf 6641530511650192507012) (lf 1548349) (lf 139103322218715) (lf 3326257)) (node (lf 14966595743) (lf 111063963566275) (lf 130307497435301) (lf 835591)) (node (lf 8560118005452542083208) (lf 129207314800843) (lf 139104127639781) (lf 11274993704))) (node (node (node (lf 1679517) (lf 15301640278) (lf 1679517) (lf 1679517)) (lf 101167217803412) (lf 1777753) (lf 2072701)) (node (lf 3246879172297385738248) (lf 139100906021021) (lf 9298167940976811344028) (lf 1089543)) (node (lf 123708011454617) (lf 125908377247941) (lf 66528037642343) (lf 1187894)) (node (lf 1053944579064430763) (lf 15906611405) (lf 9298226494919463764140) (lf 123157382692916))) (node (node (node (lf 927837191354318982) (lf 131956428636256) (lf 927837191354318982) (lf 927837191354318982)) (lf 31339772715033) (lf 66526963769417) (lf 8389599345)) (node (lf 32437539397651) (lf 34638576148511) (lf 1008928926708908190) (lf 15301910628)) (node (lf 99517413499043) (lf 44535120453701) (lf 132506789388457) (lf 15302008932)) (node (lf 3288719399) (lf 8781650092566125297862) (lf 1974385) (lf 15704342582))))) (node (node (node (node (node (lf 1204357) (lf 109963645616186) (lf 1204357) (lf 1204357)) (lf 12819243183) (lf 114912858317001) (lf 132507192107185)) (node (node (lf 1187977) (lf 131956697071716) (lf 1187977) (lf 1187977)) (lf 66524816023605) (lf 119311307448473) (lf 8389402689)) (node (lf 120407060603027) (lf 12953575583) (lf 123710025212113) (lf 983045)) (node (lf 125906229502117) (lf 128106595147973) (lf 128108407095464) (lf 16107315312))) (node (node (node (lf 1220741) (lf 125357211287616) (lf 1220741) (lf 1220741)) (lf 132503030849705) (lf 6107619411) (lf 958515)) (node (lf 46732801187861) (lf 1531963) (lf 122060489179290) (lf 3195149)) (node (lf 10805813397) (lf 869299194305118384) (lf 6913024067) (lf 13422878792)) (node (lf 3837174991453258285064) (lf 8560262142083443753096) (lf 68726792478821) (lf 10201382936))) (node (node (node (lf 6198790635083801870468) (lf 14227783764) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1482805) (lf 990910679573102740) (lf 8121131097)) (node (lf 47830433718291) (lf 68723839311917) (lf 139103053766861) (lf 3342667)) (node (lf 14966579351) (lf 55531042054213) (lf 1062977070777794724) (lf 16107233392)) (node (lf 102816082665643) (lf 5436448837) (lf 139104396091621) (lf 128654135607336))) (node (node (node (lf 647185) (lf 16912449622) (lf 647185) (lf 647185)) (lf 279253966913945622) (lf 53332287348809) (lf 139104127525053)) (node (lf 88520954912905) (lf 139101174472861) (lf 53332690034775) (lf 12080685108)) (node (lf 11476967587) (lf 8412670172896167501956) (lf 57731273269289) (lf 13422362641)) (node (lf 11611234469) (lf 7449862223) (lf 62129856897071) (lf 12080578612)))) (node (node (node (node (lf 1335431) (lf 123157785346106) (lf 1335431) (lf 1335431)) (lf 16040452267) (lf 132506252353743) (lf 132507057856721)) (node (node (lf 1204243) (lf 16107044966) (lf 1204243) (lf 1204243)) (lf 35737953443865) (lf 119311240331416) (lf 7584096321)) (node (lf 120409073901723) (lf 1581121) (lf 123709890961617) (lf 1105937)) (node (lf 1368103) (lf 119311039013061) (lf 4501501009324950700074) (lf 16912621692))) (node (node (node (lf 73735) (lf 12885884992) (lf 73735) (lf 73735)) (lf 132504104607917) (lf 51133264076869) (lf 811059)) (node (lf 117108257235091) (lf 103916399583387) (lf 68725718605909) (lf 3260687)) (node (lf 14832345237) (lf 869298094524989600) (lf 59930162274341) (lf 1106006)) (node (lf 128104984289447) (lf 120410416455883) (lf 62129722662989) (lf 138548666662936))) (node (node (node (lf 368657) (lf 14227914836) (lf 368657) (lf 368657)) (lf 4279896855820162596884) (lf 990910679573102740) (lf 544999333566283832)) (node (lf 47832447049751) (lf 106115557187757) (lf 123709890928797) (lf 3318163)) (node (lf 87046201075363972919820304) (lf 117111478853827) (lf 468430992672604198) (lf 10200743953)) (node (lf 129205167038635) (lf 14832738507) (lf 139104396091565) (lf 12080037940))) (node (node (node (lf 1695889) (lf 128657491050586) (lf 1695889) (lf 1695889)) (lf 35737953558581) (lf 48934106505241) (lf 139104060407996)) (node (lf 119309428072601) (lf 9298023808194401632412) (lf 123710025195727) (lf 13422862408)) (node (lf 55528894275619) (lf 56630687883331) (lf 66527500738633) (lf 704529)) (node (lf 12685025453) (lf 16040730831) (lf 132507192090831) (lf 13422362678)))) (node (node (node (node (lf 1597603) (lf 131953878499386) (lf 1597603) (lf 1597603)) (lf 8781505959783715651750) (lf 132506252353737) (lf 1085498367919587504)) (node (node (lf 10403111059) (lf 15704457322) (lf 10403111059) (lf 10403111059)) (lf 106115288703145) (lf 122610379350171) (lf 3195139)) (node (lf 1286173) (lf 106115691421873) (lf 8302034753247350751392) (lf 11274616839)) (node (lf 96218610196643) (lf 128106595131529) (lf 130857723322570) (lf 102264782405656))) (node (node (node (lf 1122439) (lf 119860189937736) (lf 1122439) (lf 1122439)) (lf 8855301943827497287824) (lf 4280059004650550607892) (lf 8121131093)) (node (lf 117108525703317) (lf 855787295844155546) (lf 105181121531399715726917660) (lf 3277089)) (node (lf 10805829787) (lf 13356277955) (lf 130307766132933) (lf 15033491552)) (node (lf 6789194545579406164104) (lf 129207314784459) (lf 139104396091627) (lf 105564391079976))) (node (node (node (lf 1417361) (lf 138552693194836) (lf 1417361) (lf 1417361)) (lf 103915996881045) (lf 396364601467912214) (lf 8255266907)) (node (lf 1253401) (lf 103916399665309) (lf 139103053717661) (lf 3309953)) (node (lf 106113677893785) (lf 117111747322053) (lf 66527500755045) (lf 12080021521)) (node (lf 129205167022243) (lf 15906513101) (lf 9298240007368016167084) (lf 116560312827956))) (node (node (node (lf 1433759) (lf 125359358771296) (lf 1433759) (lf 1433759)) (lf 35737953558569) (lf 53332287332377) (lf 1827007)) (node (lf 7969822186296669536392) (lf 35738356244535) (lf 15101321375) (lf 15033171973)) (node (lf 95119098552483) (lf 113263121064070) (lf 66528037642281) (lf 15033171985)) (node (lf 15906349229) (lf 14966972615) (lf 16040943823) (lf 15033172022)))) (node (node (node (node (lf 172037) (lf 116561118134336) (lf 172037) (lf 172037)) (lf 97318524526761) (lf 8855446076609772716176) (lf 1085497268139327664)) (node (node (lf 46731190509587) (lf 16912449656) (lf 46731190509587) (lf 46731190509587)) (lf 105565532881064) (lf 999920078253801626) (lf 3178761)) (node (lf 10805813403) (lf 106115691323553) (lf 1013430876934635680) (lf 1105974)) (node (lf 1384489) (lf 7969930299079227113608) (lf 130857655943338) (lf 10201251864))) (node (node (node (lf 1122313) (lf 128656283091016) (lf 1122313) (lf 1122313)) (lf 3557187603) (lf 121510599237781) (lf 8389566517)) (node (lf 7822122132367603810436) (lf 35738222026805) (lf 123709890977949) (lf 3350935)) (node (lf 10671579287) (lf 1613893) (lf 129757943210180) (lf 1106022)) (node (lf 8560118009301034123400) (lf 129207314768067) (lf 130307900350669) (lf 119858042454056))) (node (node (node (lf 1679533) (lf 835670) (lf 1679533) (lf 1679533)) (lf 103366241058964) (lf 53332287348821) (lf 8389566573)) (node (lf 3246879176145877778440) (lf 106115557138605) (lf 9298167940976811278492) (lf 1089553)) (node (lf 7084274890716363292816) (lf 7822338331541218279556) (lf 62129454243913) (lf 12482723857)) (node (lf 1053944579064422562) (lf 8707854109071898132676) (lf 9298240007367613317292) (lf 125356405981236))) (node (node (node (lf 139273) (lf 15033368672) (lf 139273) (lf 139273)) (lf 66524279136297) (lf 66526963769369) (lf 8389599329)) (node (lf 32437673615379) (lf 106115691405487) (lf 1843297) (lf 835589)) (node (lf 125906229436579) (lf 57729259986953) (lf 128108474212521) (lf 835601)) (node (lf 4228243495) (lf 1712209) (lf 7584210993) (lf 16107044918))))) (node (node (node (node (node (lf 1335429) (lf 116560715481146) (lf 1335429) (lf 1335429)) (lf 16040468655) (lf 132505178595533) (lf 132507192074449)) (node (node (lf 1319057) (lf 15301804132) (lf 1319057) (lf 1319057)) (lf 31339638497305) (lf 123709622395033) (lf 8121098337)) (node (lf 120409073885339) (lf 12819325103) (lf 123710025212065) (lf 1089656)) (node (lf 6641602578041397330052) (lf 119311039013063) (lf 131957033337000) (lf 983057))) (node (node (node (lf 1351813) (lf 12885737536) (lf 1351813) (lf 1351813)) (lf 132504104607919) (lf 5839151171) (lf 1007715)) (node (lf 83418980732527781374738436) (lf 4501284810151336230954) (lf 1810525) (lf 3326221)) (node (lf 12684894365) (lf 869299194305118368) (lf 6913024035) (lf 14227767303)) (node (lf 3837174995301750325256) (lf 1663051) (lf 59930565189709) (lf 128653061865496))) (node (node (node (lf 7379382255801213173892) (lf 119860995244116) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 2213861519564692815892) (lf 120960776315028) (lf 8121131065)) (node (lf 47830836387863) (lf 68723839311901) (lf 139103053766813) (lf 3178833)) (node (lf 14966841503) (lf 55531042086981) (lf 57731273252903) (lf 983047)) (node (lf 129204361732267) (lf 7315497029) (lf 132507057823949) (lf 131952670539816))) (node (node (node (lf 9961593105864873607174) (lf 123159932829786) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 252231819058266134) (lf 66526963769431) (lf 16980476124)) (node (lf 101715631349909) (lf 139100905971885) (lf 53332690001951) (lf 1089590)) (node (lf 11476983971) (lf 1630279) (lf 66528037642341) (lf 13422960712)) (node (lf 12684992683) (lf 14027448523) (lf 61030076833871) (lf 138550545711156)))) (node (node (node (node (lf 1597575) (lf 125356808634426) (lf 1597575) (lf 1597575)) (lf 12819226791) (lf 123709085556937) (lf 132507057660081)) (node (node (lf 3025491222364862709779) (lf 983142) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 66524816023593) (lf 123159866572952) (lf 1729450434148171840)) (node (lf 120409073868947) (lf 4362592317) (lf 123709890961569) (lf 1187975)) (node (lf 56628540153895) (lf 128107132035269) (lf 131407546245291) (lf 92369177608216))) (node (node (node (lf 188423) (lf 138551351017536) (lf 188423) (lf 188423)) (lf 132504104607913) (lf 48933972254741) (lf 549502932790951986)) (node (lf 117108525670547) (lf 105015911211163) (lf 68725987057749) (lf 3326223)) (node (lf 14832607389) (lf 1597507) (lf 4280131071041755430980) (lf 14630469639)) (node (lf 128105521160359) (lf 129206509478091) (lf 62129722662957) (lf 98967321215016))) (node (node (node (lf 630801) (lf 128657088397396) (lf 630801) (lf 630801)) (lf 4279914870218672078868) (lf 48934106488855) (lf 8389615723)) (node (lf 87421443301523) (lf 106115557187741) (lf 139103322218701) (lf 3285391)) (node (lf 106113677910169) (lf 125907571876035) (lf 495453140528185382) (lf 10201735192)) (node (lf 102816082649251) (lf 15906480331) (lf 139104127590605) (lf 102266661453876))) (node (node (node (lf 1302663) (lf 131956025983066) (lf 1302663) (lf 1302663)) (lf 31339772813353) (lf 66526426882073) (lf 139104060407996)) (node (lf 6789122479188201341064) (lf 9298010295745849426076) (lf 15101321435) (lf 14228168788)) (node (lf 55528894308389) (lf 56630687948871) (lf 66527500738601) (lf 1187926)) (node (lf 15906250925) (lf 13893198023) (lf 132507192090799) (lf 14227767350)))) (node (node (node (node (lf 873787397950718084) (lf 12483231802) (lf 873787397950718084) (lf 873787397950718084)) (lf 1450033) (lf 8265082710607389065360) (lf 8892402629997261095088)) (node (node (lf 84672462880915) (lf 138554169589866) (lf 84672462880915) (lf 84672462880915)) (lf 106115288703129) (lf 121510733373595) (lf 3219847)) (node (lf 2214830101) (lf 106115691421857) (lf 1013431976714764448) (lf 11275395112)) (node (lf 92370185240710) (lf 128107668971721) (lf 130857723322538) (lf 105563317338136))) (node (node (node (lf 1237127) (lf 123158724870216) (lf 1237127) (lf 1237127)) (lf 3691421747) (lf 4280040988602572242964) (lf 8121131061)) (node (lf 117110136316053) (lf 103366643761306) (lf 123709890978005) (lf 3326245)) (node (lf 10805829783) (lf 13624713411) (lf 130307766132901) (lf 15301640199)) (node (lf 8560118009301034123428) (lf 120410416439491) (lf 132507057873101) (lf 109962437656616))) (node (node (node (lf 1679505) (lf 14630469718) (lf 1679505) (lf 1679505)) (lf 103366442524836) (lf 423386749323493398) (lf 8255266875)) (node (lf 31337759301641) (lf 139100906021045) (lf 9298167940976811344076) (lf 3342721)) (node (lf 123705863938201) (lf 125907840344261) (lf 57731273498697) (lf 12080783412)) (node (lf 837765199746654370) (lf 14832738501) (lf 8855504637150434525356) (lf 12080300084))) (node (node (node (lf 1695903) (lf 15033221216) (lf 1695903) (lf 1695903)) (lf 35737953558553) (lf 66526426865737) (lf 16040845503)) (node (lf 7969822190145161576584) (lf 35738356211743) (lf 14967070927) (lf 15033475168)) (node (lf 99517145063587) (lf 113263053914246) (lf 66527500509225) (lf 15033573472)) (node (lf 8707709976289488486564) (lf 16040714439) (lf 16040943791) (lf 15301640246)))) (node (node (node (node (lf 303109) (lf 12885606464) (lf 303109) (lf 303109)) (lf 106114751783085) (lf 5839167571) (lf 1007733)) (node (lf 46732801122323) (lf 105565532881048) (lf 122060556427418) (lf 3260681)) (node (lf 10537361557) (lf 106115557171377) (lf 6913040483) (lf 12483354682)) (node (lf 57727112241161) (lf 8560226109437932765320) (lf 1941613) (lf 119856968712216))) (node (node (node (lf 79790579942186610048679940) (lf 131954818023496) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 3959873587) (lf 119311307415701) (lf 7852564565)) (node (lf 7822230220957683957892) (lf 68723839311931) (lf 121510733455565) (lf 3195205)) (node (lf 12819095707) (lf 46734143692867) (lf 129757943210148) (lf 15704342535)) (node (lf 8560118009301034107016) (lf 981897982156300482) (lf 130307900350637) (lf 123156577386536))) (node (node (node (lf 918828892453732484) (lf 15704342614) (lf 918828892453732484) (lf 918828892453732484)) (lf 846777897163456660) (lf 48934106603593) (lf 8389501021)) (node (lf 88520954929301) (lf 106115557138589) (lf 9298154428528259072156) (lf 1187973)) (node (lf 8264866511433774596240) (lf 8412634141899923931268) (lf 62129454243881) (lf 12483436602)) (node (lf 1417261) (lf 1695823) (lf 1957999) (lf 12080431156))) (node (node (node (lf 270353) (lf 138553498501216) (lf 270353) (lf 270353)) (lf 66524279136281) (lf 66526426767385) (lf 8389599297)) (node (lf 102815008792731) (lf 106115691405471) (lf 6510338141) (lf 1089638)) (node (lf 99517413531813) (lf 3837319128084159971396) (lf 132506789159081) (lf 1187942)) (node (lf 7449468967) (lf 62128917192777) (lf 4169459615997977296944) (lf 983094))))) (node (node (node (node (node (lf 1597573) (lf 12482953274) (lf 1597573) (lf 1597573)) (lf 11745452199) (lf 123709085573321) (lf 132507192074417)) (node (node (lf 1450129) (lf 138553766936676) (lf 1450129) (lf 1450129)) (lf 66524279119913) (lf 123159866671304) (lf 8121098305)) (node (lf 102815008776339) (lf 12819325087) (lf 123710025179345) (lf 16912449541)) (node (lf 8412490009117514285188) (lf 128107132035271) (lf 1925227) (lf 1187960))) (node (node (node (lf 1613957) (lf 128655746220096) (lf 1613957) (lf 1613957)) (lf 106114751766697) (lf 5839151123) (lf 1007667)) (node (lf 86321931657363) (lf 4501284810151336230938) (lf 53332555817045) (lf 3162383)) (node (lf 14832378013) (lf 869299194305052832) (lf 1876069) (lf 14228185172)) (node (lf 3837174995301750308872) (lf 12175256455500821782594) (lf 59930565189677) (lf 131951596797976))) (node (node (node (lf 7379454313395251101828) (lf 123159530176596) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 4279914871868140961828) (lf 118761551593620) (lf 8121032761)) (node (lf 47832447000599) (lf 68723570810925) (lf 123709890928845) (lf 3342673)) (node (lf 8191210140627843104918) (lf 97926090784102505085681668) (lf 495453140528414790) (lf 1106040)) (node (lf 102815948431523) (lf 14027432139) (lf 132507057823917) (lf 11275272232))) (node (node (node (lf 1302673) (lf 125358956118106) (lf 1302673) (lf 1302673)) (lf 279253416822489110) (lf 53332287348761) (lf 16980476092)) (node (lf 119307817394325) (lf 139100905971869) (lf 52232909938767) (lf 12483338298)) (node (lf 93469629776035) (lf 47834058006599) (lf 62129454227529) (lf 14227767313)) (node (lf 15906218155) (lf 14027448519) (lf 61030076833839) (lf 12482723894)))) (node (node (node (node (lf 1335443) (lf 12483084346) (lf 1335443) (lf 1335443)) (lf 16040452263) (lf 132505178579145) (lf 132506789224625)) (node (node (lf 10134659219) (lf 16912449638) (lf 10134659219) (lf 10134659219)) (lf 66524816023577) (lf 1794139) (lf 3162371)) (node (lf 837756402579759250) (lf 2398355985748246003744) (lf 123709890896033) (lf 10200743943)) (node (lf 56628540137507) (lf 114912455598217) (lf 130307900137643) (lf 98966247473176))) (node (node (node (lf 319495) (lf 116561655005256) (lf 319495) (lf 319495)) (lf 7084346957107568115856) (lf 4280059004650550607940) (lf 8389599349)) (node (lf 117110136283283) (lf 104466222637226) (lf 53332555767837) (lf 3277077)) (node (lf 8117414157133615939732) (lf 5033730115) (lf 4280131071041755430948) (lf 14630838362)) (node (lf 128104984289445) (lf 120410282221763) (lf 68726792429645) (lf 11274731560))) (node (node (node (lf 9887797121271134814212) (lf 131955623329876) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 4279914871868140847124) (lf 423386749323591750) (lf 8389615707)) (node (lf 86871620378758) (lf 139101174472891) (lf 139103322218653) (lf 3187075)) (node (lf 123705863954585) (lf 125907840311491) (lf 1908841) (lf 11274616849)) (node (lf 129204361715875) (lf 14027432133) (lf 139104127590573) (lf 105565196386356))) (node (node (node (lf 1433735) (lf 14630715482) (lf 1433735) (lf 1433735)) (lf 31339772813337) (lf 53332287332425) (lf 1958111)) (node (lf 7969714099905612644488) (lf 9298023808193998979228) (lf 123710025195679) (lf 1089622)) (node (lf 55528894341157) (lf 113812943986883) (lf 57731139051561) (lf 14630469649)) (node (lf 12684992677) (lf 14966972619) (lf 16175194319) (lf 704566)))) (node (node (node (node (lf 1089541) (lf 138550948364346) (lf 1089541) (lf 1089541)) (lf 91880723694654925561987088) (lf 8855378520966094717072) (lf 1085498367919390896)) (node (node (lf 1220629) (lf 16107110512) (lf 1220629) (lf 1220629)) (lf 101716973658265) (lf 122610245001371) (lf 3326211)) (node (lf 4093878293) (lf 106115691389105) (lf 1013431976714698912) (lf 12080021511)) (node (lf 95668787273862) (lf 119311039013001) (lf 1071986469458493610) (lf 109961363914776))) (node (node (node (lf 1368199) (lf 125357748158536) (lf 1368199) (lf 1368199)) (lf 3959857203) (lf 4280059004650550493204) (lf 8389566565)) (node (lf 117110136348821) (lf 104466155389082) (lf 123709890977997) (lf 3260721)) (node (lf 12819112095) (lf 13624729795) (lf 128108474179749) (lf 15301927012)) (node (lf 8560081976655523119240) (lf 129206509461699) (lf 132507057873069) (lf 116559507521576))) (node (node (node (lf 1417373) (lf 15033172054) (lf 1417373) (lf 1417373)) (lf 103366442524820) (lf 423386199232135190) (lf 8255135803)) (node (lf 3246771085906328846344) (lf 139100906021037) (lf 8265136760400524181660) (lf 1105925)) (node (lf 123708011454621) (lf 125908377215173) (lf 57731273498665) (lf 442385)) (node (lf 1053937981860438178) (lf 15906480325) (lf 9298240007368015970476) (lf 119858847760436))) (node (node (node (lf 1695919) (lf 128657893703776) (lf 1695919) (lf 1695919)) (lf 66524816023607) (lf 66526426865689) (lf 15973728446)) (node (lf 7969822190145161560200) (lf 34638576148527) (lf 14967070879) (lf 15301640197)) (node (lf 125905424130211) (lf 1646665) (lf 132506789388489) (lf 15301640209)) (node (lf 1433647) (lf 16040845519) (lf 1080995317913600174) (lf 835638)))) (node (node (node (node (lf 565253) (lf 119859653066816) (lf 565253) (lf 565253)) (lf 132503030849709) (lf 6107603027) (lf 958563)) (node (lf 46731190542357) (lf 101716906541208) (lf 999920078253801626) (lf 3293449)) (node (lf 12684861595) (lf 106115557105825) (lf 7181475939) (lf 12886007872)) (node (lf 57727112224777) (lf 8560262138234951729288) (lf 62129722712165) (lf 123155503644696))) (node (node (node (lf 79791760533807327459983364) (lf 13422755912) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 3691405347) (lf 121510330671253) (lf 7852564533)) (node (lf 7822230220957885309060) (lf 68723570860085) (lf 139103053766869) (lf 3342661)) (node (lf 14966579355) (lf 55530236715075) (lf 127558718357668) (lf 15704580202)) (node (lf 1400875) (lf 1053955576194228418) (lf 139104127639757) (lf 125355600674856))) (node (node (node (lf 253969) (lf 16107044950) (lf 253969) (lf 253969)) (lf 31339772698647) (lf 66526426882133) (lf 8389500989)) (node (lf 119307280507029) (lf 139101174472885) (lf 9298167940976408625308) (lf 10201636888)) (node (lf 8265006124671624773776) (lf 8412670170696942895236) (lf 66527500755017) (lf 12885426193)) (node (lf 7315234853) (lf 5302214727) (lf 62129856929895) (lf 128654940913716))) (node (node (node (lf 401425) (lf 15301656676) (lf 401425) (lf 401425)) (lf 35737953542185) (lf 123709622493385) (lf 8389533793)) (node (lf 120407194837147) (lf 12953575611) (lf 6510321745) (lf 15704563818)) (node (lf 125905692598437) (lf 3837319124235667931144) (lf 131957033566408) (lf 15704662122)) (node (lf 11879702699) (lf 101553310987325458780586000) (lf 132507192107241) (lf 16912449590))))))
set_option maxRecDepth 524288 in
private def p2463847 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x62c2a446a18d42013a4cec089010e153c2b2899c934710744d0c0a108651a462b589908d1f1a44347499f86d2113a4cec61b0f05266e2a780870ef225ec2b287829333021c042867d0ec2198415c82bf064e0bfc3ae4997850e24324cac0a10491264e2d18991868614b24c7c5a30a591b0636786c0931b0cd41e48360924f262c48e85c9124d262e334866709a6251a4a4c41112912476171891c93130f4c1e7853a930b26144c3c4cd0b9a19924c2c9290cca199c267891c930723e41de498187b2017426785d892ff0f541ad497d87aa0d824bdc05300aa02242ec861a92eb25c42e685cf12e925e629f86f892ef25c42e585c912eb238c02e897385c619a24b8c6650cce0b84471456f92e220e42b787c092e315542ab87b491c71314471496f87e20f9430c496d8bde102430c496b8532056407a4969890a14624b3c2df04ad250609383d9128125960f7805c92c70da42a54961830215e429e495f8b960b94333495785ce0b944ab495d8a4215644adc3690a8d2566149893892470a4c49149578b920172356c2c904a91a6603286990d590a9e15f82a6921718ec485495585aa19aa4a9c2cf0cd125462e2805c929f0b7c334494d86ae14ea4a5c5c90c3525262e2861a928f17244a049458a3a151a4a1c51d0a95083610680789283172c02e493f86ae14fa49ec4c712770d4c2204437847a0982218c4310c4210da49cc22d065124de16a82b0926b0d64224893384a61502498c5ef125f102c30b492d86b20172495c41d086924a62e7805c924f1344332492585fe230a491c22d0655248631a824a923f12d424e491d85c2017248dc3570992110248cc293030206d2311c6310c95093e3188530848b0914311824e922f16e433343e386da113c1f18546922b18cc32549138846139c1b6844e92230b7c195490f85be199a486c6350c95242e11b82bf048d24261ea805c920f18f41a18530920b147429748ff85b6017247ec653083e18b247cc3cb11fd23ae29f853d07ae171c02e48e583a6166a470c51f0b3e162a466c3cd03ce0172354c6a910ee193443e88f90cd2233447c86a910ee194c432849d119a23841548676919b1aa443b865310ca23ac082877511f2193443e86f511ca0b5c02e82cf0cca20842e488cc91cb1aa443b88f90c9a2392475c6a910ee193443e86f50eea194c43288f90e6623ac18288fc9207177c43a48fd8562199416c82d700ba0f3425048e18cde238247dc18d0a91238647c86a910ee193443e865310ca1dd439988fb11c20fc424f82a90cd123ee47c86a910ee194c43288fb07e2126247dc8f90d5221dc326887d0ca621943ba86f511fa23ec16c805d1203126447fc3cd0cc923ee35488770ca621943ba8733055e0ac410588fa91fb1aa443b864d10fa194c43287750e660b5c15782b1038623ee085807891c30c1c47048f98d5221dc326887d0ca6219426187750dea131402e82d711f20abc0f3866691f31aa443b864d10fa194c43284c30eea1bd4262805d05ae12fc30e82ff10421fcc44e887b0cce09dc2e785cb11ef228c32548f581960324479c18f032222fe45f8000919f025c21946a991e621f435488cf0b1e072c3ba86f511ea0b6402e83cb0cc923d6479887d0d52233c2c7866691e7233c35481d103a6072c3ba87330dea193c43283bb07720ecc00a807900ba23cc0868307025a0ac2479c8cf0d5207440e987750e661bd43278865077623ac00a88f1821a1272477c0c704c523a60c6826091b7031c22848cf919e1aa40e881cb0eea1ccc37a88e910fa193c432810b020a23ac46d805d09320f642c948e991d219a446788e90eea1bd409088ed8b7e199a467c8ef11da128c432864f10fa23c42d988cf0ced23c62c988ef8e661dd447488db060e0ac2476c8e90ce60ac2474c6a903a21dd439982ab11d221f43278865094623ae27b84f500f123a63ba86f5059e236441088cd0bd2164a468c00102de2342471c4c300b91aa635482b50e661dd447188db0b36165435486f511b221f43278865077201e4473c305056d238e3548307056d236616c85be8d531dd439986f50d52047c46c810b11b6237e2ca859b03e60f3402e48d98d52047c3ba86f510ca237c32788d88d531dd437a88e3021a040443282af0c9e1aa443e85bf0b29238e37a87330eea0abc09e86a90b2a166c1e688e3002a239c08283b900ba01e40f8820d02cd239e43281110c9e0484472c66910f9238e3ba8733076e238618280788d5304f43ba873304221aa246fc8650c9e21f416788210b2a17a4466c8cd10f123762fa859491b717d4354c5f300f11a8e3548695809e1a5435148d98b7e21f246bc5df0a911a3e347800091ab0eec2cc48d380022346027868f0d9e1a82467c87905fe2084466c68710f5232e0f382ae91930d9419c45bf8b8216fc02e48c78772231627a849891870b2415848c18c6a091a45fc0650d261b4435448bd8d52019245dc23d0c5922e619a8592916f0d5c45ac0b5088d22ce3ee85590fc122c614187e8915f1fa4456c28d0f5d22ae4258559109d22a6454885708f220c2454c46508d220d2453c8a50fd20a0c3e548a584e209dc3e748a3914622144468551112d228e451887f0ab2220a451c5530aca222a450c85908ca21ca44ec89d113e210c2328846913f11c422f8856913b2144430845b10f5) (ReplayFast.packedGroup 6 0x88c2f88618949707ac1744a49846e08d43f34a478c8218fc4244a458e8e01e2521c4230c59290628e851f11111b3e0b6852e8d4f1b3c3534a3f846e18b251ec335077d28ee0118129128d255e37c89570fb528e61b484e3089d28de3be8051097e12e444e87790f0e154c515c631145528d611b8246922324443ac4a338182114a518c23511dd28be19d852c945b177c2c44a2186860df24dfc51d0aae27aa4cbc67b0f15015628e85a9132101462808089010a014402a89bf132e2882513c08901061c3403583a107460d2c1ba49978f0e1df44cb87790aa618c451384c90eea1db42328a2b8eb224443254a298846278a513c9bf0a020224042805100aa289a4cbc9bf0a020224042805100aa265c513c51909b5289621184e308ca113a4cbc9970f0d0ff61fe837c94470b543334997937e1404044808500a201544cb8a218a32135a4cbc9970f06132450fc6850ee9265e2e189bf0a02022404380850a32186c3ba854f0aee15e43c387650ea211e450f89970ea9287e2e187870cce0b7c50ec6890ec1272631e89c8937f26fc3c34a1b846e092250cc5770c35285e28f852e942b274c2ac8782934f098c47a82609223269c4888754942727843254a019402192a507c36908a527f62a7864a937f26fc0288055141e27f450984dd08fe28043b24a1393a61e0c2ac877c9423031c4eb4a0f934e1d5450789110eb1283e4df805100aa137424089e10e9927f64df89fd141b116432549fd8c5e18cc3c584c90ed126fe22c8771010a020c02880550eea135c26d89bf13fa2834076848304d21d943c38a01121a1a243aa82950ec128363c3874d0eea116434486850ec21e0c4f089d30c96243431887550ef2282e16f8a098b86199a4e9c089010e153c4e94a0788461142502c6310a5d280e34287829403157c3be49fd818211643b689fb8846138c22849f9802204344de49a38846236a4ccc2bf0cc114064fd878b0eda268c25287870cfa18bc33d86790ec21dd43c184b50a021dc432789fd04d218bc044808713f21d544cc859d0c36185c2a785e90c961dfc23485a30eca15dc3bc49f984d20a54149874d0ea211b4325857513f21d924ffc5e90efa14843bf49fd8c9e0224043808506520cac33a82b90c2e167433049fb934601ac03384bf099213e24fcc0890106153c2b683a306ae1de24fbc5df13eb14842a349f3846a091a4f8c0af04b527be14d80b5054127b631f816d120927ae0b6853093d3028412549e7846a18b24f2c16d048d278e28e862c93bf18cc4eac4770c952446043808504d209dc48887609347015402889a309be13b426e49a38ed21db44d1877513c6116c339878709121d6431989df010e02144f283290ec209dc4ea49e584d20a544ea876093bf1e1c319875908b61d54138868913be1d824e8c41d133d268e3b4876d0a0227444d187870ec218cc22f89e513ab19f44ea878a93cb02140418269051e03d43a649d58112021c325854f0d0e1e0c4e9c61b0b861df42a987789347278c3b4876d0f0e117c31989d1094a015402889d50e9a13b44f084dd0c96268c2a78089010e021416f832b064e0a4c33a87510c32274a4f1c7690eda1e1c22f863313a2129402a80510eea137c344876113aa1d344ef89e184fa1d624efc089010e0214325854f0d0a1e0c30c861b0cea198c19349d588be18cc042808313a9268e4d1875493bb11744cd49db818e118422849d181821da43b6841d09c227424ecc45f13af107422849d5939e03ba4e9c5730f05273623089cc93a31e1c22f8450939f025c4cd49cd8c82268a4e5c089010e17a42d9861693930d0c21749c38b4614ba4dcc4ed0a2d1d7620e842e848b147c2cf852e80a71dfc4b180530e9a09143b4851f0f0e1d743ba848513711d763ae876c93731d942b589068ebb1e1c3bf80530e9a09143b4863d01d2147c0438085083a1a243b0832905fe1d744d98758848b116405a84830f0e1d543b2856b134e2432029c9631372014c12287869337107421942458f1618dc293877f0a3e266c297405381a609144e1877f0a3e01a402980510dba19a421d87690176003c04881d7056a1d7432a87590eda271e11e89c5883a18b24e1c63d0ed210ec33449bf80aa01444df49c1897219a24dfc43b09ad26f61df84a2937309142ce877f0b46199c3c542458efe11643c389bf0b461e2c122825304a226e44de42458f0e0ae404b8963048926fe3c382b9012e258c4df82458eaa0a2412249bf8c621dfc28f825304a226e429749bd8c620b7c3b0828f0c9526e604380830a9e15b40de87508d2318c4348496392c61e1a4dbc0c7133b08f4131496388b226743b0863102d21dfc28f808701061df42a9864b04d20a3c14686890e9a1d443ba81b3090a062c3b689630ec926760b4899d136e1d4431889b904d2192c4ddc5530ef926e60438085010606f42a7864b06560b7c4d38754936f18c4043808502da15b43aa82df0c9609a4195499d82d21dfc28f852700aa014c3c585d90c6226dc3a8899d0112021c041864b04d219e40d987830316185c3be85dd0a9126de318856d0c9609ec3ac45a58a3e16941a2852c936b025c12c49b38caa22ea4d8c0c701b526be1498754935b18c428f859f0aca14b2349c6d10d251a8e35180649357031c13249a9846a098a4d3c2710eb124ae050892a934b)) (q (ReplayFast.packedGroup 6 0x2b5e09f810e80a7014c3bc498f9482263a56ac6fd0d9a2b4e28f852c959f2b3c44885a311052796012802304b11d264f287489207240c43b4ad18ad215cc44240478106011a145c28b0f5e09d43c6428b851609cc3c84acf8b4216a44404acd8f3a031c3f849e593ca215c236879e952f111c09584408e6f140425e873694b3193c328880893db07842ca49e588ca11ec3cd49d18e1a119438d474990f6218423387a88e8f1f643ea84650fc51d0e02c810e8e7f1504395c1630e551cee0b6890a8e6f1244260872f00b909fe11b827f13c91cce1dd83388e5f164c0f3859a8e57078c0c24727847a0bcc13988e88e4718f452c471f8c7a27b202ac63900a91c7622e89d0802b1c0400a471b8dde1caa38cc6ed0e4d1c56374871e8e231b9438d47098e121cba386c6f50e451c2e382871c8dfb1bfc38c46f18dd61c5236dc6e30e211b6636f870c8daf1bf438546cd8df21b5a365c6e10d991aee37386ca8d731bc435d46b78dba1ae235ac6db0d6d00ce010803280531b640144017802e1ad203cc025152d011e01080468087008402140458042011200cc07b003100f603d803c803300ac00c403d805600f2006c00d00f1002e00580788013002403c40158e860052395c72b00291c9e39380148e3f1c7c00a471b8e360052397c74900291c8e39980148e3b1d1c00a47198e7e005238ac72300291c4638c80148e1b1c4400a470b8e76005236bc73700291b3638a80148d971c7400a46bb8e5e005235cc70d00291ade385801480df01bc00a406d80da005201cc039002900de01b8014806700cc00a40298052005235ac6d7002901c60388014806b00d400a404f8d76013a000c6bb00011aae35d86b88d4b1aec35a469f8d961a7a032c6cd00c91a7636686b68d2f1b3434e40658d560192027c6a5009d000634b8000927f15642a785610f8a06042af893f1079296628f88fc93db155452c48f5805a23d2479c02f11e52506042894080ab156c02a49df8512277a4abc5c312ad25ee043897a92bb177c4ae45a58aae27b21ffc63d0b49086603f8218829701f40a540a58036029210bc07f042d05c600e8170868f007c1a3403f81020ffa00cc019007d00f600c803c880302042004a9783c62a5a537c29314dd296e0448a5a92ff009c4bf497d804e25f21bac03906e90dc601c837086e700e41b9435f804e0d7a023c033008d106e044841a882b022420a44198112106220bc089082d02e601180b88177008c05d40bd804602f2118c087046108be043822e8467021c119415b810a056a021c03300850116019804482bb02140ae40cf806a033a0cbc037032d034601a80d086b7009c1ad40bf804602fa0afc08502bd065601b8194833300dc0cc4361804e0d821aec02706b90d8e0138362831300940c44187804a061a0c2c025030929fe0428a7e947b0f2451e498d804e2632565c46d11b52b2602d82ee8da30bfc3684ac7808203d2562c3b909312b0e28b851102b2122a560c3b90b252afe0a9832a957b0fdc1f4861894e7184c1f5861a94e301041d048ab87720fe2368ca71045a1b44455885094e31b442a787690dda212c55e882f158221444558ac3053229c42098a730c360c9c16685d294e31da44238abf14e12b0e3b486ed06460ca41678a7310a619ec4234ac190961b44424855310a12afe33d82cf10a52af6368855f10a12aee02080f695732a142a14ab782360c9255ac1c304252ace1aa8542956304841584aaf827e0ac2556c47d12192aae21188429283199c4a08668955316d42db805c954b072c15746a78d4e0192523c3ad0b251b464288a47105e210c23486d104d20a4c48687d28da32144523882f154a211c42184690fda1da437686d110a619e4427822d06460b243e98aa784e22432368c2cf0646089c3684aa590a21da427d86850cf6213c429822d059e0c8c14c8a70953f079c0eb49f586d227d2549c423089d2a2630983d30c3129f611a80c7152529ee0ab8326948f291c134885105321e6414987d30c6a2a6c42146938d260002538ca89064d291e3f68843148e29bc3e98a7b0f3209bc4288a71153529ee3f68a4714de1f4c4288a7b14e22a8253cc0970491291e3f68843148e2a7c3cc46d194c219a235ec6d10d79291e3768851148e08b44278a99008229e453e4a7b80821bb444e8a7914f52a8e1678666948f21443f6832306520b240ac87d3148e2274550c2710c952a7e4288a7108da2a7613e864a953711b43254a998d0a211a53cc48502b203dc53c8324952f058c0c44a95808203b2549c26f04c92a460b48246951f01041d14a79811e29e2546c1e3055d2a2e0c785250a912a2653f82b0950f074c1574a8582d22302541c4130c352a0619d853094e7104c0ab8a7294ff04cc08d815c94fb01040ac848501e929ee428884308b222742368799008225aa53cc2c9059a02f253bc423108929d6209861894e7174c30d4a718c6218d442487d314df06043564a6d86aa14ea4a8c2b7055e047c46f45d38b8e25422e8c5d100b6174a535c05900ae1752534c49d093207cc08f88f900b9299e063846b08a5299610581d694c7134c268805c94c31334267805c94bf016402d82e894bb14843164a5b87a6105252cc51d1321295e290854894ab08f4179826094a708f44744a51883e2722106c0370419293e32b862c949b) (ReplayFast.packedGroup 6 0x1b8e1a2834111a10f8622983e108a11b8611a87108dbf0a1c32546dd8ad624322b4c2690c9509fe3008516807b031427489d6804f18fc13f40258d3600f2011c41d08a5008624c800787ee164a002c5c30a81000e36e8023000e001400180250ad21ba45e686e30e162f1c38080210df2096c01386e11792255c5ea4027800e0014001870b179a1b8c38285690dd21b9433e87090dda1b9c11e80268043001c00280030e16008422c89e50ad21ba431886890dea2e8c36f84850dd6192a5d1cbcd0dc615a43728003000a001c38586e90cfa1c2437686e7047a1c144f28ba2978f001c00280030e1615a434386e88e0b001c00280030e162f3437185690dd21b9417986bb17aa1bb6011802505aa096a013cbc70dad00863828bcd0dc6008c01289e504b615a437486dd004e001c00280030d1219f434386f50e121c045e586ed17ae192c2a78bd30dc2008437c89570a852f5e00380050006117c38d49e5979a1b8c13489e497a715b45e986f8979f107c25584329797001c00280030c5e18cc5e54bb781822eda4bcc6530c59239e0e888e685eb08d413582f50196098a375c6eb004e00942a7856b12f12ede0a480ee8043001c0028003179e15ac38086f1004e00842be8bb697ab19f43844a7d831a29f25e9c027004a153c29f4bc9804e00945e2c5790a852efe2a7890c960f19045834acb84b20c4412d43a7865e0e9a377c423159515a63728007000a000c3858bcd0dc61bbc2b48bc517922efc3848bd18c5e192a5e6c007000a000c5e6871a979f153c01380250aca25e22b4c007000a000c2b486d6979b1b94003800500061c2c31a82710dae15a43258bbf804e008c00380050006116422f8bbe8ad3009c012854f0aa625e2122c56904892dd60508b7497971bb43844bc7831a2f1c1304bc98046009416f825a978b09a41388bc4978f09a41368bc593ca1b8a5e1c2c9055d266e319899a97830a645744b5b82b2145428b848516b52efe2238718977b18d43164bbb8ada192a5dcc15906512ede20983a2976b108c4d94bb3814219041244bb186d227da4edc41d13b52ebe07b80f3026a057a5d6c5b30b250f9e1cf83e707452eae17988ee97531554508c51d12b5234e1a2834111a5116e22d8a10974f0fbc2504ba584ea23ba5d1c8ef0ddd285e0b78a16974316f42dd805c973f02d412b4b9d80b2015c2ec4b9b86d2299a45fc36b06da22fa5ccc2e505ce0172484c6670cca0b94173890892cb199c332853d025a25925cbc521172b0da45c9c5630a952e4616b82d914c601741eb8664971f16c43084b49883a11845a44b8d86660dd25c5c4130a352e2609082b4970f0ac415b81e505dd2e1615881e5056d2a7e15882b504122a7a5c1c1810a79091631f8244970314bc3158246827304e40ad4b7f87820d1a5bec6a90cae202a5bdc1810b7a16ec12a8259025201725bcc6510d52202a5bbc7750016002438648d182d623425bac641057e09225b9c2950d5907ee13181fb04c9026604c823b049124b62228447025a24b247fcaef11fd2dc6020839e91af148446b4b6f8016003401a4b6d88fa11ac4304b6b867611025b4c4110a352d9e2e1866496cb08ac1934a7994f211125b1c22b0c2d2d860ac832496bf15943df499582b21452140c28113292d7620e87b696b70f9420b4b5983e60ba25abc38306660d725aac4b508892d4e2678668969f145428d83e9082d09160b6824496972be42678b4e9253173449446ff969621ac37f8974969b048c28d4b4b969616e401280270a8114062808b4c8ddb008c01386ed0992112a280c0850112140428d4b51899211125a7caf911da0b845304b4d810a022428c4219899219a20fcc031005a114a0d3c1a7034607e410c4b4b922e0b8c4c24b49814210d25a3c47f096a2c725a2c33507920d725a1cb2f08910df61b4837c9683107c2174b3f897e111259ec3c909410a16142899496770d5c22343e787ce1062598cb3109312ce62d8853a966f1cac2cc4b35895e028c4cd4b339126147c4424b31827e1282597c11d012202e2596c5b90cd52cae2dc854096530f1c20a46db8eaa0024006800b0db52c9e09380f6964b002c3654b2380161c2a590c3b308292c7e1ab8542963b0d5c2204b1b86a21102210c421013a10ca56bc4bf0cca19a456b8a689633147c3ef4b178cd2199c2e788e2962b15dc3094b1382ca0752588c1c90b292c3e09c8326961b00340048036961716f42a04ad785c6247447c83d709422b5c2244a698cd229a43324afd95f2130c2628afc96130fbc51e4ad781222b5a583c4a7083e268623989a08ef71dec39c86a2960b170c3084989931210524c1c5b91306298c33249838b9e199c0f781e50a8216542cc835107e2260a581c52113652c06382878711262bfe57c84d309a22bf62df891d0ccd1dc6439885909c6219a35cc771001a002400586b895f714744344af98cca19a417185be95ef2bdc14682830f592bde3d982870f9d2bd657a827b050e1f2a57ac7ad04e21eba13fc2bb04fd2bce0e2859695e3074c4a84aef816e0b7412b4aed95da1ebc148879095db09f413d878c95d71fe42d187f495d304e40ae4ae78ba601741ac854095cb082c107816695c7074c554859495c32aa42c94adf80ee0fbc2cd872f03a92b76328864d10212b6e1f983ef06712b66327864d10d5))) (q (q (ReplayFast.packedGroup 6 0x8ac1954b9795ea192a5c0c0510c261844115841114c224743364b7f8b3a0fec3084b2987ca2ca25bac0cd00d92dbe0f0822e9693014428481571472185a1f9c3f3010d2c4e0f782ae95f329743ef4adf8f9a08f43e54a3787960efa518c141061128ae25184990242043a513c093021d287e028800916dd28763f08ba10fb9285e4c684a3093204841ea84de942b0d044d34a038cae2f22500c51d138927fe028800b001a002438449f386ea0e7c1d083cf06c127a602081bc93c301040dd499b841e014e0288052931f161c4c746e384de28c22d3c5a713351366028811d00b9135626a805909b1007600e86e2917f00c445f49d3846e2dd24ddc63f17011dee3208b488df71bec3bd49a18a3e2fc201ec4610079266e31f8a168f0f19044d042858c820a123bcc3f715bd1dd628f8be28ecb117c4cd47558c722f3a210c64108410cbe1978b7e8daf081c58946cb82c61b2a106c0510016002400686d6811301440058009001a1c52043c0510419014e0058af880a31e1c02980510eea280c04480871376186a029c7550eca014c3bc80510eea15dc501499d847a0992488c18b086d1e2e31d82c10eff09ac4f947558f0e01443ba875514391da60c68b968eab26743bf87550f0e24444a78633180e1da23bfc7870c6a1dfc3c5891180a21dd423c891100a2274c3ba49cb8e560aba4ddc0530ef2170c4ce49af8c8227a24cec77f0f15265e11b8a5c92f702d44b1c29704b11e0e14982548efb058c0c3476d83a61652029c78713761e1c0288775132e1e1c029876d0f05020e179899c80d70a5c24180b51575014e0288775145611c423c87690eca149c51b86650b3a272c3be805312c61e1c31885531209014e5138527146e272c02986650b3a1df428e8089010601ac2a787870c622414296896306760dd41cd477f80a21dd433d87868edb014450f40538696014a3b0c23504c9014e220805308911d6614a8b9e8ea314742a4474d837a06ec0b081888a0316cc33241fd83fa22f2028c7510ed201443c5850108b2120423f87870e9a1d9431789e114011d46028878b0f0e1d4433c87828ea31df44bd87610a0212143b2876d0112021c4d786170b3a1c7c3a887790a4216c43bf4751810e022430b859d06d2153c38f87790af21d442a5818d0eb126be3b08501090a1d943b6836912f6153c2ee89ff0a8d25ee3b687610a021e1c24287650112021c30c85dd13fe1df41b4855f0a8d1d863be874d00a21e2c3c389e10eda118431c89fd0e9a01443c587870cfa1d844f086790f0610a4280876d0916107423086390112021c0418a750c3617a44bd8759018e114c32583650ac215141ce875104ca14e411a89af0379284e0bd825a93730cec29d40858176096a034c3bb0931019e48686da80a31db4033806900d601444dc86b908461e1c04480850a2e138428084590efa2854601876508fe12143b4874d0c66284a028c4b900a1301e25f8050980b043415a4c0388d2267a4c7c637131d2f8e31e856717c5300608684a097ff157c3254bfd81ee03d404780d097f702d42224bf987422e341d14bf7845a184a5fac2e30b7d2fce16a82ae97e3167c2c44bef83a616625f3c25904aa04a45f34bed84aa2fae16882d300b92fa612c82550a7a14fc09483d717cf07cc02e48dd83a223725f2c2b1056e04b40f2805c97c7167c4c84be187b204b402e4bdf97b6133c530894717bb0b5c3334bdb8cd2199416c894697b311d44864bd78b7e0b9c3344bd5889214e412d4bd3882611fc2884bcd8eb2002c004800d0e212f2e116861a974f2e9c24e46d98e9a002c00680090db12f2611a863f13c52f1e11a826b04c12e8e09480b89743177c3ef4b9994a60984131818d018e1e8a529c85b14a6201a484c39112fd000e00189089723000c5c848ff800623fa5bdc00317312dbe0018b6e9253000c4944b4b80062e82476c00311d92bfe0018afe962f000c5bd496580062592496c003125929a60018a68961b000c58b4afd80062bf24b8c00312e12be60018b0c95af000c56b4ae780062b9a578c00315f1260e001898295c7000c5714ae180062bc2037c00300dd2aa60018ae08e6f000c39b406d800601b201ac003006901c60018070806f000c01b4039800600e24a0c0031281298e0018a628ba7000c2e94a61800629824a8c00312a128e60018aa89317000c4c54981800626024a3c003128d249e001892692eb000c4ba49858006261248ec003123925de001897691c7000c47148cd80062332475c00311d50176001805c91bf000c46f45bf800616fa46cc00311b1274e325868513a61e0a4dcc089010a26e24f2c423147127562ad8bb092af120c05c48d1890603ba382c3c907791bb61ac84488dd7132433246cb83c6075235bc2df0cd2000c16f86cb0d6e1bac47686ed0cce24a41ec85d50e0307c412a46cb80060b7c35b86eb0dda00541348293052a1c2c36586d90ae6199c49486cd0c621a1438684c913aa1c62375c0030dda005435b80570e161bac4a746ed85be1bb42e586668ddb0b7c37686688df3048c19346ed80061bb438582950db20a4c36582690d6e0b7c5308a630e1a1c6423d86330cce170c5dd86cc8deb049c0ae46ed85be1bb4116822b0cce170c0c382548ddb000c16f894106551bae53086850e191ba633486e78256095a372c0031695) (ReplayFast.packedGroup 6 0xd7429b8cbb03561612662c88d107e224c661c9d510c133063ee87d50fbe27543e841ab82ce06b40d5832b061132f60098cbd118a0eac1f283ef06b60e442bb8511196132fe427841d10bd32f60af8075131a003c009836100b205ce08784a082bf01dc0b98ba7055a057c29b8cbb8af232ca653c62f0c62221a4f7c3170c2d270e31b89c282bf05cc6538ba7020a01d400984f5118a0eac1f2835d07220e4c2be851100ba0bfc0af844513de2ff45978cb982f22fb2653c173197215dc27a85ef194d32e64c688c4996f210465b889893d7221c44787c913d61f9265bc863112a27544474cb591160da441e4a4194822204290887e9967065c0b34cb18cca3292657c511194932b645088849957095412d82970175127e4aa8ca482e713d424f8172987b18dc31c8848893f127c1d58c3c893f127c154866a82e705cc29b8cab174e0d5c1ac82ad055204142c2816700ba06ac0fa4cab82e614dc27a8077195615ec0cb8167055a1272655c01306b60f2424c4ca9911a20fc449889717622182653c01306b60f241e7837107f105ce0b982a9174d05ce27a85810afe0e340b983910a22285a0b9cba706a60ab4082805d02e607d40d58166994b309c44c889b0d0a21f2651c38b079e0d6a650c8f304c1327e02e83b3155132760a0813b056d024e09d809301a1326e44784ab10d1326602c805b05d9325e2bb894c992b0bdc17c88bc96a70604149825c930b2d4c4c24bff85122ffa649c3cf07aa146a648cba7147a1282647c4bf161a19942dc8929023e04a4646cba7094228f42244c8b8c2e18440ff81e10af208ba644c75d085e107c42a4c5f80ba317462f4969882625a2643c579170532160be825c95232a4429e4c838cca19a417189289903111c54b80b898ff08840d94c7d93a61e8a63dc47708ea1e5a63ccae9064d31de48e866c98eb080c30b4c738c3218440f6822e98e30034004800b0e3531be344808898db2074344885698d719f44474c698ae61f02633c05d06b21102632c1e9046113be2408c190889026e277809a98c70a640ac80f09543154c5504c6187b22ac65588327024e232c02e4ab187b207b4558805c922b15d448a4c5f8162095a62ec2dd05b6017262dc3d700b9316624e8499020a0ecc02e49a78c5a148c4d34c5798aa1e5413b879098ab0a3c13e87e88273146c09c851098a7195432988089887262c6218c518cce1994627c4d116f531360f281d898970b7c12a8667129e07c41ec85d49893132c51c4c4782ea0952622c6690cca310e2e48b7a9883073c0054c3f859a0b2c02e4c3d8cd630ee16c82d700b930e6334866505b224a261bcbdb13160b5c5314c3584aa27bc12d4c3398661efc2b0887e9867154c2b687c097eb221c2b687c880a301445fa4be180a22f825f2c05117c92fb60288bec97bf01445ef4bdb80a22f6a5f4c05117d11b9602886e4800701440014b9180a22e425bdc05116f524a602889288dff014437f4b4b80a22d2a476c05111d92bfe0288afe962f014458b496580a22592496c051125929a60288a68961b0144586497180a225c256bc05115ad2b9e0288ae695e30144578498380a2260a571c05115c52b860288ae095530144554400b80a2002a004c05100110036028800c94c7014453145d380a2174a530c05114c1254602889509473014451c4a3b80a228ea4c5c051131526060288980928f01444a3492780a2249a4bac05112e926160288984923b014448e497780a225da471c05111c5233602888cc91d70144475404380a2010a022c05100890176028805c91bf014446f45bf80a216fa46cc05111b130c628e85530a5930be02884c1097a0172507c469141d0bae05a82ea9387147c4e14beb83de06225f3c1f104b52c8e028800d1645291602884f509ee29125cfc4e310c12e0e0288181170614fc1eb8be691ff01445f542eb80a22e7c12c88ff03de04b41754c2d83e607c412e4c2b81620a5412b4c2980a216fc2ca4b2580a200345924c27984a19e433d8878984b21ec33f8896984719e433e8828955f051455749eb8aae147431f89ea983b1114224847f06b9306602884c709960172502c463133d1ba625e84a0854701445eb8c190b72198c2df85c1024204ac26782a30dd20ad412d81d302d2061c14986a90b6616e42ce88a30c4a187429788850d12208a151c05117ae30642df812b0cc616cc2dc859d05461894406825b102a228c0b48a04983716642c9820b03a9306602882a30cce0b545eb82e514c2202c16f880118322dec1e585930bd21a2c60d42a380a22f5c60c8657183a0b945bd866314c20f2c43282a310dd308633885928547164c15185e90d0a306a60fc20903a93076028865717ae3064151866711da16cc2678c1b10ca1a144374c1b9026195c4364c1980a2130c2628b7b11d92f5e0288bd70cc91ba602882d50dd223b257ec05115f9305e02885c314da259260ac05106ae2c7429d853f152e0f640f8805c972706345c9469387da0cdc1de40f980260edc0eb409b80a20ecc02e84bb01fe1272046c6950d26026c07c808c944f04ec5134c138246056a608c145181d288623a856b1441303e09e849c981b046c28b49e18afa2782605c04117f9302613e87ca82e306340c78170980f056428c4c038afa186a5f8c56906452f8e10f8616979f0c0c18086da9743)) (q (ReplayFast.packedGroup 6 0x164a3bcc0bf0ef214dc0af83d5167a33a425a897f12120e3424d8d2f1a2e126c1788309180e30841dc8bcf179a31c437186d89a5f345c1848c5d1a47348c12a4d17826e1462674c15f017e2cf43bc8d1706ae12fc6178ce90af23292674c0bf0b0a17a42c98595077207846744d17817e1de40af897f0aee126c1ea84a51a360c0c4ba84df0242128c1dc8d169a5b2ddc695c67b13fd2cf600883bb1679307e25d805c817f19cc0af8c1f017d34a64288861107e11746854d2790a62d5c4314d0b90a21d74430443190a21ea43f180a108612b2e095812d04b502fe05f8acb02be31d625f84b519492e5e40380c70f252b2e0af8779017e33d425f843f06ae12d429b854f0af206ac63a8cdf00ee0c245658cd5172e33fa63acc2f18ea0c046878d0a98eb33d463a8308817f1de429b815f0a9e25fc484838d0aee02fa692c6350c661f4a691c3190a31348623b845f0f3502fe25280bf0972347e4ba8d1b913a0cec684cd091a36347643d88970d1620aa68dcb5718d9342642788470d16206a5abc6330eb902fe65284bb16ae33d45d384a3147a01dc184851902b20c6418a8255017d337668486819846225c340882a96af3294178851919ba0c640ac831504ba2d5c6778d198cf2213c3d389df0fc1337656e8cdd1a1320b444d86871131337666e8c2319922054449888d0ffa32be11e8a5c96af21843fe87e30dc61ea2562c3f700191de6562815f16ae124465781450ef219d439b477992fa004c3bc800c981f07942cc4b5782be2b145a68c0f069630bc25f843f071a0f545ab8d1b1a320c0c1808d1d0be6002c6844d1d91562c44684c9ff0012342268ccc2f0ce22c44610849b092a0c245188d189a37057c5628b4d071a0f542f488b906c210fc6178b1116c6126c1848a31027a346604a806c85172bdc145882a9a2f27fc0048b770cf62c8a63ac21118e9345662e8256969b0f545a28b4d06b92b163398ac49a2727fc56ac00d0016002456a4ac582be2b1460fc011066a2cf2562cac519ea057c61784bf096a0f541ae838d183e342c1848d0f1949344643e846510c5343e2f78b629a1b329c44286371135342e67a8a3d00122cf267ac075027a28f42514c1f82be2b141c684bf096a0844101861719492b160af897d131a2b12607c98d12fa2d360088b3d8e36128a562c0110e3619cc251471b824204f4087415f967a1c6c0af4743969a111238dc67318b2072c338859487fb23fc12d415f981e304459e87430936057c19d835106ae0d64562877900121bc42a7867509da165438d8cdf16ee08340ea836908c6078430b83fd00292b1624d854f093a2b145d3810f088a015c08d8459183e165456286f109320ee42f4871b041a105c00a83690a2e0ff45bb4c0f967a1d0c24d815f181e05143bc800d001233d42bb80151a1619944ff4d0b828a002433c8b22981f2cf43a1849b02be01a467a8577181e2b143328d0a958b2b140044d0b8e1234263858d078cf2005267accd119ea0d6a3a1c15f167a1d0c60886731977126424e8b45174e32ea682c6350c621f6a65ec7f504fa1e823a1c98d197a32bc3a1877909311d0e4c6874299eb016c60d4caf8422164a59eccaf19ea19ac15482d705b22cf402e4cf582be32bc17f8cf49a0323c4678849899eb33d41828d0109ea29140448d038cfa27fa680c30519ea23c467888c5011227fc33e8b22995f199465749f198ba27c267fc893107e22343e387fd19fb1da44304cf388d2117c4174cd187920cd41ad4caf99e6334429b815f0602076c657835706b232443388673093228f41f28cf1020601745b18585044e07d418a8cfb8a2e3292657c673093228f41e4833507ca0d6c1c88577195d294e3f78a530f7133e662e825a99ef18cc317885299e719cc6794cf580ea28f465e4cf3893a126409e8a3d19cf01dc1844cd199a2057c648810d19e20aa43358c110676339a5cac18d1729339e2a78305118a00346734cf1947a0cd40384cef8ffe1f9443186e30f5533b6283861699d728f424c4ce999be185a668c67319a1339e4ff86fd131e1b32672c29704ad337e1c683cf0829334666f8c91027a2e9c24c83c9066a3342671c00900292b5637e86cd0b462b52458c18d11ad229645287fd04d620aa452c8a511611d0e250800d00121d0c1b04ce18c7a18cc4424cdf931a19cc24c4ba781222e9a66eccbf19ba1a0440d4cdd997e1074340881c95bb2b7440b86551129336e11e8cd9883a2972665c83b08ea21320b9c38d079e0d8a0afc17302be3044665417382be30440058209010e05cc29b8166998b331444b4cd599aa335e317863b0fc5335644d86350fc9334e31f8530998f2b3c663888682e7126c03981730026003c648810f174e0164668ccbb06b905ce0af8ccd02e5333e0e68166999b0c14183800a99970c140054cc7912a167c44c4cc18a3e14c20b9c15f198214dc0b98a3d0936002c0a2849b181e002a24dc211041216520b9c173093605146634cc98c5e18e4428449b893603fc663c00b010e08240b34cc180260d844c6805902e530f661e88870c7a214a0b9c173197b051409e849a82e7003c0b94ba7823a043a0ecccc10fc106ae454883f10c2118c43d415f997a057c03b8075001e13d44638499174e0eac0878057023a047c08d81d9035632ee1c88444854f08dc15341ab8026) (ReplayFast.packedGroup 6 0x25545fd8445016e02bc68d8da71b2e0f241a980450b062cc465288c51b41365e47f8d9700b9369e652853706b22b9c47f8d97855e071c6d24d1b893e076c05f84451a36365c6cfcb451b3d36860ba800b039a064c11182af04a206ca6cbc38d1b35346e05b835911fe017415781cb038e13b4680449f83b602fc24f84a507aa25f44bf88ff0a6e15dc1588acb021a02146cb84b91a3533c612d80e904a9333e0058ccf15ca080430b449f817e076c67889551802368424f8da5118a34b400581cd055e0b2469a4da58e16368e384867b0e19127e6d0849f03b536860ed80bf19e2367e2768498999f333c0054b73907211a442d408585922dcc0424d9d8bd2327a6cdc4ed0a21365e29b835511fe0ff415782b1020a136405d81c716e6308c3854cf18792263447f8537055e0ac41fe810d09b2072c0e38cf09a3f35446488a3d00ea2e9a606c27911dd08ce39387fe83b708cc60681db097e25fc2bb86758972129468f41db981a0f541198537017e153c33a8d9706ae130421f8c2f194a34d42bc8d990bba17c42f485ef03b635cc0f28d9b148a128c4848cb302121c2a6cdccf90cf6223c431884113ea225267cc83510ae21d44fa887683b708ac193832303ea33e40ed814d053d36665b1867707d2337a0edc5f10bd217bc00581da9b2f25fc2bb8ca48ceb303433a84a504660cec2a784b509da25fc6bc838d0af615dc6cb889b10a221843408c0708c21d726cbc4b51af213b46118c071b2b11846a3caed0c9524ae68c892a9847308c6a34d9384f634ee234864a96db34ec5b6846d106136462408bfa863b096418e825a8f0731743c14d8f8a120c9a6c6cc8b0b29362e02e8d89816613ba010c3b90041087610e81f4800f0ee40034d8783d60bb2606c6651819360e42d88db0f4535c643c868710411186675886110a211843d44ceb9a42210c2368798981b303427b82331a5a33ac03980750a6e2cc424e83c9026604246a7806d0b2232cc2bd841719f533ae27b807519d534b627b8075166212741e48a3d0bd2353a606c233017e35c41ac83571a5a13b424e84991b02360c46384170206303408741038012040c6c2cd5d00b9360e2768d73093136062768d731aff17a433b4d2d994a34b44638cdf046617a46becd550b2a185c645822b044a0752696cd2d19492ade08f8ab69a5b02fc69a8d73093213d466f866f0c2e08946968a4494a7201c3f7881d05e6294a6bdc7eb133e1fda6b8cd7109da12646898cd08df304a437c4d79999233dc44d4d778cfa206a6b8cd71194935d61918327053229fa6b9ca3d0ef213d433b4d71846615dc668835b0932128402c83cf09ea24242f88617044a34d26b7c8150f8e22344158d6d8e4e1ff26b5c82905e61fea63acc750fd935a611e87fc9acf18fc124408f8322032445f4035811e00d26b2c631109131d6179881a846731d4119450b85260962119c50b0465358e2c9820b0b31358613882890f21142e28584ed1a12126424e8391071a26342898133197524ae43188530fca24ac3d54d5f84d20ca26aec5f51ab707142ca4233846632926a1c17d04a90d7e1af8c911a8611123bcc3f114791ba62768ca484671ba411987790a01356617481e51851355e442863f0fc535566208594839307242cc4d5393da185a6a7c0ff0212353c02e4d518932350c25042338dd217a411983d512fa30bc1ae838d16c608cc2858d3484671ba42f480bf118e08cc1c68d510cee2d8c30b84f7044a165400581d49aa308cc2be838d0dd217a42ca861703fe2dba6a7cb1100d9353617987fe95bf292456f4d4b84f6192a6a1c13f174d34ee3cd84690f2d11ce43d87a908e6214269bc885107e2184508888c9a270e441c6851095a71fd43fc8aeb15a534265a2835d07aa126263dc16d0fc91ba63748c758cca1de625f897c8dd308cc1c8838d0dd202fc19d854f1a6a1de44688ac58be2089430b48d189ea13dc6868d128ef315f41c98a170cee0d4c2f885ef0c0e0d7c51e84c1087e128c0498779121204cc19488d1053d2426004810e8ef331743ac8a7f064d1ba627685110a1712d44be435f893232ec03a8a3c84672d141ae835f0b0601641e783d50dd22314598810f001217c4111861683630bcc411415f89d60fe205fc0bf02be31d43bc890918ea0d441a68537017e2b1467a8333066a057c1ea833b1a12329425d805d09760044252830505fe350c00684a3055a0aa40fa8233036219c465583f901a202f4285850f01de1a04429889b10c631ec5ab4d0998ea057c1ea80bf12120cd41998ac519ea0d441828d3b001a0fa420584a30242137a63ac15f1a6e31d46844ac5866a166424d88b9055a128c0a28ac49a13057c69b80bf094a0cec6a584b905fe22746844d4b817e34dc6a4c2ff19b9351e44c8d458d0e20b26a1c30509ea003269ec7f504e21f6a69bc15f1a6e34f26a0c1cb0b3134fe5ee88e29a7b02fc4848335066605cc69dc305060e003427a85ef07f134e62bc857d06b933d60a28cf49213057c4848d37896a12fc05f82ff1a6b34bc43e889b1a671a2441648ab89ea17cc4554d318bd21652697cd1710561a0c43d4d178cf619f4410490982be25f44bf8577017e129419d890909720bfc340885310c6226c674c45f16ad24264be8ca50ef3238c16b8b0c8ceb10e448440bf817e057c3bc84910cea)))) (q (q (q (ReplayFast.packedGroup 6 0xe942c44af7985e1272462caf70c95084e2f8822504250a6e14d88c4987b21041b48862983f17bc30b4405880a185a4e5c8e30cc906160c281ef13952d9647f82b0964730bc2244173821a05cc4784ad5893a126408283af00b9137e08688f1170a0ac42518c2f0b2e04b41e584de92af11244ab8440872b145c1ca8514817b1cac05e8184944f0a5462f498d80122c8a495c4751229234620e8a0e8ceb002c006800918e211a43784597896e307a248c3b90bd6164a243c2fb1b4510c622c88a9076b12d422043938882112405a848c86c3060c1fe435d83061502159c2910c950a6e1da807085170ed400641f5996211c42cb417389460f2c47f80bf85620ad410481d6817b07bc1594021801a042c251400783ea02f44c6802107aa0d8400381730946238c25c84c50022129405f8bdd144e043c03a807302660a2c1ae8ad485172274670836307260e4419d854f0afa199c001891d053603d4145864b086105ce0fa80bd00420f541b0801106c60e440b9898d000e285c25184bb090e02fc01083d503ea02f41b08007142e12ec02e898d094630f41b1839102e60cec2a7810b1a8229042488581198e337461f8c07044e0c8c2308293125634b2248c491001a127e2f88676890f043c0998518871b20ac16087e286bb23540edc1e50ccd02f61ae81db017e0084252800703ea127c26284b9066a128c5138011021e04cc4ba8675113a0d3424380110676153c2bc88d1008e19dc00185dd017a03bc218838d0d1233e2286c4bb0a1a2d5e5b2805c893f0d740ed83350022001c01083d5017e128c090810f00ba01d40398133093e2b5446a81e503c20c9c66e4ad58bee19da24fc35d03b60cd400384a300220084090810f026607d41ea84df1af20d3425280bf0676153c2bc88d10cee1814303851908b2127c19482690c9634a255ac7b910b621743f7818d14ad127e67f838d0cfa349a1c6c81b16ae20721aec35d1a7e00821aec35d000e00841ea80bf156a0e441c6834d0af6127c66e8ca5187e12ec02e8c07055e0a7c0f08322956b0d7429b81f5000e00841ea80bf0a9e33441ad85850022128c090805d09be350455a88ff19552ad666e8c3f044e0c9c0ac8cb71a3232a2287c50f064d0d760fa800700420f5405f85790aee0d6c0098be509220654090810b001a01742f8821f1569086e3db818d0fd907d601084b5097e329401081f5097e12d461784c1000e02fc1ae8011066a0d2c251821b021e04cc56a4bc19a9a205a56acd350b0608a4686854f1b320ca42ee82690356192c69b48d18bd222e210dc0bf000e00841ea81f506ba0cd4617834b0b06128c25a84bf043634d2248c5ef0ced0d7605f802107aa07d425f8d0d096a30bc19d854f03b6127c1ae8d3917ca0e344f584950216350469a8ac51a1e2b520fac021096a12fc6528021097e0d441ab84b5017e076c29b8c2f09820f545f2810d092a042c6a081f51a690876290854a83eb153c6cc81f5043a17742f781c7041a31c437889f50df9086e1148c3f1ae907d61158c3f03e9001e4688021092212e426288e3000e36b41ea80bf0cea160410d887b112e1a2c41582271781086e27a84f7001a086c64f8bc1923a0c9c5e083228ceb19d40104cdf9a3a327e6b8868919231a1441448d18042124425c88e31b5a13d427b8cdf19220032248cdad09ee327a003c021097e1ba40038021097e36b41a884b5185e0cec2a784f511a2337c64840079b5a008424880071ac6359627b800c99c333846b288509b5b008424983d5017e2f940ed4dab855e07fc191421d987e087402e4da3844a0c9a598c5a30b490086010833516621262696c52d11093406428841d10c1333e13d87ec996320bc23c8846836306c44064b318cca008419a8b31193f1ba427a84ed001a34d466f8ac4992317c45f14b1383860aba10ec1c3043922be0b689c28b2f11d441a4497915e0bbe13b827b0f65088e234881c8043076c05f822300420bbc6588c591b560b2c66e42ef8cda0bbc33b84990b220aba010c22303b602fc24b8021093a0aac6984021817e076c111849700422c4c25082ab0bd2165a589c3c9131a2e4461f84ed1a69008605f81db0446008424bc66d05de31640e58d3085df2a1c1778c011b461c2a177c4970561008601081db0bd213b42ca8cdf0396327c1668d8c8447340469681db017e32440858dad05de15f45a288c5001617c40e681930446084a177cdad03b63404696849f017e153c2c1838d162619946488105067623442f881cd055e2b145f182ee9627076c05f8daf038e2c4c6674d2d8a6e34046d68579199d0fa61f483f70c2d333e0ed8d2d1b6213d42768cdf199d36c624c8daf147a071c03b8cb29b5f126424e83c9020a01726d6c0bf1ae61264658c4ed196134060ed8d01161230046d6870b17b6368e2768da29b5b076c6808c9109da0434386870b0d0a00526d5c1db18b236a616b866a82cf071c0b34da5846a297263dcc7b0f91367e6bd87ee9a37074c15b449f83b602fc24f8d1b07aa10fc6178a8d91fe2a341fe4d9786d217744a24d1b83b6255424f8d1b072210f46cb8b451802367c6d24da785921d626d2c5831b4e05d46d24da78b06142c69a4da19046168c4134d9f893e076c68d8391087a367c6cbc53706b20ff268dcd1b093e111405781db12aa36940ed849f017e) (ReplayFast.packedGroup 6 0x214c66d87fe9ca3217c712c7fb109e1f1422f8d4a9b2f204c33c88169817224433c8894919b2ec42a788cd0af632d433c88871c3a1ffc311826904fa302c3d54cb590be1fec427888308be188c134827d0f4e302e24281591815317e7238dfc9763222c33c888e919b1484466867910c62ec442048cd90be1fec4278cbf196a117c22983ed9bba192a1c1cadd0a9e2234449889b0a42395c62f87c71c4a365c44285a30ffa16943f183830bba23ea1c1c583088634d471e8e071bfa2634466838307120fb472884469b2f365c3e34e5b8bba256a72cc26d0fc53896430888d0a4220544288d791c0310747134d9790c222342bb8e01107d317e430888d0a42226c2a7857d0af220fc4428d0d0b4626444288c5f1a6a365c40a854f0a4221842be883f0af222142d1899110a20da433b8dfd169a38bc25289430316038c4cc87e298bf12d448f8c5f093217745a28e249caf224c446881515ba32943fe823d1c8a21446bc8cd910c13916221857f0a6636ec7228e470ced100606384008d4b35b440a437186e2344c2cb41718d861a940b84e5586020c0c4c64e53938a2182728cba70945393e1f883be926724cc3354e4d904e09dc3fc4ce780ea339a35fc6bf0881392e04482f3179939261fa83f1067201c2723c07500e617da722c4b51c0536ee25a8e2e968f17cc1dc8d130b2e1262560c5f31581026e2cb809b09312bde2cb84990766105c6dd805c915714cc5a38585083630bc57b844909320ecc26c441b82fe2c2a081cd55020601ba1b8c0770772344c2cd859303aa16ec009841b06e222aa516c5211459344e1dc872e888712d448f8d13072a04cc2214d1585263452721c301060627fa720c2270641110e25a891f08fe2e9c2214e3f90a6218c4e687e49adb35b44464e3d8be20c0433b4e0186d22e4c3fe4d7d860e137c0364b218bd216c47008b211af938ee47181ef0a8138e624e8517121304cc08d89089c6f12d448f84490a2e04cc5d34e159c6e2b0c24c84110816385271bc597097612dc2e3822b126226f271ac3ab00b938ce1e584a28437201410d84370fd938c62f485b11c590a9632882a49c5f1274224813d174d38b624d85951c571b2c2a04e2991c6172c5ee4dff81ce03a41944ddd84be152a663c3b91c52331c46344b3877212ca685c5a50f8d28563fe82f1191a153c53484a511c6257c3f188a5142a12e444e4a15911a14744308851083a205411e87850e8a1c0c68583e3142932ee2d98dfe919b26342c184091c5217bc52283f91bba0a2c1d586170bb223340f88cb313e201c25a6cb4d197538a651c84909c4f22ec3fe4e258cee388e09e8e029c43153c33b85dd12b615243fe883f031a15f43e34e1f9bfa380a071c22d05260e4c61782db02fa373c491825d01c6011270ec85308be218a70dc00b001a1b3270cc4ed1bed385e03a80770bde0c2433b49bd921200344de4e1585160efa709c2ff1a71384627684bb1c1f055c28b4e0d8df211242228391091a160c0a98e0b85320ca2703c4c11c0d38261828ae100dd381e24e80ff1c0b32ec701c49d174e1122590cb2109ea1052700c05900b63672590c5e90cee30842488b209bff272c02b85e903b630a26a9c5e90826354a1e1c0570785084e18082129bfb0c0c27b86769bf719cc156849c9a9f061c56542ad9a9e0ab4184401d813a00726fcc4bf0cd2199416a8b7b07ae0f346a884489bef12e4534447b8a3a241400e852c840f11ec23b884682cb081c0b281989beb04340384df384e21fea6f8c483088137be261866498ff0a4c16f8d4311c51b261d583af06e912ce3978d988327064c63f404f809e1b2425949a984e226a26f6c123024a095a4dac4a50b2e1d940be89b49bd735d41584de9947619926f3c66d0656054c4a34de589062fea6d9ca0d0a21182e3058db3128d378e2d2888c961f05145874de184120ac26efc1e511bd2d2611285ed1691317e25a8885111a147462f4ddd8c0e0894115898d00ba0eac1fc4c8d897e262c2808665128e28ec08f8c8c932b12044ca46df8dbe1f926edc41d0fd937662e582e10cd9375e2e586649bab05a44834dd3801a2dda579ca390bda2bca6e8cc3f05f60c9a6e7c29302fa06ca6e6c80b046e1f626e5c5a30d21372614b87a89b8f08b41498c5d064534b62088d2c9b8b182c2db8dbb1471370e1688d429b831f7c15f88109b7f31746dc4dbd82fa32aa6ddc5970a2e046c24e4db9853236de0ac832a9b6b0eec3974db3824a145a6d8cb7b0cd131662cb8c589b5f26346d6c10b170a2bda6d2c8fb0ff936666178c589a7330fc69c4d718b6a0ecc2078353097a0f6a592c009164935365bd866a9a7f17b411282fb16920c9a69cc2b1055e041469b4d2d8b6a001c6964d3783960172696c5b5076612dc1ed43b588fe0ed23bec1e30ef916be1a285af0a5934a63ac8d0f18ba0f5c0034d2782b225a268ec1330236056a35fc44909062cba1a3c6bf068d346625a8bd2965b34640c188e3165934660f785b902f62dec1d98c1a99f30a4c67c4d0f890622d267cc181162e1502291c5230a8d331e09084a296471f4413887ea8d8f1f4c13887ec880309e413243c3816e2c8a1bfc6990d8e0dfa152c2bf046e0a92148c28705221e3a1bfc37f07020f0c2004cb188fa192a299c533000d32a66d287fc91970b2c4654c5f8932)) (q (ReplayFast.packedGroup 6 0x96a399c3b3096e1262386ccaf0ffd13fe3e288fb0ff5110e0048e1a87f72b7c31643ab9baa09521b8cb5d0f710d0625289cc846712dc1d5849881c7205c3e482331059013e02780e31bee070665d81c1112e21ec3458afd1055070665d88cd15fa0702071c04f01c632941a088ab088615fa1a0c0e319ba3294027854f068214cc1b8857b168e0fec72a86770bea13fc4c643fb9af2329466e81df0cee17d427f8c7107f627fa27fc09b02a22c2c20dc1e903de0c9a1fdc6791c490dc61a0853301c63294027858506e2106c57b4371809e17cc1dc837109310d066bc80e3194a3374027854f168e0fec38187450f0a2054446889b10a2221444b87fd0b52395433b85dd0bea2634098809b03ba2184046c23d0a3a107429683450682151c2a48a8b06da064447a808d11790fee02780e3194a15fc5a385811af233740ef86770bea0fec42f867910c50fee2a784ff0cf20fec32ec45f109d13fe4ff88530136054411383950652129414c82930eca1eac05087e487f719e465a809b02a2192c1138d5e83bf0c041818e43001600240068d0681c7013c2f48677198e10d4071844303be14cc6dd40e3809e17a466384350cee038c6e283fb000e38b42c144358cee34d471e8dfd1c86002c004800d0e1a19ec4c643fb8bd2331c33b8dc50826354c24d82ad8b2e38e2071cd790a9e15f42bc80e3111a226c428883f10c2221422e851d0686264432e875c81c7013c2f48cc70afa0dcc2bc867701c634d450b8e3d1bfa390c399867b16ed038e02785e9198e15f41b985790cee34b46e283630b2a126c39980e3061228c41568dfb01361294588806d012a025c1fd8765084f218c33e881c87f735dc42940e38bd208b46fe86171aaa08340048c7107f61bc4366871906d22882027c04f02e2038c2138df7086a1602213c04f02e213fc2bb8a4119c2109c027817109fe15dc6708df7113a038c2a7897714d2238c4af88c48d33202c344880089ff013c0b880e30b0614cc58685c31c7619920b8c4bf14d1038e027854f091e038c2be857b1bee2904670889d02e21c0c3a28785102a2234449885110c2221444b887b0caa10742cf87fd13ee14b41b6836b068a235c516819111ea0e9c22886c309ca1a620b8cdf709fe23340e0817111161a1443a48cd8d0e1a2443c41c1992220820b8c8a102e20704342885691431fec440c6850fe513fe4098685101505c627f865502e113fe448868510ed05c6520848f03821a1443b88730b3e05c20e0c88315421f8463f894e82e321e443b8873108e177c29689f7068a0db448288d7145a238455083a7038205c2071c04f01c637dc2bf843592ea337a218c5cd1bdd038e0278579148233840718427911a21844428e2112ee2852071c04f1bee15e467081f501c50e0e344882481c7013c4bb804f0a9e29a4471895f114e192a027c54f0706233402780e3086215dc2218ca71a6a046422a8691084e22843a4846510fa1ef443b85a30b4a34a43a3443181c60e0c466804f0a9e160c2998431086a115427f8cd5084d1a46431867b10ad13fe1c983c3185e174c1ae44558ffe19ec3f9442788aa19ec21344559a961ef221ac3ff0c0a38da071c383119a013c2a780e31af210d433e867b08aa22743de8d4b0fe5115622a84ff1039115622a87e909ff349c6ca44559b2a349c177881b084b117c32540e38706153c0278d79086a19ec212887710ea215c07187f2886b38743ff84279a961f22212c383009e10943e0884b10721fdc5b9827b122910961c1804f1af2153c2128ccb0ff2352c3e14425870619f46bc804f0a9e109440e80e30fd110961c188cd009e160c2998d7915ba153c21285dd0c0a17fc561859706ba2b7c55a80e319b21fb2212ce3d1bfa3852071c52101c6107422f864b04f6336c3da40e38f6e364c417404f809e23342bc8a410afa0e0c0ef811901c622541eec67b10ed0cfe40b867b1015046643a867b111d038e2be857903be34d40d58ca70a9e038c44388630ffe21041b48e5b0232218c2be884106d2153c33b8e4307ba152c4318427084a21041b487890e0e21f40d588f511e6139422a40e38afa15e40ef854f0cf621cc379877310ae20d43f9833f084a396c42b857d106a0da42bc8e3d0a9e19dc7038dfd05e22d3470284bd137a0f742a588570ee61bcc0c588f501c626a43ec41df896a12645a281df1c2e0ffc2f886051c710ffe6dd867683bf12d471e8e1f0c0a17bc71c404f870623340278579194e15f42a7884d11122174665883b110210741b487f90233283c4a1825f0c95013e1c188cd0af2329c520857d0a9e123c348888710c6223c383878910a638744208343083a0df4127842f086a14b41ff81df09fe04640274691870623342bc8ca7148215f42a7867b136a1a4443988351326211a4dac87f1096264c41c4691870619f44668579194e29042be854f0d22208c40c899310351a461c188cd0af2329c520857d136a2bac3f687f50d221faa4dac57d0af226d441888431b9621624dac57d1bba08b42a789b5105e11a4325827d0d8e36fc3cc4ddd882212dc561433f86d211a42d1852d067e283c1f188f5128526d620e845f0c9609f44da8cdb86d2377450749b584d208b45918797136a36e4561841118b923361c18add0a9e329466e8e451af22ec462f8c0b1b2e2334728867910c6) (ReplayFast.packedGroup 6 0x23e13582f5178e098c047844e885708d44e242678a3a22ea046c267113a00743f1808d10c110060c6840082ef0a4c5c1408d8ffa214443d8815011a25d444d84ad1af21074217833b0866025c652881510a208f4446817709c2013c29f853b0302060c2e287c718ba289c0c682570f5209a44d54177883a236c38e87a9107e0a542bb88ab0a761714513408d8ffa2234442885110f61d143c2870302ee25dc4a78afd12e2225c45188e3112616740ee85df011a139406589d682ef221428e8ce110a205dc44d4267803a1f8c44682670a3a148444288931a6a16e45968ba50a661502133c01d0fc634bc44d890104cd08060de81b904020662133c01d0fc62054697889b04ce1954151889287c735b43e342a79c4e2052133c851102a3384700886082ef19444e3401d803a13b4446801d02ee1474290889304ce221427b8a4512ea3294142c5f5044a16c458a8b2084cf22340bb852111261474442801d148a099c69a4177902a21440bb823710c20a145bf865515fa224a142c2370c82226c3288e5284cf16e46ae89ca82ef214443d8861102a20ac341889b02ee0936345889682ef08dc32089c50caa32ec449416b8d9616520a4c61914b6184a06bc009001a035a07dc009001a002c37840d780161c62034c5b1093500ee1e98418803b123c027888d102a08dc00e88d700761474290888511261bfc44d82bf01ae1ff407d81590292145428b8069194614ec2dd8b5b0931052625d859716962b0472a841b0a7903ee4288ab50f51035e28e8521112622142d88815091e1bfc44d82bf046e214412180d71a4e05da06bc6410f5202841428249049a1f1c1348169045a150c0de861b071e011201dc8d7003a00ec44289850921030e113817f066100ee46b801d102a013c25c8527046e2184428841d0c8222343a287850e06226c32882bf0076225c45185a90b5e05bc2968661096210ac3fe869508f60f8c64a80c904ce064415380fb117900ee428864110c210741be883f1a4e104c3d4846101420a143bd89cd049209343e38345094a12c413481690a5205ac1168517018606f40a4803b01ad235e00e8df711ad23d6242814f0a29235e00e888d009e124428e8521110a224c2578cdc8b5b0d5402e44fd890a104c53844af8b6217a433b86110b2638b42098cd089232144320881511361944653426d882612146cd401d911a09b428e8885003a12444ba8ca4892325dc28e88850a42224c24885e9086909b644e887b10c2214420e8815111a1e14381804f003a09b42fc8ca512ea07043fe88a3112612bc1f189f711ae338c1b588f5084213f4228426d90c2225c4bb826c8a57103c4a544af8c82028c257843284db21ec20e86411136194415f84ad1c7a10bc19d87fd139a19843d4859d04da242c0b4852b0a862212136c26904da1f1c1168a73131a39540a6832882df16b40b78904803b2054121801c811b18f40464aa388ea2ffa550c6311541198e3318aa2982f15dc60b4c2b85ba30aa65ac55d116130c631a8c309307323c4c1498792be29846224985930a261c48e4ca184c6032c0648ca09423159c508447b8c7e11ea1afc35f08810df631e837c964312445904bff8c822ffa35fc4bf0d7d182e0fe860a98c30bec6d5450d896e1432331c66318c10a0632082808c6f13d466341df83be308a2d7c6370b5d2a3602d8a8c992310fc68f4c3188fa2ffa579c05715e52f862fa8e08967b089c6e74b358b962d8a548cb3d00d10a9e32882a6914b154c311470588c627922d5c6311861161e12188a481f301dc07c43a787820e9a1d4c3350e0907f60f98be082d70f8c3c287450e0605a40b5816d02de1f1c34a86a1045a1a3c198836b0f52152c2a38453018a07f2198c29913d100766488cdd113a013c446885110f621843f1882b0c8208dc15d8cb50752161c00e851d066222122c3c64116690ea645287e2803b161c15d823710a21904247801d066316e4548401d912e0aec11b88510c82218444687850e8a1c0c4518885003a0274124401d857608dc320841d049228d40b7816b003a0cc42d5847a86631a84360868f06d60cc41f183a8996b32d44284ce38c82225c44687850e8a228c442859f08f5324669a8cbb1922336e34c88149997179c0c88a5699233244665887b10ea215c43b8dcd0c66336a665cccb105620943e78827103a18cc11b8cdb8caa3362665c689196b1f8c320888d1126148432a8ca7846e394a248c5b1092132464288c7f908e2fa6344881a974b16e4596853c96ff19044e24b779b061fda5aec1830a792d360f58b478c3629cc20a4b378caa2712588c4310b862592586c825104620741be881896172bdc0c081bd037208840cc4af782f62fa20bbc1770b6214ec29e8cd1166d2ad61378bb282ef16c429d853d19a205fc0bb8c1a94d306044b14a3182d21dfa510cd630d96166250bc18d03490df622e837c942b0bcc11e8ba48aab20744e6879486fb14741a1855514220df429685dd16fd02ee048811d0175270642389c10fb11b9e16e86e68ac7158c3df49c190ae27343cf49b58f72091442e49938fb6167c3ef4901961a10c45bd44b9938212e4480891c9323257c4718c44922b0bc447748f38b4a1ee2470cba9100523361ec85da918b38fc3d548ab830630b42a047658016338a27fc8910a4213fa3aec1e903d6))) (q (q (ReplayFast.packedGroup 6 0x13b423f891f02e212641d98cdd0a2a05447098ba716a927c60818ca515fe337a4abc04117f1231e2b687c48f072b0441246e983fa2f9a35fc887128a223a31bc075077228aa0dac29d036918862c388a70fc50ed66b08c090f1d040e07481030dd2329425a847f093214442038a3d0769040e6478102875f0a64563410f80b20ebc036810e838737c40e14601860a2c4a2c5c8990fc20afc40944b3976e203a0a4c4f709ea03a456a800902920efa24fc1bf0b15040e25f8df90cca19a408181f30ba906c63fa81b114d905ae3f085650fb5052602c835312ad040e1a983cd0d7e1282074c0e9029205ac2f48cbb02050ffe31b8434835b14f430a81ff0d9505ae0b5814901d206b439984b502e2231c20b8cdd1c720eee18085f50ced06b607481c1194905ae0b5814901d2366422784b3035a0a2e1dd898c82d70524074817102d617a4081c6770c6e0a2c21a804f0e660ffc54884b5123e3424608810282d705240b880e9194a337425a891f118e12640ef83b30cee105c2fa85171a722422081c5b1020605ac29e428b94b636620e1cb43093906b625f85c11b51052607484f509ee13b40a48aff148a03a40a48aff0dd217a427684f709ea113c180828517c2089439b8ab51c1a28e20a4c4ed01d234d425f850119bd03fe310899e81d306b40a480ff01d2070c66240e9896a126448f8e3d0516013c074428b9c7a12d44ca8499123e0bfc08586771b020a2c2f78e4f0016112402d81d717862cba0e1c1ad029212d407f8995123e12640b88c5f03862e9c6028bb1196e19e441e87a718621f8207fc1ad029212d424c891f02e233745d2849f0822102c02783bf147a004c1ff85f10c021824484828b0a2a03fc22c848100ba0114224853b03322cbc686878319fe05f40db478398ae06ac1c9c5330c9506ae6358824829306b40b88ca51a6a052441f8893111a226c43087fd15ae14840278815072612942608c2f097a08ac5a3859d0ba607c468681ab0f061f8a0d5c64d133105260d681711a6a329471e81ab0232328c0278393098230bc25e8ca704560b6c5a385d303e2343429989f1029217bc5ff830317e10e4e0d6804f02e234d46528e3d09320e4c24e4ca7835a05c469a84551946013c08c8ca5098230bc25e822b168e174c653867b198f21cc55087d8994f11543f28aa1110d328e0b88d35194a38f417f86770bde36b45ff40e9994617bc3bc89091c72380c208860901fe0c0c02e832705b603a2651c4b509320ffc33b856f1479301670183c91ae628f462e83e504ae0c6428b4beb8ab2157c41e41c3896a126448f82ff021a19dc6b983f10bee110422481c3040a120415782c90171127e48f810b096a12645d2841108160efc1458305093d2e9648f84b51b36145c2408d1c8f071e0c5ca87c695af38f417f86770bde36ba4b7c7fd1ada28546e487c6829318640a48dfd07ca28aa246c22902fa06f21c9c0930726324451e8d7312de111418b822d0636123402380ec872706b424e83931c4603a6646849d0cee17bc4848e030892110407f8b2f01d22e92299c5530abe20da1afcc5d0eb106b627a84f709da2b5c646835f098230bc25e84151a6a29141158be106022b140fe85d303ce0c8c2c181ad04250d7e56b8c8d09da13dc27a8a4515ae32342768d3517d613d42f88be1044a0c0455a835f0a66174c37c844886bf160c706835f091a0a64194832301ce07cc62d844897d72b5c64684ed09ee13d45f58a4597fe29125f5cad7191a13b469a82ff09ea2f845f5800711960f5c29985d897ff34ac6e94beb85fe089422484411bfe12325f0c5f1044a05220e6c00b039a33341574bc7852e2e0a5dbc7dd057e223a5d2c3251b0e0ca256bc6e9191e2edc5d286e915ae19943348df916b329ac5ac4ba5974a2ede25f86e8974b13b4374895319bd2e365c88668821304243414b7f8ae220da2b3c56711092cb644c8565110d2c8644988850b46226a58ac3fd05a2078c15a4afd971a1a2a56ac4f51ac92b2604b8bb6896713d42f984b295831e8c42d880f142a1fda55ac1490c2e001c20a8449078e354221dcba70df210ec0ae84a1064e32641df40b98df202e2538cb9506d218a4533441987a21062258c4b1056d29b642c87f50dc61e8252dc1cb0b6e16524fcc10d13f223c251bc059159127e671989f893af1f6c11a87f493971f6443b87bd048a21ca2c5c5210b15057e203836f0516057a2b7c40b09d61864115831b0b2e145a2b1c56f0ac620da4d5c859106e21fc3fa8b950f7d25c653d85d28ac7158c43f495183a225424a5c81906fa208a482c1f1031124062cb8ad491af2f9424e41c391e207340e18ad500dd22f66ed87ee915708d455a453f8a7e07c429d477780b2015c2ed46f7841e166a351c6f70e6a1ddc35145d787b2175a03cc041066206ec03c816117d60aba3bdc7e50ffe08d43f287ff0f5609bc4d746ff9bc20ad2117c61b0c22081411746958b461f7a345c3a1073e0f3c20c4683894628dc24e436387ae0d8a32ac66312a510ae290842a8a9306342ae85488b5f1df40c381ef180914a62e28a6c8a47015c0c188ea89cb103c1ce44b98a82001c29e44b1970a075a24dc36b0a451246290864d13cd0eee18383ba889f113c08688e68777042c68d807309ee35f41dd8020889f17d40e88be10776166a17ace2917b5) (ReplayFast.packedGroup 6 0x13de2b0864a8923154c1be88a5138620d4134827b04fa05a43de879f045a27a2218c11908aa0cfc4658d351af23294248843089eb05347054431908e21f43ec82bf04e2192c2b081c3121622ac3de81690f3e08b4198442b820634d465282ff0cee17bc215810b17fe2632215c6370961040e27a84f7148901e617a88cb1a6a001c6bc8ca50602089471e8079086210aa03cc07905ea32942f888cb000e35e444e81030857023419f8455023210ac248c8a10cf6107458188948857211c43b841d1605040e4658d351af2329408188a1083a10ac2b388930ffa223444d84910fc5159e2bc8af513f910ae1128a890c2630fc6e885d30dfe054c53f410390ea211c35487f310ee10ac3ec407985ea34d41808ca51c7a089446580071af2290403c8431011a2b7419f84550206271c4504103908e040c43b44318592230c6308327020a0a54574407985ea34d41808ca51c7a13841128007113a01e40468455118e159a03cc8cb086201e445048cb8d22218203ccd35194a231c3fe888d164222143f1871d13b620fc3d485a50f8e0a642be8078918f128422a81190cf62a843f248a190a219ec429443190ea21ec66387f285eb10c44bb843112ea0bd4003808d19c2227445188a10ad2312a450c8a10ace1a1444187e11542222a2b3c7d904e2159a218c007113a0bd466f89910862023402788a716221a0e2b38689104a2294411443199be2644003889d05ea13d427b83bf0be2023434184310b86305c332841517c6238a341cd250d32229c6368adf1482159c344881b166e209a2b3c875114a21ca17ac56705ea337a1dfc98d18de374a087c0090d0628ac004810f077d081e103879908e21e7a31bc0130d05178e1dc8d130b3618dc00781d48323178c0c848ad845a27843bcc33102c2066239bc22d0526246457b81988e371fbc13887d48d931fec13887e08b1306042a14573820a38d22b3c2ff059e199c46588e312a514fe0f181d6832306443a84023806200b40118728898315c42b987b4897b02a415044938876225c463888288772b445af87c6872f0e5c44b88830ad620f21cbc3970ace20fa1e1c83f068622121d9c80b0fe60bcc41043978aca2dfa1c8cba709390e3e43a855910f10e2e475817f00b9094613b88ac843f17a45c741cd86460ca461f8c5d03e6049417641c390ea157c41a41718a6620e40a4c56b10fd042646d87a8820710744d940e98cd22d6433240b997d620e42b8888a800f03a4081800709da3462003c103191a001c2f4810901720ffa084c103000e17a46468d351bfa03a46b8844f1c7a08941808149050a1cdc70681088293040c0748d710bd2089418081490c32130437c8449071611120a4ca3900ba087c309410994723612003c103191a03a469a8007021238f421d814906960d4c0b88c5d0932128c2608c2f0456070c38d414982063234084843b15ba34d471e800701d20f0c68784930e9217742f7804f029230bc25e822b05b626f41818327064604cc1348523094629041d281cd11262c842c441cd823222942504149809e343c1e18e030932127471781330d9104260038103191a34d4074866f0ce602e4112810906a6052462e84c10eb231e2084c3c31a1e2ba4193832918ba094425e8448817313dc27a8103191a2912003c103191a34d40748cd501720d5c1a58353000e38f421d8add02e2126425184a5098230bc11581c3086a26f448481090bba33d40368327009e290415c81fd189a07bc30d8cb3071e073444d8b210cc1073608c891f0941070e08180e9009e25b20b8c0e906a60d5c0818c8d009e1de2003c0e901720d5c19d8103191a34d433781490ce61304617822b000e184c2ce81fd064e0c8c574829902e1001e07480b906ae040c646833b000e15f42ce8171876604642d584a082932c240a48c9101d20d4c1ab8103191a34d4222838b072218445488618829313dc27a80e906a60d2c0818c8d1a6a30fc0a48c01039a01bc5ff870a8173040c6468cd501721294617817108762b74027853f03861f8c40a889b164226620e1c1710206323469a80b9097a130421d8e3d092617bc4de830301d230bc115804f0a7e070c0848c810e9229042ee8cd5023212842a98bf103fa07bc30d8397123e2bd4452491f8aa626940db410980220422250c8730cf6221a0e1cd35029a0ca414c83b31866070a249c43b0206323469a8e3d009e29b221dc103191a247c69a41718cde02e40818c8d1a6a30bc11584c101d219cc0b8854f0aee15f40e1c3b319aa1a4408c8af50c9632b4688874708ca21dc59887bc81cb0c9c07283228293124c25e8103191a34d417f8be4817303a40e184f709ea12840818c8d1a6a03a433984410892120c6a88149044a02e4008843a8943040c6468d350942247e6518ad68943040c6468d3505fe13d407484410892120c59784a10562052448f8ba28e370424484871b064d1b263648c5d16ad1b2620783cd0d92186c1ce822d008528f640a896f10551de63bc8a3d081225b43088a9184561762536c10301d237f470184c1185e12f4115896d1379042608489bc946f120c5b843b396420eca4f8c041036d247e0088103191a03a40868c01060a0ac41df840f079a2b1451b44b58ba6325a1d9c7e3110a378c3e341718c2607f4191832715d203ac0728446820703a408189f1096a)) (q (ReplayFast.packedGroup 6 0x42e0428103131a042c40a87fd047a023456e800710a2218420e8d79112603ae52e888c810b021403c84ed021e013c0a78233038e03ac33c885e838f021403c84ed021e013c0a781c7046717bc2b78676838f01e4276814f010a043c027823301d619640038cc90cf22ec46cb8cbf0ff608f4156826904e209ec13e87e10f8a1e9c62e8db9038e089c2cb42ad800e213c22f80790ff6192c451856117d61f142038e1100ba089c0bf83310f4e0a6e06382650a8a114a0e3c07500f213b41c88256829f021403c84ed021e03ac70b8680821f03ac04280071992040c03c810f10ba10d43fc842b060605446fe85f7029e09a413d8329045a1f0a0a7c42b1112001c426845f029e13dc3e1414f886a01e46fe85f702a20c0c40887f9047a001c426822d12b213d46e087df17661e92087c1030922043c638885b0fde20742908c5f1bfa17740a787b902e7158447d414f98e201e40a88303000e210c116895909ea0c9c3ea879b057222aa087c08500f213b40278103092203ac32c8add000e332408783ed029e0c0c0a88dfd02e6071c156845f00f2054418184ed0536192c2b0855f0f5e0ffc3f5429b8a42117c20e864b0ac20a6c45d87b08537148420e807902a20c0c116832905260fea0e3c103010a001c03c80eb19921244087865907da053c0a883030fee0a6c08184910fee05cc042800700f213b40758cc9009e043c32c83ed029e05441818add05ea29040e387c1125620e42098e391c2214642cb88eb03de143217ac9c7101d05ce0818085000e01e427680eb19921244027810f0cb20fb40a7815106061fb442582f502e61264134827b065208b43db44999992192a17ac07909da001c2b0855f0f6e0ffc417414f800e01e4276804f021e19640d5881b0fd2117c17a8269114e315c1778b83029e25a458642f580f213b4452864b104615842af87b31032104c71c84bb0b2e05fc47542ad84d20ca4304822b05590a6e134827b065208b43e041c78fee08b439b84f50fba12cc45587a2821f01e4276800d0016043a0b9cceb08d2349c41741058abe2062042c00701d6332432c810300f213b433c8491010a041417f867709be17bc1f8810d109e217c24c82cb094a0abc0e38e49067633a2082c10301d6001c6648491010a01e432c86810356206c40e840b0bde117c082810d00b609b441188a504d232e4453410d80f213b417a4105800e206c22f841d0bde01e420584ed020a043447888a70b2e22941368822821b001c40d807909da0414478810d02e6129425b88cf162904162f780790816001c40d810b09da1c5414d890102be12941368819085e0d0c41140858cf2042c03c8007041a31c406b8bcd001a0024005808908be005417f84b1020a021436d82710c962a842a785610abe110c59280fb0ba608b454140858592021429f82ae892319f40754435801a002400586fc8863213422f885c885719f441340eb811a225444780eb15ba205c003885310c610746bc870c87ff08b420983271c7207f430d43ed98be3372075c08d0206001c4478e1d00f213b408589ff07da102c2f786770ffe0bfc416827701d6165c13682a9914a221a136c5c7097207a430b40eb8ffe01e427685ef0cee0bfc41682770816042c24e8d9b0a2e0414154815b01ce09b4075825710821f942af890c87db040c08589ff00f213b40038cdd05fe19dc26f83f107d6126470884a5096e165c61f82af03c60784042832702b2231217ac597093215cc24e410b80f213b4183810b11ae12dc24e410380f213b4003810310a2224c430888d0ffa0bd444b85f11c7a19dc41583050406013c00e88150c321f8c209883f06fa1c9c4b7888517061f1a17ac08d113619340038d7910a201e42768861083a22343fe85f919ba0c0433b820b040a0a166578814840b148415782c90383279c3f1410380f213b40038103009e070432c8cc90cf219f414282050be238f433b88270fd2206c40e82030a42117c30c84131032157c1b483ed11a1081603c84ed0382196433c82850206001c664804f00ee1fec427885f19ba077c22f86770bba081410782f507fe13fc325829304fa0ca40ac87a687ff228c2b089190f890bd6409823d0b161f8413888c1121a22ac0b4856117d61e9c4f887c4850b222c71e81aa838301e42768103009e001c0e0828505ea17c471e8e190cee1ffc70e882d040609dc30c84131082157c6bc864a85eb01e42768df711310a1603c8e19111d070603c84ed00ee001c2fc86871bee20b46bc8bb103be1ffc70e85590cee0814325826904fa0ca40ac87aa820701e42768077000e0c1433b808d0be2082c4fc82af19ba0ae461f82c9059612dc480849900de0f1c5728511158605a424281030cf21fec3f0823504e22302081c77b10a5023670c8079811a01e40e08ca5020617a41ff408d800e227403c807700e6113c2fa81c11196329469a8435044a0a14180808d09c2128422a811905ea19ec55087e5085609a4452442b80f20ca41918ded05b6367217ac8470e3a2a8445288350fb209a413d83290f7a37b42be8a3917ed07060e0807985ea232c69a80071af222746528079020610ac027808d08aa04642188491114219ec31b84a10e6e159c3e4463786fa2294420826904f609f43e488ad0f55124622a8119108e21f443b849109421cdc3de856784f6) (q (ReplayFast.packedGroup 6 0x103c36c846d18e1103e106840f08b2002c00680090066287c264843f13fe03bc0ac867d0111103e19d8459001a002c0048bfb0db618d433a85770afa1b344df8b248807263433a898d08b2002c0068009007200cc1d0841313a10ffe33e8b670e110fee23f891a87db1f9433c87e0878704b426e43bb879e0f5428b43b9894e29421cfc8010d0e1a6433e8813130e205a1c8c5110a32049c0ad438783fa04b42a083d5066a303c02e43858526370a1bec0070edd0dd62718343800e1fc219bc05709b50c8611e8722863b001c10242ad86863222102c205063a210a154caeb0ffd09d643388710b4621aa136cacd10a9081618e8a76840320b4255881a838f13245c641a99a8601720ccc0c708ce27ea0c9c6690b822982079c5c3192d0396138856b17b1037e333866505ae298201dc6d70ded00de06185ac804300ec01b80210532259c07382df19e20b7c14c81af0655008601b82df004200ec241829900820394113822100ba09d405480e703521adc06f83030649039601b829912ce0cc40ba8299008206ec01b82df0076039c136819881bf0d24006836f055100de01d8485006e0e241c28ca5045a293402740dd8af62f1a01bc03b0042037c01b807701b9008601082990162054c54a40df80e600ec06ec4850516013c1168ca4809f0a640208779037500de01d84850532010401b80a90012071c110828b0376266c652840f0c2a0f5c1ce40378076121414580410532037401d8485194a0a64020848d00ba0a64020822d081e27841ce8349006d00ee0108299008225ac027803b01be03941458bf9073e1a2c1e7848d00b903960108041007625ac1458021075e010414c80f30152037c0a680dd0072003411082010376094c04380e481bf00ec0108041053203cc054896b0516329414c8041045a10240dd8331074205841b7803681bb05d40c9800a819b001c27c403b80760084020829901e602a405a804f03521adc1d7814d06de00341808021075e010414c80f3015202d402781a90d6e05341b7800d04420b7c072403b80820a6401080f3015202d402781a90d6e0b7c4b5803b1b7a017201dc349073e0e6c2be840300760f44335406b87b2135a027c2990162054c55d4035967a0172010c0df004202d42238de507aa3452010c06b0afa037c14c804100422ff40ac80dd04090086035857b19c2024c2be80df0532010403a8073019a05040a681431576025c0588035070e0dd419b82ad180e0c840278021126e1352027c89d094a013c18e84328643214417aca99109d0ab60a081430a26329416f8321035e32aa01ac141055a15f417a803506920e6c20683d107a6329416f866a85eb050415681430af615f400981a905ea329218ec41f083a215217ac40d073625f428941a982ea0b7c655406b81be0a6402081a900ea0534585806b05ea004c4f942f581be0a640d4814d157601040a0820104a60c920d4c1a901520342156cc5d1c820172154c4030739037e14c80df04ae0a64070848505be0a2c652822d12da27844ac8303010d0a2e2be8ca484eb0a644b3426d80ee01cc11081bb010e0c820e3cc5d190a01720d4c29904ae01040d481c7037508164b38ca4835309b414c8259035205d4102426d853209640ba825702b2053418a819900ee083c00384f90ced08ce00880d0840b0a640cc81e986020ca20e3c967045a0c7c55d84851949065e1b2894282cf19941e9851a821f0fac1fb85188217199c33280d7899a2dea04dc4ab139902365a58541030605ec60d83cb00b902162b2890c80f3207422f881a803b0f0c428400780f213b404280d702ce026c03c84ed010a001c046810b003a1f8c3998e550776043c4c64167813601e42768007011a042c00e87e30ffa205411e889b0ca2013c6bc885110c21074446882b1ada28f43e38b8313c622120afc2750f51042e04d8085089e0a2a04dc08500f213b404d80d780ee17cc08585e2813701e42768085000e057c0b383bb013617a46bf8dfd05fe0034004800b041a31c406b804f095e1b340bc837d0b2e1bc42098e38813701e4276808d0776001c427885f11161fec08181df08be054404d8733029e106c08784b90fc22a844414167810a01e42768007011a06ac66e85e902ce013c25781790b2e367424e811b032e145c33e8413103a252c40d41979c3a20b43ff82770551059e2f4807909da059a0bcc5b713da184a0b3ca5b18b1057e03c84ed010a001c04685f90cf233740ef8bb11c3a1ffc1dd855913fe1ccc0878aa70fc9053e0f681f3064d043e03c84ed013605441dd800718ba0c9c192822703d207840f6831d052a32cc46a80350176051a086c407151d042e1dc85f300f213b44728c59094636d46fa4103801a1d92042c07909da0214085810f112e17bc33b8103009e15bc673410380f213b40858085021e225c2f7867705e21ff4205888d00ea040c17f810d105609b40a781970f8e31cc2c1818d04e6057c13082350fc6059c0bc85af0e15059e02d816707fa2fb425e870a829f02140878897021617bc03c840b021a09b4442808d1642224c00388511af2223429082290c32153c2be83c30a59043e003808510a2218420e8893011a226c3268d79111a14843fe810f0bf20214046889b0d02001c4288861083a224c2d0864d1af222342ef82ff093e0812087c8bb1029) (ReplayFast.packedGroup 6 0x19f434387c9130e1f121b8caf50bc61ef40ac86470c92191413483710f8a19e43e482df129e199c19585eb83da29821b8c15903d215142f58303001a102c2f7851706e2185c0fe832a86e30c4c1b845eb82b207a42a289690f6a35fc33b87c30bba1f04290895b0f7107a611281e886e30564192832b06020c0c115800d081613c428b84a51832095c1b888cf0f6d178e344867b0d0a1ecc3e487c505be199c61589468bb71f0c2d187be8b830f640fe8ab085eb29841708ba0811b0564242851a800b0bd431986410fc602346bc8ce1000a24a456585c0800b35e417a86330c821f8c48780048b830bd431986410fc635e44a78005800a17042fc8cde811b0bd431986410fc633840c087c7000a22342ae808d0c3e3692046c2f50c66001404688930bbe22322e0c2f50c6619043f18d790b5e3382046c2f50c6635e432087e3011a3382035c66900d6199a26dc2e709b500560588b26800b0bd40028633112d001617a863d0c66221417a86390c66226c00282f50c8218cc3f1400585ea18cc00281810f8e282c41580150d4900162e1800300090bd617a885119c233dc69285c10a6b199c33489290a6a2b2a2e0c8510b82211c67b8d2505be2fa22e0c85119c233dc69285af8b160b9417389290b590bd617a881b10a2338467b85af0b8615ca2d7cce10a76214467b80031a4916b6530866485eb21446928cf7121e214467b8ce1130a214467b8ce10b860bd2046c0150b722f5c48b8003025a02322cbc6871035162e33386690b9e29822b9c687109d151627885448adf0c94195820304611516279800c8a2717ac2f6800c836b15f40da450d8b2a0fc42cc43cd8b2a166c1e683bc8a170f5422344ff816604b422244fd987613445ed40d797ae035c01c44f99422219a20cc41917f113b6290887689bf194c66c44db94d6199a182c307060a0032056c0ad00d913560e982b4897b1d6405a8c5d06a6111a25dc3030602002225cc7a708da217a235cb6d10c21ea4235883e896f306463344b3816e132c22244738f4e11dc4274207840e11ca258c1f1030d128e0a18bfc85fb0bf4006449980b2015c16e80b116a6176a227c05d09ae089c6dc406f8ff609f43d3406d80da01ba0d4c6b1029501c61498aef18ba06a2037c07100de00320dcc0450371110e1e38592880730fc17e8326875f056424283ae87ff11d432543bf90a212ac437439d8a2e1454209848a85b3247419241b593e206d20f0c1e104610a3623f8b1c841b1214020839c837715dc60a41b38aea192a081c0b509022d4207dc29505be0c9205fc299127102262bd894c80cf037c49484cf05b219a2029c5b90cca14ec1ea8964807319a426788ec80530b5415a80bf00ae016c0f384d712a9005e1eb8440802b0b543338669122e24a42e78121159605ec05f400d80120832005c56d115d002600a8b25131a1584201800d0016002400b80890946192c13d8710802f0054592898d08060c2c146802900cd00564c6800b001a00240198089002e1c6400a84430cfa0efc343870909920ffc0814015806602244c68d03131a002c00680090066022401c8687002900e6005800d0012005c38c8033007213241df4039801a002c00480170e32310c36d803301122634141898b0cca28ec1df898d08062d4423f86dd01f5005e0198089131a00340058009002e1294343802902061b6c14183ff001a002c00486cd131a100c452820c802f003400580090e22005c00386b9083e263401980890806002c0068009007209dc33e83bf0d0e1c240818c71130e236c36d86d900a61b34486854f0ad613f407d40538cfa1c242e18579089d00a6044898d001a002c004867d077e1a1c38489870205005e4c6803301120034005800900a61c241df868702062f7c005800d0012014c3848033011226343438103077e261c36d8bcd0dc20a0c10680070d72107c31981b30d6a005c01486bb0cae31c427389a68367002c006800900a61c240d981bb0d75064e0c980de837726340198089077e1a1c5ef8102836700cc72540538066022433e898c806706cc6e9898d00160034004803300a6001c35c84b10a9e1264081822d03760a4c14c86db0db22c1c38c892717fd12c65e681b309462634201800d0016002432582710db61adc5ff44af8302142a0d9c1b318e1128e4c6800d0016002431786350e121adc36d439d882615f41d041b3931a100c006800b00122f340d98015073a1b6c138890d093326342ac820c873b002c004800d002a263435b867913fd06ce00386b90846287c0298bcd001a002c0048033045a0e742be80fb041a0da425186db052606cc24c829302b236e412980ec89470e744c6854f179a100c553439d845a001c35c842300a62f344c6800b001a002401c8033037606dc14982990db2031c1ce80fb141e08321cec413073a186c29c8904893f08b42be8a74834306842fd8750832723640c9449994ce1b62248c4ab085d119e2e1844f8c8226e4217443589c6116a219c4c90a0110b6216824a883b02cc0aa80ee881f086426481f30cc9100e0058009001a100c00a898d08b219e434286870e12374c0448c7108be11b438c86d9043213240ac891d19261102201c98d0016003400484030e32117c638440388062634006800b0012274422c800b001a002401c8033081e19d4209839a881f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2fc619854b0d2a201c567859d126205242a2800d02a209d428c861b0b0625a423f87650553277c3bf42758cb22c844038acf017e30cc3b7865b08261dec69d87be82932b142f884130b06184a05fc6591642001c13a8807159e16740a48301158a38f420984e10a121dec3df80bf08d2108c15488db0ec905262ce8acf0cb22c84403822d1262196c0068151060613d4194876504d2168c209877b08fa052432545a38cb22b3c1168b21100e1674498800d02a20c0c19482690a8a196c41b8a0d0a31152e32c8b21100e2b3c2ce854b0bb608b42d1830106062036498800c8b4708b44ac8dc702a210445628c1f0019152e32c82a90cb22c840cd8c33100e196c5208acf0b3a168c2a5823d101a0bfc43f819b135623ec20985dd114f2b1439b454b90fe06340cd8c330cb21dbc52087bf04ca152c226864a8b471964590865b114e168c444818d033630cc32c876f04ca250c325844d0f7d229e2d188890cb22c840cd876f0f7e229c3bf845f1149229e32c8b21047a20343df819b0b4622243b78da70eca228623688a490bb09bc4e948118cfa3682406c8110b46203241dc97d0a2105262998148906f153c5e58c328ef3317418984048edf1de43b785da900f128433d85a310ed20162428b8a8f7f21742d188588eff21342d188488ef720ec2d188368ef31f243b7c2a904f62c8234ac6950fb51d963d285a30f411d4662e83250646055c115805c8e6f151433b469984f6188a319c1510c6518566038ac50a8917de1148c028aa3056405f44679832112a1fbc6b9189e2f5a1cfcb51088219a4332812903e6316a147c4130e2103ee40a87e7051e0e7c407880707ee204c4c2880d0aa20c04408859f0a3e119c3c9815901f617dc3e682210b0d17de0ac80fb06521f3414c85878d9e1ec21cfc28f0a8a1f9c1cf8815100e204440783f71026177c4c2880d0b3e119c3c98587090a23822c3c159130a20346038515080e132430a446788da2034318880f0aa22a721fbc69910290e7e4078545097619dc40a86990bed0a3e400839f100e0a3c1fb8812851f2054400898708261f343f38587051e15142f88467101a1c443d886230d6e117c15c821910091c462be8a4c88cf15dc582428f930e1f3431a8413000e20242118191100a203c22f828f0c962294242854f101a14442528466873f205440087370432103c1cf82e902521c445a88481051d0e7e1cf88148e6f20541cf88010f9a0a0c38cc8051006203c2af8bd88def1c5437b8609800e182238ac817000e296237bc6e50ded1c46409868710011bde0038a59102e00e4409880107ef1a1c40a421183ca165201cc5e90a02133c5308ddf007100ce11684130afa127c30d85b30b86172c4a389811c1e055c1fb8b0f064e08440194699930e2b7c3e680071012249c4c28805101a1bdc62986988def1b944084699883e147c5de428f800e20241858699073e1f9c14788050432103c174812916a2201c5cb847f0846200c507880e851f1f9c3c9828f000e202420f8477101e201c5cb8a0f1006305c452880c8d9f18fc36741a18aa206822b4c62f177505be2a8816e832313245e941118aa20642057c00715f501b6057806c820304040364107820e01b2053c0a700d902ae055806c815302a40364091812201b2045c08b00d900460088110801f003c08840d1801e0342265c5610f8912662dc85b11132226c447855910c612643d5846d0ad21ffc13e84cb0dbf001432544cb818e16c42dc846d000e21c42118b4b0996138422844cb8996031c61181570a2a11fc38845698b7216c465244998b7216c465285b9111e226c2d88b4b0b76308c38c87150ad212043ff80051132223c2ac84990c9515a606081551132156437b8733000a1b7c2b480f08dbf03041d787c91132156405886de8def055444c85590e6e00143a88c6302561bda3a8c0470ad203d239bc0b3083a318c023471990c6116470e84690e66210238ac5b910c6226c38a8481090a214c4688840893309c413d83ed09321f2238acb4b02aa16e42d8800710e21c54399871911351cce05984cb06ae112a38cc8631132156400288530ad21c6427089d88e33301c28a840703fa077c192471590c6108c44d8711941e2102386c4e901962762385c8530c9e2112384c1250236135237ec0970ea91bde0ab8b4e8deb2ddc6bd8451133e031c3cb46f1824a048c12d432b9936212a101c32b04060c92370c48318291b761ec83250646049c0f6805c8d9b138c36646238ada188a36dc94f07b2199a101c20318c91b6605a894f052a31446168a628daf226432786cd800e21b235dc42317910b5e35c82d711b2298c33246b98cd2134c47646b782da18fc3bf46b585fe0c92358c0b5175d0dd63f983750fdd1a961958323026e1bd2129c12903de094c174465195b2194444a468b9872298c2e78bdc8ceb05b44dd46518ca621c2326c5f30bea0032324c005109a297442546478c7e28fa322c4cd1239190602d805709ae3762314c629084620cc3dd87f1172a21a231ec7ef08461fc2013c027109118e64c584c91bd22d42013c7d310361edc0138804812b0254036463796321f6a319c303064d187e52085ec8c2b203c401871f1009182662988110cae21aa2f6c0050c5914a62bb85288bc70f640f88a390ba617621b8caed15ea178c3de83710f66) (ReplayFast.packedGroup 6 0xa544c8880680630564402402f85aa0862011c0230e7100b6240840f09920864081844109fe2e44174402b8a52148c51340238e5200bc003872d084600b401887450ab2157c2a987410e421cd401185c703f2115c512845f09c21cc413a8724804700bc2a987350ac21c4c2af8721000e1cb401580230e4a2c7c1ab817f084600c40fc8a2508b21cc454b84b683472c7c0bf8a62805f1d1401781a28e2f28ec5a8470f82b2120469384131272151430a8c190602053a017c73d08d21c8422c802b005e00c44a18c150e69068e392802388be008a015c7450a9e00bc018875b0e7a11b4387845f0e4a11a439084590eae1c5c2bb857b06ae00ac0d14757800e1cb4211802d0062114c2a7802f00621d5c3adc9430e691d5e22f872508da1c3c234872108b222da39ec0070e5a108c0fc41a3800e1cb4211802d034615ec5078720834718d43a0854f0e26161414383570c961164232846d0e621c3c399854100622d2c4fb873c8057153c0b4802b116a1c5a015c713005e00ac14381a28ea73874325474f8fda117c3f742858c12223414288928e97296432b88708df733cc418847510851a8e2a7853b1145190e0e981cb020e03f41d8805c8787164c47c891c870316cc333891d0b6617a415dc8f90b2502062be8bf6809301243c2407f800e0234267844e80f7086449e891c80c724743334061898e2da202fc57d082629342a2849f055208b42f7800d02a218cc0fe8516809b08b44ec404980f60122025c57902ed012603f87630ed6017c030804b00c6012402686fb08d2020203fc7570eb608f44ca898d0e9e01fc3b582bb08b21194236845f0c861dcc3a58767008205f43a9837d0ebe0bcc124437d80820a640ac83af17fa050c0a085a3044e13d2019c2a900660c3e2e4891c85771d6c3ab899506fa1d7c1c0875305760c3a1bec00700be018402580630092013437d898d0e9e1e243c0822d0afa1a8c1be896d09c226ec25d8e3d0cee1dcc00682a90c66054435883d912960f0a3c4c05f00c2012c0318049009a1bec4ca897713850df61be84230eae26343a7822d0afa25b425d86a30f1219ec3b9855112e91a8e3ab898d0e9e018c030805f009a012402589b9182e1d4c55086a280f701ec4e882ff0ebd2746344867d0d0e27424ecc29913c1271e33785c10d6101ee03d8773138e1a243af49c780f61dcc33d86550f1101ee4ec89c70ebe037c3c4898d0e9e19e43c085510e9601ec3b549c78cfa1a1c4e349d9931a1d3c3b5846508da117c23487730e961d9c3b1893d13b21e2433c87810aa219f43af49d9987608624e9c57b182927463b989c78f122f7c3c049c3914a1a8a4d8c10100b901f647c8c3a80f71d5c4ca807b00fa26c24dfc48109de02cc25b49bd85322d8206fc2cf01be170433440818abe0da404049bb89c60df24cac9bb0ebe26543448772937726543b989bb0d0a1e024ddc9bb0ea609c43ab49bb932a1dcc4c6874f137219ec3c449b985be2504491499584d226343a7875704e209f413b87530e961d7c0ac8995135708b44d3c55112de31744d2c41103d20c0c2a2800d0a2e0f6460f4995931a1d3c3c080070cf225dc3c482df0dca1b644a786db09b6113a4bdc579129105f605a897b02fa13ba4c8c2f5171526363c2805f00c2012c0318049009a1bec2b0807f00f61d5c13d8a1692ff0d2c220497d8992170c63b49778cf21a1c34287890ebe26143b9497591b61d2a1c0c67d0f121a243438773130e1e02187c07f00fa0bcc187408180f602041c0496f852a36da356c2930d592596113805c927b11fc49e495580ba306449d49538ba6171c6c4494d87ca0ea2159c47d0565252e15481fd127311fc5c5493789023402078c0ed01e21214023493382b236dc48fc40b14e6186455e81fd04fd246e1218af504e21fcc3f485511ac124660f485448d6338f42f786b104fd10e62f885450bde003429e84390a81242e437867d103d242633b84bb1262102c115831b1832145a215c42b1125181619983f8887305441dd80070c0e181431985170a3210e41e149018af22fda478c3ef07521502471c86f0cf62192470c35708fe111a46cc23511d1235e19c809491ab16e448b8053165619941c3857b12fd233e00983f0918f07bc094805c918b136c03548af881a0d541d148ad8d9601dc1d4478b82d21e2a12cc0b504b120de0a88402827b04f400743f18b2a16641f883bc9023147c36746a594c607f40f686a4900f0b7c1018254856715d415947bf82d2092a12cc259030624b412b477f8c5e18c431a882d10461dbc3e7477b9a7620723b7c76f087f298c172843e8edf1dbc49480b705ce2f523b7c77b0ede24ca3bdc4490edf0d646a6443f94c6060c12d8a630306134c494843f0a81092615d824901062b2418740e9899203a23b2c31d0c591ac60a8800c867b0cf421746958fba196e63e884a8c37153c52b45db831a2952228c659164202fe05f8810818b108c27480c508a1152e14b86b0855308b40a4427598322f4a0a4c413180502fe56786591642201c2a58695017e1dbc6198149045608942a282750ef60aa43b285a317b21dfa2d1cc1913290aa613a877b0cb22c8405f8c330ede196c65842758cb22c844038acf029208942a2822b017e30cc2a586950826349c3b282750a223064154427588fe0aa20a4c6591642)) (q (ReplayFast.packedGroup 6 0xa1c31a824b1182045c16382c1014a1abc34e86970032069a0f1c287192e21cc0b688c10e760ae440584d5150e2fbc09084950279072600a874701560a1c2a484650e9222744548097016612d4439816d1241065e00a874701560a1c2a484650e9222744548197012e02cc25a887302da24840dac2350fe5065e2a48465113a22a422c844b06ae21cc0cb851d10e9065e05580150e8e1524232889d11521164225835710e605b42b6833b0c6a14c2061c98b1a6902ae2a4846508b222743de80c308821d2444e80ab11520d4c02e80b30a92119422c81e30f7902fe22689428157152423287bd032e344422c88a9113a030c3a480150e8e02ac0da8b1d017e21dc02d8873008221d40e482291a2e0a64198896d03de12ec19141c990ea154c28f8635145e0f9a0dac28b0f7902ae0cb88a90516001c02d87491152010444e845901561a4c51b894d074102ae22c88a9113a030c4bf845911521d24020889d036a072405583368393015c02d81c914722bf41f3433788b222740f1c0c3088906d62f9872e832f030c0cb82e10cd1065e6eb8cde818700542a484650e92227445480c304d20a643f981e300b6065c66f898b045207bc61d81b510160ecc48841978a9211940cb882083c71524232874901860a64410889d14c6065e33e8d1081871d244548041113a11640f180c314c601741a983d105160e8a061c54b08b222a444e8749002a1d1c2a48465044e030c43c8875071e065c2bd800710e60cdc17087f308320db42f08944883321d4379823504e22bfc191890305e2126c3a041978082106403b804e81871524232854b11521d242be80c310e601043ba8169009a062c44e80150e8e18d443a851d0aa62a0443a8873032e28da2a5c8a90e9201042a484651042152c64f877503e207bc33e86671a211dd62be82290379152e44e8a631a69078e0598127157500562a484650e922274454845903c61ef40208297004200546f241e3913a1d244548de50e92227405a8459088e15242328749115200ac410889d016a116419d835706a60d2c43986310ada19f46888b7b167e298c12d86e903c605a4298851f07e221da00ac0150a95152644e85490d22249c636454990ae1a1442f447b92a21cda142c6170816104441b800c82bb1dd441940cd80ee01cc06641138cd2199c089815d05fe1c84449888d0a42001c437865310c2108c14288bf0c590a163348667022605741428893111a148417f800710de2184211847b0e42194c535806b0db2355c316447b8cd2199c089815d050a10863fe800710de1ea43a588610e92268a142c2ff0ffa001c4378219000a214420f828482bb224c4468521000e057410c8005040a195407d89b30ff9057636e8893112e22342ef852102ba1f8c14987fd054715243e3415d8dba001c43788930ca60f640ae8885117e24a42698851083e32a4446415d911a16742938a6b0baa07b40a782a302ba0a6468542a39c8e2c3c33b41138cd21294333859d15fe1b9448b88ed110a044c15187e311462234428889d084211ea151c66911da048449287210546245c4428aff10a200144308a011119233e3fe87a910c223165cd883e89c72f5c66f85e90b66199c0968b7b08c70f2c55441a999f20d64038411581b2036c353811503510fce3ce84e30f3d05160a283f281ff118c07f48bf800a1dcc49484d312e522de2688b4d14c5068e2bd84d31252068a19bc05b066d22d614b8c848d9b1b3442f463f8fea18fc3e54805816a29a2356c3590d590d7605b835d00b91e2651085408f0b1f8434387ce84a7094c2a047818aee2c7a3b9c0050ed7199433384d112391d9e34287e0825f02cc09747638d0e220a3afc68510e50f7e1ef8a2c8d5b17142a1417582ea1ab23adc7a308da216a3acc7a108da21623abc8930fbe09c43fc474b90f62184271800710dd1d1657a87c71cb21ff2378c0050eb2335a32ac2ff0ca91a8654587391289142e4b081810ba62b2c378851685d72fec6d380b50a160baa2e7cc8309a2298c48e85cf0ccd1a3e34786a089f313e441946298c520da43a28a71172614843d2474594ba1f0a024cc19002f005c02e402380460124469474180923282047c049011d11ee024802308f50dfe024802306fd1cf6024802319291ce602488be8003008c000468f80461a3a353c04900461a9a032c02300920192350c0490d411cd62e28c5c8e632fbc1e588ce85df11a4177864a870721d41c1888c8e530b545c4806a8e4335a440a47158b360fbc1e64713800e0b7c46244bd95da10ea0fcc74b0e2905362b0888a8057001c25e802b05be07e439040a9800e0a54164892505fe1ad455b814d0022003c054825683c307fc0f046b585921ad2265c7250f9100ae22b84bd00420a5439484cb194a15dc01544cb852a008422b84bd000a1c4c398864b176215642654729800a1ca4389843b0e63387433c865d8cba217a21dc64b08761cb63e2862311051ca6002889d0942192c3118bf50e4b19ec3de4721985601aa25ec483097919060098c1a83f312140fc445788ae09ec392834308ae09ec39087f30c821a143fd4641891e1d6422b827b0e420a5422a89670c8202c436d805c8e4b115c13d82df08aa1c8622b827b090a07e43ff82950e411c4e0ac87128e43056433c87fb0e272464693445780420dc20fcc1590042) (ReplayFast.packedGroup 6 0xc6633e87e8854b2bfc3ff87fd0fd61fdc2af862f000e18f43f787910dea1384618864b0f9609a433c8aef0ff617a451c890883d719e43ff41bf86ea001c31e8d9e837700a40dd81eb00520c64449888d1caa17cc0dd82ff102a0c04178838111360d2c28e88850b6216542c981bf0d960f9415289ef04aa1f8a1a5c02910c206ec1bb887a863306ec014887b0696218419b8319124e0dde44d800710de108c17f88150cae1c843fe862d03321bc43d44319800e21bc430842300520bfc40a865706310d2e0dd802903d7044c65241bb837607ac44983378a4222320f5c1bb00520c4c72a85f3111a07ac28e8ca5110a16c430b859308122ca20f5c91d00a2291a0ddc00710de00a417f88150cae1c84430842303d6329417182df0fc60cdc49481ba866f21bc32b80290ee618b20f5c00710de2184211802906260bfc39088151caa17bc0f5891d0b9210120f5c86f0cae00a43168d0d19aa1cd43bc40299a6a337c01480c309fa20540358b670a022ccc621800710de22143f1865710c2108c32341bb8c8e2212035ca6303de07940f584d3188613f452f806b0bd230a2035c89303762054415806b066e005c3c08b470af20f8a19bc88d0a421f8c40a8237000e293c437406b800e21bc21188608053337c035800710de34d45ed87fd00521f8c11a808f112601f62d985e90cce01f45d6408f911a2184428800509bd00a60038d3509c600a2035c81510561ff41798721000e21bc32b8851083e001469a887b0e062e7c44683370fc6218444e89c50a4a023a014c2d500d61ca4565812102c600a219bc4e3112622342908851000e21bc20f8653063300141534137800a198400383be806b102c2088dc718ba248c09b8157010e00d2187c3031afd0ab651c85130c222d8c1c4805d075a0fe213fc7fd0f522054428885d0fc5053e163832b064e0c3c0038869058e0cac19381fd04fe17c442d84231c7a13841948269029e22341a58337055a28e43fb86f9063224e42778b731b050d2e447885b065209a419381fd029e174c37c82cd05ba203c1a5854f0c3229d42838839088a15d434a85510f810d2e447862f0632192c22c892c84ff151413f87368657089430187368633212c447862f08490ab6446888f0c5e0b1c003887f173a0cdc18c87a302b2053c02e841116d2023422c84811072212c19582ac866f21fc4468c330ad6017c41c431981a62234447862f0eb6192a163c88d06020c0c19b8545001a1fdc0ac8157063617bc20587a3183e186413e85d3128e153c6868db3066e055c1808303001a102c18d8c1f128e223c2e98d0d10fe17bc30c854f14721fdc44681590f4609f418c83150bc6260412a87dd058e1f04325849f08fa20e219bc2ff101e1fdc11e830106060034205854505e2223428b8519068e0cdc24087a310b609f4477434786020c0c006831303fa307a19bc301060600342f7840b0a8a145c11c888f05fe203c44683370f82248c1168db90fba358434a4337800e0c04181800d0816151428b85ef047214643fb82ff111a0d1c1ec827b101e08f4178888f09ba0cdc09587dd04ae0a545cc4347911a1fdc13d800506020c0c006840b0a8a146422c85ef13fa184219bc84b04861a542428335925620e2198c22b080504561bd8114865b08d40fd42c78b6e002c44442c1882611fc562854504ea1464115815110190a2e2bb835708fe104c12583a302fe010a125c47f18322c7211dc299157d08e659a8a6083c708b46dc41db8af208b44b88bf6839316545b78616836b23a43d94197820e0ac2094c3650d7d02ce19a853a81471b3443c409d813a028c34740ab8cb213843a58c27119634d4000862f0cf6001c4328b7901560fcc2708455000e21942118e3d00020464059827104f61f641b8804b045a1dc408b851d001a17bc33b82ff11760cfa059c4e11c7a02cc3254117860613d2059c1190ac202cc26584bb001a08b427a40b38232153c0e1856112da08b426540ab884619ec5be862f0cb21154069827d015608f411a833f0fb224941648a7f0232248c27b84ca815709f431689151afe13b408c40a5905209dc3fd40179a0a355a00ac4c9025207cc00b400188b222a444e87490a92119400a887306ae000422380b312522c742688541118e199a000c001194900562a48465000221e400a86791a2100562a48465000221e4055819b002a149c44e89cb15fe327a000c0ab002a1d1c2a484651152227408b8c9710e605b42b680a5065a18d43798377113e065c31580010a5e0f1466941979152152423280150e8e02ac0528459113a045c64b88730696111c04b816d050e2482000c62b047208ec6698001068d045e44e80a511520d2c22c8a97015600543a3854908ca174c51c894710e621dc0058d10814b02ac00a87470a9211943a488a9113e227422c8197022e06ec68881b5014a174c51c8873001621da052cb7903760f640fe859d094a18d402b80b3024202944cc880a814b2cec43985d909aa02920dac0150e8e152423281b48377134c4a34117802a1d1c2a48465036a02ac00a87470a921194454889d08b2072408b8877088e18d419d835710e615b40b68cc0822f065c44e811709a2298c25f81db07e1045e0cb80ab002a1d1c2a484650e92227c44e88a908b234440f180a5037621ca052c08b0bf2034c1bb816d0ada))) (q (q (ReplayFast.packedGroup 6 0x18a4306874c84db211401a881f10de19f43438871188621b20c8c93511fd0096353802506fd02b64bf80ac82df21bc01a881f00fe00d405788450322085a057c855006a207c43787f104ee09b43eb8635015e20cc23483130c9502be4378545015e104c43487110f76158413687d70c6a00d440f87f104ee2154325867d08be21c40b7884484db00d40578239930e085e485887082df0864375847f002a2d42057c86f006a207c03fc68710d901ee20985770c3100fe3dd823910dd00d603f886d00f621bc33c887104da193417a807b00fe21bc436867910e209b4326886b130a219c05780350fae1fc443485dd061613ec2cf886f0ab204444a288fb07be167c2ac863502de26b451683a707821b0c36086ab0d8a085c2fe8379007d0bd632a860884db1b9472341739a6e0fc203fc07b00fe180c2f885ef0a8a003435881fd0c6501fe437807f10660aa43dd817304731584434417390de00d43eb807f10660aa43dd82870826243422c82c10c2a211423b879c80ff00d43eb886f02e6219c2b5807f10e221a428e82390f7605b413684c9120e2112136c0350fae05cc43382390f7605b403f887105ea21bc31a866d05720b3c51a8808847321a443780350fae08e42a88c310f3908e60b9807f10e221a4136866d18ee08b411c8311134909b601a87d710de1324136884515461e7211cc17300fe21c417a8867006a1f5c18a82390cd90bd601a837a847321bc2b5863509920ffc422407f90de219c2b5807e82e721bc189886f006a1f5c31a807f10e221a4618879d02b2249c42284750c9609a414382f50f7631dc06fc22d12f501fe1e2803506ee1f5a03dc07f00f621b40b9823903b61eec06f8871006a1f5c437841910d215841d98833084b104c2bb8610883301fc03d886d02e608e42e98157063f0cac193423981be21c401a87d710ce0c7c11c83b3106508e603d886d093e08e43dd43f38cee34fc39b423982e6037c43883c500f621b403f886f0c461cdc42a822508da08e4193431f80f621b4437856b0ada20cc24f87ba82e7037c438807b10da00d43eb8173082620cc18f83b3878a0dde437890d08d2215218fc07b10da05cc209883310de0c4e2af886882e70ae406f8871078a01ec436807f10de00d43eb863502e616740fe831310ce174c0ab851b08b2192c2a7832b0c310c4e03d886d01be21c41e2807f10de00d43eb83130f761544116849f0f3a1864419847d177d0c4e06f8871078a21bc01a87d70ada19d211cc1590f3905ce03d886d00fe229a06fc0df130a219a06fc07f00f621b406f817304720c4c284860d064d08e60b9807b10da01fc43782390cda251c0ab8325064e146c134822d08b2188c3dd417380f621b443780350fae247426684110b92184430b854f045a0c7c3dd851b050e05ca06fc0df123a133420885c90a2e0c7c30b40df81be0c4c4a3860d14f50c4e2088b8118ee183c28740df847219b4707894680f701fc1f9887101be0c4c43583f310e220244c28869148221543f8886f006a1f5c31a89d5136620cc03d820486270fcc372887081f307440e58643001a0eb407c89b085fb0f4c22142d9923a0b64191815712c901fe43780350fae0ddc03f426d8992133c53084cd05c2113a0b9c4591219057617d82fc80ff05741788303060215143f8800d02e62614372886b10aa21a4136886d196a177c3dd807f080e13e203fc86910aa261443387f105e200d43eb8313099229842668ba90dc60b84419807f0f390c4e18085450a2e0c54334426d881624c430c82390c1619a20b9c7f110de00d43eb863510e226a418981730c32153c3258459180e09b2189c86f081619e4436415d862621bc0ae886d076619e443843b38cd217ac333417387e621b20aec22d0f7600d43eb82f105fe1fc452488e910d100d643483b310da21bc3f880350bba17c42f485ef10d612ec006852102a225640b987ba806b05743f883c5084a10641d9886d0fe206343dd822d006a0ecc436886f02ba1fc40c687bb00be20cc1e2862f1a762152212c3b310da21bc0ae83c50c5e1cdc1128855006a109454d879c884b0a540ac81e888330bc417f8437101110262058411001a317471e8301044a363a202c22d05260c8a01ac54f076621b44378619151229d462e883312de15d402280350f750fce33c886e876721bc33c815d90e21b9416f886b130a219c1f98219108a057442283b310de15943f8863100562a743ce43f390e2261c43643d9881a02321afc159090201841af43c591c60dec134886f0cf2242c43687f104fa09ec3ce87bb02b226aa1d9c86f0713117c42a437b8fae21bc1bbc2710fe10d4e3258737000103260648738815b11042228353015a017206ac0d508fe0d2a06ac1bf0ff211641a5848106ee0dec2fc80070c7a1fbc3c884fb0fd61fc43fe87f70abe0da461885e70bca1f2c4c387ff0c5e192c4cf845309d203541bf437b837e1fe43f787eb0ffa1fdc2af89f486ef1ff43fd81eb0fd61ff42b8834b0fde120426486870fd226144a783b50c7e34ea1a5c7f30ffa1a2422a86850fd2249c3fd42a5988630dc56f41bf88b20a942408483037d0a9615287f30ffa1a2422a8aff0fd10a963fe847f0fd60a942af87f6854b1e443fe845908fe0a9462a87ef0fd60d2c3ff86eb0b720fdc6828d3a869711fc3fe8459054a) (ReplayFast.packedGroup 6 0x41e00380350c9e1ffc05380090116221c447889b0bd21b5c2ac861d0fca09c4083834d06a221041ff870a820f001c01a864f0ffe022c44384990a82001c01a864f0fca029c009800903f219341838185000e00d4327808b110e05fc00380350c9e226c13880a70012022c443888f0bd21b5c2ac861d0c96116470e800118322c6a080c00703f200d432787ff0202041c15c80a7000e00d432781f90012022c44385e902220d3c61f8cdc8223001c01a864f0fca022c44384991136189c5428540820f029c00380350c9e07e4004808b110e223c44d85e90dae15642ee862511fe0d3c1d888c90a8d029e00381f90012193418380a71a360ac401a864f111e226c2f486d70ab2187443187ff0202041c5ba8a9b0f55041e00381f9006a193c004864d060e029c158866f0bd2051c09281070fca249466e410784862e1c0a88ca4814f001c0fc80350c9e0024326808b110e12642f4813f01fa04cc083831503a61cc45f783c719f5022e2938007006a193c004888f113617a436b855903f21934183861d011616343bb82af056e07f40f9813300ba0f4c3ff81010c96116428d80008117001c0fc80090c9a0c1c0458a87032e022c0038009014e07e43268307055e072c2c8813c8117001c00485e9014e00d4327889b03f219340458143026a327409d85910671022e053808b000e00242f480350c9e226c36b8d45000e00d43278863001219bc2f485270b0215fc32681f9187e0b243f28ca502a20ebc49e83950f560d0438541018202226a053c527000e00d43278009111e226c2f486d70ab21774094408b800e07e4004864d060e029c0458a87032d022e00381f9006a193c44d808b0ffe040613b8271105a0b243f2408b814e001c0fc80350c9e002444785f30c9a226c131808b020e03f45f7817307520f1c0808c3d07321164452408b800e07e4004864d060e346c0458007006a193c004888f113617a436b85590c9a04c42ee87070222218a09dc00703f200d43278009111e226c3268c9d0276074c11c8b750f562284431411182221a82053c007006a193c004889b0bd207e432680a70b32350409e82ab04720d240a18135067332946118c3f07760ce21a4c00703f2002432683070bd200d4327889b0692051c652815118450d2600380350c9e0024447889b0c9a13cc00088a484c7001c01a864f0ffd08e600380350c9e07e43ff8263113504f6003800903f2193418382b101fa017400380350c9e223c0808c3d06920ce2080c007006a193c2938009111e226c2f486d70ab2177435f40a7800e00240fc864d060e164415783b10012001c01a864f113617a436b81f9187e3512004c00703f2029c00480350c9e239c2a28101110e00d4327889b000207e43ff888f154208e469a4009800e002409e81f906a7165407c859284c709dc138882d047324943f240a78cee00242ca800703f204f42c980f903a200d432787ff11360bc418382ff001a20b41db83ad04ee05cc431862704c623bc06080a70f55040600380090b2607e42ca81d104720c1c00683e50202322c66e40a7814e025211cc677000e07e4004859503a2151408080350c9e226c0fc8d330d510406080800703f20bfc33b4101800e07e40048595027a164c07c892503a215141f783a9194a240439f4009800e00d43278499000e00d4327889b00122cb444381f90c4a1ffc080837f04720d4c134827104fa1f943d58da708ae0b2438583ab10810d4e00380350c9e226c30e835287131cdc652437f800e0024080895103f108e60048cdc8203001c6a481f88013001c01a864f110e04f444d81f90c3a16dc43187ff111e154c004882d1a6a09dc23d86730202210413a87528203154c30e8d3a8013223c51c82ff059a35fc11c895105622abc25880090202047456d825b067627aa11cc2ff059a08b41f98dea827b001c0fc801303a623945708715079a0f9417f813d09aa08e446f812506fd04f600381f915c2239400981d3079a1c541f2800703f20bfc09e81210e120dfe28b8d3486f717c4006437990561e5462b88a086ef20ac3bf8004862b2d2c0b94313887e19a2188c9b510b10bf6290897885eb001c01a416382c614fa152c7e11122220c40887c4853b105c28b426d8b2622e41d88a9700b908e60e981fd0e6108160678094815b298c05641879652322a0b7c483167500fe2f486770c2e0fa417e8414806b00fc40f886f006a1a24432407f8f1614f201fc86902de21c432a807f02de21c4493803e80ff061c433886f00fe1f5c01a8865108a11c455087f0830f01fc3eb8809046e05bc438886f0c6a00d443281870d0a21b464185c30cce081448e88f907aa1e24435860914b9085e2dc8917123a23e41aa8788830f05bc2e7887082df00d447140af8592096c12b8293030d01fe01a88e3015e21c403f8866815f21bc01a800110ca238c342887110da26e43dd86990fe101fe01a886510de1a14505886c807f00d4432886f0d0a21b201ac86f006a207c34387f110da00fc3eb8035047100fe4378035103e21b403f867d10e20e24434886f006a207c13b890d154200fc2af88671066170c20985f70b5901fe01a8217006a207c437807f108a086420786eb099221bc13687d70c6a05bc41980af006a2f6c5b382a50866251c30587170fe221a4304812510aa120428b8045053a)) (q (ReplayFast.packedGroup 6 0x5ce1f687e282d705ac3f1415f838621ea0adc38f10f5053e38d886080f301e44154147894222120a1ce1d113504fe22a87fc827b0cfc40a41198232223209dcbb1111904d672688928263302c4494129964620fa08ecd3d11090446363885082132dcc44640e791661f8a070c3710f8d033e57a87c6808b1a243ec40398fca226c141882c800f01f401c8007061634d201fc5570d9d001e067803f00fa0114442882b111a1474003803510c2108c3fe8d0d0012039c0e040cf807e01f40228885111a1474003803510c2108c6868009054d01f62f485b30cce0f0c28080cf00fa17a40968d58819f16cc2f4866705762dea022c04501c2033c01f803901ce03bc33d87e481df000408c845515421282070c0cf007e343401c8007006a21cc41087f310ea039c3ec823501c1039e2f48a5b05fe2b8401f8925015e0d4c08e8a3881c3215c0048a28819f00e419f8039007e34340048007006a033c1a586910232038425040cf863a00e401f8d0d0012046422a82670941011669a8039807e17a40038035007600e40048d0d008a11ec06880cf1002208c07387e8819f17a401f803b0072011423d80d10e6e03bc08488170ffe09dc06785db08261c443e441098cfa03be2f4803f007600e4022847b01a21cdc067828f1add0116022803b01a306ac4464045807600fc02283050072033c20980ef0ffa218441588151ade285406887a8820f19f441140ef80760114182803901de205c07ec67d100103be01d8039084e00fc01d82f1008a0c1401c80cf082603bc11e80fd10460de42428101092e06d2080c57d12ad03f611e841304ee19f42ed88ef0f9203443d540ef86321ffa068c57d008212145fc40cf800e00d4686800901a2033c686853301de03e63bd881881df14cc68680ef1a7619f442040ef8cfa218a068c0d10ffe0c643fe40d19a1a0024003803501a209dc400882301cf2074070c23d1451034600380351a1a0024067c72110c228a444240a798ae1ff40af882a812b1ff40848860808b00ec2f4803f00ea13c42058e17008a144428b80a7012a056c2458c1300b2112460e8b450c0902562f484f10076385c0aa80e101ce2b8c51c8aa906a60edc04a40a780ea1214067815b1a3a304c3848095076e0dbc1fc40458bd200ec2788e1714b62f7c2058075007e3064022812b024e0484096851909aa03442c983f90b3a029c4b4836f0409029e22c812d0256122c0538ce51a9d029e05e8533014d034620584f10076385c5ef85e914b6306402281270a321164090812d056a1354095831d094a01dc03a803f076e163c04a86170c220724067854f0afa06bc4b180a7107e21444e48884814f1884034cd0d0c9501162f4800708c6137201dc03b058e0c0c33984bb00d203440228c490581011601d867300d2349c02282ff05e200fc3728d0d08c2029c6198d4681a3102c2888e0f0559029e3fe872110c21f1c60687a880d3011401d82c70976102c2f48673007e1b9468685630b06184430c81790b3a28e418b831b1c1e1b9c28c8c190e8a116432580bc808b00ec16384bb081619cc02f822d126228e42db81571c1e14641a38c1903c6122a01dc03f0dca343400485e9000e00d46bf847b0e6e2d2427884f3044a07a4193826900d22bcc2cd8593155200ec0e7859d03fa053c16e86f9023e062405380d1053e017c1b1846b008a11140df81b70a9e192c076c8610fc61aec44240d1806213bc1b140a784d2343422480a7053e00c42b180b3017b20fc428871f110902ce37d864a814f0a6402f80cf06e6235a034c5e90e6e35fc5a481e904d2089419384f108f600fc3728d0d000e0ea40538a390b6a163c0fe814f05ba1be41de82130892004c0ca829900be11ac1c98068814f09a411284f31a1a2b143098ced08261024281854f0b06110414c846b0c9601a613f889a807f17a400385b1014e164c01f8069120202cc6bf873707de13cc56283a908121cfa059c5e9007e01a405e85b10b2610941638e310ce624246684069807e17a42d88593014e001c645840b075202cc034800d060e38c2059c03f0bd216c40538c8b0816164c0038411077a109423d86770e6e00e4284850709e60714076826d0466153c2bc8005063a011c0598861107e223444d8851077e2774467809701dd02ce00286fb092e192a01fc03f016602f605385e90b621db42c980f9000e0bfc48089251afe02f447840b380fa34d201fc0d101fa02cc00085e90b62164c053800701da153c2bb8579165200fc3658541079233440808d7f16c627bc2e78aed00ba2bbc66a864a820317a42d88593000e029c0768577030d00fe2f485b10b26001c05380ed0aee08240ff803e81db16c407640d18bd216c42c980a7000e03442bb80ed8a7a22b459c40d18bd216c42c980a7165206b42f485b10b262ca407e80a70af2011c0808d7f158a0c3c5b189ef0c2e1b2c0ea831b0a82034407a8cd1087a03b2080c5e90b62164c5948d8c81fb17a42d88593014e001c1f780cd075238aa059c0fd0aee087c2f485b10b2603f42bb8007078e0f9405983bc81fb20fc43d8007006a21843a58423140a2232053c5b11a61022e2b089de8013002400386508013029c00380350c9e00240fc864d060e022c44384990bd217d444d8101020e0ac415780fd0266072c02e834f0a82060411883271845) (ReplayFast.packedGroup 6 0x18841048545180d0cfe530851a828312141348745008218840ac896b02822ff20b3c3b50e8a18840b38d27041a051402643398b92251c48e823a862f01143428df2850f15742ac87c68487090c14380ce83470c5c1fd8cdf062e068c641431b93ce1ff218cc57b0dc10c5e2bd8ca508fe305218ac961082615dc291822e861f27343d4426d80b6015c0fc420b87420fd45fc41c9844a082c30b416b80220242035c06b05e901fe20581c90a2d01ae136806b00fe226c187806702d50c3e136807f11362f7c0354283883e279a047c413143102262bc822d02a22524201407f9126039c22887fd00d61674430888d01121774212883f0ed21f1c4b089010fc601fc415408984da039c035888d10c2022442884ab08a2107c3fe88930b3a023c11a82830fc6258418a861b061d0c5644682ff11860b240548bc30176233c5098a8d14ca1092187c851000a148c29d822f0676104c217845d107d0b8613787a884ff0b842d6426d8e42022442880051126223429088fd05e903fe063808281130c3c2ce806b01fe09b413f882b01120c5440a896107c50c5644682f510c2108c4678d91016a26fc2638360861f224c2ce806b01fe09b413f86eb113620ac044883f0fc601fe3fe8861111a1da43e3857900fd09fe035859d01ce1bac44d426d81fe01ac13680e7130a226a136c0ff00d609fc136805900b612da136c27f0b3a03fc136808900d60c3c2a081ef118e119a187c893111a20fc3fe830f0f52078c67e87c6861f25f4223809706ba1f8c66a823504de1efc2a0427f811220fc3fe806b10c20c5424087a904fe2182136c08900d609b4187883e862b108c17a430f89021ea443087fd05ea108c13fcb9b111909b607f835900d61674136829f126218cc13f800d0a6e17c4309429f8456089460c805d0a8a055c28a427f926218cc72a800d01960c9c33b8509158909b6449806b01fe022417a883f0ffa1674446827f0a8a21842f8876904d909fe446883f04fe1ea44308423173509fe30a85a3081607bc72a80cb0ced09b648087c681ff01ac2ce80fe811301ac2ce808901ff1bac590408980d6092c07383fb113501ae449859d00d62214446852104da225c2ef829f01fe20fc3fe8357111a022435188fb0f8d03fe13f8893111a148417a865310f621843a580ff056d0c0e44682ab8a420aaa175c851083e17b215dc2f510f61c1443042b794862182136c88d05ea01ac442859d053e218443d870504d90ab612b825b03020a82155c851000a394a14fc89305ea09fc047428f85fa2232136cc97107d073e0e7826c8517095c12a80bb04cd0a0e11a818d0fc625843e3427f80521c843fe82350fc602a42104273846a1ff2136c1cb00b9099e15a86ff02c5098e333866503962472128c483127501ae293816b164216741288851124e262c035866484a3149c4498b2102d6218417a841f0ca622343fe825117921f8a128c2f50846147c2ce8c430cce001416a88150e42293a124c8270d1221da11cc4c10f8a15d441e416b9126225c2cf888481cf224c2d08896808b1f8c07387cf0492039c3e78045047205ac12887d10fb61f743f186890fb22f7c20987cd0f961c9c3d688a50afa293422c85450a3214444a08a6103fa17da128c0e70c42039c02287db04a21f8c3ee87cf02d62294344845908ea1f6431c87d282d705ac3f140458fba039c3e787e303b2098c02282488497092c0cb84b484970a2c12585c70f01011602287cd01ce1f3c5048b670f96297c2678727036a1eb2022c0e70f9e01143f1426383b2099c131426b8abe34ea133c0e70f9e1f8c5ef804484c7039c128c7cf0fc6092633e87e48473039c31042338a7615042bd872a83b3039c3c287e282d71a1c3f040e781ce05ac3f187670fb105ae3e580e70fb2084c3f182f5000e1f7c329867b0fca249c32a831d0f9a32bc3ee40e78fc60764073816702d608cc3d6805f0fa2157c3ee42338fc607640738167046605aa0b3c3b50aa21d12073c7e101ce059a0ecc7e303b20ed40b580e70a9e2f3c3f185ef0816186411687ad046715843ee41d9860215145e787e302b205cc3e881d90816145c1a381e30e8a1eb42ba816a83b32f3c180854502e61f443f187e10ae2059e0b3816a82e7101c2428c0682d7084c3f1864b0fc605ac3f087d508da117c234878f0fa61c3c3e8416b85ea1f5421185f9042605cc37287df0fba194c32a8adf15f1059e2fc81730dca1f7c50e87dd130a18dc4c987db02d61f5410987e3076a1d140b38bcf0a5a256c4fb833b0fa20d942428041080e0e6a0b3c7450fc60ed40ac826902e61b9416c8167090a0762104c74506020884104421f8cc62b7a109ccd5117e005a104c26917720ed2102c2510ffa09cc3e341c3846a070a00ac0150dd507fe26486a483f3123c26e41d5891e135a007c48f001d0046247801083a7123c1de4035893a00d20e7c4c50069072e2618034839313ac01a41c58bf2228a0e1c26b0491005600a82188383120c1be40cb930a10e2064c0cb0191059e2668166837f07cc38041b788fe25520dac5790715027614a82ea8037006c04e40378506246a011c57b006d007e00f8022821b121408641ad85be1b6a0d5c1fd0db9065e2418732832b120420e41898eb22212052c0a5112d061e3ad888c830b1d3c3fe417f8b7a2d720bcc473112d)))) (q (q (q (ReplayFast.packedGroup 6 0x4e2017c02f01ea047410c402f823e03d426483f7021e310c0178103021636c426d80fb07a604e406a8111072e05841bb80f882c31a1c1798160823f03d4264811f0625059e1b384e71525058640987a70ff626dc42f41419ad6204a095c3070021047e5bd82d50b9a0d641298448823b0b9417381b6822320ac3d48a1510c1043e053810301eb310c66f40ed840a125c415406182b2120403040378af21622011cc4700d9007617a81bb0c42008c00e889b07021d5c19b8653006e1f8c11a888d056e22fc076401d8e8a1884011803703761f8c11a801d03e618ec3278087845a001c08b81290af22ccc15b4059821e0a12011c02304d218843a281f3010e016465280c185ea01040ac8485157603d45fe812b03f213cc2068c0680b3021c0f987450c4207040dd81eb004700743108023123a19ac310801d0ed6008c310874503e6007404381bb04d200ec17a81d502a604ac55d8a9508b20304430874b140d008e01184d10222072c20f81bb0c42021c01b87e3111a016408f88150cae085c5e4811c823f195431040598376223426881110396107c00280370fc608d417e87568047021c0f982510c4201643a281f3010e06ec44b8005023e0cec011811d111a0714578851d037601ac296411f803a047c1ed83a50376188433682cf112e2234578875700d61824516411f83e6021c1e78df10c4206ec3f18037000a04445788757111a14840e682f4807700ec322808d081a2472043c08703761884446865505ea06ec40a8657010e0074310876b0222047c43d84a7107e11bc20f8213006e1f8c11a89c9110a320c089891d11f20f543c48a5d0ead047e00e862103e61d1413f803a810f06ec41f8897010e07cc31081bb1136309c0ac82f5107e225c00e874504d22234430855b084601440408e55184219cc33883e5076e0eb45ad8519094a1164240811106b62724716888481030c941948c99044e088402e83890a8a04b42f9829c80a3218444682ff11ba014419283290a8a177461f895b077614744428081035e1502043c75719862232040c8dd05fe15141928c3f00ff0eec29d405191ba0bfc39b82ba807736e4336822714c100d60a08080803b00dc0b3862103e6014404380370fc608d400e820910a1007604381f300a200d443d86210e8a083c44d82f509520074134822d037a20fc00b846f168100d600e86210e8a07cc028820f113609a4043822d002e05642a88db702c207f411d81110076116449b803505da057421784ab00fd00d60f982690c421d140438051003a08b40de820f1b6e058411d81110076218449b845903fa226c41f8017023e09bc248803484df138438e888c807708b46db81fd02c205641078b690076176211dc159090201846c5401d810e09a43a281f300a2188411681bd003a00dc3f182350411083e11683388413005c17a8007124e2ccc00482b6837b01042be874d03e206f20f9c037076a0b843f140518376014441f8897010e04743a2862103e6226c3bb8ca502c20824446805502210826240804883e70bd40dd88610846021c01b87e3046a005c31081f315fe2c04599897883e7021c02881bb0b3a02f444641cd8ca60a0a028c2f500a21d5c32981bb010e2ccc01b87e3046a005c15b4051837609a4310808705ea00dc3f18235023a005c0e68aff0b7e01440888153064a107c44682ff102a195c4f141cd837609a43108745010e07340f5c87b112e19fc44d41cd80820564242816103561b9446680f4835705640d585d08377059c01b41ab82c217541e9833e810f00dc043816784e20112043c621010e170c0a740878c42021c72a874504d2059c11685c50399059e31080871caa00dc3f1826f0f521d141348ca502b20ca40d58221001a151447a851707a6105a043c59d006e1d14310808705ea084c022827104de1ea40a7800911363294278815902c2168c08884ab02ce19dc17f89991029059e27885f307d6175c28b4161844e07cc6dc414f92520b8c0894087806e1d14310822d0af2170c2e28269008a17bc13881cd0c32102c0dd40378c421d1413487fd076a00dc04387fb045a15e408b81290b8617140e68301001a059c49987f2825308b45fb8a7306f5021e3fe8881006e1ff43108679130a1ffa01bc7fd010e1b24440862102521ffc3fe80870d9200dc08e83b504d2056419282ff05b104a63fe80870d9219640b04087806e1ff41da87450c4209a41168db7022e08ec1918301001a17bc09f82f51b6e379c4a389270c2e0f440ea40378ffa1f2c0f587fb0fee021c3f98037076a18840ac82090a8a12ec20583470a2d021e3fb80870252188427d8167124e04440a783750e3907ae0f580870bf215fa0f5c7fd023a083c36481eb0c420b3c16ccadf0fce0b643fb851d029e1ff43e586350c5a1fdc04381290ffa188445e8aff12ba1d5a16cc6570685083e08e87f70a3a021c09487fd0ad618843a2822d041e247454485dd0a8e0da40a7420f8e8a188411687fd0f960ed40b387f3006e056448f84ba82cf1ffc33d87fc81eb03d4251851482c307ac3fe4141809a15f4116820f009d021e3fe83b50e8a01043108269028208b42be804d022e25b40de899b1512021c0b08bf7039a170c48241418ffa0ed40a083170fe505063a286210ffa0d0413481670282103416c81eb0d910d061da8485076a) (ReplayFast.packedGroup 6 0x192a014c0150076000c4a781ad05ea009c0ea812700ea081c16f80570ade09a4002890f0b7210ea013c03b002a1dbc013826900021cb401486310ebd00ee0018015035a243c149803b037e017201dc003002a253c14986e6804f000c487894f0db207fa00ac003042600544c2803b0002009c3e2888b0ace1fea01dc003002a320c4c285cf04260bd418e802d004e1fec43c888b10be213c051845b0f4e00ec17e88908077000c2e780530186193446a81af022d009e00a8003130a0004013402d80062b7c17f821e804f0074022890d0d0a056a00ac045002a090c249803b004e00b444187c5054a167431186eb0cb900b601d8027002a011417a802d01d60c740c282350862194c324845f062100ee02280150486000c1098029800210ea00ac045003a00544518029010a00b401d890c805b021400e8045114600b44864085803a0114451811c80530114013811c802b00540428027005203ae451801d121a0112042c6850006084c02282f510e61fcc423887516fa08d420f89e2802b007400180450ed6228c0428219099224741eb890d08b2005422540858d0a00740228001010a21ca067c7f30f3e1bbc42b407580ea000a056c84f08ea20f2047c291019d01d614a880680771164001884f02f211d40d5803b1079019e216824e806f0a540ac88068053116400186fb00521182016c4c908b20e7a014c1ab0075009e37280028027107c55540038026000c0138029005a28245b385c3025a019c5ef803714962144047883f08ba2182033c0290026227201bc027005a28245b3812d0b8600a4001801317be292c04786fa805b00a4009889d004e000c17a858b00ce297c0168037111a004c4288003008a0bd400288930a4203aa01bc029002600da033c067004d00a6001804505ea004c0148075000e224c3fe8653046a0c0a03ac02910560934014802700060bd443d80670b16297c016802910f6009c033881505ea03e400180450026214420f80051126265c4464029804e000c02282f500260014310802914122d9c2e182b9094a01d43f4881b104a08d420f84f7085e1ecc19d8579157101d6344802700522d9c25285c31412000c31082f50026001403a841f015a03cc3f98a6109ee07bc21787af06762f12079c02900ea009c5b384a514120ae42e18003008a188417a8013000a24342a7841f085e0cec5188542815b009c0148a0916ce04b400180450c4221d453081ef121a153c4754075804e00a45048b67025a170c0038003008a188400988471096019c07d8a4b18ea086c056890c8053000c3108013000a00a441288290ab2192a014ccdf00060114310802700260014033858b15be0ae401486870ff6204c0a08074805b16e406186650b5a17cc0f2802c80eb222c27b8a5511561f140c587a7121a091c2a780b902d227c42428041042a070a014c013023d009e0138029004e04e401382f5002601d420f8c7e80eb000c0228013004e01d4081823505ea03cc329861e80eb000c01386210d05009e17a8013004e214420f88850006011400287fd046a01d40c9888d01f2278a075c1cd0ff901d617a80271126194c5998003008a1ff411a801305d5009e03a80eb0006116431080130df6118401b841302160404013845f14a5042e2788e1681d7004c5ef803780f200dc08f407580060114310801301d62f7c088890d0a9e30cc0b88041090a104c526820b02021cdc03a830881d7188400288f6814b0a8414540038006029401440d7902a195c45d40a580060bd40098851083e00144c385af01ae136c4498b330216194c15340038006004c44e8079130e15cc01bc45f0d0e217a001c0a50b5e004c0028cdf188a257c50485c316f6000c1e88037045e03b44fe40a5814a03ac09cc00719bd03ae05280eb027205240528249014a0bd400980050a3e194c66d8c7f083e058445d87e882c31a243f98277114a0e0a0a4cc4505aa288c4a38acb0242099a09cccdf014b261c05287631045029617a8013130e035c08f84db021603ec0528687104e049619087e8814b004c4c38005014a23da08fc597109d042e08582f505aa19a453081e70dd22fcc15a8307021f003c0b541038fda11c43f940f3909a11c443b40e98ac21ef2061c5b90cca245c09685950b26079447c805c815b157c0a4882e805f30cc325402d8b32074c0f78386802700bc06182d70d72297c17a800719be132420782e9024a00b423f8515015a13c427980131882074c326859a805b030c35c82d7005e001c66f840f05d204942648adf003a011452f8983005a2d3c06a80e9105620544308bab0f5103a6235801d0221030e01780c3008a03a466f862101e6040c014811d0aa60e0a081c02901d7208c344887281d3030c01784c90432103c23f801508960d5c0e380e905d2104c092851a818700bc02280eb020600a466f862101862d9c2e188b70a9e0472081c0eb0d1600bc02284c90432103c5b38a5f05d204945a78459003a035408180b9121903ae017810f105600a426480eb0ff9043e01780450c42043c1c18533023b0004486410f805e0114310810f17be00b42358111836222943c1410f805e011431088a3005a11ac48640f588fe03d2081c82b099200bc075c02d10c21ea40758c39142a03ea075c2f51126194c2118045046a005c07540f98cae1bda07ac4130e86)) (q (ReplayFast.packedGroup 6 0x205a005c0030016221c00b86791105005e00180090016001c52089d705ea343452188588017002c022800301dd002e001800b1846019c017800b002e011401f88a50cf2217c25c8469038220f2033c02f0016011401f851d0aa619e43e2816d0ff608d4367865f118100be001800b002e011401f8d0d005e000c2a988631a762104452846d03821eaa017c00311321f2463d802e80a7000c11a87fe805f000c3ff818d0341002e0018045007e3434003802f00a61144005851d0aa6229422c867d103a009c23684130afa14b43ca810106760432005c0070cfa10ac00587b280a700bc00b8045007e014c0018863114a1164234846d10821eac209857d00821c4410586190a8a08a413a405380061f2441680450ffe236418686b6805f005c022802f00a6017c01f88a508b211ac0ac82990aa207a425d85450816301a029c003000e114401f8d0d11e6229428e855308d211b402982ff0d9e1ed43c682c10b8200c2029c2f5084614742a985870012147451f402f8006011401f8053114a00bc431405380060c2c2fc8017008a00fc2a984fb0f9231ec452868d0da61b5434f86ab10c6000c18585f908d211b442080190f56069c01881dd183100fe001803f0275013639b82310c66193201fc00301a20b1c01f805f0aa220e40b88aad0f4500fe00180071112223c00587c08077078c0308c3e805f000c23684690f5600bc4204035867616aa014c67b0156033a013c223103100560ab8014802f000c6868017110a002442882f5083e223428e831b0fc5005e0018017004e214c33c884e804f005c0138883000619e44434027803a005c02280270cf2222c32e88a4804f002400182f5083e3434447851d13ce1ffa00bc003002e34d400180271136214400b887b095a2214014883f08de294417a4029804e005c4288003113621ec25687e3110a223417a8007083e01ac3c387a90b4a1f1c01480348073045c09440378006051a013c01d0006005c01384a0806719ec4394027802e227400188a50231005e013888d0fc62214003806b00661f1c05e80030012001c035889b00be005a019c00700d61692017c029055100b6004862c805308b414c81bc804f009c424884b0aa600a400e86fb000601a2014c003004e212442588530fa6001c228867d0b4a1edc02f881a804f000c0048d0d05ea001c20f8a41004e275c3164027804e1bec00e80a30089009e00180271866154c02f80d0804f000c0148d0d004e000c22c800708260bd4230867d00f2023430a826d1301009e02289df0cfa00b4013864a805b01143ca805f011e2432014c003111e154c00180291a1a1d4a014c003008a00e402f8242804f18841218d27041a01340a285508037000c452888e802f0e3409b4015859a00a2004c0090007000c02989850036014c4c38003005a005c00a87c700ea1f8a00ac003002e249c00a40178006014c3728017004e22143f1802d00661f1a00bc00300a61b9400b8885166601ac3f1802d0f8e00fc4464017806e005c01680450486019c01d87b7005e1ee2033c02d008a090c00b884910b200be22f802e807700b40228243002e00ec0338431005d019e11a86530a3e1d9201dc02d008a090c3fc805317be1f2c3f68adf0075014e02980670006249c061406780ce2144029800305ea030c487841f128e1d2c44e8c2b0129019e0168053004e000c16f8a09121e251c6158aed000200140174053805a000c03387c70fc6014c2e78075924e01d458040338066225a029c067005a000c03e8085010e224c1c08053042e1612043c06710a20bd420f80050fc61ff411a828e810b1954001407d80ce21443f187fd0006221417a841f0caa2234501881480eb2214122889680cf000c00a8927113a001400a80670006170c00e8c83141224741ea89fd0a75019e00b801d005a018e000802e807705b42b6851f00ce2432019c245112500b60018033130a000c01680330b8615e45e5822d010a14ac0314033805a00ec4c3802d000600ec019801d05ea01f432a8927008a2b7c03a86fb014501d644288930e46214201dc003005a01d401d886110ae21643f787d505ea249c4218b0701ca1e6c06b8830807700740438001008a00ec051c171121900ee01680a3000e000c32a8609008a249c0438001003a005c21180eb01e6290401d40f390e621243fa84350f4100ee01d864a81d7000c06bc20f0069021e00b802d0146001c21180030e96224c3f187fd124e194c11a889d012a083c04340a3806e00b6001802700360bd42e78c83029e030c089802d123a0b3c1e583d5102a1e2432b888d0556224a00dc027110a223428e88a310c21c0c44b80030ffa028c03588930bbe0bd432980c30fc6007411a801b002e27dc4ad852d085219541b6836b102a1d044d0873d0d7a0cba00dc0270ffa030c3f18235003a225c44685df0a3a000c002885113ee14b41b583451516169c00d8d670572044a061c02700060b7c08940a3804e1ff4442888d0a3a218400182f515fe1954211800501ad02162e18a73131101d64dc80028077154c4f387f6806f000c13185cb128e073c4b9402982ba0c9a013c003002a253c01d8027130a132401b800508c212f2013c003004e005401487130076253c0d682f503aa049c03a8489040e010c16f80570ade09a4002890f0a6a2b2c29c83e70472) (ReplayFast.packedGroup 6 0x502029c851061e2182028c00b05fe003444b8159053226f404082cd107e2d2c2ad80508033000c17f800b00520114446806110c2003460c808a80070bd4005888d00c200a4430800d112e1f8c05580eb102a0afc00180e71126286c4ea8097107e00fc25588e110a1000e00580ab0fc6205411b888d00c200a443082f5001a225c38187fd012a214425589cd00061f1c143818d11d2267417882f705f2014c2ee85e10bf619dc35381a509c21a6c38e801880a72a2c0294003801620543f182370156218417a84ab139a1ea40ac87fd08461c0c00680eb01020a6441f800308ba0bc4489833d0e81025600580290ffa02ac3f182bf046e0bd4446806110c2108c381800d01d6022c60c80950f52031c04c88ef14fa0cb43b082f90f8e063c02b873914ce20fa04ac5bd0ffa22340ac80930f8e23a4178841b0a7a15041ab85848127089c08b8db90c9a0842045c7fd05ea108c146883f06d2299c3d48159090226fc02d8b4e80c3002c446888500161f8c3fe851d05ea2184211823501d600b2029c0c90a9901161658aa4801700340758029008a025404280870ab2014c17a806908460184121800b01ae09ac06780750932192c0938357046615042ca850d0bea040c2a2808b08da023a045c1590836168a030c00d008a01a40148087010a1564075801d001609ac03a8057024e192a022c029001a19e40ec8113008a01843e28561001a1e9c14480eb0972192a030c00d03b219e43d3828900160bd43fd885f018e108c507883d00ae026c4274045801a19e408981d90052011412187c50ff6063400681d9046a1584005867910be03ac47487610c960bc4226865d08d208742a6883d112217740cb813b1696356c4df4045801a19e401480eb003a002c022806101030a6402b80c080c302e4325405788fe274a022c04510be197423483191079011622c87a702f211f44e9883c80530394006c01d001a001c449804504e60bd40758028801b0184006804505ea024c0758057014601a4029808504d601d4209824b024e023427b802f0e221514040808f05020c340794081849615dc2098485008225a428888af02aa050202bc00d008a0bd402b80810cfa04c42aa881a81030034075808b0cfa0202045c00d00ae022c03080a10125022e075808a814314a42428413020206d427881550a31022e33e80d100f213dc3d9405780c2003402280930496015c33e814901a1015e03080930496003407589bf00b6015c0da80898cfa209440e87e9103204bc177408181a22074135881880c30034077403b8952211a018c5d315660172006c04501d600340184039911a001c4498059107e1da43e38579007100c617a8007112609cc014c88d0a420022006c04501d600a4006806901860214135807500be01640178a7d011d00360148045000e0bd4075800d007600c4230806110b6212c3fb87a30f8208d405080c713be26bc0cf80d880c3004c030852101021fb43c8808b0f5d018642687a501161f0a018c061058e212c3e0833502b2104c24280310c2a07f418f406180b21bec030405982b2104c24280311a4e18540fe84f10a8a12ec6d1403b801a00a402282f5012615e402f8059007200ec32d8718807308b42a88299126612ec163400d8052024c075824b007200340a74061825e192a006c0390052024c125804501d6003456f8061021220e40d987c080c312044a9861500c20a7c498815909760c9c15c84ff00ba106c06586770a0629e201cc0290126092c27d830b008a0bd4075803908d6016456f803b10b61fdc41c87a30846031c22981fb07c2031408a864a80b3037c2bc82ff011230fc09489c703b500ee0758adf0076108c4188c310f3500ee235864b0abe20c43f5829b0f2d00e6116857912a600e2014c045000e0bd40758029002600ec06180cf046a035c042403b805200ec00080eb01d100ee075809305ea001c1ee803b02ae1b44255867b138100a60148085008a030c11a82f500d2108c00380cf01d6035a014c0eb00b2054c01482f482af0464086811d023e14845da415381260004075831901d3192c33d80e90231013e33d8874807715e41168299022e04a42e9815303d2013c0fa803a82a31e8c27b878c829f11ac325812f0f4620e415987c080b3000401dc64b0cf6057a006c24b00760034023805882931e546188818810308d4016405982a201841988080801b120401d815900c2011c61f8081090e171c11580590019051e407855f1005051604681438abe0ffa097c5610abe1ed2049c00b000e1f8c599827305ea03ac0044081983205640308c3f00ba0654049812e8013002415b400380060202060c0030181050600181f8827f000c5e0413d801228a209dc003071104de0048136813b000c04e4139800630f2098c003040104b600488ba81a3000c06840e38006038a093c0030285047e001813e823b000c09e411980060462089c003027504460048e52821b000c465410b800604c2081c00303bd03ee0018cdc81f3000c68640f3800633ba077c0031a6903ae0018cd481cb000c65240d780122972067c0031129030e00187fe8157000c44d40a3800620b204ac0030fc9023e00187aa811b000c429408780062262042c003111d01f6001887c80eb000c42040698006218a033c003110d00fe0048660805f000c3e440178006))) (q (q (ReplayFast.packedGroup 6 0x1ba012c00d002e03640378025001a005c65e80d900c20314003805f08a2032438f80dd0f2d0096006801701b219ec05c401780c200dc00b8063004a021c072800302b206040108085027227dc06784990a82024c66880291ac615141dd40258006018417a80370042005c00682690302018c01d86fb09f6034c0cd81130cf2213c3fd883d10be0da438688d102ce009412f81f71996153408585dd027609540818b17148e3172031c0030a9e05da01dc03701c9005e030800505ea00ec00b8067018608f4034813d010900ee0018021006e018417a8679015900de001802100c20bd4031804b03ea00dc033808d00ea0ee403e403783ea0bd401d867b006e211c528883480c3000c0068061100a012c0604061801a018403f80c181b201be33c806e80ff018401a80e480c303e400680070196032406c80c1197a154c33d80b900fe306403082f5001a09f411e813d0f35032e01a80f905ea046408f811d006e032c08640e98ab231a2073c7b504f61faa071cccf0f6d0306060800c81bf000c2bd817681bb09f43f540db805e09ec06140d9818609f404740a3814609dc06140d584d2013a065c23d027903263d1827d0fed03163f6827d0f3103063c9827d0fcd02fe3de827b0fe502e63f9827d0f3d027e15c803e812b289c001407b80060a54240825880e319f44118125103500ee255803a80cb000c49e807080af148c0014041844a01ea006c057001a01040478085027201d403482f50846299c061400d80ae0104034800d002e0194047846d010e02142ac86df011e11b404380850ab211fc061823d0c9603e44e98401005d01060068057010a019407d809500ea011c0204057801a1a0433c8003001a015c04f80b90c5e222c0bc864b0a9e15840bb87c4817319e4006809500ae18bc445884f028620f2056c883109e20f405684ab14a1015e00680570d0102ce6c8800280af000c3178065001a027c0898679127e015c023883d19621e9a02bc00d0cf2027c03280570026222c40987fb0f4e1f1411e840110bd027e317800d0cf2027a023c003090202d414a815901ee05f4023409f85ea220c44588130ff608f409e885e80cb00340724033983614ec1e480288027000c05a816e801b003404280330026038a019c00d0026028c00b8033018604fc11e808f11de01a2019c003001a021401980dd100a01d4020c005028900ce0068085002e0bd407c8067018608f409e8068804f000c14b84130afa121410680410e220e8c199848d0a8a09d441d4013801a021400380cf0a42009c0618065005e027c0098075172a01a2009c03304961184009409f805e1584019808f01f22a6c034406580060214019808f0096017c07c8533196201d2019c00300c60d7c01781270025009e006808500fa009c03a847905ea2794034402780fa0bd404a808f018606640344013800a13da006c00d004e019400981470f06157c3cb88190fd603fc4184013804e003401e8003002600cc20980270a9e29342a2850a80cb000c013854f006601945e380508103034433e810480cb000c019800d004e037401ec03d0cfa209201ec5610cfa1eca013c00d007a18bc325867d004d013e6438002807b0034019801304960202009c0ef001b000c019862f000e0bd4185804b009e00340288095016613ec125801308c2054405c87c10fee212c42d823d018e07ec132803d07c201940ce86b301b2036c04f814a8173004c31785610f862c0c3d740b3809e02cc2b081188167000c019804b0e4902560158002809f000c019804b0c5e013c3e080950f4602cc05c82b3107102e604a862f0496212c690864a8167013c08c409580060a5408c8159058e07a419487510a8a1cdc19583bb0c0e14ea027c62f009e0254235864a812b025402780330c5e092c04540958c5e0252027c0030c5e013c1af80590165013e0018295006618bc015804f141a0962027c62f03ea192a019c033009e0286083855301a1013e019804f01a1026e317808b88c2192a027c04f00660206317864b0cfa01e2027c04f006618bc325867d1002208c3d987e9031a207405f899c809f00cc077862f006a192c33e879508da207201ac17d000500ce01a8c3302e2017c08c8035186605c402f8553006500d601a800705ea013c407887f1112212c19087f6809f00d4317804f0c96118402c86fa80c7000c116829302b2269a027c003006a18bc32581f50056081a01ac03500c630cc0b8805f009d018e001803510fe02043e0811906be061c31140358006001c228862f011630cc325845900c60d7c021846b031200d404cc003096606dc16d82c103e2104c04c83010a8a348a04cc003096606dc16d82c103da0c9c2098441074614142ff867680c718bc0458062812b0004325408b8cf602040b8855300be21ca040cbd1000600041af805f08d501fe001829305b6350a030c0d516d62b4a029c14d0f89014609788390aea1f02014ccd10c820d6a00ec255000500660d48002801b000c40785610ab21ec40258812801709ac03a4003801a03ec00e800b111a0bd43f180eb10c2108c3fe82350006035c4494003801600a400182ff05ea223403087e301560034022801910a212ac029815900a2022c2a2823101020c9c2c282cd187e2d2c03f408b8bea2542040c48502b20bd42a2823102e61454603801507a2) (ReplayFast.packedGroup 6 0x634000800b10a220ac09b82c3058a0c341308241047e007c4c7401580020bd44308423001220ac44680150f521ff405380c70106205446280130012104c23f8017127a306406286010a8a0e4428c83071a3a2e1200bc013001203d200ac001001603e400980091056001c0358061102a0af401f84a50165004e07780098002001c17a888d0012004c3fe88610846005400b8721015201f406e82ff01d6233c05d80e701a6299402081d6802f0004446800900961f1c00987fd10c200e400d4015800201ec12588c50f51004e000800711260bd400a8013002e02a403e80dd05fe03ac05d8163013d005e00087fd000a2184211888d0a4204b440a40138002002402587c7000e22343fe80130e4202a406e82ff002e03aa009c00110c20aec41f8013003710043d44015819a38f2008c00510a2107c016400d8e42035a004c001111a001c035886100121ff400680bd00b2017c3d487c7018e063413c8049001f00043fe899d1029003600080090ffa0bd44308423110a03e444680071126148403580fd0f5200343e380430aae2e6c41f847f145e0262006c00110c20bd421180f9000e224c44680d70e4201f417f81008013000417a874b10c2108c07c888d000e224c29087fd001202a43d4874911b5002600082f50e420022005c0ab0003000400580850ab215842af8087005e004403a400b8002005401e80010036001c028800d001e153c005807d01ba0bfc07580230176027c07380d302c629941128e3d14ea0332011c00b001a092c00bca7f01110056007800d016e03ec007800d016e00040408011801e003405b800b00a601bc008809f01761bfc07784130a8a03c2008c0010a9e0034049807f0061003e000800f014200040b88c331146003402f8016801f00040338553010900060058015011e00040468477000a008a000c001001e03ea000c01500d20004006800f00b6014c00880c506b2005404280c3005e002c021808f05ea108c23680c714e2114c03a83650aee139202dc00f00d9005600a800b014e026c03b801501f600340008053002203142e280ef098e040a008c00d0002002c150805b05ea041406580ad00e20044133812b0121004617a82af0562075c0488073002101de00a806d800e03ea00ac62f0002002c00780790115003e000800d016e0bfc075801503c2037403e82f500ee18cc193811b001e004403680d318321bb402e407781ca005600682ff01d6037403e80010016001c04b80bb01ce027c0698a6502c619dc03b8225090e033428480150ba62b1204bc007001a0bfc07580dd05ea00040058089023604cc53f85d3001e004407f81c903ae01b4069408980fa0c9c243822b02c6027c0568ae680f3002c00680b715d9016e02d80790181014e0378579016a1ab42e980ad019d008e06c864a80030004005808501b201a400080670016228404740018002002c01180f91b29012603e80dd05fe02ec075877d013d0006005802315da19f400087b310461e5440e846d0ad1000607c8023001a0bd403e80dd05fe03ac3be809f015a000407281e10c66043a000c0ad00162bb4325800d05fe03ac005845908d6000416081e70091013e03e80dd05fe02ec0228a87015d008e011804f0016029c07c808a809f0034005807d00c6037405d809680530bec0e880ea804703e400580230cfa20743ca846d18aa192a011c00d00fa018c07b8029004602e417a80dd002204cc071402981aa02ba005c029001603ea00dc0e900a5002e014800d000e006c01d84970112013c0308085000a01a4051800a8113003400d803b000e00a4317804f0112028e2428413021214a42e980c501460554073851b02422a7a001c0a50005042618a8002820f12bc00140238046000a082c2ad0005040e0c880028203101400140af815e000a07fc409000503f61af800281ef05d4001409d813a000a079c805000503c6285800281d72f0c00140e79426000a071c6b50005012e0258002815302a400140e182fe000a06ec925000501b6036800281b712cc00140d5870a000a010c0210005034e546800281a32b2c00140cf87fa000a065cc350005032662e8002818b23fc00140c197da000a05fcaf7000502e65778002816f29bc00140b592c2000a058c2dd000502b605b8002814702c4001409f84b6000a04bc2570005024e168800280ff0b4c001407d8592000a03cc183000501c60bd800280df060400140638526000a012c2950005006e0068029009e0184012812700ce028c00d4025801a013c0308029004a125c33e80d1104601e44524025800e1144006804f00c200a4013802480c3000c05a8d9109de1ba4546875d060a19c4497404f805203ba01dc003052e013a01bcb65000500a600180a90019005e001822d0592249417f8d74801b003400b80a7001a005c24b801701f600a406a800c805700fc15c80030a5e05a44e7825c8053003400b8497002e03ec006801701460bd40038135005201c407e40298006003400b80a308a200a407c80b5090213bc22288b5094a027a014c01701dd0096068867d1046206c38f8818802f003400b8aed002e003406d8003004a056400680170052038c01580e708ea0bd420f826901c209ec3f787f706d21d5404b8a3301e100a6001802b008e009600b800d0cf602fa00bc003001a005c06c80250096)) (q (ReplayFast.packedGroup 4 0x14000800b05ea223400380f9110a14744308013002a214425585a9050e00942978169007e0ae400e401580020bd421187fd0f8e063400a8047119d005600087fd08fe24f406d809d00ba1ea413c80c7001e0bfc0224013801600040018c24800f000400582f5000e006406f8851107e218422e86fd020d001e0018005001600043fe82f5111a03e444288a301ca21842118009000e20fa004c00100160bd4430806300420194428846109560014000800b111a14742d4802a800f01541b48851006a299c3d440058006000444b40038002223417a800700d600244308423002a005c01180050026205400188cf0a520312009c00b0002007c41540058002008c00b8005002a004c4468007112614842bc806f00361c8405a805711d6171406880cf09b2048c01b86730739008e000801510c2004c004882b111a001c44985210ffa008c3e38727102a028c5ca883e804700ec00a401f857a04da00bc0010ffa004c00a824b107e0bd44308423111a005c5cd87a8802f00043fe801500260024415888d00c203cc40a87270f8d005600082f50026002444680071126148403580f9110a005405e8017004e11843fe801b048208fc000800b10a212ac415813705860b1400f8b40803700040888850802f0004446889300d61f1c2ab87fd01da) (q (ReplayFast.packedGroup 3 0x2dc0d18721002100260008003111a001c44988a3002600343e3800b00c6002403e82ff01d631842bf89bd02ca058c0dc400d800a000445887fc8013000c00080131146221407c80088017000417a8861084603e44468007001a224a003c00300020bd444687fd000e002c4308423001e20fc2c28b9b01c21ea401280bf002601ec0ac80e3012a16ec019400f8002000c43087c7002600543d4800f00fa0bfc01480450099003e00087fd018e09e40c6800e802b00940ac80e3002a02c4064835507b20f2c5a58788802b000c101801c8017000444687fd000e1f1c0c688610026005400587a904f2031c027800e8017) (ReplayFast.packedGroup 1 0x180fb0002223400388930012002c0008005198620fa005c00500021ff444985df0a420bd415180030002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2463847 : (runProg 6 (evenMask 217) (s2463847,get4 s2463847 0) p2463847).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1.H4 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1591 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1809 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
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
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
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
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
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
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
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
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h64 h122 h123 h127 h173
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u173 := posOk (f:=f) (i:=173) ((endpointIff z 44 (by decide)).mpr h173)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u124 := (R u127 (R u123 (R u121 Z3026 121) 123) 127)
  have u115 := (R u127 (R u123 (R u121 Z3036 121) 123) 127)
  have u107 := (R u127 (R u123 (R u121 Z3037 121) 123) 127)
  have u91 := (R u127 (R u123 (R u121 Z3038 121) 123) 127)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u205 := (R u173 Z3733 173)
  have u207 := (R u173 Z3735 173)
  have u210 := (R u173 Z3737 173)
  have u213 := (R u173 Z3739 173)
  have u214 := (R u213 Z3763 213)
  have u178 := (R Z3782 u214 214)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u5 := Z3893
  have u69 := Z3894
  have u137 := (R Z3405 u209 209)
  have u140 := (R Z3432 u206 206)
  have u148 := (R Z3508 u206 206)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3574 u208 208)
  have u157 := (R Z3595 u214 214)
  have u160 := (R Z3614 u206 206)
  have u161 := (R Z3625 u209 209)
  have u164 := (R Z3652 u206 206)
  have u170 := (R Z3707 u206 206)
  have u171 := (R Z3718 u208 208)
  have good : Claims4 f s2463847 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4077,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u71 Z1142 71),Z2035,Z2888⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4148,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1387,Z2262,(R u64 Z3279 64)⟩,⟨Z612,(R u127 Z1569 127),Z2462,Z3932⟩,⟨Z886,(R Z1824 u164 164),(R (R Z2695 u115 115) u124 124),Z4007⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4094,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1194,(R u57 Z2074 57),(R u57 Z2917 57)⟩,⟨Z437,(R (R Z1426 u91 91) u124 124),(R (R Z2327 u105 105) u125 125),Z3372⟩,⟨(R u70 Z668 70),Z1634,(R u57 Z2499 57),Z3955⟩,⟨(R Z973 u148 148),Z1850,Z2755,Z4025⟩⟩,⟨⟨⟨Z187,Z4111,Z187,Z187⟩,(R u57 Z1232 57),(R (R Z2164 u105 105) u122 122),(R u57 Z2956 57)⟩,⟨Z474,Z1494,Z2362,Z3661⟩,⟨(R u71 Z729 71),Z1701,(R (R Z2592 u113 113) u122 122),Z3971⟩,⟨Z1013,(R u6 Z1912 6),Z2788,(R Z4042 u115 115)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R (R Z4129 u107 107) u124 124),(R u7 Z286 7),(R u7 Z286 7)⟩,(R (R Z1344 u59 59) u155 155),Z2227,(R Z3183 u190 190)⟩,⟨Z560,Z1522,Z2382,Z3906⟩,⟨(R u65 Z821 65),Z1744,Z2656,Z3990⟩,⟨(R u70 Z1086 70),(R u7 Z1976 7),Z2812,Z4059⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4081,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u71 Z1150 71),Z2043,Z2895⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z4153 u115 115),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1391,(R (R Z2272 u107 107) u124 124),(R u64 Z3283 64)⟩,⟨Z619,(R Z1581 u91 91),Z2470,Z3936⟩,⟨Z896,Z1833,(R Z2721 u181 181),Z4011⟩⟩,⟨⟨⟨Z88,Z4098,Z88,Z88⟩,Z1202,Z2117,(R u57 Z2926 57)⟩,⟨Z450,Z1457,Z2332,Z3384⟩,⟨(R u70 Z676 70),(R Z1638 u128 128),Z2557,(R Z3959 u107 107)⟩,⟨Z978,(R Z1876 u5 5),Z2764,(R Z4029 u124 124)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4116,(R u6 Z255 6),(R u6 Z255 6)⟩,(R Z1292 u154 154),(R (R Z2168 u105 105) u122 122),(R u64 Z3071 64)⟩,⟨Z490,Z1508,Z2367,Z3749⟩,⟨Z739,Z1720,(R (R Z2616 u59 59) u179 179),Z3976⟩,⟨Z1037,(R u70 Z1938 70),Z2793,Z4046⟩⟩,⟨⟨⟨(R u71 Z302 71),(R Z4134 u115 115),(R u71 Z302 71),(R u71 Z302 71)⟩,Z1375,Z2231,(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨Z569,Z1528,Z2395,Z3914⟩,⟨Z845,Z1754,Z2660,Z3994⟩,⟨(R u70 Z1095 70),(R u71 Z1993 71),(R u127 Z2834 127),(R Z4064 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4085,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u71 Z1156 71),Z2051,(R Z2906 u128 128)⟩,⟨⟨(R u65 Z399 65),Z4158,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1395,Z2304,Z3318⟩,⟨(R Z628 u69 69),Z1614,(R Z2482 u128 128),Z3944⟩,⟨Z916,Z1839,Z2742,(R Z4017 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4103 u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1212,(R Z2139 u170 170),(R u57 Z2948 57)⟩,⟨Z459,(R (R Z1477 u89 89) u125 125),Z2348,Z3469⟩,⟨Z686,(R Z1661 u161 161),(R Z2565 u178 178),Z3963⟩,⟨Z996,Z1884,Z2780,Z4034⟩⟩,⟨⟨⟨(R u70 Z271 70),(R Z4120 u124 124),(R u70 Z271 70),(R u70 Z271 70)⟩,Z1307,(R (R Z2193 u59 59) u171 171),(R u57 Z3112 57)⟩,⟨(R (R Z526 u91 91) u107 107),Z1512,Z2372,Z3868⟩,⟨Z775,Z1727,Z2648,Z3982⟩,⟨Z1045,(R u70 Z1946 70),Z2800,Z4051⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4138,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1379,Z2235,(R u127 (R u123 Z3255 123) 127)⟩,⟨Z576,Z1534,(R u127 Z2416 127),Z3922⟩,⟨Z866,(R (R Z1796 u107 107) u115 115),Z2664,Z3998⟩,⟨(R u70 Z1102 70),(R u71 Z2000 71),(R u127 Z2841 127),(R Z4068 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4090,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1187,Z2061,(R Z2910 u128 128)⟩,⟨⟨Z424,Z4163,Z424,Z424⟩,Z1418,(R (R Z2323 u105 105) u125 125),Z3328⟩,⟨(R u6 Z651 6),Z1619,(R Z2486 u128 128),Z3948⟩,⟨(R (R Z950 u91 91) u115 115),Z1846,(R (R Z2751 u113 113) u125 125),Z4021⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4107 u115 115),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u57 Z1225 57),Z2154,(R u57 Z2952 57)⟩,⟨Z468,Z1481,Z2358,Z3551⟩,⟨(R u71 Z721 71),(R (R Z1687 u105 105) u113 113),Z2586,(R Z3967 u115 115)⟩,⟨Z1001,Z1892,Z2784,(R Z4038 u107 107)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z4125 u107 107),(R u70 Z278 70),(R u70 Z278 70)⟩,(R (R Z1319 u89 89) u122 122),Z2223,Z3158⟩,⟨(R Z551 u140 140),Z1517,Z2378,Z3897⟩,⟨Z784,Z1736,Z2652,(R Z3986 u91 91)⟩,⟨(R Z1054 u69 69),(R u70 Z1951 70),Z2804,Z4055⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4143,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1383,Z2240,(R u64 Z3275 64)⟩,⟨Z586,Z1546,(R Z2430 u107 107),Z3926⟩,⟨Z876,Z1800,Z2686,Z4002⟩,⟨(R u7 Z1116 7),Z2005,Z2859,(R Z4072 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4078,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u71 Z1144 71),Z2038,Z2889⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4149,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1388,Z2264,(R u64 Z3280 64)⟩,⟨Z613,(R u127 Z1570 127),Z2463,(R Z3933 u124 124)⟩,⟨Z889,Z1828,(R (R Z2697 u115 115) u124 124),Z4008⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4095,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1196,(R u57 Z2076 57),(R u57 Z2918 57)⟩,⟨Z440,Z1428,(R (R Z2328 u105 105) u125 125),Z3373⟩,⟨(R u70 Z670 70),(R Z1635 u128 128),(R u57 Z2502 57),Z3956⟩,⟨(R Z975 u148 148),Z1851,Z2758,(R Z4026 u115 115)⟩⟩,⟨⟨⟨Z188,(R Z4113 u107 107),Z188,Z188⟩,Z1269,(R Z2165 u105 105),(R u64 Z3064 64)⟩,⟨Z478,Z1496,Z2363,Z3670⟩,⟨(R u71 Z730 71),Z1707,(R Z2593 u122 122),Z3972⟩,⟨Z1032,(R u6 Z1918 6),Z2790,Z4043⟩⟩,⟨⟨⟨(R u7 Z287 7),(R Z4130 u107 107),(R u7 Z287 7),(R u7 Z287 7)⟩,(R (R Z1345 u59 59) u155 155),Z2228,Z3204⟩,⟨Z564,Z1523,Z2383,Z3908⟩,⟨(R u65 Z824 65),Z1745,Z2657,Z3991⟩,⟨(R u70 Z1089 70),(R u7 Z1978 7),Z2813,(R Z4060 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4082,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u71 Z1152 71),Z2045,Z2897⟩,⟨⟨Z368,(R Z4154 u115 115),Z368,Z368⟩,Z1392,(R (R Z2273 u107 107) u124 124),(R u64 Z3284 64)⟩,⟨Z622,Z1587,Z2472,Z3941⟩,⟨Z898,Z1836,(R Z2722 u181 181),Z4012⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4099 u124 124),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1204,Z2128,(R u57 Z2927 57)⟩,⟨Z451,Z1462,Z2335,Z3386⟩,⟨(R u70 Z677 70),(R Z1639 u128 128),Z2560,(R Z3960 u107 107)⟩,⟨Z984,Z1880,Z2765,Z4030⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z4117 u115 115),(R u6 Z256 6),(R u6 Z256 6)⟩,(R Z1293 u154 154),(R Z2169 u122 122),(R (R Z3076 u59 59) u188 188)⟩,⟨Z493,Z1509,Z2368,Z3756⟩,⟨Z763,Z1721,(R (R Z2618 u59 59) u179 179),Z3979⟩,⟨Z1039,(R u70 Z1940 70),Z2794,(R Z4048 u91 91)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4135,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1376,Z2232,(R (R Z3209 u122 122) u125 125)⟩,⟨Z572,Z1531,Z2410,Z3916⟩,⟨Z854,Z1760,Z2661,(R Z3995 u107 107)⟩,⟨(R u70 Z1097 70),(R u71 Z1994 71),Z2835,(R Z4065 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4086,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1158,Z2054,(R Z2907 u128 128)⟩,⟨⟨(R u65 Z405 65),(R Z4159 u124 124),(R u65 Z405 65),(R u65 Z405 65)⟩,Z1412,Z2306,Z3319⟩,⟨Z633,Z1615,Z2483,Z3945⟩,⟨Z925,Z1841,(R (R Z2747 u113 113) u125 125),Z4018⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4104,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1214,(R Z2140 u170 170),(R u57 Z2949 57)⟩,⟨Z460,(R Z1478 u125 125),Z2353,Z3472⟩,⟨(R u71 Z714 71),(R u65 Z1670 65),Z2579,Z3964⟩,⟨Z998,Z1886,Z2781,Z4035⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4121,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1312,(R (R Z2194 u59 59) u171 171),(R u57 Z3122 57)⟩,⟨Z527,Z1513,Z2374,Z3891⟩,⟨Z777,Z1730,Z2649,Z3983⟩,⟨Z1048,(R u70 Z1947 70),Z2801,Z4052⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4140,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1380,Z2236,(R u127 (R u123 Z3256 123) 127)⟩,⟨Z577,Z1535,(R u127 Z2418 127),Z3923⟩,⟨Z872,(R (R Z1797 u107 107) u115 115),Z2665,Z3999⟩,⟨(R u70 Z1103 70),(R u71 Z2002 71),(R u127 Z2846 127),(R Z4069 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4091,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1190,Z2063,(R Z2911 u128 128)⟩,⟨⟨Z428,(R Z4165 u124 124),Z428,Z428⟩,(R (R Z1423 u91 91) u124 124),(R Z2324 u105 105),Z3351⟩,⟨(R u70 Z661 70),Z1621,(R Z2487 u128 128),(R Z3950 u91 91)⟩,⟨Z951,Z1847,(R (R Z2752 u113 113) u125 125),(R Z4022 u107 107)⟩⟩,⟨⟨⟨Z141,Z4108,Z141,Z141⟩,(R u57 Z1226 57),Z2156,(R u57 Z2953 57)⟩,⟨Z469,Z1482,Z2359,Z3613⟩,⟨(R u71 Z723 71),Z1693,(R (R Z2588 u113 113) u122 122),(R Z3968 u115 115)⟩,⟨Z1002,Z1895,Z2785,Z4039⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R Z4126 u107 107) u115 115),(R u70 Z279 70),(R u70 Z279 70)⟩,(R (R Z1320 u89 89) u122 122),Z2224,(R u64 Z3169 64)⟩,⟨(R Z552 u140 140),Z1518,Z2379,Z3901⟩,⟨Z786,Z1741,Z2653,Z3987⟩,⟨(R Z1056 u69 69),Z1952,Z2805,Z4056⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),(R Z4144 u124 124),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1384,Z2242,(R u64 Z3276 64)⟩,⟨Z592,Z1562,Z2435,(R Z3927 u115 115)⟩,⟨Z880,Z1809,Z2689,(R Z4003 u115 115)⟩,⟨(R u7 Z1127 7),Z2011,(R u64 Z2868 64),(R Z4073 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4079,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u71 Z1146 71),Z2040,Z2891⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z4150 u124 124),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1389,Z2267,(R u64 Z3281 64)⟩,⟨Z616,(R u127 Z1575 127),Z2465,(R Z3934 u124 124)⟩,⟨Z892,Z1830,(R (R Z2698 u115 115) u124 124),(R Z4009 u124 124)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z4096 u115 115),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1198,(R u57 Z2078 57),(R u57 Z2923 57)⟩,⟨Z443,(R Z1450 u157 157),Z2329,Z3380⟩,⟨(R u70 Z673 70),(R Z1636 u128 128),(R u57 Z2503 57),Z3957⟩,⟨(R Z976 u148 148),Z1852,Z2759,Z4027⟩⟩,⟨⟨⟨Z189,Z4114,Z189,Z189⟩,(R Z1290 u154 154),(R (R Z2166 u105 105) u122 122),(R u64 Z3065 64)⟩,⟨Z481,Z1497,Z2365,Z3689⟩,⟨(R u71 Z732 71),Z1710,Z2604,(R Z3973 u124 124)⟩,⟨Z1034,(R u6 Z1924 6),Z2791,Z4044⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4132,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R (R Z1346 u59 59) u155 155),Z2229,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨Z565,Z1525,Z2389,(R Z3910 u91 91)⟩,⟨(R u65 Z830 65),Z1746,Z2658,Z3992⟩,⟨(R u70 Z1091 70),(R u71 Z1988 71),Z2818,Z4061⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4083,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u71 Z1153 71),Z2048,Z2901⟩,⟨⟨(R Z391 u137 137),(R (R Z4155 u115 115) u124 124),(R Z391 u137 137),(R Z391 u137 137)⟩,Z1393,(R (R Z2274 u107 107) u124 124),(R u64 (R Z3288 u63 63) 64)⟩,⟨Z625,(R u64 Z1591 64),Z2474,Z3942⟩,⟨Z907,Z1837,Z2730,Z4015⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4100,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1207,Z2132,(R (R (R u57 Z2929 57) u59 59) u185 185)⟩,⟨Z454,Z1468,Z2341,Z3390⟩,⟨(R u70 Z679 70),Z1640,(R Z2562 u178 178),Z3961⟩,⟨Z986,Z1881,Z2766,Z4032⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4118,(R u6 Z257 6),(R u6 Z257 6)⟩,(R Z1294 u154 154),Z2179,(R u57 Z3110 57)⟩,⟨Z501,Z1510,Z2369,Z3823⟩,⟨Z771,Z1722,(R (R Z2619 u59 59) u179 179),Z3980⟩,⟨Z1041,(R u70 Z1941 70),Z2796,Z4049⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4136,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1377,Z2233,(R (R Z3210 u122 122) u128 128)⟩,⟨Z574,Z1532,(R u127 Z2411 127),Z3918⟩,⟨Z860,Z1763,Z2662,(R Z3996 u107 107)⟩,⟨(R u70 Z1099 70),(R u71 Z1997 71),Z2836,(R Z4066 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4087 u124 124),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1163,Z2059,Z2908⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z4160,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1413,Z2311,Z3320⟩,⟨(R u6 Z644 6),Z1616,(R Z2484 u128 128),Z3946⟩,⟨(R (R Z948 u91 91) u115 115),Z1842,(R (R Z2748 u113 113) u125 125),Z4019⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4105,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u57 Z1220 57),(R Z2141 u170 170),(R u57 Z2950 57)⟩,⟨Z463,(R (R Z1479 u89 89) u125 125),Z2356,Z3496⟩,⟨(R u71 Z717 71),(R u65 Z1673 65),Z2580,Z3965⟩,⟨Z999,Z1889,Z2782,Z4036⟩⟩,⟨⟨⟨(R u70 Z273 70),(R Z4123 u107 107),(R u70 Z273 70),(R u70 Z273 70)⟩,(R (R Z1317 u89 89) u122 122),(R (R Z2195 u59 59) u171 171),(R u57 Z3123 57)⟩,⟨Z535,Z1514,Z2376,Z3892⟩,⟨Z778,Z1731,Z2650,Z3984⟩,⟨(R Z1051 u69 69),(R u70 Z1949 70),Z2802,(R Z4053 u107 107)⟩⟩,⟨⟨⟨(R u71 Z312 71),(R Z4141 u115 115),(R u71 Z312 71),(R u71 Z312 71)⟩,Z1381,Z2237,(R u127 Z3257 127)⟩,⟨Z578,Z1540,(R u127 Z2422 127),Z3924⟩,⟨Z873,(R (R Z1798 u107 107) u115 115),Z2667,Z4000⟩,⟨Z1105,(R u71 Z2003 71),(R u127 Z2847 127),(R Z4070 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z4092 u107 107),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1191,(R u57 Z2067 57),(R u57 Z2915 57)⟩,⟨Z431,(R (R Z1424 u91 91) u124 124),(R (R Z2325 u105 105) u125 125),Z3355⟩,⟨(R u70 Z664 70),Z1624,(R u57 Z2490 57),Z3952⟩,⟨Z961,Z1848,Z2753,Z4023⟩⟩,⟨⟨⟨Z162,Z4109,Z162,Z162⟩,(R u57 Z1229 57),Z2158,(R u57 Z2954 57)⟩,⟨Z472,Z1485,Z2360,Z3633⟩,⟨(R u71 Z726 71),Z1695,(R (R Z2589 u113 113) u122 122),Z3969⟩,⟨Z1003,(R Z1900 u69 69),Z2786,Z4040⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z4127 u107 107),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R Z1321 u122 122),Z2225,(R u64 Z3172 64)⟩,⟨Z554,Z1519,Z2380,Z3902⟩,⟨Z787,Z1742,Z2654,Z3988⟩,⟨Z1057,Z1958,Z2806,(R Z4057 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4145,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1385,Z2243,(R u64 Z3277 64)⟩,⟨Z609,Z1563,(R u64 Z2438 64),(R Z3928 u115 115)⟩,⟨Z882,(R Z1820 u164 164),Z2692,(R Z4004 u115 115)⟩,⟨(R u7 Z1129 7),Z2028,(R Z2882 u184 184),(R (R Z4074 u91 91) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),(R Z4080 u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u71 Z1148 71),Z2042,Z2892⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4151,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1390,(R (R Z2270 u107 107) u124 124),(R u64 Z3282 64)⟩,⟨Z618,(R u127 Z1576 127),Z2466,Z3935⟩,⟨Z894,Z1831,Z2700,(R Z4010 u124 124)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4097,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1200,(R u57 Z2080 57),(R u57 Z2925 57)⟩,⟨Z448,(R Z1451 u157 157),Z2330,Z3382⟩,⟨(R u70 Z674 70),(R Z1637 u128 128),Z2541,Z3958⟩,⟨(R Z977 u148 148),(R Z1874 u5 5),Z2760,Z4028⟩⟩,⟨⟨⟨Z190,Z4115,Z190,Z190⟩,(R Z1291 u154 154),(R (R Z2167 u105 105) u122 122),(R u64 Z3070 64)⟩,⟨Z484,Z1499,Z2366,Z3696⟩,⟨Z735,Z1715,(R (R Z2615 u59 59) u179 179),(R Z3974 u124 124)⟩,⟨Z1035,(R u70 Z1935 70),Z2792,(R Z4045 u124 124)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4133,(R u71 Z301 71),(R u71 Z301 71)⟩,(R (R Z1348 u59 59) u155 155),Z2230,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨Z566,Z1526,Z2393,Z3912⟩,⟨(R (R Z840 u89 89) u113 113),Z1751,Z2659,Z3993⟩,⟨(R u70 Z1093 70),(R u71 Z1991 71),Z2819,(R Z4063 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4084 u115 115),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u71 Z1155 71),Z2049,Z2904⟩,⟨⟨(R u65 Z396 65),(R Z4156 u115 115),(R u65 Z396 65),(R u65 Z396 65)⟩,Z1394,Z2276,Z3317⟩,⟨(R Z627 u69 69),(R Z1608 u160 160),Z2476,Z3943⟩,⟨Z913,Z1838,Z2736,Z4016⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4102,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1210,(R Z2138 u170 170),(R u57 Z2947 57)⟩,⟨Z457,(R (R Z1476 u89 89) u125 125),Z2342,Z3417⟩,⟨Z682,(R u1 Z1647 1),(R Z2563 u178 178),Z3962⟩,⟨Z990,Z1883,Z2770,(R Z4033 u91 91)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4119,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R Z1295 u154 154),(R (R Z2191 u59 59) u171 171),(R u57 Z3111 57)⟩,⟨(R (R Z525 u91 91) u107 107),Z1511,Z2371,Z3866⟩,⟨Z772,Z1725,Z2647,Z3981⟩,⟨Z1043,(R u70 Z1944 70),Z2797,Z4050⟩⟩,⟨⟨⟨(R u71 Z309 71),(R Z4137 u124 124),(R u71 Z309 71),(R u71 Z309 71)⟩,Z1378,Z2234,(R u127 (R u123 Z3254 123) 127)⟩,⟨Z575,Z1533,Z2412,(R Z3920 u107 107)⟩,⟨Z863,Z1773,Z2663,Z3997⟩,⟨(R u70 Z1100 70),(R u71 Z1999 71),(R u127 Z2840 127),(R (R Z4067 u91 91) u107 107)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4088,Z35,Z35⟩,Z1184,Z2060,(R Z2909 u128 128)⟩,⟨⟨Z421,(R Z4162 u124 124),Z421,Z421⟩,Z1415,Z2317,Z3327⟩,⟨(R u6 Z650 6),Z1618,(R Z2485 u128 128),Z3947⟩,⟨(R (R Z949 u91 91) u115 115),Z1843,(R Z2750 u125 125),Z4020⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4106,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u57 Z1223 57),(R Z2143 u170 170),(R u57 Z2951 57)⟩,⟨Z466,(R (R Z1480 u89 89) u125 125),Z2357,Z3548⟩,⟨(R u71 Z720 71),(R u65 Z1679 65),Z2583,Z3966⟩,⟨Z1000,Z1890,Z2783,Z4037⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z4124 u107 107),(R u70 Z277 70),(R u70 Z277 70)⟩,(R (R Z1318 u89 89) u122 122),(R (R Z2196 u59 59) u171 171),(R u57 Z3124 57)⟩,⟨(R Z549 u140 140),Z1516,Z2377,Z3896⟩,⟨Z781,Z1733,Z2651,(R Z3985 u91 91)⟩,⟨(R Z1053 u69 69),(R u70 Z1950 70),Z2803,Z4054⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4142,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1382,Z2239,(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩,⟨Z579,Z1545,(R u127 Z2424 127),Z3925⟩,⟨Z875,Z1799,Z2685,Z4001⟩,⟨Z1110,(R u71 Z2004 71),(R Z2855 u115 115),(R (R Z4071 u91 91) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4093,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1193,(R u57 Z2070 57),(R u57 Z2916 57)⟩,⟨Z434,(R (R Z1425 u91 91) u124 124),(R Z2326 u125 125),Z3357⟩,⟨(R u70 Z667 70),Z1627,(R u57 Z2493 57),Z3954⟩,⟨Z967,Z1849,Z2754,Z4024⟩⟩,⟨⟨⟨Z163,(R Z4110 u124 124),Z163,Z163⟩,(R u57 Z1231 57),Z2161,(R u57 Z2955 57)⟩,⟨Z473,Z1488,Z2361,Z3641⟩,⟨(R u71 Z727 71),Z1696,(R (R Z2591 u113 113) u122 122),Z3970⟩,⟨Z1004,(R Z1901 u69 69),Z2787,Z4041⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z4128 u107 107),(R u7 Z285 7),(R u7 Z285 7)⟩,Z1330,Z2226,(R u64 Z3173 64)⟩,⟨Z557,Z1520,Z2381,Z3904⟩,⟨Z789,Z1743,Z2655,Z3989⟩,⟨(R u6 Z1076 6),(R u7 Z1971 7),Z2807,Z4058⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),(R Z4147 u115 115),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1386,Z2260,(R u64 Z3278 64)⟩,⟨Z610,(R u127 Z1564 127),(R u64 Z2449 64),Z3930⟩,⟨Z884,(R Z1823 u164 164),(R (R Z2694 u115 115) u124 124),Z4006⟩,⟨(R u71 Z1139 71),Z2033,Z2886,(R Z4075 u91 91)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2463847 ok2463847)
