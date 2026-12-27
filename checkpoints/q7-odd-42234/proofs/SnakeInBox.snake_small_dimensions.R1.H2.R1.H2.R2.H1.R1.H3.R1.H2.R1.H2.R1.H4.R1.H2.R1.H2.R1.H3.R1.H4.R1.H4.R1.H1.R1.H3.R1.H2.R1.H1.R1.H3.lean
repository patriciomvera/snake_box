import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s1081394 : Store4 := (node (node (node (node (node (lf 155653) (lf 136901614297257) (lf 129757943210148) (lf 14362001413)) (node (lf 99516339658901) (lf 96718788228421268288241696) (lf 9372026984762365821102) (lf 136349643374616)) (node (lf 35736342732825) (lf 14027432133) (lf 141304358969585) (lf 128655746220096)) (node (lf 4228259887) (lf 136903762043033) (lf 3522881) (lf 139654889193596))) (node (node (lf 565253) (lf 855787295844155546) (lf 57731273498697) (lf 17046741118)) (node (lf 7896026205551489900678) (lf 125907840311491) (lf 1024053) (lf 139649252048936)) (node (lf 55528357437477) (lf 53331750412361) (lf 3252619) (lf 14630469716)) (node (lf 132504104607917) (lf 68725718605909) (lf 3539287) (lf 132504104607917))) (node (node (lf 1417373) (lf 139101174472877) (lf 132506789388489) (lf 16644104312)) (node (lf 87421711769747) (lf 7896134315035445444742) (lf 2072795) (lf 102266795671606)) (node (lf 127005338427555) (lf 119311441649815) (lf 3178773) (lf 139652339056726)) (node (lf 34638307581975) (lf 69825364451359) (lf 3449251) (lf 34638307581975))) (node (node (lf 1319057) (lf 106115691372703) (lf 132507057823949) (lf 16644186232)) (node (lf 8117414157133615939732) (lf 128107668906181) (lf 1720445434923434046) (lf 119859250413626)) (node (lf 101716705222793) (lf 48934106505241) (lf 3522863) (lf 16107995236)) (node (lf 35737953558553) (lf 106390194929471084095537184) (lf 1187845) (lf 35737953558553)))) (node (node (node (lf 1597573) (lf 136902151184565) (lf 1892455) (lf 15033171973)) (node (lf 47832447000599) (lf 9445602264933595545776) (lf 132507057856689) (lf 100066832859176)) (node (lf 123708011454617) (lf 6376005711) (lf 141304224751809) (lf 139650862661696)) (node (lf 11879702699) (lf 1008925627905540248) (lf 3424585) (lf 11879702699))) (node (node (lf 1613957) (lf 35738222026781) (lf 57731273269289) (lf 12886007872)) (node (lf 84628054252196339615170568) (lf 1630279) (lf 2039929) (lf 109963242962996)) (node (lf 6641602578041397330052) (lf 132506252353741) (lf 3482023) (lf 15704342612)) (node (lf 8855301943827497320592) (lf 139103322218653) (lf 3440993) (lf 8855301943827497320592))) (node (node (lf 9961593105864873607174) (lf 7084401006900703232156) (lf 128108474212521) (lf 10201735192)) (node (lf 120407060603027) (lf 44535120453641) (lf 2089147) (lf 117659958689846)) (node (lf 8486285992611741450374) (lf 118761685827734) (lf 3424537) (lf 136354072559706)) (node (lf 11437260579666835849238) (lf 123710025195679) (lf 3391869) (lf 11437260579666835849238))) (node (node (lf 1812127763) (lf 7084410014100092207262) (lf 139104127590605) (lf 98966247473176)) (node (lf 10805829787) (lf 8560262142083443753096) (lf 2105473) (lf 128655343566906)) (node (lf 58827831894059) (lf 53332287332377) (lf 3359031) (lf 16108011622)) (node (lf 35737953542169) (lf 123710025179297) (lf 11274616837) (lf 35737953542169)))) (node (node (node (lf 1335443) (lf 136902151184553) (lf 131407277777063) (lf 15435874309)) (node (lf 87421443301523) (lf 5033730115) (lf 9445818464106941382832) (lf 11274977320)) (node (lf 8265006124671624741008) (lf 14966989007) (lf 141303956250849) (lf 123158724870216)) (node (lf 16040452267) (lf 1558297154291458074) (lf 3375445) (lf 16040452267))) (node (node (lf 1368199) (lf 68723839311925) (lf 136904835916005) (lf 14362402902)) (node (lf 119307280490633) (lf 56630687883331) (lf 136904835801273) (lf 123157382692916)) (node (lf 30239321546787) (lf 12544200349672429617172) (lf 3178765) (lf 17046683732)) (node (lf 103916265447573) (lf 1826911) (lf 3457383) (lf 103916265447573))) (node (node (lf 1433759) (lf 35738356244511) (lf 1630363545496281162) (lf 1187924)) (node (lf 10537361557) (lf 99135754527527676485877768) (lf 1144052859522465978) (lf 16107618358)) (node (lf 89464347826474012186542088) (lf 53332287348821) (lf 3391779) (lf 126458870415456)) (node (lf 101167352037526) (lf 122610245099679) (lf 3408255) (lf 101167352037526))) (node (node (lf 10403111059) (lf 9371806279240076607646) (lf 61030076833871) (lf 109961363914776)) (node (lf 12819095707) (lf 113813212455107) (lf 70927023808577) (lf 139650460008506)) (node (lf 3288703013) (lf 66526963769417) (lf 3506487) (lf 16108044394)) (node (lf 66524816023593) (lf 123709622460577) (lf 12214902838) (lf 66524816023593)))) (node (node (node (lf 1089541) (lf 1531963) (lf 130857454854310) (lf 16644087928)) (node (lf 118208171532435) (lf 111063963566275) (lf 991317) (lf 126455112319016)) (node (lf 11208532131) (lf 14966972615) (lf 9482770506746634698944) (lf 136352864600136)) (node (lf 1450033) (lf 53332555817045) (lf 3408215) (lf 1450033))) (node (node (lf 6198790635083801870468) (lf 139100906021045) (lf 132506789404873) (lf 15301927012)) (node (lf 1269787) (lf 127008023060679) (lf 136904768684216) (lf 16107601972)) (node (lf 56628540153895) (lf 1540279456911376406) (lf 3211535) (lf 128657222615126)) (node (lf 101167217803412) (lf 69825498701903) (lf 3342701) (lf 101167217803412))) (node (node (lf 270353) (lf 69823216705591) (lf 13429788191944442740780) (lf 15302008932)) (node (lf 14832378013) (lf 128106595147973) (lf 1153060608667254972) (lf 105565599039546)) (node (lf 128104447402149) (lf 53332287348809) (lf 3457321) (lf 138553498501216)) (node (lf 35737953558581) (lf 1843297) (lf 3539327) (lf 35737953558581))) (node (node (lf 46731190542357) (lf 35738356162593) (lf 140203907735783) (lf 123155503644696)) (node (lf 14966841503) (lf 6241755211) (lf 70926889394241) (lf 119859653066816)) (node (lf 15906250925) (lf 136904298930391) (lf 3350935) (lf 16913399932)) (node (lf 101717107974313) (lf 1876069) (lf 13422362629) (lf 101717107974313))))) (node (node (node (node (lf 9518817198302440767492) (lf 136901614297241) (lf 127558718357668) (lf 14362386518)) (node (lf 702645114753925252) (lf 96718788228421268288176160) (lf 141303419363565) (lf 138548666662936)) (node (lf 53330676293657) (lf 15906513101) (lf 141304358969537) (lf 16107700288)) (node (lf 7449485359) (lf 136904298930377) (lf 3547567) (lf 7449485359))) (node (node (lf 1122437) (lf 1548349) (lf 57731273498665) (lf 10201653272)) (node (lf 7896026205551422750854) (lf 125907840344261) (lf 827477) (lf 100067638165556)) (node (lf 125906229436579) (lf 53331750395977) (lf 3350935) (lf 15033172052)) (node (lf 132504104607913) (lf 68725987057749) (lf 3391835) (lf 132504104607913))) (node (node (lf 1679517) (lf 139101174472861) (lf 132506789388457) (lf 16912449543)) (node (lf 102815008792731) (lf 8486430125394151096454) (lf 2072763) (lf 105565330604086)) (node (lf 127005875298467) (lf 122609976533143) (lf 3227927) (lf 123159932829786)) (node (lf 1396149973103861798) (lf 123710025195735) (lf 3506553) (lf 1396149973103861798))) (node (node (lf 1450129) (lf 140200686117047) (lf 132507057823917) (lf 16912449553)) (node (lf 1302559) (lf 119310502109321) (lf 1720445434923302974) (lf 123157785346106)) (node (lf 8560118005452542083208) (lf 66526426882073) (lf 3178801) (lf 136354743648356)) (node (lf 66524816023607) (lf 106390194929471083827036192) (lf 1187973) (lf 66524816023607)))) (node (node (node (lf 1204359) (lf 101716973658265) (lf 1612349146718330950) (lf 15033475168)) (node (lf 47832446984211) (lf 9445602264933595545760) (lf 9445818464107210014928) (lf 102265856147496)) (node (lf 7084274890716363292816) (lf 7449747535) (lf 141304224686305) (lf 13422461000)) (node (lf 11879702695) (lf 1117015867454455960) (lf 3457353) (lf 11879702695))) (node (node (lf 319495) (lf 68723839311931) (lf 57731139051561) (lf 13422878792)) (node (lf 84628054252200188107210760) (lf 56629748359235) (lf 13872528070709319761976) (lf 12080283700)) (node (lf 8412490009117514285188) (lf 132506252353737) (lf 3514795) (lf 1966164)) (node (lf 1482805) (lf 1135030266232520908) (lf 3490145) (lf 1482805))) (node (node (lf 1302663) (lf 9298023808194401632412) (lf 136905372803273) (lf 12080783412)) (node (lf 102815008776339) (lf 99135164195684672269221896) (lf 1925339) (lf 119858981978166)) (node (lf 8486322024707295297670) (lf 999917878962077846) (lf 3473689) (lf 138553095848026)) (node (lf 101717107859607) (lf 140202833862871) (lf 3416479) (lf 101717107859607))) (node (node (lf 1234000593027235859) (lf 9371810785588751548590) (lf 139104127590573) (lf 100065759117336)) (node (lf 12819112095) (lf 58829979623499) (lf 70927023841377) (lf 16107651130)) (node (lf 58827831861283) (lf 66526426865737) (lf 3408183) (lf 136354877866086)) (node (lf 66524816023605) (lf 141302345490641) (lf 12080021509) (lf 66524816023605)))) (node (node (node (lf 1597587) (lf 136902151184537) (lf 128108608413863) (lf 1966085)) (node (lf 100615985504407) (lf 13356277955) (lf 9445818463007429755056) (lf 119858042454056)) (node (lf 8265006124671490523280) (lf 16040730831) (lf 141303956250817) (lf 125357748158536)) (node (lf 12819226791) (lf 1558297154224209946) (lf 3391829) (lf 12819226791))) (node (node (lf 1630343) (lf 106115557187765) (lf 128108608659657) (lf 14630838362)) (node (lf 6789122479188201341064) (lf 56630687948871) (lf 140754200363224) (lf 125356405981236)) (node (lf 56627600613411) (lf 1761367) (lf 3195149) (lf 119861129461846)) (node (lf 101716973625493) (lf 53332690034775) (lf 3506535) (lf 101716973625493))) (node (node (lf 1695903) (lf 69823350956091) (lf 1071986469458493610) (lf 14630920282)) (node (lf 12684861595) (lf 99135754527527676485861384) (lf 2072701) (lf 136351656640566)) (node (lf 89464347826477860678582280) (lf 48934106603593) (lf 3375401) (lf 128657893703776)) (node (lf 855785096552431766) (lf 140202699579599) (lf 3441023) (lf 855785096552431766))) (node (node (lf 84672462880915) (lf 1581121) (lf 61030076833839) (lf 10201235480)) (node (lf 14966579355) (lf 129206509461699) (lf 70927023611969) (lf 109964048269376)) (node (lf 90673421238059478307651620) (lf 53332287234073) (lf 3522871) (lf 136355146301546)) (node (lf 66524816023577) (lf 9445746397716005191888) (lf 12482723845) (lf 66524816023577)))) (node (node (node (lf 73733) (lf 11584834534455803985946) (lf 127558852591782) (lf 16912449541)) (node (lf 118209782145171) (lf 1613893) (lf 991285) (lf 16107503656)) (node (lf 11476967587) (lf 16040714439) (lf 3162371) (lf 138551887888456)) (node (lf 35737416622121) (lf 53332555817037) (lf 3424599) (lf 35737416622121))) (node (node (lf 7379382255801213173892) (lf 106115557138605) (lf 136904835915977) (lf 1966087)) (node (lf 50031738724379) (lf 127007486173379) (lf 1153058409375531192) (lf 136351522422836)) (node (lf 56628540137507) (lf 12617996333166656798742) (lf 3244303) (lf 16107880534)) (node (lf 103366241058964) (lf 69825498701855) (lf 3482023) (lf 103366241058964))) (node (node (lf 401425) (lf 69823216705567) (lf 132507057873125) (lf 1966097)) (node (lf 12684861589) (lf 119311039013063) (lf 2089087) (lf 109963645616186)) (node (lf 128104447402121) (lf 66526963769431) (lf 3506473) (lf 139653010145376)) (node (lf 31339772813337) (lf 53332689952801) (lf 57349) (lf 31339772813337))) (node (node (lf 83417800140907063963435012) (lf 70922862583841) (lf 132507192058063) (lf 125354526933016)) (node (lf 8191210140627843104918) (lf 5436448837) (lf 70926620958785) (lf 123158187999296)) (node (lf 12684992677) (lf 123709622509721) (lf 3375425) (lf 17047617662)) (node (lf 101717107974297) (lf 130307766132901) (lf 13422862408) (lf 101717107974297))))) (node (node (node (node (lf 1204357) (lf 106115288703145) (lf 129757741613220) (lf 14630469637)) (node (lf 1237015) (lf 96718788228421268019740704) (lf 132507192107217) (lf 139648178307096)) (node (lf 88521357631641) (lf 14832738501) (lf 141304224751857) (lf 136352327729216)) (node (lf 3154468903) (lf 136904298930329) (lf 3375433) (lf 3154468903))) (node (node (lf 1220741) (lf 35738222026805) (lf 66527500755017) (lf 12080701492)) (node (lf 1253401) (lf 918844288368394372) (lf 827445) (lf 102266661453876)) (node (lf 125906229469349) (lf 12396644407632502292496) (lf 3416479) (lf 15301640276)) (node (lf 7084346957107568115856) (lf 123709890977949) (lf 3440987) (lf 7084346957107568115856))) (node (node (lf 1679533) (lf 139100905971885) (lf 136904835899593) (lf 16912539772)) (node (lf 120407194837147) (lf 8486466157489704943750) (lf 2089195) (lf 109963377180726)) (node (lf 127005875364007) (lf 122060287959238) (lf 3375385) (lf 125358956118106)) (node (lf 1396149973103861782) (lf 123710025195727) (lf 3187075) (lf 1396149973103861782))) (node (node (lf 1712273) (lf 105015911309471) (lf 139104396091597) (lf 16912621692)) (node (lf 2080595991) (lf 8560262138234951729288) (lf 1720444884026638398) (lf 125356808634426)) (node (lf 8560118009301034107016) (lf 53332287332425) (lf 3375413) (lf 138553766936676)) (node (lf 31339772715033) (lf 106390194929469984315408416) (lf 10200743941) (lf 31339772715033)))) (node (node (node (lf 1335431) (lf 136901614280873) (lf 1612349146718330918) (lf 15301640197)) (node (lf 47832447049751) (lf 9445602264933327044768) (lf 9445818464107210014896) (lf 105564391079976)) (node (lf 8264866511433774596240) (lf 7449731147) (lf 141304224686273) (lf 117661166649416)) (node (lf 16040468655) (lf 1794139) (lf 3490121) (lf 16040468655))) (node (node (lf 1122439) (lf 35738221977645) (lf 66527500509225) (lf 688135)) (node (lf 84628054252200188107194376) (lf 56630151028807) (lf 141303956185305) (lf 117659824472116)) (node (lf 1368103) (lf 8265082710607389065360) (lf 3547567) (lf 16643981396)) (node (lf 11363464596172608667668) (lf 1008927827197264028) (lf 3514795) (lf 11363464596172608667668))) (node (node (lf 1433735) (lf 1564735) (lf 136905372803241) (lf 12215001142)) (node (lf 120407194820755) (lf 99135754491495030974873608) (lf 1925307) (lf 123157516910646)) (node (lf 1384489) (lf 122060220711062) (lf 3490073) (lf 139652607492186)) (node (lf 104465954168998) (lf 123710025162911) (lf 3359103) (lf 104465954168998))) (node (node (lf 10134659219) (lf 9371810785588751548574) (lf 1957999) (lf 102264782405656)) (node (lf 14966595743) (lf 58829979639883) (lf 70927023841345) (lf 136351925076026)) (node (lf 837765199746654370) (lf 48933972287513) (lf 3424567) (lf 138553901154406)) (node (lf 31339638497305) (lf 123709890961617) (lf 12080685108) (lf 31339638497305)))) (node (node (node (lf 1597603) (lf 136901614182553) (lf 131407143297191) (lf 1966213)) (node (lf 118209782161559) (lf 13624713411) (lf 1024121) (lf 123156577386536)) (node (lf 2886000675) (lf 13893198023) (lf 141303956119745) (lf 126457259802696)) (node (lf 16040452263) (lf 999920078253801626) (lf 3424597) (lf 16040452263))) (node (node (lf 40134926082057) (lf 103916399665325) (lf 128108608659625) (lf 15033491552)) (node (lf 7969822190145161576584) (lf 127007083520195) (lf 140754200363192) (lf 126455917625396)) (node (lf 30239724216359) (lf 1540282755513507910) (lf 3326221) (lf 123159664394326)) (node (lf 103366442524836) (lf 69825498701915) (lf 3539303) (lf 103366442524836))) (node (node (lf 1695919) (lf 69823350956087) (lf 1941613) (lf 15033573472)) (node (lf 10805813397) (lf 114912455614661) (lf 14020102025498287898684) (lf 138550679928886)) (node (lf 97318121824421) (lf 66526426882133) (lf 3408169) (lf 16107962464)) (node (lf 104465886920854) (lf 9371954918371161129118) (lf 3473791) (lf 104465886920854))) (node (node (lf 1220629) (lf 35738356260913) (lf 69826438291535) (lf 117657945423896)) (node (lf 12819095703) (lf 981897982156300482) (lf 70926889590881) (lf 12885590080)) (node (lf 11611234469) (lf 66526963769369) (lf 3391803) (lf 138554169589866)) (node (lf 66524279021593) (lf 9445746397716005126304) (lf 12885426181) (lf 66524279021593)))) (node (node (node (lf 172037) (lf 1414164371881812010) (lf 130857387475110) (lf 16912523388)) (node (lf 118209782210711) (lf 55531042054213) (lf 1024101) (lf 136350717116456)) (node (lf 11476983971) (lf 16040845519) (lf 3195139) (lf 139651399532616)) (node (lf 35737416605737) (lf 68725987057755) (lf 3473751) (lf 35737416605737))) (node (node (lf 7379454313395251101828) (lf 106115557138589) (lf 136904835915945) (lf 1966215)) (node (lf 50031738740763) (lf 127008023044291) (lf 2089213) (lf 138550545711156)) (node (lf 56628540203047) (lf 122610110881991) (lf 3326223) (lf 136353804124246)) (node (lf 846777897163456660) (lf 69825364451415) (lf 3375481) (lf 846777897163456660))) (node (node (lf 663569) (lf 106115691405495) (lf 130307900350669) (lf 1966225)) (node (lf 14832345237) (lf 128106595147913) (lf 69826438225983) (lf 12482936890)) (node (lf 101716705222821) (lf 53332287348761) (lf 3522857) (lf 126459138850916)) (node (lf 66524279136309) (lf 70925010214945) (lf 1105925) (lf 66524279136309))) (node (node (lf 99516071190675) (lf 70922862567473) (lf 132507192058031) (lf 126454038577176)) (node (lf 35736342749209) (lf 13758980293) (lf 141304359002361) (lf 125357211287616)) (node (lf 15906218149) (lf 136903762043081) (lf 3440961) (lf 138555109113976)) (node (lf 136901614297269) (lf 128108474179749) (lf 688133) (lf 136901614297269))))) (node (node (node (node (lf 1335429) (lf 106115288703129) (lf 1062977070777794724) (lf 14630821978)) (node (lf 30238650343447) (lf 106115557171377) (lf 132507192074449) (lf 98967321215016)) (node (lf 123705863954589) (lf 15906480325) (lf 141304224751841) (lf 138551351017536)) (node (lf 91277957943850287122169894) (lf 136903761928345) (lf 3408201) (lf 91277957943850287122169894))) (node (node (lf 1351813) (lf 35738222026797) (lf 66527500754985) (lf 12214919222)) (node (lf 84628054252200188107210772) (lf 1026932878448541828) (lf 696373) (lf 105565196386356)) (node (lf 125906229502117) (lf 132506252353743) (lf 3449251) (lf 15435874388)) (node (lf 8855234388183685070992) (lf 139103322218701) (lf 3375457) (lf 8855234388183685070992))) (node (node (lf 918828892453732484) (lf 139100905971869) (lf 136904835899561) (lf 17046757502)) (node (lf 102814874558611) (lf 1646665) (lf 2089179) (lf 12214501430)) (node (lf 6715398561535624495238) (lf 122060287959190) (lf 3408153) (lf 16107913306)) (node (lf 1396146674501730326) (lf 140202833862875) (lf 3219847) (lf 1396146674501730326))) (node (node (lf 1543675923) (lf 140200551866551) (lf 139104396091565) (lf 92369177608216)) (node (lf 4228112407) (lf 8560262142083443769480) (lf 1153061708313116862) (lf 126456320278586)) (node (lf 58827831877675) (lf 66526963769429) (lf 3391797) (lf 139653278580836)) (node (lf 66524279136297) (lf 123710025179345) (lf 10201636888) (lf 66524279136297)))) (node (node (node (lf 1597575) (lf 136901614280857) (lf 1612345848116068390) (lf 15301910628)) (node (lf 84023517546408279781031942) (lf 9445602263833815416992) (lf 8892402629997261095088) (lf 109962437656616)) (node (lf 8265006124671624773776) (lf 14027448519) (lf 141304224555201) (lf 119860189937736)) (node (lf 11745452199) (lf 1558297154291458122) (lf 3342673) (lf 11745452199))) (node (node (lf 1237127) (lf 35738221977629) (lf 132506789404901) (lf 1106004)) (node (lf 119307817394325) (lf 56630687899719) (lf 141303956054201) (lf 119858847760436)) (node (lf 25841275035683) (lf 6241820693) (lf 3383707) (lf 16912449620)) (node (lf 103916265447589) (lf 1135030266232520860) (lf 3424615) (lf 103916265447589))) (node (node (lf 1695879) (lf 35738356244535) (lf 136904835670185) (lf 688145)) (node (lf 1286173) (lf 99135754527523827993837576) (lf 1794235) (lf 125356540198966)) (node (lf 89462576903014139050622984) (lf 1777753) (lf 3522841) (lf 125359358771296)) (node (lf 104465954168982) (lf 122610245099727) (lf 3383707) (lf 104465954168982))) (node (node (lf 10403094675) (lf 9371810785588751483038) (lf 69826438324327) (lf 105563317338136)) (node (lf 10671579287) (lf 58829979607107) (lf 70927023808609) (lf 138550948364346)) (node (lf 1053937981860438178) (lf 66526426865689) (lf 3473719) (lf 139653412798566)) (node (lf 35737953443865) (lf 123709890961569) (lf 12214255621) (lf 35737953443865)))) (node (node (node (lf 873787397950718084) (lf 7084382990303170461848) (lf 130857454854342) (lf 16643981317)) (node (lf 100615985488019) (lf 13624729795) (lf 991333) (lf 125355600674856)) (node (lf 1306066984232058915) (lf 16040714443) (lf 141303419248833) (lf 16107765832)) (node (lf 16040583343) (lf 1810525) (lf 3359063) (lf 16040583343))) (node (node (lf 110512261243017) (lf 103916399665309) (lf 136905372803303) (lf 15301640199)) (node (lf 7969822190145161560200) (lf 127007486189767) (lf 140754200232120) (lf 128654940913716)) (node (lf 56628003282983) (lf 1540282755513507862) (lf 3162383) (lf 125358687682646)) (node (lf 103366442524820) (lf 69825498701911) (lf 3457387) (lf 103366442524820))) (node (node (lf 927837191354318982) (lf 69823350956079) (lf 59930565189677) (lf 15301640209)) (node (lf 12684894365) (lf 119310502125765) (lf 141304224653501) (lf 139650191573046)) (node (lf 101716168335525) (lf 48934106603545) (lf 3424553) (lf 136354475212896)) (node (lf 1515577) (lf 9371954918370892693662) (lf 3506559) (lf 1515577))) (node (node (lf 46730922074131) (lf 70922862583869) (lf 132507192090855) (lf 119856968712216)) (node (lf 14966579351) (lf 1053955576194228418) (lf 70926889590849) (lf 117660629778496)) (node (lf 11879686309) (lf 66526426767385) (lf 3440955) (lf 16644964472)) (node (lf 106115288719541) (lf 9445746397715736690848) (lf 12885991488) (lf 106115288719541)))) (node (node (node (lf 303109) (lf 1414164371881811994) (lf 1908841) (lf 17046683653)) (node (lf 6715326495144419672198) (lf 125907571876035) (lf 1024085) (lf 138549740404776)) (node (lf 1351717) (lf 1712209) (lf 3219847) (lf 14362001492)) (node (lf 11215908654132681342992) (lf 53332555816989) (lf 3490135) (lf 11215908654132681342992))) (node (node (lf 9887797121271134814212) (lf 139101174472885) (lf 136905372803301) (lf 16643981319)) (node (lf 50031738707987) (lf 127008023109831) (lf 2072811) (lf 139650057355316)) (node (lf 127005875314855) (lf 122610110881943) (lf 3391763) (lf 138552827412566)) (node (lf 1499191) (lf 69825364451407) (lf 3424633) (lf 1499191))) (node (node (lf 1187977) (lf 106115691372719) (lf 139104396091621) (lf 16643981329)) (node (lf 14832607389) (lf 119311039013061) (lf 1720445434923434078) (lf 117660227125306)) (node (lf 128104984289445) (lf 66526426882121) (lf 3457325) (lf 128658162139236)) (node (lf 35737953558569) (lf 106390194929471084095537232) (lf 139269) (lf 35737953558569))) (node (node (lf 99516339626131) (lf 70922862469153) (lf 140203907735759) (lf 16107372568)) (node (lf 53330676293663) (lf 14832738507) (lf 141304359002353) (lf 126456722931776)) (node (lf 15906349229) (lf 119311441666201) (lf 3506497) (lf 139654620758136)) (node (lf 136902151184567) (lf 129757943210180) (lf 1089620) (lf 136902151184567))))))
set_option maxRecDepth 524288 in
private def p1081394 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x2942fe87fb0fca008200fc7b30bde007c25787cb0f4e006c00e80ad0a92149c2be85450a5e17340e784e9049a0a04408861f09fa099c30d822b0be5007e3e587a700360074056854b0a5215642a485270afa13a42f7801f0bd608c42b3401f803e006c3f1879303fa093409684b90502107c1118151036a05642f44001810a000404781d7096a053c2f581ed0fdd053e0eb84b5100e17d40528613089a10dc2f487c303ca17ba047c5fd0c261414010c49f0c35000630087d5010a008400e801b0aca00041bc86090bfa053c12682570bea040c0e080ad011e187a12bc2770b26149412b87970bdd09de010801d0fa107061268255101617ba0a7c5fd06f218240e0861f0fea17d4010801d029e181419885930a4a095c3e485ee84af1eac2aa801f0036107c3f587f083830de430485fd06fa17e43fa85f50042007400d81c1029e18141ee83310b2614942c382d3083e1eaa0e0c3790c1217f41be85f90042007400d814f0c0a0cc42c885930a5e14942e6858709c60ec41ed857b0595053e010801d00361fa2000c5650c021f5404280010bea1eb42f7814f0382008400f801b0f320d2425b84b30bf20aa4108841f0bd2156c0a8414f8f5a17bc3da87c0800318043ea80850042007400d85fd0002187c1e58609020602b4047c5470a4a164c19883a30fbd000604287d50c0215943d280e7049a177c00085db04ae09542f7808f039e1f9c10081d50a8617ac2f4812d0a42053c29d852f009217343e284130c2211d413d82770acd104e0ea8349082612ca3d2c5fd096e12cc25384a30bd618340fe820d086217bc2f4861102721e943df47f58042007400d81030fd302b42a385250b261f46198860587460e64302861a88eb11d426f45658aca1e9a2bdc2a9069915963ea85fd0f66008400e801b020602b42a385250b260cc41d1857a8abb07f425c45578fd215122a9c461008d09d6296855c835b17042ab414f803e007400d85530aca053c13a81ac8b1b03e40c9826e846308c42bd446788ca119a2c2c1d70042006c0f481ef0bd617a43c9813f096a184420f844f0bf21614157858d0b651e762f581ed100917760be812a8b0b107c096813f089e18442fc82af081d10f60eb80a50b0a17742f581ed0bd210f425a45dd8b0a1e4c3f1825f096a10f43fa85dd003210243e8443d883e008400d843d089e1e743084813855e0cd22bdc57b0c351f963f287e290230edc271480f8572105a406c7b10b4d159e00f801d003602b40d685670a8d202e3f187fa9013064c02b480783ae07bc402c7b90bd1200e21b84b286170c2c26f47ff841212da3ccc4b3096e111410487988acf172c2b347fb894e17aa3dcc7b90969119e23380468f83007c00d84b70966084420f87c10bd1170e2e1854d8b5a15323dfc01d003602b43df85448fab1f543ff87fb0c2d1ffe1a785fd06da1ffc2fc4801889612ca3ffc4b30896184a3f9c5d30a4e15b40e1457b8a0a184a2b4c5690b9e15ea2dfc5270b7d1fae3098437089a184409c85e88fab1fac30b87d50a0e18241b485fc8fd70dd430487f30fd51ff622787b68ff70dbc2fe4605898218123fcc25503851fde1bc83468f6b12dc25987f70bd208343da47998f3217aa3fbc1390feb184421b86128fe7142c30947f182a21fbe3dc85e88fdb07fc28484b50bc2006411f8793036a0a3c08c815902ee069c21f812a8fd7125430d47e98a5e173427147e783fa12da3f2c5dd00321e4c0fe8193096a17f4251860d0862111c0a48011023206d40dc824701051ece3d986088f2f1e5c3f1c1fd039d1f8629485588fbf12f430d47dd88d6011a21ec43d0fb7084425a45c98b9617223ecc431082d1f5e1bc851509651f5630d87d3893e17f23dac5eb088e1e623d2c01f0036070c2b4852f0aa61ed42f487a502a11f0e0ff85dd00321e4c3e181930fa305240088119036a06e411e80828f931f2430481030bea07fc13181ce8f9f10c425c47cd841212d23d2c41f0852184c2fc837d0966144428987a48f97040c3d3c7a70be91f261bc83ca8f8f0ed427147c587620d1a3e1c1f7039d0f2e1e583468f8305442a987bf8a5e15a40e14205840a06d23c7c3790f1d090612080468f7b07e40e847b58f6a1ee622686128f6b1ed42fa82110f711eee2e585928f731e9c25a47b7841a12e23dac1030c120de425c84b3041a141c2f584a10c351ece28886128f63173c2e647af83fe12d23d5c7ab09691eb60ff84b68ab70b3c295855a8f5708243cb47a9886212ca3d3c5130c251636167852b8a5616323d2c5f5020618223d1c33509ca1e862cd85c10ba51e7e104851309691e762fc82af059d1e6e23784e08f33129430647978bd6129c2fe47958c2e12642fe479383fa07423c8c4370f1f1444259478d857210ec20d4197880610041838463008d04ee2018401060e0a92046c31b032e015a045c08d011604ea3c5c40d0f1315bc28ec5bb0b6104ee09d813d0007147400147858112071229cc13903850dfe1bf83488a6714e428fc03f0a3e14ca28dc003007e146c2e285308b8f0964270451d809214742e3853883d714e402441dd83ba07ac3c281250d861e1e0f886888f0b07ac0f381e3024a1a320f5c1d7036a07760ee86c303d61a8a0eec1dd03c61a9a3c1c7830f0a1c7c1ad87228f0b0d9c1aa87348f071cb439e83510ead) (q (ReplayFast.packedGroup 6 0x3fe11280ff05011f0e007800b00611f0621784008f7f022434147b988ee105a3dac43f0e5504be09780488f3302541a34795826e04cc001417d88060ffc0be81288e6714840d24667812a073a329c1390a6516962bb85a502d60872323c6470e460d4c388464786a20d6438546458f42137a320c2af0e2d18f629685d88c730abc2f04635887e1002319c213097518c612c81c48c5f0c6c160419d8aaa1b420b9c45f07fd04860908227033a059c0b9451b817e146a315c43b0965115e3a7873707661d12016c653001e002c006802c82e7115c0b946298d5e0ecc35646258c4a189c3a183bd0e69189e1da83b70e6518963ad874107661d321eec3dd0ead0c46188831905cd0cee044833a8c4710e420b4621806600bc1a4460b8b5e182a30ec25304b21b0a2d7c4e30c0e16ba305c6d904661b02303c25909c5181602883d680bf156c0e3403d80be00f2301c6030d120784333460383de077c335441d806600c420e45fb837206dc0bd812a8bef10ec25c45f1888a12e22f3c4eb0a75005e30a80168b97180c31145bb8bfe18122d6c5f70b95168e2f885ba8b3f18742d645918c16168a2c1c6190b3d15e631085908aeb17ec2c145618bda15e22afc5e70ae9015e3078560805b181c2af4023804600b201ec023007900e601180388077008c01d400f801e015a006c00d00ad002e0058056802f18f400b46238c62005a302c62f002d172e31480168b77189c00b45ad8c8a005a2d1c635002d167e32080168b23191c00b45838c56005a2bcc625002d15d631180168ac318e400b455f8c66005a026c04d002d012e0258016806700cc00b40318062005a016c02d002d013e0278016805f00bc00b403f8af200fa08bc5cb022d01ae2e5806a8aa3172c2d1454f8b9615d20c3c583030d14fe2c1854e8a6b16b42cf41738b7605ca0c3c561030d05ce2af8172822f154408b406b8a7e01aa01fc535007d10f6007843c8847003c211446580661812010c45f00410cb610a8798864b08543ca419f80b6067a02ec05d064901ee00e807a860711142c8401f8412007a032c06506050b160148464858700cc16242c180660b020d3c033058500f6016803c834b01941964083804a020a031c063034d042e03181a480c30184085411180c2044201cc02d0071044e0308112807700b401d410d80c20432046c0330119027e017809e814300bc05041478062051a051c02f01450a9601482a48353018c0d4410f80c2043a0a5c031029505260188148854f00a4153412b804e04aa094c02702511ece22384b88f57117420041e9820607a414044978e4a125c3964313891a0c4c24945b78526106a29bc5bb0b6d012629b80488f4f125439743bb8776138a3d2c3bd06690e761ce87208f3b06640b24799889e1e5e1c384ba8f2b00dc1c380b48e2b0224339468f802201c411084cd02dd199623784de8cc3113c25c465d889a12d232cc4470969154e15183fe88c7118c2a94651827e073230fc259043d18462e384e10b5f094c361426d811216bc304426b84da0144135460981120d8419c460585820c3c18d848e8c030884266819102dd17e61d383a9008d09260218045049117d607c826e8be706e40da80db010504ee09d802908050c0e181832c8bdf077c12781c28bd711342a545e9806220222e2c37d1001101e21f84068b83129c25287248a6f171429b40218c1e008435945598cba17042ac86508bb7140425945c18bb619922cac5c10b29176e24f86508ab3176c2ac45498b8215222c4c5c10b1115ce2c185728bc30cd420585df8a3a16722eec58109bd176e22f806500c6141421f84928acf159c33045cf824a10d420145cd84a613822d8c08903c2155412a85af8ab60712045c1c50116070a2d5c42d0955166e40683e08b2f16b42d541c1820615541f081c10b4d164e10180b48a5316c4294856f038509de1c082768b230df425c458b82060f822c3c139081916162e9856d8b8215b22c0c5d30af717042d74567893219422b2c25909c9156e2cf85ad0ae1156625186588aab022419b454b841a12d22a2c2530f8d150e2ec82810a5b14b42c0453d88de102a29dc3b709bd14ce237840c8a63022412781c48a5f10dc28284b48a4f14cc02445258112071a291c07701510dfe298803e82d7059c0b58391071e02ec05f82ef05d6146a121c09506fd090612182408a430c0c18083fe88eb11f40a0841885970afc16540c5818a0e52232c305054910f615e8423082e0d3423e847b013a015a211c015057a105c20d847d028d10863a783790e6d104e23e849087df0fbc38a842b0d310fbe21084230d1d0f7625e84c10efe0ed43a443db847e06da1e5c2b7082d0c2e21c8418861316ec2c542cb88f6105a13dc3b307c109de10784b684cf083c25a4257825a0742119c25509c508c61db88110f420cd20f6c5c10b3507062e7859682b3049422184008043091c1228020829f0abc205408f86120c2a000c0010f2900862328046803f08cc0da40198092148c29e4001803e075c047879d010a000404485ef003e075c3ea808f0b0a17d421e852f096e173405280190fc61e4c25a825f0f72008430487d30c3608fc3f681b507de046426c83fb0bb900863f182630c3e098412f824d0bc20f6440884eb0c3608fc3f681b701aa043200fc001011217bc04287d5003e) (ReplayFast.packedGroup 6 0x212242ec63d0ac121364268778908f13043b2c8470eca128c397485b81f203c41ca48598e56129c35c475f8ebe11bc3ae4495892a127c39648578f021cfc1db875890ab1dec39d83b70ea9214e39d877b0ed21dc4320885188de1782427c77b0ed217743b846418c821da2426c77b09d61d52425c4a1094e1cba424c779108f127424f8724908b2114423867306ba1c8a423c35106ae19e2422c7350e3e0da433a48438ec2128c39548418efa1264397483f86020a92239c13708e61032080c00d020120f6023823b04790d6e1d9835b066920ee04c834c8a3702ec28d44a5894a015a41cc36f06d619c22bcc09d04c20752080c00b001e15e203cc10100f120de13085e903ee097c32581d082f312442458179021520d6231848e857f0af415f800b0065172e007800b001a172a419c0dd01050a2e1458083008204aa2e1c1f5006a12ac2e180a880c705dc031430f861e0b02350c76f0d421afc2e787669063062c03142e988de0ba211ec081036d08ee11e823b008d20be28985c4905b0ed41ae85b081b707e406d443b8876178a2eec46f0bba14ca415c2810c7a1fb2317c4190c5e106a414c433079504c60ef81310ff119263ab83990e9115662ac864881b7156406d464d8ab21932002c559000918862ac86208bf315642fc400d8ab20032005c5590015003e2ac800e88c7156423144678ab2119a21ec55908790a262ac8288832f15640cb40398ab200e201dc559007502362ac808c808f156402348278766204a0f9c1f306c612aa00ec559001e0072183c559024a1954201830701b5209628885c4846b156411a482381be092a410c559000a117c2a945f38ab2074420d85f30831007e12a82590e0e007c37747cb855a0c8416847c3832a051a3cac1390852103a3a1c42f08311ade23786b684831564246848b03420ca4233824109b1192e2ac800b0f850e761ce872307421d0a172c559001a003c005859e854f0b941738301054d17ce07a808c8bbf0654212c5590be509e61b08278875f09cc2ef416d886205b21d5c3ab00860eba13cc1df04f100ae015879485d31094174456189e6192a140c4f3050107a627c856082db1f543e5411b89e607a204fc11b02d901c6038809e8b5b1564006800b001e16b21e5c3cb083b1564005800f001a10722f4c5590bd117ce00685f2903f1cbc3c087d10e7d207610187de8acf09640e145598ab2159a40dc01102460a2a12bc3b507c106b62a481ad0156095c0a845b78b6e0a92402c80d1009206608c841a902f1e844084815812a07ec0e8435f85160d7c00881ce901f10fc3cf4205824a0812405c1f109550c2e23c830a8fa30d443e847ed89e60ed4119433b876e0d743c2855b06751fa604287e286bf06e4036828a85d30d7c31c40b78206166a05ac0b7016a01b405142c385ce0b0c17447dd889a080425a47c78d821bc432986e8839f074401481ce82ff037416280130105036e0dc81b501b605fa11ac235046e011a326c1b9036a100420180db060e05fe0bf80468c93083410780388b471934006800b001e168a2afc419082e0ad40a1803285c31924006800f0016157a123c2e10589001600282468f8700143f44621800a1f722fcc0050f8d17ce00287c2809b0014026404b800a012a017c005005d013e002804e806300140184583800a1882019c00500651076002841c88c700142314467800a17e2145c0050be50a260028466848300141204197800a065a023c005008d09c61de84de82eb0bf417a40af815e005a0b6c17502d9068e2518056815f02bc10488090b0502be002850d047e012c018802f009a0a240d181a11016136426182710b7606dc14580dd010602bc3ff87ec9017117c09581b48513143411f84c3051209c625e81d104e120161db83de8fdb12642c140a78112029a315c44b0c2918661c1862a8c2b0e0c259460f83160a3212bc08504ad17fe1de83368bdb0ecc19b45038a0612d22f1c509096900a60c98148804f156c19c402589f2008625e859e80130d5c2aa40058fda201430c80050c29001e21f84b2800b002400280070bda009401381bb0bc600a42ff849f0946167c3078021080d202624c85ba900f14144014805893217fa400c1350a4d0eee25b84b3088e085a128c573038d03fe12880fe84b7096c1dd47fb86f214543ff47f5882e162620d847d028d0b4e01a829d0afa162416947f186ae16c23f7c3bd0b611fb625385fe8bbf13cc1db860a8a7f0ce42ef840e84f304e404482af085200d4304859d0b421f8429f857302a602ac13c81c8848f091412380468fd70cac17342c385260b0a32ac1250801164632a800d00161642077c1fd0399027e077809e8037144c00d47e9801a003c01747ad8a2a1eb23e2c51507061f123eec4690fb91f9621b84b88c9707bc325413382661032140c25305011f7e1c385f08bef0e1c2fb4593812a0e042c9439f84a6138a1c9c45b07fd08961cf839283d3094c11281e8872702ec1c842f987220be41c940f381e601ca3eac433101d192e129856184560a0608182808747192c005800f001a15821cec3a3073900760068582803710fc3d74001803a006c00080a887730e043cc408f8772023a03cc07901591f4e21c880e8fa30edc19b47cb8fb20af409d47c98e12093c36b47c782860afc3e1408f811e0f7a3e2c4450965))) (q (q (ReplayFast.packedGroup 6 0x75c23f81b98372127c39141b9893e06e21dcc89b096a0ee42898779113612d41dc851310e1186e38b84290d350ee626386bd00521d9444d84b509d212e41c08303069e132c37486ef0eda1d6438387810d061c6c43381030b9a174c2b687c7060e0ee430d869e8f8f1db4159879d8daa17bc34f46e991361d9401483030d7a131c25a84cb09d212e41c0803b0cc7127c14146338dd21bc437382b30d821a2c12a84290f8e1e6a30dc11f085207bc01a81ac85071b7439387230dea19cc3988729115208ac12985cd02060dd42ec81ef0a5a1a4414181250f3909e6393871f0e6219cc36388890e161a4442782af0b1d00a60148779005221c2045c1230c9900a644d80290f3e1af2014c765113600a430d86bd0ef21c1c39f876d0a22022c14282b10e361b5434182b304f21a7a125c3850495186e3b280290d7a21c444d851101160a1415882b310de185614282b3093e1c9c453871e85670494106864c85630e1410784ba8497085425d40d184960784334408b8a221852014c76501a21bbc3b6872f0eb21cfc3838351098e22743c0885711060e7c11885d30e3615b40f6833505620acc014808b0da900a60688759098e1db439f87810e0e22743778857073e174c0f6881f010a1cbc1a8888304621c6c35e8765113607f440e87e30f26206c18380288117198c321861b0fe2022c34181d70fbd0346068847f893e1c9a068c4c70c66191c26588110dc61b7c37883b701a21e8423f48118c66131c24f8701913a191c391871f0dea1cc43858253046118f610a84b48c67226c3b284c70d7a127c31983870ac118ce44e87230dba07a445781fd060d046e391871f0dea1cc4355867304a6046c31e88108ad3083c3ef41e991161b1c37a867303c21c8c38f86f50d8e19cc0f4856904b5158610784b88a6314541c28632850b07f425a425b83c214c2125c1d903b619ba114c6f5111622dc36341b98ac21b720c1c06f036e06e412588a081a32274380406f80de0344041408f820618742be85a90ba60a04142808f07ca096c30882270452060c19185268ac31cbc398888b0d2219cc37a88970ad2158245bc1e103d122be39787310d221c7c33988af0de922d625186ce916710a434b409b8136073a354c70b094e1aa23f4c7310e4613cc37a4261849a1fa20a4c05104c2052407748b19036073a1dcc1fd077109462da81e501120942457c3b710b922b62c281c88b1f182404481e50b1e16821b0c35306c219ca455c119006108c615782308e031c04237836287730ee41af488991121b7235bc6b70d7d1d7e3af876691531ca42378730913f1bbc38d869f0e0e227c36a48a78dea1c2c363889f0d212296375876911471c0c36885ef0d3522860bd80d3008d20f641e876a913f0abc3e44897909e070c363483d8bde1b4a2a1c7070eb21b5439f85430d0520e63ae88130e6d11fe37386df10261b6a134c05300aa11fc13484e68b231a5c37e85ef0d9d150e08180a686eb150c3cd436f86de1264339436f86ea0dbc39140d781aa035c0db458f8ae607222b1c00f0b2114de0f7828080b3016402d828485f71a5c2c386ce85a3021405542cf907219cc1bb870a83f3036c12581f880bb14dc2ea40198032163c16782d105f60172294c65302720964294436b840e20f200ec00b0039067e0248563033d0d9e44b836706d5218e30e853a909f1a4409c86c68d671a6c3b486d10272213a2e0c5c10d56128c359449790c6125a44dc4c1113503a628880e89137226c439489d90fa1e043ad84f90e11226e2608495087e1d9244cc35306ae19c244bc70b06e21c8a292c6c70a4a19ca44ac8950efe1c142798756912b225427884ef0df522563ad84fb0e111c4615783530bc10dae1b58710912716a41f048918d8e127c36a486d90da1e02166c03505991f1e2e9857b0f8d181602a8604911f05140e648778c22174c2b686310da1179e2f3878090cb0964368470d8dca128c36e46478c8e1c34432871e8f9317bc447856e8bdf04e42f745e790ee16043ba41d3884a192c0e941a7868e0c640d3453b8f921bc2074c3c901d20e521b1c53b0b9a1bbc2f386e281d303a41fa41f983f206d21aac3550e7a1cb41ab868086ab0d5438f83630ce5223e28e8794911b1c0c12786d09117222c363402f80da00ba445c24f0de9181e36886070dd51d4e36c82550d811ce61a4806d0b0514ee38486f70a761bea380c7390ea61c04408488984b21b1a443c7570d020da439647758dde1db43ba86d508de171a442c6e504a61bf2441c6ef04a61c1a380c6e904a61c0227bc76908de1dc227ac4f50eb21df427d870689eb13d438284f90ead13d627a84f70df5179e2f386de91031dec3aa887f89e61c0a420c4a70d7d1256260849481bf037406f81ba8937126c24c86aa86ab0dbc1aa8674892b1254420487d90fa1d64279870690fb13b427586fa90f708d40dd48798b021e6a43bc7750daa1db4329869e8d7b1af4250849f0d551f1e37387c70d1521d611d81ba8f4f12643d345e580fe01ca000c0010bc921ce3bc8871893e1caa437c6d90dbe1b0436d86e70d1609e433646bd8e5e129c35e486d893e1cc235bc6b70d6921ae2c284e490bb21741cf486985260b02433c77508de1db202bc49d00ad21961b2873490c7128c24c87628497010c022824a90c30cf4160485f8982) (ReplayFast.packedGroup 6 0x1c1a0f1c1e30f0d0f5e218824a83d31b740f0c1e90e5d029e08181e1014d0626247809f8312027a168c733091d0b2615482c905a10f4601e80b2879f082c1834251855e1e5409c825087930b04125417d827605f40948045054904fe09f82010be619421e2c5070965096e44887c7093e1c1c39f825b0d050a2e14585fa8013002437a43c383861b421d7c20f0bed043e06b810e83b315b40ec433f8c2a12d218ec3350d910c6618c831d082d062e0c6818b083106461f383eb0965063e0c7819108310c6e292871e862f0fb4259408d849617a4046841880bb114402e84e0806300c4019841a81a303443ef43158836105c0ca84808507128c3b3424b8836177c20b4211862e0c5420b40ed88320c6c20d4029898e00a205ac511089a092a014c0ed016a0f0c2678028816b03b405a84cf075e0a0c1eb851504120f1c42340098dee1b0c004866e816b03b405a84cf075e0a0c2ba83d683a70fbc38988b30eb9042600a817c816b03b426783af00520a0c1e283c907ae074c42380ed075e0a0c1eb802907920ec405a803b101a186c13c84cb0e76226442940b58a62084c0848385016a111c01e41b9836e011c06ac0d5051d03b62638847037203b4108882f0bcd0846260876503720844260880f0d79084642f84cf099603b401483b10372130419f858504221ecc1c08816867f06e426080ed099e00a41e883cf03fe1af43f9833f113612e22f3c303041221622c2c84d0d65146610885130cb908561be86608373133c01483b10a3203b41eb84c10f7a08543b2843f09961c540dc87510dfe1dbc34c867d0dce067c3b641b9913a179c0eb81b90f021e742c2860a8bcf00e421f889d0606198c2f3479d8dde1e7438342158f7a14641eb84c101da11343db8215041a0df401d814b0ec91ef628c83d7098203b4267802907a20f3c3de876503fa10fc04584b9067e073a3dec44d0f6e0cfc3de4215889a08523fec4930916063408547dd816e138a3cbc4c30ec919c628287dc86e70dcc38583690ce10dce1b283730ce517be2f787228c0f04b431e45198ef61e5c28c84cf00520ec444086070ba615b44524715841e1c523cbc0ed0f2e0df43fe8858842b085438a47978a321e5c421881780762164406c447041a052a3cbc0ed070208543d988428a33146426084cf005203b43cb8381067e212442c81fd11611e5e26087968a33130428c87ad10911fce3f987928f7b1ef43f9c5e90fc51ace30d86b28fbf095431e47ad840219623cbc5190fce1af2168c2d106991c3643c853c83b307640e243e387c62034332461b8c361da2380c73f093e1c7a31ec7f309c118ce25383248c2b084c1c4460f8a0217aa302c4a30e9d137e44e84de84cb099404b87e2812301f4048807281db12a426780ec8beb11842a945f18082049c0cb45ef893e1d622d7c447056512ee222879687d3083c3cb4393887e0e4a1e3c383088a12ea0e9c2090a2a1eb441b81cd07d2183c0e9428385061a9436c83c70dd511fe0ef87f8878f00a41e386f10e1a130437784ed078a144421f847f050a1b6c265863288ff112c2d7428387ae211c260828308fe1db2141c28310e5170e2238654850700a41e28511087e0a142d7861505660a0a2d7c51107060cac25d85590585058e1c185f081db03b4396849f09821df20a5c125011605940b1818b029503b62d780ec84c3098427145af87ae13042ba87790aea21c20fcc1f90db915d6260880f0ec903b607687270982127c3b640ed81da1b7426081f9893e1bba076c0ed03f1127633d86cf080f15542ad825a81db00a426384c10c0a17d444e86bd01da1f8c042849f0e7e1d643c08883102e207a076c89d0762101c24e80ed093e1e0438386d50d3e16bc2c285ee893b1fc444e849f0e7e1d643c082310e35101e422849f0e7e1e0438386d50b621a0a141c89f0e7d07e61d786ab098e13043958029093a1c94265843f0e5e1fa4391857503fa12e438087df115e0a0c09282e303f2101a2bac72f0dea1cc41d887e9073e174c2b681e90d8e17bc34880ed0e01127624e872e89f3128c372449186a61c5a227c49100ca12321ebc4c10d790c96005800f09f103b61c38037089e0c441eb80f701da0c9228bc00b001e00342ba44f9801a16ea1d7c4a7075e130439744eb8a0a113431e44d388960e1c2ed43af89a6212a139c6f509f21c8a047c273011d0d6643e83588137004404d437786ee0eba1b1c44110410d6626d836284630d64118419f89d6217202dc05b033d0ebe21685c28483145c120421984320eba409c353102520461ac88268bf305142fc47f18432218a068c27301a11f5e0fb83da852b0c644304175852a05d21dbc3b70cc90676422873b0cfe21540ce47c78e3e1bd4339825b0d8d1c561c084b88053130401441a589260c4c0d246e9876e1fc21dcc7150e3d00a644d802907720de426387d7096612e41a384e90a22075c04286e903fa132c3bd84f710ee1baa374c02911360ee41bc84b30a2221621dcc3b90dd2082435e47758e4613ac39846e990221ba426385188dd30ee440884e90d7a07f43b2889b0a02132c37486ef0e0e1e043ba85850f8d1ba61dc88110a021af4106820f03fa1ba2408c029113612cc1be83b90d7a08340fe84cb098e2274408876d0bcf1c6c2f384290d3d204635e83b903fa131c106820f0dd3)) (q (ReplayFast.packedGroup 6 0x17bc4228043099e21ec06182dd0c4a01d4078824d09c6174c2eb85950a9207b42cb8331063a0024053809c808707a40fc825b0ada174c24f88570c1500f642287810eb61b5c3a0868508a20f9a000c4370002004c021851100a215740fe813f00e21f643a1855f057a0a4c15d8145071200f41ff83c9020a118a038c0430a220004241809280a3000405182bd0002028c14985cf008610dc1ff84830e86051c028812d08c6100c28285010552028428883f90f3e06ac20480710fca075c10781af0366044404c84cf012e0f9c36a80910e7d026632383ab10da038405c8098814710dc1f58585011901c60218511086e0004050838900261e7c2e783ff08c6120c0408743028e0144051807081430a7c15a85cf0119027633a87350b161bda021c001086e152c142808d096a0a4c20183ff08c6117c0d7839305760a5c15a82a909660d3c21182670be20e24021841908f211f424283c9016621b404e80a081670e9407440a18e96127c390409d88da0e3426880c30c02093438083bd0f45010e00084370a960a1404682b504ce12cc2118389096a0a4c20183ff08c6117c0d781b30552075c1a783f90f3e06ac204812d028e10540c9808f03220fb41f884e701c202e402184cf10da026638080990d961a4c37c870f0cee09542c74099877a0cd42cc85a103da15442b985d30722026404e86c707421b5204ec2550466072427687be81331c1c1d086f48087010c04bc71d0d421b5c3a086850a76163a021c0430132025c36184ed0da9026639f84ed0ded025e04884ed0cde1bcc36c868d0fe2163a048c71b0d061a7c441858e80871c0444880430aee174c2a9860b09ba02440e1861f0ae214d419c80890cde08ac34140918cda1b6c36f858f0d15010e2b681ed006219b436d86090dbd00c63f881c2800310dc2d7800100860a14259808d01220e0c16b81730061024618782c1011e051c0764031886e00c42d78043050a023425a81d70966099c00085f10f3e0e242fa804705ae0adc16d8403035e023c005814702f20c2c23680f3010a03d4347886d11220d642e9856d0c6207e2047c18b082502362c483ea80e71a0c34f87070a6e1bba038c20f075e043c1e840438a2214042828001086e00c42d785f10f3e010c029805100e203040798091010a03d404b81470832106c236847709060b040b783ff01e20b5c0f482d10fca075c448886d06b2174c2b681ed0c621f4436f40718086014402985010a0a000421b80310b5e17c4231804707fe0a8c17e82c10f72106c0a38265019a1342021c001086e00c42d785f10f3e0164038804308c6011c1ff82a310d2119402a810a80e31064076847d001501661f5847b07ad010e21b803100fe010c2808505000216bc20a805903fa083c0a380a100aa063c03980c701920bd4268845b08a5016620a807f0086140428285af086e17c43cf87cf036e08d4069882300e601642b483cb0142064c447405985820a5402a8211072a042c268845b08c9000621b8031059602cc04c824b001602342ef82b90316063c04e845508be118c22d846100fe0bdc3c7844f09d2140400084af068206dc0698072800310dc3c7807f0572177c2fc812d0e2a1e7c3f281d701960214038834301e213440628397112221b41dc8255039215ac2b8856d0b9215342be805903f203e4321871b0d061d641b98001011d03e611584d481e308dc11040cb80e60d1c06483d4813b123c24685110e65026621b82cb0b5e17c43cf80510132042c04e80f101e61f543998834816710dc018879f0832106c236847908fa0afc04c879301e203cc23183ff01960a6c05940f381821792078c3cd0fed032e21b83ff05720b2c38a85af0be21e7c39987fd0a0a032c07987e481970264257833d054a010c08980fb0196060a059c0990e2a093413580f901e2130c267834700e60d3c1bc889d05ba17bc03a886d09c2174c2eb85950b2e0cc437a87210ce6040c12b409d813210540a380b31075024e21b83ff08fa11ec32a85f105260a7c150800f083600f402381470aba07f406b80930bce10f404e80b381f21f8a049c093016506fe39a81bf0d9a07f429785ee820b024c08280b3810202ca2f3c29f0711033604b80cd0fc601cc42d807f060a011a0dfc3eb08f21d6c21b85850d2a1e7c37d841b025a11f423681bf04aa077c0a3812301161f04107845f0cf2227404488ad09c116162f584830ca90b4625985110aba1b3425c820f0cf21cd42ed875b04121bec12a81d709d211b427085d30ada1e12079c7c10596048c0d9803101e6092c00582b908fa062c16840f3813203cc1a345758832123c0c5814683b308cc12a81d90ba5154e308875309c114c6261826e86bb02241ae85ec834b14140c681a509b212d40bb815d050e042a292c2ab055a000a20ec6490e590e76392874507321d3a16ec39d0e961d641cc872e82830b7401e40c5872a0314064841d028200c217bc21105ed145602386210aa509ee397873f0e960e6413d44cb8e3e0d6c390415582aa106a240c43307fd063618983ff00aa0634240848a86270ffc189849309030b7c39944518e120f6419984cf0e621d3431283990382130c44e444d824e10021f7c4350ca90f9e24f81e88793003c1e443b987ce1bd2013c71f0dba1b1c1dc80270f8d0fae2178416814f029c33943e7893e) (ReplayFast.packedGroup 6 0xed40cf86f5101e1caa070c4b9096615740eb820909d21874363884f0c79036615783bd01b2178206fc4cd08da114c0c4872a81b30d3c2b0836081af12fc3b286bd01a70004395409f891612341938175013e114a067c0ed083618bc4348108819b005400888ab0822100200cc2030cce20542c68018819710c419f87a881931e242c340c78a0a1caa062c4bd0e61030e27284bf09ed018e1c084b1103610c401484ad01360d7c0a481cf0016049c1fe8341053202e4061826300c5030e0778831051902e606b810c80c7097441b825f05e60bc403184d1000a06e2059c0af06aa02cc1a78349068a03dc05c849681830dbc44340b988660c6412540b386aa0ae4057c2cf0d021cb41b68718809f1d9c3a783b50e8901360af8154809714243e6400b8096013c026800a814f0e143c840a388fa11ec005401d803a19ec1ab8736814307f4104801c813b13d425e889481331f4c15c843908da181c20d409788be056204ac119028d003e3298789001d024e22483ce80b30ef43884057877a2142019c40107fe055c18285b6805b0de41e240258a0e121c18b401d8e6e1bf424e86e480331c541c08093102a02540ad81410695005e01a8018801f079c09c8566801b10d420d400b801a003c005801710120072011c46709b100862ff83bd0c89005e006800b001e005c05080210b46172c006800f001600cc011809d0a2e026402b85ad0ac6025c2dd8059070e0b843748101098e00b41cc83b3004a070202cc00d001e002c2dd80330046027428b80990ac6112c02b85ad0042168c04b82a705ce016418f80290bb600b4080839909e620143f640a1813a145c225800d001e002c01980230132192c212878d06fa00a41a585db07a90276007800d001616ec0d1800d001e002c2dd82c700ae18cc1d1843f0566027424f82e4813b10fc282845f07fe0a9418080450ff9015e007800d001618cc1d180af05ca027421f8056813b18cc3cf83a28043192c007800d084a002c3c983a30042006c252402180160034007864b084a1e4c1d1809d0942008204ec00b001a003c32584250f260e8c250859f0a62075204cc3830139025e04b834f001a003c0058033004616ec04c85cb06a20d4c2b18517002e027622587ea8133003c1a7800b001a160a04bc01d001a003c005880880a322743ac82dd00e1010e032804303fa0142049c20f0b26199c075810e81231f643e1841a80c30b0c029831107e60fdc06c8060811f078c1b884aa8107102c20682ad055600ac0f580bf05f2147a037c781076a1d2a021c04303fa0192021c043041a0196297803c80ab0a4c3fa4043872e002400084370f3e01540418043007a1c54260852f100e141426184bf073a075c1a7837d0596019426c8223048a1ff418f806f07321d3433b86f90dc21a4c387828108560b4a037c6f50d8e19cc39886dd10561c82032c06f08aa0a2403280cf011e05e423684a30dea17f4327862d0fd21b1c34887310dba1c8439483250b8e0e6c07185d500ba18f409082ed1001020e26384bd05b90156004800100a90146021803d100e0d3c00084c1086e1c54004879f0106014402ac6050e450146028810301221fa4363873100aa1c82048c09109e60a0a048c09109461d12048c10309461b3c02a876680e31a0c38386d50e5e1e043a5810306d201561da859b0fd9010e00087970012000421b879f00860ebc422803d0982189402880550e6a1bec36684070dc501560288625108a01c4039805501071bf425186f480e71cdc251871e80e31b7c36e86c10de21b6437084f30732070202ac4070d8e040c20386d70d9613cc10c83990b35014633984a30cf5010e0008043041e14bc3b24043801200041c488070ec9002600084370f3e1444158878f050a152c25984b5069e0e0c0eb8009002a1fd41548051007a130c260806f004e010c03880550e3a1b5c136868480ab1fd415483bd0f4a07b42e984e508da1064096814700aa0c7c047407189461cda02ac59d0b420c242b981c30d9e1a24362866b08560a7416640518a2210dc23c8419028e064c047819109cd00f60008764801310dc28884b30706152c3c7879f007a002440c84370a220a142a5879f0f1e12cc1c187f5007b0b04187805500a1002621b85110a960a143fa84370a2212d42a582b100021e7c0088417083611ec2ef812d001200f43b2406f8a761fc43a940438e8a128c390403d803e06ec122800506521ff200fc1b10106037426c400988f211b421b8511096a075c259834f050a1e3c15880010f3e12143b284c305120ea408383f50762002438486d70e821a1420386f08013002437a86c70e3e16c4339400989f21fc427285d30ada00c445a4001886e000400a81230f82010c1f58483096600241c1813a8013010c1f58479086e000404581fd002a048c3e0848300e212cc1a7845f08b611b423082f7032e083c0eb80df0b5e1e7c0df889d007a01cc03a806f003e00241d883950c4d002626f85d30a9207b4004849f0d8e029c38f401f913a1b5400f88570aae150a039c1bb10f6088c0f485530bb214b424f807280e3171409d4043855201c4288804280e310dc00081230806005425982d70275014623d81788087000409187c108c2117c21b808b041e07f40cb8475002a1e7c274850109061d0c08e816d08060a6c09d8829007a)))) (q (q (ReplayFast.packedGroup 6 0x1ff2013c0270dea00dc010849b0f4e12a424b80970d221c8c27d870b03e20d9c2d585bd0f6212f426187310dba15142608720806f008424d80370e46009c37a84fb0952125c21787a708be100409183ff0be2130414f851506c61c8400584bd0e62010c01e81ed0ba6151404f404380fe06dc311841b0146072c079403d85520ae4021403780421c8c01386f509f612a424b849b085e1e9c22f84010246025c34883ff0be21b1c0468055055200dc3fe857509fe11b4398825509c2174c0f685bf007a1c2c26082b90995010e1ad871e807b13ec216808e806f0b5441f40278e4600842548497093610bc3d3845f0802048c04b869107fe17c428684c1047e130c25e84d90e620c141d684ef06d6037433987d703ea1b1c046805511120aa4152809906761c7a010c72d00421cac013803d0d79009e39680210e5610dc28288070a5e009c28c879f0f5e170422f83ff080200c4189818d03420a1c04a812909b2106c00a830505ae0a92018c43708be100428287af0f3e1464120878f0c3211f404a80ce804f1cb4010872b0986201c1a7852f086e00c4004878f014e170422f8401004a19c40ab802705520032012c43708be10041ff80a70a0a18643c780090a5e085c067814302fa04a4149817b02ee0fac26c8025092500c6010872b0e5a14bc4038505086e00c42e0845f06260634200817702ba042a018c72d00421cac25e804280431cb4395803700521c8439380930e5200c427485050a02144c28886bd0eca1cc445486f50e460b7421f83b50cca174c2eb856d0b2e015c2ae81fd069e022c1f081cf0206021433980210e2a1c7a02bc6910d8e213c23f40078fce001c2e0403180ae00dc348872701261ca425b84b303ae107c21f87650b8212f40fe84c304121cc4363884f0dba194c3c4803080af00dc01487210e4e024c394805707020de4391805b016a12f439883b500ce14742ea8665018a1fa400d81ff0b82026c1af81190515019e02b83790e4600a4390805b016a12f439883b5006e1a44043870b070219cc01a872708520d3c04987290bfa193c29e8533055a0aac09680c50ba617642a4852d01721bd43f481ef020602ac056808500ce1e4c01584c30d5603fc36e40b9816a006c3d781ff0b82026c3eb823f0af220cc26c80b909120a3a062c09311521cc439484e50cca09343f480ef0036170202dc05706f21c8c1c08673006e1a4439380870e1610a41a7802901261ca436381e500b6194c3ca8731097a1af4397876505ba203c37a8273020603142bf822909921b72062c54d0b2e0f841f283b10591016e01b869100ae0e0433986c703ca1c9c42780870e1600d41bc872308520d3c31685b30b6a14ac13a85730f96054c0a88539038e06040b880e700b6093c3fc86dd09921cc202bc0870e1600dc34880290e421c9c38f82af00ae1b1c12887950ce616cc1c280de80af024c39480290e420d3c38f80370d221c9c043870b08520abc02b8731097a02d635e8765087e0a12043c03700521c843938383070e0df42258723010e0a143d786bd018a1c8c37a86bd09b613cc08d809f89861b72043c67301e21a4201bc0370eca031c2e040378e5600dc3d68201088e141418386bc806f1cac28c8087006e1af43958505065a171422f86c7088e00a439086f5013e0e0c19583c709260584030409f8ce61c7c391882d0189021e3958727006e1c2c04f86bd0d8e1aac33981db016a1c7c22380290e42024c39485fd0c9e18b4282878f0a3212f41dd87230fd21bd439888a9069e0ed408180d104aa07641f1813d06ea021c1908323045a08bc29340b58e161af419982af06c21cac28c84c3004d027e01b86bd09d61caa01bc447041a052c09287b3006e00ec04f80b1816206f201bc20d024a111c0a5803701c1027e223803b013e001423485c2813f1c5438f870b00521c8439380930e521cbc39580b50c1e1c8c3ba873110221e841db4093897e1af43b280930b86116c3954093897e1af43b280d300521c8434884bf0d7a035c075823b0dea08d436e87650e5e024c26287310e5610fc3c787150e4603d4339409381261c2c34887270852131438f80290e421c9c049870b097e1af406b80eb04761bd411a86dd0eca1cbc39884ed04a60364118872b08da1c8c22d8393087e144404f80e28127035c25f86bd0eca03ac11d82350dba024c34884450dea1cbc2b4867301b61c8c0748303096a1cac000850100521cc4312819e81d312fc35e80eb0eca06bc07440db897e03dc3b24093841a170c09280db012608540b181e081d703ac25f876501f203b407bc445070603dc25940f981d612fc35e8385041e12dc07bc5110e5503b6075872b097e1d9435e845b02b2002421f8511050a13143c784cd04f103ae25f87650e5e1af406b872301d6049c09280470d221cac000802901da1c8433984cd098a203c36e87310dea03d61da819e81e3213c36381e50d8e19cc38f831b0ab60d72076c20f047903ae25f876501d31cac071c45b0c690386223814b0f66100c171803a818f031c2f5872a81af12fc3b2845d01ae0a8c22283fe81af1d9406b87b50f55035e3b287b501ad037e29a88110e4503660a7858104e1035e3b286bd01ae117439783ff0a420bf439385c30d221c2c21480290e42131426687310dba037c06c871f0e2a19cc07083790e46) (q (ReplayFast.packedGroup 6 0x122c20d804d02ee03340944005801e129c24c86bb09821abc21f850508be1aa4002840107fe12d4009800d060a0b140198015004a04a402083ac801b004c282843f096a12cc22f83ff0802130c26c8249034a0a94012829302ae0032009c505087e12d4259845f07fe1ebc01887db01960c4c2118287058a1362002c4a70d6a0db424c86bb0a0a10fc25f845f097a130c20084b3096a1adc35f86a5000a1a9c00986870ce2057435183130f1e1fbc35640138932129c35d843f0a0a12cc22f8401029a10a402c86ad005a0c4c0c6800b82ee042a002c4b503ae1ebc28c86a30d0e096409c853908521e2a001c45f001e126425e84bf0982130c04b80230d3a1dfc3b987490dda000c20f842f08821dac38c846f00b21cf400f8005047e136400b83dd00160e2c01088330022004a010c7d707b61b4c0eb8528802720cc009806d034e1ce2005c41f040e06d40db812702460ff403e836b00160bfc14c82a9081614742ea84e5049a096433386d2802f08fc1d38467024e21d420281b5040e05fa002c00f093212fc3b984bd0efe1dac23784c10e921c6402c873d09861bb43828253000a0f64010879b09ca0ec400b837b0f320d1436982a90f91005e1e083bf0762094c007849908de1c6402c873d0c7e185c32f8681015e07bc01a801708e614f4099802f055214942a380270699005e2d985b50a5600f400b8169026e066c0c3403d8b6a09d42d9854d006a07bc15482ab069a021405480ab00ee09fc0158152805f0f041d8846f08e614f409982a90a4a0d3405f8077010a01aa010c253001e12643b5846f0e32016439e863f0c2e197c2e985d10a9215b42bd854f0aa220f4299853d025a0aa415582ad102a1a0405781ef006a00841d883c1069a00ac013c0850a4500860f7803500f211cc010802b010602fc11381670435008607e80bd015a0cbc1c84005801e126438284bf0ee612f43bf846f09821d2402c873d09861bb41ee809d0eae1074002401f801e126401184bf0ee612f43bf846f09821d2402c873d09861bb404b869d09d2142c28683dd0eae10743828005873e17741b2801f0bae04b440a85970b161a02001c00f0932130c01186ed09821d2425f8773097a1dfc04b869d0c7e185c32f845f0802047c00184e90a1614341ee8757083a1c141cf82530ba2153c2a8838f072205ac11282eb05de0bb405e821d044e146c1bf812f022d000e22f84010246047c1ff85f1001e126426180230dda12fc3b984bd0efe025c34e8003047e015c26c83dd0eae0c141b580470d0203743eb81b70da6075c12c80050ed611bc4358538800b1b4c046805505520b1419d82b90e79000e007849909861bb425f8773097a1dfc34e84c10e0a016c01087fd04a60f7404e8757083a1dac18f83010006138c00280470da6175c021859701660f7a011c09708be203c282843f096617c402d8313031a042a010c00f09321c143bf88950041000e0ef800f09321d5c31f86170cbe1d2420e83b50fda174c2e8856d0aa204c43fc81c5071e0e4409a80e500d20bbc17680028043003c24c877308de1d5c31f86170cbe128c24f8749083a0ed433285d10a9e15441c7839105d60bbc17684c30dda094c0b580bf017a08740158227022e00fa00fc77f0e0a1b4c09c81df0ff215b42e987ed09821d22007c0210952125c3d3849b005e107c24a8721003e1c8c0118731076a13bc0078239047e1b7437a839f0ba616fc395844308821a441b3880a801f1cac00f87230042008c39884ef004e12a401784950e420ed420f8727092e1e9c24d845f08861104348870b097e130c02e87290dba1bd400782e90bba1434363871f025a13640fb87d7102a026c4194023804212f43d3401f80421e9c25e8027004212a401784950e42107c39384970f4e126c2fe864f0c5a1cc403a801f044608e411f86dd0dea094c27884e10ba617442bd854f081a102c10f821d017e02f40c281150a4a1c2c220872a803f008425484970f4e00f40338021093600bc3d384a9092e008c37a8081036a07ec33981bb0e6213c4013872700ea107c03f84c309b2007c36e801300da17342028247058a174c16c85bf069207cc38f407f804201fc3d340818042126c3d384a9092e0fec093846709b201fe285872a8047143c0fb81b507f6049c01140678042126c3d380270e4e01d4398802f083e12a424b86c700ce12fc39484c30dba003c102869080eb12fc45440678d8e1bd412a802109e212a424b81dd005e107c0138727093618f4270884f0ba6049422485bf036a12ac10582ce805f008425484970f4e00f401740438102010a017c02f0e5600843d380270e4e1bd424d84a9092e19543488037097a016c02ec73109e207c421384a9097e130c39488a90dba094c2e6800f0e1a174c36382a90b7e12ac060878304860d9a02dc50b08ce1ff426c83290009010e0fd81b6807f02ec28d803f05de16e422c805c805f009c39380210952125c3d3849b0086015c39184bd097e130426180370caa0ffc20087310e521c8436e8691024613bc1da8427001e1774363812d03ee1f5c0e88075010a00bc150829f06d61c2c1bb867280af08fc28784d9006e119a021c0210f4e12a424b803d88be1caa013c0270e5500de235844c804f008425484970f4e126c217845f012e17c4013850b08ce136411f80050a42) (ReplayFast.packedGroup 5 0x13043a280a506ba007405081ed0a0612fc03285d30ece1d7c2b24005801e128c2e0876509321d8c2608003073a1d3c26185050e260d9400285eb000e12f41c08767009e19ec004879f041208fc00584d9036e06d406e8833075a0044022812a801708fc144848901aa06da004c6fd110a13cc3ee4007801e128c24c87630eca14142e085eb0d2e0014001874f0e260d94260839d09861b943a286570c6e183425380730712115c052820f04ce019420f875d107218e415785990b3a1eec2a8851d07220e3c112840f017a02fc1868137009200ac2a0829100f60cc2002c00f0946000c3a787650b8212643b18505000e1414401875d0d9e130c37284c10e8a17ac3ff86fd0b2215b42e987ed097a1d9a001c00f09461d942e084990ec6130c37284c10e8a14141ec80090eba12f425f85eb0ece1d7c315871303a6016439b8421000e0bec28e87fb0ade1642000c00f093e1264001877d0d7a000421f80050016144441283c706560e0c15882090ab20182005c00f093e1af424c877d087e1e7c0058891001e127c3ac80050d7a12643be800100521d2c3b68707001a1404269860f0b8a1a0c301869f0e7e04e4044805f06b90036007849f0016001435e84990efa0004014856900a1002e007849f0eb2001435e84990efa0004014874b087e006c2ae8285103a1c1c1a7837d09d21404341873f10ae21b4081827b0b52169c0f687b104c217fa002c00f093e1af424c877d00021db4014843f0e36001427485110a2614043ac82dd10da0d94037800b0b5e07f4045855d0e0e1db434f84290c9a047c0e78085001a1cfc1c08683020600d40f781ad1125003615782310a7e093409681cc801721b4007849f0e0e1af424c877d112201c412a871504621cfa002c00f093e1c6c35e84990efa00043b68029087e02d444882670d0600ec406869f006a10a412881e50e7e1e3c4078051000a15bc264879c800b04e43f0851d02a6161c0cc846d089e0f4c26482688007003c24c84a708be000c35d8505087e001420084b3096a13ac1c28313031a084c0054005801e126425386bb098210fc282845f0cd200142e2800d002619c43518017078e0cac00a81610925005e00784a70cd21ab41ab84990d761ac431484bd0fb621042d886a68027117c0078499094e1aec2828669000a00342e2843f0072005400983fe802b10fc28287c506560e0c0304013800a003c25384990d7614142e286ad06ae130421f845f0d6218a4200843f08be141425982df092612d40eb8687001a1ad42e286ad02ee1ff425e84c30f5e1afc35286a304b215542ad8538801b10fc3e084811006186416f82d70626))) (q (q (ReplayFast.packedGroup 4 0x127c3bc84a70d72075c104820d0d3600d425e870302060da41ec849f0ef2130c375877b110200141cf832f0ba615240564007801e0004001867f06d2127c3bc84a70d7212643bb84c30dd600243bd800700160036002839909821d1a005c2090875001e000800f09321ddc25386b9093e1de4001867f06d200243bd84c30dd6128c3b080290e8e0e64003800503da14242e9828510ca030a004c4c30dd613f425982850f9a0df43688703080e1cea003c67f07b2130c375877b000a08242848303050a0672002c87f0e0602dc1cf400387b20004007849f0ef2129c35c84990eee130c37584a30ec2000c274850909fa1c0c3bd839f0ba615b40f680050e2a1cec1a88337066a02142b482a90e2a1cec107808b09fa142426186410f9e1f6420d8037032a06a425f831500a609bc3f1809107de04940b284d7016100162188445088e1da438b88a51026006439d4003801e129c00086b909321ddc10783d9093e1de426186eb0cb6184c2518761098212fc13b84bb0e8e1dc4323873b0e2e0e6432c82670d36107c21887690c82204c31c85990b3a11c42a8851d07220e3c20780bd017e0bbc0154001801e128c24c80010ec61d942e084c10a0a000c3a78005089617140398457000e0fa433d400786a2128c24c87630a0a0a1436784c30dca) (ReplayFast.packedGroup 3 0xe1ec8001001e127c3bc84a70d7212643bb84c30dd6128c3b080030cfe0da4003841f08621114223876900521a6c3a383990012001428484bd097e1dec4298771096e018c368813904b20794329878907850016001800f094600043b084990eee127c3bc867f06d2001c21880290e8e0e6426186eb000a002e25e877a8013111438b84470d3600d42188769083e130c375863b0cb6184c0eb820903fa12fc38186d1111a228c3b88103027215bc2b8856d0fc2165c2d2815304fa0f82003c00f0002127c3bc84990eee130c001867f06d21bac00385e3096a13f4006877a800f003c00084990eee000c00387170cfe)) (q (ReplayFast.packedGroup 2 0x129c00087770d721d843bc84c30dd6000c3aa84c10a0e12f43a384bf0ef6001439d83bd000e0ac4142867f0da20d5c203804b0e05001e39d841f086211142488852800b12f43bd8507097e130c01687fb06f2107c21884470fce1da445284f70d3603243684003801e127c0008779000613043a383b50015) (ReplayFast.packedGroup 0 0x3c251849f0932)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1081394 : (runProg 6 (evenMask 217) (s1081394,get4 s1081394 0) p1081394).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1591 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1597 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1602 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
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
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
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
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h56 h58 h106 h123 h125
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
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
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1081394 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1410,(R (R Z2589 u113 113) u122 122),Z3919⟩,⟨Z459,Z1610,Z2856,Z4029⟩,⟨Z751,(R u70 Z1944 70),Z3295,Z4097⟩,⟨(R u7 Z1118 7),Z2259,Z3619,Z4167⟩⟩,⟨⟨(R u6 (R u1 Z42 1) 6),(R Z1475 u89 89),Z2650,Z3938⟩,⟨Z525,Z1725,(R u58 (R u57 Z2953 57) 58),Z4047⟩,⟨Z858,Z2016,Z3322,(R Z4114 u106 106)⟩,⟨Z1204,Z2335,Z3724,Z1204⟩⟩,⟨⟨(R u70 Z277 70),Z1522,Z2685,Z3974⟩,⟨Z607,Z1794,(R u125 (R u121 Z3137 121) 125),Z4063⟩,⟨Z937,Z2205,Z3412,Z4131⟩,⟨Z1339,Z2398,Z3861,Z1339⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z1566,Z2791,Z4010⟩,⟨Z682,Z1839,(R (R Z3233 u59 59) u61 61),Z4081⟩,⟨Z994,Z2232,Z3543,(R Z4149 u56 56)⟩,⟨Z1381,Z2458,Z3900,Z1381⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1414,Z2594,Z3923⟩,⟨Z484,Z1635,Z2898,Z4033⟩,⟨Z784,(R u7 Z1967 7),Z3303,Z4101⟩,⟨(R u71 Z1139 71),(R Z2271 u106 106),Z3654,(R u71 Z1139 71)⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),Z1484,Z2657,Z3954⟩,⟨Z551,Z1746,Z3052,Z4051⟩,⟨Z892,Z2051,Z3335,(R Z4118 u106 106)⟩,⟨Z1213,Z2371,Z3760,Z1213⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z1528,Z2689,Z3980⟩,⟨Z613,Z1806,(R u125 (R u121 Z3144 121) 125),Z4067⟩,⟨Z947,(R (R Z2220 u105 105) u123 123),Z3434,Z4137⟩,⟨(R Z1347 u59 59),Z2412,Z3874,(R Z1347 u59 59)⟩⟩,⟨⟨(R u1 Z379 1),Z1581,Z2796,Z4016⟩,⟨(R u71 Z714 71),Z1851,Z3264,Z4085⟩,⟨Z1019,Z2236,Z3572,(R Z4154 u56 56)⟩,⟨Z1387,Z2468,Z3905,Z1387⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1419,Z2627,Z3927⟩,⟨Z501,(R u1 Z1647 1),Z2910,(R Z4037 u106 106)⟩,⟨Z790,(R u71 Z1993 71),Z3307,Z4105⟩,⟨(R u71 Z1152 71),(R (R Z2299 u41 41) u61 61),Z3707,(R u71 Z1152 71)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1494,Z2675,Z3960⟩,⟨Z568,Z1760,Z3098,Z4055⟩,⟨Z900,(R Z2139 u41 41),Z3372,(R Z4122 u106 106)⟩,⟨Z1307,Z2382,Z3789,Z1307⟩⟩,⟨⟨(R u71 Z311 71),Z1537,(R (R Z2721 u49 49) u61 61),(R Z3994 u106 106)⟩,⟨(R u70 Z664 70),Z1824,(R u125 Z3155 125),(R Z4073 u56 56)⟩,⟨Z975,Z2224,Z3479,Z4141⟩,⟨(R (R Z1372 u89 89) u123 123),Z2421,Z3882,(R (R Z1372 u89 89) u123 123)⟩⟩,⟨⟨(R u65 Z405 65),Z1586,Z2818,Z4020⟩,⟨(R u71 Z726 71),Z1879,Z3271,Z4089⟩,⟨(R u6 Z1069 6),Z2240,Z3578,(R Z4158 u56 56)⟩,⟨Z1393,Z2479,Z3910,Z1393⟩⟩⟩,⟨⟨⟨Z35,Z1428,(R (R Z2642 u113 113) u123 123),Z3934⟩,⟨Z513,(R (R Z1687 u105 105) u113 113),(R u58 (R u57 Z2949 57) 58),Z4042⟩,⟨(R u65 Z821 65),(R u71 Z2002 71),Z3314,Z4110⟩,⟨Z1163,Z2330,Z3718,Z1163⟩⟩,⟨⟨Z188,Z1514,Z2679,Z3966⟩,⟨Z580,Z1780,(R (R Z3102 u122 122) u123 123),(R Z4059 u56 56)⟩,⟨Z907,(R (R Z2194 u41 41) u59 59),Z3384,Z4127⟩,⟨(R (R Z1319 u89 89) u122 122),Z2390,Z3817,(R (R Z1319 u89 89) u122 122)⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z1547,(R Z2779 u56 56),Z4002⟩,⟨(R u70 Z674 70),Z1828,(R Z3210 u122 122),Z4077⟩,⟨Z981,Z2228,Z3512,Z4145⟩,⟨Z1376,Z2435,Z3886,Z1376⟩⟩,⟨⟨Z434,Z1595,Z2837,Z4024⟩,⟨(R u71 Z732 71),(R u6 Z1914 6),Z3280,Z4093⟩,⟨(R u70 Z1099 70),Z2255,Z3613,(R Z4163 u56 56)⟩,⟨Z1403,Z2541,Z3915,Z1403⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1411,(R (R Z2591 u113 113) u122 122),Z3920⟩,⟨(R Z469 u106 106),Z1611,Z2887,Z4030⟩,⟨Z758,(R u70 Z1947 70),Z3297,(R Z4098 u56 56)⟩,⟨(R u7 Z1120 7),Z2266,Z3620,(R u7 Z1120 7)⟩⟩,⟨⟨(R u70 (R u65 Z62 65) 70),Z1481,Z2651,Z3944⟩,⟨Z526,Z1731,(R u58 (R u57 Z2954 57) 58),Z4048⟩,⟨Z880,Z2022,Z3328,(R Z4115 u106 106)⟩,⟨Z1207,Z2341,Z3735,Z1207⟩⟩,⟨⟨(R u70 Z278 70),Z1523,Z2686,Z3975⟩,⟨Z609,Z1795,(R u125 (R u121 Z3138 121) 125),Z4064⟩,⟨Z939,Z2214,Z3425,Z4132⟩,⟨(R (R Z1344 u25 25) u59 59),Z2409,Z3863,(R (R Z1344 u25 25) u59 59)⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z1567,Z2792,Z4011⟩,⟨Z686,Z1840,(R (R Z3234 u59 59) u61 61),Z4082⟩,⟨Z1001,Z2233,Z3545,Z4150⟩,⟨Z1382,Z2460,Z3902,Z1382⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1415,(R (R Z2615 u49 49) u59 59),Z3924⟩,⟨Z490,Z1636,Z2906,Z4034⟩,⟨Z786,(R u7 Z1968 7),Z3304,(R Z4102 u106 106)⟩,⟨(R u71 Z1142 71),(R Z2275 u106 106),Z3656,(R u71 Z1142 71)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1485,Z2663,Z3956⟩,⟨Z552,Z1749,(R Z3077 u59 59),(R Z4052 u106 106)⟩,⟨Z894,Z2054,Z3337,(R (R Z4119 u56 56) u106 106)⟩,⟨Z1269,(R Z2376 u106 106),Z3762,Z1269⟩⟩,⟨⟨(R u71 Z308 71),Z1531,Z2690,Z3984⟩,⟨Z618,Z1821,(R u125 (R u121 Z3148 121) 125),Z4068⟩,⟨Z950,(R Z2221 u123 123),Z3436,Z4138⟩,⟨Z1356,Z2414,Z3875,Z1356⟩⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z1582,Z2797,Z4017⟩,⟨(R u71 Z720 71),Z1860,Z3267,(R Z4086 u56 56)⟩,⟨Z1022,Z2237,Z3574,Z4155⟩,⟨Z1388,Z2469,Z3907,Z1388⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1420,Z2630,(R Z3931 u56 56)⟩,⟨Z506,(R u65 Z1670 65),Z2911,Z4039⟩,⟨Z791,(R u71 Z1994 71),Z3308,Z4106⟩,⟨(R u71 Z1153 71),(R (R Z2302 u41 41) u61 61),Z3708,(R u71 Z1153 71)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1508,Z2676,Z3962⟩,⟨Z574,Z1763,(R (R Z3099 u122 122) u123 123),Z4056⟩,⟨Z902,Z2170,Z3373,Z4123⟩,⟨Z1309,Z2383,Z3791,Z1309⟩⟩,⟨⟨(R u71 Z312 71),Z1538,(R Z2749 u113 113),Z3998⟩,⟨(R u70 Z667 70),Z1825,Z3158,Z4074⟩,⟨Z976,Z2225,Z3508,Z4142⟩,⟨(R Z1373 u123 123),Z2425,Z3883,(R Z1373 u123 123)⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z1587,Z2819,(R Z4021 u106 106)⟩,⟨(R u71 Z727 71),Z1890,Z3274,Z4090⟩,⟨Z1079,Z2241,Z3579,Z4159⟩,⟨Z1394,Z2482,Z3911,Z1394⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z1449 u25 25),(R (R Z2644 u113 113) u123 123),Z3935⟩,⟨Z516,Z1693,(R u58 (R u57 Z2950 57) 58),(R Z4044 u56 56)⟩,⟨(R u65 Z824 65),(R u71 Z2003 71),Z3317,Z4111⟩,⟨Z1168,Z2331,Z3719,Z1168⟩⟩,⟨⟨Z189,Z1518,Z2681,(R Z3971 u56 56)⟩,⟨Z590,Z1784,(R Z3104 u122 122),Z4060⟩,⟨Z913,(R Z2195 u59 59),Z3385,(R Z4128 u56 56)⟩,⟨(R (R Z1320 u89 89) u122 122),Z2392,Z3830,(R (R Z1320 u89 89) u122 122)⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z1550,Z2780,(R Z4007 u56 56)⟩,⟨(R u70 Z676 70),Z1830,Z3211,Z4078⟩,⟨Z987,Z2229,Z3514,Z4146⟩,⟨Z1378,Z2444,Z3895,Z1378⟩⟩,⟨⟨Z442,Z1597,Z2838,Z4025⟩,⟨Z735,(R u6 Z1918 6),Z3283,Z4094⟩,⟨(R u70 Z1100 70),Z2256,Z3614,(R Z4164 u56 56)⟩,⟨Z1404,Z2580,Z3916,Z1404⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1412,(R (R Z2592 u113 113) u122 122),Z3921⟩,⟨Z474,Z1612,Z2888,Z4031⟩,⟨Z766,(R u70 Z1949 70),Z3301,Z4099⟩,⟨(R u7 Z1122 7),Z2268,Z3652,(R u7 Z1122 7)⟩⟩,⟨⟨(R u70 (R u65 Z66 65) 70),Z1482,Z2655,Z3948⟩,⟨Z527,(R Z1741 u106 106),(R u58 (R u57 Z2955 57) 58),Z4049⟩,⟨Z886,(R Z2035 u56 56),Z3331,(R Z4116 u106 106)⟩,⟨Z1210,Z2359,Z3737,Z1210⟩⟩,⟨⟨(R u70 Z279 70),Z1525,Z2687,Z3976⟩,⟨Z610,Z1798,(R u125 (R u121 Z3142 121) 125),Z4065⟩,⟨Z942,(R (R Z2217 u105 105) u123 123),Z3432,Z4133⟩,⟨(R (R Z1345 u25 25) u59 59),Z2410,Z3866,(R (R Z1345 u25 25) u59 59)⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z1572,Z2793,Z4012⟩,⟨(R u7 Z697 7),Z1849,(R (R Z3237 u59 59) u61 61),Z4083⟩,⟨Z1003,Z2234,Z3563,Z4151⟩,⟨Z1383,Z2461,Z3903,Z1383⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1416,(R (R Z2616 u49 49) u59 59),Z3925⟩,⟨Z493,Z1638,Z2907,Z4035⟩,⟨Z787,(R u7 Z1974 7),Z3305,Z4103⟩,⟨(R u71 Z1146 71),Z2276,Z3658,(R u71 Z1146 71)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1492,Z2667,(R Z3957 u106 106)⟩,⟨Z553,Z1752,Z3095,Z4053⟩,⟨Z898,Z2059,Z3339,(R Z4120 u106 106)⟩,⟨(R Z1290 u25 25),(R Z2377 u106 106),Z3763,(R Z1290 u25 25)⟩⟩,⟨⟨(R u71 Z309 71),Z1534,Z2691,Z3986⟩,⟨Z619,Z1822,(R u125 (R u121 Z3149 121) 125),Z4069⟩,⟨Z951,(R (R Z2222 u105 105) u123 123),Z3437,Z4139⟩,⟨(R (R Z1370 u89 89) u123 123),Z2415,Z3880,(R (R Z1370 u89 89) u123 123)⟩⟩,⟨⟨(R u65 Z396 65),Z1583,Z2806,Z4018⟩,⟨(R u71 Z721 71),Z1866,Z3268,Z4087⟩,⟨(R Z1051 u69 69),Z2238,Z3575,Z4156⟩,⟨Z1389,Z2472,Z3908,Z1389⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1421,Z2639,(R Z3932 u56 56)⟩,⟨Z510,(R u65 Z1673 65),(R u58 (R u57 Z2947 57) 58),Z4040⟩,⟨(R u1 Z804 1),(R u71 Z1997 71),Z3309,Z4107⟩,⟨(R u71 Z1155 71),(R Z2324 u105 105),Z3710,(R u71 Z1155 71)⟩⟩,⟨⟨Z161,Z1512,Z2677,Z3964⟩,⟨Z578,Z1775,(R (R Z3100 u122 122) u123 123),Z4057⟩,⟨Z903,(R (R Z2191 u41 41) u59 59),Z3380,Z4124⟩,⟨(R (R Z1317 u89 89) u122 122),Z2385,Z3792,(R (R Z1317 u89 89) u122 122)⟩⟩,⟨⟨(R u71 Z313 71),Z1541,Z2753,Z4000⟩,⟨(R u70 Z670 70),Z1826,(R Z3182 u61 61),Z4075⟩,⟨Z978,Z2226,Z3509,(R Z4143 u56 56)⟩,⟨(R (R Z1374 u89 89) u123 123),Z2432,Z3884,(R (R Z1374 u89 89) u123 123)⟩⟩,⟨⟨Z421,Z1589,Z2823,Z4022⟩,⟨(R u71 Z729 71),(R Z1900 u69 69),Z3276,(R Z4091 u106 106)⟩,⟨(R u70 Z1089 70),Z2242,Z3591,Z4160⟩,⟨Z1395,Z2485,Z3913,Z1395⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R Z1450 u25 25) u61 61),(R (R Z2646 u113 113) u123 123),Z3936⟩,⟨Z519,Z1707,(R u58 (R u57 Z2951 57) 58),Z4045⟩,⟨(R u65 Z830 65),(R u71 Z2004 71),Z3319,Z4112⟩,⟨Z1174,Z2332,Z3721,Z1174⟩⟩,⟨⟨Z190,Z1519,Z2682,(R Z3972 u56 56)⟩,⟨Z596,Z1786,(R u125 (R u121 Z3132 121) 125),Z4061⟩,⟨Z916,Z2201,Z3390,Z4129⟩,⟨(R Z1321 u122 122),Z2394,Z3858,(R Z1321 u122 122)⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z1561,Z2785,(R Z4008 u56 56)⟩,⟨(R u70 Z677 70),Z1835,Z3231,(R Z4079 u106 106)⟩,⟨Z988,Z2230,Z3515,Z4147⟩,⟨Z1379,Z2455,Z3896,Z1379⟩⟩,⟨⟨Z450,Z1602,Z2839,Z4026⟩,⟨Z745,(R u70 Z1938 70),Z3291,Z4095⟩,⟨(R u70 Z1102 70),Z2257,Z3616,Z4165⟩,⟨Z1405,Z2583,(R Z3917 u106 106),Z1405⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1413,(R Z2593 u122 122),Z3922⟩,⟨Z480,Z1624,Z2891,Z4032⟩,⟨Z769,(R u70 Z1950 70),Z3302,Z4100⟩,⟨Z1132,Z2269,Z3653,Z1132⟩⟩,⟨⟨(R u70 (R u65 Z67 65) 70),Z1483,Z2656,Z3950⟩,⟨Z550,(R Z1744 u106 106),(R u58 (R u57 Z2956 57) 58),Z4050⟩,⟨Z889,Z2045,Z3333,(R Z4117 u106 106)⟩,⟨Z1212,Z2369,Z3758,Z1212⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z1526,Z2688,Z3978⟩,⟨Z612,Z1799,(R u125 (R u121 Z3143 121) 125),(R Z4066 u106 106)⟩,⟨Z945,(R (R Z2219 u105 105) u123 123),Z3433,(R Z4136 u56 56)⟩,⟨(R (R Z1346 u25 25) u59 59),Z2411,Z3868,(R (R Z1346 u25 25) u59 59)⟩⟩,⟨⟨(R u1 Z370 1),Z1573,Z2794,Z4015⟩,⟨(R u7 Z703 7),Z1850,(R Z3262 u123 123),Z4084⟩,⟨Z1013,Z2235,Z3564,Z4152⟩,⟨Z1384,Z2466,Z3904,Z1384⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1417,(R (R Z2618 u49 49) u59 59),Z3926⟩,⟨Z500,Z1639,Z2908,Z4036⟩,⟨Z789,(R u71 Z1991 71),Z3306,Z4104⟩,⟨(R u71 Z1148 71),(R (R Z2297 u41 41) u61 61),Z3696,(R u71 Z1148 71)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1493,Z2674,(R Z3958 u106 106)⟩,⟨Z566,Z1754,Z3097,Z4054⟩,⟨Z899,(R u58 Z2136 58),Z3341,(R Z4121 u106 106)⟩,⟨Z1306,(R Z2378 u106 106),Z3787,Z1306⟩⟩,⟨⟨(R u71 Z310 71),Z1535,Z2693,(R Z3993 u106 106)⟩,⟨Z633,Z1823,(R u125 (R u121 Z3150 121) 125),Z4070⟩,⟨Z972,Z2223,Z3439,Z4140⟩,⟨(R (R Z1371 u89 89) u123 123),Z2419,Z3881,(R (R Z1371 u89 89) u123 123)⟩⟩,⟨⟨(R u65 Z399 65),Z1584,Z2817,Z4019⟩,⟨(R u71 Z723 71),Z1869,Z3270,Z4088⟩,⟨(R Z1053 u69 69),Z2239,Z3577,Z4157⟩,⟨Z1392,Z2474,Z3909,Z1392⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1422,(R (R Z2641 u113 113) u123 123),Z3933⟩,⟨Z512,(R u65 Z1679 65),(R u58 (R u57 Z2948 57) 58),Z4041⟩,⟨(R (R Z814 u25 25) u49 49),(R u71 Z2000 71),Z3310,(R Z4109 u56 56)⟩,⟨(R u71 Z1156 71),Z2329,Z3716,(R u71 Z1156 71)⟩⟩,⟨⟨Z187,Z1513,Z2678,Z3965⟩,⟨Z579,Z1778,(R (R Z3101 u122 122) u123 123),Z4058⟩,⟨Z905,(R (R Z2193 u41 41) u59 59),Z3382,Z4125⟩,⟨(R (R Z1318 u89 89) u122 122),Z2388,Z3806,(R (R Z1318 u89 89) u122 122)⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z1543,Z2760,Z4001⟩,⟨(R u70 Z673 70),Z1827,Z3199,Z4076⟩,⟨Z979,Z2227,Z3510,Z4144⟩,⟨Z1375,Z2433,Z3885,Z1375⟩⟩,⟨⟨Z425,Z1591,Z2833,Z4023⟩,⟨(R u71 Z730 71),(R Z1901 u69 69),Z3277,Z4092⟩,⟨(R u70 Z1095 70),Z2243,Z3593,(R Z4162 u56 56)⟩,⟨Z1402,Z2486,Z3914,Z1402⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R Z1451 u25 25) u61 61),Z2647,Z3937⟩,⟨Z521,Z1722,(R u58 (R u57 Z2952 57) 58),Z4046⟩,⟨Z845,Z2011,Z3320,(R Z4113 u106 106)⟩,⟨(R Z1187 u56 56),Z2333,Z3722,(R Z1187 u56 56)⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),Z1520,Z2684,Z3973⟩,⟨Z599,Z1789,(R u125 (R u121 Z3136 121) 125),Z4062⟩,⟨Z933,Z2203,Z3403,Z4130⟩,⟨Z1322,Z2396,Z3860,Z1322⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z1565,Z2790,Z4009⟩,⟨(R u70 Z679 70),Z1836,(R (R Z3232 u59 59) u61 61),Z4080⟩,⟨Z990,Z2231,Z3531,Z4148⟩,⟨Z1380,Z2456,Z3899,Z1380⟩⟩,⟨⟨Z453,Z1607,Z2840,(R Z4028 u56 56)⟩,⟨Z749,(R u70 Z1940 70),Z3292,Z4096⟩,⟨(R u70 Z1103 70),Z2258,Z3618,Z4166⟩,⟨Z1408,(R (R Z2588 u113 113) u122 122),(R Z3918 u106 106),Z1408⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1081394 ok1081394)
