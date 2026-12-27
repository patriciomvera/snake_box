import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s1672699 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 61030076833871) (lf 286739) (lf 286739)) (node (lf 31338833158153) (lf 3277119) (lf 31338833158153) (lf 31338833158153)) (lf 55530236715075) (lf 14832853195)) (node (node (lf 99516339658901) (lf 974931) (lf 99516339658901) (lf 99516339658901)) (node (lf 3288719403) (lf 3514795) (lf 3288719403) (lf 3288719403)) (lf 119310502125765) (lf 123710025162959)) (node (node (lf 837756402579759250) (lf 17249067231) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 101716973625493) (lf 119856968712216) (lf 101716973625493) (lf 101716973625493)) (lf 100949364644900102929465414) (lf 64328745918501)) (node (node (lf 123708011454617) (lf 3227925) (lf 123708011454617) (lf 123708011454617)) (node (lf 7084401006900703232156) (lf 117660629778496) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 1761367) (lf 16175145161))) (node (node (node (lf 368669) (lf 140203773485287) (lf 368669) (lf 368669)) (node (lf 128105521160357) (lf 3227975) (lf 128105521160357) (lf 128105521160357)) (lf 117111747322053) (lf 53332555767837)) (node (node (lf 118207768879251) (lf 17248886969) (lf 118207768879251) (lf 118207768879251)) (node (lf 16040452267) (lf 3178857) (lf 16040452267) (lf 16040452267)) (lf 58829174317131) (lf 53332690051161)) (node (node (lf 12684861595) (lf 17249067261) (lf 12684861595) (lf 12684861595)) (node (lf 12416622761) (lf 123156577386536) (lf 12416622761) (lf 12416622761)) (lf 53331750395977) (lf 1062977070777794724)) (node (node (lf 11476983971) (lf 3244315) (lf 11476983971) (lf 11476983971)) (node (lf 140200686117039) (lf 131954818023496) (lf 140200686117039) (lf 140200686117039)) (lf 122060220711062) (lf 16040960235))) (node (node (node (lf 1204243) (lf 62129856913489) (lf 1204243) (lf 1204243)) (node (lf 10994736874783114616866) (lf 3457359) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 56630687948871) (lf 139103322218653)) (node (node (lf 84628054252200188107210760) (lf 1925339) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 11216124826914795126824) (lf 3359091) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 1679437) (lf 123710025179345)) (node (node (lf 4228112407) (lf 9482770506746634698944) (lf 4228112407) (lf 4228112407)) (node (lf 11584834533905444192282) (lf 126455917625396) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 1080987069898670284) (lf 130857454854310)) (node (node (lf 125905424130211) (lf 3227943) (lf 125905424130211) (lf 125905424130211)) (node (lf 106115691421857) (lf 128657222615126) (lf 106115691421857) (lf 106115691421857)) (lf 119311441764553) (lf 68727060930605))) (node (node (node (lf 46730922074131) (lf 141303419347177) (lf 46730922074131) (lf 46730922074131)) (node (lf 7315267629) (lf 3178841) (lf 7315267629) (lf 7315267629)) (lf 44535120453701) (lf 53332690001951)) (node (node (lf 7969822190145161576584) (lf 16980484285) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 3557187619) (lf 3539325) (lf 3557187619) (lf 3557187619)) (lf 15906513101) (lf 9445746397716005126304)) (node (node (lf 35736342749209) (lf 3211529) (lf 35736342749209) (lf 35736342749209)) (node (lf 68723570810925) (lf 2064508) (lf 68723570810925) (lf 68723570810925)) (lf 48933972254741) (lf 13282160193960348811304)) (node (node (lf 56628003282983) (lf 3211569) (lf 56628003282983) (lf 56628003282983)) (node (lf 9445602264933327044768) (lf 139653010145376) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 14564270233) (lf 139104127590573)))) (node (node (node (node (lf 1597587) (lf 69826438291535) (lf 1597587) (lf 1597587)) (node (lf 89464347826477860678582308) (lf 3440961) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 46734412161093) (lf 1810525)) (node (node (lf 810733705035423890) (lf 679987) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 3154468903) (lf 3228003) (lf 3154468903) (lf 3154468903)) (lf 128107132035271) (lf 140202833862815)) (node (node (lf 1946378261) (lf 1153061708313116862) (lf 1946378261) (lf 1946378261)) (node (lf 101167217803412) (lf 128653061865496) (lf 101167217803412) (lf 101167217803412)) (lf 16040730831) (lf 107598382910851810972958756)) (node (node (lf 1008911880453079192) (lf 3162391) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 9298010295745849426076) (lf 126456722931776) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 103367511432038939215151174) (lf 1925227))) (node (node (node (lf 1417373) (lf 140203773452495) (lf 1417373) (lf 1417373)) (node (lf 8560118005452542083208) (lf 3424585) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 954875284611965122) (lf 68725718556701)) (node (node (lf 117658348617879) (lf 17181769912) (lf 117658348617879) (lf 117658348617879)) (node (lf 8781505959783715651750) (lf 3457387) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 50033081278531) (lf 70925010329681)) (node (node (lf 12684861589) (lf 141304358904033) (lf 12684861589) (lf 12684861589)) (node (lf 12416524441) (lf 131952670539816) (lf 12416524441) (lf 12416524441)) (lf 12396644407632502292552) (lf 61029808365639)) (node (node (lf 55528088969251) (lf 3178785) (lf 55528088969251) (lf 55528088969251)) (node (lf 1144019871287689374) (lf 119860995244116) (lf 1144019871287689374) (lf 1144019871287689374)) (lf 48934106603545) (lf 68727060930667))) (node (node (node (lf 5570207763) (lf 62129722499121) (lf 5570207763) (lf 5570207763)) (node (lf 102816082649251) (lf 3375445) (lf 102816082649251) (lf 102816082649251)) (lf 118210990497987) (lf 8265136760400524181660)) (node (node (lf 101715094462613) (lf 2072701) (lf 101715094462613) (lf 101715094462613)) (node (lf 106114751783081) (lf 3506547) (lf 106114751783081) (lf 106114751783081)) (lf 5436448837) (lf 123710025113761)) (node (node (lf 10805829787) (lf 3219847) (lf 10805829787) (lf 10805829787)) (node (lf 35738222026797) (lf 139650057355316) (lf 35738222026797) (lf 35738222026797)) (lf 5704933443) (lf 1908841)) (node (node (lf 99517413531813) (lf 3424553) (lf 99517413531813) (lf 99517413531813)) (node (lf 141300197744825) (lf 123159932829786) (lf 141300197744825) (lf 141300197744825)) (lf 15101272279) (lf 132507057873125))) (node (node (node (lf 29139004497941) (lf 132506789224625) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879686315) (lf 3440987) (lf 11879686315) (lf 11879686315)) (lf 57729796874311) (lf 69825364451415)) (node (node (lf 50031738724379) (lf 141304224522429) (lf 50031738724379) (lf 50031738724379)) (node (lf 1482805) (lf 3441023) (lf 1482805) (lf 1482805)) (lf 8707854109071898132676) (lf 7181475939)) (node (node (lf 53328528777241) (lf 3244301) (lf 53328528777241) (lf 53328528777241)) (node (lf 106115557187765) (lf 116560715481146) (lf 106115557187765) (lf 106115557187765)) (lf 102762974708232082422267924) (lf 128108608659625)) (node (node (lf 127005338443943) (lf 3424565) (lf 127005338443943) (lf 127005338443943)) (node (lf 6644342851) (lf 138553766936676) (lf 6644342851) (lf 6644342851)) (lf 52233044189211) (lf 9298226494919463764140)))) (node (node (node (node (lf 40134926082057) (lf 140203907735787) (lf 40134926082057) (lf 40134926082057)) (node (lf 89464347826477860678565896) (lf 3547567) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 11953868503918762827842) (lf 53332555816989)) (node (node (lf 1237015) (lf 8389566517) (lf 1237015) (lf 1237015)) (node (lf 7449468967) (lf 3457381) (lf 7449468967) (lf 7449468967)) (lf 128107668906181) (lf 140202699579551)) (node (node (lf 4093911069) (lf 70927023841345) (lf 4093911069) (lf 4093911069)) (node (lf 35737953542185) (lf 98967321215016) (lf 35737953542185) (lf 35737953542185)) (lf 14966972615) (lf 130307766132933)) (node (node (lf 2885984291) (lf 3375385) (lf 2885984291) (lf 2885984291)) (node (lf 35738356244511) (lf 139650862661696) (lf 35738356244511) (lf 35738356244511)) (lf 103367511432038389123694614) (lf 59930565173291))) (node (node (node (lf 385055) (lf 8855513644349823500462) (lf 385055) (lf 385055)) (node (lf 58827026571307) (lf 3162443) (lf 58827026571307) (lf 58827026571307)) (lf 1026937276964864197) (lf 123709890977949)) (node (node (lf 13745439023113) (lf 140753059381432) (lf 13745439023113) (lf 13745439023113)) (node (lf 35737416622121) (lf 3309935) (lf 35737416622121) (lf 35737416622121)) (lf 12175328513094859710530) (lf 70925010214945)) (node (node (lf 1302559) (lf 17249050817) (lf 1302559) (lf 1302559)) (node (lf 34638710399003) (lf 102266661453876) (lf 34638710399003) (lf 34638710399003)) (lf 123709085573321) (lf 108203214782563847118798886)) (node (node (lf 55528357437477) (lf 3424547) (lf 55528357437477) (lf 55528357437477)) (node (lf 35738356260913) (lf 128657088397396) (lf 35738356260913) (lf 35738356260913)) (lf 53332287332425) (lf 59930565189709))) (node (node (node (lf 3422773267) (lf 111225898279995991998988336) (lf 3422773267) (lf 3422773267)) (node (lf 1053944578930204834) (lf 3490133) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 127008023060679) (lf 9298167940976408625308)) (node (node (lf 119307817394325) (lf 14020102025498824900668) (lf 119307817394325) (lf 119307817394325)) (node (lf 132504104607917) (lf 3187075) (lf 132504104607917) (lf 132504104607917)) (lf 7315497029) (lf 123709890961569)) (node (node (lf 10671579287) (lf 3350935) (lf 10671579287) (lf 10671579287)) (node (lf 33539064504349) (lf 1736788) (lf 33539064504349) (lf 33539064504349)) (lf 5839151123) (lf 62129454243913)) (node (node (lf 810742502202319010) (lf 3162411) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 141300197728433) (lf 131956025983066) (lf 141300197728433) (lf 141300197728433)) (lf 123709622493385) (lf 130307900350669))) (node (node (node (lf 10182836931263069331474) (lf 9445818464107209818288) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 11879686309) (lf 3277151) (lf 11879686309) (lf 11879686309)) (lf 48933703852041) (lf 69825364418639)) (node (node (lf 10404368998033204142098) (lf 69826438225983) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 93089501971846011145191444) (lf 92369177608216) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 6376005711) (lf 6913024067)) (node (node (lf 10625756950164884652056) (lf 3162383) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 103916399665309) (lf 125356808634426) (lf 103916399665309) (lf 103916399665309)) (lf 121510599237781) (lf 15638257865)) (node (node (lf 126455515504802) (lf 3359035) (lf 126455515504802) (lf 126455515504802)) (node (lf 6644392003) (lf 138553901154406) (lf 6644392003) (lf 6644392003)) (lf 52232909840411) (lf 62129856929871)))) (node (node (node (node (lf 110512261243017) (lf 132507192058063) (lf 110512261243017) (lf 110512261243017)) (node (lf 101716168335497) (lf 3227973) (lf 101716168335497) (lf 101716168335497)) (lf 125907571876035) (lf 68725718605901)) (node (node (lf 47830836371475) (lf 8523800679) (lf 47830836371475) (lf 47830836371475)) (node (lf 12819243183) (lf 3408231) (lf 12819243183) (lf 12819243183)) (lf 8560262138234951729288) (lf 9371954918371161129118)) (node (node (lf 6241624093) (lf 70926889525345) (lf 6241624093) (lf 6241624093)) (node (lf 106115288703145) (lf 109962437656616) (lf 106115288703145) (lf 106115288703145)) (lf 1712209) (lf 129757943210180)) (node (node (lf 6644129827) (lf 3490073) (lf 6644129827) (lf 6644129827)) (node (lf 69823216705583) (lf 123158724870216) (lf 69823216705583) (lf 69823216705583)) (lf 122060287959238) (lf 13355938164705535475786))) (node (node (node (lf 1433759) (lf 62129856946281) (lf 1433759) (lf 1433759)) (node (lf 32438747488291) (lf 3293515) (lf 32438747488291) (lf 32438747488291)) (lf 47834058006599) (lf 123709890928845)) (node (node (lf 84626873552489231146975240) (lf 2072763) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 62125695672361) (lf 3457393) (lf 62125695672361) (lf 62125695672361)) (lf 120410416439491) (lf 106390194929471083827036192)) (node (node (lf 6375612447) (lf 17248952545) (lf 6375612447) (lf 6375612447)) (node (lf 34638576115739) (lf 117659824472116) (lf 34638576115739) (lf 34638576115739)) (lf 132506252353741) (lf 131407277777063)) (node (node (lf 10773348923201055662114) (lf 3227941) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 96718788228421268288176160) (lf 119861129461846) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 12691792317210438565960) (lf 68727060930661))) (node (node (node (lf 10403111059) (lf 132507192107217) (lf 10403111059) (lf 10403111059)) (node (lf 3020251173) (lf 3424599) (lf 3020251173) (lf 3020251173)) (lf 963883583378350274) (lf 69825498701915)) (node (node (lf 101715631349897) (lf 114852675792886373586534460) (lf 101715631349897) (lf 101715631349897)) (node (lf 1080969475564880044) (lf 3416479) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 13758980293) (lf 123709622460577)) (node (node (lf 14966579351) (lf 3514795) (lf 14966579351) (lf 14966579351)) (node (lf 35738221977645) (lf 1867876) (lf 35738221977645) (lf 35738221977645)) (lf 51133264076883) (lf 62129454227497)) (node (node (lf 1026919682631073957) (lf 3309867) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 7121298999747529801888) (lf 126458870415456) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 14564368537) (lf 132507057823917))) (node (node (node (lf 117108257235091) (lf 958563) (lf 117108257235091) (lf 117108257235091)) (node (lf 15906218149) (lf 3408225) (lf 15906218149) (lf 15906218149)) (lf 99135754527523827993837576) (lf 123710025195735)) (node (node (lf 102814874558611) (lf 14093889002892771967038) (lf 102814874558611) (lf 102814874558611)) (node (lf 93091568025196665124454420) (lf 105563317338136) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 7449731147) (lf 106993846205060452603936802)) (node (node (lf 123708011454623) (lf 3293455) (lf 123708011454623) (lf 123708011454623)) (node (lf 139101174472877) (lf 138550948364346) (lf 139101174472877) (lf 139101174472877)) (lf 120960776315028) (lf 132506789388489)) (node (node (lf 26940786663433) (lf 3522875) (lf 26940786663433) (lf 26940786663433)) (node (lf 13624729795) (lf 139653681234026) (lf 13624729795) (lf 13624729795)) (lf 12765570287955624935450) (lf 62129856897071))))) (node (node (node (node (node (lf 548883) (lf 61030076833839) (lf 548883) (lf 548883)) (node (lf 57728185999397) (lf 3350935) (lf 57728185999397) (lf 57728185999397)) (lf 46734412128323) (lf 14967070923)) (node (node (lf 117108525703317) (lf 974899) (lf 117108525703317) (lf 117108525703317)) (node (lf 3288719399) (lf 3539297) (lf 3288719399) (lf 3288719399)) (lf 128106595147973) (lf 140202833862871)) (node (node (lf 981871590655615122) (lf 17249067199) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 103915996881045) (lf 123155503644696) (lf 103915996881045) (lf 103915996881045)) (lf 14027448523) (lf 59930162274341)) (node (node (lf 864779649745649816) (lf 3277077) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 9298023808194401697964) (lf 119859653066816) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 52232775721043) (lf 16175145129))) (node (node (node (lf 630813) (lf 131407411994831) (lf 630813) (lf 630813)) (node (lf 101716705222793) (lf 3342663) (lf 101716705222793) (lf 101716705222793)) (lf 125907840344261) (lf 68725987057741)) (node (node (lf 118208171548823) (lf 17248755897) (lf 118208171548823) (lf 118208171548823)) (node (lf 12819226791) (lf 3309929) (lf 12819226791) (lf 12819226791)) (lf 50032947060803) (lf 53332690051153)) (node (node (lf 10805813397) (lf 17249067249) (lf 10805813397) (lf 10805813397)) (node (lf 12416622745) (lf 125355600674856) (lf 12416622745) (lf 12416622745)) (lf 62127843418185) (lf 1892455)) (node (node (lf 93469629776035) (lf 3277083) (lf 93469629776035) (lf 93469629776035)) (node (lf 140200686117023) (lf 138551887888456) (lf 140200686117023) (lf 140200686117023)) (lf 1777753) (lf 1071986469458493610))) (node (node (node (lf 1543675923) (lf 70926084202545) (lf 1543675923) (lf 1543675923)) (node (lf 129204361732267) (lf 3178833) (lf 129204361732267) (lf 129204361732267)) (lf 12027664488512367419458) (lf 139103053717709)) (node (node (lf 84628054252200188107194376) (lf 1925307) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 11216124835161333678124) (lf 3391859) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 5436448843) (lf 141302345490649)) (node (node (lf 6375596055) (lf 3162371) (lf 6375596055) (lf 6375596055)) (node (lf 855787295844155546) (lf 128654940913716) (lf 855787295844155546) (lf 855787295844155546)) (lf 1080987069898670280) (lf 127558852591782)) (node (node (lf 99517413499043) (lf 3309863) (lf 99517413499043) (lf 99517413499043)) (node (lf 141300197744829) (lf 131955757547606) (lf 141300197744829) (lf 141300197744829)) (lf 14564384981) (lf 68726792429645))) (node (node (node (lf 29139004465171) (lf 132507057856721) (lf 29139004465171) (lf 29139004465171)) (node (lf 4094009381) (lf 3277145) (lf 4094009381) (lf 4094009381)) (lf 48933166964805) (lf 69825498701903)) (node (node (lf 7969822190145161560200) (lf 16980353213) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 3557187603) (lf 3359103) (lf 3557187603) (lf 3557187603)) (lf 14832738501) (lf 9445746397715736690848)) (node (node (lf 53328528793625) (lf 3227913) (lf 53328528793625) (lf 53328528793625)) (node (lf 68723570810909) (lf 2080894) (lf 68723570810909) (lf 68723570810909)) (lf 102762974726248130400632900) (lf 132506789404901)) (node (node (lf 1324114368627269666) (lf 3309873) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 9445602263833815416992) (lf 126459138850916) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 8265118743802991411352) (lf 9298240007368016167116)))) (node (node (node (node (lf 1597603) (lf 69826438291503) (lf 1597603) (lf 1597603)) (node (lf 89464347790445215167578120) (lf 3473729) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 55530505183301) (lf 53332555817045)) (node (node (lf 954848893111279762) (lf 13651122103079349665842) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 4228243499) (lf 3375461) (lf 4228243499) (lf 4228243499)) (lf 119310502125705) (lf 122610245099727)) (node (node (lf 4093878299) (lf 2105473) (lf 4093878299) (lf 4093878299)) (node (lf 103366241058964) (lf 131951596797976) (lf 103366241058964) (lf 103366241058964)) (lf 13893198023) (lf 107598678058756990325784612)) (node (node (lf 1008911880453062808) (lf 3211543) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 9298023808193998979228) (lf 128655746220096) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 103367511432038939215151126) (lf 61030211084363))) (node (node (node (lf 1679517) (lf 140203773452463) (lf 1679517) (lf 1679517)) (node (lf 8560118009301034123400) (lf 3457353) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1026932878649893058) (lf 105180088500219139439820828)) (node (node (lf 117658348609682) (lf 17181638840) (lf 117658348609682) (lf 117658348609682)) (node (lf 1450033) (lf 3309933) (lf 1450033) (lf 1450033)) (lf 58829979639883) (lf 53332689952801)) (node (node (lf 14832345237) (lf 141304358904001) (lf 14832345237) (lf 14832345237)) (node (lf 864792845361676440) (lf 138549740404776) (lf 864792845361676440) (lf 864792845361676440)) (lf 12396716465226540220488) (lf 61029808365607)) (node (node (lf 55528357404707) (lf 3211553) (lf 55528357404707) (lf 55528357404707)) (node (lf 1144019871287591070) (lf 123159530176596) (lf 1144019871287591070) (lf 1144019871287591070)) (lf 53332287348809) (lf 62129722712141))) (node (node (node (lf 1812127763) (lf 62129454063665) (lf 1812127763) (lf 1812127763)) (node (lf 129204361715875) (lf 3391829) (lf 129204361715875) (lf 129204361715875)) (lf 127007083520195) (lf 9298167940976811344028)) (node (node (lf 101715631349911) (lf 70926889492573) (lf 101715631349911) (lf 101715631349911)) (node (lf 132504104607919) (lf 3539315) (lf 132504104607919) (lf 132504104607919)) (lf 6241787981) (lf 141302345490593)) (node (node (lf 10805829783) (lf 3227907) (lf 10805829783) (lf 10805829783)) (node (lf 35738222026781) (lf 1523770) (lf 35738222026781) (lf 35738222026781)) (lf 5704933395) (lf 62129454243941)) (node (node (lf 125905692598437) (lf 3457321) (lf 125905692598437) (lf 125905692598437)) (node (lf 106115691323553) (lf 125358956118106) (lf 106115691323553) (lf 106115691323553)) (lf 14564384969) (lf 132507057873101))) (node (node (node (lf 46731190542357) (lf 9445818464107210014928) (lf 46731190542357) (lf 46731190542357)) (node (lf 11611234469) (lf 3490139) (lf 11611234469) (lf 11611234469)) (lf 48933703852101) (lf 52232909938719)) (node (node (lf 50031738740763) (lf 1153060608667254972) (lf 50031738740763) (lf 50031738740763)) (node (lf 33538661834789) (lf 3473791) (lf 33538661834789) (lf 33538661834789)) (lf 1695823) (lf 6778806339)) (node (node (lf 53330676293661) (lf 3260685) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115557187757) (lf 117660227125306) (lf 106115557187757) (lf 106115557187757)) (lf 102762974726246480931749908) (lf 16175145191)) (node (node (lf 127005338427555) (lf 3473717) (lf 127005338427555) (lf 127005338427555)) (node (lf 5033746499) (lf 139653278580836) (lf 5033746499) (lf 5033746499)) (lf 51133398278171) (lf 1957999)))) (node (node (node (node (lf 145138219417609) (lf 132507192090831) (lf 145138219417609) (lf 145138219417609)) (node (lf 97318121824421) (lf 3391811) (lf 97318121824421) (lf 97318121824421)) (lf 11953940561512800755778) (lf 51133398294605)) (node (node (lf 17044108140563) (lf 7852564565) (lf 17044108140563) (lf 17044108140563)) (node (lf 7449600047) (lf 3506533) (lf 7449600047) (lf 7449600047)) (lf 119310502109321) (lf 9371954918371161194702)) (node (node (lf 6241394717) (lf 70927023743073) (lf 6241394717) (lf 6241394717)) (node (lf 35737953542169) (lf 1376296) (lf 35737953542169) (lf 35737953542169)) (lf 16040714439) (lf 130307766132901)) (node (node (lf 6644080675) (lf 3408153) (lf 6644080675) (lf 6644080675)) (node (lf 69823350956091) (lf 116561655005256) (lf 69823350956091) (lf 69823350956091)) (lf 122610110881991) (lf 59930564976683))) (node (node (node (lf 647199) (lf 9372026984762365821102) (lf 647199) (lf 647199)) (node (lf 32438613270563) (lf 3195211) (lf 32438613270563) (lf 32438613270563)) (lf 1630279) (lf 121510733455565)) (node (node (lf 18143619751945) (lf 2089213) (lf 18143619751945) (lf 18143619751945)) (node (lf 62125695688745) (lf 3375473) (lf 62125695688745) (lf 62125695688745)) (lf 12175328519692063703115) (lf 106390194929471084095537232)) (node (node (lf 2214846491) (lf 141304224686305) (lf 2214846491) (lf 2214846491)) (node (lf 33539064487963) (lf 105565196386356) (lf 33539064487963) (lf 33539064487963)) (lf 132505178595529) (lf 108203214755541699262988326)) (node (node (lf 55528894308389) (lf 3457315) (lf 55528894308389) (lf 55528894308389)) (node (lf 35738356162593) (lf 131955623329876) (lf 35738356162593) (lf 35738356162593)) (lf 53332287332377) (lf 59930565189677))) (node (node (node (lf 5570256915) (lf 111225898279995991730552880) (lf 5570256915) (lf 5570256915)) (node (lf 1053944579064422562) (lf 3539285) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 127007486173379) (lf 1826911)) (node (node (lf 101715094446217) (lf 14020102025498824769596) (lf 101715094446217) (lf 101715094446217)) (node (lf 132504104607913) (lf 3219847) (lf 132504104607913) (lf 132504104607913)) (lf 7315628109) (lf 141302345474257)) (node (node (lf 12819095707) (lf 3416479) (lf 12819095707) (lf 12819095707)) (node (lf 68723570860085) (lf 1753174) (lf 68723570860085) (lf 68723570860085)) (lf 6107586627) (lf 62129454243881)) (node (node (lf 1026915284316102818) (lf 3195179) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 141300197728417) (lf 138553095848026) (lf 141300197728417) (lf 141300197728417)) (lf 15101272277) (lf 130307900350637))) (node (node (node (lf 10182981046451145187346) (lf 9445818464106941382832) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 12685025453) (lf 3318163) (lf 12685025453) (lf 12685025453)) (lf 57729796874249) (lf 69825364418591)) (node (node (lf 87421711769747) (lf 14093889002893308969054) (lf 87421711769747) (lf 87421711769747)) (node (lf 93091568025198314593337380) (lf 98966247473176) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 7449747535) (lf 6913024035)) (node (node (lf 10625756967207516225564) (lf 3211535) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 106115557138605) (lf 126456320278586) (lf 106115557138605) (lf 106115557138605)) (lf 119311307415701) (lf 15638257833)) (node (node (lf 1384489) (lf 3391803) (lf 1384489) (lf 1384489)) (node (lf 97322144410151951708749891) (lf 139653412798566) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (lf 50033349713947) (lf 62129856929839)))) (node (node (node (node (lf 11275534473) (lf 132507192058031) (lf 11275534473) (lf 11275534473)) (node (lf 101716705222821) (lf 3342661) (lf 101716705222821) (lf 101716705222821)) (lf 117111747289283) (lf 68725718605853)) (node (node (lf 1252017190694215698) (lf 8523800663) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 16040468655) (lf 3424615) (lf 16040468655) (lf 16040468655)) (lf 8560262142083443769480) (lf 9371954918370892693662)) (node (node (lf 85837127663781805736280084) (lf 70926889525313) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 106115288703129) (lf 116559507521576) (lf 106115288703129) (lf 106115288703129)) (lf 53331750412361) (lf 129757943210148)) (node (node (lf 87650737709102135901454371) (lf 3522841) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 69823216705567) (lf 125357748158536) (lf 69823216705567) (lf 69823216705567)) (lf 122060287959190) (lf 13355938164705535475754))) (node (node (node (lf 1695903) (lf 70926084202605) (lf 1695903) (lf 1695903)) (node (lf 58827831894059) (lf 3342667) (lf 58827831894059) (lf 58827831894059)) (lf 56630151028807) (lf 139103322218709)) (node (node (lf 84628054144109948558278664) (lf 2089195) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 62126769446957) (lf 3482023) (lf 62126769446957) (lf 62126769446957)) (lf 981897982156300482) (lf 106390194929469984315408416)) (node (node (lf 2080595991) (lf 17248952513) (lf 2080595991) (lf 2080595991)) (node (lf 11584834534455804051498) (lf 119858847760436) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 132506252353737) (lf 128108608413863)) (node (node (lf 10773348927599370608674) (lf 3309861) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 96718788228421268019740704) (lf 123159664394326) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 12691760790363645214744) (lf 62129722662989))) (node (node (node (lf 84672462880915) (lf 132507192074449) (lf 84672462880915) (lf 84672462880915)) (node (lf 7315234859) (lf 3473751) (lf 7315234859) (lf 7315234859)) (lf 1035941177416278210) (lf 53332690034719)) (node (node (lf 6789122479188201341064) (lf 17249050861) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1080969475564880040) (lf 3441021) (lf 1080969475564880040) (lf 1080969475564880040)) (lf 15906480331) (lf 9445746397716005191888)) (node (node (lf 14966841503) (lf 3547567) (lf 14966841503) (lf 14966841503)) (node (lf 68723839311925) (lf 1884262) (lf 68723839311925) (lf 68723839311925)) (lf 48933972369429) (lf 57731139051561)) (node (node (lf 1368103) (lf 3457325) (lf 1368103) (lf 1368103)) (node (lf 9445602264933595545776) (lf 128657893703776) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 15101272265) (lf 139104396091597))) (node (node (node (lf 99516339626131) (lf 958547) (lf 99516339626131) (lf 99516339626131)) (node (lf 15906349229) (lf 3440993) (lf 15906349229) (lf 15906349229)) (lf 99135754527527676485877768) (lf 123710025195727)) (node (node (lf 120407060603027) (lf 115457138711701987074490430) (lf 120407060603027) (lf 120407060603027)) (node (lf 93091568025198314593222676) (lf 109961363914776) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 6375989319) (lf 1876069)) (node (node (lf 106113677893785) (lf 3326223) (lf 106113677893785) (lf 106113677893785)) (node (lf 139101174472861) (lf 139650460008506) (lf 139101174472861) (lf 139101174472861)) (lf 118761551593620) (lf 132506789388457)) (node (node (lf 31339370061861) (lf 3277117) (lf 31339370061861) (lf 31339370061861)) (node (lf 111063963566275) (lf 138554572243056) (lf 111063963566275) (lf 111063963566275)) (lf 12765561280206010400794) (lf 69826572574799))))) (node (node (node (node (node (lf 141841429446674) (lf 69826438324303) (lf 141841429446674) (lf 141841429446674)) (node (lf 57727112224777) (lf 3375425) (lf 57727112224777) (lf 57727112224777)) (lf 55530505150531) (lf 14967070875)) (node (node (lf 117110136316053) (lf 811091) (lf 117110136316053) (lf 117110136316053)) (node (lf 4228259887) (lf 3162467) (lf 4228259887) (lf 4228259887)) (lf 110514274869385) (lf 123710025162911)) (node (node (lf 1286173) (lf 141304358887647) (lf 1286173) (lf 1286173)) (node (lf 103366442524836) (lf 125354526933016) (lf 103366442524836) (lf 103366442524836)) (lf 14027448519) (lf 107598678076773038304280644)) (node (node (lf 1008894837821505688) (lf 3293461) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 9298023808194401697948) (lf 123158187999296) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 52232641470487) (lf 15638012073))) (node (node (node (lf 630829) (lf 131407411994799) (lf 630829) (lf 630829)) (node (lf 6789194545579406164104) (lf 3375433) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 125908377215173) (lf 68725987057693)) (node (node (lf 118208171532435) (lf 15638143161) (lf 118208171532435) (lf 118208171532435)) (node (lf 16040452263) (lf 3359083) (lf 16040452263) (lf 16040452263)) (lf 58829040083011) (lf 53332690051105)) (node (node (lf 12684894365) (lf 17249067233) (lf 12684894365) (lf 12684894365)) (node (lf 12953526441) (lf 126455112319016) (lf 12953526441) (lf 12953526441)) (lf 62128917192781) (lf 61029942616163)) (node (node (lf 1351717) (lf 3490077) (lf 1351717) (lf 1351717)) (node (lf 864796144299262110) (lf 139651399532616) (lf 864796144299262110) (lf 864796144299262110)) (lf 53332287348821) (lf 1941613))) (node (node (node (lf 1812111379) (lf 62129856716849) (lf 1812111379) (lf 1812111379)) (node (lf 102815948431523) (lf 3211601) (lf 102815948431523) (lf 102815948431523)) (lf 12027736546106405347394) (lf 139103053717661)) (node (node (lf 88520954929301) (lf 1794235) (lf 88520954929301) (lf 88520954929301)) (node (lf 97318524526761) (lf 3424627) (lf 97318524526761) (lf 97318524526761)) (lf 5167996997) (lf 123710025179297)) (node (node (lf 6375858207) (lf 3187075) (lf 6375858207) (lf 6375858207)) (node (lf 1548349) (lf 131953475846196) (lf 1548349) (lf 1548349)) (lf 5839167571) (lf 1071984270166769830)) (node (node (lf 125905692565667) (lf 3375401) (lf 125905692565667) (lf 125905692565667)) (node (lf 106115691389105) (lf 138552827412566) (lf 106115691389105) (lf 106115691389105)) (lf 119311441764505) (lf 68726792429613))) (node (node (node (lf 46731190509587) (lf 132507057856689) (lf 46731190509587) (lf 46731190509587)) (node (lf 7315365933) (lf 3359067) (lf 7315365933) (lf 7315365933)) (lf 57729259987013) (lf 69825498701855)) (node (node (lf 1269787) (lf 141304224653533) (lf 1269787) (lf 1269787)) (node (lf 3959840803) (lf 3383707) (lf 3959840803) (lf 3959840803)) (lf 15906480325) (lf 9445746396616225063072)) (node (node (lf 53330676293663) (lf 3178765) (lf 53330676293663) (lf 53330676293663)) (node (lf 95507501207548606221221916) (lf 105565599039546) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 102762089264516544363790356) (lf 15638257893)) (node (node (lf 96218610196643) (lf 3375413) (lf 96218610196643) (lf 96218610196643)) (node (lf 4765294659) (lf 128658162139236) (lf 4765294659) (lf 4765294659)) (lf 1794139) (lf 9298240007368016167084)))) (node (node (node (node (lf 13020446866) (lf 110620845065368920025317422) (lf 13020446866) (lf 13020446866)) (node (lf 89464347826474012186542088) (lf 3506497) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 55531042054213) (lf 53332555817037)) (node (node (lf 954862087519248530) (lf 8389566565) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 7449468971) (lf 3391845) (lf 7449468971) (lf 7449468971)) (lf 119311039013061) (lf 122610245099679)) (node (node (lf 6241361947) (lf 70927023841393) (lf 6241361947) (lf 6241361947)) (node (lf 846777897163456660) (lf 138548666662936) (lf 846777897163456660) (lf 846777897163456660)) (lf 14966972619) (lf 107598678076771388835266596)) (node (node (lf 1335331) (lf 3227927) (lf 1335331) (lf 1335331)) (node (lf 1564735) (lf 131954281152576) (lf 1564735) (lf 1564735)) (lf 103367511405016791359471638) (lf 61030211084331))) (node (node (node (lf 1679533) (lf 9372026984762366017742) (lf 1679533) (lf 1679533)) (node (lf 8560118009301034107016) (lf 3490121) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1026937276696404162) (lf 123709890978005)) (node (node (lf 1253401) (lf 15571026104) (lf 1253401) (lf 1253401)) (node (lf 26941189365801) (lf 3342701) (lf 26941189365801) (lf 26941189365801)) (lf 58829979607107) (lf 53332555800657)) (node (node (lf 14832607389) (lf 17249050865) (lf 14832607389) (lf 14832607389)) (node (lf 1531963) (lf 139649252048936) (lf 1531963) (lf 1531963)) (lf 12396716473473078771788) (lf 61029808136231)) (node (node (lf 55528894275619) (lf 3277089) (lf 55528894275619) (lf 55528894275619)) (node (lf 1144019321196232862) (lf 125358553464916) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 53332287348761) (lf 62129722712109))) (node (node (node (lf 3422740499) (lf 111225898279995991999184976) (lf 3422740499) (lf 3422740499)) (node (lf 837765199746654370) (lf 3424597) (lf 837765199746654370) (lf 837765199746654370)) (lf 118211393167559) (lf 9298167940976811278492)) (node (node (lf 101715094462601) (lf 68727329366077) (lf 101715094462601) (lf 101715094462601)) (node (lf 106114751766697) (lf 3252619) (lf 106114751766697) (lf 106114751766697)) (lf 7315529805) (lf 123709890961617)) (node (node (lf 12819112095) (lf 3260675) (lf 12819112095) (lf 12819112095)) (node (lf 68723839311931) (lf 1572928) (lf 68723839311931) (lf 68723839311931)) (lf 6107619411) (lf 57731273498697)) (node (node (lf 125906229469349) (lf 3506473) (lf 125906229469349) (lf 125906229469349)) (node (lf 106115557171377) (lf 126458467762266) (lf 106115557171377) (lf 106115557171377)) (lf 119311441666201) (lf 132507057873069))) (node (node (node (lf 46732801155093) (lf 9445818464107210014896) (lf 46732801155093) (lf 46732801155093)) (node (lf 12684992683) (lf 3277149) (lf 12684992683) (lf 12684992683)) (lf 57729796874309) (lf 69825364451407)) (node (node (lf 50031738707987) (lf 2089087) (lf 50031738707987) (lf 50031738707987)) (node (lf 33538661834773) (lf 3506559) (lf 33538661834773) (lf 33538661834773)) (lf 5436465227) (lf 6778806307)) (node (node (lf 53330676293657) (lf 3293453) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115557187741) (lf 119859250413626) (lf 106115557187741) (lf 106115557187741)) (lf 102762974726248130400518164) (lf 132506789404873)) (node (node (lf 95668787273890) (lf 3506485) (lf 95668787273890) (lf 95668787273890)) (node (lf 5570617411) (lf 128658296356966) (lf 5570617411) (lf 5570617411)) (lf 51133398212635) (lf 62129856929895)))) (node (node (node (node (lf 145140366901257) (lf 132507192090799) (lf 145140366901257) (lf 145140366901257)) (node (lf 101716168335525) (lf 3178821) (lf 101716168335525) (lf 101716168335525)) (lf 11953940565911115702338) (lf 68725718605909)) (node (node (lf 47830433718291) (lf 7852564533) (lf 47830433718291) (lf 47830433718291)) (node (lf 11879702699) (lf 3539301) (lf 11879702699) (lf 11879702699)) (lf 8560262142083443769540) (lf 8265145767599913156766)) (node (node (lf 4093878293) (lf 70927023743041) (lf 4093878293) (lf 4093878293)) (node (lf 31339638497305) (lf 102265856147496) (lf 31339638497305) (lf 31339638497305)) (lf 16040845519) (lf 128108474179749)) (node (node (lf 2886000675) (lf 3424537) (lf 2886000675) (lf 2886000675)) (node (lf 69823350956079) (lf 117661166649416) (lf 69823350956079) (lf 69823350956079)) (lf 119311441649815) (lf 61030076801099))) (node (node (node (lf 647215) (lf 9372022478413690945710) (lf 647215) (lf 647215)) (node (lf 58826892337187) (lf 3244363) (lf 58826892337187) (lf 58826892337187)) (lf 47833655337027) (lf 139103053766869)) (node (node (lf 48930482233365) (lf 2072811) (lf 48930482233365) (lf 48930482233365)) (node (lf 62126769446959) (lf 3408241) (lf 62126769446959) (lf 62126769446959)) (lf 120410282221763) (lf 106390194929471084095537184)) (node (node (lf 2214846487) (lf 141304224686273) (lf 2214846487) (lf 2214846487)) (node (lf 33539064422427) (lf 109963242962996) (lf 33539064422427) (lf 33539064422427)) (lf 132506252353743) (lf 108203214782563847118569510)) (node (node (lf 55528894341157) (lf 3178789) (lf 55528894341157) (lf 55528894341157)) (node (lf 96718788228421268288241712) (lf 138552693194836) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 48933972287513) (lf 68726792478797))) (node (node (node (lf 10134659219) (lf 111225898279994892218925104) (lf 10134659219) (lf 10134659219)) (node (lf 1417261) (lf 3359063) (lf 1417261) (lf 1417261)) (lf 127008023044291) (lf 53332690034775)) (node (node (lf 119307280490633) (lf 14020102025498287898684) (lf 119307280490633) (lf 119307280490633)) (node (lf 864788446912544936) (lf 3375485) (lf 864788446912544936) (lf 864788446912544936)) (lf 100344827939109294114947140) (lf 141302345474209)) (node (node (lf 14966579355) (lf 3449251) (lf 14966579355) (lf 14966579355)) (node (lf 68723570860077) (lf 1785946) (lf 68723570860077) (lf 68723570860077)) (lf 6107586579) (lf 57731273269289)) (node (node (lf 1026919682362613922) (lf 3244331) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 106115288670369) (lf 139652607492186) (lf 106115288670369) (lf 106115288670369)) (lf 123709622493337) (lf 139104396091621))) (node (node (node (lf 10182981059645553156114) (lf 9445818463007429755056) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 15906250925) (lf 3342687) (lf 15906250925) (lf 15906250925)) (lf 99135754527527676485877828) (lf 105784551419033653416149022)) (node (node (lf 102815008792731) (lf 14093889002893308969022) (lf 102815008792731) (lf 102815008792731)) (node (lf 93091568025198314593337364) (lf 1245208) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 5302214727) (lf 7181459523)) (node (node (lf 123705863954589) (lf 3244303) (lf 123705863954589) (lf 123705863954589)) (node (lf 106115557138589) (lf 128655343566906) (lf 106115557138589) (lf 106115557138589)) (lf 121510330671253) (lf 128108608430249)) (node (node (lf 26940786663461) (lf 3440955) (lf 26940786663461) (lf 26940786663461)) (node (lf 13356277955) (lf 131957099724906) (lf 13356277955) (lf 13356277955)) (lf 12765570287955625001034) (lf 69826572574823)))) (node (node (node (node (lf 13423018121) (lf 140203907735759) (lf 13423018121) (lf 13423018121)) (node (lf 128104984289445) (lf 3162439) (lf 128104984289445) (lf 128104984289445)) (lf 125907840311491) (lf 53332555767885)) (node (node (lf 1252047977422446610) (lf 7986798679) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 11745452199) (lf 3457383) (lf 11745452199) (lf 11745452199)) (lf 8560262142083443753096) (lf 9371950412022486253726)) (node (node (lf 10805813403) (lf 70926889394241) (lf 10805813403) (lf 10805813403)) (node (lf 12953526453) (lf 117659019165736) (lf 12953526453) (lf 12953526453)) (lf 62127843434569) (lf 127558718357668)) (node (node (lf 11208532131) (lf 3162395) (lf 11208532131) (lf 11208532131)) (node (lf 11732417495893935505438) (lf 126457259802696) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 118761685827734) (lf 13355929156955920744490))) (node (node (node (lf 1695919) (lf 62129856946257) (lf 1695919) (lf 1695919)) (node (lf 58827831861283) (lf 3457357) (lf 58827831861283) (lf 58827831861283)) (lf 56630687899719) (lf 123709890928797)) (node (node (lf 84628054252200188107210772) (lf 2089179) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 62126769446953) (lf 3506545) (lf 62126769446953) (lf 62126769446953)) (lf 1053955576194228418) (lf 141302345490653)) (node (node (lf 4228112411) (lf 17248821441) (lf 4228112411) (lf 4228112411)) (node (lf 11584834534455804051482) (lf 123157382692916) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 1008921229322191048) (lf 131407143297191)) (node (node (lf 95119098552483) (lf 3162407) (lf 95119098552483) (lf 95119098552483)) (node (lf 96718788228420168508112928) (lf 125358687682646) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (lf 12691792317210438467608) (lf 62129722662957))) (node (node (node (lf 1220629) (lf 141303419363537) (lf 1220629) (lf 1220629)) (node (lf 3288703013) (lf 3490135) (lf 3288703013) (lf 3288703013)) (lf 1035945575865442498) (lf 53332690001999)) (node (node (lf 7969714099905612644488) (lf 17249050845) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1080969475564863656) (lf 3473789) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 14027432133) (lf 8302034753247350751392)) (node (node (lf 8191210140627843104918) (lf 3383707) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 68723839311917) (lf 1917034) (lf 68723839311917) (lf 68723839311917)) (lf 51132995624981) (lf 62129453998121)) (node (node (lf 25841275035683) (lf 3522861) (lf 25841275035683) (lf 25841275035683)) (node (lf 9445602264933595545760) (lf 131956428636256) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 123709622395033) (lf 139104396091565))) (node (node (node (lf 117108525670547) (lf 958515) (lf 117108525670547) (lf 117108525670547)) (node (lf 8707709976289488486564) (lf 3473761) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 99135754527527676485861384) (lf 140202833862875)) (node (node (lf 102815008776339) (lf 14093884494345342271550) (lf 102815008776339) (lf 102815008776339)) (node (lf 103916265447589) (lf 116558433779736) (lf 103916265447589) (lf 103916265447589)) (lf 7449731143) (lf 59930162520133)) (node (node (lf 123705863938201) (lf 3178773) (lf 123705863938201) (lf 123705863938201)) (node (lf 139100905971885) (lf 109964048269376) (lf 139100905971885) (lf 139100905971885)) (lf 120960574849172) (lf 15638241481)) (node (node (lf 26940786647049) (lf 3309885) (lf 26940786647049) (lf 26940786647049)) (node (lf 1613893) (lf 139654083887216) (lf 1613893) (lf 1613893)) (lf 12765570287405265141786) (lf 69826572574767))))) (node (node (node (node (node (lf 1335443) (lf 69826438324271) (lf 1335443) (lf 1335443)) (node (lf 57728186064937) (lf 3408193) (lf 57728186064937) (lf 57728186064937)) (lf 55531042021443) (lf 999920078253801626)) (node (node (lf 117110136348821) (lf 811059) (lf 117110136348821) (lf 117110136348821)) (node (lf 7449485359) (lf 3195235) (lf 7449485359) (lf 7449485359)) (lf 119311039013063) (lf 140202833862863)) (node (node (lf 2214830107) (lf 17114718431) (lf 2214830107) (lf 2214830107)) (node (lf 103366442524820) (lf 126454038577176) (lf 103366442524820) (lf 103366442524820)) (lf 14966989007) (lf 107598678076773038304280612)) (node (node (lf 1008911880453079196) (lf 3326229) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 9298023808194401632412) (lf 125357211287616) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 52232641372183) (lf 8855486620552901755048))) (node (node (node (lf 147339658756124) (lf 140203773485231) (lf 147339658756124) (lf 147339658756124)) (node (lf 8560081976655523119240) (lf 3408201) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 125908377247941) (lf 68725718556749)) (node (node (lf 86871620378770) (lf 17181769944) (lf 86871620378770) (lf 86871620378770)) (node (lf 16040583343) (lf 3391851) (lf 16040583343) (lf 16040583343)) (lf 58829979623499) (lf 53332690018385)) (node (node (lf 14832378013) (lf 17249067201) (lf 14832378013) (lf 14832378013)) (node (lf 12953526425) (lf 128654135607336) (lf 12953526425) (lf 12953526425)) (lf 62128917192777) (lf 61029942616135)) (node (node (lf 29139809902627) (lf 3522847) (lf 29139809902627) (lf 29139809902627)) (node (lf 1144019871287689390) (lf 117661971955796) (lf 1144019871287689390) (lf 1144019871287689390)) (lf 48934106603593) (lf 62129722712165))) (node (node (node (lf 3422724115) (lf 62129722695761) (lf 3422724115) (lf 3422724115)) (node (lf 129204227498147) (lf 3342673) (lf 129204227498147) (lf 129204227498147)) (lf 12027736550504854511682) (lf 9298167940976811344076)) (node (node (lf 84122774184073) (lf 1144052859522465978) (lf 84122774184073) (lf 84122774184073)) (node (lf 106114751783085) (lf 3473779) (lf 106114751783085) (lf 106114751783085)) (lf 7315497035) (lf 141302345490641)) (node (node (lf 86441664369572614550798358) (lf 3195139) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 35738222026805) (lf 138550545711156) (lf 35738222026805) (lf 35738222026805)) (lf 6107603027) (lf 130857387475110)) (node (node (lf 125906229436579) (lf 3408169) (lf 125906229436579) (lf 125906229436579)) (node (lf 106115691389089) (lf 139652339056726) (lf 106115691389089) (lf 106115691389089)) (lf 123709622509769) (lf 110016382146554406048989228))) (node (node (node (lf 46732801122323) (lf 141303419314385) (lf 46732801122323) (lf 46732801122323)) (node (lf 90673421238059478307651620) (lf 3391835) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 48933703852103) (lf 52232909938767)) (node (node (lf 50029725442067) (lf 141304224653501) (lf 50029725442067) (lf 50029725442067)) (node (lf 3959840787) (lf 3408255) (lf 3959840787) (lf 3959840787)) (lf 15906611405) (lf 6913040483)) (node (node (lf 35736342732825) (lf 3195149) (lf 35736342732825) (lf 35736342732825)) (node (lf 95509714830349899516968988) (lf 109963645616186) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 102762974726248130400632852) (lf 128108608659657)) (node (node (lf 127004935774371) (lf 3391797) (lf 127004935774371) (lf 127004935774371)) (node (lf 5033730115) (lf 131956697071716) (lf 5033730115) (lf 5033730115)) (lf 52233044189259) (lf 9298240007368015970476)))) (node (node (node (node (lf 1122313) (lf 132507192090855) (lf 1122313) (lf 1122313)) (node (lf 89464347826477860678582280) (lf 3522881) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 55531042086981) (lf 68725987057755)) (node (node (lf 954862087519273109) (lf 8389566549) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 4228243495) (lf 3424613) (lf 4228243495) (lf 4228243495)) (lf 128107132035269) (lf 140202699579599)) (node (node (lf 2214830101) (lf 70927023841377) (lf 2214830101) (lf 2214830101)) (node (lf 1515577) (lf 139648178307096) (lf 1515577) (lf 1515577)) (lf 16040714443) (lf 107598678076773038304034852)) (node (node (lf 2617548835) (lf 3277079) (lf 2617548835) (lf 2617548835)) (node (lf 35738356244527) (lf 138551351017536) (lf 35738356244527) (lf 35738356244527)) (lf 103367511432038939215052822) (lf 59930565173323))) (node (node (node (lf 13691617436) (lf 9372026984762366017710) (lf 13691617436) (lf 13691617436)) (node (lf 1400875) (lf 3539273) (lf 1400875) (lf 1400875)) (lf 1026937276964839618) (lf 123709890977997)) (node (node (lf 18143619768341) (lf 140753059381432) (lf 18143619768341) (lf 18143619768341)) (node (lf 62125695688749) (lf 3285391) (lf 62125695688749) (lf 62125695688749)) (lf 12175256455500821782594) (lf 53332555735073)) (node (node (lf 8117414157133615939732) (lf 17249050849) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 34638710399019) (lf 1474612) (lf 34638710399019) (lf 34638710399019)) (lf 123709085573325) (lf 108203214782563847118798918)) (node (node (lf 29140078370853) (lf 3326241) (lf 29140078370853) (lf 29140078370853)) (node (lf 1581121) (lf 126458065109076) (lf 1581121) (lf 1581121)) (lf 48934106505241) (lf 68726792478821))) (node (node (node (lf 5570224147) (lf 111225898279995991999184944) (lf 5570224147) (lf 5570224147)) (node (lf 1053937981860438178) (lf 3473749) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 127007486189767) (lf 9298154428528259072156)) (node (node (lf 101715631349909) (lf 14020102025498824900700) (lf 101715631349909) (lf 101715631349909)) (node (lf 132503030833321) (lf 3449251) (lf 132503030833321) (lf 132503030833321)) (lf 6241755205) (lf 141302345474265)) (node (node (lf 14966595743) (lf 3326211) (lf 14966595743) (lf 14966595743)) (node (lf 33539064504365) (lf 1638472) (lf 33539064504365) (lf 33539064504365)) (lf 5839151171) (lf 57731273498665)) (node (node (lf 125906229502117) (lf 3522857) (lf 125906229502117) (lf 125906229502117)) (node (lf 106115557171361) (lf 128657491050586) (lf 106115557171361) (lf 106115557171361)) (lf 14564384921) (lf 139104127639781))) (node (node (node (lf 46732801187861) (lf 8892402629997261095088) (lf 46732801187861) (lf 46732801187861)) (node (lf 15906218155) (lf 3342685) (lf 15906218155) (lf 15906218155)) (lf 44535120437257) (lf 69825364451359)) (node (node (lf 10404224882845128286226) (lf 70927023726687) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 29140480991253) (lf 3539327) (lf 29140480991253) (lf 29140480991253)) (lf 5436465223) (lf 7181492323)) (node (node (lf 10625612834976808796184) (lf 3326221) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 103916399665325) (lf 123157785346106) (lf 103916399665325) (lf 103916399665325)) (lf 121510599237829) (lf 132506789404841)) (node (node (lf 126455112851618) (lf 3522869) (lf 126455112851618) (lf 126455112851618)) (node (lf 6644359235) (lf 131956831289446) (lf 6644359235) (lf 6644359235)) (lf 52232909905995) (lf 69826572574827)))) (node (node (node (node (lf 145140367032329) (lf 140203907735783) (lf 145140367032329) (lf 145140367032329)) (node (lf 101716705222823) (lf 3195205) (lf 101716705222823) (lf 101716705222823)) (lf 117111478853827) (lf 51133398294557)) (node (node (lf 47830836387863) (lf 7852433461) (lf 47830836387863) (lf 47830836387863)) (node (lf 11879702695) (lf 3359079) (lf 11879702695) (lf 11879702695)) (lf 8560226109437932765320) (lf 9371954918371161194654)) (node (node (lf 6241361941) (lf 70927023611969) (lf 6241361941) (lf 6241361941)) (node (lf 35737953443865) (lf 105564391079976) (lf 35737953443865) (lf 35737953443865)) (lf 8781650092566125297862) (lf 130307497435301)) (node (node (lf 3422871587) (lf 3473689) (lf 3422871587) (lf 3422871587)) (node (lf 69823350956063) (lf 119860189937736) (lf 69823350956063) (lf 69823350956063)) (lf 122609976533143) (lf 61030076801067))) (node (node (node (lf 148439304618014) (lf 1974385) (lf 148439304618014) (lf 148439304618014)) (node (lf 58827831877675) (lf 3260747) (lf 58827831877675) (lf 58827831877675)) (lf 56629748359235) (lf 121510733455517)) (node (node (lf 48929945329673) (lf 2072795) (lf 48929945329673) (lf 48929945329673)) (node (lf 35737416605737) (lf 3441009) (lf 35737416605737) (lf 35737416605737)) (lf 129207314784459) (lf 106390194929471084095471648)) (node (node (lf 4228128799) (lf 141304224555201) (lf 4228128799) (lf 4228128799)) (node (lf 34638576115755) (lf 116560312827956) (lf 34638576115755) (lf 34638576115755)) (lf 123709085556937) (lf 131407277777095)) (node (node (lf 10773132750418941878306) (lf 3195173) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 96718788228421268288241696) (lf 139652204838996) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 53332287234073) (lf 68726792478765))) (node (node (node (lf 10403094675) (lf 141303419363565) (lf 10403094675) (lf 10403094675)) (node (lf 3288703019) (lf 3408215) (lf 3288703019) (lf 3288703019)) (lf 127008023109831) (lf 53332690034767)) (node (node (lf 119309428007061) (lf 14020088509751603462204) (lf 119309428007061) (lf 119309428007061)) (node (lf 1080961229026328744) (lf 3391869) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 14027432139) (lf 141302345441489)) (node (node (lf 12819095703) (lf 3482023) (lf 12819095703) (lf 12819095703)) (node (lf 68723570860061) (lf 1835104) (lf 68723570860061) (lf 68723570860061)) (lf 1744981) (lf 62129454227529)) (node (node (lf 1026919682631049378) (lf 3260715) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 141300197695649) (lf 125359358771296) (lf 141300197695649) (lf 141300197695649)) (lf 14564368585) (lf 132507057823949))) (node (node (node (lf 99516071190675) (lf 974965) (lf 99516071190675) (lf 99516071190675)) (node (lf 12684992677) (lf 3375457) (lf 12684992677) (lf 12684992677)) (lf 99135754491495030974873608) (lf 105785658223678075989245982)) (node (node (lf 120407194837147) (lf 14093889002893308837950) (lf 120407194837147) (lf 120407194837147)) (node (lf 93091568007182266614972436) (lf 102264782405656) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 6375989323) (lf 7181459491)) (node (node (lf 123705863954585) (lf 3260687) (lf 123705863954585) (lf 123705863954585)) (node (lf 139101174472885) (lf 131953878499386) (lf 139101174472885) (lf 139101174472885)) (lf 120960776315076) (lf 16175145189)) (node (node (lf 31338833174565) (lf 3506491) (lf 31338833174565) (lf 31338833174565)) (node (lf 13624713411) (lf 138554169589866) (lf 13624713411) (lf 13624713411)) (lf 12765570287955625000986) (lf 62129856897103)))) (node (node (node (node (lf 13423149193) (lf 140203907735727) (lf 13423149193) (lf 13423149193)) (node (lf 101716168319113) (lf 3211591) (lf 101716168319113) (lf 101716168319113)) (lf 125908377182403) (lf 68725987057749)) (node (node (lf 87421443301523) (lf 17248887001) (lf 87421443301523) (lf 87421443301523)) (node (lf 12819226795) (lf 3506535) (lf 12819226795) (lf 12819226795)) (lf 1663051) (lf 1843297)) (node (node (lf 10537361557) (lf 70926084087873) (lf 10537361557) (lf 10537361557)) (node (lf 101716973658265) (lf 119858042454056) (lf 101716973658265) (lf 101716973658265)) (lf 62128917192783) (lf 129757741613220)) (node (node (lf 11476967587) (lf 3195163) (lf 11476967587) (lf 11476967587)) (node (lf 106115691405487) (lf 128656283091016) (lf 106115691405487) (lf 106115691405487)) (lf 999917878962077846) (lf 13355938164155175485482))) (node (node (node (lf 13825851550) (lf 62129856946225) (lf 13825851550) (lf 13825851550)) (node (lf 10994520702001000833058) (lf 3440975) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 56630687883331) (lf 139103322218701)) (node (node (lf 84628054252196339615170568) (lf 2089147) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 11215908654132681343016) (lf 3539313) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 1053962173398212802) (lf 123710025212065)) (node (node (lf 6375596059) (lf 141303419248833) (lf 6375596059) (lf 6375596059)) (node (lf 11584825526706189451290) (lf 125356405981236) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 1080978823360118984) (lf 130857454854342)) (node (node (lf 99517145063587) (lf 3211559) (lf 99517145063587) (lf 99517145063587)) (node (lf 106115691421881) (lf 126458199326806) (lf 106115691421881) (lf 106115691421881)) (lf 123709622509781) (lf 68727060930637))) (node (node (node (lf 29138736029715) (lf 141303419363505) (lf 29138736029715) (lf 29138736029715)) (node (lf 4094042157) (lf 3539287) (lf 4094042157) (lf 4094042157)) (lf 1646665) (lf 69825498701911)) (node (node (lf 7969822186296669536392) (lf 17249050813) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 3959857203) (lf 3506557) (lf 3959857203) (lf 3959857203)) (lf 14832771277) (lf 9445746397716005191840)) (node (node (lf 1318945) (lf 3178761) (lf 1318945) (lf 1318945)) (node (lf 68723839311901) (lf 1966192) (lf 68723839311901) (lf 68723839311901)) (lf 46734814781461) (lf 13282160193960349040712)) (node (node (lf 56627600613411) (lf 3178801) (lf 56627600613411) (lf 56627600613411)) (node (lf 9445602264933595480224) (lf 138553498501216) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 15101272217) (lf 139104127590605))) (node (node (node (lf 117110136283283) (lf 974947) (lf 117110136283283) (lf 117110136283283)) (node (lf 1433647) (lf 3490145) (lf 1433647) (lf 1433647)) (lf 114912455614661) (lf 123710025195679)) (node (node (lf 120407194820755) (lf 17249067247) (lf 120407194820755) (lf 120407194820755)) (node (lf 103916265447573) (lf 117657945423896) (lf 103916265447573) (lf 103916265447573)) (lf 7449862223) (lf 59930162520101)) (node (node (lf 123708011454621) (lf 3195157) (lf 123708011454621) (lf 123708011454621)) (node (lf 139100905971869) (lf 116561118134336) (lf 139100905971869) (lf 139100905971869)) (lf 990910679573102740) (lf 15638241449)) (node (node (lf 57727649128485) (lf 3162431) (lf 57727649128485) (lf 57727649128485)) (node (lf 46734143692867) (lf 139654889193596) (lf 46734143692867) (lf 46734143692867)) (lf 14967087323) (lf 69826438324327))))))
set_option maxRecDepth 524288 in
private def p1672699 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x2ba454dcacf1535373644981b305e6321c63049599b4a256455e4a55886629526e5ca5715b22b0a618c89d0a8a10f420685891862158a6e4cd271b65371e15e820e9b8b225c6c84dc3815e0eda6e0c2bd109d36fe20685629b7b24644674dbb8a8a158a6dcc7ef11e5346637487a70fde244c68c87069b6f34343834db5864222a26d9c5450acd36c60b186b899570e4c6554a0f95de0edc4adc95b141d36be21e8dad8ffe1cba6d5c65f11e536a6293891910a930166028a8e9b4f149c4264da5923e149c42a4da38ffe1cc26d0c40b0e09367e200843508f136762a789429b3718241fe857c9b331ebc4684d978c4236562a4854b183930be37487b1081e1c12612c76b125a22a24a3cad3128d25264a48407185d30666128036937b009c60c89bc982b10f4293884d15662b9444e8c148f3f1e7c3cd84c7095d364e03482f4999301b4664496592ca009a6c8c5451b1f01b42b34d8d881a1c124a2cc950e09250e4a289429b1710f42c44d8980da0bd26c3c40d15631c145488562901b00dc406897914e62ac26c2c237047a17dc2fa80e901da12b42538c1c9b0721fc43b81b31afa360664387069aff24541c988f89afb220c43b806d03660c5417b4a3195a228c21c2c3f709b210ba1c1c38500520e0a64fc2f705f20c3c1a283e286f70dec64f4d7b89c2137438c4d79903607ac3a04d7782fe190436f4d4188ae35026bac0f70c0d35ce27184289ae3002c22a8d6f8e7e35b63a1881b03d935ae5eb85c9177935a66b38b990b922e526b3c5cb0bb62eea6b2c4e3085d35466a88d6316321d645cd4d638eba1d5c5914d61903621ca6afcbbd0e962efa6aecba50eb62faa6a8cd5117cd356e18a8011018535665e385c3176d355e16f8d559696354e45f8b629aa32e843ad8b289a9f2a945ce875b16492a963a6874f163125764ae8aa515821e642f7888a8bbb17743714d4d86ee0c1a6a5c44f0e7d352640b873e9a5f34bc4f34c479036311a6a3c76d0e81351643a829b10d5350e13c802e94572aec5154d4190321cfa69fc7a50e3134f613b802e9a770c8c4554d39864622a269bca8b0fea257457188fc94ab257452a85889a6b233c699cc8515a934c63fa8cda9a5f2b644e34d2d8cbe33ec695cc750b1134a65678a589a4f30c42c44d2595ca2952691c2770611348615e82109a3f318c5454a01806e0e744bb8aaf1401347621e872e99c7262456889a892f713c4671436986d20c124a8c03712a225ea68dc3530679346668688f29a2f2a5c5728a249a2b336423e4ceb99d61592525ca4b15b229e2689c3f508b5344644c880911e5343e3eb802e939f256c4e749c9959e2722686cc851515342e68188d29a1332546304d078cc623ea682c4250e31335e3ed8cd69a0730144f44d01980a293267fc7f519fb1b9c397470f8dce1cca384c70910f21c3a67dc65f113623da67cca8d138d33de289887299eb114439f4cf391e633c66428a7699df337c4c94ced854600fa675ca4d0d76255453d4c2b98562b8a674c76b114d339e66f8a0699cb1ae4671c4f311e5338618e88aa99bf2b644f34cdd8cf2166a66dcc8511e933665138a8d95b22a3266bc7dd005d2666540899899ab1e044534cd3884a1c724cecad1133933463c28c888adb23dc27f88f48acb159443d856c999f00dc0788973133f2b4c4cf4ccd8b1213f447949cb8ff623ca4abc9cb076a255c5054ccb884e00ba664c5450ad1331e1a688d2998b255c4e54cc3911627945728ac099831f840174cbf8ee632f619288a895af2b6456b4cbb92a62b5c4694cb98b9232de49e88a6996b32144f24cb38b8622b2658c5c3115530de61b8ae2995f0c744544cad8b96229a655c65911ed32a62df8ca78d06166a652c68d0b41328e3f5874099430d1c19d49ef92b627ba64fc379005d32762b48c9b92b2294264cc9311155325e49788aa992b15a4548ca911576293a649c2f719232944647ca8113d9323656c8a4a991732145124c89864222b2643cc3313d532165728ae29907183c46949c18ba6229a17dcacd13810bc6178887d05f5320619d89f192ba27c263fc45118d531f651689cc98f71d944534a2d92b228b263cc5d7114d31de2c488fd18eb29645678ae898e70c74638c93b115131be4ba8a21959a2882636c89d0a9a199c220858898d717042ce4c699272229a633c9a313af2abc4eb4c6585be0d4c1794c6395ca2a5a630c893081a1c2a62fc6e70e0d31764928c5b8bbe22aa62cc373005d315e2a3888a98ab170c2cd4c53850208fa628ca3115a22852627c71d0e3613943ec802e989b1c7438d84e5085130f62898c3c98971ba43d3879a9893079c3b98742988f206401f4c458dd21ebc3cc4c438dd21ebc61d879918832b5461fcae5154930f6153803e987722441ad891111a130e63f68bd8986f2b944e24c35960601b459e4a9d95762a72604cc09000930ce4ab8a90986330ac52a4c2f928e0012616c9531496159a615c95d149130a638f87190efe074260dc005036a306a613c4db005d30964b98c23804e30864a489669287250c0024c1f80de30760028c1b804e250c60ccad112c9305e5688942982b2a5c3974c138f7230461ad88d0981f11442cc4c0d881a2e62605c89d0e5d12e625c83fa981300dc4a38ad312e5301e4b98036980b255456d4c03837e0c22600c0850af5) (ReplayFast.packedGroup 6 0x253251bcaaf146d269656689a492972b344a549b9959a26e24c6cacd13192606566898092c72b344b146f995a61be2519cad31465274e56989d2936f2b4c4db497f95a625fa4d3cad1134d27fe56889fe93a32b444e8498995a226224edcacf13b525be567896e94832b6456143f395b20fca51fcad914cd27ce56c89f293672b944d94a1195ca2992133ca1104cd051e508814693f328444fc499b9422266a08dca81023528f65408a6a94272a0452e45019576140226acabb09a925de55d897683372aec0cd488b9596222a4eecac91115276e562888a93672b0444549b1958e222a37cca870df1269e54286f8934b2a2437c4501948214024bcca3f0a01135651e84d487e7284c1f9426793ba099a4bbc9db04cd066e4d9819a92df26c40cd4147934e051a08dc9a5023500de4bc803692d725dc01b402792de009a4b4c969004d253e4b58026800b253c002494d929a00124a5c94b00093c46273802e9c7b1d2c71e4c578dd2315a6ffc89b1bfd37363ad8dcc9c8b1ee47224e61912a398272ac8931ca9347e3738d1e9b0f1d346c34e338ea238ca618c8931861304e4468c129dcf22447734eed91223bb2749c9191d253c3e44d8daa99ff226467f4d99911a3662764c3291d913ab63a58eac9e1b1dfc65e4e09912238226f2c74f1bc935de49b8d76985f224c6174c6591223192785c77d1bb50da618e836898a7095c6294e5f89b2397a745ce8d1d153c263bf88ac9e0f09a416c4f0582da0c4c1db438b805a0e2a781c01d045608b40ce81f09e03115c3a34eff95c623d277ec5150a0e21ca77dc86d0a1221d277cc46110992aa655d8aa89def00640714ef583b610cc3a14eeb85e627a656789e8954f2b645534973823a0f724b3ceed100a00dc4b98ad312ce3bac3db87b5004d3bce02f80bc9de31f2c3e6802e92e325c401b49e7887a279a777c47b08fa0f9420a4eed8c4a0d8c4694eeb91a2233c1b183610c46009a774c66511ed3b9e034836305e93b9608b82f492db009c539896c9dc719a42a685889dc322143824edf8f52234276ec60f17513b6e36c88749db321b427088729bff24342938dff1b553b5e155822c95732ae455d8a7c9dab053c1f04ed395ae295a768cdb91d9f34cc7074947928e0012766c2bf1843009c61089e094332b3450c4ecb80ba0bd250bcad3142d29665678a590b153b263c285e1115d3b1e02b811f01193b163f58ec388661cfa760cae3109d3afe30788ce9d7b001c02c83431186093a75dc7ff11e53ae63d48bb09d6f052408e81849bfb1dfc4544a979bfa2a5a75ac54d17513ace42788d11d632b5c55a4d0f88461c623f2c7d91a1d1f8e3f1802d0fc928765688a1c9d5f1c1c38486eb08213ab637388990fea1cc26dbcdb71b713aae3ac8dc09d5323d4753c39316993a965a9889b16c53a8e5f9889b177d0ea60ab815b18a90e9e1d48039074d3a8656d8a7b0c4a234c08886b49d3f19cc47b4e9d9c6e23d274dc4590a0a144c4374e998686230c150824e8c831914321802e8c7f18fc320802e843f088410f849c9d2f197435c84ef0b110e06015802d07013a5649188a69d27149c3f687510f522132748c5a51b753a3e18483050252022a746c8bd118a2dea745cbd5117e2db2744cb75069a2e2a743c4e10a793a1648e8e249b0f1b9c6c34e838f0636d2558c5470b622ac2561cac311153a063bb8b589cff22a473ec321165d39ee66c84789cf310345a74e778d221a3c01f4e7596d22d9c5b78b6d1ce716c4738c5471b7d39be2e58cd49cdb04840174e6b85be2d2a734c897112a2eb2733c3111699315e2068c570e0a30cc5634e65874200fa730c1b31cc23792731c6e70dd22fb267cccf9041925c656889709cc3321c1794e5f87ee12f268fc72f1a3e1c126e5c88b1b96162272ec89516b1396e2e185789cb300dc04d8977155e263a72bc2df05e539562b18a910e1538c644e8e309ca72b6c46b4e518f5e233a727c2bd10a939363a587049c97223c3dc840d1c93233c723cd010ac529365678a4c8b0f161c23d4e45911a24643ab88cf180a1c1a547cacf151d265656789949c6f38dc5754e43924e22aa720c93b19d138fe49d8ce09c7b1ee467f8e03119d28a65678a289c7717046074e3980fe0c1a71bca9d0e5d38d60048455014e1682719c6e70f723632718c5890e5e38be54e8a5a9c5b387c5054dd18b563742715cdcf11e538a63f588f49c4f1d943a04e2586b622444694e2395d638864298e1f95762ae2647c1cd0ed21c72528ca51191e0bd270ec39311e9386e3d38e149c331fd421e8e179a5623ca70ac6e90e0d25d64ba80369c271d8c38c4e1199e21ad253fca8114fd383e3d488ce988331043cd4e0d9c0e1ad2705c7a50e3538261a988d29c0f349453b4c17800a305c4d44e058fea23ca701cc6315a9380657089ef05e537fe4268ae395c637f65728ab29bf702140714df99a66234a6fbcd3311e537d635a8df391a637c656b8a789bdf1fb44f3c6ef0e5d255607285f692a729e453d895312aa279c51482f708fa379e02e8de692b3256453f4ded886637ae05f80910b3937a603f830a9bcf0ff42bd4de5912a06cc62f4de38b9e34ea6f0c1f5109d377e6318a4898df31bc01b4ddd88a21dc42e5849a9bb7172c4564dd98b66375e0b686b49bab01b417b4dd38b62374629386b29b9f)) (q (ReplayFast.packedGroup 6 0x183430881b30a9a1bac3768f8717fe33ec65a8ae9171e3e5c4f48d29161a162c18a80951e9a395a7cdc8b517153e664a3898b01353e5e2ec8f6a9f2b22d45844f8f83660b7c2a685571f1e26cc4ee8a411b9629dc4f28a13147a2b9c565858b1f162d8a7c9c98112d13e2e0a0839911e613f44b58971130626b47c885f70d6a03a47c54f9185be18443068965069e0be472b8043062a01ca7c7cf8716c13e2e198816f062a395a7c3c6e91edb22d45ae4e758ee2229a671cf6d071a39d45a58ce316a62d5c7bfc65516a93de653f85891ee728743594ce399c63dcc4598bb499c7338c4598be89ebf104c0028a1a943b0fbc27785670ac6019c23084c91439338e5a88b5316aa2d5c5978ce3162539d67af8e749ee30b7c5204e759e7e2dbc5b48b7b16e22cc45b68b6b0c16169447b8f870a8e2ba46468a3f1a5239d47488db30bee17d422f840700de019c7c54f5f9e7e3d7c5db8bad17522e9c59b8bb511ee153416f8ae913b61ba47b0c8b517613d7e79f8f61177a2f1c58e8bb916722eec47b81b3196a151c3058ae717023d7c2d185b315fe3dae19388aa9ec32d542a28f6117ae2cfc5f5860b0b4a0b7c47b8ae915ce2bb45268d2913b628fc53f85631b6616241f785f50d66131423080671ef13d867b885451ec22d245888b3d11ee182c5748ae715da29346948a3f14fe158c6d985890b1617d435a840d081e101c08780431efd3d867b088f717c2338c5964f6185be15145748ae7149a34a44ed8a3f0b123dac30585f509ea3d827b5cf6b17bd3db67b689090fd622cc45d8bb516f22f4c5ef8b47178a2cac5f48bf70a8e182c32a85a503661ba4671889d17e2205c5fd87590f4e1c1c5458f8d942230fc6c2879a9edb3cfc7b68b6f16d22dec5b88b3116da2dac3058547113616947c38c8d147e39d42b18db30bee17d422f840700de019c7c58a131a4a2bb453b88f711e61ad409b84f905263d1e7a380ee9f1716242c58f7d027629040778f8985c2252c4d04f8796d22dbc2d2889b16da151c3058a5714f22b9c2c4858b0d661ad447b88f309de04d4149895112d6288c52389a31f1217dc5348a4d1cea158c7c3845f081e1fd42954f89826a012c08380ee9f0f2da45b6854716de182c73a856308be101c2224f6d9d4a3db27c2cbb711362e9a7c1c89b17713e065f5889b177925de3d989769edb3db45974f7f951a13d47be8a4105ca252c7b18a3512d21d3c25887b3155d3df637386ed1ec53db67b68b509ef713d47b184b10eb6102c26387089edb3db45ac4f7989ea28762098a15143a250c37984449eef16242c584f508c21acc53b8c8511ee3dd61cc8e589edb2d545898f6d1ee72d4c7b8c5a516ad3dbe5208ae69edb3cfc5a98ce316ad3dae16f8a410dd23d9645a8bda99c7151c16f860b1eca295c53c85890b161acc35a84ef026a3dac188831519c617dc5348a4d1ec2276a671c13501d203b40b78ce301353dae27781b30a8e3dac37586ed1ec229245298a1113de17dc2fa8e5701d203b42618f4c9ec31bb437586e70ac636cc20680671ec13dae0d9854705be276c4ee888b14d2326c4f785f70bea36cc5658e5701d2130c036834f1ed305bc7b3c94f13593d96305854705be323466f8a3f1482158c6d98acb0bee17d437386eb0dda1ba4206840f00de01b403380eb1ec616246928a770d661ad42768a3782de12c451b89ac9ec713d47b0c445000a288a7afc2df191a29047ae85630dce0c3c2068bbf172a1dc44544f5d85be323466f8a4105ee395c37586ed00de019c1a7894312ca3d6e30e8f59881e158a7abc4b11eab252c51a4f538dce29027a8cb3b0caa2ce27a2c6eb1e893d3e5818f4916013d361a78c1c9e9726a40b74f498a8e182c35986b512f625ac4d6816f020e043c2fb8567149a29a265ac393159632d447b4f47933e301a7a2c6ed18113d0e51984b095970d1c5654f3f9e7e3d045e4866917753d0632c865f17713cfe5f08bc70caa2f5279ecf1f16953cee2bd83f50b393ce6283851109353cde292851f18313cd60438375060d3cce5ae87af16b13cc60a781849e5f0a8415281a29e5b07ac3a34f2b8eda1cfa794cb0b1c9e2bc26d1c6ef1132368a793cbdb0c1e2f3a792c0a70b393c8e5a58f1f1e4322645ad4f1f9d4e23da78bcf171e3b2fe43d78bea9e372d7c6dc8b5c9e331fb43cc4f1797f23c4c5f54f159cc61ebc3824f138dd21c12730ce6117ea1ebc5f34f0f961e2f845968ba50b6e1a5e293801108f51a4e34b803b0d2530e661c8bda9e0f2c4c18b8af49cc31ea43dc8be49c7b16b435a4e3397ae183c5e54d8796b22b945974c579772183c5dd4abb9576315c4674cff8af604ac2bb4c5791a20d4c59e860f16752b4e0038ad298630d4c3dc8ae51a062342609c02b02012b060cf8ac095cb06cc6324ad98e962c92569c07f15a30c24183827703a52aee55d88ce959f175c566c77111592b2e16f8ac9862206cc1794ac78bae2b163be88ac958705b418b83bc958309ac0e84abb96de183c5b64aaf8362317a544c90d1c792a1e4498c56950b1d3c7304a819126361a539c88f1c6529ae2d38c3094cf246c6094a65921e3c3a52ec74b19fd280e14a8f06804f280c0134005940600124d7ca03135d261e5018986806f29cc01b4a3994e628e24c2ca73130925ae557896a929f2abc4a7494d955e) (ReplayFast.packedGroup 6 0x7840ef8c089fcb0d1c17a4fe38a421aca7f0c71d0e3209e40e84fdf9af614f27edc2bd07693c3e2bb88eb084e0dea4a9c211041e063c0f141f98d2607e45b048b1857a2b0a0fcc5c3114e1df43b287770e9222ac0fc86530b3210cc1408be1165a2ff45f98ba5116a149c5fc86ef0fda1cbc54f8c63145a2acc7878853064e0af45c8428196aa19645ab41f9965e2d5c5b181f905be170c455830f114e1df43b287770e9222c45748ae715d62bbc4f48a9b13e6387c4ad88b512a62d743ff8f910dde368c39784330b3216740ac869909d63f6c1c9834705ea395c19d833d076a063c14083b700920fb40998c089fbb15542a980eb18113f6e4558b4f0b6e3f6657a8fad864e2d324a9c7650eee1d247dc8bef164a3f345f685b70fde2c1c4298327057a2e220fcc2df0b8622ac18788a70efa1d943bb87491fb22f845968bfd17e62e942938fad0c121acc45a8a7b14fa2fe454d8e1f0dde1fb4398885303ea07e44a94fad8b86229c3b28bf30eee2ff43a485771f5a109c38889eb11d6387c45a837b17f22e443f682bd10a53f6616f85c3114e1d943bb88b115d22bb44f48a7f1f5a18245ab877d0eee1acc7ebcb4f0a4e2d7a7eacbf50a4e2e7a7e9c9db0bea17dc7c886f1098613b40748fd189623f3e51889649f9b1d943bb8fb90a4e2fba7d6c5c311560c3c4538a1f9cb615dc02e871105ea0d1447548b191e63eb46dc87ff17dd1a4e34988b1143e2d827bcc5a50a8a2ba45768a4d1a523de44ed4fcb9496158a7e3ca7f0d65287e5b18a1f16a53dce3fa8cf31ba5287e79f8f73165e22d479f82df143e168c7e28e751f8e15142d28bdb1f222f627e3cba9175e2ec42a68f90943f2d5450f8b569f630ff40d2871c943f0b7c45a8f3f0a9a287c7c88b5c943f153479f8fcb08be2d6c73a85e1143e295c6468af51f8e2d4250fcb5b0a9a0b7c2c4858b08663ea43a187eb054a23cc57489db07de07b4152818d033a3ec438d89470f9e1f5450f883309d611127e5c32d1f96284c57688a71152178c1938f3c9f9715347e4c58908662d6c7d48743054a3eee0f6800b033a31327b9c7770efa3f147b98b37167a2cec7dd8b45166a151430585891c0e37427e2cfc51756169c5cc4fc58b4a16ac5c94f738efa1d943bb8f7317522e5c5e88bcd0a8a38627bbcc7511e53dce3be87650eee15347b98bdd17b238645cc4f738a9a0b7c3be87770df63ddc7e28f730b113f1652b8a13191a2bb447b88f307261fd47e28bb31f8f01b430585669ee7153421e8b931742182c3fa88f315d22bb452689db14fe3dca7e2ca131a4a2bb453b88f711e60e6c1cc87f51e922eca7bbc54d0eca1ddc5d78fb917de182c6e98a7b14f229346948a3f0ace158c2fb85f500da019c0758f7691631a4c4588b609f8733ec7828fc192b62bba458c8b116c53efe28d8c18916322c45974fbb8eca1df45a0843d1669253621e8e3091632d5c79f894d16a6168c2d585ad11622e5c7d3c77d114d22c616f85570a9a3e9c5a68393068e33ec5748ae715de27a44ed89f312b60cec19e819901d203b47dd8fbf11620c3c1da82f50502095c039898313ae1bbc1204fbf8eee1df45d08b191f7b0af418883b49f4f3e9c7c88fbb914e3ee63b2877d17393e9e7d38f950efa3ede19388b0929b3cfc5a9894d16a93ed617a833d1e0a0edc083804502663eae0788073130226824a6c94d16253e4637787ff14823e2e57388f2929b153416f85571f160e4c188834719f62ba45738aef13d234a44ed89f312b6395c17a85890b160cf478281a700860fbc074894c9f173e2c7b686ef0dea1bdc7d58765114e22a42ec8f910faa1c64213856f11d60dec1954fb38a2611627c8c7890a9a3e442c48a1315da3c6a7c8c7650a9a155c2198fa90e861fac15288f310662ba457684eb13d234a453f858b1f623e445af4fb1812a2bd27d5cf8b0dde2e247d58bef0faa1ddc38c8427114e0dec2b788ea9f571bbc2a685571b721fbc5748ae715d62bb44f48d29147e387c53f85890b1610cc7d98fb1173a175c2128faa9f631bbc37b86f50a9a1d747d84fb38dde1bdc37a854d0e921df45ce8fb18a4e10e44268f910f1e03b42fe4fab91621264193801a9f4f22d45cf4f8b8a9a0b7c2ab8dcb148226cc4ee843314ae29e457389e5147a162c47b88f31f161fac0d28fa91f563e9c7d6cfad0fea3ebe45a8bf49f5b22d45f64fab9b721ffc7d38bee9f531d9439f4fa78faa3e963bb871a9f470af46d24f91800a250c511897d088a3744308860d1f2206bc4b24fa18faa1c627cec41f07f53d36282853c8d271a4c5ac4ce38566214a349c693065a3d346714f8f87360e6460c4f4d9e7e2d4c7a68b54929b01cc4a689829ef71dac4544f4d9e9a2d8459785a30a9a0b7c7ce85ab0b5a3e3c5968f7b14822b9c7d04f8f96c60b7c65a8fa115d2276c3738f8f171239d45be4fa1865a3cf47cfcf9715e93e7616f8be1116a2f6c3748a4115ce23cc6dc87ff17ba33a45ec4f4d9e9a2d5a4bbc1b106920adc11b89769f1f1ba47cb8f949e9b3d345974f8781da30727a6cf4d16253dee37488b5164d3d3616f854d03663e3c7a68f8717fe33ec5748f7b13b53e1e16f854d1f0e3e727bdc6e90dda1bac373854d15d22b9c5478d29147e16242fb85f501da3d547bd4f4d85be15347a68f9d94822b9c47b8b629e9b))) (q (q (ReplayFast.packedGroup 6 0x27a452685e520fe25ac60389a301e201bc17c85670322417a842c06f05f1420e16f901d05ea019c078508185f2159c0d3905ea0ff152c0338566929307d44a48b56a0fb2a744d850758dce3732666c671199934ae3388d2b1a2125265898ea720ea0c544a485a5209f41e457a4949a0ea0c54187861f1c120d4c57a8ad5190a2b7c53f904b15b634a44f48a4d151e0e641cd82df20fa06cc82782f900ce252432f85451eea162a4a4cadb151e25245ca8c070bc2419445789db0e92157a4a4cadb151e2b542e788af0e922524603507da0f2197c2a286b30b1228744d950758c3e382456f8a7f15aa321456d89e9149a0e641cd82df06a6395c80e903305ea069c033806d20ea169483dcaf51d4e41e67ae8b52a0ef1ad447986b302be13cc1ee83e112e209cc4d48389020a05ba83ac4032097198c825440392e2100c60350738dd22d0a838cb450fea2d02837cb430fde2d12836c06b018541ae21984749293157c4a450698eda33d2201c9650806251a833ca33180d252683289b30e160b944a450658dda1bac4a3506397ba1fbc5ed50619926363c82fc5490a96251a82ec04b01391abe4f68999193627ac5158c3300da16cc008840d209e356c357847ca0b73ea422a8c4ca0b306841264f7587363dd2811c3472045415e2f08fa6a0ab15145e3505394a236ca828c40d0ad1413e206875b0ac62214630504d850e0a4410444038a92100c2b1504b92f61aca824cbc11eba2c22823c40d0e1141162e58e74a0871fd45c4504181e2319c120503f970e3d843bb87f5171940f65f387ef17c940ee5c587ef171940e63748bc0a06f10342b25035960a3d745de5033869e06bc72b41ff909a07fc42850318b463ff2817c5e11ce940b6427884d05663cda815c9a11346275c1209027129540a63bb88a8a04f152437a89daa04b387c527502380da3c1467382f4a04315142c5501f868e05941db501d85be0d4403782f4a037053c1ef501985ea042419e5017933e274c120833f008a03c280ac01108f9404e3b1871aa0231eec292884ca01f05bc35b500d83661c220fac1f5201722dc5b04fb595de256c57389f315d227a416f8393068e3ed2804c109199f0a346675007930225d27d5c0451f5540160fc833c83eb07d45974693901e1cfa0fac1f516ad07e64fc8aee83eb2d8c0fc869303ea2c4a649c6210c3a308a2afc8850abe1c2a0facb6103ea3fc4649500387d2104a7b5c7f51d513d3e64382f699272d5447988f707260e641cd82df16a2151c3058c931ffa168c2e78f4f116a29ec53c8b0913b628fc3ca85f49927182c2a382df062a01b46c78a4914a628444f785f706620bd24c2c06d1926363a156c3f115ce28fc5778d850dee129c255878f128e250c4b28c07069e06bc156826683eb2ba416f81f50cb219943318ba9130a2f2c80290031ed540164f48995149a0b7c45388a90b46173c2e5830f16022e5c03682f705ea356c0d381af06a21a946c78565200210244b2500395d22a6c57387490eca1df45e68b970dde36b46d18a41086e152c7f3498585be26120fac1f516a940062a4854b12853e5630e8fe2930b26143748f6b916a2f3a7aec5cf1ed526160d98ae9151e2b9c52089850b962e5c3ad8c60930b27a454788a711561d24187870b0abe0bda0facae9149a3d740fa898516a2151c3058d8f1ffa173c7ca4ffd9fb222aa60bc32715e92616577895b15ce28fc4f98ae913d20b7c1c9834706223c1419e8e5705ea0cec1da80e901da069c0d782b1048227644ea898512da01cc30685470bea276c1f8894a83eb07d460b4ffb9ba62c2a60bcae9149a3fec2d18ae705be3fac5768a7f147e2d442a3860b13b617dc6c786b50dee03a407680eb182e05ba7fdc2df114e22ac5a885470c163e446c78f61064e2c143b28b069ec32e1c3b28b8883eb2bbc4ad8ae7147e27cc5748a9b13d20b7c1c9834706223c1419d83b51cae07fc15e81f51b463d842e78afd0a8e182c6c24f61914e2d643b2877717dd3d765748a4d196a3fec7ae830f062a22ac2d185cf0b962bf457d85470c1636fa7aec1b305be3ff457388852002168c7ae8f60a0031b9c4428ae913d20b7c17b8ae711563d840369001064e2c1c7ae8e750b622bea800c6e7110a2e247ae8e750b622df27ffc5270b6e1aca7fecae71482151c7b04ffb95ce0b7c3748a411ff3151c5a84d8f8b66363a7fbc06d15e107e65ab81f9165d3fd67f58a411fe715544a541f983f217e27f8c65916a93fb61f284468bf33db45b041f996262d8c0fc869316c20b7c2fc86530cb22f2c37481b30b861ec42cc88ab0e9210cc1878fed15322ad46d68bcd1c7633a45cb8bd10f4e346629387ef109917e62fc87490f63170c45345f996b206cc68c8ff115ce23cc3ff85f90b8239d47378bee8bf332d447987ff100a23dc1cc839b03661ba43c48ff313d627946198a110e0e1c2c3d887b30f160ff42e185770c122d542fc80e918313fce7f988f30fd60b7c17b805d0b86396c2bd86450c86190421583f51e7616640ac86990a0e3c6c6748cd710e20b445c44ff196b23fc47f9c30f19613fc60d986e905be170c7f64fef8b6e00440b680c088c7118c23086b29fdb2a3466f870b1bce0bda7f5c6f50aa629027f4c16f0d75066e54e82df0dde29042aa85531fce1cc44018975129608f40d3819a9fcf) (ReplayFast.packedGroup 6 0x40c67048adf14fe2b546429031216f412c35a8f4b92e2043c7a550b58cb2412c3598c071846251c26185530be942ce30786591c1234cc47b50b182de42be4b889a8a15b13e41f88c08827704ec02580f080a7014c5b14d2f828204dc0604cef8dce1d3c3854c81827a4252024c04500920cfc520828b0e49014e0298b5694db0b7c1a98e0911a2134c64089a1021a045c19e82f513d227d24a4c2df06a6382446884d31292268408981171dce33bc06149a18c56253c5364949835e40cc1308d2f0421014e4a481f500a62c4c16f835316a226841878315215223dc5748ae713d234a44f9833d06762b5c2f282df06a6382477688d10c46096c45583ed8b463da44b4894f1302268c1f650a98cbe3da445549a196a2179416f83532032429c56d8ad513d227c464282f5067a23dc022866501e226844c090a100e5429e80c82df06a6382446886090c46320484988f715d22b9c576899513d227cc53f8e5705ea0cf419d81a700ba01142bc85a3184625a44b69095148a26044ec8031006604ec099807304821ea48535093a126406616f83532031429e35c80c1002214aa1f6d09900e603c417c813b034e163c2c583ed129540667768adb15aa27a44f89018a14b3bb46818ee6a143198c33282df06a6424c56d8ad513d227c464282f5067a0cec47a805f199d424e331866505be0d4c70488d10c463204611896d180e2aac84988f515d22b9c4f489f3212a0cf2849c2df06a6201c14687fd06761f1c4fa89e915c9320616f8c8080a7014c5894fe395be29fc35a4f9f8c463f8a551c98b1356301c0b78aa28137163c2c4804f0135014e4a481f500a63e7c5a850918b4622aa83dc7f516bd3e7e18a8f9f1d4d412617c904900e5417660288d0a093010c2a8858a9d5f308c7798c0695471ae474b84ef0aa2026c2c749c38f723aba4b3c96b214e260c00080728ebf06bc17c40b38a361ae2029c0b30b460e641cd85e505be0d4c02989e91cae40cc17a81a700ba1d7c77380b500be2d442bc86091c122b7456a8adf155227c46428a7f094a1adc479897b1e6e301c35287ff202d1d7e1a982df13d20bd402e85a315ea2d442bd8ea71b0e41e421285ab169d014e2d185e513ea2b6c57490a11c1227ac4f286a1198a23cc2f280531a221fec352cb5f19d22d6a059c5e50d4a1d7c1a982df13d20bd402f8ee71cae069c572903313920e641cd896715ba2b5456f8aa913e2321453f84a511e602cc84a8965067e27448548970816723cc1c9839907360b7c1a9862320961ad43598037180e02cc79b85211386278c55190a5202d12961cc839b05be0d4c33188f112ea301c4a58c23202e12943da86f50f31259e1a982df13d20bd402f8ee700ba2b948198e5707320e6c70488d10c4642544b2896d213a25c4555866320920cfc4fc8aef11e6259c3fd87c6a09327a4773862312ca274430481a70e4a276c2a78ce596a2396c5a9475f93d20d4c16f82f50bca339456f8a7f0ebe189408786b50cbe41ea7b4c5c30bb22bfa3afcce515be29fc56a8c8513e227a4819839307320e6c3af8ef38cc6412c4bd86231ed21ae23afc35313d2395c0d38ae505be0bd481989c912d600dc4ba8c07130626b44e189e31546258c611901700e605bc31180490d76276c79b85210dde0b0c00a875e99cb0d4c4f48e57034e0b7c17a903307260e641cd8e091dda2344311909512ca308c4a789d11356260c0b78073009225c44ed86630e4a0cfc4fb89f914fe2bbc67247258f220902352c5e513ea2b6c57490a113da26643928e090c460d4c4688eed0bca1a9447983990736259c395c8c116b9014e1cc839b12d6301c4d180528d4b0e641cd82df0cc6197c352896b180e268c4c78c2304b60cfc078905d1de51c962f290a113d633144f28adb1c12188c1a988d11dda2ba44fa839307320e6c8499049212223cc029ce090c460d4c4688eed07320e6c16f8c2312ce06bc12d87c504c20cfc07880530002000c4d986f90e4a1cac104504987260e641cd86630cbe301c61187b7118241245c550a195b64282855c4250e4142a64028240a14f25ac6038983202e01cc024804513b61e5c19f50a58ffe0b0c3afc75f03c6083a851c9ed133202fa850cae913ea38243118eed07320e6c16f83531cae40cc84a81a7184625b419f8c0713b2198c120896711e5427e2128576a13b395c819909b834e307284cc5510096162a84bc41f0aed425616f903305ea253c02289a301e142465748a7b13564244603509395d229ec4d1899d12d626a4331909192f605bc35c494992922d8a843c1370d6925260fa8949210e2d5a847c2df15b62b544f489db13e20cf419d81990f2e090401081af01e2423603382f8a1170b7c1a990890ada2ba457389e915ae27cc80e90331c120cf43139083133a2592844c2df06a625ac4b889a32112382446886270c522594640d03304b632044f2508985be2b6c56a89e913e2420c19e50878bca0b7c1a9861f1c122b6c56a89e913e2321419e833b11ea23dc67d828d0ca6199433190870b4616c42d99089163a2c644b589a30b32420c228830f164a22bc3fa87811651422656d85e506a642241888af520f22d32844c28d13d20b7c72b903305ea420c0d3855b1346276c4eb87970481421e30f8e0915aa321447b86630cca23d41a982df13e20cec146833d15b6)) (q (ReplayFast.packedGroup 6 0xb7c18a90a5218627a48198f3713ee183c7048df10d651ab64508b5516b2183c7048adb15be27a453f8c651ffe06946698b4e87db014c49d83af055a43f48248ae915ce2bac5768a8f13d234a454d8ad713e6387c53f8b5f182e0d4c46887b90f821ea470486230c123bb42f2855705be270c853833d06760fb42bc805d05f2080c0fb81fb034e420c3fa87350e62214c378851f0a4e1ab44b48a211296426422150838c1215e402e82f9034e22b484190dd10a5420e3fe8241154725b44ec49c386a623443e08e090c12188c77682df07360e644e18f690af23cdc02e82f505f2080c0fd88530ff6420a4e1c39907360d4c16f8aa30af2017417a82f903f63cdc10188530ff61fd44e14aa38b46308c551504991ee0e641cd88f312760ebc5af8db90ff641247b4908315b62b5456f89e913e229fc1cc839b0aae0d4c85d897113a629848838625220a442e01082df021e041c17c9109867e069c120510792e229842ab90b12202441635b86b50a4e16ea880c6090c4615e402e875f184543767e68b58a1070d4c8415049982e24ec5af88f711e61fec3fa91011a5227a454787eb07320e6c4e185a30bb2227c583896b131e1cfc219809a938743fc2ab88ad0e9242ec8248a17004618947768adf14fe37447dc8b9b0366270a824c8ad0e9243fc1cc839b0aae0d4c16f90bb12a225fc51190490b563ee45cd81b30f720be4383888521b941262ab910503664122882c8ad16b2440e3b28b5aa20323cc3fd88f707320e6c1a98adb210738247769082a1ff2b3c5ad50fd8bca014c49d8557055a0d4c16f8315214a43f45748ae713d22b5c4f98c6505ea40cc70490a711a2069c02e805f0c12188c1cd83991cb642544b2833f13a21c941208a410f522f0c2a7909ca1fb014c49d88c11e3543ee2e190f78eca22b2879c5a30b6e22b47dc8b9a93ef0c5463281a720660d4c16f82f507320e6c85290bb1e6e3fc480b86231f8e27da861c39907360b7c18a90a506a62b6c704908391a225c431187c112c941062eb8acf158a410461887f517c541061a982df17de2f9c6888a8521761f0c3e28c229fd70c4c86142ad9626014c7f582ad16c1407e2a285889f5f1dc467a42ad85be24c4496901f1f5e0ab41c9834706220af41da8a09140e28144f489f3190a0bd472b9033067a23dc47a856d0212069c09f86590ffa40ae3f79017180d0ab616f8b7f170619642a3860b20562ba457389db147e437c2fa85f701da03ac1568f9aa057196478f4faf85be2ecc5e88b8d21e619642a3860b07260d1c57389f3147e0cec6c28faea03f17948208ae915ce2bbc4f9895b203e43e45a64acd8bc22b32807cc0712d6324c4d6900ea03f27a416f8bb3171a0e4c1a38311203e0ed417a8e57067a0cec81982b1008a069c8159082a083179416f8b5f1e3e19945a68393068e0c4415e88f5076a1ff43f78a09140e27a44f9903305ea395c19e833b008a04240d39040a19f172c6074feba0163fac5b04ff1862a364c8198c229fd7155c0298931125a433c7f88ae915ce2bbc4f4895b1fd643dc87cc3931f7b0d1c7de50f792622d3287ac6e713b53fae4f982df17a22e341c9834706220edc1da82f51cae0cf419d903302d60ac402281a700e625f44e889431fd609027f8d0f507263fc447b50f580a624c41968b830cb23cf2879cbd119562e32878c39311ed433e0298931219e2bbc4ad90e5169943be0b18c18a1db14142a050cf862a24b44988ea705be23dc47a856d0cb219945c18bd1068e439486787fd141225ac4f489a31b260bd402f80f09f6b3ed45a6475f85be0d3c3af50eb8bae427a874c5c31cb615dc869808907ea181c01588c10a1612f2873c7c90e31437e30890de9ecf1ad4359813502de14947b350e587260d1c7824fb586223ed2871c5ab0a4e374408986b8a1c3148c3d5884ca1bf03a42fb50dd80e6000c02184450b21436e25885fca1b3004423c50d782aa016a807cf37201d43561f78588a1a7047c02b8088a1a323dc1c9839907360b7c1a88ee5216e0bd2867c2df068e3c1419e89f3140d3fb6008847b1fda11f2772c2df1dc943363b38cf4999f0b7c17a833d0676019c09f8cce9dcb0d4477250cb89a6308a864cc07218f274c12050c5886611ea6c9c2df06a2364a861c2df204543064ca8a7a9fd33cdc7f450bf86aa234412d833aa17b1ff467150bb87360e6460350b98a3610e423d405380a62cba85ac97b09fa11ea854c7c5155d3d161c9907686732b6c56a8a110bee17d4076833909f23d144ed509189ae14f283bc34d146f05b41db405380a62d8a352c0af0d6907d625185f480a72c4c02981f50d4a42d45ab46a596ae1a9418a8311061e014c0fa8a3721522d54307909120ed42b63738b58a0ef382456f8a7f15aa32141cc839b071a232419690771d4d28de76e8e0915b62b5456f8a11190a29fc5aa865911e62d4432c8a4d07360b7c2a389db0bea17dc27c879507e203a484885630d6a1acc2648a369dbb187c76e46a58d4a2c4a0c9c54700ce276c2fa819321591a963528b56809327cc02446a580a607d435290b5a1662d52352c6a513de2b84818ce091fa7183c5aa46a587260e641cd82df06a6395c81982f5034e2d5430786591c122b6c56a8adf1422321453f9031214a017c85a85a3016a1adc4bd8f37180e1a944a385531fa5) (ReplayFast.packedGroup 6 0x388a859d093215e259431187bf119d42be312835711a5429e29385b71ffe3e7c35c862521dd429615c8854a14329ec7508f9f12c9424e1aa908f8f822342057cd29149a40840578db29bc33ab43dc8de118bd1a965268d2914fe36cc3529020a11b25c44ba89df05f6254c161826120830d544684fb59f6a2cba711ce2311e9406618b816d0775403e37981df0e61400e1fb84d9085528de1c98a369fd337c435d4435886a1622669c77d19a53ed600a8b629e9310f423a496392c625a27a1c5470ac53bce21a89d69d5f01742be4e67850a083a640c6350af105c685781708e4b06643924a6393d20bd200ac01516ad27de1cd839912e2290c31386291f1e40c43e082b90eba14a442849c38366423483248418bc22b121f6c96d13b20d4c16f8c80855b0d4c4f289ef190a2b844798e0911a21fec313862913ed0a362b688f5034e04fc1468053980e1fbc863401596260ab41a982df00a60fb400a90b316a2187c7048ad513e2321419e88f70ada23d409f84a48b772b5464288f5094b0b7c56a89f106760a3419e8adb13d200dc4b58c0713b2268c847854b20be03c40d3908484671c6c38f877d085108066818e08802b00547534021862a362200ac93b002a00847d58b510cb22d7c16f83531c122b6c4f48ad513e22b745548e1f149a23c43318399073642ec4ba899f040216ec033806f01e20cfc25287c1057208cc428905f12961a9c4ed83e90ac5129616f8e0915aa27c41a9839b00de198c85d899f0cb2019c078833f073225ac4d68adb15be29fc56e8aa9072612947f481990ab6276a2ddc2f9040607ec0d3905f0ace1a9c4298b5e84030b7c1a9865918ca0bd4819901d034e019c25241939a060bd2010c2df062a429432c83530042382456d8add15aa27a455489f118ca0bd481989c280430b7c18a90a511e2198c311861f0d46298c5d9401586a6399c60b8fb5032600543078ad5190a23cc16f8adb15be29fc50889f107260e641cd80211e92151c2d185b121be0ce44ed85f5201e42841f88795004a3d0c85d402191e627a41c9839907360b7c5d98db90ff616ea00acfb515be29fc56a8c8511e627c456d89e913920e4c1cc839b06a60b7c1008021004a06bc3af8fab216e2d4403385b11d5e42ec4a889752162267c523896305f61adc07880150a560cfc3fa82b9108208cc0f1820a9d5f1fec5af42019f6a2b7c53f8ad5190a23cc16f835315b627a45148a4d20322d44757802300de0be41018201034e06cc77990032176412c2d190a0a007293450b905f13b6400c2b54ef38b6242d42b3905f21753abe47982df06a627a41c9839907363abc77985a3201e06cc17c80670ab6276c83289ab217605bc27986b69de73bcc85886b4a01f42848078b5e9d5f16c47cf8eaea033189480c41939f6a2b7c53f8ad5190a23cc16f835315b627a450889f107320e6c5728c6505ea40cc0d390410c1e064c5a8504186a60b7c4f482f511e60e4c1cc839b2082168c8689019216d41061a982df13d20bd484988f305be0d4c1c983990736406485b904100ce16c485090bb202e409c4a350a18ff62f9c5628ba0a0830e641cd9040a12701bc5a8504197661fec4b350198c46187c7c787fb17653ed67048fab8c3e2d42733c35305be0c547338adb13d20bd40368b509ccf0b7c18a90a507320d4c70488d10c46187c3078bb30f521f047c7896d0ff627644798ae915ce27a44f98c8198ca320488443ed855a0d4c16f855707da3ed432c86651d4e41047339019214e2b6c56a89e913e20bd47d5833ca0830b7c18a90a50cb242827dac5571d4e42cc7da88f69c6f202421d8e371a212886212857a93af153c2c443ed855a014c1f6865916aa24ec4eb8a2116be198c3328659075e0d4c16f8c172082382456d8ad513d227c4642833d067623d43fe87ef006e25ac4ec89a3210603c401081090482069c17c5083800201143af8240a083197c7b48c570cc619941a982df0c12188c31286a10d4615e402e904111ea2ba457589e91c3e0bd417c904983f6214a820c3530ffa301c82088d115b62b5456f89e9190a29fc3af8eaea0831f046114a218cbe3da44788c1716be28847048adb15ba2a3c70f90410f521caa820c65f1ed2315c426852716a62d3c5678f0b16b637945ac503185721f044274c578e9222b2510c6a30c4a188c478866321763e3c510910093af199432c893b06a60b7c18a90a516be315c8498adb15aa27a44f882f518ca40cc19e833b00be069c07889a313ae321447a87fd0fde090262bc31505be42941a98c571c122b6c56e8ad513d22aa44f882f518ca40cc02f81a70cb2129262bc8f105be0c5485286630c461a8c531d0bb1f1e3fc4510c2b90f8227ac70f88509387017c0d384a48d5b315472d805521d10fb615683ed0d5a2b9c56b90308d5b270c47987fb11ee0e641cd8db9055a0fb402986ad075e155c1a982df14422b6c56a8adf13d227c45088a7f1fa62d542ddc96b2176298c4e98a330b76442c85845bb8d6e1ad429385250b7615344ed85f507e212c2510c32d1c123bb455d862313ef1f047c749c380a624ec5af46ad92760d4c16f8315214a2d7c61886ad13862ba457389e91a522b5c17a8e0900ba017c30486231cb6315c84e85ad0a9e43544ed49c3862a30c416f90a511ee23cc6dc87fb0fea410487983990736)))) (q (q (q (ReplayFast.packedGroup 6 0x186c7cd896d12ca1fec4ec88f318ae02dc5748ae7153627cc8078241067e080e07685eb12861bc44ed41f586a623443dc87a90f7e424c704804907320e6c0fa862920560ab44a7896d134627643fd88f315d6387c57389f315d22a6c18789ad05be315c05b900f04820cfc078806705f207dc0fd873509de214a0fac9ad061e0b7c34f89a1022e043462b80b70fea23cc5748ae713d22a6c4f982f9201e0cfc0fa90c8816f0c5418780b71ff907d60fd81f704060c3c4d687fb11e62ba45758a9b1c3e214c2778735198202de456893d1ec101261cc839b06a60b7c0248adb15aa27a44f88a11190a319417a903311e636e40d387fb180e274c120833f021201146119017128e18647ee81f480930d4c46887a90f7e3824304909307320b7c1048f8f129e25a44b687fb13060bec4ec88f315d22b9c57589c913d234a44f98c6505ea0fb40d3805d009218544a580730aa612a44ed83ef0de214040f188471092083c05b80b10b1a33922ddc3531c12234484987a904121efc1cc902b055a1fec1f681f911e508261cc839b05be3b9408689eb13ca33144f88c85067e23cc3fd883f107243240d38195041104ee2dd854506a60b7c70488d1212618a431387b90f52253c4b48c231346301c6bb8ae915ce34a44ed89f306760cf411c80f10276000c2c6843d134944b60378f8ea25719bc336835305be382484985e90c32186c19e8c2313f2301c5778d76a00b0d4c16f908b212a40146bb508986a60b7c4f88c85067a35dc2b6813f211141267c7908504064122894c399073625c452190bb05be3e3c294806f0b4e4202893c99f05be008c264856b00ce405c0788199067d081e426820710a143ce3dc884c8f1b0cec3c688f49eeb04ec8104a598a8a1d7c5748ae71a522b5c2c4843921d11d7e156854511e636e43fa87fb0ebe43a40338adb1eea2962874ce09212640aa3afd0bb06a60b7c3af82f9034e06cc8158e0915b629344ed856b07d21be2815c6290c4e3e3a7cdc6190c363e3a7b5cad5142217d2710c9f915c134c607680e900e5066e0cd8b12943f326c4ee479783021b7a1a7c3131b110a362a28b1a83370b7c7da834f03361e5c5fd8b8f07260d1c188828c8f2f0b7c5af87970bbe174c2e488b720562e045d38aff068e0c4466d8ce700411e5e5af892f116e33043cb89eb19be30cc5038cdb143e2e1c3ac89ab1f35336e1c990f2943f24bc63d88b719821e5c4f28c851ed62e223cbd02b125e34c43cb8b4d15962d623cbc66f0cda40cc497865305be31ec50f8cdb0a8e2d341c9834721e6395c5048a07140a069c4ed89f3190a0cec6bb88f50f2e432266dcb7f175e0e4c87987f519b6281250fc92f18f60b7c31d86db0a32287c5c08bbf07260af487987530fea38845054a1f925e287c3d84d31970643a41c990f318f628146988bcca0570b7c33986710cd22e0c1c98347062243cc5048a07140a27a44f98c851cae0bd4819833d1aee23d40d381092055066e0cd8b60a24b24f40c083270dbe1b8c45784df0912141429f51239cb615ec31c91218906447e1fa842a9c47301c85d8e229e1f18b42bc419b83362d7a4aeca8b065e30fc625419b833617247878b5283370b7c0cd895ca1471d644d5495d96b23fd445a875916ba1fbc37487a713562574545419b927a066c660c30f1155066e6608ae715d63c3c45a8fa716ba2d3c5a98ff50eba32e4336866f0eca066c5ad4f0f8cd23fd2660c8b51f4e194c49e869f1aee3fd4336866f0cd22d743f78b4f16a633042cd88ab16a2024460b801100da16d48518f0e9feb22dc5aa434f869e3fd205fc0110a8a01b418a82df149a26544f489db0ad202fc17b8d93206610241f4809521353fd67fa8b5ea18f1b7c37285070a7d3fd65a689ad862226b250fc63b143d386e54d8d290b5e431a1a7cfb516be2d8488f834f1aa222d478d8ae9151e22d45ae8b59135706cc70d4351992215a21a7c8b51e3622dc5748a9b15de2bac57388b5223e26ac70f89f305be2d743f7834f16b61d4c7c886ef1b46403c5a78b551c6e3fd40f090e1033625a47ee839b06a20cf24d5c76519722d4c49e876511520c3c45385d30bbe168c70f88b5223e0ebc34f8b5d0fde2d3c3ae90e113d234a44ca8af516a201b46c98ff12042356c4d5809702e5447e49e85db1cea3e9c5ac81b30eb222d488e8e6315d22a3c38387a716b944764798db90fea2fb27d3c93d0bb63e9a88dc6850d0200fa146c28d21e543f619788f4a04b30cc4d84f0f8b6a301c3ae9033203a3fc487e902521c135de1cc87fd11e933062df8f0f1aee1f7e3ef8cc0a23328b44f6511782461b92787c63b1e1d445631d8578a2272ad442651118dd226ca887c6ef148144362949109804e291a883c5fd0bea03b4074861318390d3e1a781af057208dc3d68266a10b0b7c1a89084a20b1ba4880c7a70e0943f64b58c0714e219d42a38c230812184c2b149ad872643cc7e088f68b0f364c00890330ce619c487e88f50ffa25ac60389ad1fe205cc2918587018143f64788f8f0a4621342689014851b28245038a0513d227cc64290331cae0cf4146833aa1e70d1c7ed50ef971238ec5c050e997062b2c5e550dd80da15a286ac5d10c5a427a607c5c7181d43462d590c7887a430e39788850b1142de3b588aca16b0c5c7a24fed8b6e3fb2711c7fd0566) (ReplayFast.packedGroup 6 0x274c53082fb13b6066437c824103c60fa40d787c10572158c2de875d041611c442a4203806a0c44187831500a60d4c16f869f1c122344849912b0c4e18a43d4894f004e308c4b289a3148e081433986710a8a301c3fe82b31aee2ba45738aeb1536276c4f98e1f06760cf4101828901e2000c4d3875310a61cd421e8528840b08145a6405386a60b7c34f81ff15ce35dc47a856d00a606cc3ac87b911a22b6c56a8a8f13d227c438382f906760cf40cc86eb027e0114604405395ea014c5a841ff86a60b7c56b89f31c122344849912b067a1efc08dc10d1341014e0fa903f115900d608d835305be00d4029811b040e28144f28cdb03fd081e7048615211107fe08d8e090c5230c4313835311a21e9430a82df004231940d29005027e19cc19e89f915de23d41028b87207e1c6a01ac033006a19b484541fd940e336a0fdc1a51c15046e1a982df0d3e046c0fd805395b62b544f489f1190a3194819833b067a35dc47a81a7027e014a0fdd12b14d9046e336856d1a6629b205bcb5f00920d4c16f869f11e202dc2d185df0ba617242ed811b062a2bf457d811721d242ec3ae8adb15ba2b5452689e91c3e27c464289f7206207ec84087bf2259046e16f83530b460e4c05f8117023627bc57090e882370e641cd835305be407463282f52066069c033902b21d2340420141178b4619c427d84f11ad22bfc3ae80110042446423d40bf95fa2e9c5c986690eba00444a48adb15ba2b544ca89e91452387c6428586816f01245af80b706a6045c56d89e915aa32144f88add1c3e2b7c0fe831507321a7c57a81fb0f7e1f043d480bf03fe19b485d8f8f13a601bc88580e9023507fe34f81fd022e2b6c56e8e1f15aa27c464281fb0f821efc4f4831511e2081c33881ff2091081e1028ea6817f194c05f41fb86a627a4526831511e20e641cd820712f642ec4fb8971148629840ff86690a8e0824294875d1d6640c40fd90851845082626485230b7a158a0ffc39b0732254453a897505be0d4c4f488f113ee42ec52686750a8a276c10484c903fe15ac81386f700ce252a104c399073625c4521835313ee14a43ae9031225107fe012912683fb23c41cc835305be1a7c08b8adb15ba2b544f48e1f13e23214010901d18ca0bd481981a700ce07f410481ff0f7e1ea47c7866d07d908265268399073625ec85d89711f1e100c4a38a610a46409c2de8669202d07f616f835313d20bd40339033203a185431383ed204e427208bc3531c12234430a87a90e562d5205bcb5f009202dc18a830f11e2194c1a982df15ea2d4462b811715b62b7456a89e91c3e3214104866916aa3c3c316805d05f207ec42985191d4e05ce49e86da822f194c70480bf8c123a9c49e8796816f0124478839307320e6c5af835305be1a7c6188b51017e2b6c56e8ad513d2387c6428c6505ea069c02e8f0f016e2d543368669217625c44b589a914c2263c1048ff11dce1efc0b9811703f90826754820595ea24f483c41fd932a017c4a3809d0946154c06089db0b720fa429184d4822f08140fe8eb2816f40cc63288f11dca02dc3df84cb03fd02fe1c98b510732194c1a982df0d3e382446890930c121efc3d480b7020a3b9408b8113021a27944f689f113320cfc05f86712176274c120818d033226cc2c185850af215dc05e8af500f207d45c3841f001907d649e8f96817f2d4c72d8c550b32015404491251d4d02de4d0866d1f1d018e4fa8ae90f1901261a982df0092168c2ef85d30b92176c03180b711ee2ba457389e91a522b5c4f98e0911a2424c19d833d0f7e1ea4086894f134602fc18a8afd15fe18547ba40bf85be0d4c086896d13b225a463282f5034e01141208031212a252c30a85eb174e10d45c940b7816e0c5457e8aff14b22bea05bc2df06a602dc56d8ad513d232145a880210ebe2bfa05bc35311a21ea43df90931c1230c410480b71c1218542dd40b795fa2e4c4b48f8f0eba004450c87fb0a3a23cc6458eee80c70d4c16f8b0b17662f0c5d08315004201b42a280bf002227ac4f289ed13662b6c5748cc51a4a326c47b88f30b1215a41cd839907261ca427e8465211901261a982df0d3e2d7c4d6804911ee2ba45738aeb149a27a454d8ad713e6387c70488d121260cec19e87a50f7e1ee43d4810d129e25b4611896500c6268c4ec8a45016e18540fa82030482400401887fd0512276c078800300ce269c3a987351c4614a423084670ad1080e4f481a703320be42ae89da83eb00cc01a908301e102de4d6810d12ca2a6c16f869f016e26843a987f5201e080a031c9e905be0d4c17a8c65034e069408689c90d3e253c4b68c23130627645228241006200d43fe82b30512425430a8d3100c61d24429820f002214a2031c71b114e24f45c3404996be07d40318ad5190a23cc3fd82df06a62b6c4f48a8f07320e6c603804903661d643dc89c30e0d01260fa8ad5190a23cc3fa8049135a02da031cad5190a23cc3fd87f51b72012418a8399073626b41a980b70f722b6c547875903661c1c3758885201a27a416f82f915aa28444f88add1c3e301c031897f14660ce469884cf21b5018e547875903661c1c37586ed201a27a416f82f91392301c4ba8a1720ca0bec03181e312ce009415c841110aa11bc10541f580920c3c1cc89ad06a60b7c70488d121261efc3dc87a903ea)) (q (ReplayFast.packedGroup 6 0x458e2ed88a686b30d640da82f0a2c31a342cd515f8e9e10f420690d8a2bb0d1c16f8a8480d30d8c03482f0a2b719c46885159852e0f828aac54d22a90d460d98351110e31828abc4010dd61c2a8aac6690b15454e0b680bca2a3187c84788891b1d453e2e98925115545361cb8c18a29719a447b51498a9a19542c551478dd231828a2c61f1b75450e49888a8a283176c24c513f826e04e447b513d85320b6289dc8991f6944e644882bd06b63aca89bcad7140d44d60cb818f05e544ce1ff8c1ca263182436d512f911e1854469512d925a33a2895c5470c2a159a894c93919d1449e15e91258a4e214a88cc359035e0bca886c25d0769442e48e861f1c111dbe3b7874092c7258c00950e989f61cba86eca0715ae389286dc35b12220ed284dc1af213543263f788f4a13b052c05550958ee622b2847c35b112201b430f82f513d22b6c742508d8cba02ca845c7830655422645588a70efe0caa81bc5b5206d1abe03688970d5d421e0d98e44a10724ec840c781115d0d460d9875b06a141e6448819311a141a63f78c4aa09307b43a3503f900a25c2819c361211d40ae31388cea04f0c241df830aa02f0f9c25743ef8a8e0fba4fdc661210d0d964a789fb06c910463ac841087df01b41f7500587363ba2683c7fb1a0d3ff632a8dd09fe33f741db8113021e36ca7eec119022a36ca024c6710091294632a8a508dfb2b5c37e88ce9f37203c83446fd991a290437e85629e2305a435d4ef98b923bbe49e8ce0992f172464b49b5a00226d40db4ee78146061a717c6eb0dda250a357c1b30d5e0bda711c229045a0a5c16c4351881a225c63082f7110a0d4270bc5cf1c2b0ca44554e138fea3aca705c7c50dd61bb460e4d5b887a00443a4806d0b5215144f589e513da28ac6928c9b133211ec4fb85671ab61464329860902be3786370889f0db927d621e86ef13e9364607180df0296061a6c5c54513ee381c6e94d318b4a05b46c88d1794961ad2672c40d0366395266dc9191ba2322e53c8ad7119d315e3998c1b812e3f9a608c7851159302e0378a89881e101c60e4a7593662b52536c6ef1c61298648b865f1e79296613c8f1094a3247c6e849f7913a362a4fac7ed1815270e3e2835d11b126ae2df8578934f06d470a49a58fa61f4401749678646252604283068fd300ac01487e89093224460848479c5e1cca41ccd1708f51e5e3c0849c8f1b0df41bf802e8ebf139401747298a8a16a486e46f98a8a16a40368a510ad11a8e29d849a88bb0fd422e46758fd621b2144c289032a08fa2dec1cd0e3516ee446835b062206cc26a40338eb21ee415e8ae715d62b5c70f803310a916e63ac86e90fde1c142c3ceab0b0b2a3455a4411912a1ba481289aa80970d7c0b383bc8067246c3dc888d11a20d741af834d119e1404265803309da13bc27984f1134225a44b28eab0a9a28644ce8ab7156a2a3c6948a3f0bfa03bc001804b0822164443f87048a032344467835f06ba132c88644d5951e27a438384a9910e0bca0a7c14f0305129626284108947409438244718dda11be17089da88cf06b460d4465911a0d843e288d0886b1bb41708a40828b24343dc888d0dce1d2c44c87f508ce23d44798145086a11943978d1f15122a6454d84cf151a2b5c55b8c5f11a2213408c826312ca25ec4b84465921a1fd444c846711ea10d4479874b0dce1ee44468465156e2ad45478ad718be1c1446788d1099e0464131833888cb24343fa889908ce23cc27d846511ea10d40a2874b0dce1ee4446884d12e225445218a2308de1c146198add119e132c351852888df13ec1f284c90886197c29444678fea1d2c373890d0f7222345748ae715d62a3c54d8ad71c3e317c3828ead1bc2233c468884f04c6063c26782830232308c4b689e113760afc61d81b688cb1fd444c874b0dce24343dc888d08ca23cc5748aeb151e387c77c870488cb11943fa88990e961b9c48687b9111a2adc55a8ab3151e2b5c6428c5f0e0a233c46888f504c6102c08c84350673308c19c44658fea22643a586e7121a1ee4446884d109e148c2308705151630cc6428add11ea233c46884350672046412f8c22886b1fd43a5890d0f720a3c1428ead08072a5c42743ef912e0d4c30a82f51922159a1f6c9271eb90fa60a880a6867313ec156c145180d096602f82e305e9082e1ad831313d22a3c44682f105e601a402f888705c21c1c38587c30f8a100460e42098af215ec0968cca840f3cd462c42058e261c5427442038cda34420ffc80f0e8107f62ce85111a25078e17b8c8719dd066e2138e12833319a45de413f85a20f7a09dc5470bed045e02a8088817f0b4443840b7806a2c4a029c19104b20902024c7fb0872385a01ac19b1f6a1a7c0248b5f016e00d42ef85d30b92176c16f83530b46014c18a8afd15fe2bec08b86730cd204ea029c2df06a6168c0298117017e2b6c56a89e913e23214010833d11ea2bfc09f8669094902fe1a982df1c12081c30a86270c5227940108aff0ce64012029c0bf03fe07f201ac035061e0c4418a805306a60b7c0cc81b30eb21ee44688adb15aa2a3c4f489f1190a1c1c19e8d770ada04fc4e18c06833300d41878311062a014c1a982df0d3e080c56d8add15aa29344e48e1f13e2321419d833d1aee23d42b6813f0fde1fd42528c0712e225d433485e90a8e) (ReplayFast.packedGroup 6 0x416a78ac7891e29428e48992169b5b1d2c88c49a78f66269a417c895214520b644c8dac8c9720b401e882e8c8f191c015864aa20f151c8834033923600ca50ec87914390e761b1839c8dfb224c37e4d5b912e356a8edc6e723b547863ab91e0a1672464859403591da00d28d4c7b92351472e44a91caa3b322348ec52318eae48c2357c75b0d5d44e648d9138a1a322748684d31912e34c2709c90d1c2516e648a85b894c3226c53040af8b5202ba05bc2e9016d261644b8984802b23b400a51fb8fda47ea770c8931dc1333644d8ccca2bf16a48af43ef85be0fba26ac89509a9386e44e8e1a8df3225c37c50b5922e42d251bc917146d3d1648e8f44a0ef247483b4feb912e3faa82dd0cd20b53c564468f149863225461852179136493a907c8912485481e48d920ea3871ba48e151859136481a6eac8971ba94576188915ca11f0c4c847508d8b564232683c9131a0d40ce4489032a2eb22448ba5119911a4612872c311223111c644a8470938722344e1419b8fae066a4d3c895134d10d644a84348abf224c2af50b9922e43926c7c8971b1d3e562d88f949efb16ac85c4021912e0082557c74f155d3d8e1f58f6287e30fc47be4dad8dde36b2854c74f215139464468e5093eb1d444fa51a38dd2468a8ddc7ff2375452e44d914aa257223c8955155913645528b7c89522dd41fe4888e24a03b225c83f4acb912e4072392c895159516fe2df9114894b0f9c252425b84b61c9282cc29d20b109362859216833f067c12643e980b20fa2932ce4b169d352e6a5803ea4c701e402d52618c3e3a4292fc007038e3a3a92ec1ed0e85496e02e85648ef71dec2de525991be250292bc6590c1e1aca92acc8d1d21494e69c85e2a4a306743a1524f8cbe36e26f5c06d002237aa926c0070111492e00481008d4b2b6c3528adea4931ddc6394d198eba3462923c90f119d49161a99078a48724748ba5241810a48fe18f8308a47b22441a988d0a477396c02a8c549947076c651523992763eda91bc9271f2d477637391dc9dc332345468ee0a46b001c04642c1876e0ef414282c0a467001c0ce8e8e9dc33b842b15231911a103430f91d8a45f0d74468522d801611626a3c8171a8d48ae7cb8ce1011148a66fc88f4a44f187c46752258eb6004418b816d057a149c35c8a7b14fa27245148e1f042240543818da4a447176485b52219136197c2a2861f0b123b4c467445d8f2e117424d40b38cc602ca90fc6e70e6145461899150a43b22343d786e91b321c1c90dc345034a0c1290cc8951f693bfe3f78eff1d55485e1fc845a92c3324c4b052158a9a19a44fb435f911e0d7c909c62911a5484644786270812158a4ebc2b513ad483e3e082bb109d48363b288a8a41710f462b8a24a41301b41785207812e19cc2c54ccd9a4a321466652058eba348600883171a41480e4478ae915ce293456b85632403233c69fc3fd1a7d47fe1a688d089e313c427f884ca3fb0af41de51fb8ea21bbc8d251f98612015474751f782c61ad28fac7af0e0d4426884852aa3b31ee48ec4e498f52223c72451f395361cba8f8ca9d15d629928f7c545129947b689b83b6a3d7187c70751a391261d5c8d151e98ea2369a8f3c88f1d26187c8f2cab523c72b5c70751e18a4e103442685850e09477e6e788f4a3bb187c8edc40d111a476638291d798662b7446751d5881a185472a4f6f8a9a3dbc8a541dd8566077410751d3990a272a8e8c0e301c2015405551cf8f4a21ba8e6c0850af1472e385888705ed472624d845d0939471e5a691c5869a2d2a6c0c75b0366360456551c38f4e1e628e0c2bd16ba2d8c3f68393237646fe57791bd92b60ed28ddc89911e946e60958d730012022a8d8c309060a04a48d851b7860a46d61b78371005d46ce18483050e361c7409484e5236309ec01750c38ee6322262bcc631a4a430c2c4858f101222142a7855118ad430e6318d25218546be1908323003537162d48dc4a35b28f457651ab854e0eb401d8832a35322348d3c91b1d6546962d7894ca3471e9c6c651a18b8615da7f9c4e7025a00ba2a9c5531fe53d1e44689191861047630388c50292047408049a3947e224c2fa813b11ee13e409e804502120a4c4b58975180e268c4a5906501de0b9452045fd8bfa17d409e810d1e8d12a654789e909521c2a8cfc53b0ba21b6a8cec1e90e81368644687c31b4142a644690a8a3373dec5ad49ff92760b441ed439d86a60d841ce89ff12c904467cf86b30d6a146c0888c18a333249c65f51979c7631fc0ac80a6a32b23d42b6913f050e301a8c9c53b127e1b928c8c027155a1f1a8c7c6ff09511876292861d22ed41860b586210d6912a643c84a893af0aec60c435987ca275a00bc06d02da45bc1ac80c320c2258400b518d89ca10aa8c5c66911e5462626c84baa30f048408051858f72317a126c26b0499460e1bb83c702460c1a8c0c12307bd45fe0938184855b13c4156517d860e0c2c19081d2a2f7282c8bcce1f1b4945de32f86b2a2eb0d6c46c4467881e101c233517198be2abc8b8504d83c241343985173836245c60d48c1c9fbb15142b481b322de101c17b82f1110e0b8c7ee8707129609944b4516f835a0b8417b516d8f02458a8b5c5db1ce90d460368350a2d31e0c4574201840231928b3c6691b710d4644a875b081a32541a85165925e))) (q (q (ReplayFast.packedGroup 6 0x2bfa90bd21716a54e965a78b5f16ba2d6c7498b56a74721244678b7f2743187c5c2539f891a4e7626e842884bf097c4d0539b899626829ccd2c30db90eae15183aaa72f18dc72d539597e218545e64d498ed635229c9c43d0a8a11d451689dc871300ac0168388a723038c784801ea71f058c35a81430181200e0f088030e614e3626e84e30dc949a63779268983f318480e8565183e158a4a2c89312894e2e6dd85630a8e2ee294bc1bf252d177629d85dca7130b9c4d95387a6ee2b729c2c7a90f314e0e02e80e2a7031854724537f80da2cba9bec0a50b414dee3b49379838231329bbce1f1456213469f84748b8b17149b880850af2138c320878d26eb072418653738b32166c22b80a3007d258e0b5816d12c54dc604292fc9f0f1da43a040e981d23e1a99cc45126714dbe73b8e3a9b7f220443b8dbe9c8f1034723536d90fe21dc0d98706a6d71ea489c53698ece29622c3c82f0f4e161a9b3cb2b161a2fec34b8bde9c430d4c91e8e2106794d963058d8ea6c705b41ad8a6705814d862bd8cff01114d7e36186bd0aed4d763d490788edf205c3b7535b88aa0032883c3ff220d4d661ad83b6a6af490c3a14d838f4e360a886d10d056e0842836c16720d94d56439886b04ea0b529a9c1bb137326e44b4492b902e24ac4845351857a46f68de8ae0a69f0af48d3534d824a060a9a5c457007d4d26021809ca68f183c6fa5345869a41dc5038ad719054d0e095808aa68308ac114827105b14cfe01784270aed4cf601581230a7e1b7299dc27105ad4ce63ba8744a66f141422c53358baa4b342bc528790524a1a999c309060e2b441028374a663007c07051b1839e46c438f532f889a167a996cbf3165a2d246478beaa65733cc35b50cb8a8a226c6e5503f900e40fa62cc6150bf50dd61ba8c588ebf396c8d081290ebd044e1ad891114122b6c57490db076e30ec7128261232a044c86553299a7234ec2f08786a64f0ed467382f2a64b24ec73753238b8616620a7c6e5029e1b6a990c5d70f023a527e5c60b081a3f2c93e531f905e321c572531d863a453a6afcbbf11320c745de8d5f0fea05145e28931116a2f0445585d7172a4c742e98bbaa63b1e9c476869f1226149c4268ab3190a23cc98dc8b71e7d4c663b89142a62f247c98b4e2b8ffe38ac6d15317857a406298ac1bf06094c4e39288950dce330a7d9c7411f661d0a988c5d3127a22aa125c24b007d0db643386de86d70db41b5802e9a971d9c6a5530f894e3062986c6e91b321ebc620530b887a372a886c26322194c264468891167d204e4098815007d4c1e1328364a60b205c6a3873f089e33b2981c6bd0c8d4c0631b8633005d4bfe2a6865513ed4bf62e2857aa5f704944a452f9916622dc5ea51f58dd247d297bc27703ad2b26441887715914bd61898258a5e709e418552f19122017c17a50e5928e308c17090e4a5df1ebc8ed52ed8c821f9a975c1cd0b7a1c7427291b09d3b21e443b87f50ea23a72974c891016d4b9e36f86e309be14fa972c9391cdd4b8e0968386a5c309ec13c830ca5bf3d1489b91fea5bb187c72852db8ee2125c24a85e100354b66447890f244d4b5e758884ca5ab166c969c055014d33e667c8ceea5a310ec28d847aa59f0a940f64ca78b92329a966c6390c7a00ba965c5ab13ed2966212909f0e321c7467f8a58a56f0c9484a8b411c862d248b48b4511563c2449892b6a5932a7457587f51136244c6d55169864a24ec8b452c78a160fe425d52c58ee61d02937c15124dd4b0e0918182a5831d8c3a052bf8c2a233a95ec7670e814aee2268598a5731ffc5a152b7967e05145a352b586ba0aec1da52b385a20f8a958c86d10d60b4429c863f06f623aa957c0a500194ab601f8d7900194aae3d2851910d54aa605080a3254f0034884c1eb007d322e30f865f14d616942a2889915d22b9c5768a4d1a522b5c53f8dbb1b66162446788d322ee103c08a84410f8a442222ec87310da14643d28c8b0d65088e22e822300353bde1948ef6a123140c84852a58a8a169c72552a38a7e1b6a950c14516894a7e364817f1de221c294ec0af0d694a6e43f890d0eae476294cce1d1a6647fa94bc1e704514a562e48598a4ff103493f529394822b9c47e52919bee39422c8c67311ee05042c8528f887a1ffc68f528d8cf600fa945d1ff251334cc878480d990a284447b88f30bea0a4c27c880ca50f20ac01f48cb881a169c2a286e713ee232c52b5285881a169c44d85450dce10f43a688cb14ae2a644fb88ef0e5d232e5468c8d0e0a232c2b152838f0214ec2ed90830db60c9c192801b0f2e126c1fa8d64a503103421e927f8e9a347a93ec5a50caa1aca93dc54524f329d4467527796e206cc58a4d879b0e2c4a93ac311162549ce5bb87b916e149c60369244a4df0164080526d8e9a1d2c5d04e4d8dce393276ecedd175618545e44c1f8a9206b460f526b8146166a934d07d1bdd345e2d9816d1a2e363a8a9c06d0626454a933c499093613742174e6587463992927c1a51b59490e152803ea4632d348478af49b7b3b746de5217913a2d6a50ec88514390e761ad839ca3b71d348ed51e19126478201ac1f3006932d644a8cb4a3bb1d348ee5151923248c2357c3150d5d16e63d385b894c30ebc53040b791da02da00ac2e900293e4644c8f90a233225c8a8505b8eca) (ReplayFast.packedGroup 6 0x23140b9460597f22ff4a258bc717e62e945458c6313e905ce0b9944928860e1445e946902a61814609803f0a2e1e043b8864aa8d322f40b983850c0e056c1d6546797d62edc5fc8ba517fe2ff45f086e922a1519621e90caa8c751745b054618a8a1042a2ec90d16bd513e1e4945ca817015ca05542597f62e3c48f8bde82e70a8c15380392892510c1c683fd117a22dc3a38e63289e515c0b9890b284a194ca14867928b61244a2fc8ab28bb0f1c372545ba7521d245b093e3121a2fac5db8ba517e6232c5e35429a77e2ffc5fd891317bd5096485944928860e141fe87490c0e304c2488599284905cea0e93a907fa1d240b98653285105cea0e93a92892510c1c283fd0e92181c60984910b3250a45b18b5902e6516673193c527b205149ed5457917a0e9a880cbe917ee44045fd54559cc22342a29c8b7117a3a345ff8b911e3a512ca28cc0523fd513e15388bd05325124438893b074d51365f58bb7174a2ffc5f98f1d23ba2f82a25cf1717fd304e21684310012304aa24c48f09ba10c2a23c11d0db95116015802d070d510e24183f5085906fe46281bea82b5054a20cbff17f624545c75415a8565052a1fca8f0e0950ee7309309282a23dc5748ae7151e2b5c38288d1286f2e1c1ad8b3ea82b4c245f58b4917fa2e4478b8c0514cd50460e1827ca7ef34348fa41bfa7ee076401f829f19da06fc38a81a2a7574eac5af4e5d969a2d2c5ae8b13069a0af43f687a91d6508862c9845883b3056c0a986071182397a0dfc8c1117a0a7c1518039282a4fdc00383fd0e92397ca1b81bf0922120c11081a3034a1e143c08579116e397448588ab06020764014922b074d39765b186531cc60e3472e93b311ee2ba4547941116b1509e15e8b86a8231c2c384888d284d39765b1865300720e3433c8c6b014e3c840429429281a36be72e8b468443181ca058578837f50dc9fb8e5f117a0a641538039282a002c00383fd0856116c015802d09ba04043039411037e242c4388787044222ac2e185d30d3506fe0d28653116e398c01c838d0e922d8c0df8ea311ee2ba454d93f51b5d06fe0d28653116e398c00387490cf2170c72d859d28761e0c0df82211156250495b8f2111ee2ba45738a8f15ae50f45b88be717ca2fa43d4923ca87b2254385543b83b2021405354399f8242d2a1bc2a7286e120c7965437a7ee397c45e82a700725054005800707fa1d24215802b005a504408081a50c0e22dc79684590cf2164c2bc876b0ee6076404283011156242ca1ad42f278250ce730942717d14f069e09431951a2ad45a78b5d16ae2d7c68c8b12a85f2fac5fc8ba517fe2f845968b0f17fa47d429380111a2b16dc68a51f5911a47d2a0ac8c5282950b612481a2a85724349da54299cc62d8c5ac88f715d22a3c3828e61284f2fdc3d38bfaa84b1b6c9df93c4a83f2fbc5f685b9171150569fb94150efa507aa11c8f711ea4f643fa93daa83f4fdca0a84830922002c1fe842f070a504c0159411005a001c0808607118222f4a0f5421965a2ffc5f58bf316f62fe45c88bfd057a1fb41a691a8a83f194c01f82a7034a1d2445b8f2d2752398c1d387850f020764670890b127a2d7ca0e8b590e162a2c6198c8515ba44745ff8bb717f24b745f0541d9e422d8aa0dc93f10e1506645b8a8b1866321456e88f71d1a2ffc78e91ff17214ea69d48be911262ed2a0bc95b262d5056005842d08521c5426c9411a822504e0ad81530c0d504601f8ced053e068aa07c03b007a0eb290cd40d16f22fa490c8b46a81b4c247da8b7b16e22dcc0a28b76a817047c0805409a7661d243bb877f27a64efca0488911f6a2d9c5bd8b6b16e62dd45b78b77087a4b24416540996822ce459e8b49168a4b24a0246ad8d5a4c8aa03cb3d121e2d2268dc2df1a3550165a08b39168627d459a54038dde1cc2a00cb77171a2d145ee8feb16154ffe5d9854517854ff65d886ef175d4f469e88bc6a7f72dac2a28b68a7f312442418598a7ef231401e803b117a0eb29d6d3ad17594fd67318a8f15364fbc446870aa7e72a3c54d93f127dd36be5d18bc517ee36bc5f853f19cc64c249f553ef97ca2ef45f18b9b27db10f441653eb8e163c545a181b3164d4ece9d98ea3178d4fa65f287ff17c54c561909314a7a72e8c9e98bfaa7cf398c73093e3276e4f94751911d15d22a3c54d93090e0a2f945de8be313ea2e6a9f2cbeb111a2f845d28bf917e63c5c2c28e92a7c739845fe8bef17ea2f9c5e193c71d461ffc9f0c88d1a3d4f7e5ff8bc50cbe2f7a9eed3db028a4ebe9d78bbca7b72f6432f8bbea7b32ff45e1865f17b94f5e21e8bc0a7ab3f0498b53d397fe2f145fb8bdf17e24b244fa4a6d97862ff45f78bf5278e1ffc53653d197c22e945db8bf30c3e362a9e7cbfd17de38ac5fa53cd97462fec5e28bf717e247ec58653cb95d64f2670f93a4a78f2fbc21e8ba09d47226475153c597f62ffc5e28bf717d22ed45ef87a711261c149e1cd0d2145398e7318be50dde2f8a9e0c70916b14efe9db8bfd121e2f729dbc90d276d4ef65f08bb70b4a2f1a9ddca8f27731c145ac53b792322f829dacbfd12222e32930cbc717c249845db53b3913a3a8a9d8c7ef1bfd4ebe32f8bd6a75b187c5eb53ab923624645c253a9911a223c5d653a7a74e4ea457e85ad17554ea62d285a916054e9e5dd8ba70b66)) (q (ReplayFast.packedGroup 6 0x3ed4a068b78a7cb0d4c1a68b32a613016c006521996e2331c5c340bf817e34de2ff80c687870dd418340bf917a031c69b93010c6a15bc2ba862d09c64484304838d07fa1d242cc80bf082e1e043c2877128524ecc0ea83a7063a0dd456983bf861a070c00641d59b5e0f0a05fc0bf018e138c8908d370ade22f42cc8635260218b4304838d07fa1d24215800b03aa50a41df8e6327664f049e9942327c647645748a9b27dd0efe8d5904883ab094c3c183a705a224ec4558ce1077e0752746ce8d17be245c5c74e8d9222243c5c243c39f6a2dd45b88b790f5e4f9214fcbeb1d1a2ffa05fc0c709c6448469b856f117a166431a93010aea18b4304838d07fa1d2401e82a7054651b414f84170e8e4ecc1d380bf286650a43c393d327ca4c240e49026817f24ec05f429f818e34dc31684e3224215bc45e8599260218d421587810f0a1dc41d3829f19c2486214fc3a705320a7c1e183c904fa48640e18ad3001948669d9942924314eee9dd941f911a2d629ddd4332756233c9dd8ada9bd350cc6f44d37916e34da9dfc9311eb934de06384e308620ff445e93bf0ca64ea4304838d0e921e043b88b631cc65074a0f8bfb220234dc5f8541fa8664ea41c6945d27c94f16592941f17c54efe1fe80c709c60e14a2194490862124445e93a90c121d242cc94570f021e143b88e632766192c9df851717d22fdc5ff93c517f62cac01f85b9029a2e3c49e86e2a8af031c27184310922510c2cc83fd289222f49d486090e920a9c151874727661e045b093bfa8660e349f2890b276a4efc37183c711554f9673188cf15b62b545478c8528961c149f488f49bd32a3456b88cf2201031e46080c6880746d418540c7918a031a1d6cdcf237506fe15e891b0fda1ea420140c7916e515c9f280c70e2a06fc45e948f083e109421387770eca0eb401e800d1cbe14fc22d8de9296a52dc34d85d3127a517aa5bce5b0b8601542ce54b58eca327c99194b38ba650226f4c3751bd1521e5cf8b2717da2f04a438b0880c746ec5b982df06a6018c91e548f917a515c06387150e921ddc3b2877f0efa523aa50d45d16c5523ea0e94a1291e52945b194b1a8c6528a364d4a528523ed43648b78a91f194ca0e838d07fa0c741828345078633842d1902700ba52bc33c8b5116c25234a47890d27fe29b2a47c88f11ee2ba45738a4d15ae15a446893ff0a8a523aa57d41d285252ac47b94ad95d6387c9d28b60a95750a45fc8bff176e2e945fe8bf323ce2f82a50d3e5075a00f472f838d0c0e0394a059027294252a6a318b62a94f24345b054a1a94a5074a5194a0a94b52945da8897168d5296448888f166d528e59780b7169552865bd8bff169250bc710c2df1c41527e5bd8bff293b2d24a17923ca93352645bc5491a9222edaa4dcb7917fe526605b8b46a0df41bc5a444d989b20fdc214549796e61fd45bb526fa4de181aa4ac375063a0c329dad3b52856246c5c8549396d64ba459c5491974a169c5e3548f8f522f02a46cbf9174a2ff45e38bf3087a151437787ed1c61522e7f58b0ca91301ec02d5487887a4362a42cdcf10594d9e9b38ba2a8e32dd43d48b76a85f2fe43d48bfca8272e045be8b8913ea2e329f2c03b1cbe504a931c2df068e0cf2364c6c918d64ba45b48b7516ce2dcc5bb91e716dd31ae5a28b41166a2cf45a191e7166d1b265db8b7b111e3ed2112cbff11322fc20ecc03d074905ce345803e818f231445b817303b206fc45e94570d920eb48d5803d054651c4063867928f2174c49e874711560c94a27848f0f0d031e0ec83ad007a1a6c72d8c6b075a00f434d85c31cb650a43298299054646aca19838d07fa1d24931941d0f0e344c192859d11564b4c06383c312ce089495b81a5278223dc5748ae7151e2b5c3848b71247a2fa29e0cbff27ca2ff2931ce5b2816170ca1494330e921dcc3a394830b2e4d6c931942f278250c4a3f9481277321dc43f93b8a85f2fac596942f03662d22a41d1cd0af24b4c03f935b0b3952067da8dafa61236baa3fd277166151de384943b97362f945918bd71a322f9a95ccbeb17fe223495c4d1590ee4ae444d8b95177a2c745e28bc317822eec57f80111cc23c4c2938d14a5732f1c5f08ba5161e2ff4596944b0a4e16ac66cccd92029327ea3f86068d93515c45e817303b20e341fe8749287624fc1d6803d054e0a8c14c947110e251dc3298679091e1b2475294810f0615e402e8eef11562d8c1878b6127e64c2457488fd27d24fc454a89ef257239ac64f82f506a649da95cd2b916814a3e3d7928ea90351e43a3547fa81615e2a3ec43d1a3d50eea2b88bd03b20eb401e82a7053251b449d887098d7120c20b8c6b283301540065415a82a50ec5f48b47112a5064880547b80fe0032a3cc48328e53a369848e8d17222d245d28f1d1b022cb2a3bc6c10d8621c2a3acb71170e2fac5918bd7160a50e6a1c90f083b300ec0ec5471917a05cc1c6803d00720a9c15182991cbe181ca05857928e20e9c2e98e5f0c0e502c2bc849107fa1d24a148e5b0bb2227c4528ea51d6e0f8c0908101001210ac22c83890e8e0c249e981a527c64f94a1193f515d151ce1fa8458a8e305cc01c940b0af20a64153803d0ba651b444f8870a8df2fdc3ff8bf0a8db123c26e853c83ab075413e546b8a8a38c2824c773209151a62d88bba82e7) (ReplayFast.packedGroup 6 0x2d8a136c233084e1c5413684d9863a0dd4182426d84661c5445e84d911824f343be87650af24734043826d279f49bc715c68d0d164b4c22d859c84db1ddc3be84270a1a1d94a0e93b504da0f4a286c53f0076141c64f426d884e15e4043802f00fe47343b2941d0eee4ed43bf87150e92511c0a7865311422d845a5830516c63c7c13694cd001a2bac0d18e1f03b64f3c5ae8e2b0f522c946e08b8889b322f438a87770eca1df4119824d1182397c01d850d0a064c8c26c93cd8ae6229418444d9a83a4ed42bc91cd010e060c36e83d3a7a62d8ca6693cb1b5508ce3be877f0eca1ddc38a88bd00c608cc6b984d90056137446083d32ade507436493cd2ae31d943be877f0eee507436494e5294a1d24ab48b632ada177c5b08d5b8efa1dfc3b28777121a2ddc5f78ba116522ecc5e18b451616356c1a98020aadb24f445586db064e194cab6556fa94a1df43bf87650eee4ed4a0e95690d924f362e4867924dd0f4e26e802d00561df426c8d730efe1d943bb87150e9255bc18e8305061250741e9889f2ae2022c02b86070ca64f3477c94ada85252aca568f1aa79b168c9e685e2aae301dc06883e105ae0a5414b81a300194f36a0e956b0292502c303865316c22d44a4693cd299a3c6c5748b4f16b62d4c70d8af487a75074777942929562d841e9957124df49bc2cd43d39dde50a4a558b61283a007c1e9808b00ae181cab8c65327963c6aab7c02b276a5114aa5830b060a01dc02b88a1114a053c30394ab0ca62d849e58f22aadb2d849e6d3cd121a4ffa9e6d3cd16a224345d08bc30b4e29b21e9c31d1a760f4c8e8951701c155ae2ef8eeeaad34eccab3d4a316c5559656d89e91b0d558e5f18b2517121c945a05561980a1c12aafc30f186155765af891916ad4f269e48adcaab7224459755598f724572a34cab5109d50969d594249f8b3f145ca9469174d555ea848baeaaab543c5e2555396c255465a8954f8c3e2d5aaa6cbfb0c3e2f72a84d50917e1552e18583050646022a944d289198d55266638d331c39551e46993e516f62cc483f8b64aa8b234c9f28b6f16623a145b25543a7ca544c598554191a6233c74487a916ee331c5c6553fa1e2410c479553d9c3a2ccaa9dcb7517ee2f6c5c58b27216a2c22a9cc86907c154de5b3839316f954d62ea91ccaa672fdc5e08bdb228a2ec2a98c8f729a61ffca8d552f8a22116aa96c7a9109d54ae1ba8319060954a602e830aaa4f19e49fc5525a5861b7a265cb77016e2d1212fc7a91dbe383c3f7884f109a0464265825eaa472dd405b8b42aa43194c303405980b20032a8fca2d15795276a4e8b7aaa3b2de45b7861f16d1546e5b983931711545e0ac9516aa3329945b7551782a2181a82ad055176d052633f81490c0d517e83d88f29b5736ac70e8b7928be2dbaa8ad2e9165d05260a486e0a7af0d4c5975043a0862e327eacbed173e3f549eb847484c3214c130884c867f2e248fe8b2484830cfc19e828b0481544e1ad8b649e932d3c5ab8b530a4e3d224b9c12112e554465a789f716b53d265a78f4916b55436a868b68a30304a48c0550f9776187c5d3550d86a62cda0dbc9b9036d542e384884f284f509c59155098c3e2f62a83c319061141ee83d8b5aaa0b07940d15503978a2ed45a38cc9161954060de81a2a9ff03fc00654fd8f7248f2a7dcc05247953e60e48304a9ef19e42cc54f596b253ce0a28b5ea9e32e24a6c8b8f028a2e32a77cd0d0a2d53b638293aca9d7143c72f4f2d801a3cb4a23928d8cfe4a32a08c08700fe0dd40179411001936ae5c88b811b562e12a74c02f00fb01f400654e7a8160c2aa72ce6b165d538e5e08bdb29a633eaa70c1b31625537e6e788fca13b038c569909d01bd512e5f58bf917fe512c6028e508a2f2d645ae8f331e250e162178385005a181c08e85170292001c01f81ef04a20aa2a6ecb7116ea51fc374870aa9b7181c36e8149193d53665b88393170d535e7318f330e0953565bc8393171d534e5ba8393171553463168d64a99f48644698e511d11018e4628062a99b53343fa87ef17d953365f787ff17e9532e18e830682e705cc99154c98eee1e0421554c78e0a30cc5468add156a213c5fd8e5117e940e681c8bbca98b055c01f54c396ba1ea45af54bf8fda44e2031c8c100c551c6a498bc6a8bf29945b55457a8ae517c5ee89151709517e48989171719515e5f08bfd123e2e42a20cb2d16920084587502799e2374a69bc631005d018e69b8062818f52f4a3888ce817f2ed42a28bc480c702fc38a80c709c618241c683fd28ae00241fa8419083e22f445b945f0eca1dfc81394bf2952018a9dad3b52881018e9d994a529364ecca6080632922524c2d38b67016e2cd2a60cb69176e02dc59b4063a7665304a498dbb149229346428c6315b6523ca5e806316e953065fc8bc717fa151472454bf8b32168c2e494ab0d9250a444c8881044a2ebc5f78e4917d9409ea5a9027074d3a765c98bb3174e2edc5d7843d1d3952e65d894b9176d52f670494bb968a383c5a15027a04e0dd4045831b060952e68dd8baea96b04ac096830aa8af02fc38a80c728ae18b421285750ade18d445e8765074e503c813845b0b325022a47d405168951b65fb8ba3178a2fc44fa8bfaa8bf1ddc05f5457817e1c5406384e304650f261e383c90dc502fe46080bea81b))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb43b594290ee60ff43a4921b0ae617644528309034a2304a1a521ba85215e48e6807f118250cc90d926f0d1a194c053859d08664ae418e93dd28122ba49f38a2917462fec5958b0d27ea2f7aa04caf51e364ee45498b13169e2d7c5ab8a2d27eb149c23bc01108ed4f9e5748ae715d62a3c56b8e1f28ee0694182834511a22234a1d53dda8662fac5ff8bfd165a2f845d28b0f17f2223429385b719b23c4a95cc8c1286650a49cc93dd25722d829eed43127714ae6a149475111a4f7290dc579118250cc03f91cd2852345495c8ad3063a2d8490d888d17ae2f9c5cd8bbd27622f9290dd3e31e362ba45738aeb151e2b5c70f9455243651da9f1c653193e047401c82d707b20d14aba4ad396c250a4569888d17ae2ef432f947495a74f749ec8ad317ae2c845c285b917b54f76a1994291e3651d45748aef151e256c789953a95a74f6432f8bbd163a2e042dc8bc084d710bc1c28233117a09ac3c18ad31b5e50745b193cf96963ed47928b60a7835074a5953bba76638ae6d794b295a71e04a64878307fa1d24569893b063a22ac2d185730bb2170c1838309068a06944608b6316c238ac792c90f16ad38ae9fa8adb1cc62d64446870b1b322a4c516948695a7138c015900307fa51145698573114a0c1a569c9670af201fc569926f0d1a1a2c22d8f2495a723044b3874916c6120e74693b31e5a36aca718f230ffe4f6a135c42f070a08cc45e806307fa1d241359003085600ac271848307122b4c71585c31182357a715c787064a1d242bc88c11abe38ac937868d0d1600fc22d82c90b3a031606283d89abf4f049e993e327ba4f9a569d4290e9225046af85c311824e6430293d327b64f6456981451779357e3c387490af222ac1948e2b21a654843024483a00610ac01584e30f0e0ff419084831abe15cc44f85d92a0e08741f08f311d6e181a6afc7490af2473446093cf283a4f04731943328524f4c9f18d5f15a63c6c5ac8ae9111a50fa569d3db0cbe05145eb4483a88a250418383bf8ae622aa135c42f046622f43c2826b1b5e5074a06426b89060e14210878504660c741ba8ad304d615d41df930084d7120c1c2842106ea0c742488579010e00bc182826b04e25042241c785092222f42179429046625049dd8daf281a120c112889911562dcc5f78be3164a557c5a053bb885e08cc1fe8749281218245b088c11cc64eeaa04c8bd085e50a43c2849116c650741c2823307fa1d248e688c1299a3cb46d58f230ca64fe2796cb6115d22bbc547895b2a763c545ac442f870a08cc45e83fd0e9253442e9842f0ee21dac3b990030856137446094db281250cc329867b28f23cb46d78ea516c6518ca0ad4151e35514e6d7876b118250cc3b98749276a4e647528f3d282b548c5748a8f29ba3c4c05b8b3e9e5b174c78788c129b619ec33f803f0ca650cca04807f1dde3a94796800d276a1fac79781a527323cf45748aeb151e387c384950b17cd4e664608beb17fe2234a29442f870a174c787823329a20ff43a4842f0f06532449c802b09ba1b9446088ab061e033c0a7831d1b5e2d8428b9315952a27bc6c38b4a885f0e142e98f0f0466534445e83fd0e9210bc801842b0f0e1374a6d94090ca64c54302893d064a22aa302c8c11b5e18149d98e63282a5364a6a951b028a4f8a98ac5d300fe3bbc0069445262910be45e8785085e549c9d98b6328c65252241cbeb16f62ffc5f98bfd165a2d24aac8b90885f0e142e98eef070a174c787823329a247343c2848f090622f41fe8749276a53dc9d9842f118250cc73194cd2732536c32988f315d22d845478b59111a1c12217c8c128410e1611988bd07fa1d249d4842d0f021e143b88385085e50a4a21940d10fe089444c8bef17c62ebca8491d8a81b50a4a06442f870a08cc21687710f0a1e0445e952716c64ecc9d494b0870b08cc21687710f0210bc45e8749070a0ff4a21942909824ea4a0e88c12866398c5b094cd2ae65154467951d275a04641aa87051516321478d88f516ae198c7c7557591a255ce56d8a8f0a2d510ea148beb17fe2fcc5fe8bb717c21b9c30f91d8870b08cc21687710f0a1e042489443289222f40318749291a4ed41c2548d89223bba1c2c3fd085e2d8ca0e802d27520b74460864b16c20e1432994ef1e350e166b283850db908ce45b8232a7972d7c7eacb131f7a2d327a4d4cd1d522ba45ad8e1b94522a6c5ab8fd5105a386c9e38bc29c3728a47a4426da91a2eda119c77d0eca1ddc38a88bd0466109c13685751c364f2aa4ad49516c152ce7da8b4aa92b54545a553cb8eee18b4a14877f0eca55d270dd4950c5a50a4a0e88c116c22d8c5a58603a99a4f2c75443d3a83a50a41e9426d8466109c3be877f0eca1ddc45e826d2ae62304a598e1b0c061434a04956fa85255d2a53d56f17fd38ae8698e2b0c0d502633c94da9c3752cc2bc877d0efe1d943bb8749281224f40fa90d316c655dc3298b5f294e2d8ca668e1aaaef181c36d85031cbd55d65b0941d2ade2d2ca0e9514aadf2decab78b489c372d84a0e947116c6386c479557384da1dfc3b28777117a511aa59c77d0eca170ca59536b962a2dcc5bd8b7716622d945ba87f526d5180e126860326454e6672f86030076140c9cc556f91223ed270dcae92a2a2d9c5b98e1b15ed511e9da93cda83a2cbc5a58b6125d2) (ReplayFast.packedGroup 6 0x1a3401f4e1ba852386a0b9d28d2852194c1fa800b07fa1d2420f8417083605cca4e939929261dcc9d98e6327a64faca858ae9151e2a6c78a93eea93b05cc3a4957b005e524c3b98d5f039254aaa49d3dd276341243c344cb9b5e50cca14949d294e3ed4a49952309962d9c9d88b6ea93b21fc7c0870518662b74a4e889b16d648f459c557ba7ba1d248248d5f0f0e0c6479a53dd8a2a20ca95cd42927ba0c1c68a8daf257155ce5eb891917cd55365d18bb516562fa45ef86af1619504ea098b8aaa67519ca198b5f16b653b4a84c14516b153b65fb8ba3176a2fa4abd8bde9c370fd4005904916c60ff43a493eb15d22b9c5768a8f15ae29fc5b08e1b28664ea473194ed119d386e3a48b5707fa10647e28e1b17de3ee45d795091ba551864868bf7176a2cac5e28be928c22d1aa6eca8f15361c149f754b19d4a3c6a9f5d3b328f14f16a198ae915ce2a3c56b8f3117d24f145f34f319e623c4c5a153c597ca2cfca1a8b86a6674ea45b193c523032d64a798b609e633c4c8068b268ab32e7c5938bc116862ec458485450ab60d4214fc8b7053e156445e954c93ff0dd418e89ff1c57074c18241738d1a05ca2acd55907ee2304462829f0f021e0c3b587770016002403183fd0ab238ac218802b005a51140e9954b23013cb6a988fb515d22a3ca6e4e2b80c65564004800b07ee230414f88c50ab21dac3c1877707fa1d2471585d90b8622f424194b09c57018caac800900160fdc460829f118a15643b587830eee194c1fe8749117a38aa747cb79044a3ed2715d4b11cc62d647918b6115d23cb44468a8f239a4faa2acc76b0f061e043bb83fd127638aca248431117a535c45285a3289a00b40e9802b2752194c3a4941d16c21564999954b1d1e01741a285cf16b24a3ca049589178115660158653071215641ee85cf1e61535e9d48ce1283a2d847da8b7516ce2dcc5b78b712ae62da2715ce2b27e722f45b14e2b91da4fcc2e188a50ae63a8c5688e2aa7e723b4455831d283a38aa8c0d3a923022d429f0ce8d17fe2f8448e8b90a3031d245ac8e6316c24fac5ab8c330c3e2b747288b5c8ab33f149d48e6327e62b6c57488f327d24a3c9f58a93193654cc3ff92dd17b10a7e45b95590cfe230403188bd0ed619e43c187810eee194c00580090e922314a6b9181086200b40e9829f114a177c3628e8f07122d8cabf9582853f10c40158e6312720ff49c688ab0ab2060cac18323053d460645e876b0eee4ecc49c878100120ff43a485d30af25634372886923022d8ca6f8911170e2e2c5c08b8916fa1ebc3ff843d27c1537e5fb8ba317e22f14a6a87ff29be279aa6bc8bd0ed619e49d989390cfe1e0c3c087770ca6002c00483fd0e92535c362958d27521564ac08a8b0a2e2d822acd3b303023bbc2ac558d801215e445581232456033c0c154d7917a1dac33c93b312721e0c3c087770ca60ff43a494d7289210c4372802d114a177c0e98e8f0ab32d8c5b094e50ab1535e45e876b276624e43bb83fd0e92174c2bc86e510d246049cc876b0f021ddc3a4953115d22a6c9f794d7111a2d82a6bc7490f021dac3bb8a9b27de2a3ca6b8b60a30346049155583a752398cac68bf717462ed45f89583178956364888b8716fe2e045c488cb16f951962ad8b950b6a2bfa2adc5a70b522bea2acd3a91cc65194a4393eb15162a4c4d98c9b251e15142ac855b172a40dc57f528fa51e2ec2a43cb9b175a16d45825465a752398ca3293eb15162a4c4d98a2d290e4a3c2a28b52a8cb2e6c5d68bbd28ca2f8aac5c911169956262a2856914923494a88558786ea539c185830501ee0c6c045558597ee2e2c5ed8b0916863a24a698f04a9cf461ca7355618dd255846cc436d86da1b72ac1c7ff28d556066428d252a622e945e38bf320aa52444fb54b196f62ffca58834d172155fe49f867b07be0b2c01f5531aa6223caa35c43d0b4e51aaabec7a72af71ba43f791e0aaf32cdc0d98b1aa51f2ed45d38b93251e2ebaabac54513ed55ce3d791dcaabf2a6c68e5559918a09aa136d49104d955365b095279e4a2d8aa90cbbd17ce2fac9f792c917ad542e5f68bf9173e2f045ed8bf5299a4b2468e55079b5e398ca5894cd2a0e23cc112889917da50245f1550795d22b9c5478ad728aa4402a7dc7ff16b952c65f58bf928122ffaa3cd4cd11e551de6dc87ef1d8144268848384a8eb09140d15463a99a37da6efd4a528da377ca81543f97de24345f94c418f52310476f543baa9a2ecaa1ac35b1dbd50c6a888b52a3fb2fd45c591fd164d482e5cf8bed16122c9c9059486a85b22942ef8e8e81af0c2c06b8304a82b2d5c30f8bb0a8133c546028d98a7eb4744747521b97de2ebc5f695091c913a7690d94cd27663a7447a888f15d22a6ca3653e396a2223c5b0521b97fe223c5db442f8fde2d7a1c2d42d007d09ae45b8233117a018c1fe8749070a10bc13587710ed61dcc801842b005600b4271921b27c6170c6d794291d4a52ca9f1cdaf285215e4460943327ea2d8ca04832700f24f8c9378653282350549dc8b61165e53ec5a553e396c650cc6d794291d4a3ed4a0a93e316f150265af8b1316c22d645978b4b16ae2bd418a8f46a7eb23044a088ab061e2d7c5898b6116b22cbc5a5931f16b94ae67da952309962dc458a8b3116ca1fbc2c3521b8ee2400c215802b09c6)) (q (ReplayFast.packedGroup 6 0x4c042be47158c5e34da364c62d0aed13662d3894c899725c44ef82c2883b1ffc71843b1886e3f9a031c74907fa018c30484e3194a07543b287710ed61dcc7a49121085615bc2ba86350c5a4c8c00588bd11822314a14841d092236bc265944b17ee2fec5e287ef11360ec2248c31d15a1107645e9429118a23049cc841d1b5e132c9e28bdf178a535467d441d928234ec68a8ad2876350a46d78fb5294e2de45b3841d16dd075645b81d48467224c5a841d5917a32940ea806309c608cc21893f90f0a386c9d484910c120ff43a488c5276623041d884d912163384a0844d98c124ea49d983b11cc6512c6f48ae728f2136477794a2876350cc7319421276a53346f48ae711ea5354a6c94f129a6531c1d89408846722dc45e806309c6075470d88c5046610641fa80090e2a32941fe8f2d11821b243288e9d0e6a0dd4aa547358efe529404694e516c655a439a85df03020c9c9c847359ab61cd2364c631296a1b2274ec6091d3941260a592e69d3b4ed45b18b612092550474e888f1d4e2da2824d4cd27662b6c56a8a9b190a504c70e8b4a9e5b4a542cc8651114a04ac096830d11821b22747cea716c504fe31886d10d9e04fc0174ddf9756149c5c94d5f921a2d8a39acbb51bbe156c5e2448397f22d0c83f8b8a84d7500c39a843d173d075645e80630c5a18d49808575194a138c1fe874903aa120c89093231182231413584170f0e357c19081c90611120e20f955883ab018c31686350aea15bc65284e30c120ff43a487770f065324890800b26462304462904927c24e640ea8ad10646120a0ead3e1276636bc7478f2d11e20752824d3b31c7e2d8c6d793ce9f731b9c68e4e8fa7c24ecc6d78e8f294e55146998daa9e931d943b884309c371ddc3c08430994b17fc0314c9f97f622345f3497396362ec45d68b7f0b0e2cda36fcb6716de2da46c58b728c0b39a459b8893167d10765b592731bfd0efe1ef88a107b105ce4478b5081ef30148fa40c58b762b6a031c06307fa1d24aac800900160fdc1fa88c1116e031430388c5117a05cc07b83bf083a4ea430287850ee24fe432594432766503426c89ff0072386a302c8bd07fa1d246099467007600e4a8b8833194a4ec43b9933309b351649d7441da8520fd41fb800907fa1d2438a84190eca107436494ab0c96539cac380392a2e32949e98e1b1f8a4ecc7a493d927b62dd45b38b6f23ce2da21dfc8bd118a181c08e8de1252a123c26e853f289200ec38a87650efe0404a7383bf083752949da9568877f24f44b988a50dbd03de0b983f7117a002c4628607001204741fa83fd0e92107c20b93230836136430287731abe0c844ff80f7005e0724a95830912820efa4ffc1012816461c014917c8c0b4c8c3c38605007600e441990488c0b181c3a481012816461c64f85d9113e22944b992b889b3174c28686dc82e70fdc45e800b118a181c004811d07ea0ff43bb87810f061dac0b98c130862512407b9517005a32940e98b6302922d8479284d9288a552c9dd44d98e921ddc3c087830ed64ecc5b18b611e4a24ec26c831d0612552c02e83451f8a4ea45b08b59251e50245e08bdb0cbe562226cc38929ca0f74452832729ae3c9414fd54d168d052649c814882e71dac3c1877707ee22f400588c50c0e002408e83f507fa1d24991841b02e60a7c9f0939909064eec1b6c5d923990a7e3c1877712763e5c4ff90d30af222944b983dd07c209cc01741738ba60db2062c8bd118a0a7c32995591182002c004806307fa1d240628173285213649d486050ee2510ca0e8fb916c118161fe8749086218143b99333a852519c90d93a9283a3ee6a7794788c0b50a4016802b0e92074c7dc94452a9618127dcd42928ce486c9d494330c0a552c18e83451f71486ea1994ed17f53ee69f394551e362b6c54793b889b30ff438a84190eca107436484d929562d2c75394ae8d931d94a55877f28521b24a528e8f110222647dc8bd9175e16c490d4173818a194c005800907fa19e40b9936b09221e143b89333276a5234a0853338ca61d249998eef0c094dae9d4943307fa1d24218936b0ee609b49fa8ae928b64faa9face6329b94dae016878703a64fd49da936b28233a945b18b5f29ca51829fac02b27ea5114aa59452a7eb1d24302936ba85a3bba0b9c679018a05cc01e865300121d2438a84190eca1074136853f26d64ed4ab8942d2ad94dae01e853f0efe007c33c86530e921d94136803927d62ba45778a9b12b651b4a08941326d650b45a58ea7069a520c45086cb27e9520e3728d3b02be3c1c1db536ba8da4ecca52948f016e4daaa08c67909b255c212fc31d060903160b98039007a194c1fa800b00120ff43a4841f082e106c12f94290d36170c72d859d28221dcca418941018a0d141ba9506a907385405340c580720c9416480c5014d50462e1942900721d243c394830c0b36bca19941116c5097e0b9803d082e106c29f841f0aae00e432983fd0e92179434f86792926242c450893d273252743b993b327d6537c3028ae915ce2bac5478ad71c3e097aa4ec749273219e434f94330aae194c2f28787293a52c45748ae715d63a945478ad71c3e548c5fb8b2b29aa2e3c5f48eff17f5548e3a4825fa83e5154744921d04be2f9aa4ec6790ca6514aa49c5d32b1a1b920b9c653251a4f740b98e1b0d16) (ReplayFast.packedGroup 6 0x22343d787ff180a3a249f08dab25322ba4aaf8b8084c722645cc898f121e098a744c7ff0e921ddc3c188bd0a5a130c5ac8e6310c6301479287ff1132520418e921d15323ee45a94c0591322dac68e8a9d15d65462431cc55264610cc5ae85c3113222343d787ff105a347c54c83fd15ae468467f857b0c12015492388cf245624445c244c38a5a22f43bb87810e924ea42618be317b22fcc5f68baf173a2fc448787af081a4b746028f12898714b42618b61032b1ddc45e878127c2513444c94fb2752398c3c188370e92218ca578ad5190a32940ca8b9f2a6e46ea0cac899032a2dd47448bdb29a64e22652cbe529b246ea261cb610eee2d643c08b4f0e921ddc3c188bd0a5a4ea43c0886316a2398c2068ca5113220dc5ae8195881a1ebc3ff8f1524fe2a2c5498c33086610ec21b8c63187e28b456e85991b4631143cd92d90b46173c0ca8b2116de130c5814ca58eee4ea445e874916f63c7478b8be1152630cc30f85b119362b742b288d700ba0d141a994cb1691218e9d493b310c64f9c5cf8ba517322e6c6529569131e243c94853e79f8a398c9f38beb177a4fa49d791eea7cf4ecc9d4840d27ce4fd45e08bdb29ae52e632f8a6aa7eb4ea43d787ff27ea51f456d9555248e2eea9f3d26115223c5a431d3b31cc62eac5d38b6917262eb45db95590cbe29944878e3715ce4f9ca5c452d8a5a18b42e986db0aee218c031452d8a5a22f43bb87810e9255c45b98be317e62fb45d78b9d17e22e242068911069a5022ab8c52d2ae155de56d88d0a9f74ea45da8b7f16d22ec45d68bb72ab253eaab8c777275222f43c0874920024a542198b5116c24c56a0e8b59262a2e7c5d28b7d16ce55a4a7dc7af27e3244494c531596b22d74206941d0f5e347c3ff8b62a00353ec5a9452daae21ddcabb87830f021d245a985c91df222ac1878b6116b22d4498a8b4f081a4fc2261d0152002130c521852caaff116c0ab957b8012029aab8c7772aee22f43c087490b0255c2abbc62d0ba607d42bc8eef0aee434cabb557196b653ee9d493b31cc62d8ca7d8b4f16c2347454c8a8d0a2e2d442068b58aadb2f1c3ff8bc0a97316049d98e631a3a2a6454e8a8d15d623d4a5c840d1e2d55a65cf87ff17494fa69f48beaaab32ec43ff8bb6aa9b2a6c68e8b4e840f081ca7c553d887a49a2a9ac34d1b823ac446a552b85be225c7de895b1115548e61f8ab2a4f7187c93d551796e62ddc5ba87ed16ee2c546e08b64aa0f2dfc5998dd515f153c628784bca9df2f6c0b68b08a9db2efc3f68bc283b300ec0ec4e6d84ee39b2633cc6701e1539e5ab8b51165e363c57a5213899e484aa6fcb3f0dce2d0268ac5130a1e3452418c03b007220c278cc6ef1e3149ce90c88cf11a649cc3dc834d17190f0e18c83c2a9bb2ed45e28dc5168d47ce8f98adaa7131b9c30f88d315b62a3c9cc8ad513e229342d8840d18c247742b185650f8a22242a4833d067604240c89388955f2e9c5dd92dd17891ece3d98aaea9af50545fb54c796e62dac5b393fb13ed52c65d78ba71f722e4a1d2c03b007a20741d28908a95f533ca8e93ad282a1ebc8ff8b7f25ba2e12a53d3e511a1500e6328b2e8e6b00a439a4d5b9746356ca01549d8d6a520aa49cbc52aaa2e046638b6aa91f500c5d1548d81420032a41cb85198e2dba7b3cf672041283e50791baa8db15147c5cf711f1551860418f0ea5c34b84980545b828a2f72a2cc123024a0c1aa29caf715f2331c5865449976605145da5443978605145e2538992ca400680093891285406e0ad901aa53f0b7c4d943df8596205494f439f8fba0de4475436b86d60e7c1ef542d800e022aa08cb9d1d762e7a6cbc2df035a50446cb8a40a8272dac16f8b38a1a32dbc16f8b3c931f2e5432f8b9884c72e7c3ff88f304c6521204dc43d0c124c0412a809b15d22b9c5768d2915362b5c53f90d10b1e234c35a880b026a044204dc43d0dce38dc47988f7200a202c9f3896b14ae29e44c78f9f0d6a026c0b48f8ea7cf2a3456b8da120814eee59890f11665487e21e847aa08341049dd44b78a7212da60fc9a7180a1192147c40d0dce198c33285b127ce187c8ee828f0f8a2b6c5478a4d183d0a3e37384650d9225944b8880b28222a64573921f051e23d2a08c40d151a323460f4d958aca158c0378d94a81b2d0c1a98b74a0831f14820540b96e6331c5c4540396ce331c5be514d862e28da6d8c3952299291e0138c23148e36c29fcc80908821cba6d8cc070a5636c2913d0a90f8a489a9f3c7c32732489e6029226a79f42a4602922ea78b34447c788f6a77742bc7c753b9948614aa25bc7cb00c612da917c7c5245d4ec60f0880b243d484e2698704896f1f2c25b862f09d11b261b192128ba31744364514d86be45329ccc40f0f861c1280bcc9302d61aea7e7c4f7202d098e4798ae7154e2b5c5748a8f252247d478a8d99188a133c131811909ea3f3c80b521d951a2b5c90e519f8c5a467a9b5c1b323e946c601691b0a69f01fc2be5333aa7a2cc295cc34d269d4a3e040830ca30f1bc43974735810e1cd2796c951148e3cb27a4c35305be0cea733c1e11ccd3cb623c847b099214b2769c16718313a76316953483ab1c440ea4e1b8fea2d6a6f4cad71091356e6528ba29a6f15145a84d359da63a1268ac3fb001932965c9861f17312b4e69a88f48e6b))) (q (q (ReplayFast.packedGroup 6 0x1d34587828f251154265be8af900da40daa79cd311619528630488372752026ca5088a9061e53cc45385cf2a2e5074a845517a7c22dcc5f88bf317b22e24a8d8b07281644dc83b55098c1220dc45494f31cde229c2e785e516962d5c18793e127525424190934f0dce542ca01cb6318cf4f847538c67161a2e3c7f58b4698cf3a9ca72954727ca2b6c56a89e913b632144f8854b2376401447a833b067a2cbca01880b00a62b2c633550b976a2edc57e8b7f166e551c89b90b8aa134ea45a88b6316c22d647538aa5169a0d349c48b4ea9e72d2c9d994f2a9bb4ea49f093b329b953ce5ab93e1275253769ed84c396c653649f08b6109862d4c5a68c8b14c1536e3a6834d271153665da8bb7174e2dfc32f9288a7b74f845b98bf117e64f6c9448b88a9732d8c5a78b5329722d62a50c6092752026ca0e94a1061e0c74192832729ca34b45ab947f1cde229c2d18e54a943026c454507586a6373272ac29f290a41d45bd8b71121e2a9472a5075a902243ca50940717d62cb483a8ba4a8ff5394a428b6129b24fec598947f130a2bdaa6cd48129a7243c5b14d2d96e634b45f854a186a6501aa42cbb516d22edc4879480813722dc04d53cd96d62e9c5dd8b81279a2bfaa28cb4d123e2d5aa10cb33123e2cf2a00cb3f0f4e2d0a9e9d40117654f3648f8fea996b245c65a534f970e2dc459f8beb175a2f5c58283931fd544ee5a08bd9160e2e24a8d8feaa083287c2b14e55a0821b9c7da913b16d22c545b3947f16de2bdc20686af11123952940cb71167e2fac5c38bd71cd246c648b801499cb2d245d28b2d20aa33928afcbb71756245c5bf5041912a224c59b423384662d62286c50d29b5026e04d8b5a9d730c5457a41019d72457a04dc8bd20821dfc0ea8101013646c49f4956ea3632d8408090410efe026ca50941d294a559a89dcb3122762d2287ed07d1a3942d646087e2a04b42d45ac4d5f913a4a0254bcca517d5180e16f860316462fac48680348c071b9c0a287b9165a41548128de489b72d845af8d5f27990fee5fd87f517fd0f4e5f387f517d50db649e83da84c72de45da8bff040f2f7c5868b8f168e53547f54205a9ba2c320a9d50916c1040645e8100823b55345a94101a1fa081c0ea93e90e6a1dfc3be809b04c64d3c2bb88a5113e46c401781530c0e0474080838700760c142a1820482a7136c38f81c7096a003208ec11d0c0e040401c815305ae0f82131c749040e1dfc04d90fd03aa4fa4a1488c116c250743be9301039e46c438f831d0f4a2d8c1e9932316be10cc5ae86031bde2a5ca8b4207917a0fec190878521fa026c3a4941d11821f8c03193e904c6170c8d088ab0c664c04103894084c750a473185e52a42542c9e99421299a098c1b69442a8432ff45d28bc727ea0db21fdc8bd07f5180618e8e4287f743f404d87870bae1d2446087e300c615dc2bd807f28420c745b0863328420dd49808e63283a180418281a5038600341fd843316be4fd43978a99151a36b45ac5421a30250829fad4cd0fda2fe29f4c62d0ba615da87ec8bd16c243f446090410efe1df404d874923cf2d8ca0e94cd23ce3be494a93b508662d7c5ae87a91bde2a7454d8aeb156e3aa4a8b51e7a8522d3c5af8b5d16a2479c5ab483990721cba87ecb61118241043be809b16c605cc5a793b3169653345af94c316a62d7448686ef13ea2a6454e8ad7154e2bac76f90fd0f354f9ea0c8ad0a5af10345d2427384e209cc185527f8bb63bba915c91b23fd42763dc8145176e2e9484e8b90a4174b5c467515f96364ae45bf50b5a9e62d8a820cb6120824fca84ed45114e5410604d94f49d9f2f9c5f28bd7275a2ef476790a29a5b2fcc5ec890f1f69026e460809a931f021419185d9213923be3738d2d113210f4942898f16362cdc57e831515ca27ac4f28a9d18ae23bc7dc4ff1969e2d4c2c8d28516a106562d3843d1d4e1b9c44c8af522be289c5128a2f169a2a346468c8518c634944ad8f07279e36847f8859103293c562ef8d3a9d130c741ba886281c324e43c08783003e0c9c0c085df01c21b8c8e881572a7134b658e8ba715fe2ce416f83531a130c546e64c05836626cc5458c60931f169c2d78afc90c71034183830500ba06946844861833a0032261cb87275e4a2221dc899087a34b2146c28d1639065644c86e72762065421d8c18832b226439788091831026e3c187770f021d2473188bd0136242c44f893b10c224e4031819516e62c945f18bd917e62fb45ce8bf1171222343d7834d1b0247fca048b4115c210344ad8baf216a3004583419596c2026c4308063127224ec44f890b117a1ddc3c187810e9206542bb857b0c1201742618b2d174a2dec5f58bf91e3a2f845c88e5122ba2b6c5a4899518022c3c00885b7062e14b60b680c28987226429684c3111a533c56a8c8529c61ffc6d544c39736130c21e8bbc8a5b4c8c21984c3111a533c56d8a9b105a2d72261cbe5290a329204dcb5b16c222f404d8b6286db347490e8a9881371d243c087770f0622f429684c316b2223473185e51132218c131898f16ea2f045ed85ab0cbe243c71b809b29020db44878bc10cbe16ac21e8b2711322234584920b18ae102c5458ad5215241048578cfb12ca2ba46948a9b0b1e4ec404b8970931f17943a487810a5a1ddc45e84c316b2398c43182631132) (ReplayFast.packedGroup 6 0x539445e94a51f322dbc5b593fb16f62dd44878f918cbe3e427cccb53013603640b994e5117a24ec90b94a516a215147cc94a527b63c947da53db92763c327cccbe116922fe430f86ef136629246c78b0f064e22a20b9c17316c1106e2ef944882e72d2c5a680d91f32106c45e93db02e623049d993b516c6533494cd4c325314f6e45e809b1272414c4609315169604765a681730cea2d8c9d98b5316a2151408e8b5a8ceb073419091b2823b3c1c33a944516ba2d3c4438b130ffe1d5408e4675872624441a68a0915b62ba41da91ff11ea0aac3d28674a62b177c19188ae88372d349ed88bd08364ecc7cc94a501364c542ef8650a7b752947cc809b117a4ecc9ed5449865222ba3e6c3930f994f6e49c88a70bbe2d3498ad4e516964f945a88b63165e4c5457a50539272458a15dc34705be15142d2816d00da0c4c7f5834f20a60e441c789e513da337c6928a7f140e3a5c1de8c070576324a7ccd3db16c1050e21e8545113a27a469489db05f255d42c686f10de6019c0a18f98a88b276c3778b5ca807071c62653ff865222a29edcb4b117a4f845a88b57111e187c5a68cc715aa32145a98a6116c54e266638b4ca5df43449f28b85167a4c545f0528397562e9c5bf8bb7166e2bf41c9907da1723f0467d5075864621027f8c3291081036606c8b6098cf169c2a2889d0dce41f2552c93d0bbe3eda06ccb5916b603645af814527e51f361a682df098517769ff814520a916463dc8b5e823f10cc28c849481b3047c9d4809b12724bbc1878b5101b24a0c18e8325064e32e45ac94e50b2217745b593fb16622c5457b8b670ab60d422c8cbbf0ab616422eec6e70bba2e5459c90751639177690b855b271116465df8b41164a2c1c9ed8b9c81b3047c49c809b01b2088e2e488a6832b052c0c140d996962d6c5ac93a9023e4bbc7f88b530dce485c5a88939013615140ca832329ca290454c80d9169e169c63340d9927214ec2ee86db01b21e5c24d83f529a106562a292171272026c74a82230ab62d8c9c494e506422d3c5898aa50b220652111c9390a761b8c36d81270e2a060c01d8039044621d443987cd10693fc690b811f25de2d4404d8b53275224e42d185db0bbe151445e8b63271253941908b4f16262a947f88194a7b715141a8c31506a13fc65ac8ff116c54e4e6848b1c999301b41a982df0a8a26cc5248ad513ca332491e870305f13b6e169822b045a067497b81d707c609e476d53898dce15145208a9918ce2d3a98ac393098541f683e8c66a5df047c04d92ab927222a293bd0bf0237046c19e508fa11e2bda736cb73175e2f645c48b4129ba2c1a72ac661180d047e45e811e988b2eb46228bb094c70c3c9d4832314c62d426b2cbdf17ae2f64a2d8be0823f047c5ad4d2da2a222147254d0d97fe2f149ef946c994b173c4564a978bc222b208fcb61023e4092126d4491759047e5ad8b57283a2d84126811f27c22a5ca6c861f24ee2cba54bc30f27520c8c5a88b4b14c72d8c30f8b4d198e2b844ad8f4515e9130e189806d051f298c089424d96ae2d6ca0e8b6116c6130c126811f0136536445693a927c2187c2e585cf269e0a3c5998b31166a0e4ca6d44c3823e4ea49d984c32aae4f6a261d3b3049a047c9f093a909862de45da8be917fe2f149ef8b8f168e1b9c4dac54521e211267b88ae6849b047c9f084492752026c174824d16e62fc45d78bf317c6555c5c4951b28162b6c56e8ad5151e29345548c8519f62efc45688c10b46172c2e78c711cc62fb45ce9517160e181c3d7840d062e127c3ce870d0ac608dc11e89b4849b047c9f0844901362a5c45685cb0b9e2304731944d18e2181c12685a123f2069444c94fb194a2fa4a6a8ba317ee1d348dd8d0d18c1329644c93e1275252bc56a8c85194a4ea4a7d861f1a5a35945b392ef16e9359630f834d07264e24aa44d2d96fa4bbc5c54c7180ae0c1c18494451cd92a5e5b084c3aaa24ecc08f93e1106e130a08fd3a9013624ec08f8a97061e0c94193941d1a5a2d5ca728c71114e52142d185cb053e187c72a4c71a90a2d8430f947e98cf151437389b1186610343a68fb927261c143f592aa952f026c638411f813631ca02bc057023e022a224d41d16b611245ab4651865222b2224cb4b0136542c456830f294224ec48586092752179422494812a1249dc1948b4929be319a224d4030136542c4568599294224ec485860927520c848d78b51262a11246b2879709be1944a5a81a511822d84a678adb15aa2a3c6428b5d16262a5c3a791f4a62b166421993a9118251345b09315299e353c56a8c851949542ea0194a1121618242e5950b16d22de45b88b6725de23045ba550b96c62d645b094a11276500c2e58ea72a16242c30493a92a420d34aa488c1271355a43a69388aa432df4977951991822e2aa85d4a11276536646094fa89872d2c9d484c2a80720dca50893b2752182448594d928062dac5bd8b7916e2197c6458f3ca9bb0b7c84754038c12537293bc30f27c24ea42f2950928062de45b2954506b62b6c52689e922322bdc19494e524ee0bcaa01d509061e4f849d4948106524d3c3739402aa134f849d48b69290a0ca4a8554d9a9b22da2147d3e1051e2da45bc8b6515ee5514a45cd0122310a3e9f0950b051e2ffc5c794d529150a3e16f954515b62934a84908f15f6)) (q (ReplayFast.packedGroup 6 0x4d8a62bc89d18ad429e48c90a69a1b225c6864d95912e3652645c90f19151176487845c8f9b22443e653d19e4254529dbd3b727a1319e4498c669db724fc76d50fd913a43f2a36c91b2a6949ee447927aa8474ecca114dab91da36aa9a2c91d26893f2e2a28fca9c33226c70c46f191321bc221dc5ab08754fae47693eaa8c32274a3e5227911e489aa1cc90f28714f3ea529502a74722449d148cb911a232a67cc74f19f14b7e48792dea3a719c48e95221921e48827b7c89b1edd489648f92248093226c0244d8b8b62362a695c4411a5538de44c8e3681c30384552426b913a09aa317c911279d04fe317813ea8b72444aa4528992224a2299ec12b26794e4642093909b071d646c14d1992263462945c91125154a164479284895322542544d81912a360230ec5a50c39513644c945aa7f3226ca26434f912e0d3a6afc8931abd0f7e36583dea763226c9fc522f911a48ba4f3c89d13cd3ee644e8fb8a7331d3c9d8537b911a4e62364c8910d913d6e4498f5aa28b223c8a243518b6a0d42982c00b26f5200e37788029a3b227468e52b592364ad28a9c5b322a54afe44792bea4af243c92b527d8c1649f2958c93f25614bc617192f08edb1db4982524585be4912530c32d14c1421644b90848bab1754a304ebb91323aea9fac5a72ae94d9639193f48ebf09ec3af52ff8a8e4d92976c4e725d924d62d592fe873f24d41cf542b8c6a15da7e7c4c51f9d46e6476942a8443144411051898aea46e2751c8ed1d450fde1fb91889fe709ec7f94a7585be225c30f8a751c111fde3fb8c06a8b70e5440588faa89b197c75d5445808a0902a17ca752a8900d645b80349b2f1fd437391e10f761ef43a5889911ea2ba45738a8f1b2e3182a10d53717322df459a8feb15f507e61c98e1d03f2498a635c39318d54f4e44b8f70a79b1ad457a93c182da2d32999cb851716417c5be52ef87264f4a94ccb4b283a3ed490fd21f165d49c644b8b2ea43f225c5a851e79e0e2d328d9cb571f6a244c5af505f8f4e4782811c8751df614f27a2cb81122e2eea76bcb3d1666245c5a44e6da8422d12635d3cd167105ce1a3929f13ca0d3a06ccb51165e2d5c8118af4806b026c0b980350b9232e445388ad121624e406c832111822c4c5b08b5f16b64f8c3a98e5c844b2ffc112949881b305cc01a85c90136229c49c890b115a32e445e88c1283a529418780d906522d8c635949a81b352945b094e501b231ae5a594cd283a4a645a640d9976e2d245bd8b0f285e49c201ac03501b222f4192831d141f2d84a938207a94a4f020bdccc7226e3d1206ccb61118222f45a58b5b16ae2d8c9f08b510c3e223c36f40c782f62eda01acb6116b622f406c81730136031c4608035115224ec45685cf1e16007410391e70f3f1e7c3aa875116511e7e5d087531631081e85781cd045a08a416481f0818f2d845ab8b4b013603640b988ad0b9e3c2c00e88a9121600d445e88c1040e187c447879f17122fcca8d8b072a2e502c1a6816d062e2b84592895b018d1e7e04d80d902e622b42e78f0b003a22a44858035117a2304103861f111e4fcc36fcb5d11321ffcaa48b4c840f2da45d78bab16fe2bf45db8bb12ab222641a683931c3a05b45078aef062e256c58d80c78772073476b403596c205cc06c809b1152081c49d8ef71e162304a5594cd075e529448588ad0b022d4463580c716de2f648688d6917ba2f6c1a988990ea21ea43778edf188200d47598adb047a08ec11b82bf13b6417c4f040c78c3e52949e480c6840f05cc04d88a9121622b42e785a30bca2d4445e88c102f61b7c1038b788dbf05eca528e6d11321b7c5b792ef16051b7e0bd88990c3e551c56d8add15aa2b7c5708a4d1552321453f895b209654c4ac286650dde1ffc99986df16ca446457b46df990a23d494f83990a92301c519905f047a1e7a0bdcb9116922ffc5bd8be129ba2c3a0b9c09b02e605ec36f8f91927a32ba36fcb6116a6487c04d80d902e605ec7c88b51111e0c7477b942927b62d7c8d98b6f2a3a169432f88410dbd46ce5ad809b02e605ec18e8ef71f2250a45a8921f16be223c9ed80ad27660ebc3fa944515d22b9c5768d2915ae29fc8498b569b3b15446ce50af838e46ca849d0930c3e169432f90af1ecd4f6e5ad93a727662d7c3fa944515d22bb453f8af516ae554432f929ca43f026c0b9817b063a3e6677b8b629f23026c0b98c7302f53bde49388a892bf38246808dc482f752940b980d902f62d844608b5316962d6c5a894e5165e151404d8aa5127a485c1a98af516ba1bbc44589ef00423c3458946f18ffe443c57388f482f72d8406c809b1f3222f4a14817b16d22dbc5b586f116f505ee5a980d91f3222f4a14809b02f62ebc5ec86f117e505ee06c8f99117a3e44a1494e5242e52940b9809b02f62d445ab86f18b4a151430f920320f629920bdcfb503e62f8482a8bb7277a2d245fe861f1c122b6c5268a2913b649846e28db3203a1bc437983fd161e01744a1871912be2694009817b1dee2e942938751243d3bde2f08ef69f2350a4a7294a527b62dcc5b78b6b27f62dec7c88b74a7b7485c5a98b5b285252949ed8bab176e2cdc5d98bb12ab229941a98d331dbd4f6e2a29429294a4f6ca66944515ce2b5c88794d7297951165328b56a7b72f84a178bf90dde49ea7ccc8c116b6) (ReplayFast.packedGroup 6 0x34a44898b370b4a52945a390930c3e4a72664c8b7294a2d1c45e94071f6a1e0c76a4c678c3e4a22394cb4b0e522d424fcc3210f0a22a2477c89316b1232e2d2861f0a8a223c6638adb15be293469489db14fe45146d9835905ce0b9483086b5128605b44be8070911705b47f14729806a22f445b93b30ca62d844478b4d16c655449444603a3fe4e8446741739dfa05ca2a4c181064e15222b0c3250f0a22ba2a4c5df23a112ce63a93f482e700d4a69867d276619ec33f865302e62ebc5df8b7317e6225c2a28f7115ce180c259893d175e2efc2a293b3112e2dcc16f89b313ca277464d8353111615242b08b07173a01b4394802105ea1034592830f1bfa2f8a445cb7306a6225c5f982df13662b547b88ae717de50fc91e8f8b11a61b2481988f709a61fec7c74603971243c448884b3916e2fc21f9c783289105ce01a94d30cfa4ecc33d867f0ca605cc5b593fb16f600fc1f988b716d2225c5b582e909662d9c21e85a729ca432a259cb7916d2225c9fd856116ee24343fa88f315d239ac4ed43f396f62da42f288b716ca09fc44b8b791222180c5b3843d0b4e4fd48658d2b14ae34a417082e3191a2ba490888f71d760e5c4a88c071476251c25983ff07e5180e5b28b791222225c174888b16ee1fd4479860315d1222e5b28b79112e0ba46a287a518762b6c301d4e513b505ce45b81728bbb1e144534173806a534c0b98b608ac315243c08cc882e70ba433f867b0cfa194c0b98b51294a0b7c9d985e50bba232c661854513ba284c9fa856118ce2e822b0c2df198615144d88a9d111627e44d989e515162774509835305d2176c47787490efa1e143018bfd16522f9c9d881b321524deca1e82f9210a25947c78561133a3dd419e48ef927a2a9447788ae99872f1c4868bc298cf24345d248ef85d20c945af890d1985232e174817316a2529416f93b30a923b243a487770f061e044658c671779232e1a982df05d2232c5e388ef1729232e2a288cb13662bec58c89e500413b2616f93b319922d4c633c5450ab6372c362c43d169d1776174867f0cf619f4329817316a224f4a5293b318ce17743628edb1d9242045de877f28e142069d985452102169ca48947f17413b26764877d016e2faa76dd3b30bba3b6c3bf8785177a156c84046c5927a4ecc5528edb064a22bc36285db003a00fc16483e119da08aa840c2df0a8a372c21e93c728fe2e9276dc35305be0ba405b8cc3a0aa330ca2045dd85be17744d98a4115aa2b9c70486c9247a119431387b9278a2ff2633c2e902e62d44a5282df276615246338b530a8a277450993f51db61ddc3c08b9a9db733249d985450ab629046e58ae7087a2e9446094109993176c29d9169003647222a4caa503020c9c2ef94d90a91319e1a982df18ce1e0c3c08cc915fe2c746848b9499930b7c2a2855b1b96332421e8afa98cf1bec1a982df05d2319c01f8aff1db62e5400e844927253b6e2ed8d4522d2420c3d295031639319e49e82df0a8a319c4d98a4115aa2b9c70486c9247a119430486270f4a3b6c9e28ba49db724f42ed853b2326521484145498f06007c8e84449864a3b6c8b4417385d2529416f93b30d3e179493b8173178e2e045e2928907260d1c48886270c5243c45748ae713d2276c56b89f30a9615242ae90bf06760be44b48191129505ce9d98545089205cc8408b8f17fe0e4c7b88ae711fa2304a3750819216151416f835313ba26cc50989e527ea4204ac58ba520ae2faa840d58b136905ce9da890b0a8a0b7c0b99081171e3dc44d98a5713ca4fd43928ba31d922caa840c5df1216151416f8353119600fc4d989e5210224445be87811a8a3b2445787a5162e540e1878a84a1032e445d287251d922cb20b9d3b50a8a0b7c8408b8f02e62c32840c90b0a8a0b7c1a988cb136627944da891116fa2be42ed806d05ea0c3c84049b597220d3c58744498a8a0b7c9d982e9136a27744d98a4114262b5457393f5294e00fc3d295031a8a11245b14d4592721e0429d8d44aa072df48788ba4a4ef0ba4a5282df16fe2edc5da834712224a241c9928b21e2134c5738ad713e649daa69d4d31dfb2d6c377872a9dab24ec19282d31dfa1a6c0ad8ed4a9f721cc743ce8710d9537e6f28b28a9bb244c5ab54db9fc6233aa69d4d3117a4ecaa69d4d31695536619385e12105534e45b88bd16a22d4c5ab8b610a8a534c53a4449889254faa6ac31315e953461948dfca9571fb45d84f459e8a2f1a4dac897171e2f144da8bfea7ff24b43c193fea9431e042f08e94a93313842a0548587aa21d2a3fc7f51f1551f63de81b518bd508e48e8a74802f225c00b49a38a8e268a7eec8971fb913fe44b84fe8287169c0a142bb912e0aea261c35b098536c64888db0a6c724749b151718e9e45c2645c88d19154edea4893b69d1b23b4a114dab9d1a36aa7e5c5a51f953bfe3d38efea8c31d34a305227921e489a465c74d1195474e44d91d2a443223c91052258b6e4892695c89d1a5518be446862ea86b246ca1a461d9226187287cc91521f14e66488922e9f731d347dc536591324e628a2c5a522891ca644b87288b8b0c7c2e24c598a8e3162667c83726c91d7e7f9875e802f0c4c00b44ff89fe333a0a1c89702853d9e2d28f668c0720dc3014f79912e3de215dc91f0575130e44784c29d13224c74453638626)))) (q (q (q (ReplayFast.packedGroup 6 0x2d3c5ab9383213a540a9c1c5cf06463cf45768a7f15ce2b5c5748a4d27522d845ab8b510c3e16c490c949d081a057c9c1856494c7454ca8485cb115a2d8ca0e93a916a2542c9f0945316ae298c2d98af6aa174f845ff8bdf161a16cca295509a75250749f08b632a1222b42d1950396a2514e79e8aed14fe2b9c56b8b4d16c22d5c30f950328a554269f08b612a122d945318b84aa1350745a893e116c63cf45b08aed14fe2b9c56b8b5727524f84531909d0c3e2bdca81c16d29395296a0e80131f5622dc9f0867d118a00d43298783191253d419085cb003a33249d48b631e7a23045738ad7295e2d827d5c67d118a00d43298013116e50749f094a51f5652cca7ac7831f293eaea5293e1018e098c5ab8f2315ce2b5c7d59546a5bb187c96e4cbb868a32eaa69c87510d60a6c16a54918d6a05b457a547f8c3e51fa14fcbb5161a0a7c5a38be916562e8ca42c88906a1508630f9484a75b4ea446988d129ae1ebc9d651dd96a22d6c5b08b5916ae2d3c79991dca5bb120c96e9421170d522e30f8b4d290b2bd4597947fa91641faa10c8cf20fe120c3d78b3ea533009c50d8412a13b42745c985b315f542762d885b715f918165b08e85165d004e5b18013213a1814a0e88c5006a194ca2b8f3d15de256c5af942116b20514805509d96c619f45af92990b961df484e88a6909716cc0b686b910960eeaa38c49b093213742a05299918a004c3029457006a194ca0e8f3d15de256c94c9420a8df21342938b56a8432f645c4951b164a4c5c5835299918a004ca2b80350ca6507479e8aeb1c3e1fd45a7945716ae432c5a69271857a2c4a8a9c3231949181633e85cf0c0a34ec84ec8b712811816462801328ae4a62009d41d118a00d432994570cfa004c2e58cd129ca42745af8b631e7a2ba44ca89e915364e8c8a98605269d454e462867d0026172c668909d16c63c2c18792708c0b2d443028a5d086616740489152a7472dbc5d58b8516062cf41a3834ea4e3515c5a89271169a53945a58ea701b142763c28f9586523292009d457116e19f446280350ca6004c00e8f95118254ca7cac941283a515c3bf8d971bfa5294063830f16c2517c5748ae713d22b5caa28b2f2a3a31940fd93a2802725040f9941d28ae02b42e7832929a234ec4578d6527521d240098b7b17e62ff45ff909d17d5365e3bf83211991258ea108b668c0b51bc5c4426197ae2f745cc91a317b5004e302801316ca2dfc5c48b8d16fa2e1c5998ea70b62365a009cb5116b62d7c3fa94711e3e2ba45758aed1452387c53f8013166a2cfc2d8840d0a4e3e5423e826112c61ae2009c7f516b2004c5a754718fea2d9c5988b7100271b9c009546faa362c1c5a08feb16e51e7e3cf8bef164a1d745ce40178b66005a1d6c3ad10594cce5c69333170d5006a008b44a8932d645ae87a716bd1c860e58720a2a72cbc5a68b5722a62bd2a20cb5b1d762d728f0cdd3169d36560e5871a92c3172c2ee42b5853608aa009c40d0b62149c8f087bb0f7a0ad45478a4d1452318423e81ad002625846ca41938326234a50fca1f1b1d501e4879406a87b24ec3c18cbca8232d8ca7a8b5aa80f223c30f865f11ee30ac6d953db914e4f1619385e2a76f29346e253a1864e21029c9c9231d0547f65c594ef23f9469e5f18b8716462fa45f28753057a1fb48d3529d8fda2d7293bceb11d55480630f8b609b934f84479409f8a8a372203bc077013e016a126c24d175d47263eb8d0ea30f530c5b05125805600a43f350e78052073c62746758efe19d2865c751224942b61708f5ea1271d545895081969e52845af501786b622c2800d11915e93fa644e843f230d3e2e32f8b628d2f10f434b4f75949a539a77ec77721cd3b6630f94e69c5b189431189d69a8b3fa48ba4a97909e38b41de48fb92b60eea310c62102d21ad215aca7b156e214c15a88fb0cca198c603901713ad23ee5748ab714f61ae447d83b310a5005e526899513d2005a40ac2b5109d1ca62f086518f0a194233ec8c50e51145e3c08a9687bf176c3be88ae82a700d433e83df16b622dc0a944b7a8862ef2126c24d176d0f7e5ad8b51006a19ec6a288b70cfa0c7449e867f0a2e2ef401f8b950e9a4004165881507be0f8c1ba84b71db1145e01a867b1a8a22dc9d4867f0ca6145a744c37507c5145e856854516c22d6401f8b4f05964fd4206874d0b4e295c74491ef151a00ac29c87eb0a2e3bc4a0d411d823a2d2a6a2c7811ee904765978d45116e047401a86531dfa19f47c550258efe16f27c5c8c127664ed4a9f8ae715ae4f8c5a68b61298647fa08ec0350cfa19ec49c8777262a3dd4460811d16c13dd649c85db0a7622bc8d791c89dfb00d433e8b62958b176c5624d4596b622dc5a980350cfa35140a9cb5f02a62d8a6a2cb51006a19f49d9867b0cfe194c9d48e8f16c6351476dd58b16c1351647b8ae9169a00fc5b08d2925164fd43d28d45169d3b2630f8c8d15ae48048a24cc9839a42bc0f8c22d04520a5c0f8472982e61ca45ad8cc9116e2d845a988bd006a3b2445b94290ca640945a885451db63f1477e8b5f1c322d3a77ed3b717f93b6e4478b6320ea4f6a76ac48d0e313b2645b8b6124922d4445e8c730f022d5c30f94b899930ebc01a865316622ce459e889d19922d1445e8b490fea244c4798ae915ce2bb456b8a7f116e) (ReplayFast.packedGroup 6 0x2cc2b0bd4a7169558563b98db4a40348045a8410182022ed2b09c3f908b11f663ec886eabbb2b5c4f994af2bb91d8e3b1873eac232e245ce91271649583e5f88e09168158360d081ecac171c645079382ac132e8c82f8be8aa471e9c3f9823b1b82548c6254ce38fe6338ab03c7ad0572213ab00d601171558164eb83baac07079c1364c0d975630345eb560196fa468c5c355ff8692308aafec7652a1556c63b995b0abf72d84aa88cc6abf3101c3ac917323e957de30f9544a53f2d9494f8b328b0b16146d255db8eea576aafacbdb17ae2cf44178b20abe7377c5d955f197b22eac5cc93f5177509861308baaabdf2eac6d98bbaabdb05b46a24ac397ce2f5c5828b23284e2b0c5c352f39fe64bca8f9c7b90dce47cc46744cf97f62d141a98b768993133c26486b2abd72fdc3748be8abd32d0c5a28edf168d14b65ab8af50a5a2d320cfc295033d36766ce8a40abcf1e943d155e59fbe21baaf1c01f01b55776aee8b46abc3071438d4c278a16397c38c9125184d577e38880629f7f14847df55dd96f2498c5c755db83d21d12aeccad71c59575e3ab8b4eabab0fe439f55d392463deaae8c31115e1573e5f7879f1c9e2c92a1bc5d911b1081e6d79437040d57365478dac830f061c09181270af138b62938a79156a423435c86bb1b52198471655cb8eb2476215ac03f24860ad2970c0790af530062ec91cd010a0c8c97085d90646300403188acab9322345de55c795ba2d3c70f85272b8b393c58955c3ab8200746cb55c18bae3342adfce070d7156d6a728adb13d256d459755bd9152176419555bb8bb23852ab1d56316e556e65af8b5d2b6f1fb45ad55b586b60bca2eec5d70bb9444e5468527222531e63be8c78832722440c946978b5a1d4c34b55b38b0a2132ad8c825233956be22c950aab5b31347f081d1005a10a2ad5c92f114d5616136844f0a625612ad4c50b07f2542aad3c88f251556963d287192865568e5c78b2b17462f7c9128b0cab430c8c566559fa8b2061a82fc6e920bd56767588e4eab37509c1da541796fa2c64a0b8afaab3320a4229873eab2f45445ac53c5a78a22a2acacd79007d37e66fc88f28863138c218559395d234a45a98d370b11144628885150e7d56465fe8beb0eae2e92ac7c8d30f7250daac6c5df11b1562614d82970e811b1e36086c7114d0a8614e82a10e81546ea8d8bb2ab0f115c94a55858bb6126c10c88acab0704745b05581951e1c3417789daaa6b47d4a9a503da07a2faaabac59116b155c63dc8b58871700ac1c5556f96ae55a632f8b52aabf0c9c5664ced95ce2b5c5a68b5716c255443024c3daa1633b461e87408973114c25c5559926232faaabcb9517322e848518b9eaa9f363c59c554daaa2539aa9cd53917615526a2a8b60aa732f6c5e0922117ed54d68238b9eaa672edc5d28b49165a2c3c1a88beaaa631d0c39f82a51065549e3b981e90e855486412803eaa371fbc5d85063a0c62f82672c6e919c9545e456848b04554cce5c38b8b0dd24ccaa85c74324861cfa62ec45918920032285c50f0a161cfa136c7410a261d0a009c8bd002505ce1918c5c82a71414371411d86b62d3201ac9390f06106a009c013023a19e44628034823b004c13688c502e60474597893d063a0f7c0a954a5a8a62c32829c78120a55276377879aa4bf1d4c6e051d1896a13a288ec753227121ce5a6891516bd09b6009826d118a05cc08e8b2f2492054a1e5c5350cf621cc16883cb0e2a1b822acc55917c9112649c87830892106c00e4d4f9a9e2d626afc8f71a662342536cb7f17122e045be8d5f170d156e13c81d686db1e0c634436b80163f82136c013118a05cc08e8b2f02a6004c0b9811d165e0c7401a867f0ca64ecc45b91d1003a497c6cb879f16a2230413694cd251a2d841b5855b05560db41c6949d11f9156e13693b30ab62f0c5e08cc30f5251da2adc26d299a4ecc2a2855b14da243488e8ae915d634a470f952d29490dae5a8888f04da5334325879f03de4ecc1a2837304a20dac15582a9071a23f45748ae71a522b5c5a985450ab65294536890d1dbd0dae447826d06d62efc5e18bc10f52384a1b5c88f04da53349d985450ab629b4486911d1d662ba43d48d2929490b1e163836aa3a32a9419381810bbe47443bf801eaa13048c1f15503951e2d745af91a3169d52b62ef8e150f0e229aa52cbb117da4fd45cf426d97e62e945fe875104d952765748d2916a6156c2a29510984f283c61387189a6f34dc5a944b7896e2efaa29cb07161605145825277a99a23d28eec9f5169d469e3d48482941f1c7413c871891b30ca47844013917a004a33ecb61169a2d7c589955124ee2362103d433234e2f9a009c67d118a00d432980131182283c9928207116e50a4a4e4207802619f45079325118a22dc1034a0f918222dc5078b612a4e4772507c01328a650f445b88c52492283aa29c8c5118200d432988b728a5081ea148f0b063a0c9410352a196822d245a392a1167d52769d4824d1aca50cca0e8b610c3e2d8ca31d463248d514ea0e94aca707139c3f34fab96c646045ad4a6392262d8a36fc5cb1821004e46280350ca6004c33e8fab116e5074a528a630eee23048a986df17b22e245f98b25160e2dcca1c8bf08dbf2d449f08b4b16c22d8c447954f0dbd298ea0e93e12752298c3c0801f16c6)) (q (ReplayFast.packedGroup 6 0x3ec25d88c70f921e8a090c07b0056248c49686750ed6439c63990f7060e46d409092e300b63f9483a80a89fcb1164110803d0a16181c16a88c70f923a6a07ec76b001a350407e8fe52a1600fc61e924308a25624150923b0faa1f943e487d700f6059c11194fb1216248c8ca88a30b2a0c1c090805aa32b1dac111807b22a631cc85b830f26560fa42cb8371118e4e5c8ca94898c124ce29b1c34d11a94ce65ab8b4d16c62d849f18af502f62d2a1b8c37106854cae02d859b01f61a62111c939044548ee437886d12723f7a7f2c675007207b207ec76b001a31cc3a087430fd6205c40d934b014a262486b87e51fca03f286bc0f32911262634285c90b3503f63b5871908a235048a9867521ce31cc7ef94d3125a03f44c490b681fb02942e188a30b2610a4015818b02ba03f46384fe5814a0e341d383a902b622e4462859b0b4617249f0964716a22d8c5aa8b610502151c90188f88b7b3a0c42b85bc9e77229c610c93916ad26268098d41038e0c0400689892a1600fc228881b2b1257924c4c0a521ae166a302c783191111960fe8d1300764b4a1fdcbff07f623ca05ed2452a2641e2059c5c31fca01742bc86092a8a02769958ae080ab170c02a85790af6138c215800907ea3cec05381590b3101562e1809d0ca64c8c62a805526c202241fa802b085502761d98b61013a27a456d83b30b8622b418783250f62242c3028b630f62242c2e188ad064a07cc5978b59169a119461d8e2515ea2d5c3e1862518424d8a04ec5c3115a0c945a683b30b8622b418783250f62242c02e86051b5e2d8c5978941106e07cc2c0923b05ea0bc45ac82e3036a2d3c57a8b5702da16dc78282c1072e0e544ef898912e2027405990c1017918165978b63141a29fc5028c85140e2b5c99c888316b223dc5b08b4f15ea2d5c5a6860508ca0e5c1ca816d0b6e3bb431180b318314ce66d7805d141227a4ac182f4a4770d6c5b04fe5a9ca41ac50489e9165e2d347f28b4a8767598c46e83b28e4322547f243b38e420ecc7ca96631242170c456892f2cd24ce464489312cae468472d94e907ea10ac01580892476194c45c88b516c656ccb2ccb5d16be2d345a587ef1afd53a62ce859902b25962472c02b005a022400381d68e430eccb318721084e107c4728e5b1b2a072c0e094e89b2b236c38d48e58c8223946ca566bacba4b4a390c3b32cc6468432088e50e4159a61d98f950b863224b31892f126224844859657116a22e4a0e8b632cc35334ad9965f9d522d2aad9caef2657256c835cb57165e2bd45a690b9169517162e196608767598cb2b877f0f0a1dccb2f85c50e9224bc498892112164cac32091a11cb60ff4041802f09ca018c45a83b317fa2f845f58ba517e62d245fc8527199e22543d395b31c990ece5af94cd283a2d3c5ab966b0a4e2adc5598a29190a51041d986530d4241ac991532b924250743a4892f1216170c99585990ca622d4b3494cd28822bac70f8b4f16be2d5cb35d4491b4d59a65fe8be117d62e945f98b49112a1b9c2938bf9199e1e9c4268ab7157a2a3c54d8a7f1e261cbc1fe84632ccf18248d0532b805a4484b3343b391e623d41d98b850cb22e0a1d9cb5f16ba2d545a7944916ae1964293947707664caab2fd6632cbe599e46e91a0acbf1dcc3c2877f2cbe07f2a7cd4f9005d599644a82f483fb170c0fe56638b8617743d888ab2b761dfc3b983212cc354bcb2f81fd83fa3152b2fc5c32cb2597601d81592cb7344c9915659a5a6029c2bc80090c8610aab2bc783125a1ec2a97c57b26c201540048c552a5e167299cd19718fe38ec02a80a519021a6479c851504324ce2970c5d925c159562b4856300da187c58793ff17fd594e1ad834717fe22e45bd5651944a349449a564f8ba656aab26c92d2c5e408c47588a904e2086c1e682d4ac9706747d9489f8e32227c475564983661d643dc84d499ab24ec66a56479dba2f4c5ef860b1769591684e8b990b6a2c0a997c681265d1bd671786f50f8d590e21a82e10f8e1bdc520428f86b60a3ab20c773115158fe4b3808511d21e34210857e90c7224c43151ff911a47fa953cdc115c63aa28cac6071aea03ec95341678a1612f208dc34d12220e4c08d8a0715ce0ed41db919502ce308a08dc34d12220e4c56b89f311a2235443e888f023540861da83b705623b4a222c9511446151481085891cb2000c22242cd845608a416681d69a1f112c20c84968d3700bc3ef8d0e8d2b1a5445e869aa42758f49098566ac7b151c2a28bb8ac7707a4164822aac73084c3a152139dba182c5e944b7896e2f1a1c7c2b1071e40624d0ca8d23ea06b44d38ad70dd239446cc921305d60d8c52089690aa626823b3c7670e3158de28485150dc558d618e8f34ac6750dc00f92fb810e0c8c2ec92fb01c558beb188719007a0a6cb17886aac631c6477d88752c5f12347ef51b78a8e2f526a1c307236e021c6a1562d9e7a34ccaa350dd86b60af448d90dd076958ae5a59629a47a2cba345c8bd0d16164ca985627847e1e7296bcbb725ae2faa95cd1ff25722b6c5938b2316322a3c8d1410182022ecab12c1cf0e35588e3b485bc82e304cc0838170ac431e94b108f328f6b1ed43db8968a0571efc81545018a02393ab10c1c70e35587e0dc82f0ac3b4f94598561b8b4639d47e25619a9aa2cba847cb6f211e) (ReplayFast.packedGroup 6 0x1dac49c8db5010235ba15bc5bd06dd03e69d48b51169a2d645b18b5d16262d3c5b081890eb61034488956081031dac34989391152229c2e98db504464c5403b8c73000e1cfc3a187eb102e06840408121275203e446282b686e33a3c5a542b79d4a06245a68b6316c24fc45a541899e662d8207cc0770ed624e445385d318e64c546da88a9000e04849d482231d4a176c2d188c70312017402b808b06e20e3407c85bd0e6a18c45748a4d056e2d4239acf1d17fd18c647a88fd0cd2046a2decbcb17a61ebc5e742b7ac7a15a4b10840281f3231c19693a91d4a03e41b782b711fa2ba4526838716a212be895856908072e8c2068be8870f58f45a8436f97721cd407d42b78cd22f145d3811b04cf185456940fb97962ea458f8bcf01f62e5a127c40d12890626185840306de0622090c12106160df43c681898a72534a090c2ff011604ac4754081902e1fac3b58939114e174c2ed85a31b6a088c03b8c730f4a020445b87db0f1a0c2c02e8b512c7a2d645ae8b13169e03ee374840d0eb62512040c7a5000e1fa4aa5834504f60e1c19688c501023b6c07cd3a9174a2ffc96b8bb7165a2fe47458beb0eb63c4c30a8a9319364e2a040d3a91d4a02045d28bff25ae2edc5968e8b17d61d6c30a944a81034ea45b088d115b62b7456a8a4d155232144798b550cd202045de8ba7172a10349c540818c2a179c62240778ed601dc00581c7202603e43b18857114e02042ed85d31899020607c8763102e1dac03b90af0016071c809885702423a9445387d50f9203ec09887eb0fae059c62781050f4a0c8ca5a871d0cea31cc9f08b57010206242b98b630616100c46383452cbe17945738aef15ae2a9c4ad953b049e2354468862310f21e643cd83eb09ea12bc51d8027046225420c4d3e11d4a2d8c0c4805716c2099c32986071e81099e7528dc915ce2b5c96c8b5083130c2c201834516a2597c5738aef15ae256c96c824e82431ec47378c4c81031dac63980f90ec6205c03b81c720261f549f08857114e1f243a181a10fd603ec3eb800b02ce1e9438e90af06460c3c627867516ae04840408b6282433a942d181c7296a15cc5b1830b0806597c463834515d22b9c5778d751a522b5c4ad8653049e234443d858915fe2e0451b8b6a81f310cc090893901f104863b58077038e1c7433a8d79001631cc4538481189a1ec499b845901fb20649aa40f980ee071c80987d50f4a1dac8578323061e313ca5a8d79001631cc48589231146215c96081a101f2416c0438e5a81f352d407c80870af103e66268d4b16c62d5c040d3a71d4a020446280f51e7e0dc41c6959311ed02069d380f927c62d345b092df15e901de03b812108aa01dc09083f5191e03f43b5871910ae4b040f680390fca1c744968923086618c415b8939121631cc04090b7061e0c8c17e83010312099c46288590b7a2d8242ccc2101f916f65a8861f2671099e7e28ea50c8e2d8c09780e504cd04863b587630b7a35b2040c0fd12721dac03b8631056e178c0048c73191e1c643f2885701024b040f680390156048239ad63d1d6918c620c844b191e35b215bc0fd1272248c48580770ed6439c639819b083e00bc38c8cff010e1cd45b188570b46170c45185d90afa3cfc7d486091fe610cc6a18ea5056e3cf207ec0770ed631cc6da88a7115234e46b88d6d0b4610cc1fa844b08a61c7438c83010faa1f9407e85d30afa1cd47ef86091ac24d543f5881727c23a945b18f3f11e60ade5748aed1a5229fc0a4858902eb15345aa414995fe2eec6eb8b8081fb01dc3b58db51ada22a41fa871d0e321f943ea82fd06023bf422983f9089610cc45385a31ae234e48738c730bc603f43a088171036216401f817502922d8c75282b716a905263188148856f1fac2f288c701ea3a64097838d0c120adc334854d18ed0ade5e28ba7023658f490188f481fb01dc3b58db51ada112c69c88a71ae2178c34f88a907ea1c7438c87e50faa1e9417e8301034a3bf4219830f0b4631cc0f6873d0546358436386cd0db224240978ea501ca03f44628b6304cf2d4c5aa86690a9a162452b8a3f0bee2d4430a8b6082af2e3c30a8b7e81fb231c2f28b631db603f208dcbc512222e0207ecea516a603f45a88b4d16ba2c4c5b093e315ea2d2c313834d11a2046c57082b7046e099a07ecea516a22d345b093e315ea2d2c69b9363069a3a3c56d8ae1149a34a44ad8db31b86163203bc76b0cea03f403b88a71ada351c2eb85db09023e840ab4d47a66e11646b081ed04d9055e3b5800d0cea01dc6b688a9061e229c69c80fd21ce31cc2f191c9005e01ec240844f090e1c7417e8d61007e07b40798d4727c2435c0ab814b1d7a52240974d61ab1235826b6cd6d0ec53f965bf816d15f9093e5868b2b171e45345bc412186465684acf95e281f32dac5b4922116f101de49c8923125a242c07e876b001a19d48738c7301f200ec01c8121005603cc86b807702ae05640f687410e86203c42b94f108b2093c38c8d0506e2120446390b71aea0c3ca44412181f200e401d80fd0ed619d487387e5005e1c64211845924b903e607e876b0cea439c63980fb024203e43f2802f0e32108ca398e9b007a0b52090c74104da206c01f40fb8ec62064afe40f98ed6003403d802b124624b407e86750e7a048419181ed015200f4150805b01f2))) (q (q (ReplayFast.packedGroup 6 0x321453f904b14ca33ec1498b5113f6226c80f914508c611125b8c89b0ed631cc03b80810d1a42dc2d188a91216352c61293a904e656845ab8d79299e1a4c2198b71291e48649448b7f203e103492a8a5696e316045b88b6716d24fec2068d271d2135e63b588a912161a3403b8c251a964ea4469834518e60204ae990b70b460c1c02e88c318ee226c2c08db3013e29242198c851af109ce0408b570ed631cc5a6876b18e601dc040868d2ba630946a585811a6e09cc57a4d4b81022d5c85b85c32ba6352c61295d316c22d8c3b58c730d1a574c85b85a31152242c91185c31d4a4f3434680770ed631cc53c8a7715ae321479e8b591ca2370e4618b5c9af33a946e487eb0e7d295632f92908fbb2eec5e2860f17711a36040876b0a420c846448c250d1a170caa9468d8a424e4c7528321184a020403b876b18e62d5c5a68b5916a62d8c5b0888d0cbe183c5aa88c516964a2c46081888a43182404085210fba1a345b08b57117a3f4a346c6090a421f745b086310c1e2d5430485211af218c434690b706461dac63980810fba01dc46088c516b20dc475293e116c62d4c32f836f14a91a3630485211af218c430790b706461dac03b8d711cb6468403f8087001a465c8018d412b2a2d54462868d24dd35e63b58c730102182429087dd16c22d5c2e18ea516c62d3430785c30bb22d4c5898af516aa197ca1c8d6f918a2d2a6b6c00b1f65352eab48b6294ab223447b8d5f15de1ebc4ad953a91c3002c1fa8d6e8fbb01dc3b58c73184a44b449685d70fb60df417f88e10f1a534c26e857c8fb724b447587dd19ae1f6c043857d22fa002c2154521810218c429089c3116e2d44354c60b16a9148645e88b32c8d036e06d89c3225a172c2d18c25061e01dc45c88b70ed6454c0408c73169a2d5c57a8b5102da23bc48b8b2d17d62f546ae8ba525ae224c2a380110ac629245278a53142230cc515899b202a11e4061906d0d52148421980610bea1a4c1f58bf922e6451a477cb5511de151c0b6837114aa196435a8a7b1a8f29342b18e7916b129565968b7b1aba2e9496b80110ac6293c5298c8d198a28ac4cd895b14f24054836838f221a4e3c7df49c38ed6036c8a9801b010201dc63993a927c218c44e1964716c229545c88bb7161e2f542d9816d0a8e333466388cf16f6350e4618734999b2edc56d8adf149a29fc2b186bb25ae14646ee4a558ed631cc5a6876b22a62bd43b591531e0e0204b238077275205ec0b68b5105022d2c2d986b514f22b5c46788c30311270e3b58c730102036c8a988c513862d349f08f072671270e900863082432eac60696450ac5036e0408b5716a61dac6398077024223140408f3f11724f844e18b4d2c8e4ea41c38ea514aa2d445ac8b6115ea2d542d295a101b62d3c67d8a65081a3f2c149839709e645144b88a4d21422b6c9cc4a558ed631cc04093e100ee4ea49de8bff176e2cb458795a11aba4b5c8a2944b1492295434940db95da29fc5738ad715d234a452680812c8e01dc9d483870ed60c8cad08fc5003e162c2c486b5012210cc0af869301b6017415b84af176a31de5d68e511761270e09088c500ee22e404096470ed631cc1c38f3f0c622d34139cb5302da02b49d393e10d6a29dc6428a7915ae29ec5268b5916a22d8c5b08ccd1eb6270c6d88cfa824302043b58c731a6e0484ad08273116e2d5c57a8b4b274e2d3479f8b5318cf2d44610c16d16c62d5448b8a610c163842139c76b18e601dc0408d370242568475293a916a218c41398b0f15ee2be457f8b0d0cbe319a318c08116ad09ce9f093a906e209cc5b18cfb15ce2b5c5a595fb169909ce9f08bc52a1e2f1c5c08b6b1e0e05ea090c08100ee1dac6398121064634e4612890b04e62f845ff8bb70c3e03e2139c4771f8a3a945ab83710cbe33ec5748d2904e6162223bd3a91f8a2f145de950f174e2e5472394928243020403b876b18e6178c8968f3b216e4ea49f0830f02422f14a878aff178e2e040bd8b6a82430484139c4330d2618c2090cb5127c23f141b88ea516c2187c07c80fb8cbe33ec63a901e81f34f849d492d717222dec9308d01198d020603b876b18e624e498a82231b6a229c45485a30bb6174c0408009001609cc6108ea501f222e445b88b506e20e1c0908b510f4a1f74470917d00ba03ec5a98b631ade10cc3348c451a522ba447e87eb0e8207b423b85191ac13116334901e88ef296c5158b5916262d3c57a875b081a11da07cc76b044624e46da80810016308475288a70ba631cc07c880f0e8207b4ac4886d0f4a23044618b5116c22d8c5a68b5316aa2d2c33495a681f31dac49c8db50102002c61080f916c5308649c876b102e1d040f682a31ac21b1c4844a37a0aa22f41c340f980ee1dac49c88a70ba6176c6da8c7311da03e4462863081f301dc42c807712721dac1118db5114e168c2ed85d3070e23b41398c7316a22d645898b4f031203e43ad840d128a0d14a94427381021dac49c8db50016088c45488a70ba6176c03b8c73034a0bf418081d304e609e44368875102e203c36688eb0c62231442c8b61070e168c5a88b5916262d3c5aa875b23a921665ac87d78dd22d72318c0f906df2d348e28b6081031dac49c88a70bb636d41118c7301fa0204928876b127236d46398223114e176c6b780fd88b24cdc01e80fc8103) (ReplayFast.packedGroup 6 0xaf43a88527002205b435d8a7b14fa27245148e1f1b8e11ec39690ca98ff1fd448c87510b562dac32f88851c3131deaef93e896e3530c9054b6ba3e23472557c5d925f630049b891cd13f7138c32649c391221354abb46319f521154866876520b6067410a95ac8bcb174c787448795ea2d345978b510b521f340368b4b22561112090c08116ae04842f2865316c603e419080810ed631cc4918e95102e24246a488bf03b230f401c9355090e53ec29ec53d005a0b522f2c12101f246bc34680770ed631cc2f2863113862e445f58bc702da27ec53c8ad7198e39445bd88c317f127ee35a86b70b6e14646ee8ba493871dac639807701021a3407c83230bca18c44e188bb117e533a4e1ce950b46248c45e8adb15be293453f86b5029205b473787b1170e2e0c5be8e7116fd18c609080f906461a3403b876b161e2c1457f8631117a248c74a8adb160239bc3d885a3149a2bec7388afc8bcb03e419185e515e918c607c832302422c3c03b8b050d1a394445d8b088bcb1dac6398b4d0b5a0484346816d0d6a29e456b8cc71aa909ce45f8b4a8243232407c83210d1a01dc3b58c7311da270c09086310bca09cc5ac45e586460c3c39186530cb2197c71d90ef17722bfc0bd88c516d509ce31880f911da0c8c346876b18e609cc7528b4d15ea2d4c0b685ad0d6a29e453b8ad7190a3944266cdc31e7909ce07c8321119223b44e18121235e0c8c0408ddd1c76114463f91970a660564a5b85ff0d3104860408b570ed631cc03b868d01f2048446283230102230c57a8b4d05022d3c799816d0b6e536a090c0f906460c3c040876b18e604845ab84cd04e62d2a266c68d00ee1dac63988c1299d09ce570895b15ea23b41b890771699048607c876b18e60c8c187868d01022d5c57a82730b6e048432c8b8302f62db2139cb7d02f62d9a090c12115be29fc9e086b4824323241b788d281f31a3404080770ed631cc85b88a92ba630942d1890b1a964ea407c812116ae09cc79f846922a6172c00e8b510bca19645808b83099a2db22f2cb9117aa2c3c5bd854702da33346634273aba62d8c612827316c111de1a595fe84e73094090827311821dac639868d1152242c6a58077275242dc8a985cb16a2533c56d8a8f149a179457c8b8716fa2e2c20690370dd21ebc23b45e582422d2c612876b00ee020434690b71a9603e45ab86630cca22a448593a904e6454c2e58b510bca168c6638393069a2b6c56a8a4d190a27c42668b0515f610346df85630aca3874444854b0b7b0cf4804833a899b01dc6128d4b27521dac454890b0d1a331c570895b15be29fc56a8c8515b62934547834d0726574c04090b716ae454c2e5801d16a2168c0b686bb0772146415580db16b22d3c116840d1b7e06942b18e1d110a1fac8e7870c84e72d4c04095d301f23e2c5ab412181f2352c3b588a912163094ae990b70d1a020403b88c51e7e16048a985cb118609cc5ef8121175509ce9d485a304e611a44678adb151e293426686591ab24b5c7a144cd97522e5c5e58b01179e40dc20686e908ef017438681a5061111a65ff865917a509ce39a86590b7903e603b8c251a964ea43b588a9121642dc2d1868d010231cc07c827317562dfc5da8ba722a62bf40b686b514f22b5c6638c7711862da2139c0f900ee30946a593a90ed622a448590b70b46574c346808118e609cc2348b8517ae2f845dd8d691ace0484a418b6f15b64a245268dbe82431dac8a9808100ee2f5c6128d4b275222a4485868d118a230c5e48bdb0a8e3944680812088d31dac639807701021a3485b95d3184a22a44858d4b01f209cc9d485a308d22e445e391530b962c3c96b816d0d6a29ec53c8a4d15ae158c663854716f623145ea44698ed631cc03b80810d1a42dcae98c251152242c6a580f904e64ea42d18469191a293453c8adb0d6a1acc92388d3099a0dbc3b58c7300ee020434690b72ba63094454890b1a9603e413993a9149a2b6c46982651492284464288c508ee454c46185bd13f6151c2fa84ab1ca21e2c5c38db111f127eea778b8a88ef293456d8bbd155e230c5e044698ed631cc03b80810d1a42dcae98c251152242c6a580f904e64ea42d18469177a11dc462938b2426103402e8b95060e56841a28df3029111de5c093a916d6524c9448adf110229fc23b95a1029111a63b58c7300ee020434690b72ba63094454890b1a9603e413993a90b46454c2e589fb0aca11a402e8b7115cd27ee9d489fb118a349c2068b87160a32ec5e54d2796fa2bec5cb8cbb82da44ac35a805d14f22dc665d830693f74ea44fd840d16fa2bec4458d5a93f72e1c582888b243111a6454890b0ac622042a38f3d088b23145aa4273a752168c5ef8b8f17fe2fa45e291530b962c345d1840302da1ad453d8a77149a32146df856321e2151c5bc88c517a503e603b8c251a964ea43b588a9121642dc2d195d30d1a0204639858104e6568407c8bdf171e2ed45ff8be9017e2e8c201889b1d2229245278c8d190a34945088c3314f243c480f86b316f210cc23488c50d262f4caf58bf711e617d43c5870481f309ccad0858100ee30946a593a90ed622a448595d30d1a02046398b57088a2edc96b80f91d22293456d8d43119d11163b580810d1a42dc2d188a91216352c1398b57015a1c8c44d8b7115b62b5456f8a4d1a52)) (q (ReplayFast.packedGroup 6 0x2d445a68af51696130c189806d068e2d8417a88b513ca44445ae511795fe2c745ca8ba706a22ef280bcbc50fba2bfc59c8b1d1d0a44dc80b504f97ae1d645904fe397961d6458f4fd997a22f0c5a28b0b17ba2fec2d6865502da183c7f18e248d1f1a3c34884512bb600fa134c26905ad04461498110925324a434189089f4f00249b04f71a22e053a176c2ed0db51dee3ea877a9ccf06740f6429391e60a4c47b4deb8ed61dcc05b431b86360ddc1ee4d558efe3bda697c5271232183c90546c58a9a43f226cc01316aa2d3c5ad875116a220dc5b187f50d8a2d5c6978b591f56475437385c909b134be5a8801316aa1b145ab893d16b62d8c3fa87511aaa34bc4868b611bd63dc426cc4d916a535562da85a7209d34be5a8801316aa1b145ab893d16c62d6c3fa941d0ea23b9c5a985c91bd63d7477c88ab16c24f8c57a8b2f061e1854008806d225629245278a53149a3214662899b15b623d473388d320560e76697839c8d8b2d8c29389130c1616c46aa41e38366225431d91150aee01741fe81e2886f22e45a5892f16c62d6c4e088b716b22d5445a86e71d062d74589874f0d8a1e0421b8b510ba618ec88a88ab185f0bfc3ed4437969e27045ac8b5b0e9e2d8c3ff86e7125e50742a38893081a13645a985c91bc62bd42da843723e113662a3866909b11b1645382230b46176c2e98b531a6e1b1420e49c1925e27043bb87d521ce1c6c454863f05fa23aa4e0c8b716aa24bc5b18b5b16be01fc3fa88b51f4e0c7477c8b5d169e22ac9888b530dde1d442d18b510cd247ba03fcb6316b62d7c3fa892f117250746178ae9153601fc45a8b5d13822d448b28b4f13ea37ac5a9407f925e22e45a58b63283a2d6c5af87f5185e2bbc4ad8ae915360dc443987490efa1dfc5a78fd51ee22cbc3978d1d08662d4c2e48deb1bc62d4488a85990b3a01fc34280a69bd724bc45c8b4b0aae004c5aa854708be2d6c2e488a711561d243bb877f16be2c4c4598b63283a3dc46f585b515ea305c6f18b4d10e60dc4a958b2e9ee31bbc7b64deb96be17245a5855700262d542a38b5b16c6507421b87f50e5e2a6454e8aeb185e3bbc9e98b2e985f21ccb2f4437a83a2d8c49788ab061e229c3a4855700262d542a38b4f16b610cc21b8b590eee1dfc5af8b130fea22e45a58c2f165e0c746f18b4d10e62bd475492a715d2272454d8d21201e3db43c491c106960d243d59352985f24bc45c8b4b114e1dfc589877711560c3c44b8f71016e264c4398deb182d10de5ad8b4f086e10cc2ab801316aa2d8ca0e892f1156229c2a386fb23aa22e43c188b516962c4c5ae87ff1fb224bc45588b516ba229c3c18b1311722d8c1878749063a378c5a6837115ea00442cc859d0ca61a1405388fd00822ba4547899518c230bc8369172a3e320b454c8a9f1ee228b459784791bc6004457a4fd9965e0d4479d8fd8883b19a420e51d5969e2d642068b5b0e9a1b9c2ab801316aa151c49788a7115652b43c38af5064216d459788b500da51244a251cf96c62d4c752918a9deb1d746628a2b1b8e3bd423c51c596c62d341b78371237e597a8cbc31d127a22ba266c66922ce13328cac77d158e109463c91af093a1b4c875517d924a229a8bdcb5f16b21d2c5ad483b907620fc1de514d8b9256aa8a3c34f169944b62a38b548e4b2e0c58f872517954436a558bb2a1df0c7464c50d7881a2bea852c92116c541de7518e05177d41562e184510ee238ec79ccf3928e140de449860b1ffe292c7395009863a2d327f9cb5d23462d627efc713251d3f1e48c888d0f723afa7dfc16d0b6e1aea7d0cb9b0f4e2e7a7c5c7b706c223427bbc0111e591cc644382e105c6252c7f3897510161cc27adc7ed24bd1da63b487428bfb153433485fd0b120fac2584f4384d2089a7a0c60b0a8e261279dc2df26253c7644d91550cd23dda773c54d0cd2386275eca7b149a4bfa3dac3ff12961ed275ac5d719a91a8e2ed87810d453a1e74388aa9d330c8407c4e8f887a4b2452e4e87915a1e0c4a04e718af6138c72d4e478b8e11442cf464f825a193a6f9c4510e7e1d0c60782a5223536ce5db861f17fd14f6a7d853d26a9028605180a1255935e66b0958910363a1a683c59702b2542a66ccba5166a2df434f8afb12c623145cb85470c16196468b4c598f5a42924d1c06b0acd1a364d188f281b71a3406d4aaf881a1d6c2d9852719b2468a071c5c306464bec0428aaf01be038c4988ee691e3149c3ac9225202a28bc514895b156e4c5c4789126955b0e4c3ab8d07200a35dc4eb897112ca0d243de917b077120062288ddd1f5e1424a98478f9f521bf696787428deb1b6c37182ed824e060a08ac4ab10021e62023c93d0bb61582001cad7191a151c89788cf0ac6099408a84d112ca253c013898314362ab43c7800300e20bb46bc86f51481000e00180470dfa104a3c7cc8d0a8e158c2688a3f081a0ffc3e38d7900e2011c0228a410f1e31626bccc8d0ac6134480e96431285359e32f86551ab72d8c45e8b549ab305ac08583bc9aab2d8c69386591f8e2bb26a5c60f0c162d846a1c3b316a133365a787510e462bd45ab85b70a4e2c4c7838ccd0e5a4054304860b07fa46845a84ccd96ae28946428ccd1a4f2d6c5b1941d12261fd432c88f2999b28a455b883711764e9465dc8b316c11a5eb2886968e5b) (ReplayFast.packedGroup 6 0x23b4a2b83710d1220dc5a8887724ee2bb453f8b57169e0a046e942d78efe1df43b288b305ae0ddc49883050e2623ac3048b630d1253745ab80130d1213641b348e7906e409c78d43678d122d4443b8b25163e2c6418dc6591ee50b5e45a88b30eca004c3bf877d0e9222e4344883716a221dca2b837116c649dca668aeb15da387c53f8b57169e58448658af5169a0af47df860b163d035e5b68b83172e522458f40d18d1220dc1b3832311ce0ddc49891110efe326418380d701a2073c16b831a91cf239c1b39075184a23b44e08689106e515c5c08b8516fa2d4432f88ed11720dc467d8aed14fe1a246e9860b116e2e0a473cc2511da22e41b889c10d1220dca2b887b18ce004c7468f3f15d234a4473877d1a733f14a1848e7938230944768689106e515c45c83711d1a2bac70f8ae91a52004c79f8367064634e483a88b52be2533470e81cd29a2236466480d5061a239c8124e1d8d1220dc5a888790f3e2d3cb0891ef16a534e619185a31159319e1b38323184a23b44e088b90d121d94ad08d39215e3f1445a8e1d0f1e10cc98d88ed106e515c43d88771e7a2ba45758d291c3e16245dd8b9517822c743f7912686cf309447689c111721a2441b8b5110f621dc9d38b5306ce515c1b88b570cbe33ec5748aed15de34a453f895b169a162430e90610866319c3b28fa90e861f8415282d920122bd48c2816d1d2e5812804c765061e3c1c87b81cd191e08b424985e298cf30945a988b913824e9c1b38b570cbe23b45a58b4d0026319c57a4fc98fd63ea21b3cb531382309445c831d06ee24c445b88b516ae23b479f83af274e1a2441b8b51111e225c43d887712263c6c5748ae715da34a44f98a3f154e29fc7bf8b4b0c3a2d54219860b21be49f435a851f02be0f748d58fa9299a2d74a7c83669c3b0734b1187df11ce4a3a612c8b316c527064598b6316a630943b288b3138135c648a8e1c984b24bc45988b7117256ac65788a90bb60dc42d18c2519af19a45aa4c258cea1a2443b9009122a2d3c47b8ae91a521a2443d88771c323f224fec77f1b69219618e93188d132d7c34482328ed30ddc66b88652a120c1a344d3e30ef6487a10ec77720261d9c674916b091a1204b18886b0e860874138873903a10e064fe892d0eee22a445387d50e321c6c45c88eb07025934214868907ea08543b449fd925a1ddc45488a70faa1c646128cbd278a58c46b883cd1ae623aa499d62f04e20b523bdc77b0faa49244968777114e439c49996312c5e0b521b3cc23217625b44fe887d06ce0cf4075939ca9f321e43d682370f354e7643e896512da3e3c4b889fd04760d9c19d4933926618fca6988eb0a721e3203dc07b00191f863f09624a56311fc9ce4c258ed61f5438d892d18e650f4958822322d6206c733826c8d1339a4040832b18491a1e3438688a24f1d7489354ef8646177c87b54dba1462b8c68c54cf9f7e05b42f386b8a96f2b8c6dc4d2192623c32687c3f50f1d255e486875d062e0af41a6839312ae34822a0cd0f089615042848fa89f4b1f247d254ab8efe3324784871d09260072a47c3dd05af0f8c14c82d6a913449c5718e1c8d371df434d46898d1200fa6e7c87910ee34746e7918a99ef116499b8cf69cbf15dc72f8606a907174c6344861927224f45fe920517210fde2eb8a5886d722b44558781128101d606080c3008601d20cfc86b10da14d41fb819f0f4509b613687431f6651cc1b547398016001c43087390e354f163b293c518f53dae7b588ce880b251c2028c22a8b30c946c3544b86a62a129e6c8f51a66529a9e0cad5190a23f45b153bd9792243c5ea4f0190463c029d4d6451cde4e9a904c35b24113dfe7bf8588825b020c096857881bf1764191808501bd4e3e22b851126454d561938c9893ab182c5ea413b8dce101c2078a9b0a8e226475687f514ba276c479819715ce28fc553813b0bea014427a894b13aa28d425887a728ee312c6c28c52a6a722142a38bc917a22f4c5cb915117954d365d08ba3173605145ce53419ba62cd43948dd915e5318636f801c85df225c5478a4d13b63184177856aa67f2e847398be6a6572e045c28b8d16fa362c5c453158fea462a989cb9317522eac5d383871f8a294470389f695732ae43594fbf923e3efa736cb4515e62cf47368b331f7e2cd2988cbe11722515c5fe8fbf8a4e3efa976ca7f1ffd01f62e992610af2425c03e43fb87f62fc2971cbb717562ea4af99256a5bf4afc967cd0122554b1ea2c8184a267223c2a385b52256158c908806b00c244ca7a1c60f1ed63afa24ac8c1258e1e8a1e0c3c126990ad69a08039056906f60de8f432a01105e22584170929092e01f81eb049620941544f2f83d63cbc3a052c988aa4ab62cc86811a0d09160168245236a0d0a683c59d1a0e1662930d2cd267d497601f92558d0a166c0a586dca4a315e497992ec99971c6c38c81cf199548ee043863d0af1484e58787ef161147c6288950aa3ab2fac5eb86591795087610e96389a2b4d6c39f8d152a610b268ea91f107b60b2410992018e8209b441951f1829a503c61e51d587c60f7410991ab0e8147065aa860b16ad44464988caea0b332148a58b5486330c6479a837529f11f2e407802d0f9621bc26b88c30f4641640ff4f038f0617647814e698bbe44a2261ce69070e23b41b88e6b16b2)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0xc745aa8b5316ae2d8c2a68371169a2bd45a78b4b02da245c530843b15da2d6c53f85210d690e6610e8b2f16b222d43eb8895043a24b445385a301b2170c45b88b30ba63cfc45484c3184a3a9445c94e5075e175c18788b5106e2c4c60b8b5d16a62d3c5a58b5503661d6c008854d0ef639444d98dcb138e295c37c8a8b087208448c28399134e132a3bdca8d19be1c2c38382f707fa1e9402e857d0c82190c16890228df3271c573820d194623f2261c92d114e56f406cc92d114e168c45488b5117222dc459821d00fe03642ef8323064e173c2f093ff10ea0e1c75284c30df22d2c5ba8ea51f6a3b5c7a293d315ce2d345308b568df322d445992f917c2182c3bd44c380fe2da48af8fb481b324b445385a311520c3c45c88b71166087442c84c30b920364741831d16a215665aa8b6315ea2d345ab89170c1623ba06cc92d114e130c2e48859115222e445b88b3043a036441a832a81b3229c2d188a9061e32f4a72837101b22d245bd863f17220d1c4da44c390b224b4454830f117222dc459821d070e30842618b49178e24cc5878bb725ae54cc37c8cbd2ca62e42261cc21125a08742ac8cbd165e22cc75288b9116e130a2accc21116e0e1c42c807f125a22a418788b5117208742ac90192012226c5798afd160a2bc457d89850dd21d6c6025009843a216445b838718422d3c8048b58a033445c59c5009965e2c4c1a88b509843216449688a70bc622cc040843690b324b445385a3115222e445b88b30b9645b479f8859063a2d445a68b5715ea2d2c6108b5290b324b48b688a70b9622d445c88b7116608741c38ea510b201fca7289dd19362d5457a8b2f16ae4bfc5a84b7590fe35743748b8b16ea46c45ed4b6797ae2ef45b38b86962b27a444a81b31cae2c5426a4b67922e33ea58acb150eb62d9a7efcb2716324fb458e4c91a28e2bd206cc07f29ca2d345ab8b4b122e03624dac07f16922f845db92d7136a3244b2a4efba0d62d8a728d217165e2d6c5ac8b5716a62d3c21e88951ace372a6aed073167d33965ad94b916ad261616f8b6906a22bda0a4cf45029124ce5bd82df169121d67c09280906b53943eacb2f16b22c4c5ab8c17169e1abc5a8477b965a2fac5db8bf91aba339231fd1b7176d1236190830687032efc3348bcc833306645e5421d8eee24b4453848d0b460e043bb87d50e3609c40d2871907fa24b445b88b5116622e43bd88a9061e086c0e885f100160c9c1e694e511d618242b7807f1ae6172c10e8ea5070e18fc5a89041106a2d0c3778b40906b26145ab463f80fe2bf45848b070dde4102246c3810eee1f5438d82710e3224b42e9863f11d61dec454821b079a0744a69800b273d0e063ea8777125a22d443a886d0fd60e0440d881f116e1c6438d8d7b07fa069445c877b1152229c18785a32c62088c2e985df0d9a4ecc03f838711d60d141bd837129ca2cbc17989e513da32144f889b319362d8c9fe85630ad223f40368af916022bdc2f4926287031f5449687771df621b443a88b50e3222cc3bd88a7106a1234b1885d30d9a0e02152c2a5052e21b22f8d63112661c6a28ac5cb0ee2114486785151a0d13de2e590450ee211444a08905115a167c94380a3065511de3d38759122a370477f8877156a2a9c8e185b9098a220c5598c8511f213dc62589f315ae19bc2f385f11ca23f7c11d833d08ee301a7efcb6111722d2a7e7c587165d28e659a91a3166d00de27b823f13b228e401b866f1f9d3f261a691bc9f832ca458c8b2315e22c6c58f8b2b164e10342da9380824f4b9c015812725451de63bc91c886f30de431f4f518302464c998437986f24aca0cbc6f31482065c3994f39a1ae2bf274bc2bd02da21e43f68f5b152e2ad455f8aa712b61e6c19793168dfb1bf439f4e23872632ac4accfc1203124de4ac8fbe84670ddc49b88ea80ff01fc1194e1d96723d4432f88bd169101fe5a8889700fe2cba6c5c4331f91319e694858908661e3a4e0c6551b15239e1f48c270e2a181a425c321039a588c116827513811a262e4917c81af22b445485c9128101fe03f93e281a33f7c4d2407f9172034442586890eca1dfc03f80131bc624c44978921116a035a344c0d12222212c8a9801d11721a2441b8c671152242c49087e1138222dc47349c1839a388a473c8b5229a239a425c0d111721a2441b877d20ea3c2c2e5914d061e0c748d789c11216248445b8c97199a10cc45a83710d1220dc5a8887910ee2d8ca66927715d22bb45778a9b14fe256c5ab8af505022d6c5a6884b0e5d333679c8598992f172c3be8ddd08a24334284947098cf22dc068807f229a22e445a89c11242242c19088e796ae0dc4344883716a221dc633860b16c6196478d88e7282e2bba4e0c0d100fe229c2e582d7116a22dc190914d11721a2441b89c1060222cca2b80d70f1e16549ad805b01ca2d5c344883716a221ec43b8c670c162d8c32c8f1b235a17da633cb6d17aa2e0c5cb8bcf163e1fbc1b3c75d2911035e344883728ae2d4443b879f16ae2d8ca6683670c16035a4e0c0d100fe229c2e582d7116a22dc190914d1172313438e83f50f1e2d5c5a888b316c61aa41b342d78016500a03fc0d10d120b5c18e807f28a21df43b280130efe440c3448b4d199a2d5203fc76505ae0c743448837116601fa16bc0d1192e0b5a1b3c689106e) (ReplayFast.packedGroup 6 0x2ff49778b769e772e445f08b2d1f462e9276bc8bd16c63af65ae8b5916a22d7c5ab957d169d394686494e29c6b2a3c7f98b4e9c272edc5fc8bfd17c22c3c5d28beb155e2cb2601c8810985143e1908c0282cf143caea81669be3115439f450f8a1e20cca7880392b5137567478b529b2f0ca4b2045858eba0af43d38585105d352e39494ac86372e0c5c88b890c160c6a6a1c87f169e2d7cacb8b609a731ddc74a4ce58622299c1ad964915b532d63bf93788a932edc5ea8b0f0a923af49884cab9dba4b3c7124ca39d722c4a630d09d00fe363c2b18f39160930be01d81790d0a4b9a616cbd117422c2c5a28b770b6a0fba4eac939125914264ea82edac6e14241764c2193aa05349734c05940e43e25bdd4a5161d2dd68368617185a264a1aec7c106ba384a51cc9f715f2574457949f793ee0c541898b1693ef2ccc18b8b1093ab4b9c0938182936b01fc5db8baf113253024d3c45b0a0a00ec37a4933ac322d32496c8a7211622aa46fd64716762cdc7368b472c3a37c4897489f961a2f7c6c78bb4908f2dfc5c28d8f15f11f6e5fd8b8f161a2f7c7df8ba2856b0ad45ed476980fe2d44999876917f62fdcb048bde8ed356d4aa046439eea2b6a2e2cb4514722cfa2b8c60b25fe4cfc58291a315f50ad615a8bb08a9327545db443799b22e4a02dc77f229a2d5c45c83b301b2016c0098d210efe3e542148d43086e2d7c5a68b5515ea2cbc5a78d4b25fe14865258fbe886f016c2148d210efe3e548a688b501b22584485841d1e425982214c77f1f2a365c1908c60883b42944b042b596122f3c97f8b4280b722e402d408f883a20cc01d8e3480b734843bf8f95229a0ecc06c805b1f52549c6248515003a22d4425841d29ca023c006937d250e22dc21b8c8d19be4e8c2a48b50811f38d401d88b32a61016e06c83b30efe45347ca845108aa31340d281cd00b6115c713801d056a0c3c5a894e5011e2bd46ea8b2e811f22cc66f843680b711441d9877f08aa31340e69305001a3e548a681e9042a4d2cb2091431e12029449088b71172237c46e88db06e253945a6889f086e10a46468cdf13e600ac9d1808f0a42016c2a480e524c62cda2a4cb550a8e182ca73452196da2da457b92ff166110de5038efa883b39dc9ee439f8ee62dfc03f92ff0c162ccc739884b170d0e665c78b7f00fe2e149f095f6843b12ac98741e39722226c5c041d3912a0b7c4ee40e1887a211c4fb40d981c20e6406c8783043a1e0400f81d3073e263c0f1876b242e22e43ed88b716a622cc66b852081c3074c0708b51125a3e5a1cfc64303a703643b58b5b03a622e43ed88b701b21e043b58749043a0e6445988b51cc60e7c1b88b4d169e10dc57a8b6316ba2d5c14087ff122e46941d68b530866170c42c439f925a03643c0821d0ae10e660708b5083a722e406c876b16b603845a883990dce53943ed88b701b21e043b5821d0b8a485c5a78b5516a62cbc57a843d0b5e22546e588b30cd22d8a070c7db01b21e043c1821d03a603840c043798aae10e20c0c557098503861cf841d01b21e043c1801f125a4efc0c083270a92177c070837902b23d421cfc1d3116603643b5941d083a155c03f87db116e1e0410e892d117222d4a728e6313ba326c1cf8f5d27522d545ab860b07321564820439f81b222cc45c88b50ed60874731855700fe50743ed81d329ca290452b88b70f023cfc69c41d3916603643b5841d0aae22dc3c08783043a24b418e83770ed223ac1838609060a3384499839f03a6001c9a193bf19c924ce36883788ab3155c2068f39172e4bfc59a441d916603643c08b4f1fea24cc06c876b086e2d3445c88b70aae107449693a901b21e043c1821d1e0e15624c2c6e716b51076499839911721f6c45b80d90f021dac3a4892d1bc64ecc5a689a71e7e2d8c2ab8fc5130a10724d3c92d1e2910765ec8bbb0dce10f420e8f64930b155c03f860b1ce6245c5248c851a4a32aca63493381b21dac5ad8b4d043a2d6406c876b283a1f6c3c18b13165e22e479d8b4a8fb722dc89687db16a123be5e68547175d21d65e585471759192658f854716350e7e01680290c920e7a3edc8b70fb621d43bd86438bb2036410e892d1bc622ac0f1865318aa166406485790af6190c8904875925a03643c0876b043a1d2445c87db116e05d45a985c5116a22cc1b885c31156216421988ef16ae2d345ad8b6310ea2d72477c0d90f02087431d8c2f0b7d21d648b83ac90b316642ce94e902b220d6969857a8fb722dc06c8781043a24b441a817510b22ce42b8c31d19c20ddc18385710fb521664968f9701b21e043b5821d0b8638fc2e24835925a3e5c45b80d90f021dac10e82e90b8a1dee0ba8b528df3398c5204399843a2d620f1c21d16b203643b58b5b169a1be44598b2f0dce03643c1876b0f022d3ca0e9275162622e4a728b4b07320d1c2e48dcd03c62d4237cc21d16b22d4c06c876b16b622e406c876b242e22dc3c18b4d165e2c4c5a58b550a9a3cea290cb4917d62dec5c88b2d1e762fca261cb5908732cbc5898b5115ea0d445a74399969a2cbc5898b57196a2d8a06cc21d125a22cc45b88b9116a229c06c85c30ba60e6465e8e8316b253941b88c2516a62d345978b5716ba2d5444a89170dd23dba1ccc8b7116624b445380d90b86174c79f85d90bae168c45488b90732)) (q (ReplayFast.packedGroup 6 0x23c0b3803f0e821cfc0f382170896003407f82c90c5a19fc72f42c9917a229c48588b716c225040ae847f10de1e94462962b04c72b840c5c95b1df5057600680ff117a15dc2bd8cff2832062c46285ff074e05720b3c44f0e8a086424d85310a662502063c77300ae03ec8ce80c681f7430c0458773117a015433c862d0d59031e02b8773114e242c84a8325116e430c04588bd018e2d844a0830f0e821cfc10b80fb00761164a398fa681f700fc2298e9b118a1e948c694e50af6017405e8b2e818f17949f4862d21a6400c946860681171764194909480af004c02b8329159a004c0b3808b011f07a4962408b8592004c3b9803f0a22004c3b98057011e22f446282c9007e031c0458e99116e4f841b8816700fe350439f850b1f8a3a945b18263086603ea063c329018d0b2602b83290026031c45e801300ae0a3c7528167011e1dcc46288b727c2022c74c8b630592194c6768f3c859300ec45e93e116c63f14752837100fe1cfc219845907f2098c07dc0e50c0e18245a882c915ce2b5c5ab80fb29250b269f08b6329ca3a941b8807f29c62d9c79e86e927be34dca174263a7c22d8c1b88b5704c62b9c67d8b5284c701fcaee4167811e015c00988bd118a22dc3f58167006a3a646238263051f173c051916084c74f8403f8ea516c6597c5738ad7295e0f0a0b3c0570652004c04580c78bbe4252045c8bd116e022a04ec51519e9023e00980572abe22dc02b943d00261dcc55288bd011750a47a24057811650f445e88c50026015c047808b0ee601fc45b822327c2031c131809d295d023e02b88bd118a22dc0478b2f06e23a945b1807f16c2562c5a894e5169a53540b3806d1e6602f20b3cb0915f62c1457f8113051e1ba43d7840d0a8a5602047c8b727e63b6c45b805727e6022c00988bd118a023c2ed9128811f01fc9a78263295e2b6c56a8c8529c61ba43d7808f02ce4a0c5b4416782ce2eec5c0947f1671059e6428a4d0a8a226c4ed929f21a2446432f93ba811f2bf457b8b0315e62bfc16f889b24f5022e02b88bd118a22dc047816701162d8c03f943308622d8424594e500fe10dc164806d20760c4c05e4431961610c4586448b80fe2dfc5db8b691f0a546c1c993cc88632c3c9098af715fe10c457c4437966641bc5a48b31167210c644d93f0814b1d5c4a2408b82ce023c0458009000e22dc02b80130ee622f446282530b9219e46078cdd2b0e0074052803f03d2562411381d7005a00a425e926f0c122d8403f954716a22b6c1c1ce3516bd094e45b9433002622f4462807f12822ddc063934f04c64114a578adb15ba2a3c70f8261086e149c3ab884d2a3641bc909947f2075059e1928253127a023c02b88bd118a22dc0b386df1dad059e5b18c8716c2059ca064253997e004a047c013117a22dc4858cbf2769022e0098773116e22f4045808f0916094c34593b484a722dc5b088bd118a022c009808f09161dcc5b188b72866015c129868b05933a9403f8371279a2d2a129c057116e50cc3f180130ee6022c25a88bd011e122c0058431258a231439f844b16c607a494682530706007403f906f059208b4155868b06e240ec42494d5226e436a345c93d19790b2683794e50ee6069497b850f207624f4164450f90920d6ca6a8e00870722f475288c500fe22dc1928215042e0e0c1b8827d0e2a181c0728b4b279a38848374431917a004c045808f09163a94462805729ca22dca19877300fe1fac218952703d25624225801d16c608ac113830f064a06949da965f15d22b9c4f48ad72a0e2d84a2a88492c3910c60098773096a22f4462928d106600ec25c95850862304c303408f80161dcc9ad8df12a4e023a245c8b7117a50a404580132866015c3b988c5274e122c219844b28ce486ca9c8167a85253947528167190d122ea14873f0fd653947528b63190e2d740b383c3abd62ed45bc8d0d168d059ea19807f1d9e1ba4a86816706a62cf493d8b3882cf01fc57b8b6f166254749fd8a1e8117004c45b943300ae1dcc45e88c5001a580c0f38c490e8220cc14d8039011650a40b38451190e0f0c1929516878753945a68b5104c64f948474167916e22f4a1480130ee6580c0f3874110660a6c3f58057118a519c00e921b0456089c1878325034a53945a8876916ee4d3c4b194148117022c2e480a719b9022e0098773001a079c3a087eb2c0622f4462807f18ba011c9da8b6306e23a9447a8ae715ae585c5b0405780261dcc45e8e9921860c8452a86c300ae144434595310bc6122c22592970019015e52a808b116e22f40098e990ee636d4361894112160c8402b86072686143c005830707860d142718d15190d022e0098e990ee622f40b384b50056022c287405794aa015c367850f8a1e0032367c05714aa1b0c00987731b6a242c1908e99117a231445b800b060e27fc1a2803b190e4d6ca9846c38642004c86187731b6a3a6446288b70d86176c367893d003a4a5c00684b518e2181a25ac8bd096a059a52ac3210026430c3b98db51d3222f446288b70012295436185db0d9e24f42e48c710c0e142c22c953094ab22f45b180130ee636d448583211d3222dc45e8b612aa62d7c5ae8b5716b23af43f786df1d4a29545a94f459d7a519a643cb631d4a55bc03f8f1b15ce2b5caa449638fde258c82f91a3190e4e8a5bbd457171a) (ReplayFast.packedGroup 6 0x233c56a8c850aaa2d8a2f2cb210cb22c7a2adcb030cb22c022aac28128bd14ce4308b0e8a2b1e7c9d9807f06e22d8c25ccb510972185428a93948a6301fc18e93b506e22d8ca0e8b61097213dc5a8861517a22c7c3a9851597a22c7c5b68b830fea4a9a27bd395175d12e683d8ad285330f8c14c83dc896b36cc5f044b397fe526c44d8bc4893735dc1598ec0891742bc03d8306890b0704a82429985324cea026c8870b4e10f444e854714ae2a649fa8c6d0b1a3474399866b009a0a4472c447f8cd212cc8a540e3810618dc2bc40ab810a0c8c00f92fb0156037c4c78427129234f418440df81c6378a055c0df064617646fd814b25c24dc405541ef833a07ba229c8bd124a2f443078bdc886f302c17844318bee17d408483e7183910862f08771115d105e2ec88aa87a31dc404e40e38646173c8e680e30daa37ea1e1cd0b05e5044e089835b1dd50dce00584550f1d0b663b8904519ea45f449084f6859f056c61e42cd86b63a146818ac8858b182c206875b1561075e2e788d91182075a14dc3b301f508ae50a8a1b13a225c44a1802718a6196c2aa90de8137004c455890b115a1d2445b88bd18ee2b1c3bb95df045615dc304809b17f22ffc5f98ba517c22ff45a487a90a4e333c14d409b802622b44558c77158e08ac4858b570026577c2bb8b5d0eee533430488b701360b12164cc55018d0b163bb874917e22fbc7e68b410f520a6e448920a813722f4a0e87770e920a6c54e8aeb28f2194c462809a853722f4a0e8013116e2d84597882d112210cc14d8b5f0f52518a14dc6530cbe4c8c5a9422b802622b4aef8577260222dc45e88ab04561ddc4a08373039e0c12131c1d70f0d08ae0098c77045624e43c3422d810a3642115c0570ba60db40eb42298f060c948b4893b05a6175c781803d29f5086eae48bc48433170c302421397d622345ff40f79d7603dc41641d7916e22f40448faa82cf18b42e986791f2a322435640fb8b861ec44568325128103de32984332645022602b88b7117a1dcc045808f0b86175c2e9801d01123a646da8321252e50cc3f19429128258ec07d822d034a07249808167068a0c0c2be83fd01ee2d8475281d716b222344688ad5190a555c78d875727b1075e11481bd17ce2f5c81e821a837b1c24446905c81ef2fe45f58bff2b2203dc6cc41679c72072400683072602021c2b9802f0972150c8e840fb917a0f449008213060902263b98057011e170c2eb808b003a022419280fb03ce32fc485943d075e07cc45e8167045a06940eb825516c6170c45e8ea5116e50cc6d785d30bae06f410c8b5f2bae2d6210cc5d30bae170c114821916bd08a65cd8b9f27ee555a10cc5c31d4a174c5ae87ef04322f5c10dcdff177908663f791f5151630cc5468c85187e2b7455a88f520d25154467952d21c20a2c08c8ecc837b50cc5fb8be92bd62fec9ef8ba30eae36da0b3c057011e170c45e8ea50bae022445b943d286632fc48585d305562d8c0b38bf717d22fec9ef81bd1745059e45e88b728662d8c6d785d30bae170c0b38b4520de2cfc59a8b3904322cf20b3c5c3117a3a9445b94330ba6175c2ab816720c62f745ed8b9917ae1d5c4d0946882cf170c45b94330bae059a0dec75728ed059e5ae8b59169e2d4c5af87ef043103ee6b682cc8113015c045808f0bae00742e985c30ee622dc45e80fb1ada059c4518089037a22f49f0801d044e0aac45e87410fd623144998ea5238906f610d855b03ae00b481140899ada00740de8227034a075c014808884331d5c6ff4089a86622f45b093e11b5e1d047d987430fd600241fa80890afa18244678adb151e08645fc8beb2b2247d210cd43327c2233c56a8c8515b62a3c75295571b922d7c5ae93af0eae47d20dec1bd2b120b620dec8bd058a48020b3c7732c8203fc4a040fb811e015c04581db0ba6175c2e185a3116e22f407d815d92663a949f08daf16c22d8c0c48b5d15ea2d5c5978b59169e2d4c5a680c70dd2201c402816d10920d6c56d8adf15c2357c4f48d2914fe256c1cb92f51de63e7c35a83bd207e25d43128965129606d412b82e112dd03fe11582291ada0b3c0eb40fb916e22f42e993e10b862d840c48b2f169a031c0b38848818f2d5c6b38b52811f023c3f580570ee6229c4859095064a430c04588b7117a031c5b08941103203fc07d88bd1b5e05743298167118a0624b1541679d4a2b546428dc916c5057645e815d0c122314131954682bb15e48698e5e81ff023c3b988a7116e22f484a8325018e250442e80ff04321cf424d40ff8ee6015c04788a7116e22f484a8325018e250442e84170a2a217c623808b16c21fac485830f218636bc3a18167118a06f40ae848501fe089c30481a52a8e2b84ada895b20d62e420dec00726c253ac2108485037a4c046ba802e82cf1dcc02b808f114e22dc45e9095064a250442f808b16c21fac485830f218617fc07fc8bd1d4a36bc2bb8579090a0174462822729ca069407f8dab17222d2439a850e81ff539457489e905ee2cba063c08f0fd6015c3b988a712164254192830f116e430c6d7808b117a17949f4862d1272017486994eb0c0e50cc46286530a224f7433f867923e20dc4a7281e905363a94a3984852782089ca4f81a52cb22ba44f482f7086e2d82047c057212a0c9445b90c30ee6229c04588bd018e))) (q (q (ReplayFast.packedGroup 6 0x32004c0090119040e0048102800f001c08140a7800e029a2a4c3170e59121e57e8b01225e2c321fdcb1f0c2a2c6a0abc15717050c6e22685cd0b3d099e5858af915e23ef457b40d1810618f4212857e809b23044d281050f9e1f243d280d109b61b0c18d804d028622ec5b0877f04ce2d7c5528b2f16c62d6c3fa8b4d10922b5464291cf16a9099e9d98267008e2cbc5b18b4d10922b6c526848716a5099e1c38b5116c6099c49e8c0a84cf51945b1826707f611fe5dc8aff25be01b459c43fb871a0e1c03f8b79064a05fc1ee834511a22b6c6948cd72a21099e5b193b304ce0fec57f8afb160e11fc58043fb80da4b7c5aa426784ce2d220a1c7c90f9e22eca54404d8ab60fec5af964700fe01345da8baf17522dfc5d58ba7119e195456f931314fe3fc49d38dd715f901361fd8b5f2c8e0e1c03f877f0a921cd44678adb15ba2b5c5268e1f100e02b47f8868b1f8a158c1fe871d034a25bc32e8bc9167a2f645cc835b02861d44026465d8cc2195432e8bcd108e2e5a4b7cbb9177e2eec5ca865b0cae211e3a8921113ae36a2403c38700fe4e9c2b38c351c3a363c57f8e1d1b1e1954580473597a62f7c32a8bc48a930fec5af964700fe15244678b470e6a2f7c5e28b8f1fe253ca2a4cb5f2c8e0e1c56d8a4d0a922d1c39a8ff1113d15261fd8b5716be2b7c53f96471ba62d3c7f88b4d0a924d021fdd64700fe1bec1d783251aaa3cfc5b088cf15aa321440383fb16a1201e5e19077178d0fee9d98f3f16ae2b7c53f8adb1a522934b23838700fe16946dd85890b160fec55883590992118c09a841302de26bc50d43fb9e7e4eccb23838700fe02b41fd88cf15aa32145ab880717662edc7028bae87f74ecc1028c2b07f5201e79f93b315b62ac452680af2a9d0c6e3e7831b16c1156e4858f0d28490c6e3e788c10d8625bc26d80d10f921e9445d831a8a932d5c2a4807f17062184423454980fe201c56d8a4d20010c6eb23877f1f2a01fca1488cf15b62b7456f8a4d1c3e29fc18d83251e162174971854916922f5458792ff17c115262a485472a9915265e88bcd17922e5c3fa91e8863701fcb239429119e2b7c53f941d12822d7c4b0885d1cda4b8c5ab8cd90a920c6c7df855a92df1f3c5b080d109b61dfc7ca88c30d861a243e787c919722d8c46087a5276a2cbca0e837112de2d2c5a887cd15e91b0e26d877f01a226943e48b6d0d863e542e1952f03fa22ec14d863d13561194969868526451b0e26d94370d851b3e642945e8d87136c5b6877f01a223044d287d10f9e1f243d286cf134218f42e9857922fa01744618933276a2dcca728b63017a1b0c605854d16711b3e26d8b6d01a223043e787c90f4a2aec2d18c0f284a1b3c5ab8c4918262d52624cbc516721f745ca8aff1702149caf64c138a9a1954a888d2914f62d3c388c6550a4e3ff435c860f0e21303e55d85a309b62db446087cf0f920c946aa9429181e2f745e48bd917322eec7738be0981f1f243e788c109b62db41928d5528522dcc79f8abb0b4603443d28c13181e2b546428b63242e1f24a2f4c1397a22f545e68b9718fe2ee2607cebf11222d145a48b41166a3b9c59c4abba42e136c5b680d111821f3c3e487a5181e0c9495b8d5528523cfc5b988c311222d8ca2f8ae715ae2aea607cb570f921f3c46080d10d9e509426d8b6d0f4a230c5b08b53182616b4607816d16b62d3cb1587512bb1303e5998b7d181e2e0a609caf315f62c04607c8910c1e195466d4c0b96a62de666b921728be2ba45738d2915ae54445bc85af166a21245be4b7995e6212457c4b7397f62ffc5f88bd317462c345e28b6f8b5e3b9a5b6c77f07ed2da6479953f292d156e57d8b030ab63fea5b3c93d22c52b2648591632851099e03f8b3b20e2099c59b4ab195be29fc35a8b5689b71f243e780d11176230c26d4a55a7a22d2a4ffc77d07ed268649e863d0ba605fc863498f96c22d345af8b63165e2c4c5ad87f5227125be03f90431706055c569496396be2d845978b6316b62d343fa911d1625251609e8c0690df16c45a748619706151c5bf485f8efa2d045c48fcd241e3ac4ae7485da13a59145d548479d7e206668088468d171a2c5c04807a2ea3afc59d47699d222d423a2d5c71d7d1cd65f88bd317be2f144e08ba28e273ac46d4468b97061a2c5bf471197be2e3c0b68b0c8dbf369c6e08b7c8d9f50947ec8b8c8d872cec9228b6c81a322ec06846ad8c7a01f2345cb850caa4caa31bc1c7034517fe3348b528aab1b7445186e08a632cac58d92bf163d14563a98e4e897334a47bf40d191862694068963501a223044d287cf0f924ed45b187a5283a0dc425c894113fa31e4b19879f09b214547468b5f15d61fd470f946f169d14562e187b10e2233fa26ccbef16e62f345928b0717122f6415e8e228973174c91d4123a2962d4a068c7cf11821f243d2807f283a03449da837102461d243bf8b6309722d82186c61516a1048e091894113fa14c44544123a76a048c29880d7158a14545b0412386420734a5585df1e1103463e78b610fa20dd418e807f0f9e23043e989a50f921e942aa877d0efe1c4c068830d00ba048ca47890b127a591c4678adf1936136431f8be1176e42742b344d9ac8e507426c8b2516422ca458d8b190bca3dca26cc4d916bd155618e941d00fe22a4485893d2c8e) (ReplayFast.packedGroup 6 0x10c3c180ff02ba2d5c45685c30bae11cc5a9415d9272174c45740ff9e66145c5ac808f00861e0c5a682c9111a232472c90b72ba603e4567808916ae168c2e18b631d4a2cbc00e8b551e7e03fc1ad860f03b605746fc4043969a0b2457a8f071626031402180f9165d0b2648e891116ae453c5b1404396b62d741648b4f00222d340628b2f0ec22d4c2e188ab124624e45b1941d16ae16dc0b6921d1326289c54c8ae70182030c9688da3105a3ba402183b08ec32d74374847316ae24e42e988aa88e72d3c2d78b5b169a2d740b6870f16aa3e2c9f942c98f0211ca047cb59011e0b24589875b0e9e43fc5a742c9811e1d2416484738bae22b2164c08f0e922d745ac851711922d3c00e874d23362d6c456890b124624e407c80890b46170c5b18b5716aa3a9407f80c70c1e076c0ae9290811f2d345ac888d0a2e2bd4799830f1aa60c84597808f169e1d345ad8e5901122d5c5aa891d0b6e05b43078ebf11262b6c56f8473132a29fc06086b50122194c164408f8a2e2d646a98321165e2d3479993210bae2d8c4888c3b15aa32140478e6f19d22d4ca2086530cd2031c8cf8b54811f3ccc1908b2f169a30ec570895b15aa3214488845f06b62bd45ae883712722d5c8358f05011e3aec4628280811f0e541cb81f316ba2d645ad8761011e2a845aa903f12e212ac6214d538e9222341958b130eb61d3c5a78b5b0bae229c48581208a2f3ccc2ec8b5916ba22343748d53264253645b18b4d0a2e3e8c187832906462c4c597835b187606cc56d8a8f13d21c346f382f09f47488c5ad87290e9e2c4a28bd4d9169a4c845b189110a2e360619483231f4d354e5ac8b5d0dd23ccc5a78fa3064e0ca41918b4d16262cbc3ad8d81018a2d2c4888d529f472d3c5ac8b5d0dd23ccc9118b5b0e9a3e8c5a684171216248c49c8b6316ae1ffc5b58b5329ea02ac7d3cb13018a2cba7d1c93b1f2d3e2e3ff8b6a9eff2e6c58c8b7d018a2cd27bbc54d0cd6025c2c540038c2a000a774c3971dd10a4639982910e5d3dce8f688d2934f4c8c1fa89a680c7018c9f440558f060864a7a80549ecb10f44168911075a2a7c54e8397145a2bac8ad8f769ea3170c71f4f45808e1122796c21d0be93b8e44d8ee29e07185404f4d358a9a183c69a85889dff03645b0493f8c72396a1eec59d0b32028c8f840a188aa115c0504151917a2ffa081c93f06ea0f741ed817f05a200ba02cc6871211001e02c8151000d016602c815102053bae5a892bf16a93b5e5d892bf179d3446688880921d13b3e30c88ce9d9319bc1cb88f69d831e944754ebd86b644ba74fc92f22d53a6e0368caa9d1b172c8228451127a333400d8325212939ce7858c97064a006a736c5df2b5534b62d88d2c9cbf18c47134e598ba644a2723c32b21ed38e67df89cb14f938d63b285d7084a126424e844f183532de2e98cb68aff174c18081cf0e2e4b342bf42478e36332c0e781c70d59070e9f492cd118e070c12381a29c5b174c77791a12476053c711c4dd1a2938463ae8e4e9c1b175c73a4c6d8f52536a0e8c19d03a1272e18b8011198a3bd47d892048ce319c44e54c2b88a253da5b4c6591c222da24e0cdc518562682401c8030b1d0b6e30589c084fb091c13e81a3052e0b6a634c77718d1306ea4c8d048e1f183c32a8e0d1269163e2d7843d0a9a22745138a570b1a31b404b8f2c809f34a454d85890b1e1c3c0278c1a8167170ca7a8605287a1e0c4998223016538863298c548e97196430585470e96244c4d08ae9149a04ec2b14e1d8caa185448c86a51f8d38162f093549c032494a564dfb8bb222b2283c53f0076141ca924b698cb222645b440c5818a2122278c5271b4e2154278828712e1375e3ab87bd0362411a6e4c5cb19a2006c3b884511be633326dec6850146391a6dbc3971d3d36ce3fe839511e936ae33291f680073234001912a9b33225483287070e0a06b42024d8f934a332a6bbc0830fbe1c64213841f1a8b35140174d758e36332c0e780870af2191498088c68b83170452c46f78dee1e6a6a2d5e100f134f600693089a3b1ea43f786591a5e369c43b94b69a2b14fc28286810b310b1e31c92cd0d7a1afc1634d0da4aa4422685cbe3173a2fc45d7915117b1340637380e099db2f7c2938bfa99b71d947e68bd899b348147df8b208bfb226c2fe4aad923e2ab265ac3172041133644d84cc959716ac71644ff959613fa398c8830e61322e48d92b88cfb509433e41139122044a643c90f28c5237ea1288de98bb24549534c53a7c24ce2624c9332b69311647692dc986b223c7644b7580d62dd250fc9131ee523c648988f0820301fc0804897912e287a465c91d11953056ab98ece9827051464543c391220f0a070c89d01c1245e48b8e22962b07cc58a4549923e1522607c7511829302e790945e840f23241034893923a35120bdc90f02f50b1644982c488ef1fbc23b4be18aae4ea25dcc31121b92de603f95ee96e71d64a914af78ea652fa301c88f0c052aee4498fca956301fc6de49af922a3bfa4d0c899262925be0058cb4908f0c4c90441158dde0452403c89b22cd1f3e4488f8a8f93226c6224735912639ca396c88f20551a2e44791ea8c4316cc310465d923e449a2cfc74b28f9156e2d2922081e7226c8c540db9d32036a046c89128690036079800c80f301e400640418082)) (q (ReplayFast.packedGroup 6 0x26cc52b8a9915aa5444a02865306a6242446b8cbd0fd613dc3a494b121fa18545cb46c1906e01fc592879f059254f458c43b1851232ec02c8b4b1176174c03f85db0bbe17242d18925117a1354454920d2c821d2416483b10d462c6459183fb03c62c6a351ceb9165d0ec61d8855089ab23245a585a3117a0c3c45284d5045115465888b1f16360fbc57844d5917a07cc16483b108e709b41ce803d007207acad795fd07ea3f821d8c3690eba01fc5aa83b1175a4c7c59b43b18c2a078c59f83ef16090e767dd826c86d32e5c59a8b9307de2bea164cbcf17622c245a18b27062a0fba158ce7916a10a262ef8af511762d7415889250b46174c2e482891976232402c883700fe176c45e87a916b658541648caf16a20da45aa8b1306de2d3430a89cb15ba235a1b4cd5116b2078c1b2c61516a90b262d185d30b9232ec03f88bd0e921d945aa8b5116b20b0630a81e28563176c5a74289997601645a58183117623b42e485d3146e176c2ef85a3124a22f4391889d0512544432989090fd62d741588a9923b90ac65538c8d00fe1bbc3d4910f0f360b9411b8b55169e2bd45a8828b8c2a44ca144ca5b153a477452d8a9d14ae2b5c646889d00fe2f3c5cf8bb11612185421e8751032e44cc1aa87c111ad0a16b0a82d70df9016602c8b5e84af2f4430a88c917422fd47998be7081a078c9c58d51149a585456d84cf11ad078e20687af27162a4478941a98c2a323456b910f05ca44cc1aa87b711ad016645d8b5d03522d6c492881700b224243b586c11ac106a60c185c90ba6176c2ef89250d3e06a20f0cb0100da2ea20d4c6ef01b22d2c4768a3700fe168c45e81a903c6078418788a504532d8457a8b5516a22c4c1f78e7e83c753949c98b1283c3227439189dd1426544432989090fd622a43a4878321fa2c620d4c0d9117a06a444e80d900fe2d845a78af516aa2d443aa8615050a32349c5840d1d0222a20d4c6ef113a2d2c4768a3700fe22f418781a9063a53944d98a4916a22d845978c1716aa01b489541a996c22d3444e807f069a2d3c57a8b5516a21d5400882850c2a2dd46468ad7221e4e2c46b82e705ca1ed20c1c5c916a5057649288ab22fa1e1ca56812725ce0c940c140ff8bb61e148be40b9966246841fe88c30eb21ee441b888d0df623b48378b431aba16e41608365156a40c2047c8ed1666078c05b40439b822b8c07940378a2e3ccc5ac8b5d111a00dc0218e590ba62d6c8b4801b16261d3c05c8b63283a1ffc0478b4f0a761a8c3cb843307fa347a05cc5d322d22c4c72c8b5b263a22fc05c914e811f2bd402185d322d22c4c008845f1cb22d6c3a7801b12760ebc44688370ffe023c5a98f5111562cbca97830f03664dac1fe8a8b152a33e461f89cf13de0784a4e821115ca095c14482c313a62782047ce5916b61ffc2d7815d28c22a7c1fe8a1327d248545aa404392762bd45ab80430ed632fc7bd8ce91c1a32bc3d88b13061e168c5a78b2f16a6031c008875b03664dac5458a93152a32144cc8a7f139e27bc106821115ca0a0c5a588bf16c6243c4e18cfb1f3e0e72021c93b16b6010c3a6874f169e2c4c2eb856080872d6c5ab893b0dd2010c589878322d20c9411487b10bae3bdc3f58b53169e2dac5b1404396b62d5c0218b4f011e295c07f8b63121e0ac207fc93b117a2d5449a8b530b8622fc7a888ab01732d2ca728b2f061e512a047cb5716b6010c5a786e9111a2bd45468a3f017247d43828de50f66368448781a5035210045978b631ea20da445e8b53018e2d2c5aa817501d2183c2fb4043a642175c8418b63063a243c59782b1151a4daa01bcb5916ba1ba4446851715ea3ccc5a6808f00860c3c07f832b162600dc5ab891d02da04845ad82c9169e4c842eb8b6305160ac2164cb57002216dc05c899314f2030404882b116c622f45aa860f0e1e1ad47108b5285632b9c54c80f727f22d4a05ccb570dd222345468ad705821c146d088cf1d7e2d4c06384010c4a2d548b888bd0aa22d8c3ff91a4806f2c4c00d8b4d0dd2223457a88370d3e39645ad803712222d8c45e932116aa2d3c05c8b53242e05d41428a41151a2b5c3828da1080222fc44688c916960dbc17388d70c3645c2142c011059102e62e98e952642396449c88bf19521a0c1d2932308b655ec1d4814b1252216c37140379cb22d6c2e98939061e2d343748af5119200dc3c08b4f00220a1415882c113262a6457380f716c622f445f8ca90d062d545a583a506de024499189a723fe116ca04857b15ba55ec205805d155225dc09880b9022a3b4a1d6c65326450b064468a8d15ae1c1446783fd2ccd0ac65a681e10562083c16089c6850b00445ad869f169a1ba441b8b53242e0a145b188bd16aa0b04164ca9910050b06446828b951a2b5c38288cf07fa18242bb42858b5e10f41d683951ec900de72c8b5b0ba624e4374888d0f623a545a9921716c61ffc31793f102ba2a6454e8a8d154e2bac8fa87050f32527475d91bb03520a2c01b415d8ffe20b44f384330d462d3a07fc043061e023c5a6851715ea2d745ac88371e6607cc3c18321165e03fca418b5681ff0d6c374888d123a05b460f884915b62b745708a8f13d21354554895b0e0a4bd40d68f0505820ef44ef89e1050a27444a18d9907ce364cb134043811e2d345ac8b5d0dd2145c57a8f330592) (ReplayFast.packedGroup 6 0x57465d417798d22d7a0aecb5f024f06fc4fa41018f522bda058c7f90fed029602c8925117a2d6405287eb01620574777917d11561d241908177117622fc040882b10522d2c34388b3286632ec093888d28662d2c0d481012866055c30a8c8b17a1049e0938229005a06a429f9130845300bc96686db09ba15da0d4cb4d16be51b4589417782ba249402c88ab064245f43a48eef01620adc05287eb16b21e1c06c881f1022216c3438e630db6182445f8b4b16c23ccc01b888d14da0d3446b8adb151e0ac4382415d814a0164492890722fa057440f881d10b600fc371817702f224b20aec229124a0164455917d014a241c45d80b11c021e1c418832505da057207fc30d16a902c615b8b5900b2249407f8eef117e22ec2b08b4b115645b473a830f29ca22cc0588b3903522c7207fcb5900b2249445f88b322fa45b473a80ff0e920a145b042a7854e531215bc0590d060e9495d868300b2166c1d280ff0d121dc44928059014a0adc455830f0d062d641a8803f104e22cc45f92951696122437180cb0dea3be45978b1316c22d7498f8b5e874b249402c80a50d120adc34183a5105620a46539049007d0e964928059014a1a2415b8683252a144c0ae8351917620c215bc683103e207442d803f02e71b8c0a5859a814b016449288bf014a3bbc0b982b706a21a0c4849295059e0e942cd80812afd0e76abd845a86a30adc052892500b222ac190830f22fa1d240b98eef117e2d2c5ac8b4f16262d3457a801111662d841a88b5111762d7401b86e90f0e0b3c5af87230d0e0af448d825704fe2b6c56e8ae1151e27244bb895b1b42254c02589bc86a322345a98af5169e16bc45e8b550c2a078c16042b7924a22fc02c80a51dde45f43a488ab064245b43b88b5919760a164468b5b16be22ec5a6891b1cb9095e44687b9245502961148b5b050a249402c88ab22fa1d2412b822916b222f415b83250f0e036405288bb1252485c5a78b5516c22d740c48037150e2d4215bcb2f16b20a14492805922fa095c11488bf117a0adc3c18d4b059e194c341877b242e22543738b4f15ea2d4c2d7930a859f24240ec8c20856f2d64142805922fa08a445f8b4b0f0e036445d8b4d16c23ccc8ae8b12850b22cc45d8daf01fe01648be8781124a22ac1878749045222fc5a58b591cc650cc5898b2f03661c1c54a89ef18ca2d82058c0ff00b245f43c0892511560c3c3a48b4b16b222f459780b10b02485ca198e631b5e15344d98a8b29c21c1a058c0b1163d095e45f94e48453249402c88ab061e44a45ac8229117e2d2c45d8b2f16ba2d7c98f8cba845301648be8773162506a65e28bc3263e2f02058cbd317a24c7c5e740a587420e8c01f868700b214d41e48e4280b322cc2e98b51124a02c402c81a907421a1c1d1803f014a0c7411488bb010250cc2ed96151aa2174c03f85df04ae01741838309068a0f041ba81a50a5e1b843048b6111ae2b6c547828484af02c405280810bb62494b0a82291aa222ec47685c90ba628dc03f85a3117a0adc2578a4f1866095c11485d300fe23b42e48a370b4602c445d85db124a0294b0a88bd056e12bc5268adb149e30cc0d4831d010250cc6a8861511ae0d1418281a5050b54d45ac4257abd6100a0d4c8bd124a168c2e485d30bbe176c4768a3700b20e3445f80b11176029404096150452479c03f8b4d28662d2c5a88b61069a095c48d81a91f82281c7ed42298162029404088bb117e01642ed85d30b922494906876511660c7414281d9187a0b3c3359473029a582c2aa40a58bbe2bd405880a52ba60c3c3b580d9073a22fc5a588ed0b92174c51b85db0bbe168c49288bd16a22d3c597822906a22d62052c39d117617242e985db09aa168c05244d58bbe2bd2052c8ed146e2d7c5a88b4f28922d745978b5900da103437480a4873b02c445d88bf00b217242e985db0bbe249490688b3073a076419586c116c213545af46c18eca205c3b78fa9042a51cc38e439d8eca0e8465f839c8cd735ec29f40b18b9202c45a94667993a074a2c6cb39282601b41a3834f13ca27b44f88a111936498c19d85670ad217a42f68237047a441a201c403220106a656b8a8d00fe48acb008b7e816322fc5a588ed0b92174c51b85db0bbe168c4929217016206a45138a57153222cca8888bd16a22d3c5aa8af516b610f433586670b1a02543608b130eaa004423c83ff1fce1ccc37782c08d8307cc4fe877f1e1a24cc11441a98b92485c45f8b4b11da174c51b807f0bb6177c5a88b4f15ea2d6c0d482c191762d72144c6151236331a0d4c8bd16aa06a465d40b196b217242e985db0b4602c45ad80d9117a22ec5ae8b4f00fe1d345aa8b5105822d82058cb5b0b92177c2ed85d311da28dc5af92170b4649b414486e716a22d3c57a840d087a16343608a27153211d423c8fb9016220f412746c1951a29cc7f983b1916a2d82144c6e70ba601fc2ed85a314ae296c5468a2b153a2d445a7840d087a3ee423a883d0e09060e0368b0680b322fc0c188bb0b92174c2ed85df0b46249402c8cbb05120ec45a588ed146e22f490b94e50d820da437c87510ec32d043cb8bcc8df30da403f86f90ec22d043cbcbaf07de2c1a3b0c07f2a7a2d7237ccbcd2a7a2f3a360d4e5242e232441b8b4b11da28dc03f88bd061e24cc35186c11bfa398c7308b590df2)))) (q (q (q (ReplayFast.packedGroup 6 0x46494a859d0d0a0654969893e82331ec408c85c9224504662e488ab061e1ec43a480070252016402e81c507fa0fd48c4912108ca4634015802d09824e3426e877308ae1cdc39d8229029e194c342944f07aa0f3c01f82a911d608bc6d781c3065a230ca198243017204645f4890d17cd04667988a8b187e51745fd906917ed02e6a198daf16262d845ac8f3115162a546198c8513de2b7446794550232092405c8b44849306cc17b88831e3509160df8b5e848736bc5ff8beb16922cb46ab8f1703663d3a0e1cb4b29522d84aba81c2838b01742e488ab061e1ec4003812900b254bc9f4857719fe1dcc22b873708aa182431c92cd0c76493419584bb283230bc62a803f058e2d2c46382430f461e940e18b1316c62d846d7890d17ce2d142678b151ca5070e5b09245165d001e09485c900b2001c3d888ab1c5a0c8431c92cd0c761e1c0ca912108aa1cec2bd947b060251d40e141958b924a542ce868502a74b4cabd842b0af5001e2e48129000e4a542ce86850d7a4b4c4d54007925e01647d585c902a622b49648457000e46844d5842b060251ec26e8f2f24b9001e2e492c9191222b4187892f121648ec777812900b218b435e8639259a315421580070af60bfc180947b25aa0ea41228b4b06e2231c13e87a5169a2d7c9388b5916c20dbc8de91fe82a71724094815326be15ec2bb93e90b9248ec62a8007125e016496a83a91f564b34497805908aa1ceca3d82450385054e3a4892f12161724777812900b20ff489083f5005a18e426e84e51356018ca3d81530ca61a04342845b007e1dcc39b873b05ba06544618249070a50cc15481a5071a2d643848a8b152a32144e7824b038a2d7a125c059174a14cc59641c591f206fe3f78b5c832b0e9c12588c682a7172491d8eef18aa06546f041298b92020c69d832322a604a48e69371010a1b5435e86392722448499141298106172469d892f1216054c5af8059025253bc00981bf283a2d8c70d8b612cbe2b9c56b8b5106de44bc5aa41bfa9de172446c8d3b125e242c5af801311862d8407fc07f01fe06a65a68b1316b62d74a6191e51eb504a604185c91a7624bc5b080830b9234ec094890b16be2d645a888c506ca1ee403f88cf15b62a3c5a788c31fe505d602c8faa8253020c2e48d3b125e01647d5805916c6020c8a985c91a76054c5a6805906e21dcc4978b4b00fe1d244858b5f015a1a7c5ac8b4f16260dbc5b08b51057a095c3dc840d23522b6c56a8ae10ff61ff454789f112b61c141dc888702e20cf2041c15316be17240048083025224bc45594ad1c2e0c3c0ba817d117253945978b4b169a01fc48a83471bd621fc5898b5916a237345a7417d80b22d8a0bac92f0b9216fc31d80cf0dca388c8d0412980120164041815302521dcc7d54153927a3d72094c059276a020c004874916be2d845ac8b4d16262cbc3dc80c481972d845af8b9117d62d24051cce51659020e8a68b6100b217240048cb9229a22b49da8f950106028c5ac8d511b022d32051c8c32865020e18793b51b5e2d7c5a58b612aca55c4a53400996be172402c88d9001232e48a688a702a64ab496484570cd604a404186090d7a4b342cd80a3291a00fcaf081c503d61e948848e2716961fac0658b4d16260dc45dc8b6081972cd45998b11168e1d74a3640838b9222b496492ad08ae396c065808300f21a14930803f038a3cba094c0090b9222b446c815325924ab422b866b02ea229c8a68cb9003e0164ad68c4d158207140ce82dd1c4e05f492a8c3d0496231c06586cb0b2e037491a8ec702520d0a065c5c90b36032c2aa417d989a07149818d730b3649ac38c82a704964e0a0bac5c90cf2337406580c90aaa3c3c38a8d73141d054e8a68cb900b206a2004c5c911b22d7c004890b125e24f402c8765165e2d345b08891014a2c4c0ae8b5a814b5074ab340098eca172446c801f00b23d74052859b0b3a194c3408d1308b6002c0a9800902fa1afc0ba871f185209dc47581a992c6511c461918682eb1e943ef896280131d945af805901ba1b94304812b001218eca2387650e924ed44618b6116c65104573898f15ae469a0a9c53f09c200b461440a58b9222ac06580a50ca6054a052cb2f1eba2d7c2e488d90eca029445c8765169a2c4c5ad8b6102bb04046e140a580b250745a58371014a22d45b194cd11fa2bbc4ad8b2f10e63f52052d41d276a2d8ca8a8b6080b3249402c80a518d245f4455877d02ba05d465380cb037d05d6052892502ba01646348b5f1e2a45f43be877f18f62d4c16088bf02ea2d6ca728749117a22cc5b081a9166a049c58841a98dde1fb4080889116321b1458f4175924a057402c8fad115505764928059014a31a48be877d035206fc0ae8eef117e22ec459874918f622f40ba41bf8d06054e2cc815325cd06a645f815d1176016405288b31dde45f43be8749124a22ac63d8c69117a0f1c0bc81a9121205d42cc859b0a260e720bacb6116a62d7ca7281748353249402c80a502ba3bbc45f94e5117622cc8be877d0e9231ec63488bd0d062d845af8b5302eb2d6c5ae87ed165e2244377817521fa2d3a0aec8bb014a01648be877d124a31ec634815d0d0622fc16788310a1105764928059014a31ec5ad8b4d014a01648be877f16262d4c052805922fa1df45a78b5d014a01648be874918d2) (ReplayFast.packedGroup 6 0x2b7c0d98a7f1ffa0f9491b8f690c022bca1f2cb3715fa378c5d343cf80b22f245e58b0122a248dc5d443c996be1fc43f98b550eca22fc5a583cf283e0f221e7c0590b4616dc30083c797ae0f1c59e43c98e461d241c283b8878f0c5498f43b980b22d5a1c2c0111232149c3078e0f15b62b7c5148a7f08f640547fe8fff07ca0e1422343a9885e2d8a1d2c40d0b6a158a153c5d31ddd039e5af810f0eca0a9c02c874907161dcc07387ef16c5039e02c93b5207a50cc5fa8bf7164e2f3c5c58bf9111a339415e87fb0ffa2d0c07388cf11a24e6476b861b0c320d1405c8c1917820e5c4b3889b1b6e484c577831702c223ea073cbf5111a01645fc8b9f15b62b7456a8a8f1a52387c6428a111c9e148c1d287050e1206c4073887f0c363b2460c40e78dd6221494d8ec9183225446038a3b20ca12c407385fa874b01645fc8b9f081a11ac2308bb11dc602e45e042a7821e1d94a19877307161d24a1282a717ea2fdc5f28b9f164e2f3c5c58bdb1f8e149cace42a7a84a043c3b294330ee60e2c3a48b5f054e0e945ef8b2117ae2e146728b3c874b36bc19c8b2b163e1d1458b433986720ea41d28f7f0c1e2f2c2c28b3a87532e0c3078b8e86730ce45c38b8f16fa2ccc3749086867336bc15e8339074b2fa45d18585168d0ce67bf87131c1d0a9e087876507161dcc3a487f10fe62d5c116c01f054e2cac58f8b1916462c5c30786e922a23f1c58d8adf045a29fc7df8af0854f5094a19801f00ea2f4c5f495eb17462e3c16285271c222ed455b8abd157e08b44e48a2914fe256cad18b0d240a1f6c98b86a103621844306833926cd01d6174801f054e3b7430786250c46187c1168b83172e2f2c58085271c220c5c0b680110b6e2adc55a899515ae48bc7c98074854f007c39182a7170e2e0c5be86e9058a3f1c2938b7f15b62b7c1168a2914fe2be47fe8fff1fda0e1632d8c6e854f0af41538385126e2e5c5cd95c71f8d0e165828b0115f63f1c2938eb11c210a9e00f822d2b8e2ac2116c3230bb24bec116410f87161d24a66838516be0e94153877f003e0ee445e8059075230e4a128527253a2fb45928bcd17121ea43f887f30c1e0af449b885f021e2c1c2ec83232c6608b21e0c5b70a910ee66678bf287530a9c3bf838b16be0e941c294cd0e924a745f98bed164a2f3402c88bf0f521fc43f98c3919b62d2c48c860f021e48dc58380110b6e0ea4707960f11aa21dc43d860106ae0d542e194ed0caa374453d8a791a5228fc7bb8f2c87532b6c56f8a2914fe11ec7fe86b308660eb45df410f979a183c48c87a911de2ebc55885b115b62b7456f8e49149a387c53f8409225631646e986bb0cb6043c60c42a787162d7c1d28385299a1d24a198e630f0e098c0f983a9075e0c941dc87ed199e2f945e7805918723c9c48c91511f8e4764722910d08160a9c5e085c31c850ee61d78e63074a2fcc5f18bcd00b230e468589190c1e3f1c8ec8e451c86102c15385c3177d0ea694e94cd070a50cc1428bf317c62f3402c888d18724f2475f43a5973a1fb45cf438b96be2d743b895b6870b2fc45fd87ed17ed0df631186250a4e2a4c5468a7f156a31646118e55214d0dce5af8b5d1e4237bc5ad43658b924a542ce86852af50d463b28372866b1d9438c430d98a212c217fd3530acd0bb62e185c92aa10b3e3f791c2858f0ddc14c8304857f16bc90a42b78ea2383c7018dee84130c240e78209060d0ac6426885504ba0a1c76642a78a4e2b7456f8e1f14fe213442a825d050e3b3415f90e313be1984278428591924ed402c93aa800301cc000944484fb10943be85d7093a12642828c1a849723b48a5866906e2230c78d4249971e2e143b2824b00ee09241fe82779fc21c7438c819d10ae389a125c90b170a16dc58b8011015a2e3c22f8b8d1282149c45e8b830c1e092c3f58821120a2e2c3d486df24162adc55e807f145229fc23d871108664c8c5c0424b971e2e1445e8b830c1e2e3429385b7162e00447d4843308f6289c5158a2915ae28fc5538a7d156e3ffc35d865b02d222ec45f8b8b16ca55043d48c5919c621e443d88d5043a17ec19a879c84931d9448585b7162e004403b8923166627dc5c88891049210cc23c8a27145e28a456b89cf0496389c0ed820d034a1c6c3d294a71d7e2d2c4628b828497242c77688370fd6311c407885702622e2c38d87cf034a083410882830586132c4f0851b0cc625e42508c2284931d943b182438e86206c42b873903d908a6320837d0c82073c1858641039e19143ef85750e3d07165898b4f0cba2d320e1cd790a7904662e78c7b1202166a004c5cf22520022065c1cb044d02e609485c9000e046405c86bd0c7218f462a9323022e447c2bd40b9800e04644978daf127a242c094801d00b246844d5805d21a6070c1fa842b005600b4472838b249a506462a81fd1312194c9a580b90ee656c40f489332866089c89e8a0306862d2ca7280cb2cb22ba457389e915ae529c5f48b470e422e3a065cbff248a2d2205cd1a103860fd44d58129000e10ac015924d283204644978059098224f46a880cb165e24f451c8c550ca626ac02e892f121602e40e28b60817326ac02e91a107fa0cb446180b8838b2d2caba9244838704a44d585c9252a167434292d2832b05146728b2481472ffc5c88beb01462ff208cc1290b92)) (q (ReplayFast.packedGroup 6 0xa7c5a5855106d20b243f987f103c22c0c5828f4715e507861c283c682d309140be40df801256e406e87eb19ea037c49e85c9115d037e06e8cb30012450c03a82451dee519a03ac00901ba01d41938ca480eb1fac06e95b9001201d47d48433197243343918b5f048a037c3d88cb31216249c18e832517f22e948318bff161e2d2459687f30fe216dc29388910eba00441c2847b17aa289c56b88c5293d037e3f580dd2b72002403a87411972433437d85810e462d7c122807f10ba037c77b8bf928522e948318bff096a2c3c5db87f30fe2149c7078adb15ba2b7c5268e1f14fe374c35d813902d225c44b58a710cee151c97f8e4924220ff44b281872659037e18e863080eb1d04498914322221ec43184009ab722d7c12280dd0fd600246598075219a43dc65285a30b92037c45b88b300b62f545c88bb7174a418c5878b2d0c1638e206fd5b9001201d487b85c90b46037465287eb219a00749068cb316be250445e9647117e037c5e98bdf171e2c345da87db1746151c53d8e39149a2cac44f884b11bd037eadc80dd0fd6002403a920d21ee17244a088bf169632cc45e964720b606944858ca5219a01fc5af954115b62b7c5268a7f01be08b43d481e0845b250445e801d17062e145be8af9073e09220f0cadd1c3e242c62492eb085e2d3c5818af10a4e384206fcb8b173e2f6c7df8b0880eb002406e88ad2b7203743f585cf0b923ebc0048cb31152242c03a825302320374454890b00fe2d7c45988bf2866591c5a588df0546128416f893316c2098415a80bd08f215c40f04075ab72002406e87eb0e7e16547d78df10b9e17242d18741196648cc08c88b3117e31c4984805d00fe22f445996472866128417f8b50801301d4adc80dd0fd608b400486310e810026116811900b2037c45e80752c8e01fca12800916ba56e45af87eb28660a8c223845b0b8a1284130847926a63182250d425191a293453c8adb119e1f6a23cc85d176a2bf45bf8ddf08d705b4449445b8d1e433a223c009045a0caa151d64700fe2a4c6198c9b15ba233c5e98bdf168e2c3497f8bb4845b046402c80df117a01d4b23807f284a00245af8b5d0fe21fccadc80dd0fd60c8415194331b92116c6a88c33045a2b744678bde85470c8402c88bd2c8e3ea482d8741034a399c15184471202164c4534447917e2d2c866832100b2111c484445b864201d408c8059117a037c0048b5f16ba1fc43f995b91b9209846a8822c80eb03743d8811900ea240462a4075823256e406e87eb1be21d047d787b101be0164a1288bd00122d7c5ae87f10fe6116ca0c81e706562bd42308b8f170a2df458b82490f521d7403a446196260af45b08b5529862d5c5a7860f0eba24da22dc5c3023256e406e87eb1be222fc5a58faf0e821ec406f8059284a22f40048b5d16be396c2bd860909c6193421591250e36069410a844795ea10be124842f17be2e8c59585b71c7110be3d4842e84932df458b875d049110be9b18adb15be272453f8cd9169d04661228b6281bf00245ae830f2b722d7c12280dd0fd6453467a842f064222cc5c88b0f20c62e9408c8d63207a037c709442f91661fac06e82452b72002467a914d116e2d741878b5f16922e445879063023240f43d386e9174a56442db8585165a0a6c5db863f067301b4127411980b643347d48b2d0e822e9421981db0b6e1d740088527014711ec63e8dc680132d74adc80dd0fd637c45af82451f5e0ca419185cf001222dc8a68403114e418c5a48b91174a2cb42c28beb1f521d0422b8631014600e47338d9481471a6401f8c5503d65232004c5cf06460ca43f595b91f5e091408c8b49014600244a08c7a82331facadc8faf06520c8c5ae80dd1be22d7c45e8059284a10bc5c78b8516fa2c5c3d4875d02320ce2217c0590fd656e47d7832906462d7406e8df116be10bc5ef8ba3168e2cac2c28be902333ea43a0845725520462217c05916ae2d745af87a900b2509419183290fd656e47d788bf162658ac5a782bd15ba1d748bc44039242229a1f2c31d1ded0f264858caf23710ea644d8db718ea46120dfc39702c24d62057c65f113645dc35a883d015e2b6c96c41878eba0ae43e08da881bb2d7c0df80dc81cf182c99f40dd984a039a03cc5d9030e01e406e41bd868e4c9a06fcba50a4e1e9c59685c301be2d24417858515262e4451693bf161e216400885b72189037e2e18ba50a4e2cb400f80df161e216400885b7086611ec5148ab721de3cea073c0e7048a4fca0d8c1bd0ce606c460c438b95ba2b7c70f8a7f1b520ae485340e781ce2d72158c60f248e19649768ade821f24644868bdb00b22fe2073cb6101ce0ebc087876528661dcc1c58749075201641e48b29163e2c645918b210dd23f1c8a889190a4e183c56e8adf163639148ec8e1f14fe48dc2058af1056216dc78843c981ce0ea44938059021e1d94a19872307161d241e48879110a1ba43ca8bcb17362f9cab98bd71e861fc43f98ebf0a4e196c32a8adb12a228a45118fed20690f261c58b4f01ce0ea402c810f0eca50cc1c583c916be1fc43f983cf17ae2c0c4469237064e591c5d58c0d04c24d4c5498c9b0ac6168c72143cf879e0ebc48c85270c1e0f94582923700fe2ac45d6887515b62b7c2d88a4d14fe1acc35d84af0cb63d2a1f2c60f1232249c7e382c51c8a) (ReplayFast.packedGroup 6 0x4ed403f8b631186528a18dc37d0efa0e9c4a08faf08a236f44119356814b00ac1be93b500fe230c052402b917200aa154c32b1e15047e74885a507fa1acc08f901e82932bb453f8ae91a52293474885a50c3a0d6480e90ad1ef1023e9d3807f11e62ba45768d2914fe052435a86b30b121464219849707fa158c7f2402b863600ac03f8b63169622d4154808f06fe46ca226d4dd16bd0e9e3be8cac86ff3c847398ea4811f01fc0158b4b116a0aa400d831b16c613845bb8fb51132226c0478c97227626d2047c07f18d6023a18dc77d22c90aa63be8b630bc20aa48b282dd9f6a242c7db84e085531df47908ea506362102128cea51f6900ae45b877d117222d45b1807f0fc21a6c1bf802b0e3a1c6c1fe830b060a017418e837111b6458c45384e10b46172c1c38ea516be39445748a4d0ad22d420f7cf5b162500ae3be87e10d3600ac0f784190e321e945b1877d117222d41228b4b20ea006c46d911122c61504270941d09b22d7c5a68b130ea631720f7c8b90efa1f8445a81c704a21a6c1bf907500f6532c16e9165074e0dc45b184e103de2d7c9d38ea51ca22d5c5768a7f16a22d34354851283df006c3be85cb199a325c22681ef0c960aa401f92af1a79144e79f94908a130d4c6b742c385863f1a21bc1b306220d6c71280c507862b6c3e282e305c227a421b84a88587573456d4283850622543e187c512d225b44f182c306b64bc489a894a85ef2b6c547936c80bf1ee40d98895062a2a4c56f8abd13da455c383900d030e3bb444386ed081625a417b805f1295138627093e089e3000c52b44e5810a082226ac90b09aa3d74270c0d928ad03268d08e5b019207f226ac90b1eba4f82267c7d1134a0dd4265c07b299512eea4286ae896b05b418b80c088f30c744a0445ba1ee01dc720832a888f05649698e70885f170c7208f512a5d054e2e193230b3a05640a943db887a27ac66f8a9d0522163a1e7c7551cf633ba1e3c90b127a3ed21c2c03d00721a721becb61070a155c03f837d16c603742f0877d2742530c5aa8b4d0026231487b831b16963a949f8439fa76a004c07f438596c20e141cf8b5116ba2b1c19490d50bc246545b18b5f121a1df455280dd16262d545a68b2f020202345ad8ad5063632148e7439f85fe2eaa1c2c69f05fe2d421bec55700fe2d8c5af8b5d16c2243430a8e0f15aa32141be8b5f121a178432893a103510df65b18b5f121a03742f0877d21ee473c18dc451100254c4066851106350ce649e8f0c85ff31e414f93a1128108ae11584a485470c84784429f98f22b1c4a08325003609f20c2c77d084a32cc06992fc812f025c04a8c08829b24c418e837707b60f8c0a69183030909860b48abc84a75684055417d8b6a0ce208cc03d28e50376122817d00eb01d40048b5280eb09145b18b5701ba094c4648075001256e45af88bd23320464194832104c22d345aa8af50c1e0a8a130c07f045a36ba08cd5b900ea03745ab825300122d7c08c95b901ba46645a64119917a2b3c76e807f0e524e9c13040dd84a601d400495b901ba046414f9063170a2c8445e88bf124e0f945e48b4b1c1a586c8178b3d0d462eac1f78b02853f09149f98b5f04a6246408c80752b72091406e829f0c1e2d8c5a688bf124e0f945a58e0d11522cbc5a8895f182d0a7e5ea8b83117e249c1f28b4b1c1a40bc59d8edd1752257c580411996262d5c12994c3053e0bfcadc80752b42094c5af837d16be094c08c88bd15622b6c5268edd00fe01d4adc80dd0fd62d6495e81e107fa1da21bec91b0eb2360456642ff84a62d7c48d88c900ea56e4567822d28662d643ac8d80853f046445e825300ea56e414f822d16ae3f4ca0f8b5f04a600245ab8af5054716b4130429f8232094c5af800916ae22f476e93a700fe098648d8b5d018e2bd44458e0e84a72d841228c248493407c52b8c8d1b7508b62eb936884273ff45a7407580122d4c08c88b316c22d5c5a787eb16be56e403a8119117a0374459942504262d345aa860f14a208b453c887715ae530c75f422d8b5619543078a5114f634a476185888427002408c88bd0ef505a618b80110eba05b42db8527133228b453f80c3202a3efc0a8c05d1b35028e3ae873f0e8210cc0ed80a280eb091406e800900ea2d8c06fc92727b63bda03ad5b900ea466408c407581ba56e406f8b5f048a01d40a88b6316ae05a460b41e18e3a06747f04169863a0c3c5a7892718f6168c3f588bf16963ea458985270fd61d040ed84330eba004423d8a27145e2b5c4e7820f108620fc459962916c1054606e82451f31037e1938dfa80eb2d3c5af824500ea2c3c5818b09160a2bc445e88b30fe61fc437487a7079e2c3203acb4f1626091406e807516c60f9459740759aa256e43918b5f048a0ba403a8beb17ae2f9445e88bf116616dc3f987f117962d2c6d781e117d101d61228b57184a06cc6a8800916be091403a8b610c1e2d743748e4480eb01d40a88bd280eb06cc18a89191e8e2d2c45f8bf9178e1fcc3f886e9105e0df47224009ab721c8c5af824501ba002403a80df061e0c9c18e83251d1a35440b4822d0f62249c4988bf9207a2e948318bff161e084c5a48b2d0fe61fc42db8f47070a3a2a116c1692b72002406f832701ba3a3403a83251aa20c74187872316be091403f93f310ba384c5aa88b3117e))) (q (q (ReplayFast.packedGroup 6 0x17d2227c6ed05ca26ca225c9bb037110666b88c372409095e9e88b608317062c577424d814a01ec12b8941049a41147d543fb8bc2047a126cea5049a095c79f9647014a4ed403d807f16c62d841cf88c307bf091460a929116b90e7e9398d331e7909360528257128201ec5b180132b4241145af824d065f2304122425796be2d8c12b824511822d8c12b87fb048a053403d95a11b920294752869f276a117c5a68b6116a201fc5a9832f15ce2bac56b8e1f16b21ee495f85311fc61402197cb550cd2230c79e4257829a01ecad08dc9014a3a949da8b6316c2093418d825716990c6e18d88f284af2b9c5758ad71c3e2d643dc8eab0a6109365b193b516c2479c75288c516960dc4b2f8ae715de2b5c4ad8b4d04ae0d34acd4225a6ca202c1ca91de840b1f0c8eb937a829b01ec7d54125896e06641c08669028a2f4a052d27f00f602943b880bf1f5503fe3dc88cf15aa321456d8a4d11e623dc14987fb027a301c51980ff098a101c25840ffab9615ac0229064817f0c744988e05029a0ddc1638305258e00e499d40a580f644447d5831d1bb6029403d9111285202fc5748a4d1a5203fc3f580c7063a22b42d188c12c8e50a403f8b631d4a2d7c092805d29960d146fc8b60824b591c1c38ae715ae2ba4526807f0ace2de45da8ba91f8e2eb207fc31d115a17842d18ddb222201fc39f8741086648cc24888c11d4a01741c38f3f2c8e16242b38ba6817f0c7445685e10b4644446ed807f017e1fac39f8741086648cc24888c11d4a017479f964716a2027c5a940bf818e03fa052cb6300f64444052955f024a23145a580c7274e2d8ca198245285203fc5748ae715d62bb46948e1f14fe08145958be917f62ed45fb8bc5017e2f7c5868759230a1884b03902c840b2a9c56b9433048a0c7403f8c15275a233c1a294d72aaa50eca658c4b243a226c02e832f209e1d64a038b1a81ff03fc5b1412596c601eca198245285201fc79f964716c2233c56a8c8501ff3a9447940a580263cfc751807f286609346b284b72c8e16946438be917f62f4c3a58bf080f72d8c3be802b001a01ec052831d1e1603fc0928205044a3cfcb238b6100fe4fac1bfcae715ae023a154ce0f16b908962ed9196840b242c1ef9428824b0034052831d1e1603fc1c3877d215e00ac03d837d16c6091403f82b521ee50a4b2393a71e7e3a943c788f3086612045748ae72b4a34a456b8589119e2f1207fc77d014a003418e90af1e1600ac03d8b6300260ad487b878f08661204ad28b6116a62d5c2ad8b50814b00ac03d837d0036003403f8b6301fe004c462837f056a2d2ca1480a509662d7c441889b1f0a2ce458e8aff17820d4c18a806d26b903fe015807b06fa006c006877d16c60494102837f01fe0ad479f9647073e0aa41128f82873f01fc5d98bb11f0a3b42112c02b00f60df400d820506fe003415a93a716c61df409280ff048a185411280f316be2f043d4847e856b24f48b542a9848a3cfc11288f2840b00ac5b0802b001a081449e9647024a01ec1be8b63283a0914112828111e5089603f8ae915ce293456b82b51c1e2d7a102c125005601ec1be801b16c61df41d380ff165e2d7c5a88af516aa2d4c5ad86151381049601594a880f700ac3be8ac900f60034112802b00fe0814092407b801a08945b1945d00f508963be831d215e089426d871b0e32073c211841906ea132c01742258efa0c7485790f70f1e112c24084cf0ecd01ee03d8205801a557c3be807f1d1a3a9405480a59f6a0f1c8b5407b96c6230c52a400d814a0034154807a824b230c11240ff97a62fec5da8bc5161a2fdc40385a915d229346948205279e3b8cb2383fd0866450203dc00d00564ed403f8b63165e3a9405b8b4b118a230c015800d014a0cac00d807f16c601ec2ed90f701fd0036052801b00564ed403f8b6323ce00341228125002623141bf8b4b06e23a947548ae715de2b5c4ad8b5f169a2d841a68edf076a0af45934125801a00ac052801b00fe04941bf80ff81fe0fec5b0839f17a103fe5b093b501fe2eca1fdcb61276a18540d48b5e86ff1df4400412580562d845af8b63024a0c6e2ff8b54824b00345b1802b276a3a9478d8ae715ae049418d87a91dd50c6e5e786151761049603f808fa986233a03dc245276a1df403f89412c8e2d841d38ea5070e3cfc78d8ae915ce293456b808f16be383c5ed400d8efa00ac052801b276a2d8c18d800d192e230403d80a991862d2a03dd3a716c22d4475296471e7e0e1c9018f1e801b1df401580a523ce4ed44618371001a071c38d87a511822d7c5b08b4d16260dbc9a88eea801b1df401588c306e22d2c052801b0bb60fec18d8ac522c64ed45b188c10f1e112c228844f1d4a049403d830b0152073c017800d007e209415084950f4a2d4c5b0807f06fe055c66b928a86ff0dc49da807f119e416456a407b860201ec4d2871a8153006c1fd807f0616073c01793090152052c01c812f03da182436992bd093a1fac1fe965f15d22b9c5268ad727120dfa092cea500fe2d8c1a282fd0c9e1c7438d92b10f4a269409285550ca6357c5b043fb8a6e108c24e437f80fe2ed45e28b0d0b524e2a18dc8c3014a00ac5a58013276a2d8c8f38b61169a2d7ca0e807f06362c941fd87f528b50c6ea0e82bd1c364712052d075014a00ac18d8ea506fa) (ReplayFast.packedGroup 6 0x601093f316aa00845b180590002183c5ab400199be2b5c1a9889111ae38243d2890b000248343b280f08003337c000835300422d8c56b889111ae1e94704890b03f60a5c087822e852f01643bb85f101e23bda087cad71c12016412d86ef16be22ec087422f83f62b5c1a9889111ae1e94010800116c6337c16f822f194631940d2871b0eee22eca61422f8bb2173c51b9217148107ee56b8e0912160d4c44888d70f4a337c3bf8dfd01e30c3c14b8c648003337c56b8001114e22b4485830f247a07ec632400181e2008456b835311221ddc1428b6327e6234c02c800108a63b7c45d8f26800300849f988c916c6016456b889106a603c43bb828511a6591c2ab923d09a627cc66f82df05d222ac844830f16be02b417a8ee51dbe40cc4b6894f13b2260c00040f180422d8c49388a70eee08bc078425b97b224645f7422f80b25572078ccdf06a6224416f802116c6390c18782f500ba016445e8ad71192234c30485792c8d00c61928f088043008411780f1127a174c12d8c7b006223241748f0d28ba095a12dc25b045e03c449e80210ba6337c17494591155096e11780f1127a00842e98cc0806300c45a6822f004224e42e98cdf05d245a47cb8ca31b0e09062e98c68845f2d5c1178ad7121e48f43d282410eee096c14bc1a50e35096e117824115ae22441a9890f11a6182491e87a50042337c16f8e5705f201743bb830f19662b1c174857d0af2109c2ec89330eee23b449d90231d4a0b4c00a424195ae243c448835319062d5456b890f247a2304799422f96ae0d4c4488ad7119223b4a14923d1906530c086c8c116a9008656b802116a22d5c029c61f121e3822010c22f00a6004c174893d004204345d682b5197e1d9465c8472821b008411780530026337c56b82e90df604345d9876b154a3d1457e8241062a2c6a010c22f127a014c0098cdf15ae3234546889105be0ba412d920d052e043416a8aa5115e168c2ed85c900423ce45858afb15fe11242a2889b1b762bc49088569148218a43ad900d00ce382a010ccdf04b624f416f835305aa22bc2e485db0b464834646889105d201b401082ed073311245af42ed851a414458c42d58ed62d7a14bc22f00a6004c66f825b127a48345ac425b86a6224416f830f064a0c9c63282f5048206940368b050eca1c7415a825a845f014c01888ed15ae2324174832d07322dfc0098cdf15ae0d4c44882df045e0a145c68edf2a3108be49c8f7b1cd20c3c6c48af880a7014c078c0311699014e56b88c900a6591c7928e0880a7014c66f893d01e208bc187832518ca06941208b590eca1c748b5825b989a002c687424186a6224416f82f518ca0ba45728ff72af108be56b8053127a48345ac810d1ef62d7a086c90d29f903c649e8073864e316a029cb5500a62d4456b8353225e24345af835315ae44bc48585470c2a2d6456b83531122235c3d28cdf191a1ddc38c871b07fa06942b18e570b460c3c457405391da2b5c1a988911192014c5d78bcd09ee23bc46b941d0f5e1f0c3e289f319be0d4c16f93d3086a1bac37f80e9048242145514053806223b456b835311220b7c0a288990dce29041c388611ff22ea45e880530c9245a417685c9277a3822029ccdf151a06cc3a7855f05f100c64f98ad711220b7c4888c3b072641fc3d28f491a3608bc01880530df63ccc03980f1021a2ebc00988990dce136c5d4410d95ae30ec02986fb1e66230408641b9915a15e40c8c30f1d9504364488ad720fe30ec3d289f307263d24117803100a61bec79980f11a360ebc08686fb19be224416f82e9065a1c94ab185eb11323d4a086c0311222224419687830166520c018878311222b5c83f8c3b0f4a27cc1c98f49045e014c37d8f3301e223b44648ea31e7e1f74488805315ae41fc4f983931a36043461d84d31e92224416f90bf19be0d4c0dc830f18ca463c4b281911b3906e648890f115de256c1d782e9065a37ec83540f192220ebc464832d0ed6203c0ff86930f4623041fc84950a1600b43e584d7052e21ac16a8939042e591c0598acf08b101ce1d78cdf15ae0d4c16f855722160d3c89788c119be2b5c1a988c90e4a2f2401a848680a700c441b8ad720fe27cc1c98d1b021a30ec26987a511220b7c48890bf19be0d4c464805318ca0bd44b681a515561f1c3c48f33202601cc2ab855d00261bc427b407395ae30ec018883711220b7c4f98393122242fc83f84d31a36043466f805312da2aac3e387891e661e9463281a520263d243c889bb032206e40f9802714de0d4c17a805d0c1223b403988992766396c5d7407395ae41fc4f983931a36043461d84d31222224416f801514821a7c2f5862a80a749d456b907f0062014c189830f0f062bd46fd8b5080a70c4c464855724ea2bd401a955280632b5c83f89f30726346c0868c3b09a63d2444882df122242fc4768cdf06a6112c022896d12d225944dd89d9130226745af8a6700a6395c187831300e60a242ae80f10062096c52092751d4a0bb47848b0503ae2f2a029c191037241fc086839312222d7c0468fbd00a6281401887fd190a03c42f48d7e8897224417a82f9062206445af896d14ce112a26dc5eb1481136675280b6899f1e9446742098aea15bc10444cb8a3e195c35944b395ae1b2224bc719141e1f9a248c3e70825110e22184f509f6)) (q (ReplayFast.packedGroup 6 0xcac659407589be01d43a4849f00fe034c13582791172109c20f88b511661e346658d7504f6228c24540d3838e01fc03a87492c9e137c0698d21030a13845b194370766036443b88b5116e037479f818b11e5071e45c8074830b22cc03a40d380fe01d406c84df01a624c463c850481a701fc03a87492c9e036426f887701a6006c13e879f09d20f5c45a80dd116e0614195920d1966242c4908b631e7e23cc577895b11722d2c1c990b904cd06160e38b1681a701fc03a87492c9e036426f88770bb22d7c6fd840316c613840c280d309d222d432f80dd1e362bac70f81c481a701fc2ec80d9084a09f4069857a830b01d426f807f0e92593c06c8b5f16262d4c3ae8b4f030a09f226fc4df0a072d6444a8b2e89bf137c03a44e789ce1d6456c44e796521d3c5f744df80fe03645ac84df0bae2d3c3ab8b5e89bf2d643a480d919122d7c3ac8b1280eb2d84446807516b110d622a8f9c80eb01fc03a943706060d04ae14303aab62d8207ec59b267a045a03acb6111221d2403f83030b46175c2e985c301fa10d4274879f07ae01d427384df1639139e1f28b63063a42bc43d88770cbe29946338ae880eb01fc18e80751e6a363a26fcb950eba2f0a21acc73165d03f603f83030ba6175c5b0889101fa0a142a1891d167a2c8403b84e681fb01fc18185d716c214345b180fd09be2c642818b2881fb01fc2e185d711221d24491843516222cd43aa8b4104da205c0f08763083e03f221ac5d70869150e5be8b330b1e2c5a286c30316c2150c286458f8eaa01dc5c4454380fe22442d185d70ba6170c5898b2f10f601dc2a184e70cbe54446948ae91e4615f6461944089cf139c5cc4543972a1d545df450d89be2c4a0e3cb7d0eba2e3208cc07f0e321c6c20f81c71f661bf408c8e6689bf01fc2eb8b4f0eba2d7a181c30309be14165af8b4f0a071d7458944e997322c843ae8bdc89cf1d545ec44df96c222441818b2f086b01dc21a44bd932a122657a8b4f169a3fbc5894435969e2c4c3aa8b5a882b01fc67f858e87af2c4459a875d16890c0e3a48302843f109427384df043e42aa065c275019509c60f38d6c805300a43ec8271189d0d060e690c30642323c2b98308861713d4276847a8607296403f427984f209ae03f822904d509ee03f822904d623aa04cc5ed013109ae3ef807f010e09aa04cc87d12ca3e3c1a0823b047a25c404c894284f301fc11485770afa021c665871f039e071c181802f28f623ac2748f9d10ce122436b85050a8509ae21a87170af907962628414834722f45b190d504de09e49f4841f04f60c2ca3d88c1034600b474e83050ae60f5c33f867b007e07943cf867903b6194ca6693eb15d22a6c5a9826b16b50f5e316850d097a140c01d86db0dba0f5c961450d8c5a143221ac087086917ae2a187e309d117a679988ce8b9b1fe440a42fb85f625d22e3d48d0b35047e53f811e8b531fd46798ffe8b3f28fc56b807f2c8e383c46788d30bee17d43e087bf02160fac27a8fd085ff0bfc03d41fb83f62efa12bc25716950afe59c8b3b15e60afc59a44b7963a0f6c58f8b2516522bc45b78b1888172c940a28b22824b12dc334812517a10f6e594890d16550f3e5af8b5922f6225437387f513422ba45758a8f1536276c2388e1f0b3e3fa4171901118390a0e334843d0dce2c4c0d9889119462bd400885af07b60f3c6808dcb18ae01a4205840105c62a2c4e29171050608422cbc7770b1f1f9466545699a5619a430a80f311ee3aec1498ec912a228ec2b4809f203e092452b8571880e1a322b4c6e70cd21854393843f040a12c47b585f50f8a28f456f8db08ac34b344d5455f96ae2d3448f891d0abb3bfc5af42c596aa2d645ab8b13058a2d3a14acf012a4109a614a826881ff18542a387b91ed6233c56a8c85142236e407f85f68413073c104871e87bb1dd422885cd07b9108619384208a930c9c1b245418ee2557c746453f868a0dda0cfc939009a3bf47d288c3033d14ee487860f1d7e234c2fa85f704ca131c08591908a6f17dc19888f68a672fec5a28ca3185914c62c4809f14ae184c5468c8d19be3f7227bc07f17e213dca05452fac8e0e1ca73451f9f8e2d6228dc61509a508be5a5851b045e2b9a28dc0c711e5134e2698b608a272d4c57a8b5116aa01b42d486691e05140626d8ae715ae043c6b78156845f043c5b0415789f6055c533822e89f7563c46744db86362314b2f44d78e3a0fd462644d3a4ca2d6224ace7726e5121e44686271eb1114e5b192a12b824d32225c7a702f910d6114857d084e1e341854377839a0c120e4c0852482072499a436592763dea17cc45506c9097e1bb825e85db24bc45441c18e321c6c21381c103961ab4017412d865202144a491cd180215ec09689fa85ab171c6154297887a20e2117cbad0c2a2f2a0fdc6e717790646435886d0e821cfc29a853b2b1248b40f6410f821e2b5c078800106a62244117410f83f6242c07880590042043c0008cdf151a0d4c44888c905be0ba430482d51e4e06443ee8e330dd20bb414282970c1e15345ee8a412bea22748cc8bd885db008416a8001006d06462e18e5b032222aa16ac8bb01e10a5e5e4891917a107ee078800115ae07ec91e402180422d8c087800115ae0d4c44888c900b2591c117c8d703f722ec799410f80424fca078c02116c5) (ReplayFast.packedGroup 6 0x1d944e58d8f15d6037426d4127969a2244446807510ee1fd411381270e560c6a04cc8ed02b22bd45a785ad01322d842828303121e059c5af924900ee2d345ad816d0875059e33a8b130cbe01fc43b8c7f18da2d6c5ae87651186363c5a5963528722d3204cc65f10f6036445a88b711722d7c5ae80dd16aa2d2c4898049094e12b48518f1d15ce2bb44f98a3f154e29fc86f94f9013237420acc08716a5054e32495110b562bea043c1590606056420a807f04f617b44598b6302b21054043807f0b8654bc0fe867b25a616fc226807f082a056413d8153010e1e1c2e1952f03fa19ec9698e5b11ba422447185bf22fe22e445988b70c3a503c1df82ab16c622d403a8b5f02ce2d6c03f82290d062d72114c0dd1fae214a0b3c07f082a05642e1952f03fa19ec96985bf16ad056620a807f0b86127c0b38159116a22e4459822904d609e472d8d750eca07a20acc08700fe170c0ac890b19c2163a137d1e7156a2b5c5ae8b610f522d349b1860f0c81098e03a807f160e2c945ce8b8904c258420acc41502a601fc2e1815916c6180404388bb00b222f457a8b5f08c22d320acc1670df60ba40a98415010e01fc2e18075093e21dc57a8b61169e2c4c5af801102b248ec777926123ce2d3412a802d039e34541318b5b086a1d949c782471b1e283c3d2925101ba31742ba947b1a1a2d2a131cb4d16be01d403f88770fea089cb2f88c316ba530c3418f5a844f0af45748aeb15de272454d8e1f12b648148078dc1009606ec26389b882b32d7c57a88ed00fe170c03a887910ee2d5c29385b7044e2d6c3fa8839086616742cc865302b216a496986091cb5089e2e190fb08f231ea0f4d66b03f9059e03f85c302ce43bc28241cb974622345cd418597be22345eb416783962d8c03f81851962242c65981670e46105404380b902a601d443b894124b222d445b88b911ba0c1406e91a1034a0ff41b38b5e839701fc0c28cb11216021c05c8153082a170c03a88b30c02198464f941f0395061603f80870172054c20a8075063a06144598661193e163c28681cb97462fa45868543171d061618e807f010e02e40a9841500ea515c0c28c9f0a1a2d820c2c08702a601fc05c831d16c6515c45a80dd117221dc0c2965e82cf01fc04381530f0e32cc18e8505116a22e4459863c82a71054043807f0b8601d443c88770766059c33a90c3064232240a980b90c9e32c4219890b039611942bb860903d222ec45f8601286603745a5872f15322a7c56b8a7f0fb622349b18b8683d301fc2e1841502ce430c33a81531912072c23285770c120c84658890b0766193c04380b9193e0ba443b8b6308a63a1c5bd8d6504c60c642d4863308d1072e03f85c31cb619dc2bd416780fe0ecc20a801d010e170c6d7877f00620f5c02c816703821d7c22388c7224a49840e58a0f04de09d4113841f03ce07f433d83e907560d0a0f3d38f03ce07a488d803f255e3152223c77f0382269402687d30f421ab40f38f8687af021c03f83b30b8636bc018858f0efe1ec433984150d0e0f5c03a84e901f616dc29388bd1176240426f80dd264610cc9bb8a7d2ab6182c5c74415810e01fc2e18129082a0ecca1b812d1b5d105603f80ab010e2d7c0948075082a4efc91b867309d22d8ca148447118a230c26f85e51a3a2d82223c8772929105603f80ab010e2d7c0948877060622d445c88b301ba2d2c1b88b6309aa23d45738aeb13e6387c106c37100ea21f45978b5716ba2d3c6d3879319422d32043c0d916c2021c03f94f50156556a043c0d900fe021c10c8302810f0364043850482a701fc2e1859d02a6111c2cc408781b2197403f85c304821ddc69c845b09c22d8c1818597082a021c9cb83fd083e07f433d8e5b0c3a02440538609296a13ac02081a516262bd45a78b570022479c03a84bd0b6e29ec6d58689132e3314515820d21b22d6c1f58fe68d13479c2444687961a224457946739746224459a45e597ee22445a1436796960d9c5cf8b1917362e5c5be953708ed0d9e1b38b03170a1064590436786ce2bc42f28b27163e2c5c2db8db919e2182a1b3c52706ce2be47b08b8b0b6e40543d3951f1a31098e4468bd7173601d45b186731182098a21dc87b08761c3c22283708d072adc5598a9b190a03da33fc8bd00b22d545ab86970c1e2d4c1e085c30c022d3233dd65d03f919de271912102a519ce4468bd710ee475471985a884c72e6c5f282631a3a2f2a330cb2b111a2c8a32ec93b00fe3ad47a8842f0f6236bc213841f2991193e5f1888d17e113962ec832309c9192e83384b08c9316b4a884645947e437a320cbcd179e2c7c74b8b008c7b2d7c5b188770c7a2d7231fc91717b518f65ac8371169a18e64d78b128c6357042eb80d92c7e4ca2315c07f0bae43bc281462181ba183230ec6992cb518360e28b5e863f021432088e9063d182e29394ce8bf721ec43c894c8bdb1d94281431f863e4dd2286c88d17362e1c5918b0500fe02e4286458fa76a0164a12454380fe2f7c6768169157a27347278701240914365eb81690a4e2af45068e4f119a2b0a282d41f16c113a65ef88911679137e5e988911675122e01e80392b5d0f5e5fd8891168909ee3d883b31966099e498832a838f149c55c8da683172d5c5ac8b4d16be2bd458980c7244a2d3a0c2caeb1c3e2d7c0e28b5681a7))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2d4c5aa8b2f169a19a448a89ad016e2c6404c8b24833324bc2ef88ab064e016406c81291d4a38545af8f1516c62c8c5c38b3f122a22e45a589ad116e0662217c42f16c110d63f78b3f166624547e7442f925e176c455830f2b561e143be8e9f01b210bc87788b501ba2d6c21a88b9169653945af8b5d28922cbc5ac8b131bca2574542443581b22d7c45a8b5d0bb656ac3c2842f1626176cad5877d16b2036474f85db116e0164ad5877d125e22ac187941d21de22d45ad80dd1cc61d245aa845f16c61e9c597882f03662a2c54a8c8518c630fc50889cf11fa33f482682cf022a19a433789510bde179c2568a23088510be02c8e9f0bb656ac3c2877d16c6036445c88b5169a2d7c1b8941d16b218e45ae44178a82250482244159136295c6948c8d15d236ec2b88566823f2ba408f8aec87af2b9c51f8ae9149a185c2b381090bed0f167648293180d0efe1938b4b05d20f1c45543ad8b8624ec2178677114d0eae4bd897127710e6e82a8e3b1bba1dc4363428f8bae3042050ca7b14ee34a46428ee31b1603ca03ccc77196d007e1a885cf1c821ddc6a08077003e088c1478d072b2a028403c95ac871f329463d832712810d9e3d88cb30d7a1a0434281e9007e0a840f58637090a0caa16ac2d500250bfe3be8b6719aa00c417f429d853a583219ec45112460164991936f20aa2414aed801a814f029cabd93e6842f248c02c876b102e574c6a087411af253ec10b853c8633248c40b8ce91212164c6a4430d917650ca128c93b1e1a094217dcb4b11da3a94a4042b9881a32548234167884a175c0b3427b839a1dcc644884b0e3a0d0424980d484f301dca0f812084eb405c5dd425b80220e3c12d809284df24ac1d083a3007e1dac6a4876d06ca56641e28cf684d71b7c6d38b1884c7149c6d3951f08f9096e4c6897484571fb478c949d202208ac42742598ffa126a114c17b0cc6199431186251831089e9e1936a843b244c55a8ab315ae3214859900512e1086e2db80110a4e244c5138a79156a11ec6d38187217a10cc27e83ad214d08362d9840d11e1047e5268d29023d07a68d081e91cb507961948dfa8397170c8d08cff0c99072645d80dc836f05b420687570a4e3efc6758a7b14f229dc0358a4d1dc232146df87bb155906163dc86a5248d02be53c80ae82cf283c38c849d02ce35ec3f341678e32127424c87d121d903564b781cd0546059c00e80d5247d059e0e6877f0642212c0f8416392220d6c0b68df50c4a188c44d8adb15aa2b7c4f48d29190a29fc12c8ef305263ba484690e5180d05663ae87a7222620ba0a7c527028f56fc9654127807a00e434a40c3ac961c6a04cc7f50ea2373a049c16d062e12d49a480c2810f0bec4a94075813203645af808700fe27fc04c88b50c56024c03a8b8a812702644598b6311722d2c1c9816680eb056404c88b3010e01fc4ff88b511722d2c5b1862b028e13842eb80d9116e140c09380dd00ea21ec43b8af917062e1c5c284ad094e1e9c32c8093093623cca3b839b15ce0ae4322821c828f01fc2eb89ff116618ac06c8503024e18ecb27814f091e15da049c7a716c621ec43b84e1170a23d424d865915ce2bac5779477147e2a9c70f82b921be312c42689691e6e08f44a5816301d6024c0a3416782b201fc04385d713fe026445a88b9169622cc5b1862b01b222dc281812701ba01d443b89151ae20af45758e1f10a614640a78167135e2c145e5891717ad059e5e7863f1611053e497863b2476053a0acc08700fe27fc04c88b5116e22e44598b630a0657041748b4b0c56036406e845f00ea155c43e887716462c7c5938b170f4e12b42538d7107262ba45738a8f13e62a9ca7c8c4b047a03a419e834b036e009c3848a1b0949049e03f89671a76021419192591a464cd204cc07f010e27fc282408781322d8c4598087060504661928d54810f02645b188b3010e19d42824087969e056404c8b63024e0f9408c85a3117622cc02c808700ea031c28292490eca03742fd8b5a825b2fbc5ec8bcd17da096c30786550f52071a093c08716a62d34043809916c6016403f81190bb222cc45e85a316c22d3c28288bb16aa2d5c063855f15ea183c0b6870f0d6a2d6c53e80771c3e188208cc08716a62d3c04c8b6300b22d5c04c8b630c0201fc02c88b3024e22f404388bf117604b42828d390b1e2d7c5b080dd169601d408c826304de3a4c5ae41198b5602645b188b3010e016430088bd117604b42828d3916be163c06e807510f621dc3b28c7b023223fc3d2873f1b4e10cc25c8ab6825b21e43028675218603742c78b5f0c9e061410d81cb2866303a067c3e7098a0c340f2409991da021c03f88770132033c09680d9116a22dc06e816728ae08340e4831a841b176405591cd063e34ea0e4caeb1c3e2b9c4f9812d01b223b4067807f0132059ca2b88b9169622d406e820d16bd059e4988f96825b033c04c807f0606049e2ec812d0155033e04c807f019e0c0c0e480aa819f01fc2ec80d90c7624bc88a8577082e033c9c690c68133021c5a98099010e01d403f887b10f221dc57a8b4f16ae174c09380d9116a22dc45c964f16be03745aa8b4b0cd246945ad87650ee6140ca248eef162631745a6412780fe174c57a85af10ee2d8428283030cea090491d8eef16262d7c930858f169a479c12a812716b6) (ReplayFast.packedGroup 6 0x8ec46182d396ae243c30f888f0aae0f7a11dc2331d4a2d5c5b1855704be23145aa8659030a0ba43c2890f1192187c447916905a624eca6c85a308ba1fac4798ae9149a14ba0a4c729029108ce5ab8b6304be23145aa8185015e187c2e5823304762ba45738a4d15ae4bfc74282e722d22d32173c72928a508ee119941d16ae2d8c12f88c516aa19640c2890f28be2d8c2e5916929ea08ea119c55704be23145aa8547030a0ba40578b5716c6243c30f888f11920f7420b8f9b046650f440c8c4484bf06141748b5716c6243c4648557169600845038ae704be0b9c32c8b5507a2004a173c5cb16c60b9c8b48f2307ba3bea173cb63082e302a12fcb57030a2d8c0298adb149a155c0108a7914ae0ba43c2890f0c3e223c0638ea51a6e539c1fd8b52830b02bc2ab8b6316ae1ca412f801307a2031c9d38ea5030a036c597418596a62bd4487861f111e2d7c0c28b5884bf1ca4057878516ae155c5aa825f287a0c946ed93a71d4a223c57a8b5f16b238745a942c78a3e2d7a12fc78511922cbc6da894116ae2d8c5aa80af0f0a155c06d8c890b46172c5a6941d16b6151c487888f16b22d4c6098568815f2d5c5b1890f0aae187c4478ff1015e50f40a4825f058e2d5432c8af5165e16cc0b683210a7e37d2163c01300ee2cba12fd43d169908ee5a6823385d250820a4c2e916c6522c5ab40af9fe223245b18b57015e25044fc948a815f3fc43c28b5716c6243c46485570c3e0bfc19285a30b96031c75280af00260e1c9018c0a815f117c0a48b5f015e2cba0a4c377191e108c1ba40af8df6243c30f888f15ea2d4c0a48c35015e29920fcc6e70f7229245278a4d136630cc56d8dad05d6235a0eec93b205106ee2ab8cab16a906661ab8f8e82e32ba45758a4d1536387c0b0d00f20620a2a04ccb6101b224bc217809904660ebc12f81710aba058431d85d30aee15e47b884dd0a0d05865a78b2f00b224bc45a88b716aa036406e8b63122a0ebc0b088ab0b4617241c38ea509b62ba45478d2916a22d4c7f98669241a54420b0c059116a22dc5aa80d901ba01fc5b1891516960e4c1d78099061e0c845ae8b5115ea2c4c2a385b50eba0af423b801116b22dd40cc8d7118ba2bac57787ad0f56387c4ad896d1846214c1dd89bb0832331428e816103760774603419980b23a94a0e8765229905c612f823316c210bc06c82c716be01645b188b716aa2d2c1a382df05d20e4c1d780990d3e036448a819900fe0b9c1c38337116a56ac17680dd0b460c3c2088d7103f22ba45738aef13d227cc4ad8b51069e0cec1db8afb16122bfc11d804902e1104603f839311363e145e08b950b1a2bfa19bcb630efe1d949d980b685cf01fc02c8b63122a2d2c1a382df05d20e4c06c914d00b61d9405b89b511322c1c592834f19ce3ef20ccc2e9013224bc0cc42c78466097c5a5834705be01645b1839316c210bc49780d90aba2454163964f116e02e431d85d30e922d5445a8577115615e41fe830f00ba2d6444a966513d627946198c85229644145e042c796b22d2c02c8b6301b222d406e88b716aa0b1c731941d00fe245416f8d7103f22ba457389db154e151c2f982cf17610b1e02c88b716aa01fc5b1891505be0e4c16387d71edd0b1e06c80dd00b22d8c48a82e9075e0b1c4b98ba70ee64532163c059116e2d545b189150132151c172914d172a1d5c16342e580fe0ba46f5877318050b1e5e08b9515fe40e422542b99dce2d5212fc8b916c108de0be8b5484672d8445c823282fb2d7c5ae8b2f16b22bd45a78b510eae1ba40be423396c210bc5a6823704be2d6449785c911560c941878237046653948a687490132016445b8b55116a03643b2941d05723fe403f8b5116be2d745978af5169e2c4c5ad910f00da16d40089269132637b215cc0990c7607a212fcb61116e2d5412f854d16a5097e5b0842f169a08dc1198b5900b222dc5aa80d9116a2d8c04c823d16a619a45af824f96ba2bd45a791fb16b508f619c8765196e11ca119cb59063a3bbc49780d906720b1c368817f0fbe08ca11bc8b7116a036437d8237054e3bbc7c88ef9063a01fc2d18749070e097c6a68b51169e51240d2805d057108de37d8059116e2d5445a892f01b208dcb2780b90c76174c3a4857711565394752857907fa0c3c192805d165e036444a823d0a9a1f5c37d9449094508f644a8bc117862c740d98f4f105d08de5a58b5101322bd402c88b716aa151c03f86fb01b222d406e8b63125e08f45d08b35173e3e8416f86e9046e2c646c18410846f151c1928cbf11562e742d18899221e26c45738aa9046d08f602c88b716aa151c03f86fb01b222d406e892f081a16d41278325197e22a44558e630e9217249d9823d00da199a127c8b716aa151c04c8438847b16d42a3807f0df62d0c6ae94010b8a2a1c1278a8b05ce01ac17242378f321e6c25584ad094e08ec11e8237066e26cc52484351846185c4d14435a176301c3379292866f0b9c19b894711fa19bc60342e5987e26cc3cc879b05ca12b42538237183906662e9908882fb151c0be4099925e177c4558327169a03645af8099033224bca5685df11560c9c0948e6d1c2a3c5445c805916c624547528b4b08762c4421a88b5168510ee44a8dea813324bc2ef88ab064e016406c81291d4a38545af8f1516c622e445b8c7b1696)) (q (ReplayFast.packedGroup 6 0x47e0208ae9149a2d5c2a380030c3e223c0ee410780822ba45268ae70a8e02bc0018b570c3e223c0ee87770c3e2d8c4478ad71a7e491a020cb5716c619642a380af0006243c30f888f020e0104437856307fa047c77e9440823f2d8ca0e945e80832d5c00180af020e2d8c32c8547121e155c30f888f0eca047c47987eb1f521d0421984d7033a01043d2833507fa0776437856280832d8c32c890f052623cc47b85470c3e223c75f8f430ab62b6c56a8adf09f2284453f85f7027a010460341a1808a042407740418fd61c8c5b186590a8e155c5a78b530b62374c6f8856316be203402083ff01b61e544a3846f165d047e057876516ae2d8c32c85470006243c30f888f0aae3a945a785b10ac60ff438c87a51d7e2b7c53f8dd316be036ca7394f50b9e09dc63d410796c619642a386fb121e155c30f888f149232345268a1114f22b6c2fa85f7248e234c07287a5068a039c7908b4f0eca374c38d8b5f0a76036c3c582d327ae23e4a1e8b4b071a2b041a140e784ca17dc08585f5098e23dc4798293027a13e460c40af80062d5c5b1890f0c3e223c0838b550a8e1964057941d169e2d645ad81490b621b9c8ed874d149229347508e370f861f146428a11184623dc14989450bed02be5ab8b63020e2d5405780030c3e223c073811f15b605365268149969e1cd45ac411f92761dac48792470bd21e94a1e880f03fe21ac152909103da06843d140e7858e2d8c32c890f111e187c56d8adf149a29fc8f080e6822303746fb85e8820f000c5ab8b63121e155c30f801316b2041c06d8110820f02bc2ab8b5900062d5c5b1890f0c3e041c088cb4f1a5a2d7a083c8c529ca004ca1e87d506c902be0018b4f16b22d5c30f8b63121e000c0888b55020e2b7c53f8ad513e22b6c52688c506e22d2c057888f0b6236fc206904b2cbe40142b185651112152c5a6834d0b7904460578b63121e187c44785470cb22d645a785b10e6a29246468a4d142229e456d85f70d6a491c469811f02660994a0e8110823f155c30f8fc7023e2d7a057cb63121e23242ab861f15ce2b5c0838b55015e350c790811f81b60b4a083c88f0aae234c00988c52a86036c93940af8c3e2d8c487888f15ce2b5c2f4878911a6491c1328aed14fe28fc5748a4d0a8e19642fa85f7098e042c083873516fa4a240578b4a820f2e6c6e99190815f187c5b1890f111e097c573402395ce2b5c4698ae9065a0ccca0590f52431000e5ab8b63121e187c44785570292004ca0e8b550cb20814001811f00463c7c9448b811712304c5c3402380062d5c0578149029a20dc5b1855700262d5432c8547283a117c487861f111e2d2c0ee8adb15aa2b7c6428a1114fe23cc47b829316b217d42fb8b5b09f204f43738c0713b6267c02880ef0046041c1d586b683bb2d5c5b1890f0006187c447823a823f000c2ab814900262d5c057814d0f022d8c5aa941d121e187c4478c7329b23ed45a5811f0aae151c321411f921e08ea001c20516ae02bc0a4814d0f0220dc5b1855700262d5432c85471192191ca0e890f0c3e223c08f83af05fe31cc49d825103ba168c1738ae915ce0f5c5268ad72716159c923912f09a24c1c036800285cf168c32c8547121e187c44788f30fd6117416883d5079a1de401782e70f4a3afc96f8ad500ba28444aa812e85cf3b54435411f840a2d5c0578149029a20dc5b1855700262d5432c941d121e047c9d382330c3e223c5738aed14fe2d3435a816d000508ce2be8f3c823f05343c08b630aae004c5aa8659283a243c30f888f0bc241d4b168b53023e15f2102cb57015e05240a6878116c6155c0098b550cb2507448788c90c3e223c2e5820505fe08cc8a9962d0afa187c5738ad705a72cbc7428b4c84670814785830f1192172c17f8b5716c6155c0a4801316aa1964487861f15ea2d346298dd914ee32142be420596b205245ad8b57015e0524119820516ae02bc0a48233029a172c71f91e716c6155c0098b550cb2243c464861f111e2bd45a68c531bb229e412fcad70477230c2f442058dce2d5c0578149029a20dc5b1855700262d5432c8547283a117c487861f111e2c4ca738af50e9e489c5248c8d149a16cc1028c8514f23a848258293148d08ce0a6878116c653648a98b5b16b2243c30f8b2f16262d343a78436829b155c464814c829323240a48233264a105a119c233015e2d5c5b1890f1192155c0638ea504760b4c12688c305f508ee752823302921dc40578b5716c6243c2ab861f111e036ca6c8fb5274e2d2c462838704761a4c121c6430bd108ee219823b11863cca11dc90f0ab611fa119c1490ee202bc5ab8b63121e23242ab861f111e01ec9d082ff01b64c949d380c71d4a09445a588c5070e480c47987eb0e7e1d040c2c48103c105263b880af16ae2d8c48785570c3e223c0a4807b01b606140638ea516a658b42d28545186a23149018a5716aa23cc76287c8830b1dc41d38451048643320a4c3d10ee21c8c057845f16ae2d8c48788c90aae187c44780c71d4a06141cf824d118a2d4c5ac8b5f16aa0e1c2d28fc70f722b6c7a18b2f0ab6052496f41859d4a1c8c5b1890f0aae187c44780db16a62d64b1685a50a8a23145aa84150f9210cc3498f330bd23d0c59792df15b6052603384711ec502be0c2814904663a945ab8b6304be23145aa8659015e) (ReplayFast.packedGroup 6 0x76646482850c3e223cad288cf15be29fc5a68dd915e906163b281c3013a000c5ab855703b2249c63d93c503d624645af88171e56061496041eb8006037c45e8b5516ae187c59781eb149a2b6c704827283d7155c2a38ed883b31bec0e180df0aae02749d380c7000622f45aa8b570c3e2324597832b169a3a141ad95d3123a2b6c56f8b5f04ea29346948a7f023e21fc08541c381be155c04e93a7000622f45aa8b57038604640ec8b4d123a2cbc74d8af483b301dc13d41c3800622ec3b980df0aae02749d380c7117a2d542a38b570c3e223c79981c305d23a641f280dd050a17a47a18adb15ba2b5456f8a4d1552284453f85670ac62d342fb906116be13241f380af008a2d745ac897d1306312c4a18235129d070e00188bb01be155c45e8b550a8e2d5c30f888f03862d3448e82428387466400140a78c862ac204ec0df000622f45aa85471192155c3238b570c3e223c0538773117602747998127213a00740e1845708aa10b425f9199042e12840f585eb0ace0c84861929700ba16542469309236a31c20e1c003014e049c45d809d1e661dcc06f88bd16aa151c5ab81c3102e07640f58927197907ae2ab909d0c3e223c46484a10ac615645ac41d98006070c0538773102e049c45d809d1e66037c45e8b5516ae187c44788c907ca12840a441c3814e1dcc39f4127a08a172c2288599120a1a3a04ec0a70ee60274053800302321dcc06f801d042e212c45f8003117a2d5c2ab88c911be539491840a7814e1d940ec40a78006037c0e181fb124e22ec00d81270aae07ac657831d014e20a441587371cee00fc1d185a123f2052c99d83e0814f0c7430089270036049c10280a71cee1a441d08747258e4562053c31d124e24242d083a3014d081622b84550442399448441fb86320e8c1d0934b1a9107ae7998557000622f411b41d9800622f40e18927117e2d2c45d855701be2d5c00d8127213a0f9416488c906a2313490695ad061e397c0ce83690aa21fac40b87430a6610cc48c868b0a4e1d749c341cd9176000a0e1c0031176000c06f801b024e085c1428b570c3e223c06e88bf2a822b7470f860c824f1dc482285cb08a2248c66640df8006037cad087710bc23a540e1812707ba0b62093c00301be070c39481268387249c210412781be40bc0638b570006037c3b885e11d2a2d7c48c88bb01ba568445e8b550c3e223c2ab88c9117e23fc39f95432a8a10cc5a98adb0b4a34a480f887f023e530c33e40df8386000c2ab81cd16be248c40b876b0632365c06f89090a22049c29e41cd80062d5c30f888f03b222ec48c88370b9e0fb424a81cd1056229c3a08df1120207ac2e341d9800622fc45d8b57123220dc45e8b550c3e223c0ec81dd2a822d4c56f8a7f042507761938ef683b3155c7e28b571232000c45e8b550a8e187c464876509a5070e0018903038507363b9876501ba17a475881cc8387000c45e8b550a8e2d5c30f8557119240bc6cb81c316be24640ee8b57000640bc6cb81c316be24640e488bf0c3e223c09e8add15be387c53f81d8839b24640e641d99232365c81788bd117607640e6c7490eca07320ecd02f16aa229c2e7821316a5070e45f88170ed615240ec81c283bb0fb49e2961b09a50736799826a827b22ecaa0413388664b6a08fc5470c3e223c48c912f1bea2b6c56a8adf149a284453f85670ac617d42fb84cb0992374c02283e70266104c7af8a15133a28c44b881a109621fcc11c8c408217169480f8a1d24f9041e0fd85a5203e49f484c83f11439036e5c68b8705862e22057c54715b62b5456f8a4d142229fc2b385f71bb24184022807080a7321450888f711e60a4c2fa85f7027a13e45004041966a01b457d401f8f724db2001cb5716c6243c2ab861f111e000c057804116aa004c3b288c1020e22047528b4f16ba16c400f8b5f01ba530c293868b1c92482c56d83fd0eba293438e8b13039a3e54a73401f820e3a945b188810aae2d5c0208b55118a2d2c00980af0006187c06d8b2f00a62b6c52694e729ea007a083c55716ae01045aa88c51696004c5b1890f0c3e223c08380db1f6a50f4b1695452a863a9c0638adb15aa48a4a7a89e913e224cc27f8b2e820f155c00180af16ae01045aa88c1118a004c3b28b63121e187c44788c9184e03740858653018e041c38e8335141e569424b9383099e4494569860715ba49bc1c683711c3e173c5a78b5f16ba3adc2938d1910a22c4c15581cd064a0e241ec41078216031c2ab8003015e2d5c0208b551182223c0098765118a2d2c0838b63121e187c1fe811f1f6a52f47ca8adb149a15949bf8af4823f2d5c5b1810b0cc6031c3298557000602bc0208b551182004c3b288c9184e223c4628b4b0cea0b5c1a8878f1ae6115c30394ff007e09fc5af8b4f16ba530c589821d1a31042e2ab8003015e2d5c0208b551182037444780130eca23145a5810716c6243c464861f1e3637e45748ae7068a0d4c5268ad72976491caa095a5063a0c1c1fe925a820f168c7e2909d11b2454c16e4041815e000c5ab8b63121e23242ab861f0a8e010408587652406041c2d18fc5071e4272085cb570c3e2d8c447804115ce2b5c92386590a8e28fc2fa84c7121e234c13285f702162bb453f8ae9153602bc37d8107023e0f9c0138a1b082616c46e9846324ae2fbc29d846d1059))) (q (q (ReplayFast.packedGroup 6 0x223c7a180050b6616c4037801905d2454c3a480af01be02b400490f30d6e21544eb82872161037e447861f123202bc26285250ad6482c42a8071050e401a057c4ed09f2482a056c01900de454c3a48323000622f45aa8b570aae2ac456e8aa915b6293448c82e9013a151c30f888f020e15ac038897d130625fc4b8894f055e0d5475980ad01622e72004c00516ae246400188bd16aa151c4478f4309da14945a5861f0aae2ac456a8a110bee03ac07690df0b6600244b28f37146238bc8ec83e709621fcc7c64009800622f45aa8b570aae2ac456d8a8f149a2464037806700320ba404e85470c3e223c1aa80af12fa01c42b583e70012036e62f8b5a801309740d58eb31296002451a8789096102be71791d90e0e0f9c0d58942815b21045ac400596ae246403780670032000c30f800511760f9430080dd0e92172c5a78027a986071a002cb4b16ae2464037806700320ba404e8003117a2d542a3861f111e02b46e986b30996149406f8adb15ba2b545268aa91422158c2fa85f721be0f9c07680eb020e1ee405780090f1212c451d8005004d02be2a3861f15aa28442fb80ed0bea223c56d8a4d0ac60f9c86f80af151225943768a311f1a12c2057c5470c3e2b5450885f701da17d44478adb149a158c1f38355000a28ec2588d852619001637d861f0a8e2b5450885f5111e2b6c526856307ce261c00280af0356036a083c3e708263d7c50a8a1b146225c401384b10fe608c43e086f681bf2d2c00188bd16aa223c1448b4c815b223c53c8ad7027901be0338b5716be24640568b570006027400c80c7014e2d2c174806e815b2d4c00c80030c0202b42f085a307ca1d245ab88bd16aa02740338b5f117603745a782db025902b600c80030c02168c1f28b57117a2d5404e806716be485c2ab85e30efa2d4c4478b591c3a2bd2053c8bf0005019e00188bf0032000c49180671cde031c3c083e505d202745ab8b4b00df22ec90b8b5d16b62d4c5a686ef1195019e00189230032155c033806f1a721ddc929406f813a000c00c9393117a07340374067800622ec00c80032726027445e806700df398c06f40678eee006492480031a72248c6f18be1117e16049c985f10f4a479c5a58003117a2d545ab861f111e23242af8b4d16262bd45a7836f0c0605b49a28df515b62b841c88657132a256c12d4019965e0064001806f0232019c1f68ca3124e0e9c5ab8557213a22f45aa88bf16960fbc57a406f823e000c053801900ce000c5ab9231169a173c69c88d916be2c4c08082c08033019c0018b570c3e2cbc03781071216249c5ac801911062d7c9188b4d1a5a173c6728b4f0ca22c4a00cc09d16b62d5c00188bd16aa02740338b2f00de041c485892716b2151c30f888f0aae1b9c056810b0f0a172c09082e322f62d7c16181f923b20694a7384670652006408281f1246a3642090c003117a2d542a38b570c3e223c2c89278820f01bc00188bd16aa2d5c0838b590217187c0a68adb1f8e2d7a083c10712c2019a083c11f165e01bc5ac80ad800622f45aa8b5716be5384161406f80ce027400188bd124601bc73780ad117650f406fcf33058902b6001806712462d5c30f88bd16aa39bc0a48a4d15b60b4a053c8bf1cd501be45d8e6280cf027400188bd16aa2d5c0639217014e02b403780df16a62cbc2d289190a8e187c447806715b62b5456f8a4d1a52284453f8567228a40748a485f50bee374435a8359020e04d44ed8a751f120682083c5a5203e40741f8810a80cf246430f8e851f8e2f8c16d806681bf2d4c06f80a716be01bc04e80c716ae187c0838b5b14d62d62083cb4f29b22d3206fc0a716be01bc056809d242e000c45e8b5516ae24745a981071682528406f8b34820f2d5c2d2891d013a485c0638003117a2d542a3861f111e3a141ad81bb1a6a2b6c56a8adf1bea29346948a1114fe05948a285f50bee49f423184c909ea041c2959423148626740d0406f96a601bc08fc09d16b501be5978b57014e02b404e9217018e000c45e8b550c3e01bc49a8a5715ae037c48c8b5f0eee0774169406f8006420437d80ad000622f45aa8b570242019e48c85a50a8e187c4478067191a2b5c51f84b30ac640cc39685f507ce4a62033c9190b4a151c30f888f14ae29e40338567149a2b6c75090331ecd019e48c85a50c3e29e435a8a57229204d480f843f00de019c7b3816f06c226a408f86f31285048648c85a50a8e187c2ab88c91a6a3a141ad859f15b6047c52b8a79149a042a06fc5a5111e24d416d84f0814f2cbc57a8557274e000c45e8b55014e328c1f78272814f000c45e8b5515ea2d5c97f861f149a2b6c7428b4d02322d6400188bd16aa2bd45ab861f0a8e02745ad921711da1b9c6ab8896813b048406f8557013a4e9c00188bd16aa029c5af95d3117e0c3c5a58af507de2cba053c185000622ec799812101be155c45e8b550a8e2d5c30f80a68243027406f80030aae04841f286010ee2178a090c88f0386157c09041c3830a070c06f8557013a4e9c0638003117a2d542a38b570c3e223c14288bb0bd22b6c56a8adf151e29345088a7f0ace158c5a685f71bb241845af804509922d745ac95f915e1061600188bb00061d940c283e500ee0a1406f8557013a4e9c06388bd16aa151c5ab861f111e07641fe8563149a2b6c5af868b16b9) (ReplayFast.packedGroup 6 0x15e00180470bbe01347998005127239a41f98d4f16b22d340628b12808f01340028557000601645b180471d4a007c5aa8013118a015c5a58b2f06564ba417292aa808f0134002800300b22d8c2ab85c913aa011c30a8b55118a015c5a58c032a29011e2ab8b5f000a223c27d8adb151e011c2e28b42808f000c02c855716be2d8c44784fb15aa321456d89e9048a001479980472cbe231411b404d800a000c02c8b63111e019c5aa861501b617246348129011e0ce45af8933013a5074026824501d62b5464294410ca62d6c5ae8b2f252a037c21982b715f5013604e800501b6000c2e48c690252023c19c89330efe019c5aa8615009a230c38d8b4b034a0804597409d8006036c2e48c6900b2155c047833916be3c24002896f0efe04a40338b5516c64b24956809d0fd61cf40768295255e2622076c9330c2a223c0758adb13d22cbc57a804701bd03ae7078482811f001406d80030b9231a4094808f019a391a047c0db00061724634806716aa1854464805916c6223c12b88c301d62b6c04740eb8006001406d85c900b22d8c464806716aa31a412b88c301d6194c94a84330f3e2a6c1b940eba83a1854447837f28f1039e30a8547000601645b1888f14d22b6c57480e681b7019c5aa86150a8e00142ab800300b22d8c4478ea501da036c0758c690b462d4c334951114ae34a456b8a3f15d244bc073c0e7119d03ae0338b5501da03ac5a940ed80060ce4ac6801e81d703b403380050aae036c07540ed800a2d4c2d38b4e81d72d7c0028b55000601645b18b5b1dce2d3a06fc6150a8e223c03680df06b63af40c992291bf22b6c56e888705c60b841ca83970cda29345548c07225615ac4a385b507ce2e849c28b9e81bf2df45c68b8b0f5216d496f40af80a62922033c003000a155c00980af00ce23145a5876500b22d8c06d82232a29036e3b28472819b1d9465c823c815f019c2ab80130eca0014001805911923a9465c822302520cac06b40678aae004c3b288c100060ce403380ad000601644628b4b111e3a9459794c303ae011c68194a6815b01641118ea480cf000c19c8557118a2d2c009800500b22d8c03389391ef602743f580ad1d5102763b28f871f52085426b4067918a000c19c95431696230402c8b6301ba019c573965e80cf223c2ab88c915ae0084af440059192155c001805916c6176c0028c6905fe019c8dc809d16aa231416a8b4b1d4a0cbc26d80ad95ce029e0108b2e813b232400185db00b2001417f8c690aae019c5af8b632372223c30a809d2a8e383c4618482813b000c02c85db000a31a42ab807b0e52232417f8067111e1df430a8b2f15b627a45268547169a2bd403688471f6215aa023c883169a2bd41ad9146803f2cbc57a8615169a3af456d93b716a500160019053000a2d2c00185db1192155c02c8b6300ce027416a8b55015a24f40239045014e51741a9888f225e02dc5af8adb1132102c5478be30eb2007a056c0030aae027416a8b55119201642ed8067000a2d2c5b191b92a8644bc570895b015a02bc75393ca815f001405680030aae027416a8b55119201642ed80672a862d8c8dc912f15b627a47d58b4b05be0f7464840ad8006155c46480590bb6019c597409d9192155c00180590bb6019c59788c90aae000c02c85db00ce001404e954316c646e45a5888f00e2194457a8b5f05be000c02c8b63237201b405683130f9a49143dc8f80815b000c02c8b6323722e1c3dc893320f102764648557000601642ed8067000a2d8c447893d008e029ca2e8071969613645b14005800601645b1832d118a00148298071075e517404e40a780b245ac950409d800601647528b5516c62d7c5ac85ff111e18543dc88cf15aa151c02940719192155c00180590bb600148298067118a2d5430a8b63111e46e40388b5f09f62b6c5268b2f0ca22d545a986151b8a2bd2038c00300b22d8c0029053237223145aa8b5f00df223c5a98ea516b219a407f8b1280cf3344126400580064b94464800300b200147d587851be500664648174800b23242ab8003000a016400c8fab0bb601643b88451056a376c96495310656499c066932e803323242ab8003000a00243b88451056a376c67a87430656208c6de9242801323240ba8002800b176c02c8cd125ca0932001c06716be000c45d8b5d00ce00145ab8919013a4f24345400580de006400185cb0c022d3400c800300de172c3008cd116ae2464033809d0c3e223c00488d315ba2b8470f895b000a41d48f388bb23fa01c4583816d067d01c63d4891903dd00164478b570c3e000c45e8b550a8e246400488d315b6293400c806f0b9618040028cd100ce0274053856700ba2d64447861f1232234c56d8add1c3e2a3c3dc84e700e21aac056830f0612069406d40ad9232187c44788d315ba387c03887b915c2256c2ab88c9077a211433e40a79232187c44788d315ba387c3538b5900e324643dc84e72b890026001834d04e500160538b571232019c00c82e9000622f45aa861f111e2d2c00285a30b6216cc30080090f721f043df8af500e20a24939907516f901c62a38adb15aa293450885f50bee437c076894f12d2260c50c8071092215aa004c00516ae16cc57a8003117a2d545a5854716ae187c2ab8ab115aa28442fb80eb01da437c56f8a7f15ba387c56d8a4d1232)) (q (ReplayFast.packedGroup 6 0x18405a887f20ca0eec15680fe80af18542a38023111e103402b85630b6a2c2a037c88f1192514c1d2934c80cb1854011802d111e17a4461927280af103430a85470046007c464800300b22d8c4478e4b0f721d5c94d85b5257e47645bd8adb15ba2b548618a8f149a387c6428af10ad63ca46d98ec91bae3aac29184f312e2301c4b2806520c900f6016801f000a23242ab800300b22d8c4478ea5007a015c2ef8323115a1d240378013118a42545a5837116a615145ac8b4f06de2c4c3dc840d0b4e4a9402482590c52189c0d88d5e80df2d4c5aa8615000a2d649528b4e80af00f401680051192155ca32805716aa0e1c28d405780060164752802d00462d8c44788c516962304799824527e22d3201ec02316bd00b60118b5f003e001402b87650aae232401180d505ae1e3c26b81cf034a000ca77805916c6223c01685c901ae0d44026830105fa01bc5aa85470c2a023c461803c811f2324463808f0b364c2432980e50bee28f456f82a8811f0fa4957934b187a0a841a1406f8b921d944608cdd0cf2239a016c00300b2001400f805729de1d942ab802301aa0b5c3c784d7034a2d8c0168b55118a00f601e8b4a805b000c002801f00ae53bca3287650059019e57c85b516f9015e5a6802316be000c02c941d0aae004c5aa8615003e001401180d516c6223c0d488c31696386ca2d403d969e2bd45898957169900b600180591d4a008c5b185470c2a480c26d80dd11860dc40914023803e155c001805916c602040098b550a8e18540118c6924921ddc2d185c92766480c26d87eb033e5104334956d0701008e2ab801f000602040098b550c2a151c49c8f151d06001402c8b63004632bc18e8e3f1df2168c9d980670f4a3ccc0478a6915b62ba48978345005a0c1c02b8e2a805b00b41688103007a0e34714941a80af0d1449c805916c6230ca168b4b02fe04ac29b83e30ca621a46f040238046000c02c801f010217249d985a30aae004c5aa86150a8e24e4741800516c6223c02b88c316962d342ff92888047008c002801f000624e474180811a9e223c0378535007e04c405e8a8f013a036c4618e6316b236345a740db800601642ab801f0102004c5aa893900de008c29a803f026202f4547809d257e2b54526941d1e2a3a0c0028b4b169e151c4478b5915ea2c4c5ad844f21520a2a04ecf3311863ccc05e8003003e24e478a808101b62b5404e40db949a000c02c941d0aae004c5aa8547000a223c5a58b4f16b2113c3e2828b15e9027600f80030102155c009809d16a902f600f800301020164a0e855700262d5430a88c916c6223c56d8ae9257e44bc2f4826511862d2c1b884f72432597c1ab856d0f86202c60c406f8046007c00180811272155c0098b550c2a151c78a8e83000a01bca328057011e2b6c04ec8c3238e44ba037c06f0d0a05ca037c03f0d021bd2011c01f000624e4040855700262d5430a8f1500b22d8c447803900461fac40985e915aa507464288f301e6194c5a985c904463be442d86f48047155c00f80030102004c5aa89391e2a3a0c0028023063a38fc16585a3007a21c43d28066807b1b6429c8e88804700e401e801f0006020449c8f15000a01bc2e480230ca64a541ce859a8047000c02c941d16c608cc2ab801316aa18542a3888f15ce2b5c51f85e90bee230c0118b4a80df01bc0028003003e24e478a94650aae02040098059070a09fc01c8b551d06019c04e80bd0a321bd204ec00300b2007c04093b3000a24e47418d4f0aae004c5aa861516c6223c0478adb15d244bc26d826516b21f0c04e840d2716293c5158b4d08ea0d7c76484fd183102f60018059003e02049d9800512723a0c6a7855700262d545b185a3114a023c56d8ae9225e0d145ac8547013a2614431409d8a8e223c5ce8b7d0ad22e52047cb550c2a151c002888f1a8d01be2ab801f000602040098b550c2a151c49c8f151d06001402c888f114e22a42d1830f00ae019c3d2886d0556230c5a58371169a3f2466340678c2a151c4478557257e4b7c56d8a8f149a158c5ac8f39080e103c206806100d62c648b88b9c80af353c4478f33169e2d6454081e317d90136340958680432d542a38438803f000c00f893d00e6000c00f893d009a0164464802100ae32fc7d540578042000c02680050aae01645b18c03165e4ba45a588c516aa230c799817c8043013400f8005000611240108b55008f151c0c04021800a01342ab8003003e112449e8013118a3dec5a5830f11825594799962a801724f43b591290b9223047bd873f0e8206443f4802100160fe40f680391ac2492c36386cd0c0d00862e4893d0442116499b8cf707960f341ea813f0aa9007e0018047004224e402b892d0b92007c08640578006008449c8b2f009a00142ab8059111e177c73483f3002650746a78b5b16b22d5437385470c2a04744698b4f15b610341774021965e013400288c90aae000c02c8b63111e2d7c02b85df02523a9401088c516aa055c0378ad50652321484a812528bd00860028003009a2cbc02b81290bbe23242ab805916c6223c5a5807100420ca457390951e46004c092405796be24cc02b88c529ca2d6457a87b900da02f202bc00511922d542a38615169e2bd42da84d2808f2cbc023804d000a23242ab800300b22d8c447805702522d7c1228ea50a01) (ReplayFast.packedGroup 6 0x2b8457a8b4b13d22aa4642895b25ea06fc4628f19288236cc5aa84ad095617bc2f38c0724f20b844a340018002301200fcb5b00b20014120941d16c6244444880b716962d7c0ae8b1280172264764820312e1002618886e711322b6c56a8a8f13d22a6c642915705e634447648730800b2d44001c0210016000c02c8b63003e2434002800900460e62004c0570006011c2d180410012002c02c8b63003e2434002888f007a2d5430a8061063a3e443a4802f169e078c5ac402f80160024001805916c6007c4868bf501f200ba030c88f166a2cfc5a18b110eb6078a01ec557002600f459740578006002c0028041008e177c02b8b5905d20de202bc0030bbe002c002869f0aae22241c385090aae22142a2828d172a35ac6848afe808f002c001801f12160014777805716aa01cc0234057800601645b1801f121a2d7c2ab8e4100250106001805916c6007c48685570b9201040098e4116bd01060018005001601645b1801f121a3be41cc8b550a8e3be4485855700e6130a005c00300b22d8c00f890d001617240bb400b800601645b1801f12222d34004800300b22d8c00f890b000a155c786800b00262d5402b8c692492168c2ef8b532c7a19a4a888a5714b6323454e912b0082019403081831681018621e806080cb2d0c0368b0880c3424c4164057800601645b1945d003d002e00280030eca002c0664009800601645b1801f121a242c00288c9111e1e2400488c116aa151c30a80571e42019478a89fd00ce5194035924916162e84a1f83db0f3e330c00893c70cd2485462b809f0492295c52d8a2500c210241ff8a3f153a17d40cb830b1ead01ae0028003003e242c0328f1500ce5194004805916c6244402b8f2111822d5430a888f119246e45be811b17123bf4334843d07fa0922033c0650012007c001805916c6172477c8c6923710196004800300b22d8c00f890d00ca1ddc5af40658012007c02b81430aae00144608b550c2a000c02c8b631216223c45488a70e321c6c18785a30bbe17241fe81a5271629245298d2513de230c5a5876118ca0afa02bc0050012000c02c8b63003e24443b2800b019a2d32005c01f000601645b18081079100263c4800300b22d8c00f890d0012002c017803d81022d7a017cb590aae004c5aa86150006008477c963d00b23e4400287491dde168c18e801f12163c545b1869f005e2bec5ce8b191ad2015c5458a93007a326c24340578dce185444788c921524dec01e8a49095e158c02e806100d62a240c68ad0807b19a43738c631a4a284462b9365276246142fa843f0c9500be2ab801316aa18540018ef92c7a3bbc2d18005111e10349c58a491a4a00bc02c8b63177e0e04a88402f80063be400f805916c64a145a940218006007c02c958b16c5002e001805916c6007c48588c9001601cc76d400b8aae000c02c8b63000a007c486800916be002c0098b550a8e008421c8b3e8043000c02c8b63000a002400f890d16be002c2ab801316aa0084a438b0516460c541f780a88043155c00980208017002c00f890b1ef500b628596128017000c02c8b63003e24345af802d064e0024002800300b22d8c2ab88c9101e1dac39f843300162d542a388c319722d2c80c94651dc6029c52b400b901e2314005402d8012000c02c8b63003e46e4734832a8013000c02c8b63003e24444858557111e008c0048773083632fc45391b91666172434980ad086623042894009800601645b1801f122200241928b4c8013008c001805916c6007c488890b000a232400484490f062df45c38b89115e4a142e4811a8047000c02c8b63003e2434485800511920c84741961511562e845f3943f0b924a14a21401f8046007c002800300b22d8c2ab88c9005a0c74ab5893d1df23e44a328749007a3c349068013276612dc5aa8387005e2b6c56e8a4d1a522a6c70f80570cd2544202bcbc3177e2e5457f87f502c100be2ab801f005a0c74001893d007a48340098b550c2a01645b188c91e1a55ac77c8023000a12dc9d98f910e92223c89792bf068a099418281cf053205fc01784c100ae2f0c5df8b9515fe383c3fa817104062f0447a81990151015e2ab801f000600b477c831d127a00f49068013070e2d5402c93b3000a55aca328b630cd2039c6949510807b2d64001801f005a001477c956b28ca24f4011855700b22d8c447803d16aa0e1c30a805715b62934037938b197e10345d08b951632226c33480fe80af164495f403d805a230401180052a06155c00f80031f221d240028ef92ad6519418e8023111e2b6ca2a834516ba2d3c69b86e910c500b601188c9111e00b401e8b55118a230402b8adb06de515202bc023000a0e0a01ec01f000a008c001803d0252172401688c90aae01645b1888f0a8e18540328adb15ba2b545708a4d1392387c642895b00ae2e6c5c38be7290e2c142b184af24220ffc030806b00ce430c6448be30e9222641e982031d9236cc9038c1880cf2f9c5c38b9b111e35445919427062e00449028dc7031e0a2c4a3835d240e26fc3fe895280af18542a38023000a015c5be8b8d00ce392a02bc0050046007c001805916c6151c30a806f2186354434f805715f62e8458c87b9057a0c5c7558e4f00961ff43fd808f081e14a45218a4512e2308c1cb92b4811f0c5c15e888f0c2a151c2b1856b23b2)))) (q (q (q (ReplayFast.packedGroup 6 0xc5b08841169e011c485892116c601943b28ca516a622dc001809916ae16c45b080d916be2d548e080a11ff901965b18b5100062d8406c8b5f01322d5c5ad8013283a47041408a1e808f01144208b4f16a2000c5b080d9013222ac454920d116a173c3a48b5b16ba03740638b530dde51aa022cb5100062d84459830f06462cbc5b1832916262d440018b6101b20264193855f002a0a040228b4f00562d640d9807f16be2d3415e8021165e2c4c5a8800316c203640158b59118601ca010cb4d165e2d2c1b894e5037900565a880032015003e1948b13064e2d341918b2f0bb2229c485806f16c20c0c00788bd004225040358609008e2d6400a8064808f0c8c59788bd16c617640718329061e1f946b782011f6a06948098f20804322f45b1893916be33945ac80011add003e0378b610bb20ca45898327169a0c8c597802116be33945ac800f22fa020c023837d01a22692041c32916260c8c5978327169a01bc5b0802116be33945ac85d906060d6c5aa800f001245f45b180011696023484b88a71216020c1368b531d4a122c0f6824b01862b9c3d28de8811b17648be88a71216182496688d3141e2b542128c850106230c06e91ce801f0ca45898323165e0c9c5a6806f16c200845af8ce516b20af45aa835b06061764453890b061e2d5c4a0860f11a62b6c56e89c91c3e022c13e800f19a608b40d28b5b0ea60842045cb5f03920712037c06f06462cbc1938b4d06522c4c2ec88a70103242c06c8b59116a01ce5af8b5d01ba161a037c5d9114e23746bb857880d717644538327117a038c2bc8577116e2d844a0806b212e1f942138d4480d7230428b4045919202640228067916e4702022c45f01b22d7c464809916ae374c53e8e1f0089011e682807a808b183445a80dc804303645b0800316a2011c58985d916aa48e46fd88a71d2a2d341878323121624e45b18b2f06062d5c140860f05a62b6c56a89e9190a2844033802103662d62010c1a7034a03645b08b4d06b63e945ae94412026313c3d2810500422204441804520f100861ad928b1bf2201401040458bee17d402284ad094e426a033c35b07860804178888911060b842fb85f51bf2042427c802080cb2d3c06c8b6100062d442ec9239169a37ec1918b2f06b6229c49c8b571d2a2d8c485830f008e2c4c0d9875b13861f143e1806516aa0a0430782d307862b6c56a888905c20b8c4f484a9142210c4178406581b22d840018b510df601864608036808f1e0c0f24041911a1bec5a788c9106e1ee43ab80411f5622f45aa81c91a5d01065a787570f7220dc34f8b4d00062d44464804116aa22f44a0804715ea05b402b8b132c2a1dcc597829b10922d4c56b8aca80af149c0b48abd1c9d011e0018b51011602ac5898ce5165d010629387570f7220dc446869f169a000c5a888c90c1e3f1c6978add15be037470f8a7f1c223efc5288b1315ea3da419488bb1d0d00f65a68af500b22d5c0b688bd16aa183c2af800316a22d649908b5f1f8e2b7c53f803d1c1a0cf40638e3d16a500f645e8b5500b22d5c5ac800316a24c845af8fc715aa284456e8aa91c3e2b6c54787b908be2d342af88c90a0a2d6c8bd85cd0586393401a8b132b822cbc0da81ad05823c6408a84ad045500d645e8b5500b22d5c0018b5126422d7c7e38add1c3e1ee42af8b4d03923aaa00ac00316a2175c5ac8b57119219445898035169a005445e932116aa2d7c6728fc7165e2b6cad08323010a2a3c5ad924f06110056464800316a200d45a685d70ca22c4c5ac850516ae2d8c1b58323165e0b3400a8ce516962d7c4618516806b3ad4aaf92371f5500be41f80b1076a04dc1de400980120262011c4a70c2617d2010d07f15aa284447b839705260d6c1e28975133e154c2fb81a103260b8c077401996c6002c46493e111220ba40018e87061e2d4401180210ca6031c2cc952f03d20fd4271842b05021dfc00c80fa8043000c448800b169a0d6c5b18b5100422ba457389e91a522b5c83f860903d215e45ab805d05ea2d6c5a78b5311124b2a010c00b283a00845a58b6311924f842be40239192002c3c288a71282507401180c700422d2c4ff88c3006d008e464800b0f0a229c4a093e116c6224405988c30b8200da010cb6311924f84196810f15ce3cf200fca9915ce03da00ccb63118a02ca005cb4d00132d6c00c801f0046414c6a780050ba624e4455802100b22d8c17489d5005e2d5400580090c120322004c35b1222224483f8b4f16b22c4c0d9800880170014010802305d2174c4ea802f16aa24e4455830f0032007c8298d4f00b22d8c44c835b122222445ac8b13169e2d4c3bd86e70c5e031411281b30cd238dc3e1800920fe186c4b2897100160e5c5748113151e11c41719157128500be2e98939114e018c2ea8ef08047016400f94108043007c00285d3119200841b681748043008402c8b63003e3ccc61d8ad5190a2b6c54d8a8f12220014174802320a6081c0a294de8047353c0118de5164e03dc7ef402397ca03dc9f7402180b22d8c00f8f3318762b6c5f18019032a2c945f785bb20a6353a00cc01f000a174c1748019006a275200fc005003e008c0108b5a80471dfc36181c0804300141208b5f112201645b1891106b60014120801f286e50745ae86ef048a0ba449987a9011a4fc456d8add15aa) (ReplayFast.packedGroup 6 0x1145b08015085208645ac804116bd022e28282a30605021600a85c316c2000414787852b822cbc00c88bd007a427c212821f039501be0008af501022d340b6804500de00bc5b0869f002a031c5a985ad0d6a29ec53c8d2915ae5444ae082d2810301bc0178b610d3e00540008af5064a50f4007828f16be031c5a98b4f02a624647038ffe80df00bc5b0869f002a2d6c0008af5110201bc192943d051e2d7c5a78919001e031c3bd85a927e5003e19280150b86003c659406f805e2d8434f8015000201bc06385c30102006473e8e86810300bc5b080150d3e01bc06385c301022d3c329932308660114440887b16b60024214821916b245ec5af81c923e500265a6802f16c2000457a8b2f05a6002456f8e9514fe3efc5af4081808a2d34444801500020212037c045169a222443d802f16c200540008af500de2d4c2e180810b6e2d3c042c28f2b820c3c597801906b600f40c9805d1441020600a85c300022bd45a6816d008a00bc5b0869f1bea1ad41ad8a79165e2b5c19084290432233c1868e8680df000457a8b4d02da011443d802f16c216042d6877b1bea23141b7402f802a0ecc01788b70ef500be0008af5002a0ecc5a985ad0d3e031c06c8b5f16b6011c5a68045005e05b4ae0814f169d011e00a83b316a603645af8001064a22d4147824e805f2cbc0008af5002a0ecc5a985ad242e1a7c06380d916be2d6c5a68045126605b435a8a7b14ee27a46948c852a22162c2c485dd0bae110421f892116c6349ca268b5516da025c6408b5900ba45ba00ac00115ea2d44009800316aa2d8404c854716ae470400a8b4d008a011c5a7802f165e345c32c841d018d00be5a8801316aa000c04c91c1002a2d340178b5700022bd40b680450b662d8406c8b5b1b6a22e44908b6916c5011e5a8801316aa000c04c91c1002a2d340178b6101b22d7c5ab854700022bd40328fbf124229ec6da8f74805f000c5b080d916be02645ab800115ea1dfc3c28b4f0a42052200acb5100022bd4001809916ae16cc00991c116c203645aa854716b60c94690914316b21e1400a8b4f150222eca2440098f0a2d3c3c18b5f0efe2d645ad800115ea2d34022800916ae01040b685b70a4e2d8400a88bd00420ecc5a8806d081a4704675402196ae031c5a9877b028d00563c28b4f0f062d7c3bf8b5916b62d8c0328e8f07662d4a007c7830efe0c947218c991f55000600a85d90002003c450802f165e00845a68c99246e24ec023877f212a3eaa023c001005e2cbc0108b4d12762d7c00a9237001e22842ec8c9906062d843a4890b1626011c3b28b590f7201bc46183bf05ee58aa037c00f008e1d945ac802f165e00845a680152abe2d3c58981f516ae000449d8b5f12162d7406e8158808f00540178b2f00422d34000893b246e2d8c00788a10bb232645b0890b283a4ba45a588c30002003c4508015005e2cbc0108b4d246e24ec2ec8c991f562b1c5a781f516ae2d7c5b18b610e92242c5ae809b1a3a2d52017c001001e228400a8085180213945aa8b59005e094c0558b5b0f0218c45af830916c23eac0d2805905862d5a017c01509ca2d640428001001e22843a4890b0bb21e0c84a8b5f16b61b9c8e6857b0c120c7c1fe91d916c100861d78001001e228448580150bb200843bf8783051e42545ac8b5f169e2d6c0048b5700822d8449083b31baa2d8a010c3af0002003c45080150bb20084563877721ee2d7c5ad800916ae00bc4908b630fea07145598c851a4e2d540ea942a805f2d7c5a78b570a4e49d458983af12162d844a0835b117a2d543078e2515ba2b8470f895b0c1a061c28a883b005e1efc0b58c2280432c4c174800f0e9200044858b5900422d840628ce503122d7c49189390ed65074041400f802a176400788ac80432c4c0408001802a17647cb95bb1a76229c5a68b13165e00045a7878120ae2d7c5ac8ce516c222e400a85d900022d3c82b8b591a762cbcadd8b1303663e5c5a688a70f022d7c15e8503008a22ac18788b3004100060378b57002a3e5c2ec8d3b165e56ec5898b4d114e00045b080d9116e2d7c5aa80470eca2d642c28f6c808f03645af845f116a03740e28ab3190a22cc693400188be01bc5ab80150bb234ec59795bb16263e5c5a688a7008e2d6c046877716be04045ae808b000202a2045c777008a2d345b193f316aa183c7128add1c3e022a046c04708be00542ec88a72b761e1c28b808d011f22ec5b1408d802a17644538d3b1f2e0114add804708be1e1c28b88c900de23b47908083a90202a2023c0150bb234ec59795bb16263e5c5a68047114d01be00a85d91a762cbcadd8b131f2e2d3445380990012011e3b58b5f0eca33945ac4045969a157c04c805912222d8a00acb5100062d8404c80d916ae2d7c022804716b2005445585e10b9e2d3c0358913184901ae5a8800316c203645af809916ae149c5a98abb1fe900560238b5916a2000c5b080d916be02645ab807f121624c44908b4d16c600545ad801322f601943fa86e716aa47041408b4f0a8e349c3948ae915ce2bac5778b13151e2a6c09d8a3f1c3e256c15e85b91c9a1c2c7568a5d0bee17d480888530f7a07dc27783eb1ab23f4200acb5100062d844908b631216011c02280d916be02645ab8acd169e149c2d8801516aa470414086b314960522023c04516a2)) (q (ReplayFast.packedGroup 6 0xa7400c8279003a0cac65988ad159e031c5a985a3169e00b4af3800e803b396406c8e411176170c752808280332d5c487808e802f03645b0800316a239645ab876b0012000403b845b045a066c7d492c10b863d340f0802911c2074411090130f4a005c485855f121e09bc5b1401781b22d840018b510012000422d85c316a63964063822d169e168c03b830316ae003c1d7893b04de2d8c7528251169623145aa877b0c1e3afc00ac05315a9003e06c830300122c4c00086a3165e2d840018b511cb22d5c57a8b4d06562124ae9816316c500260008af50012003c5ab8017002a031c5a985ad00322d7c06c8e99287a2d845978303169a0d6c0b68df50c1e2d5445e88c5004900660008af5001e2d5c00a8b53002e002400c8b612ab200745a780210bba57044908b2f117200965b18b4d16960dc483e4021801e2d5c0008af5001200645b09559169a00545a980c7002e2d440108b2f2c2a22e44908b4b16c629845768a7f00ce3762010cb51001200645b09559169a00545a9800f018e005c5ab800115ea34c48e088bd118a3a9415d8b4a803b0004004801916c2556400a800f018e2bd45ab8b530b5a005c2938b4d02da1ae453b8c85106e22dc45a8b5501ba22cc8e74019906e00545a98017001e2d5c004800115ea232400c8b590a0a1ee40108b4f00821d5c8cc8b63056237fc00e8b548043000c5a888c9001e000414785dd064a00f44a0401980062d44004877300320fdc5a7401980062d440048341165e20dc0008af5001e2d5c00a8b530b5a031c00b852700322d8c75280251ffe02840108b54804b23243078b55003a2314117402194ee3214532801d9182037200cc00115ea003c5ab801516a616b400488bd117646645aa94c3169a183c2354015802e003c5ab800900022bd400a8b63117a22ec093919916aa2d3c10b8b4d0b6e2d7c0b6852700322d8400194c30c1e01045a8889316b2170c1518b2e8033002400b801516c622ec8cc8127042e03745af8b4f16ba003c5ab83b300b62d4482f8b58802f003c004890b197e157a00ac8ed001e2d5c004800115ea00545af80d91d3250f45b08b2f06062d34001835b02da2d442e180b3002e4da45a788c50b6e2d541409346802f03645b0800316a2003c00480551f3600da00ac8ed001e00243b9883705362d440018b61002a55645a6401591da003c0048773106e0a6c5a8800316c2016c5ac8b5700022bd42d98015165e22e46e48b4b169e019c0db4015801e2d5c0008af502da0ebc0048773106e0a6c5a8800316c2016c5ac85b300da00545a78527081a33ac8e088c516960dc47f5401585d20ebc5a8800316c2016c5ac800f16ae00240f9800115ea117c2e58451002e16645048a7b0ca63bec6ec88c52381003e004877300022bd404c80591192000c5b18b510ba6396465b808b212a430c5af8b4d008a0c3c597800f16b2299c570895b037e00541e880090ee602640018b51196e01142e990c3165e01645b1800115ea2d3484a830f1cb22d7c0078b5914ce2b844ad81bf15aa32145a98ea51b6619c460380990012000c5a88e5916be174c8618b2f0ee632dc5a6800f16b2299c56a8c85008a01645b18ea5003a0374464808b00022bd44618f3d29ca2d4c338835b15b627a497a90650032160c4ed401d80b23a943b98cb70636597c461808880330264004877300062d4465b8b4d0ba6430c597835b1192022c0008af51cb22d7c0078b5914ce2b6c4f492f520ca28cc50b804500b22d8c56a8c851d4a36cc5a99095061e2b844ad81bf002a117c5088add155234a454787b90032143c034870d18ca0b841fe8405094a174401292b5059e17f45aa4019813200243b9800316a232dc5a685d321862cbc1ad88c90116000457a8e5916be003c5ac8a6715b627a497a906513a6011402c8b6315aa32147528db316a62b7455481b5035a251c2a789db29ca0b7c11f90691b85005604c835b00022bd45af8b5914ce2b6c4f492f515aa321454787b900062d4402c8b63169e02e43ab8b531d4a082c6d981ad23a6301c4a3906508021c12007c0090132000c5a885d321861dcc65b8e5900024da400e81c1001e0be402681e701964b342b0807d06ce03f2007c0090ee602640018b51196e01142e990c3165e01645b1800115ea2d3484a830f03821e944248ae112b606fc56a8c8515b627a49b4835b1cb22d7c464808b03e62d4c1388ea51b66474c60389b7001e18b4966831b0fa60372007c6fb0ba606e403e857905c2095402e961e801300540048b57013201642e9836d11923eac01882a300162cba004c01516b61a7c0048019064a50f4007828f16be031c5a98b4f00422d8445b877b008d00863078c7f1ab500660048609002a000401780210bba57042eb90eb165e01845b0803d00310186597860921d62d4c90b804516b603644908b63116e2d543bd8611079d00860008af5005e2d4c2d692170d3e031c5a6816d008a2d6c5a7806101b22d7c29380210d7222f453b86cf16c501860178b5316b62d3c000801d001200545b0860f16aa22f45b18c7f16be1e0c037832119920182037cb61117a2d8c0008af5169a0114597835b1f8623141b8402f8012182434f801500020ecc04281e880131a7c00a8001005e2d84040806f0b8602145a7808d165e002400c408d8d3e00bc040806f010a) (ReplayFast.packedGroup 6 0x24589800115ea00f445c804310ca2d34024c37127aa3cf2021c83716ae2d4c0048b13169e22d45ae944929b500f65b08017106e00540048001006600fc0c54033959e099c706401d9d4a2d8c00b8837002a031c5ab8b53001a002458988c9000600845a8801d16b214143ac87b900662d3c567831d05f6230c4628fd3022100ce09880091626000457a8dff05621fec3fe8b55071625c446290b3169500760018b51002e20dc00a802111922d8c5ab8b5300122c4c0008765053e2d3c6368b5d003a58d46c7401d80122c4c5a9801716ae2d8c41b88c900062d44000829f169e31b45ae80151d4a0c0c7da80a8802f00540008af516a62d5c2d680c7001a00e40048b5f01b21dac5b0827900060c0c5a8803316c63a947da8b4b118a2d543bd860f003a116c1168017014209b43f586b503c207b40ce8df902be15bc2b98c4f068a03d4097401d96be03645b0860f001209e40198b6300062d4400681310e4600dc3c4801d101a2b54169403381b22d840018b51102e005c00cc8bb006d00565ab801516be03645b08003121e00645a88b63006e205c00b401596ae003e0158913184a2d82006c00f16be003400a802b921a24641dc8b62802b2d8404c88b314c62d5a006c00f16be000457a800d002a2d440018b61013224c445b8b5716aa47042d98547005641144598b4f16c6149c14086b3206e29ec5ac8a4d0eca32bca73402b802a2d44001809916c20034000802b165e21942f190ee80572d4c00a8b5100060264063800115ea2d5c2d98b61116e47045aa807f001e2d7c0048b131d7237145278a53191a30cc4f78a791ba649f45a7851900662d64459802a806701b42a387590366472c6be853107fa04ca00ac00d001e2d7c000800900362c4c00a82b50ee23a345678e0d16ae2d4c18e8931124e2cbc13e8b6106062d8c0388b5911861d641138b5c802b155c00683af001e2d7c0048b1300022d3c01e8b2f0d4600fc448804316b21ee4618803316ae02e402483fd002901260048b130eba06cc3dc8b5700b2270c1b1836100022bd45a985af112200448068a8b15262a546198c85145a273c56e90150422233c9cd8845239d00565a980591d4a2d8c2e993e90aee2d543bd86090cd200544674033801e00345a7803d007e002458980010d462cbc5af804316b230c45a5875d15ea00442db852700be28b480a847b07fa10cc0248b53118600ca024c5c3106a1672021c00f001a2d3c01e803f165e2d7c0048b130eba000457a80110eca03345ab85b70a4e010c2e187b1271e341c493843316c611ec5138a2b021e011e53e8b4b24ae1112021c00f16be2d3c01e800d019a2d5c293800115ea16dc3b2803f00122c4c3518b2f0eba0044063826d03b607841fe841f08fa56bc5138a2f145613ac56b89cf14fa40cc10782b3214d00fe5978b5f00122c4c5a7875d00022bd40088b61013224c445a8b5716ba03742db815916b21d9463d87b104da07841fe856f084e098c1bd8ec0807b00340078b5f00122c4c1538b5700522d4c01e8b61222222d43b28b5d289222cca6d8b62807b003c5af800d00522d4c15380c716ae149c0008af50b6e0c740048b130eba004401e8765215e0f9437e8b631d4a10cc23d8a25145628a464291d314fa2adc1498187214d00f6464800f16be00340148b53054e2d5c0008af516b214143dc803311762d8c158810c80672d7c5ac87b9119214140048b130eba2d7406e8c6d1a5e356a014c2a716ae0c740048b130eba000457a85c321f6390c64c8b590a0a2d8c5b087b90562086c5aa921d0e55003600780090002003404c800316a2174c014803105f202e4026876521ee00fc195923b048e363c2bf92511e5e51ea018c029169e02640018b5100b22d8c4648b5f00621d945ac87b9006642d4031403380022bd45a985af00122c4c3ae8011169a0af48f3872316aa1dec266804300920ea457487fd1392021a018c00115ea2d4c2d780591d4a02645b188c900122c4c5a682bd23ce00c45aa84cd0cd22ba45738aeb15de27246948ad71396256c90291551de62d64282804b012a45cc3dc8ece80630004004809900062d445898af50022232402c8b4d057a479c9f483fd118a3bd41b7837114160ed2014c09900062d442e9805916c6232434f8b4d16be0004004801b1626117c1cd8acf16a60cac8ca8b590a0a00cc2668b5527d20ff42dc872a801b003c5af800916262d3415e800100362bd45ab802116c200a45a8800d0ee20e6c2eb840316a62d8c45c8b4b06e22564530400d80522d440078b5f00122c4c0068b590eb200845b08b57169a000457a8b4f00ae00be45a9448805300345ac800f00422d845ab8b4d16be0024589800115ea00a45a7802d955e08340478b5c8053003c45a8b5f00122c4c5ac875916ae000457a88b701ba01cca2491c11b822cbc55e8dc914fe031c6ec400d801e00845b08b57169a2d7c000800916262bd43b288b7004a2d442d991c11c722d3c459800c804b00240108b61116a03745af8001003638d45a6800115ea2d5c0048b13004a2d3a010cb57001200048f38b4d16be006c5898af51192000c5a880210eca059c5a780110b6e149c05187eb004b09840e2402180062d444648b5716be00045ac8041007a2504706400f8012000406c876b188e2d840018b511cb2005c01b81ff0d26))) (q (q (ReplayFast.packedGroup 6 0x530c341925f274a3be45a64017801a2d8400a877716be00ac00280030002002400989ff03d218245898b5b169e1d545b1830304ae230c5ae91e3003d0056002800300020024006801313fe07a430485c3169e50745b18b5b15ea229c659890b002a0c0c19583c7196e24ec5a58b5716be231400340158006001400089ff002a07f404881e9231232cc18785c3114e242c18e801725e6589200bcb4d0c1200040048003002627fc5a78b6315ea4b349808b57050205b42db848921821ad200accb30b8654bc2bd83010e39004e001801313fe2d3a009c00d16c201645ab88bd16aa183c37d80030aae00145ad80091626000457a80110eaa16dc0078777124622a43d8830f16a6485c3bd80c7087a24d452b8a5b147e28ac2fa8f7d21b2033c03a8755002210f42db893514b628ac23d8f7d14be266c54e8a5715ae1bbc71880e10522077c3c584ad1d7e025c35880c0801f0024589800516b61d545b0805916ae22f45aa860f0006000457a8b5f005619fc2938303117603745b8400d80060004004801b001e22cc006400f9192026406c827c801b03645af800516b62d8c3fa941d00122c4c3a988c901322d5c001800115ea2d3c00885b70a4e003400781e9110a0a5c5a9400f919202645ab800115ea2d3c2db80d916be2d8c4898003000a2d6c00681e916a6031c70c400d919202645ab80d916be2d8c4898005283a000c5ad800115ea182431a8007850216a2001c00500122d440018b6101b2001c006807b00ca2d3a006cb51000632ea003cb51000602645b080d916be00140098b550a8e00340638007169a01140134007800a2d6c5ac8b5100062d8406c80990002004c5aa800d242e001c37391c10a8e002405f88b9165e539c5a58c9b03a500360038b5916a2000c5b080d916be0014009809923822d542a38009162600042e5800d16ba0374a24800f169a43bc59794e7152220ba007c009162600145ad8b5100062d8406c8b5f0ea6000457a809916ae16cc00991c116aa151c48f8f0702da0af47558a97004e22e455e865b169629fc5b9834b06923cdc35d400d96a2000c1d8400796b22d440018b6101b22d7c0028013013247045ab8b550a8e2d6c0048b1300022bd45a7878708720f048888b4c800b0024589800115ea00145a6800f169e005c5af80070eca2d640068b51000602640168b56801b001c3b2800f169e0024589801716be1d740028045169a00540008af501722d5c0108057005e2d82003c017001e0054006803b003a008c0148b510b8600945ab8685000e262491d82470cd6052c6c7926124a215542ba8a0e804b00540148b510b86003c5a780091626005c5af875d000a01145a6800115ea1a7c0b4805700420094506944916c24c5c461840306e100a600b8b5f00122c4c0008af5001e2d3c0088005008a2d3400a8581001a04c400185b516c2026445c8b57169600a44cb8a0b14fa024c4588fbf13160d246494029801e2d3c00b8b5f000602645ab852700022bd42da8005169a002458982bd0eba004470f8cc51456272c6d2920508fa1c0c5ac4023802e2d7c0078b4f000a2d3400a80091626000457a8cb3115222b45a885a30b92000c5ab8b61124222e45b18371041a4c5c5ac89cb1415007600b8b5f00122c4c0008af5001e2d3c008800523ce2d3400a8b2f065632cc4568b510b4617240368b570a5a12ec4cb89cb16b1005e0028045002a002400080d90ed62d84001827901a62d42007c005008a005400480010ee2376c195800f01b209e45b0400f800200140048771002a376c6e4832a800b005400080050ee24c947464005801a005400b8b5700122c4c0008af5169e00442db8005121624c4493893b16c22d8c5af80030eba149c5a885c300522cbc007847d08f60ff4219857b19fe045c2ce400f944e28ac0788046800b005400780d90ed62d843d88004801f005400680390076003c5ac8765241a1ec46578e5f16a2000c5b088b5116620ca007c015001a005c5ab8b5f001e2d3c0048b1300022bd400e802916a2000c55785f8803b003400a801716ae2d3c0048b1300022bd459784bb16a21a8c5af85270eba16dc01f8f4700be2d2c53f88c5117e2d5492b8b62802f32e42e4893d056a1dac6174015801a00ec0048b130002005404c80591192000c5a88e590ba62d7c015803102f23bbc49e82b5196e4b9c59786a3060603343a4815502b601c45ac87b90366270c1a2901b04d20d0a00ac0090002031c00a8017106e007445e877b00462d340108b611242009c5a88e0d004a062a013cb5516ae0024589800115ea47046ec8a79150622e451f895b169617dc98b83311161008e00e88bd0ef62d5400b801500022bd45a98b570b5a031c0048b1311762d740138b51000647045b088b9169600cc4328b2f0d46539ca728a491e8228440d781a70bea17dc01184ad01d100ce5ab80c700022bd45a985ad002a005c00e8027124e2d3c9e2806b16b1009e41b8927039222ec45e8b5500122c4c7068b4f0eba22cc5b0860f004d007600b8837002a0024000801d16c2012c01e8765004a4444019803e80973a9441b80c7001200045a88d3700960ebc45b8b552382013487780a50bc501365b1807f001200047da80af29cd012e5ab804991722d345b18009162600040248af4807b00745b08ea516c6005c00a80c716ae) (ReplayFast.packedGroup 5 0x17d42fb8d9f1efa12c40288f54802700345b0800700162d8c02c8b57117a2d540028b5b16b2000c0048b13002a180459781b30586004a00ac00b16c601645ab800d16c2001c0048b1316b2000c02280350082004e00c8b5e801b3094005c0070006002c5b0809901b22d7c00685c30bae010a006c00b01322d5c5b080d916be244c0028f2111da001c004800d21de22e428194b2801b00140058b6101b22d7c04c8b5711da003414089131e420122006d00b0017001c001800516b623248c080371182002c0028b5b000e23248c0893922da2d3c0008af50006004c006860903d22d4c2d78009162601147908b59169a08943178b550ef6186430d8d2b07523062009c00b000a2d6c00388c9230224e48b68b4f00061a7c01b8b59028a3c840048b130e9e00041538b2f11822d540098b530ef60a0a009c3ad03d10036005800516b6001c4649181127245b45a780030ba622ac187803716b2223479088ed00122c4c3a786e700022bd45a680450c5e230c5a583712512516c1b78cc71ee6202456d8ae102722a3c4ad8da11969002e0038003000a2d6c4649181006e2d644468f2100122c4c0008af516ae243c0058b4f1d6a2d348f3862f044a02a4114943880172d5c0038003000a2d6c4649181006e2d644468f2100122c4c0008af508be002c5a981e9075a18245a691e702f602a2005c5b70022243c446874f0dce10f46b38b6b18ae38dc4058a8b14ee264451290a91b3e436402783fd15d2428467d89711b5644fc0a086091d5e02ea003c003000a2d6c0048b1300022bd40068b6100262d8c4ff8b4f0eaa001c5a9843d0b5e002c5ab80c718fe2d7c62b8a2521b20ff477e8b5d0ffe1bbc5b5400b802e00545978001000a000c006801313fe2d3c57a800716a616bc5b18b6116b60904005807905722d7a00bc01316c600345b08003121e00ac5ab824116bd00560098b63001a2d840018015008a243c1538b56802b000400480050006004c4ff8b4f15ea001c5a985af16b610f4589875500222d8c00a8b5f0eee09046398b57018e2d348f3816d18ae29dc4c88a250d6a14b40a890d8802b00040028003001a004c4ff8b4f15ea001c5a985af16c62d845ad88371dce31fc5aa8b570ba631dc462923b048e068c9304007800a004ca0e8b63001a2d845ad80091626000400a877716be00ac3fa801b1186001c5a691e72cbe0dbc1b882bd237d001e001800500361b0c00a8017001a2d843bb8b5f0056000400989ff03d218245a7941d16c62d6c57a831d054e08245ab9301000d006e00b801316c600145ad80150eee2d7c3fa800d16c200ac0048b13000627fc5a7875516ba)) (q (ReplayFast.packedGroup 1 0x22f402c8b5516ae00345b085050c1e004c2d185c30bae2d4c90b80c70ef62d3c21e89351a0200440078dcb14ae296c0ef8037151a28fc51587891b42) (ReplayFast.packedGroup 0 0x22bd40048b13000a2d6c001800716b21b9c3a7800b16c6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1672699 : (runProg 6 (evenMask 217) (s1672699,get4 s1672699 0) p1672699).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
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
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1375 := (m.sepC 27 (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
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
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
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
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h60 h91 h122 h123 h125
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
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
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3909 u27 27) u91 91)
  have u66 := (R (R Z3910 u27 27) u91 91)
  have u3 := (R (R Z3949 u27 27) u91 91)
  have u67 := (R (R Z3950 u27 27) u91 91)
  have u8 := (R (R Z3985 u27 27) u91 91)
  have u72 := (R (R Z3986 u27 27) u91 91)
  have u124 := (R (R (R Z4074 u27 27) u60 60) u91 91)
  have good : Claims4 f s1672699 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z2818,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z965,Z3610,Z965,Z965⟩,Z1696,(R u125 Z2310 125)⟩,⟨⟨Z459,(R u57 Z2921 57),Z459,Z459⟩,⟨(R u7 Z1113 7),Z3763,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1827,Z2413⟩,⟨⟨(R Z627 u69 69),(R u125 Z3240 125),(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1309,Z4023,Z1309,Z1309⟩,Z1979,Z2559⟩,⟨⟨Z784,Z3415,Z784,Z784⟩,⟨Z1528,Z4092,Z1528,Z1528⟩,Z2170,(R u124 Z2690 124)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2843,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z992,Z3645,Z992,Z992⟩,Z1730,Z2342⟩,⟨⟨Z504,(R u124 Z3096 124),Z504,Z504⟩,⟨(R u71 Z1152 71),Z3793,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1855,Z2436⟩,⟨⟨(R u70 Z667 70),(R u124 Z3291 124),(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R u124 Z1416 124),Z4040,(R u124 Z1416 124),(R u124 Z1416 124)⟩,Z2022,(R Z2593 u122 122)⟩,⟨⟨(R u65 Z830 65),Z3445,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1569,Z4109,Z1569,Z1569⟩,(R (R Z2222 u105 105) u123 123),(R u125 Z2728 125)⟩⟩,⟨⟨⟨Z368,Z2865,Z368,Z368⟩,⟨(R Z1027 u5 5),Z3684,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1763,Z2371⟩,⟨⟨Z552,(R u125 (R u121 Z3148 121) 125),Z552,Z552⟩,⟨(R Z1186 u8 8),Z3833,(R Z1186 u8 8),(R Z1186 u8 8)⟩,Z1905,Z2466⟩,⟨⟨(R u7 Z703 7),Z3314,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R Z1454 u61 61),Z4057,(R Z1454 u61 61),(R Z1454 u61 61)⟩,(R Z2061 u72 72),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z875,Z3501,Z875,Z875⟩,⟨Z1616,Z4127,Z1616,Z1616⟩,Z2251,Z2768⟩⟩,⟨⟨⟨Z425,Z2896,Z425,Z425⟩,⟨(R u6 Z1073 6),Z3725,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1800,Z2389⟩,⟨⟨Z578,(R u125 Z3193 125),Z578,Z578⟩,⟨(R u57 Z1225 57),Z3879,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u70 Z1947 70),Z2485⟩,⟨⟨Z745,Z3352,Z745,Z745⟩,⟨Z1499,(R (R Z4075 u27 27) u91 91),Z1499,Z1499⟩,Z2132,(R Z2672 u60 60)⟩,⟨⟨Z905,Z3546,Z905,Z905⟩,⟨Z1638,Z4146,Z1638,Z1638⟩,(R u124 Z2269 124),Z2797⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2823,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z973,Z3616,Z973,Z973⟩,Z1704,Z2329⟩,⟨⟨(R Z468 u66 66),(R u57 Z2928 57),(R Z468 u66 66),(R Z468 u66 66)⟩,⟨(R u7 Z1122 7),Z3769,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1831,Z2418⟩,⟨⟨(R u6 Z638 6),(R Z3262 u123 123),(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R (R Z1319 u89 89) u122 122),Z4027,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u71 Z1994 71),Z2564⟩,⟨⟨(R Z790 u72 72),Z3422,(R Z790 u72 72),(R Z790 u72 72)⟩,⟨Z1532,Z4096,Z1532,Z1532⟩,Z2191,Z2700⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2849,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1001,Z3654,Z1001,Z1001⟩,(R Z1741 u66 66),Z2348⟩,⟨⟨(R (R Z525 u67 67) u91 91),(R u124 (R (R Z3100 u122 122) u123 123) 124),(R (R Z525 u67 67) u91 91),(R (R Z525 u67 67) u91 91)⟩,⟨Z1158,Z3806,Z1158,Z1158⟩,Z1863,Z2443⟩,⟨⟨(R u70 Z676 70),Z3298,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R u124 Z1421 124),Z4044,(R u124 Z1421 124),(R u124 Z1421 124)⟩,(R Z2033 u8 8),Z2606⟩,⟨⟨Z849,Z3469,Z849,Z849⟩,⟨(R Z1583 u91 91),Z4114,(R Z1583 u91 91),(R Z1583 u91 91)⟩,Z2227,Z2755⟩⟩,⟨⟨⟨(R u1 Z377 1),Z2875,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1041,Z3707,Z1041,Z1041⟩,Z1774,Z2377⟩,⟨⟨Z556,Z3158,Z556,Z556⟩,⟨Z1194,Z3840,Z1194,Z1194⟩,(R u6 Z1918 6),Z2470⟩,⟨⟨(R u71 Z714 71),Z3320,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1483,Z4062,Z1483,Z1483⟩,(R u57 Z2072 57),Z2647⟩,⟨⟨Z882,Z3510,Z882,Z882⟩,⟨Z1620,Z4132,Z1620,Z1620⟩,(R u124 Z2255 124),Z2780⟩⟩,⟨⟨⟨Z433,Z2904,Z433,Z433⟩,⟨(R u70 Z1086 70),Z3737,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1805,Z2394⟩,⟨⟨Z590,Z3200,Z590,Z590⟩,⟨Z1269,Z3883,Z1269,Z1269⟩,Z1952,(R u57 Z2493 57)⟩,⟨⟨Z752,Z3375,Z752,Z752⟩,⟨Z1508,Z4079,Z1508,Z1508⟩,Z2141,Z2677⟩,⟨⟨Z931,Z3566,Z931,Z931⟩,⟨(R u1 Z1650 1),Z4151,(R u1 Z1650 1),(R u1 Z1650 1)⟩,Z2280,Z2804⟩⟩⟩,⟨⟨⟨⟨Z161,Z2834,Z161,Z161⟩,⟨Z977,Z3620,Z977,Z977⟩,(R Z1715 u2 2),Z2333⟩,⟨⟨Z474,(R u57 Z2953 57),Z474,Z474⟩,⟨(R u7 Z1129 7),Z3780,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1839,Z2427⟩,⟨⟨(R u6 Z647 6),Z3268,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1386,Z4032,Z1386,Z1386⟩,(R u71 Z2002 71),Z2579⟩,⟨⟨(R u1 Z798 1),Z3432,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1537,Z4101,Z1537,Z1537⟩,Z2196,Z2707⟩⟩,⟨⟨⟨(R u7 Z295 7),Z2855,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1008,Z3661,Z1008,Z1008⟩,(R Z1745 u66 66),Z2359⟩,⟨⟨Z529,(R u124 (R Z3104 u122 122) 124),Z529,Z529⟩,⟨Z1168,Z3824,Z1168,Z1168⟩,(R Z1875 u5 5),Z2455⟩,⟨⟨Z686,(R u124 Z3303 124),Z686,Z686⟩,⟨Z1431,Z4049,Z1431,Z1431⟩,Z2042,Z2616⟩,⟨⟨Z858,Z3481,Z858,Z858⟩,⟨Z1589,Z4118,Z1589,Z1589⟩,Z2234,Z2759⟩⟩,⟨⟨⟨(R u1 Z385 1),Z2883,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R Z1055 u69 69),Z3713,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1780,Z2381⟩,⟨⟨Z566,(R Z3180 u61 61),Z566,Z566⟩,⟨Z1204,Z3866,Z1204,Z1204⟩,(R u6 Z1924 6),Z2474⟩,⟨⟨(R u71 Z723 71),Z3328,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1487,(R (R Z4066 u27 27) u91 91),Z1487,Z1487⟩,(R u57 Z2080 57),Z2653⟩,⟨⟨(R Z892 u66 66),Z3517,(R Z892 u66 66),(R Z892 u66 66)⟩,⟨Z1628,Z4136,Z1628,Z1628⟩,Z2260,Z2785⟩⟩,⟨⟨⟨(R Z442 u2 2),Z2909,(R Z442 u2 2),(R Z442 u2 2)⟩,⟨(R u70 Z1095 70),Z3754,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1817,Z2399⟩,⟨⟨(R Z602 u5 5),Z3231,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1290,Z4015,Z1290,Z1290⟩,(R u7 Z1967 7),(R u57 Z2502 57)⟩,⟨⟨(R Z761 u8 8),Z3382,(R Z761 u8 8),(R Z761 u8 8)⟩,⟨Z1513,Z4083,Z1513,Z1513⟩,Z2156,(R u124 Z2681 124)⟩,⟨⟨(R (R Z950 u67 67) u91 91),Z3589,(R (R Z950 u67 67) u91 91),(R (R Z950 u67 67) u91 91)⟩,⟨(R u1 Z1659 1),Z4156,(R u1 Z1659 1),(R u1 Z1659 1)⟩,Z2291,Z2809⟩⟩⟩,⟨⟨⟨⟨Z187,Z2838,Z187,Z187⟩,⟨Z985,Z3635,Z985,Z985⟩,Z1722,Z2337⟩,⟨⟨Z487,(R u57 Z3010 57),Z487,Z487⟩,⟨(R u71 Z1144 71),Z3786,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1849,Z2432⟩,⟨⟨(R u6 Z653 6),Z3278,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1412,Z4036,Z1412,Z1412⟩,Z2011,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u1 Z811 1),Z3437,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1549,Z4105,Z1549,Z1549⟩,(R (R Z2217 u105 105) u123 123),(R Z2721 u61 61)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z2860,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1015,Z3668,Z1015,Z1015⟩,Z1751,Z2366⟩,⟨⟨Z548,(R u125 (R u121 Z3138 121) 125),Z548,Z548⟩,⟨Z1176,Z3829,Z1176,Z1176⟩,Z1889,Z2460⟩,⟨⟨(R u7 Z695 7),(R u124 Z3307 124),(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1440,Z4053,Z1440,Z1440⟩,Z2051,Z2627⟩,⟨⟨(R Z868 u2 2),Z3491,(R Z868 u2 2),(R Z868 u2 2)⟩,⟨Z1611,Z4123,Z1611,Z1611⟩,(R Z2244 u60 60),Z2764⟩⟩,⟨⟨⟨(R u65 Z405 65),Z2888,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1063 6),Z3719,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1794 u67 67),Z2385⟩,⟨⟨Z570,Z3184,Z570,Z570⟩,⟨(R Z1213 u72 72),Z3875,(R Z1213 u72 72),(R Z1213 u72 72)⟩,(R u70 Z1938 70),Z2479⟩,⟨⟨(R u71 Z730 71),Z3337,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1492,(R (R Z4070 u27 27) u91 91),Z1492,Z1492⟩,Z2118,Z2660⟩,⟨⟨(R Z897 u66 66),Z3524,(R Z897 u66 66),(R Z897 u66 66)⟩,⟨Z1634,Z4141,Z1634,Z1634⟩,(R u124 Z2265 124),Z2792⟩⟩,⟨⟨⟨Z451,(R u57 Z2916 57),Z451,Z451⟩,⟨(R u70 Z1102 70),Z3759,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1823,Z2409⟩,⟨⟨Z612,(R Z3235 u61 61),Z612,Z612⟩,⟨Z1294,Z4019,Z1294,Z1294⟩,(R u7 Z1974 7),Z2511⟩,⟨⟨Z775,Z3388,Z775,Z775⟩,⟨Z1522,Z4088,Z1522,Z1522⟩,(R (R Z2166 u105 105) u122 122),Z2685⟩,⟨⟨Z957,Z3596,Z957,Z957⟩,⟨(R u65 Z1679 65),Z4161,(R u65 Z1679 65),(R u65 Z1679 65)⟩,(R Z2300 u61 61),Z2813⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2819,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z966,Z3613,Z966,Z966⟩,Z1698,(R u125 Z2316 125)⟩,⟨⟨Z460,(R u57 Z2922 57),Z460,Z460⟩,⟨(R u7 Z1116 7),Z3764,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1828,Z2414⟩,⟨⟨(R Z628 u69 69),(R u125 Z3241 125),(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1312,Z4024,Z1312,Z1312⟩,(R u71 Z1988 71),Z2560⟩,⟨⟨(R Z786 u72 72),Z3417,(R Z786 u72 72),(R Z786 u72 72)⟩,⟨Z1529,Z4093,Z1529,Z1529⟩,Z2171,(R u124 Z2691 124)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2844,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z994,Z3651,Z994,Z994⟩,Z1731,Z2343⟩,⟨⟨Z507,(R u124 Z3097 124),Z507,Z507⟩,⟨(R u71 Z1153 71),Z3799,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1857,Z2437⟩,⟨⟨(R u70 Z670 70),(R u124 Z3295 124),(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R u124 Z1417 124),Z4041,(R u124 Z1417 124),(R u124 Z1417 124)⟩,Z2023,Z2594⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3446,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨Z1570,Z4111,Z1570,Z1570⟩,Z2223,(R Z2749 u113 113)⟩⟩,⟨⟨⟨(R u1 Z370 1),Z2868,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1034,Z3689,Z1034,Z1034⟩,(R Z1768 u3 3),Z2372⟩,⟨⟨Z553,(R u125 (R u121 Z3149 121) 125),Z553,Z553⟩,⟨(R Z1187 u8 8),Z3835,(R Z1187 u8 8),(R Z1187 u8 8)⟩,(R u6 Z1909 6),Z2467⟩,⟨⟨(R u7 Z704 7),Z3317,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R Z1475 u89 89),Z4058,(R Z1475 u89 89),(R Z1475 u89 89)⟩,(R Z2062 u72 72),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z876,Z3505,Z876,Z876⟩,⟨Z1617,Z4128,Z1617,Z1617⟩,(R u124 Z2252 124),Z2770⟩⟩,⟨⟨⟨Z427,Z2897,Z427,Z427⟩,⟨(R u6 Z1074 6),Z3729,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1801,Z2390⟩,⟨⟨Z579,(R u125 Z3194 125),Z579,Z579⟩,⟨(R u57 Z1226 57),Z3880,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u70 Z1949 70),Z2486⟩,⟨⟨Z746,Z3353,Z746,Z746⟩,⟨Z1500,(R (R Z4076 u27 27) u91 91),Z1500,Z1500⟩,Z2138,Z2674⟩,⟨⟨(R (R Z924 u3 3) u27 27),Z3550,(R (R Z924 u3 3) u27 27),(R (R Z924 u3 3) u27 27)⟩,⟨Z1639,Z4147,Z1639,Z1639⟩,Z2271,Z2800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2824,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z974,Z3617,Z974,Z974⟩,Z1705,Z2330⟩,⟨⟨(R Z469 u66 66),(R (R u57 Z2929 57) u61 61),(R Z469 u66 66),(R Z469 u66 66)⟩,⟨(R u7 Z1124 7),Z3775,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1834,Z2419⟩,⟨⟨(R u6 Z641 6),Z3264,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R (R Z1320 u89 89) u122 122),Z4028,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u71 Z1997 71),Z2565⟩,⟨⟨(R Z791 u72 72),Z3424,(R Z791 u72 72),(R Z791 u72 72)⟩,⟨Z1533,Z4097,Z1533,Z1533⟩,Z2193,Z2703⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2850,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1002,Z3656,Z1002,Z1002⟩,(R Z1742 u66 66),Z2351⟩,⟨⟨(R (R Z526 u67 67) u91 91),(R u124 (R (R Z3101 u122 122) u123 123) 124),(R (R Z526 u67 67) u91 91),(R (R Z526 u67 67) u91 91)⟩,⟨Z1163,Z3816,Z1163,Z1163⟩,Z1866,Z2444⟩,⟨⟨(R u70 Z677 70),Z3299,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R Z1422 u91 91),Z4046,(R Z1422 u91 91),(R Z1422 u91 91)⟩,(R Z2034 u8 8),Z2607⟩,⟨⟨Z852,Z3470,Z852,Z852⟩,⟨(R Z1585 u91 91),Z4115,(R Z1585 u91 91),(R Z1585 u91 91)⟩,Z2228,Z2756⟩⟩,⟨⟨⟨(R u1 Z379 1),Z2878,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1043,Z3708,Z1043,Z1043⟩,Z1775,Z2378⟩,⟨⟨Z559,Z3172,Z559,Z559⟩,⟨Z1198,Z3841,Z1198,Z1198⟩,(R u6 Z1920 6),Z2471⟩,⟨⟨(R u71 Z717 71),Z3321,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1484,(R (R Z4063 u27 27) u91 91),Z1484,Z1484⟩,(R u57 Z2074 57),Z2648⟩,⟨⟨Z884,Z3512,Z884,Z884⟩,⟨Z1621,Z4133,Z1621,Z1621⟩,(R u124 Z2257 124),Z2782⟩⟩,⟨⟨⟨Z434,Z2906,Z434,Z434⟩,⟨(R u70 Z1089 70),Z3739,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1810,Z2395⟩,⟨⟨Z596,(R Z3210 u122 122),Z596,Z596⟩,⟨Z1274,Z3884,Z1274,Z1274⟩,Z1958,(R u57 Z2496 57)⟩,⟨⟨Z755,Z3376,Z755,Z755⟩,⟨Z1509,Z4080,Z1509,Z1509⟩,Z2142,(R u124 Z2678 124)⟩,⟨⟨Z937,Z3568,Z937,Z937⟩,⟨(R u1 Z1653 1),Z4152,(R u1 Z1653 1),(R u1 Z1653 1)⟩,Z2283,Z2806⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z2835,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨Z978,Z3623,Z978,Z978⟩,(R Z1716 u2 2),Z2334⟩,⟨⟨Z475,(R u57 Z2954 57),Z475,Z475⟩,⟨(R u7 Z1130 7),Z3782,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1840,Z2429⟩,⟨⟨(R u6 Z648 6),Z3272,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1387,(R (R Z4033 u27 27) u91 91),Z1387,Z1387⟩,(R u71 Z2003 71),Z2580⟩,⟨⟨(R u1 Z802 1),Z3433,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1538,Z4102,Z1538,Z1538⟩,Z2201,Z2710⟩⟩,⟨⟨⟨(R u7 Z296 7),Z2856,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1009,Z3663,Z1009,Z1009⟩,Z1746,Z2360⟩,⟨⟨Z538,(R u125 (R u121 Z3132 121) 125),Z538,Z538⟩,⟨Z1170,Z3826,Z1170,Z1170⟩,(R Z1876 u5 5),Z2456⟩,⟨⟨(R u7 Z688 7),Z3304,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1434,Z4050,Z1434,Z1434⟩,Z2043,Z2618⟩,⟨⟨Z860,Z3483,Z860,Z860⟩,⟨Z1595,Z4119,Z1595,Z1595⟩,Z2236,Z2760⟩⟩,⟨⟨⟨(R u1 Z386 1),Z2884,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R Z1056 u69 69),Z3715,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1784,Z2382⟩,⟨⟨Z567,(R Z3181 u61 61),Z567,Z567⟩,⟨Z1207,Z3868,Z1207,Z1207⟩,(R u6 Z1925 6),Z2475⟩,⟨⟨(R u71 Z726 71),Z3331,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1488,(R (R Z4067 u27 27) u91 91),Z1488,Z1488⟩,(R u57 Z2081 57),Z2654⟩,⟨⟨(R Z894 u66 66),Z3519,(R Z894 u66 66),(R Z894 u66 66)⟩,⟨Z1629,Z4138,Z1629,Z1629⟩,(R u124 Z2261 124),Z2786⟩⟩,⟨⟨⟨(R Z443 u2 2),Z2910,(R Z443 u2 2),(R Z443 u2 2)⟩,⟨(R u70 Z1097 70),Z3756,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1818,Z2401⟩,⟨⟨Z607,(R Z3232 u61 61),Z607,Z607⟩,⟨Z1291,Z4016,Z1291,Z1291⟩,(R u7 Z1968 7),(R u57 Z2503 57)⟩,⟨⟨(R Z763 u8 8),Z3384,(R Z763 u8 8),(R Z763 u8 8)⟩,⟨Z1518,Z4084,Z1518,Z1518⟩,Z2158,(R u124 Z2682 124)⟩,⟨⟨Z951,Z3591,Z951,Z951⟩,⟨Z1661,Z4157,Z1661,Z1661⟩,Z2294,Z2810⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z2839,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z988,Z3641,Z988,Z988⟩,Z1724,Z2339⟩,⟨⟨(R (R Z495 u3 3) u27 27),(R u57 Z3011 57),(R (R Z495 u3 3) u27 27),(R (R Z495 u3 3) u27 27)⟩,⟨(R u71 Z1146 71),Z3787,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1850,Z2433⟩,⟨⟨Z656,Z3279,Z656,Z656⟩,⟨Z1413,Z4037,Z1413,Z1413⟩,Z2016,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z814,Z3439,Z814,Z814⟩,⟨Z1550,Z4106,Z1550,Z1550⟩,(R (R Z2219 u105 105) u123 123),(R Z2722 u61 61)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z2861,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1019,Z3670,Z1019,Z1019⟩,Z1752,Z2367⟩,⟨⟨Z549,(R u125 (R u121 Z3142 121) 125),Z549,Z549⟩,⟨Z1178,Z3830,Z1178,Z1178⟩,(R Z1900 u69 69),Z2461⟩,⟨⟨(R u7 Z697 7),(R u124 Z3308 124),(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R Z1450 u61 61),Z4054,(R Z1450 u61 61),(R Z1450 u61 61)⟩,Z2054,Z2630⟩,⟨⟨(R Z870 u2 2),Z3495,(R Z870 u2 2),(R Z870 u2 2)⟩,⟨Z1612,Z4124,Z1612,Z1612⟩,(R Z2247 u60 60),Z2765⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z2891,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u6 Z1067 6),Z3721,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R Z1795 u67 67),Z2386⟩,⟨⟨Z574,(R u125 Z3186 125),Z574,Z574⟩,⟨(R Z1214 u72 72),Z3876,(R Z1214 u72 72),(R Z1214 u72 72)⟩,(R u70 Z1941 70),Z2482⟩,⟨⟨(R u71 Z732 71),Z3339,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1494,(R (R Z4071 u27 27) u91 91),Z1494,Z1494⟩,Z2121,Z2663⟩,⟨⟨Z898,Z3531,Z898,Z898⟩,⟨Z1635,Z4142,Z1635,Z1635⟩,(R u124 Z2266 124),Z2793⟩⟩,⟨⟨⟨Z453,(R u57 Z2917 57),Z453,Z453⟩,⟨(R u70 Z1103 70),Z3760,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1824,Z2410⟩,⟨⟨Z613,Z3236,Z613,Z613⟩,⟨Z1295,Z4020,Z1295,Z1295⟩,(R u7 Z1976 7),Z2541⟩,⟨⟨Z777,Z3390,Z777,Z777⟩,⟨Z1523,Z4089,Z1523,Z1523⟩,(R (R Z2167 u105 105) u122 122),Z2686⟩,⟨⟨Z962,Z3602,Z962,Z962⟩,⟨(R (R Z1687 u105 105) u113 113),Z4163,(R (R Z1687 u105 105) u113 113),(R (R Z1687 u105 105) u113 113)⟩,(R Z2301 u61 61),Z2814⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z2820,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z967,Z3614,Z967,Z967⟩,Z1699,(R u125 Z2318 125)⟩,⟨⟨Z463,(R u57 Z2926 57),Z463,Z463⟩,⟨(R u7 Z1118 7),Z3765,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1829,Z2415⟩,⟨⟨Z633,Z3245,Z633,Z633⟩,⟨(R (R Z1317 u89 89) u122 122),Z4025,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u71 Z1991 71),Z2562⟩,⟨⟨(R Z787 u72 72),Z3418,(R Z787 u72 72),(R Z787 u72 72)⟩,⟨Z1530,Z4094,Z1530,Z1530⟩,Z2183,(R u124 Z2693 124)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2845,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z998,Z3652,Z998,Z998⟩,Z1733,Z2345⟩,⟨⟨Z513,(R u124 Z3098 124),Z513,Z513⟩,⟨(R u71 Z1155 71),Z3801,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1858,Z2439⟩,⟨⟨(R u70 Z673 70),(R u124 Z3296 124),(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R u124 Z1419 124),Z4042,(R u124 Z1419 124),(R u124 Z1419 124)⟩,Z2025,Z2595⟩,⟨⟨Z845,Z3456,Z845,Z845⟩,⟨(R Z1581 u91 91),Z4112,(R Z1581 u91 91),(R Z1581 u91 91)⟩,Z2224,Z2753⟩⟩,⟨⟨⟨(R u1 Z373 1),Z2869,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1035,Z3690,Z1035,Z1035⟩,(R Z1769 u3 3),Z2374⟩,⟨⟨Z554,(R u125 (R u121 Z3150 121) 125),Z554,Z554⟩,⟨Z1190,Z3837,Z1190,Z1190⟩,(R u6 Z1912 6),Z2468⟩,⟨⟨(R u7 Z706 7),Z3318,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1481,Z4059,Z1481,Z1481⟩,(R u57 Z2067 57),(R Z2645 u123 123)⟩,⟨⟨Z878,Z3508,Z878,Z878⟩,⟨Z1618,Z4130,Z1618,Z1618⟩,Z2253,Z2771⟩⟩,⟨⟨⟨Z428,Z2898,Z428,Z428⟩,⟨(R u6 Z1077 6),Z3733,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1802,Z2392⟩,⟨⟨Z580,Z3198,Z580,Z580⟩,⟨(R u57 Z1234 57),Z3881,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u70 Z1950 70),Z2487⟩,⟨⟨Z749,Z3372,Z749,Z749⟩,⟨Z1502,Z4077,Z1502,Z1502⟩,Z2139,(R u124 Z2675 124)⟩,⟨⟨Z925,Z3563,Z925,Z925⟩,⟨(R u1 Z1644 1),Z4148,(R u1 Z1644 1),(R u1 Z1644 1)⟩,Z2276,Z2801⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z2829,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z975,Z3618,Z975,Z975⟩,Z1707,Z2331⟩,⟨⟨(R Z472 u66 66),(R u57 Z2951 57),(R Z472 u66 66),(R Z472 u66 66)⟩,⟨(R u7 Z1126 7),Z3776,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1836,Z2421⟩,⟨⟨(R u6 Z642 6),Z3266,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R Z1321 u122 122),Z4030,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u71 Z1999 71),Z2566⟩,⟨⟨Z792,Z3425,Z792,Z792⟩,⟨Z1534,Z4098,Z1534,Z1534⟩,Z2194,Z2704⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2853,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1003,Z3658,Z1003,Z1003⟩,(R Z1743 u66 66),Z2356⟩,⟨⟨Z527,(R u124 (R (R Z3102 u122 122) u123 123) 124),Z527,Z527⟩,⟨Z1164,Z3817,Z1164,Z1164⟩,Z1869,Z2446⟩,⟨⟨(R u70 Z679 70),(R u124 Z3301 124),(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1428,Z4047,Z1428,Z1428⟩,(R Z2035 u8 8),Z2613⟩,⟨⟨Z854,Z3472,Z854,Z854⟩,⟨(R Z1586 u91 91),Z4116,(R Z1586 u91 91),(R Z1586 u91 91)⟩,Z2230,Z2757⟩⟩,⟨⟨⟨(R u1 Z382 1),Z2880,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R Z1051 u69 69),Z3710,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1777,Z2379⟩,⟨⟨Z561,Z3176,Z561,Z561⟩,⟨Z1200,Z3854,Z1200,Z1200⟩,(R u6 Z1921 6),Z2472⟩,⟨⟨(R u71 Z720 71),Z3323,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1485,(R (R Z4064 u27 27) u91 91),Z1485,Z1485⟩,(R u57 Z2076 57),Z2650⟩,⟨⟨Z886,Z3514,Z886,Z886⟩,⟨Z1624,Z4134,Z1624,Z1624⟩,Z2258,Z2783⟩⟩,⟨⟨⟨Z437,Z2907,Z437,Z437⟩,⟨(R u70 Z1091 70),Z3746,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1811,Z2396⟩,⟨⟨Z599,Z3211,Z599,Z599⟩,⟨Z1275,Z3885,Z1275,Z1275⟩,(R u7 Z1962 7),(R u57 Z2497 57)⟩,⟨⟨Z758,Z3378,Z758,Z758⟩,⟨Z1510,Z4081,Z1510,Z1510⟩,Z2143,Z2679⟩,⟨⟨(R (R Z945 u67 67) u91 91),Z3569,(R (R Z945 u67 67) u91 91),(R (R Z945 u67 67) u91 91)⟩,⟨(R u1 Z1655 1),Z4153,(R u1 Z1655 1),(R u1 Z1655 1)⟩,Z2285,Z2807⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z2836,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨Z979,Z3632,Z979,Z979⟩,(R Z1718 u2 2),Z2335⟩,⟨⟨Z478,(R u57 Z2955 57),Z478,Z478⟩,⟨(R u71 Z1139 71),Z3783,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1846,Z2430⟩,⟨⟨(R u6 Z650 6),Z3273,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1389,Z4034,Z1389,Z1389⟩,(R u71 Z2004 71),Z2583⟩,⟨⟨(R u1 Z804 1),Z3434,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1543,Z4103,Z1543,Z1543⟩,Z2205,Z2712⟩⟩,⟨⟨⟨(R u7 Z297 7),Z2858,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1011,Z3665,Z1011,Z1011⟩,Z1748,Z2361⟩,⟨⟨Z540,(R u125 (R u121 Z3136 121) 125),Z540,Z540⟩,⟨Z1172,Z3827,Z1172,Z1172⟩,Z1883,Z2458⟩,⟨⟨(R u7 Z691 7),Z3305,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1436,Z4051,Z1436,Z1436⟩,Z2045,Z2619⟩,⟨⟨Z863,Z3488,Z863,Z863⟩,⟨Z1609,Z4121,Z1609,Z1609⟩,Z2238,Z2761⟩⟩,⟨⟨⟨(R u65 Z396 65),Z2885,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1057,Z3716,Z1057,Z1057⟩,Z1786,Z2383⟩,⟨⟨Z568,(R Z3182 u61 61),Z568,Z568⟩,⟨(R Z1210 u72 72),Z3873,(R Z1210 u72 72),(R Z1210 u72 72)⟩,Z1926,Z2477⟩,⟨⟨(R u71 Z727 71),Z3333,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1490,(R (R Z4068 u27 27) u91 91),Z1490,Z1490⟩,(R u57 Z2083 57),Z2657⟩,⟨⟨(R Z895 u66 66),Z3521,(R Z895 u66 66),(R Z895 u66 66)⟩,⟨Z1630,Z4139,Z1630,Z1630⟩,Z2262,Z2790⟩⟩,⟨⟨⟨(R Z446 u2 2),Z2911,(R Z446 u2 2),(R Z446 u2 2)⟩,⟨(R u70 Z1099 70),Z3757,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1820,Z2404⟩,⟨⟨Z609,(R Z3233 u61 61),Z609,Z609⟩,⟨Z1292,(R (R Z4017 u27 27) u91 91),Z1292,Z1292⟩,(R u7 Z1971 7),(R u57 Z2505 57)⟩,⟨⟨Z769,Z3385,Z769,Z769⟩,⟨Z1519,Z4085,Z1519,Z1519⟩,Z2161,Z2683⟩,⟨⟨Z952,Z3593,Z952,Z952⟩,⟨(R u65 Z1670 65),Z4158,(R u65 Z1670 65),(R u65 Z1670 65)⟩,(R Z2297 u61 61),Z2811⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z2840,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨Z990,Z3642,Z990,Z990⟩,Z1725,Z2340⟩,⟨⟨(R (R Z500 u3 3) u27 27),(R u57 Z3013 57),(R (R Z500 u3 3) u27 27),(R (R Z500 u3 3) u27 27)⟩,⟨(R u71 Z1148 71),Z3789,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1851,Z2434⟩,⟨⟨(R u70 Z661 70),Z3280,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R u124 Z1414 124),Z4038,(R u124 Z1414 124),(R u124 Z1414 124)⟩,Z2017,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u65 Z821 65),Z3441,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨(R Z1555 u27 27),Z4107,(R Z1555 u27 27),(R Z1555 u27 27)⟩,(R (R Z2220 u105 105) u123 123),(R Z2725 u61 61)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z2862,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1022,Z3675,Z1022,Z1022⟩,Z1754,Z2368⟩,⟨⟨Z550,(R u125 (R u121 Z3143 121) 125),Z550,Z550⟩,⟨Z1181,Z3831,Z1181,Z1181⟩,(R Z1901 u69 69),Z2464⟩,⟨⟨(R u7 Z700 7),(R u124 Z3309 124),(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R Z1451 u61 61),Z4055,(R Z1451 u61 61),(R Z1451 u61 61)⟩,(R Z2059 u72 72),Z2639⟩,⟨⟨Z872,Z3498,Z872,Z872⟩,⟨Z1613,Z4125,Z1613,Z1613⟩,(R Z2248 u60 60),Z2766⟩⟩,⟨⟨⟨Z421,Z2893,Z421,Z421⟩,⟨(R u6 Z1069 6),Z3722,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z1798 u67 67),Z2387⟩,⟨⟨Z575,(R u125 Z3187 125),Z575,Z575⟩,⟨(R Z1215 u72 72),Z3877,(R Z1215 u72 72),(R Z1215 u72 72)⟩,(R u70 Z1944 70),Z2483⟩,⟨⟨Z735,Z3341,Z735,Z735⟩,⟨Z1496,(R (R Z4072 u27 27) u91 91),Z1496,Z1496⟩,Z2124,Z2666⟩,⟨⟨Z899,Z3534,Z899,Z899⟩,⟨Z1636,Z4143,Z1636,Z1636⟩,Z2267,Z2794⟩⟩,⟨⟨⟨Z454,(R u57 Z2918 57),Z454,Z454⟩,⟨Z1105,Z3761,Z1105,Z1105⟩,Z1825,Z2411⟩,⟨⟨Z618,(R Z3237 u61 61),Z618,Z618⟩,⟨Z1306,Z4021,Z1306,Z1306⟩,(R u7 Z1977 7),Z2547⟩,⟨⟨Z778,Z3412,Z778,Z778⟩,⟨Z1525,Z4090,Z1525,Z1525⟩,(R (R Z2168 u105 105) u122 122),(R u124 Z2687 124)⟩,⟨⟨Z963,Z3603,Z963,Z963⟩,⟨Z1693,Z4164,Z1693,Z1693⟩,(R Z2302 u61 61),Z2815⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z2821,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z969,Z3615,Z969,Z969⟩,Z1701,(R Z2324 u105 105)⟩,⟨⟨Z466,(R u57 Z2927 57),Z466,Z466⟩,⟨(R u7 Z1120 7),Z3767,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1830,Z2416⟩,⟨⟨(R u6 Z635 6),(R u125 Z3251 125),(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R (R Z1318 u89 89) u122 122),Z4026,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u71 Z1993 71),Z2563⟩,⟨⟨(R Z789 u72 72),Z3420,(R Z789 u72 72),(R Z789 u72 72)⟩,⟨Z1531,Z4095,Z1531,Z1531⟩,Z2188,Z2696⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z2847,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z1000,Z3653,Z1000,Z1000⟩,Z1736,Z2346⟩,⟨⟨(R (R Z521 u67 67) u91 91),(R u124 (R (R Z3099 u122 122) u123 123) 124),(R (R Z521 u67 67) u91 91),(R (R Z521 u67 67) u91 91)⟩,⟨(R u71 Z1156 71),Z3803,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1860,Z2440⟩,⟨⟨(R u70 Z674 70),(R u124 Z3297 124),(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R u124 Z1420 124),Z4043,(R u124 Z1420 124),(R u124 Z1420 124)⟩,Z2028,Z2600⟩,⟨⟨Z847,Z3467,Z847,Z847⟩,⟨(R Z1582 u91 91),Z4113,(R Z1582 u91 91),(R Z1582 u91 91)⟩,Z2225,Z2754⟩⟩,⟨⟨⟨(R u1 Z376 1),Z2871,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1037,Z3696,Z1037,Z1037⟩,(R Z1772 u3 3),Z2376⟩,⟨⟨Z555,(R u125 Z3155 125),Z555,Z555⟩,⟨Z1191,Z3839,Z1191,Z1191⟩,(R u6 Z1915 6),Z2469⟩,⟨⟨Z709,Z3319,Z709,Z709⟩,⟨Z1482,Z4061,Z1482,Z1482⟩,(R u57 Z2070 57),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z880,Z3509,Z880,Z880⟩,⟨Z1619,Z4131,Z1619,Z1619⟩,Z2254,Z2776⟩⟩,⟨⟨⟨Z431,Z2902,Z431,Z431⟩,⟨Z1079,Z3735,Z1079,Z1079⟩,Z1804,Z2393⟩,⟨⟨Z587,Z3199,Z587,Z587⟩,⟨(R u57 Z1235 57),Z3882,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u70 Z1951 70),(R u57 Z2490 57)⟩,⟨⟨Z751,Z3373,Z751,Z751⟩,⟨Z1507,Z4078,Z1507,Z1507⟩,Z2140,Z2676⟩,⟨⟨Z928,Z3564,Z928,Z928⟩,⟨(R u1 Z1647 1),Z4149,(R u1 Z1647 1),(R u1 Z1647 1)⟩,Z2278,Z2803⟩⟩⟩,⟨⟨⟨⟨Z141,Z2833,Z141,Z141⟩,⟨Z976,Z3619,Z976,Z976⟩,Z1710,Z2332⟩,⟨⟨(R Z473 u66 66),(R u57 Z2952 57),(R Z473 u66 66),(R Z473 u66 66)⟩,⟨(R u7 Z1127 7),Z3778,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1837,Z2425⟩,⟨⟨(R u6 Z644 6),Z3267,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1375,Z4031,Z1375,Z1375⟩,(R u71 Z2000 71),Z2567⟩,⟨⟨(R u1 Z795 1),Z3427,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1536,Z4100,Z1536,Z1536⟩,Z2195,Z2706⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z2854,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z1004,Z3660,Z1004,Z1004⟩,(R Z1744 u66 66),Z2357⟩,⟨⟨Z528,(R u124 (R Z3103 u123 123) 124),Z528,Z528⟩,⟨Z1167,Z3823,Z1167,Z1167⟩,(R Z1874 u5 5),Z2450⟩,⟨⟨Z682,(R u124 Z3302 124),Z682,Z682⟩,⟨Z1430,(R (R Z4048 u27 27) u91 91),Z1430,Z1430⟩,Z2039,Z2615⟩,⟨⟨Z856,Z3475,Z856,Z856⟩,⟨Z1587,Z4117,Z1587,Z1587⟩,Z2232,Z2758⟩⟩,⟨⟨⟨(R u1 Z383 1),Z2881,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R Z1053 u69 69),Z3712,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1778,Z2380⟩,⟨⟨Z565,(R Z3179 u61 61),Z565,Z565⟩,⟨Z1202,Z3861,Z1202,Z1202⟩,(R u6 Z1923 6),Z2473⟩,⟨⟨(R u71 Z721 71),Z3327,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1486,(R (R Z4065 u27 27) u91 91),Z1486,Z1486⟩,(R u57 Z2078 57),Z2651⟩,⟨⟨Z889,Z3515,Z889,Z889⟩,⟨Z1625,Z4135,Z1625,Z1625⟩,(R u124 Z2259 124),Z2784⟩⟩,⟨⟨⟨Z440,Z2908,Z440,Z440⟩,⟨(R u70 Z1093 70),Z3749,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1812,Z2398⟩,⟨⟨(R Z601 u5 5),Z3219,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1277,Z3886,Z1277,Z1277⟩,(R u7 Z1965 7),(R u57 Z2499 57)⟩,⟨⟨(R Z760 u8 8),Z3380,(R Z760 u8 8),(R Z760 u8 8)⟩,⟨Z1512,Z4082,Z1512,Z1512⟩,Z2154,Z2680⟩,⟨⟨(R (R Z948 u67 67) u91 91),Z3570,(R (R Z948 u67 67) u91 91),(R (R Z948 u67 67) u91 91)⟩,⟨(R u1 Z1656 1),Z4154,(R u1 Z1656 1),(R u1 Z1656 1)⟩,Z2287,Z2808⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z2837,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,⟨Z982,Z3633,Z982,Z982⟩,Z1721,Z2336⟩,⟨⟨Z481,(R u57 Z2956 57),Z481,Z481⟩,⟨(R u71 Z1142 71),Z3784,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1848,Z2431⟩,⟨⟨(R u6 Z651 6),Z3274,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1392,Z4035,Z1392,Z1392⟩,Z2005,Z2586⟩,⟨⟨(R u1 Z806 1),Z3436,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1544,Z4104,Z1544,Z1544⟩,Z2214,Z2713⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z2859,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z1013,Z3666,Z1013,Z1013⟩,Z1749,Z2362⟩,⟨⟨Z542,(R u125 (R u121 Z3137 121) 125),Z542,Z542⟩,⟨Z1174,Z3828,Z1174,Z1174⟩,Z1886,Z2459⟩,⟨⟨(R u7 Z694 7),Z3306,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1439,Z4052,Z1439,Z1439⟩,Z2048,Z2626⟩,⟨⟨(R Z866 u2 2),Z3489,(R Z866 u2 2),(R Z866 u2 2)⟩,⟨Z1610,Z4122,Z1610,Z1610⟩,Z2241,Z2762⟩⟩,⟨⟨⟨(R u65 Z399 65),Z2887,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1060 6),Z3718,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1789,Z2384⟩,⟨⟨Z569,(R Z3183 u61 61),Z569,Z569⟩,⟨(R Z1212 u72 72),Z3874,(R Z1212 u72 72),(R Z1212 u72 72)⟩,(R u70 Z1935 70),Z2478⟩,⟨⟨(R u71 Z729 71),Z3335,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1491,(R (R Z4069 u27 27) u91 91),Z1491,Z1491⟩,Z2117,Z2659⟩,⟨⟨(R Z896 u66 66),Z3522,(R Z896 u66 66),(R Z896 u66 66)⟩,⟨Z1632,Z4140,Z1632,Z1632⟩,(R u124 Z2263 124),Z2791⟩⟩,⟨⟨⟨Z450,(R u57 Z2914 57),Z450,Z450⟩,⟨(R u70 Z1100 70),Z3758,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1822,Z2408⟩,⟨⟨Z610,(R Z3234 u61 61),Z610,Z610⟩,⟨Z1293,Z4018,Z1293,Z1293⟩,(R u7 Z1973 7),(R u57 Z2506 57)⟩,⟨⟨Z772,Z3386,Z772,Z772⟩,⟨Z1520,Z4086,Z1520,Z1520⟩,(R (R Z2164 u105 105) u122 122),(R u124 Z2684 124)⟩,⟨⟨Z953,Z3595,Z953,Z953⟩,⟨(R u65 Z1673 65),Z4160,(R u65 Z1673 65),(R u65 Z1673 65)⟩,(R Z2299 u61 61),Z2812⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z2841,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨Z991,Z3644,Z991,Z991⟩,Z1727,Z2341⟩,⟨⟨Z501,(R u124 Z3095 124),Z501,Z501⟩,⟨(R u71 Z1150 71),Z3791,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1852,Z2435⟩,⟨⟨(R u70 Z664 70),Z3284,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1415,Z4039,Z1415,Z1415⟩,Z2019,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u65 Z824 65),Z3443,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1562,Z4108,Z1562,Z1562⟩,(R Z2221 u123 123),(R Z2726 u61 61)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z2863,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R Z1025 u5 5),Z3683,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1760,Z2369⟩,⟨⟨Z551,(R u125 (R u121 Z3144 121) 125),Z551,Z551⟩,⟨(R Z1184 u8 8),Z3832,(R Z1184 u8 8),(R Z1184 u8 8)⟩,(R Z1904 u69 69),Z2465⟩,⟨⟨(R u7 Z701 7),Z3310,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R Z1453 u61 61),Z4056,(R Z1453 u61 61),(R Z1453 u61 61)⟩,(R Z2060 u72 72),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z873,Z3500,Z873,Z873⟩,⟨Z1614,Z4126,Z1614,Z1614⟩,Z2250,Z2767⟩⟩,⟨⟨⟨Z424,Z2894,Z424,Z424⟩,⟨(R u6 Z1071 6),Z3724,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1799,Z2388⟩,⟨⟨Z577,(R u125 Z3188 125),Z577,Z577⟩,⟨(R u57 Z1223 57),Z3878,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u70 Z1946 70),Z2484⟩,⟨⟨Z739,Z3351,Z739,Z739⟩,⟨Z1497,(R (R Z4073 u27 27) u91 91),Z1497,Z1497⟩,Z2126,(R Z2668 u60 60)⟩,⟨⟨Z902,Z3545,Z902,Z902⟩,⟨Z1637,Z4145,Z1637,Z1637⟩,(R u124 Z2268 124),Z2796⟩⟩,⟨⟨⟨Z457,(R u57 Z2920 57),Z457,Z457⟩,⟨Z1110,Z3762,Z1110,Z1110⟩,Z1826,Z2412⟩,⟨⟨Z619,(R u125 Z3239 125),Z619,Z619⟩,⟨Z1307,Z4022,Z1307,Z1307⟩,(R u7 Z1978 7),Z2548⟩,⟨⟨Z781,Z3413,Z781,Z781⟩,⟨Z1526,Z4091,Z1526,Z1526⟩,(R Z2169 u122 122),(R u124 Z2688 124)⟩,⟨⟨Z964,Z3606,Z964,Z964⟩,⟨Z1695,Z4167,Z1695,Z1695⟩,(R u125 Z2305 125),Z2817⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1672699 ok1672699)
