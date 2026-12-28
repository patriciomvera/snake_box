import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s1825498 : Store4 := (node (node (node (node (node (lf 548883) (lf 35737953558569) (lf 108203214782563297027211302) (lf 105563317338136)) (node (lf 963857191877664914) (lf 106115691389089) (lf 9445818464107210014896) (lf 963857191877664914)) (node (lf 3422904355) (lf 14027448519) (lf 3227907) (lf 3422904355)) (node (lf 12684992677) (lf 6241820749) (lf 3375445) (lf 12684992677))) (node (node (lf 1695919) (lf 12416622761) (lf 128108608659625) (lf 126455112319016)) (node (lf 237595) (lf 6644392003) (lf 7852564565) (lf 237595)) (node (lf 125906229502117) (lf 712787) (lf 3244303) (lf 125906229502117)) (node (lf 62125695688745) (lf 53332690001951) (lf 3375457) (lf 62125695688745))) (node (node (lf 29139004497941) (lf 499741) (lf 892973) (lf 126456051843126)) (node (lf 14832607389) (lf 1468229558850871362) (lf 1711438234930479196) (lf 14832607389)) (node (lf 100617059360931) (lf 103367511432038939215151126) (lf 3408169) (lf 100617059360931)) (node (lf 3691405347) (lf 123710025179345) (lf 3359083) (lf 3691405347))) (node (node (lf 47830433718291) (lf 4228309039) (lf 132507192058063) (lf 123159530176596)) (node (lf 35736342732825) (lf 6241755205) (lf 8657969249) (lf 35736342732825)) (node (lf 128105521160359) (lf 14564384981) (lf 3522871) (lf 128105521160359)) (node (lf 93694038668630720082395158) (lf 811043) (lf 3539315) (lf 93694038668630720082395158)))) (node (node (node (lf 1597603) (lf 35737953542169) (lf 131407143297191) (lf 123155503644696)) (node (lf 13745439023113) (lf 141300197728417) (lf 974965) (lf 13745439023113)) (node (lf 29139809902627) (lf 16040845519) (lf 3449251) (lf 29139809902627)) (node (lf 3288719399) (lf 6510321741) (lf 3490133) (lf 3288719399))) (node (node (lf 3422724115) (lf 12416524441) (lf 15638241449) (lf 116560312827956)) (node (lf 2214830107) (lf 46734412128323) (lf 7986798647) (lf 2214830107)) (node (lf 56627600613411) (lf 679955) (lf 3522835) (lf 56627600613411)) (node (lf 62126769446953) (lf 123710025162911) (lf 3514795) (lf 62126769446953))) (node (node (lf 10182836931263069331474) (lf 4362575901) (lf 7584194605) (lf 117660629778496)) (node (lf 4228112411) (lf 127008023109831) (lf 1711431637323710524) (lf 4228112411)) (node (lf 819750800968704162) (lf 122610110881943) (lf 3178801) (lf 819750800968704162)) (node (lf 1482805) (lf 8302034753247350751392) (lf 3375473) (lf 1482805))) (node (node (lf 47832447049751) (lf 12953575607) (lf 16040911055) (lf 123159664394326)) (node (lf 10625612834976808796184) (lf 15906513101) (lf 2105585) (lf 10625612834976808796184)) (node (lf 1400875) (lf 15101272277) (lf 3375425) (lf 1400875)) (node (lf 93696104730988573316399126) (lf 107598678076773038304280612) (lf 3219847) (lf 93696104730988573316399126)))) (node (node (node (lf 147339658756124) (lf 101717107974313) (lf 130857387475110) (lf 98967321215016)) (node (lf 119307280507029) (lf 9445602264933595545760) (lf 974899) (lf 119307280507029)) (node (lf 55528357437477) (lf 123709085573325) (lf 3383707) (lf 55528357437477)) (node (lf 7449468967) (lf 123709890928845) (lf 3424599) (lf 7449468967))) (node (node (lf 10134659219) (lf 1414164371881738266) (lf 1630363545496207434) (lf 126455917625396)) (node (lf 6241361941) (lf 1459221259950268482) (lf 17248755897) (lf 6241361941)) (node (lf 56628540203047) (lf 120960776315076) (lf 3211543) (lf 56628540203047)) (node (lf 864788446912544936) (lf 14967038111) (lf 3424613) (lf 864788446912544936))) (node (node (lf 117110136283283) (lf 106115557138589) (lf 1957999) (lf 131954281152576)) (node (lf 14966595743) (lf 630859) (lf 2105535) (lf 14966595743)) (node (lf 26940786663461) (lf 122060287959190) (lf 3473717) (lf 26940786663461)) (node (lf 93091568007182266614972436) (lf 6913040483) (lf 3482023) (lf 93091568007182266614972436))) (node (node (lf 118207768879251) (lf 12819292319) (lf 62129856913489) (lf 125359358771296)) (node (lf 864779649745649816) (lf 1695823) (lf 17248952513) (lf 864779649745649816)) (node (lf 352291) (lf 6241804363) (lf 3522881) (lf 352291)) (node (lf 104465954168982) (lf 129757943210148) (lf 3441021) (lf 104465954168982)))) (node (node (node (lf 13691617436) (lf 12953526455) (lf 62129454243881) (lf 116559507521576)) (node (lf 7969822186296669536392) (lf 4765294659) (lf 13651122103079349665842) (lf 7969822186296669536392)) (node (lf 10773348927599370608674) (lf 5839167571) (lf 3260685) (lf 10773348927599370608674)) (node (lf 12819226791) (lf 6510338135) (lf 3359067) (lf 12819226791))) (node (node (lf 29138736029715) (lf 4094074925) (lf 925805) (lf 116560447045686)) (node (lf 12684894365) (lf 125358017388738) (lf 17181638840) (lf 12684894365)) (node (lf 127004935774371) (lf 1761367) (lf 3178789) (lf 127004935774371)) (node (lf 434227) (lf 106390194929471084095537232) (lf 3424615) (lf 434227))) (node (node (lf 810733705035423890) (lf 1564735) (lf 62129856897103) (lf 1867876)) (node (lf 8191210140627843104918) (lf 5436448843) (lf 1958079) (lf 8191210140627843104918)) (node (lf 101716168335525) (lf 53332287348821) (lf 3408183) (lf 101716168335525)) (node (lf 101167217803412) (lf 843875) (lf 3391859) (lf 101167217803412))) (node (node (lf 118208171532435) (lf 96718788228421268288241696) (lf 132507192107241) (lf 131956697071716)) (node (lf 1335331) (lf 7449731147) (lf 3162371) (lf 1335331)) (node (lf 7315365933) (lf 1810525) (lf 3342661) (lf 7315365933)) (node (lf 1515577) (lf 108203214782563847118798918) (lf 3383707) (lf 1515577))))) (node (node (node (node (lf 141841429446674) (lf 35737953558553) (lf 131407277777095) (lf 1245208)) (node (lf 963870386419851410) (lf 141300197744825) (lf 8892402629997261095088) (lf 963870386419851410)) (node (lf 11208532131) (lf 16040730831) (lf 3326211) (lf 11208532131)) (node (lf 15906218149) (lf 761941) (lf 3391829) (lf 15906218149))) (node (node (lf 13825851550) (lf 12416622745) (lf 16175145191) (lf 100067638165556)) (node (lf 253979) (lf 13356277955) (lf 7852564533) (lf 253979)) (node (lf 810742502202319010) (lf 5839151171) (lf 3260687) (lf 810742502202319010)) (node (lf 62126769446959) (lf 6376054863) (lf 3408225) (lf 62126769446959))) (node (node (lf 46731190542357) (lf 35738221977629) (lf 7584194661) (lf 131953610063926)) (node (lf 1302559) (lf 118211393151171) (lf 1711438234930479164) (lf 1302559)) (node (lf 127005338427555) (lf 103367511405016791359471638) (lf 3424553) (lf 127005338427555)) (node (lf 3691405331) (lf 141302345490641) (lf 3391851) (lf 3691405331))) (node (node (lf 47830836387863) (lf 4228309023) (lf 132507192058031) (lf 125358553464916)) (node (lf 53328528777241) (lf 7315497029) (lf 8657969217) (lf 53328528777241)) (node (lf 8560118005452542083208) (lf 119311441764505) (lf 3359035) (lf 8560118005452542083208)) (node (lf 93696104730989123407855654) (lf 1876069) (lf 3252619) (lf 93696104730989123407855654)))) (node (node (node (lf 13020446866) (lf 31339638497305) (lf 130857454854342) (lf 125354526933016)) (node (lf 18143619768329) (lf 106115288670369) (lf 958563) (lf 18143619768329)) (node (lf 55528088969251) (lf 62128917192783) (lf 3482023) (lf 55528088969251)) (node (lf 7449485359) (lf 6510321693) (lf 3539285) (lf 7449485359))) (node (node (lf 1812127763) (lf 7084382990303170461848) (lf 16175145129) (lf 117659824472116)) (node (lf 4093878299) (lf 55531042021443) (lf 7986667575) (lf 4093878299)) (node (lf 56628003282983) (lf 1744981) (lf 3178773) (lf 56628003282983)) (node (lf 11216124835161333678124) (lf 15101321423) (lf 3539297) (lf 11216124835161333678124))) (node (node (lf 10182981046451145187346) (lf 4094074925) (lf 132507057823949) (lf 123158187999296)) (node (lf 4228112407) (lf 117661570228418) (lf 14020102020550485573692) (lf 4228112407)) (node (lf 1035923583082487970) (lf 119311441649815) (lf 3375413) (lf 1035923583082487970)) (node (lf 33538661834773) (lf 9445746397716005191840) (lf 3408241) (lf 33538661834773))) (node (node (lf 10256632915856673923090) (lf 12953575599) (lf 16040911023) (lf 125358687682646)) (node (lf 123705863954585) (lf 14832738501) (lf 2105569) (lf 123705863954585)) (node (lf 368683) (lf 14564368537) (lf 3408193) (lf 368683)) (node (lf 101717107859607) (lf 130307766132933) (lf 3375485) (lf 101717107859607)))) (node (node (node (lf 1417373) (lf 101717107974297) (lf 1908841) (lf 100066832859176)) (node (lf 101715631349911) (lf 9445602264933595480224) (lf 811091) (lf 101715631349911)) (node (lf 55528894308389) (lf 132506252353743) (lf 3178765) (lf 55528894308389)) (node (lf 91277957943850287122169894) (lf 123709890928797) (lf 3473751) (lf 91277957943850287122169894))) (node (node (lf 10403094675) (lf 1548349) (lf 1630363545496207402) (lf 131953475846196)) (node (lf 10537361557) (lf 125908377182403) (lf 15638143161) (lf 10537361557)) (node (lf 10846928735012546469922) (lf 120960776315028) (lf 3277079) (lf 10846928735012546469922)) (node (lf 1080961229026328744) (lf 1008928926440472734) (lf 3457381) (lf 1080961229026328744))) (node (node (lf 117108525703317) (lf 105565801316524) (lf 7584211047) (lf 1736788)) (node (lf 12819095703) (lf 647243) (lf 17248936127) (lf 12819095703)) (node (lf 89464347826477860678582308) (lf 118761685827734) (lf 3506485) (lf 89464347826477860678582308)) (node (lf 103915996881045) (lf 827491) (lf 3506545) (lf 103915996881045))) (node (node (lf 100615985504407) (lf 864796144030826654) (lf 111225898279995991999184976) (lf 126458870415456)) (node (lf 1008894837821505688) (lf 5436465227) (lf 17248952545) (lf 1008894837821505688)) (node (lf 1417261) (lf 6376022091) (lf 3547567) (lf 1417261)) (node (lf 101167352037526) (lf 127558718357668) (lf 3473789) (lf 101167352037526)))) (node (node (node (lf 148439304618014) (lf 12416639145) (lf 62129454227497) (lf 117659019165736)) (node (lf 7969822190145161576584) (lf 5033730115) (lf 958565) (lf 7969822190145161576584)) (node (lf 99517145063587) (lf 696403) (lf 3326221) (lf 99517145063587)) (node (lf 16040452263) (lf 6510338127) (lf 3391835) (lf 16040452263))) (node (node (lf 46730922074131) (lf 4094074909) (lf 893029) (lf 117659958689846)) (node (lf 14832378013) (lf 1630279) (lf 15571026104) (lf 14832378013)) (node (lf 100617059377319) (lf 52232641372183) (lf 3162407) (lf 100617059377319)) (node (lf 3557187619) (lf 106390194929471084095537184) (lf 3457383) (lf 3557187619))) (node (node (lf 954848893111279762) (lf 4362592311) (lf 62129856897071) (lf 1884262)) (node (lf 1318945) (lf 5167996997) (lf 1827007) (lf 1318945)) (node (lf 128104447402149) (lf 48934106603545) (lf 3424567) (lf 128104447402149)) (node (lf 103366241058964) (lf 6913024067) (lf 3424627) (lf 103366241058964))) (node (node (lf 118209782145171) (lf 96718788228421268019740704) (lf 132507192074449) (lf 131956831289446)) (node (lf 2617548835) (lf 6375989319) (lf 3187075) (lf 2617548835)) (node (lf 11879686309) (lf 6510321749) (lf 3162439) (lf 11879686309)) (node (lf 35737953558581) (lf 108203214782563847118798886) (lf 92369177608216) (lf 35737953558581))))) (node (node (node (node (lf 1335443) (lf 31339772715033) (lf 131407277777063) (lf 116558433779736)) (node (lf 1253401) (lf 141300197744801) (lf 9445818464106941382832) (lf 1253401)) (node (lf 11476983971) (lf 14966972615) (lf 3350935) (lf 11476983971)) (node (lf 15906349229) (lf 6510321749) (lf 3424597) (lf 15906349229))) (node (node (lf 1543675923) (lf 12953526441) (lf 15638257833) (lf 105565196386356)) (node (lf 221203) (lf 111063963566275) (lf 7852433461) (lf 221203)) (node (lf 1026915284316102818) (lf 5839151123) (lf 3326223) (lf 1026915284316102818)) (node (lf 62125695672361) (lf 6376054815) (lf 3440993) (lf 62125695672361))) (node (node (lf 46732801155093) (lf 4362575925) (lf 62129722662989) (lf 1572928)) (node (lf 2214846491) (lf 127007486173379) (lf 1711438234930348092) (lf 2214846491)) (node (lf 127005875298467) (lf 103367511432038939215052822) (lf 3522857) (lf 127005875298467)) (node (lf 417827) (lf 141302345474209) (lf 3457387) (lf 417827))) (node (node (lf 47832447000599) (lf 106115691372719) (lf 16175194319) (lf 126458065109076)) (node (lf 53330676293661) (lf 14027432133) (lf 8657838145) (lf 53330676293661)) (node (lf 8560118009301034123400) (lf 15101272279) (lf 3522875) (lf 8560118009301034123400)) (node (lf 93696104730989123407855638) (lf 59930162520133) (lf 3449251) (lf 93696104730989123407855638)))) (node (node (node (lf 1245321) (lf 35737953443865) (lf 130857454854310) (lf 126454038577176)) (node (lf 48929945346057) (lf 7121298999747529801888) (lf 958547) (lf 48929945346057)) (node (lf 55528894275619) (lf 62128917192781) (lf 3514795) (lf 55528894275619)) (node (lf 3154468903) (lf 6241820749) (lf 3359063) (lf 3154468903))) (node (node (lf 3422773267) (lf 4228358187) (lf 1080992019110461608) (lf 123157382692916)) (node (lf 4093911069) (lf 55531042086981) (lf 17248887001) (lf 4093911069)) (node (lf 56628540153895) (lf 102762974726248130400632900) (lf 3277077) (lf 56628540153895)) (node (lf 132504104607919) (lf 15101321375) (lf 3375461) (lf 132504104607919))) (node (node (lf 117108257235091) (lf 4094074909) (lf 132507057823917) (lf 125357211287616)) (node (lf 10805829783) (lf 126457663250626) (lf 2105583) (lf 10805829783)) (node (lf 1035927981531652258) (lf 122609976533143) (lf 3391797) (lf 1035927981531652258)) (node (lf 93091568025198314593337380) (lf 9445746397716005126304) (lf 3441009) (lf 93091568025198314593337380))) (node (node (lf 10256777031044749778962) (lf 12953575583) (lf 1080995317645164718) (lf 126458199326806)) (node (lf 123708011454623) (lf 15906480325) (lf 2105537) (lf 123708011454623)) (node (lf 3154468899) (lf 15101272217) (lf 3440961) (lf 3154468899)) (node (lf 105015642742935) (lf 128108474179749) (lf 3391869) (lf 105015642742935)))) (node (node (node (lf 1679517) (lf 12416639157) (lf 62129454243941) (lf 105564391079976)) (node (lf 119307817394327) (lf 9445602264933327044768) (lf 811059) (lf 119307817394327)) (node (lf 55528894341157) (lf 123159329751244) (lf 3195149) (lf 55528894341157)) (node (lf 11879702695) (lf 123160135041180) (lf 3490135) (lf 11879702695))) (node (node (lf 84672462880915) (lf 4362575925) (lf 1941613) (lf 105565330604086)) (node (lf 12684861595) (lf 125908377247941) (lf 17181769944) (lf 12684861595)) (node (lf 10847144907794660253730) (lf 118761551593620) (lf 3178785) (lf 10847144907794660253730)) (node (lf 1080969475564880044) (lf 1843297) (lf 3359079) (lf 1080969475564880044))) (node (node (lf 117110136316053) (lf 105565801316508) (lf 7584211023) (lf 1753174)) (node (lf 14966579351) (lf 614467) (lf 17248805055) (lf 14966579351)) (node (lf 89464347826474012186542088) (lf 122060220711062) (lf 3522869) (lf 89464347826474012186542088)) (node (lf 103366442524836) (lf 6778806339) (lf 3539313) (lf 103366442524836))) (node (node (lf 118208171548823) (lf 1581121) (lf 111225898279995991999184944) (lf 131956428636256)) (node (lf 1008911880453079196) (lf 5436465223) (lf 17248952513) (lf 1008911880453079196)) (node (lf 3020251173) (lf 1558297154291384394) (lf 3178821) (lf 3020251173)) (node (lf 855785096552431766) (lf 129757741613220) (lf 3506557) (lf 855785096552431766)))) (node (node (node (lf 1433759) (lf 12416639129) (lf 132506789404901) (lf 123156577386536)) (node (lf 7969822190145161560200) (lf 5033746499) (lf 958549) (lf 7969822190145161560200)) (node (lf 125906229436579) (lf 5704933443) (lf 3162383) (lf 125906229436579)) (node (lf 16040583343) (lf 6510338079) (lf 3440987) (lf 16040583343))) (node (node (lf 46731190509587) (lf 499765) (lf 7315693645) (lf 123157516910646)) (node (lf 12684861589) (lf 56630687883331) (lf 140753059381432) (lf 12684861589)) (node (lf 127005338443943) (lf 103367511432038939215151174) (lf 3211559) (lf 127005338443943)) (node (lf 3557187603) (lf 106390194929471083827036192) (lf 3506535) (lf 3557187603))) (node (node (lf 954862087519248530) (lf 4362592303) (lf 7449927759) (lf 1966192)) (node (lf 53328528793625) (lf 6241755211) (lf 140753462083774) (lf 53328528793625)) (node (lf 101716705222823) (lf 53332287348761) (lf 3473719) (lf 101716705222823)) (node (lf 1499191) (lf 6913024035) (lf 3473779) (lf 1499191))) (node (node (lf 118209782210711) (lf 96718788228420168508112928) (lf 132507192074417) (lf 118209782210711)) (node (lf 2885984291) (lf 7449731143) (lf 3195139) (lf 2885984291)) (node (lf 12685025453) (lf 794717) (lf 3342663) (lf 12685025453)) (node (lf 31339772813353) (lf 108203214755541699262988326) (lf 98966247473176) (lf 31339772813353))))) (node (node (node (node (lf 1597587) (lf 35737953542185) (lf 128108608413863) (lf 117657945423896)) (node (lf 18143619768341) (lf 106115557171361) (lf 9445818463007429755056) (lf 18143619768341)) (node (lf 1351717) (lf 16040714439) (lf 3416479) (lf 1351717)) (node (lf 8707709976289488486564) (lf 53332555767837) (lf 3473749) (lf 8707709976289488486564))) (node (node (lf 1812111379) (lf 12953526425) (lf 16175145189) (lf 1474612)) (node (lf 87421711769747) (lf 1613893) (lf 7986798679) (lf 87421711769747)) (node (lf 1368103) (lf 680003) (lf 3490067) (lf 1368103)) (node (lf 62126769446957) (lf 15101321431) (lf 3490145) (lf 62126769446957))) (node (node (lf 46732801187861) (lf 4362575917) (lf 7584194637) (lf 116561118134336)) (node (lf 2214846487) (lf 127008023044291) (lf 1711438234393477180) (lf 2214846487)) (node (lf 127005875364007) (lf 122610110881991) (lf 3457327) (lf 127005875364007)) (node (lf 417811) (lf 9445746397716005191888) (lf 3285391) (lf 417811))) (node (node (lf 47832446984211) (lf 106115691372703) (lf 16175194287) (lf 131955623329876)) (node (lf 53330676293657) (lf 14832771277) (lf 70926084087873) (lf 53330676293657)) (node (lf 8560118009301034107016) (lf 14564384921) (lf 3350935) (lf 8560118009301034107016)) (node (lf 93696104703966975552176150) (lf 107598678076773038304280644) (lf 3187075) (lf 93696104703966975552176150)))) (node (node (node (lf 1376393) (lf 106115288719541) (lf 127558852591782) (lf 131951596797976)) (node (lf 101715094462613) (lf 9445602264933595545776) (lf 958515) (lf 101715094462613)) (node (lf 29140078370853) (lf 1513262256791076940) (lf 3547567) (lf 29140078370853)) (node (lf 4228243495) (lf 6241820701) (lf 3408215) (lf 4228243495))) (node (node (lf 82814444134824463330082835) (lf 1414164371881738282) (lf 7449894987) (lf 125356405981236)) (node (lf 4093878293) (lf 1459212463857246274) (lf 17248886969) (lf 4093878293)) (node (lf 56628540137507) (lf 102762974726248130400632852) (lf 3162391) (lf 56628540137507)) (node (lf 132504104607913) (lf 14967038159) (lf 3391845) (lf 132504104607913))) (node (node (lf 99516339626131) (lf 106115557138605) (lf 131957301805228) (lf 126456722931776)) (node (lf 12819112095) (lf 1663051) (lf 2105567) (lf 12819112095)) (node (lf 1384489) (lf 122060287959238) (lf 3424565) (lf 1384489)) (node (lf 93091568025198314593337364) (lf 9445746397715736690848) (lf 3457393) (lf 93091568025198314593337364))) (node (node (lf 100615582834835) (lf 12819292335) (lf 1974385) (lf 131955757547606)) (node (lf 123708011454621) (lf 15906611405) (lf 17248952545) (lf 123708011454621)) (node (lf 385067) (lf 1008925627905638552) (lf 3473729) (lf 385067)) (node (lf 104465954168998) (lf 129757943210180) (lf 3416479) (lf 104465954168998)))) (node (node (node (lf 1679533) (lf 106115288719529) (lf 57731273498665) (lf 1376296)) (node (lf 119307280507017) (lf 1597507) (lf 679987) (lf 119307280507017)) (node (lf 10773348923201055662114) (lf 131955422773452) (lf 3244301) (lf 10773348923201055662114)) (node (lf 16040468655) (lf 1826911) (lf 3539287) (lf 16040468655))) (node (node (lf 1220629) (lf 532541) (lf 7584194661) (lf 1490998)) (node (lf 10805813397) (lf 116561924366530) (lf 17181769912) (lf 10805813397)) (node (lf 100616656707747) (lf 120960574849172) (lf 3277089) (lf 100616656707747)) (node (lf 3691421747) (lf 53332690018385) (lf 3408231) (lf 3691421747))) (node (node (lf 117110136348821) (lf 105565801250972) (lf 7584210991) (lf 1835104)) (node (lf 14966841503) (lf 1679437) (lf 1958111) (lf 14966841503)) (node (lf 89464347826477860678582280) (lf 1777753) (lf 3359031) (lf 89464347826477860678582280)) (node (lf 103366442524820) (lf 6778806307) (lf 3359091) (lf 103366442524820))) (node (node (lf 118209782161559) (lf 96718788228421268288241712) (lf 111225898279994892218925104) (lf 126459138850916)) (node (lf 1008911880453062808) (lf 5302214727) (lf 17248821441) (lf 1008911880453062808)) (node (lf 7315267629) (lf 1558297154291384346) (lf 3195205) (lf 7315267629)) (node (lf 104465886920854) (lf 1892455) (lf 3539325) (lf 104465886920854)))) (node (node (node (lf 1695903) (lf 12953526453) (lf 15638257893) (lf 125355600674856)) (node (lf 1946378259) (lf 6644359235) (lf 958517) (lf 1946378259)) (node (lf 125906229469349) (lf 5704933395) (lf 3211535) (lf 125906229469349)) (node (lf 35737416622121) (lf 53332690001999) (lf 3490139) (lf 35737416622121))) (node (node (lf 46732801122323) (lf 499757) (lf 893005) (lf 125356540198966)) (node (lf 14832345237) (lf 56630687948871) (lf 8657936477) (lf 14832345237)) (node (lf 127005875314855) (lf 103366625961301253300994070) (lf 3375401) (lf 127005875314855)) (node (lf 450611) (lf 123710025212065) (lf 3539303) (lf 450611))) (node (node (lf 1237015) (lf 35738356211743) (lf 16175194343) (lf 117661971955796)) (node (lf 53330676293663) (lf 5436448837) (lf 2105473) (lf 53330676293663)) (node (lf 128104984289447) (lf 53332287332377) (lf 3506487) (lf 128104984289447)) (node (lf 30239992635415) (lf 811075) (lf 3506547) (lf 30239992635415))) (node (node (lf 819742003801809042) (lf 106115691421857) (lf 9445818464107210014928) (lf 819742003801809042)) (node (lf 3422871587) (lf 7449862223) (lf 3219847) (lf 3422871587)) (node (lf 15906250925) (lf 6510321693) (lf 3178833) (lf 15906250925)) (node (lf 31339772813337) (lf 108203214782563847118569510) (lf 100065759117336) (lf 31339772813337))))))
set_option maxRecDepth 524288 in
private def p1825498 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xac42ba857b09f20f7416047a5844e12e23d0c21903e10f561eb83d507a215c401f87a08a6f140c29b47a385ee1e8616080030af9176e11a85da8f3f06fc0f1479d866a0a8c1a9479b84b608dc13b4799861a0c2c28a4797828610423cac45308611e4e1e9843b07cd1cae1e983e68df310e421d86788d0f035404045f98bf2184c10185fa8bf3083410085fe8bdf0df433845e7866a02fc19845e580f607c22efc0050bbd178e0fc8223042a183c32180e70df1178608986a48bbf01442eec1d903ae060409245db8372081c08981cc8bb3096c10082768ba312a42e845d781ce083413e45d1837e096c100812d03c6155c13b45c782221a8a2d4c4170e55159e27186868023159c00840038ace000a281c5c70a0514062f185008a77179c29d452f8bce14ba294c5e50a51166e2f785d88b3317bc2cd45278bf2149a2b9c5f90b3100be2b9802e8acb15cc2b245198b5214622cfc5a90b3d16562d48594832717440c944998bc212622a3c5df093114a62ed84988a4f175c24c451b8bba12620c9c547032500be294802e8a33149c01740118a36004228bc5170021140e28c80108007140c00145018a02000a395c4a30e550bfe25382fe8d0f126c343471589361c523c8c4290d911d2624f87488e27128438946a5893e1a923c7c42909751e3616484108b8b120418184868b8717442e2454f8bca153a28ec5ef0b85006e28e801a816302c40e7478b8872130a1a2c1b7095601940ff81e70e5a0d1227ec4fd000517a601b81ce8aef17a42bb47898576102a3c3c37d09811e16254812f07ba0fea3c1c00d02cd1e0621484b68eff11d4261844d8bda172a19dc33b03cd112e226844a8af7179c2bd477d827e07ba3bdc41b0e4916360a281f68ad315a42c640ad8be216941c584c5015a0eea1dec39f077a0bd419e477989d212d23bbc1d903aa02f402d42e985d20c523bac4e50b9d1dce1008771837e096c0f1476f88561c7a3b6c4a90c6d17662ec84988ed70ec41d780228e7309ac011472b82261dac39c471189561c4439587268a3b179c28e476b8d6e07323b4c4990e560cf2299c3610665148e00d806b0a46171c2994767837207323b2c43b098111de0d484768ec710541f3476189821b8c19645858bca16123afc50907d116c62f285b08ebb13b425c475b89ea1b6a3acc4f50dad1d5e2ad81e48ac315cc2b047558b1215ba3a9c41f0819173e122849f098916262e885ce8aa716242a981ce8ea310dc1e983e88a43148400d45a78b52169a3a7c43909811a5e34b84328e8f039c393874707751d3621a83f08e97086414a4749847a13123a3c5250b411d162da85ea8e87131408985f70aaa07323a0c05501391cfe1dd84c50bda168a39ec21d01351cee0db81cc8e73128c08986a28e6f0d9c378473586be1cce07383ba8e6301140e8472f825a0fea283c12d09320fec28385d88ab717942ad45b98bca16e2396c5950b52157a395c58f0bde1762393c4ab0e4d1ca6252870a8e4f01941a04725835211d2391c4e109811c8618c832c8e3f088425b457186320cba287c50f0ae11c760df81e48e371324284c5090b611c6610a81d48e2f0c8c27c47158876130a389c3d3087b10f415683e68e2306fc24c44fd8bd213f228ac51500351c3e03281e68e1b037c12f827a808301040e745138a260042385c31909f7011419744f989f613e2384c045039d09560b5817106ee0dd405080a505aa0b44345425384aa004c12942e585d20b941f7470788c6050c2064705842e07ba37bc2c90ded1c0e00482c708161c06207846302911bfe1b286548dfb197430b841b0cb1170623184848a23196c20b861686e713242f585110b82175c218837309311bee22f840a8df3096c13c46f788c2102a37ac45f08191bce0c080188de3088c25c46ef844612da2c8c5e50b2114962fc858c8a0b006c28285248ddb08f411845838b0617bc2d146eb85460b32374c2150975112e22580188a8b143c2a245438bca150a373c6e509891b0613486c08dcb14242a746e38a121612370c13f08191b7e0cc80228dbb0df41dd46db884612d236cc21509711b5e10f84b88a9b17bc2a645af8bde16ba2abc5570ad317e42b446d58b760fea369c2b500311b4610a81f08d9f08dc26246cd8932152c2fc85d68d971094364c225096d17b62f785ec8d8f0d8425d46c586c212e2361c21f096d141e28385b68d83083c0f846bf874e0d422aac50f0aa9143628685888d7b16242a9c5a90aa51aee2f785828d73088425d46b78a16154235ac37d09891ace10c84b68ac714442b146b1843212e2357c41f09690bfe15f833d05fe0fe2356c21f09ea12da1d1c4a706420e8c15f833c8d5709c413780228d5308540f946a789e612d2352c1b9047a07322dac5f90b691a8e1e883e88d4313ac1b684b8849f093c00c469f86c20d4234ec3f307e20bb422680188d370fcc1f882ed056d0676183819c8d330f4c21b84328d2f17ac34ac5f90b8106760ce80228d2701a403386808b7717442dd4681825e04c42d9c6810005142e28585b28d2301940f2468f825a078a28fc58d0a22160228ac51f09ff004427f85148d1b114c1fd44f989f2000a345c003002213e42f385128d1317e42ab468788861a1612284c28d07129c1fc4681803613f42f4851e8cff147c00d45098a1217c233ec07706a5) (q (ReplayFast.packedGroup 6 0xc5c1e348a98272058a453c365069d22960a3840c91470c1436f48a188d6008a44fc1bf0c4522761ac83990771226e18c8899904e130244bc6250c4617f444ac20304b61fc2449c4150cb91d8e1e8876291230df41c186608b070d7c073858309f51ce61368738911f034c0ce487f8336008a391c635100217fa249c37d0e4501ce0398022853f124c14f45078832141a0c5c41503151d462518750853f122c14f43d589160f521f2c4a107c9141e25485068fff110c3ff43e789360f9a427c4e3109d1af60dc86bc8aa712942a9451f894a147a3f8c4e50fe11e4e24d879290c3138c43f444989c6112242ec3d310c11cc62528730907f081c42e4801841220fa3d3c49f100104ae24f812a8317126c0c544fb894a13ea384c4a50e111e8e14e87a285430a843d3476589361d92423c49d108d0c7e252831e8fb312943ec45db8946176a157c29b055d22362558636911706fc4014889846600dc0eb4887800a04743bb473b83f61cea442c6ef06dd220e3bb886f000a214a043c5f1010e17d2440c4270d5921fe11b85d890fb127c11e84c2907320e42df487b89da12d22bdc4ed0af521e609b81ee8e3b096c38e4877800a040c3bb487587a20fea1c7c38f0989171e0d185c6889311240d3847490e7107c25b4871846e130a437c1d900621dda0b0c1f702c207c2433c43b07d10f9e221886707cd1d8621c849d0ec121b62dc83f890d7213413c4869870a1d3a433c50b0be613022d4c1fd0b511a462cd85590d21219602a833290c710ac10d84b690c310dc218485383e6214c0f8418589c61e6a05ec1d903aa02f40c2483b83b207541f883f3017a0bb40c2c18500311ae621286b88e530d6c39447ff89361dfe271877e8f9b0d841984327864e1f32365c4ed0d951fee0db84ab094620ea351c0e5070e0eea0f1c68b0956078c0f2812d00ca1832345c66d09521ffa2e3c1a70a290a6614c87fa85f715d4158417d82fa06d20c5c4430d4504ae12284ca82530f4440b8153025604a20bbc34305f60d020a9c6a30b8e1a2a094c1290cfe054c0bb84fe825704ac0c583fa902f0444345c10b0d1512f621584bc89ef13dc40b46e58dca1a9242fc32107320cf242ec235037216a242dc07d03ed21660ca829490af033414a485586420e641a04721870a1c82429c199029521460cd814a909f127c0d482450efd21362f6856a90970d6c3934849893a0e0c262484786360e0c197475789e61b6a087c05f0ead04260878108908b03340414843884a12ea420c2ab0a0120fe122849f008a0e140e7854f107b17c43ba470b885608aa2a9c04506b6154c38548018496200241dc3d10ed10e361c684c0907315840f346bd86361af2034c06906811af602286bc8a0f114c1ec850687cb17b426086bb0b360f94196483786ca20d627b86d69067058c0b38195036920c61b3882f845212e2416c1a902a517660d485d88d070f64341482b89561a42414c09d0132033407a45838b060eea413c5270bd5147e1ac83190e4e147c27d468388a61a0a412c223104701540eb4685893e1a12410c2bd057e16ca40fc5610931125608f83f08493126c122820702261252070c24901c209f224ac5b10a9e0fa424a81cc855f0b6c1574805900a0f9a40ec21503dd1af6252823d0706073c35e832e903713b43d2418f83ca063c0f3476789ea1d9a369c333066a0304369468d87b21a3240cc353060a1baa40bc3690d61205618d83768e9b041c3a648138bd615cc1ba48118aca17da407c50d0a8d20361e9852890170f2c1e782e706020c5a404c2a305711d4620d8750900f07e425c475182261d42402c50b0a35146618d81b9007e029428c480387b2166a400c4490985021e2c285910b4e15c404387da84f70834073827a8fff04b43cf406d8a1e16aa012c02500d91b9637287488e13082c38447fd8dca073a3fdc323067906960d2844908e91fe61be87488fef107c25d47f586320cf239ec07706ce1cf23f4c41f0fd11ed611a87b484770dfc11d453787760ee406380e9061a14da11dc0a106ed05060a081ee816306e411d80b0808306e411d80408fe716ec1ff47f1846e039c13c4087810e0eea3f7c5f50b4e0eea3f6c025064a0d023b3c4270d6508e63b3823902130424345402b864a00ac1a0431f863e00fc19742a980360aa433f47eb81ce17f2154c513055213f23f4c7af058e1a6a3f3c26500451f9629385ad07d10c761b3869483230b24011418b831606440a942a9863a0aa419647e3802215e415847e1844e08642ff42398472043c3b347df88ea11cc0d087988fbb109c25b47db86320d023ecc1b90476011c0e747d7883a0fc2222c445061a11ca3eac31d063e13e23d2c3670f491f4e326841f0c9d1f4618d865289f70d7c27d47cf872e017c34f47cd865214023e5c36109691f261b187c780ee0d42094c12b025216ca3e2c3f307de060c09147c385ca0c523e0c1a904ed1efe03b81f08f7b06a42eb47bb8c8a086431b47b98012040c34d47b78cae0d6432947b58352081c13b47b3883e196a3d8c30705951ebe20f840a85670acc15247ad884612da3d5c36b0d2b087425c45d1814a1a2a2bdc36b0f49012e02584f90a550bd60d485d080070ac40018578853f0a7c17a832f065a00fc16f857a84ab15cc34a825508651ea610e84b68f4f0f441eb87a28af7) (ReplayFast.packedGroup 6 0x120417484848ed30c8c15e876892d7191c2728660870f12940238387065d25a62728878805f12840174153882e054a4a4c00512911c5627187148f2f09bc3cb48e78832239a390c3590e41259e23588a48253105c094402f895600ba29bc3590a6d226e271889a8fff12743ff41b589ca06d248ec8d51239068e20a81a2831310540c4479788d61e5a397c4a90e5d10f624d843c849b127c12648e78952239a390c49d0e41069e27181a6913b0dec44e4039837a00e23b9c4a90ee5231e18d88c6828f051c0c8495784ea255a387c4f10e1d238618288e090f306e42528385104e1d2209bc879026e09bc0b24965874219fe06f83ba88b3116433f4963846a1cea481c9030c81258632f86470c0a24b431c495f86de12d20f2c4a903c91c5e32e84190c2d0c9619287169077047441d495d89da12d44adc4b7044e0dba4acc11f044220ea4abc947040617f24aac11d0d35254e2ab892c92a3085425b492d837e080c496494f86ca12d24a3c1fb03fe180205ac4ed096d02ce4a3865a80b70d9c25d40338066075c0ec88e5016900ce01980b300b5253620b82ec8a23144432c494b886e18ba4a4c07b10a524fe407832c923707f410585fe8a7b10e449f44c3923617c2099c4a708860f440a784c30be217cc2d885b90312062c31381b9021a14a4191832509fa14f4099868c928f129c32a4945843e1d72028c0510015099e00e82671287052c40e4941913e1772438c4e310e113fe27f84c0927f186445e8646927b19842708666927700dc0ec45df80aa088c1b585de92730db434a4937859a034c49ac00700fd24ce32b893189ca19123c2c1bf0c6d1a4e2b08918805f06fc1e883190a36126440285bb055a0aac1fc83fb0f0a0afc0988693005e19fa44dc2370e4a113426347ff870a226a0d1c1a308b61ffa497c66d08a619ba477c01f11dd02d60c080b5003124b612d882a925718bc1e8863088db007c00e846c8f2b0f643ca492991e613042628443046e1942387c46704d61372149c66505261c3a436c86d0be116a60df823d0b5121d60df859a83bf0ff40ef852684e7007c010846504e61372261c8f5098501c6038800a831316ec2c4845b10ea062423a45378a6e1f6a493c51d10b9233605b80b903ad1f563ea88cd09f124960dc852692471604394438f837218aa126c24d071d248608982ec9043018441048bd846e22f2037c06f0015152611e81b9045d06ae00d85490355247e06682e6923b186c336863b025a237a149c619025a18e2146c293095e0a3248dc55b1233185c32d86370ee61912124c2490be1243e11b864486b70d6c301470f8c721c3c30247938c6619d433786670f26190c28f860e8d2f10e434b878a8f27243c3334715848a1e2a284c7930a121c5248bc49b0cb1245633b86210c9e176c31849138cba138432b49118c9e096c32047b78f6e1952487c3850ce91dce0968772921b23d4262490b898210e4367865092130c141664907887211d2482c4390c65240e33687270c191a2e31d864904b61a2a480c65104b6190a47fc8ff0c711bb6376861e91ff096c323489f8062002a422c1b9113d177e04e85df108a02623b2c76511e5225e44b862c91fb10e4321484f88a6213a0edc49d0ca502fe05f80c103b523ee24f8626842308440ec428385020a0c1e748f9837e141a47bc21303b123d611e82370c4900d601a800a91e71b3c326468b8c761a2c30d48f1809e00d2477c02104e523b627a86b091d70a8c16548e98c66138c31248e7825a1a32472c015002e095a471c64d048a18ba46cc8d90cb923861a382ca8ddb06a432642ed89360bb204dc1b90dd9017604c809b016e017246fc3d907f5083e127820f03a92376032860291b70f4c1ec867691b3138c270864a91af235c46c860506ba198246cc35906b6182246bc6690cbe0d7c30348d591aa12ac254866c91ab18ec25386408df7108c37d48d3813a1e3c00748d184c2098c33f48cf886614742db48a9823622a20e3c1c70a0123360e38526919701e41aa4075869e0d44164807500450d8e02a83629193108420645d181421742456c84d0f691e5e0a381f7115a0d343cb48c786f613ea2f3c2710045016619a85e700b123163b5813b03e904d601182c302692306163800a915b230c456818d1182002a461c27110b523061638410854b0b3c15247e784ce1f9a45fc48508fe05fc0d84483876201f420483548897112c24148bd83521dfa3c6c145004611a43c648bb817203c2450c14703220d520dac2370fe215ac2f686b482cb05940b1817b03691dde00c82b5066104963bb805b002604920d9c17b036509de18082ca831b11a445041358ed60d5207dc0fb031a05d409a4251832a06ca127c251049d04d609a8277022d22e61b0834e8ff313943fc48b78ea21adc2f048b584de22ce0a381ee9163139c0d4827a8d9b176c25183d10d991ec620687b1081d14561688514915f0f4c38a843b0d2d219e24d849f0c5d0d8e1b18334879702e441142ed87a6219a01cc49f0072073a05ec11f092a0fcc17680bc85cf0f2c1e782e7062d223e42688708d7f07cc207888f081913fe2268472897b00c403f4393833605221c8c3650d7d027e1c88393003100f611284f5097900be27f84fd007a027c01748ad80f607da29dc007010109de29d8538834f091c0d382769157))) (q (q (ReplayFast.packedGroup 6 0x17c42c8833e8f7f06fc31d421384261efa277c4ef074e13720bcc179078d0526081814890bf129c42f47c3885202d23c7c3a7039213ac1b28997114e12d425c82e708061094115828109b91d9627584b48e67156c29483d11305199e22986668e0f19ac4b7864c8e070ae419a470186ba0c843a346f589c2126c22187868d9b10dc32c46bf88a62642191c1b90d9900a619180288d3b08844d1452d866a0bac29944638c4e0cac1da86031122231c371877485d317044cc846305d1140e0a2803088bb088c39e87bf019e26721f2c88f0f350e4e3d782e38726103a0e5c3c7079e05e605d80f081cb086c3c740af85a6117421840018bda1aec18d884909820cb40bc80af05c6144c28180110a5a15e4000804903960394014c3df0b350006000802907ca0ac2072c6bb063e1afc27c40ab81ca02ac13e469b86d602741b188650c170bac1ca44818f5e0b1c20f87e90206056409142cb814e195c16583971346088410a80a708461ab4274845f09ba0c56477819d003a005e45f896d062a005c0d842cb88461ab403c82cb09021d943bc83570bea169c1dd80e70c8912064d182230c0511864c2860a845f05bc117444b8c9a182c24088f2883b040c01843c3842a268a092c37d0cd100c62ee80310249001e4a080070d0d0b2e053819986fa195a053c42309e6254438f80a7001213cc211845f081a06640a440a7884613cc38f80a70d5a1bec13bc2cb04ee00841e140bf86420c6c32f407980f2117c20e4079817e108c03c811d0eaa1c1c00486ad0d361f2c13b82cb0787118445f40bf80f20474211883b0d3a002425880bf0d36015c199407989d201e421186ad12a21c7c25a844b058a0f0c1b487c30b82117c45f44098c0e19a439986488787108c37a807908461c7c4a8844b0dde12d4381836f029210240ccc1990b820f0c26e407988461d5403c84e912a2112c13b82cb0b8205244ca45c193321702225c701083901e6211800b0dee23c403c802310fe266405384e912d90ea611b84c6814f13cc4a7407988461bdc3aa89590d5a007403c81b111960ea405387c3089523c621186f4814f029c47843a987520d941a848cb80f210240a488cb01ae1b423cec8190dd6007c25e42a386660cd417582b9000e0a8c3ce807f01aa0d3a484c909097926ee25181ce90330d8440c869e9213007c06a86eb1171016619a80590062001c34f890906a5261603284ab06ba2152026c36b00990a1639e82850f7d0dfe090801881c70dfc07148c586be195a26ac4d511891afe0dd83e10b35171621284b688ff109435f43cb86362244197419f833e097413d430986060c241e7409d80ae088c1b583cb0139065e2438021032e1f0c23f44878b8a121a395c209048a0e0c2a947138c6a193430081bf130914f63228495917a185a223c53d0ccd10862108494883710e4389841b0e550e36223838c937318e43338619136f08dc430884d098d26d62f885b113670bb432c49b1884a1c7a4d7c25b03f607824c2c649119312ac41583d3103d113e2ca8342883b107420543ef930a19ca0c1c3ef0306113a1cfc2bf073d222e09f88c8873f0e7c3fa481781ce180a3ffc4ab0ffd0e862f686cf111618d2034c3a100d1106e155841b102e0bb24d6c3d30e2126ae10a88b48ddb19c431687510c3919e633c86710c16187c37685d70c9921b622183d110da13024d4c5b911cd269e11e863285c30b8416f83b88ed30f6c3b449a58c8a18dc2ec86168d6f176c35b875084f3039413c49a389d21eb24a9c9530ca1268609f81649313081c2fd4987848a26220c5c36b130d03d62d8818a816f03d405b80bb066501360268334933f126c33549538c1e190c33a866f112f254c44a4133893604ca3d0c8450be217dc2a7850f0f42225a417c36b105d1ff633984e50c9d1e8612281cc8efb127c3fe42b784d21e82091c69b0f8a048c00b82b68d7f04fc10d86bf0ef9049609285dc9097212c323499d919a03d24cdc4f50d650c161828309081526660cb819508190f0e1e083c30969265e16488a6833b265c36f819d0819265e207887f081526562068307081d1dfe2d883e987d21962265c6f911b6132c3af877e8d43088c350499387b210ca4c8c4190e49212e32486350c020c6618c884a931f05f40b3498d80121f124c5c36d105e10b425a49738c8a10e44b9418387e6060c1f74989836e07ec3fe498784521e3a3bfc6f90efe19e24bcc4a90cb5099627a821903e6008c0d6c1ad04ca25e2227c2ef089d1cc60ff873083e701dc10e81f30f7d2616325863d0ee61872400c63f0c162004317435f8ca60d7c3014801836e20024c1c64d0c7e1dcc30f49818446016a4bfc6470c0a080c31c497d84361e024bdc07b0015252e4a586328e2f1c5c32d41f38dbe07ca4bcc295051e02e605c80f28ffb1ff4262480f901e13ea4bbc4f508561b22243c7c3090d21062c28529065a070c0e0884092eb13a43b7477f8cee193430f84190352114c3bf4013802a004c22749738e4a185a4b8c319070a1d1a4acc01302421a723aac42912b10e2612287bc861b11d43aa827c8257111c273830d071211cc226812a81c7038c1dd4827836e209a0a6c16702c606540a6496f8c1618fc396c7270e5a24b23f7c52b0091120607387ee85d30ba4240473b84521e02025c1fb0e76073c086804a92db) (ReplayFast.packedGroup 6 0xe8c0ba82a88dc317fc31c86130d7a1c7c3114401908a06fc4ba8612867712dc149c42b0c2d01161ec84a707ee02fc0ed80450c6e04b40df85470a3616542dd85e7072e137422884b70826237a022c14f07b2129c1fb80bf03b607e4370821f108a149c2a3851b093216042ca85bb0ac2179c149839709ba114419d86230fc20114423433b894e04b419d84008dc319141ec84a703b618dc319c12d018103c63df85070c75005627584b90eca10b44c5801505ce089407843c98c6609ac137862511d20f24311468f884a1b82343c68f0e9110be1be8321117610bc44c44f789e618dc27b899b12ee23b41b081ad884613d410c81ad04d20adc0f786870296137403d847d10ad13ce31b836b0e8208743d588ed0976137c209842b001e13cc124c6590c2e19141248626901f0c841d28063068100061c180008fcb21ac26247b986c2087410a80588eb30d843ac47a186d61b6a3cbc7970ed51da60f6841089e701541b587ab013a13cc41447418876196233ec3ab09b90c0e12288488513011418141819086013200cc21510860dac3d5867d104a003c0c0809d0e82006414488e48e2b08540f786a901a614ea373c215028a07bc35480d300f501761b3805c8d4f109c35346df89d2218a043c3990706138404386f48d0b13ac4c5428f86d612ea124c2490d09085e1348217051d000635d8001108d074602f8854837b06f401f81d08d1f20442a4422f837e140427e852111a208ba33fc1db0bd61322025c4a30095128625088408837126c20d405d83e601720efc4a903bd199e4c887a0881f128c20743cb83b60f2a128c83704a11296252880e8bcf0ce437343c589460f120e6c49f0399150e272897089270cac4624447894e1da220cc49f130d0e7e20c884e871b076c24940af87b202ba194c4a90d1d084e1ac839e831b06e44d7413b893a0e32034c4ab00d1020624e886880ff127c38a4005800a01fa03dc0050101007e0ed86650cce111a005c00b07620ebc36f81f10692133c36c400b824e084c005801f00f6041c09d81f100fa008c43f88b509ba13a41098603031a0ca4448418d8cba1c5c26f81db09da242c2f885430c8a185c106882c827709c436f407b90de220c0f882711141007e08f813b10de179c0f8400b8042007c10988870cfe01ec437800b023e0b0c0a5818d0f5d1d1e1c186188cff084c0068021003e221c36083511142214c08f81d50f0225d4256898e8427084c03b826f0ed60d9c1a8437b86f619fa3a1c3990cad1cee18d86468e4b1dac1a746f389da1ac2377c7250c89108632b86030c6e19141be835d08411b9e46a863711ba0d0234dc9b90c8d198612d81b48bf317e43008615040a18d22efc6750c1e194448081b489870dbc4a243c983520f920d8c65d0cae19543018645036218da1b1c237098613221a6c60f117a17ea04cc1db0c0a191c0da866081070f2425883cc80bb01dc10e800f1292117402e404d80aa088c007809d009a020c2ef82b510461bcc0ec4083869a1cda026c09904460dac3a080cd009a0d8c041467d80aa23da2f2c2270eb91636275837d0ce90f1610083c4881f06dc08987e48727107c3d486af0e76107c1b586ef07261ee4207457986d612e21e2c245036e1d0a1a6c22306ce219434d83c50e81073637381cc83e708741b387c70cfa07cc2f2834c83e70d9c33e82c90f8e035c0f94407880e20721a6c8c1069a16321cec0d703390ca62758746802315d42bc801b09f200441ce83290475266634f8654932b01544144991928e17fc31182090c69210e1b5822910851216206815d0909263610d884293130b1c20548f3845217122e7c4270ef10c2604982e68607224447985ce82f30c2418181788e171c2c06782e692df25bc30089890bf925be4b7820b041218524b7c625041a1842385c2e7002a03c2325c4b50e1612e227dc6470c9613ec30049578c8e180435e8624928f255c4a3862492c717fc4b185fc8a2b0b4c28a468783e207bc34380050295250e4a186028183096c06046f186da1bc24adc3210ca922ae46d859a90672354191c6590c4e185c32283230cb51c1e33583210e0d1cce0dc86108bab0f4c31744878c56186c41f8648861b21142a78733122905ee311863f0c26044c25181cc8177121c0bd83f0802b0b9c00a80bb115506b600e81ac845b06a4073848b08a61afc18685cb0baa14742878433045a22c2171c2e3081510861cc81b082ff088408f842102ce05fc419495586ca1d92419c11f1065207e0048954902f096c31b474786ca12e2349c6930b7d0fee1dd88170c890eb61fd865a8363139c3a3419788521c7a0bdc19702f606c2027c04f00150eae1d583ac87271f141c98123058a23aa3d8c42712a1197e1b3865e875b0eb4011444f889e151a207c995081e1ec4475898c9027107c4ad86ae83ef033c06681f68f3f204c26040c1837e207c3cf405380a60304199409986d6088c02a809892b3192431286350a3e18024a7c4fb0c05250e46386268e6306dc39843cb8b0a1edc1e5865291e71b8c4234267842a214c00e80d3128509461b384b306c2221c20f84ad1106099c09088cd04d220741288294919b233407948bb86fa204c3c3427f84fe22ea3bbc09f0eed232e212840a911f193c320892d0c191ace27686b287130494303862b0c361dd44268388867f)) (q (ReplayFast.packedGroup 6 0x19b421d848682130c8432d86b1094e0c8a069c3ab0cfa09c401181cb062610b2041c8450922125c03f802f09d612e4358821b064501fe275802f00fe1ac425c81f90eae196404180d30c4a22dc32840d38c4e1adc32e407f8c6e01fc041c02f0eca109430b407f83ba196401784eb010601fc40380d3005e1d5c08484eb005e1d5c25c8391074e265c184878e81a700bc315875707220e9c4a580d3132e219c1e4802280ff189c2558659005e1d943ab841300fd020e32c802f09d613741d3876509721d5c20981f90c4e04242558082821322dc33740838cb201fe19086f907a6103a033c26b04da008c1d5802f06260a0c3ae404589c622b403f402f80ce01142758109136200bc12c836506d202fc0ed836d0dfe020c13481310c0a18e430c866307a606fc10281e8826313ac022802f010609ac1d5826d0046042410f8067014e1be44d886fd06d2076c1b68131006e075c0ec823304fe093c0838311079a0de44da84c88263019c1b481db06ae011427581091362211c2c285f10b0e142c041821f014e1be437e8383099208cc0ea81071365020e0228109014e13ac4d8806706ca0da41b683570106085437385dd006e19140ed8653108e16142f8819b0cb9033e24a865c810713ac1b2836906da02fc0178259008a042405389b100ce17e40ed87130df208dc32e84e3032e185c2b587c080cf011408480a7005e0da41b284eb10e6107c10a821f00ce23bc0ce839d02ee23ac067818301050426022802f06da0da41ab810904d209bc138802308d21a3c4b780c28213071c4228045005e09641b28369017e13ac09885c503c618dc084820503fe1842084c65500ca076c41581e90ab2157c2ea83d307be1aec2a686630c3e1ca402087310a320e0408441e989561a42098c36906da04c20f1c36d0c05071e022836906da13ac098887282ef0b9418b404586ca011432a40c18c06191431381b9046a08242a94045805e03041378271004613ac134825906ca0da41b68177008a0c4c23288bf0826109c25986530e82236c0ed865b0cb2185c3228383107e189c11b88830992041c3af404583b6071c2f68645046e01120e3c56b0b96191411b865d09c6071c3068621041a1f020e3c4e30c2e10e435f417785e202fc4be88db0dbe1be40e381770c8a19740ed865310e217ac32d838308a609520e3c6f90cba065e2f681db10e219120bbc6f90b6e191432d823711b602fc0ed84a70cba194c32c841509c6068c1d283830d06114c45788990a420af40b881c6818300bc12c836506d20db41ab84eb018205dc2ac863703c6065c3c889470185078e30b81bf03c60814301417782ee18da0cdc38309c61b3a0bbc65b06ca0da405f81db037e235440140c18cb20d9446a802f04b20da405f81db06da030432d83d102ee21d431b41778ab2180c31b892d037e19144158977040a185a060c65b06ca0da40ed80bf11aa0f4431b81bf0b360d5c1b2836906da02fc46a81db1126030431b81bf0bce0f4401782590ab216dc17f86530c060e940328547089e07a428682bd0d0200ec42340c187a20d9446a86370b1e0d941b480bf03b621d2022c65d09c61e2a017c6ff06ca0da405f8045005e030432d862703b6129c0dc823d0ca60f6421c83830a4e19fa060c02f06d20db41ab84eb018204c42e280c30c2e05d648d85fd040a188a098c357025d0306017836906da0d5c060812f83f2030e31386530d7a180a060c4eb096e07bc45a80c2805f1bfc06084ab06d20db41b284eb005e26c431b8951042a1b44373841f006100be017865a81830da40ed80450182163c2f68357087221c435d86530c8a0e0c423821f11121322060c4eb06ae0da41b68365017e1bfc0978637005e196c275836906ca02fc02280c103b617b421c8871037e166c1e98645043e21cc32c40c18ab20302097c81d12a20854368805f10de0d040ad8103072e00c426e887310a1030601780450dfe0d941b480bf03b60db41ab84eb0ca6196c3018439101e030431b89ab103a2544061c4050cf9030632d89b10c2e06fc032892d040a0d0c0bb8645031e087c361850510e6104c2be865905820f4c1558804805f011437f836506d202fc0ed836d06ae13ac1fb84a7018204bc2f3839709ba11441ec8439018616dc32986030c6e0e0c40788e7037e185c1b981970e3e08fc32c8413005d030e0ed80c2825f129c0ed858f01871e1440140c18dfe129c1fb804506ca0da405f836d06ae13ac40e8951042a1b44093841300be21bc0ad81030296066c26e83970682164c2dd868c80cf26c440f82e2808b1974022865b09d6117c33e84dd08460f042e040458dfe0d941b4836d06ae13ac022806703f2085410c89570c4e06e4329872b0c05019e1fb86ff094e0f64275836506d20db40228067029e02fc0608413084e030c313881d0da2107444140c387b2129c0ed89250b5a248432c40c189d612da033c6ff06da0d941b480bf06ae13ac03386df03b618642fd87470182249449140c18c2212dc441881d0da2109c20e406783f2085410c821b12ae184439986190e5617ea022c3d9094e0fdc05f81db06ae011420085270a8e126419d85810a9616542b0856503f212cc2f3839709ba119c232802301861b8430b84a703b625dc38f896112ae030412d892d0e3a04c409785fd12c6019c2a487d90706) (ReplayFast.packedGroup 6 0x1abc1ab821f08a2103409387af057609d432a87bb0c4e0e641a2404f800e02d2022c227051d010e37e8013000e02ac35980428027001c0098045002a004c0278227043e07e446280c2809f001c05a8012808b13b43e540138182001c22889890026011443987f706ca1b1c448840d0fd2040c08384df00b600340ed865d1216191405381230016013a053c88b02fe199a027c5f70a1e137c3338237017a2692022c013000e12ec003836706ca004c363804503b61be44488104808b03040098007096e1144205834b131223841b3836506ae10343638877006600d401b804f01ee137c0ed84d111221be40f880d901e2064409e80a70d35004e00980c1000e1144075804509021032022c0eb002a004c44881db008a1be4082c62701e2195c329831b129d03c646c85850be21302075c0150026236432e80151122088410a80ea8027001c3e58013099e1a7a009c0c1000e11444c4840d024e19740fc805f03d6004c44f81390c8a03be30b86370352096c0df81e10ab615b40c2401386c2030400384511312103400a88d90cba14cc19a837905d60e5415c801307e2056407540ed887226da075c645087208dc1d485f70a1e2692022c6450cba088c11480c103e6205c30b80450c4d034e1cc87008157087c05a40438cba185c32c86550d9a18dc313832107a612ac20740078182109430b80c1083e001c1e98658800f114405580150182107c21284130cba195c32c84e106fa1bd41f385f10bd616c42c285910ae61d441768627021604444a2835701a6180c021865306c2195400389850c6d010e423803b0086106a069c0150cae13b42bd87370ca6195415682ab0732174440a4007843e13b400340cf841622da003c2690d821b9c00384dc8157005446c80c1083e1be421284130cba0924060841f084a104c22b86570c2e236437c837d0c8a06a40558603041a196437a85f10be617dc2d885890a1e0bb423b88b10bae0384083811104661e6438c825f0c6d02ae0078223013a0e342f885f30bd617dc2d885850b1215cc28786530cb21f441768107022202ac49d8846815706a423b87b7076e07cc1bb863704021c340558798813b088c1b5809d1329030632e84530cb5029e18d832e8127076409086d303ad020e00a88d880ff12f449a8702805f2134430401589d600bc00a86a70972029c03f8391012603aa03fc01509d6029c01786a70cba1bc43b284290d5e01fc32d86270106185a03fc01509d6029c49c802f0d4e197437884b9044e1d9421483e30fa6189424f807e814f13ac01780150d4e1d9406980eb014e1bcc41a8275097210a420986af0182033c49740eb874e202c1a740d3814e00bc00a86f3106a09d43b28429082613ac25c86af0d4e0a0407680eb09ba1144060834f06a20c1c06940c1908a033c337866d0c3618ac48e8439047a127c2db80c101e214741b88794819f197442280ce81d713ac01780150972029c143828b01de1bcc41a884504ea07e43b284290d5e1a9c1d383bf0cba03ac3bb833107d60fb40c38169020a033e32d8627093e033a082c66d0c3618ec1ec892f0872233c47340eb8cba076c05f865301d619b4078861a81d70d6c06140cf8642185c28387ba818323541ec84390c4e127c26485f10b7214a4190891c814f13ac01780150d5e196c3228015005e1d942148617002a00bc3b2841309d61a9c32e84530352020c2718627120e1b642e689a90c6d020e21c839e80cf116c22c4015805e13ac32c806708a2005441a87650972104c1108083014e1be424d809f819e1912041c01509d600bc25c82210eca1b6441a808300ce1964216846708f60eac1e383790e82126c46a83630c89005604180670cb200bc27584d70eca042400a846708ca10ac23c847b08fa008c1e383cf01d603b41bc864b04a604c40fb814b020a040c0c3809f0182194a00ac10909d600bc25c876500ce135c342842d08da08940bc8014821313ac01784b90eca019c26b845f08d611a4202842505ce008c0fb80eb01da08aa041c4eb005e019c4aa8083074e042423584690722247c011410989d600bc033895501060e9c453830708da0052041c3a708ce119423d8023079e03341a84067805e13ac03388350d421b6404183a709ba229c0bb827306a2029c49b40d3926a0b32041c06709d600bc36c863700ce00bc41a864509d600bc03388350d42196425c822103f2020c32d80a709361d04084832101a5042630d866f0352138c1f240d3893606fc25580d307a617ec32e859b0ad62182069c25b037e2322041c1bf07a2191412d849b010617ec30d832103d1020e24d84a907a2256c319407f8c2a18d4324832111f1019e03f865b09d600bc25c81f90eca034c041807f0cb20424112842d00ce219c27786270c6e23540bd861b0e8216a20bdc3d10642149c2a585e10c2d0426313865909d600bc3b280d3010601fc084842b131605dc1d3895b0c6e0f44251864509d600bc25c81f904b619540f4860282ef1374477870a82131964275802f097207e43b280d3010601fc216822b021220cc277839104b2017c32284a3046a05dc2ac8741107e079430941778a9a22ac254817a821313ac01784b906360c8432a83a707220d3c139808f0dd60cd432940d380fe13ac32c802f0eca12e435889390436034c13784dd074e1ac410d81090263)))) (q (q (q (ReplayFast.packedGroup 6 0xf8c2a285bd0b4e16dc28e81db086604640aa808d01160c3c0c28397133106161c583ba823303f408c4183893619da0bdc49f06fa241444d862482f30d742f3411b823608420bbc61f094618420b4c4610c7d034e48b80d30eaa23ea069c49f0826034c055862681a7076c0b483691266076c0b48369093e05dc32b86270c2e19140ed836b06c20da4209848d01a6254426886d1046e017c1ab84890c06197432a88550ad21ef2069c0d308421952069c60f0cde034c321417783b6127c27486450c4e0dac1b083690826254432a86570c06034c31b41758c1a1904069c37d01a505a600a8413097607e425a84df093e05a431386e90446087c32b810f0c2e18dc322837d01d9043e26f848f0912183c32886430b1a034c33784cf04b622541a8810f0ad905a6209877882b30dfc107414982de05c4009413d8e82130209cc4f104d21372038c07106a104c60ef83428247014c02641218bda076c448874e8223223c336410b848609e201cc0390cd903de096861681230054081809111b223c43fe40918122042c0df84a907ee047446d811b020e03e43a080f70b5a142c2da86890be60fbc4c184e509360df430a85270992105c09683210e760c9c1198241047e0ff432488250a2e0aec16b804281230fdc26f8103023a046c08386a9042a1b64048807b06c2076c448890f022102461fb836b0122076c44881d7046604463a0871b01ed01ee354881d04e201ea085c63d09ca18d2084c6ab03dd041621684b681ef03dc272861d0ce2253433940f78c9e19344a6861481eb089c05840eb8e6e0854362888281c320e41fe40d5853615dc21d82b081a30e64446833c81930cf42c786570bda02f637a86588177005432b40758ed601d205bc36b0f921cf406880b6816313d43d6405587a2110c3ff4053845201544118865066a014c305403d885202f201cc3d10cd500a601485ed047a127c02080d509be005405d80290a9a16bc11e849f037207241bc80c9024a17bc1e9803901060df419086750b361bb425386cb0ce500e601480150bde02ec2a6803909ee15ec4bb81dd01b21a941be803c807300540dc849f047a153405d80d509be0de40648125016200dc0e781f9134612dc2158038816306e424f823d0a9a02ec06a84df06f20324058833701c2108c3d686fb11d60c040108485117d038600a81b9093e08f42a680bb01aa137c1bc80c9024a00a446d80390dbe2354190859a816300540dc849f047a153405d80d509be0de40648125097e00a428e81c908a2117c46d8039086210cc36f882f05ba05c40b5899111aa02c42cd83250a2503261b08533019212e201cc0290a9a127c0dc81c90072245206ac0290bda1d0443e40bb805217b411e849f002a2244020c741099100a600a81990a9a17b411e849f09921d2421a84df005221cc20f80408053153411e85ed093e132421a874909be035405d80e1005102ee00a84270176010405a40e18bda1d2400a83d901e902fe07b866e805303542f6823d093e132421a874901c20054014854d037202fc06c86a5020e0fc421380ea81ef138433440eb91fa03d4254859b06360c8449e8361087219ba05fc36b06ce02fc46a859a81ab17b43a484df047a127c26484350a9a10a43c0804183f20354352402981c217b411e849f037200a423780eb08de00542a685ed093e086427687c310e61e2c07a84e10c3a010440d83610c121c2449e4041802a19a401cc321094e200a014c0290ece1972014c0150bda03dc21384e90dbe12dc3d481f90cae15343528107093e06e407083570bda08f40e481050c2a0df44ab8601099210fc1b08041007210d432482390fae00a4253864e820b17b43fc40f78ca21fe433a40eb81061e2a070c54d0bda038425a84bb09be07e443e874d0d4903862f6849f047a038421380830f161972070c4ed096a109c07580e081eb19cc270867a81d7005448940e18a9a08f424f81b90eba07e40e78037002a17b426283790666224206cc1c902ea184c0ff85fa807b041c089803d0c39035608383f0819307e42f4403d807a10ac11281af06d61e0a060c30b07360ee2053c5ed0499023e1eb81c50a4d01ce459807303e101fe03f86f481030d742d285ab0b22143c42f880f10aa067c410407f81ea17c2031c08f1031018606a84bd0a59016e1b0875b0eb20162021c36111720d4c06a807e8027018c03085b2800f005400986550cae020402d80430cba0304009800711b20fdc31b843909560e6406c842f014e06dc06487b681b3076c24f80c99086013431340a7873212ac3c3842f117617c40e181c10b221e8c19e408180b6010c32e80070841016e009895a800f114406080130086001c34780bf0cba236432b864511221edc0ed86530caa185c22b84550ec20e6421c80810f3e17c42f585f505aa0b442d885850ae6169c2b88377113a1a8c1bd802708e2006c20d82fa800f010c00980c10cba001c22880450d1e236432b86450c06195430b845706ba039c0d4820d07320c8421c837d0776168c2d585ed0b32143c263837706ea09ec070824701921452027c4390f0d011610e828e8087001c009895d01821b2c00380c100261974021804f0cae0864228840d0f5e087c05388eb004205241f88435108a011402d86070fc217f4255839909c2127c21740a787e6040c3e2405b89da) (ReplayFast.packedGroup 6 0x25940d182130a45017600481010636195c1c280310de6020c42485eb0ae60ddc1ba85f50b4e17c42c8858510f200ae01c83590fea227401582a1053d00c6476800909d21b6447a81010cae0cac34a88d70c8a13940ae400980ba002437980310dbe13a424986d9029500d6328864d00fe193a018c0090de6020c02e831b0cae0e14195835f0c8a00c401a8627129e1b8c1814035843612ec18d8657070a127411b88490be2161419780370422046c0ad86a9103a25ec355826f05861c92018c0090de6020c02e80b7085a1ba401a400980ba02dc32b8385093a0cac00484df09d213b425880310dfa00d444181070c8a08dc26540358c4e0c6c32b8385129e01dc32e858b0886143c47186788063002425884e909da017400684ad026e137c1ab80b70636195c1c2849d065600c41378271125205942f881ed0b0a04d44a7832f0c4e00dc019c033006900c600484b109d2137c02e80b70cae0e1424e832b03e21d0409e80770be2189c2d8886f020e196432d889305d9002602e80b7001200c43598269085a0584382807d02be085c05c874a806302dc02e8741001201dc46d83570636195c1c2849d01e2020c313832f027a08544a880370be2041420982110b62041c1f4400986ae017436f8009075e0ec41a484db04ca1b440a540098dbe0d5c02e80b700121c3c13781250295002605b86df0a221d0446d835700ba195c1c2849d06560024232813902960854075810702621aa40188091027a1dfc2f8414b92de058a004c6ab0046216c03e814b06aa002416640778636195c1c2849d065607244a785850be213241c689a680bb0d9c2f28077043a0cac18e805d09aa1f1a05bc14d103602da0a6c14d02ce018432241678cae0cac1af814d02ce180c32286b30de6094431386170416030a0a6c14d02f21d54301820d0c2d05e62318656829b0cac0a688c502f1053632b849d06560854005881d04b205320bcc65709ca0cac31382890c05059e27485cf0116109c25b831d06ae07e40b1c32b018505761c2849d02ba1fac39f415d86360e142c1860280930c6c2f885eb0bea16142b985a7065e0ddc39a86a3004e01220acc29b0fc50556043862e829b06d430141418c06096c19581db040606d202dc08d00b504fe38a89408263040c0a541278d6613a400a845f0df6229400b82c504ed049618e82150da21b140a08030800b001449a8940824713a400a842308be268c37b840d05d225b40ae8016823f13a422f86db09ba0d1c37d411d823a1844312862d02f622f208ec0290b9603fa04bc42509d2086c4b3813f131a268400680970d1e134c0fa410f80f2245c16541018e86195207fc6ef0c2d03de33586f50cdd00462298795088a004415740ef912a155c3b940e38f9a047429940dd84520a3a05bc36701ca003c05b805c81af047c214822102c6059c0ca817f02fa1c640a6402181ce1cfa00ec021003a0eca069c0ff0202064a05fc497091e16d429281308143081419440938142028c0b7816b0a29010e02188fa80c308943e140438126010c0308654811713a43d840618116018427480d712a1018600a806103b60dac003835701a6123424586030cae1d0c30b865d06fa138421c82550b4217241dd80e3034a03743ef408b83b601841b58357002a034c246848b091203bc055808b0c6e180c3a18617122e1ecc3938881025a164c00386d4811703bc05581db00c20dac00a80430c0e18ec4cf861b1102107c05f866f011619b2077c1db00c20dac00a8043010318dc30186550cae225c3224061802a010c0ed848d128a02040308093122e173c0418953084203b631d86490c36049407640938eaa245a040c215010200f448b4081842a1b6426881f109be1ba44a280150086076c244800f013a245c20f8093019603e430186550cae1d0c32d86170c8a02041ae80e70db9035e213891680c30dac091404d82f2180a021c8fb00c2076c1b0804309be1b5c04140438086018406b81db06c22514003804d01de196c07b863681df034c24480ef0aba2462077c48b091216ec1d6404d81ae013402181db06c225142fc8061000e005448b80d3091e122435784cd099e1d4c34f812700be195c0aa81e70aba162408785f901de185421c86ee82ab17e432180ef0c69047648488188087013403080d703b60d84069848b091223ec3aa86b90442010c0c186c50576137c08e879d06620de44a286f9000e0fe42db85ed09360ea4326411d83b604661b082a2809b076c1b08015009a062c0298866809b076c06b804d11f5018608c89168087076c1b08353008601841a7411983b603ce1b085ce81af076c1b0891701ca003c00a80f301ae109c37488fa81e7076c05b87a5043a0a1206bc015122e046447d81db04321b1c1b082cf01ae024c02b807d01e6056415a833105de0fd408e81d312f60acc16187e7004620740ca828c8233005432b865d11f6001c48b81550106076c1b081190dd105560ed836101ca185a08cc0d30232180421c837d1135046606986450f6610e4106822c81af0d4435486d106a6035c45140cb80a2099c29d408d85d62024021408b8872122c06980070e5e16fc2b0848f040a0ca4096848903ce032c2dc85cd034a11cc23a82d905e6068400d85390afe144c17982d9025a122c069872f0b7e15842478489040a079c032805f093e)) (q (ReplayFast.packedGroup 6 0x1446a81010636195c1c2849d0656235c301801d0c4618c43158543063201944ac858f0b2e1aec2cc8561065e0cb41ba803b05360b6c01183e300c21844102812d000607040f3402382020c6c3018009003a188c315849d0656235c002892b0e210076301832b11ae002400e80d90d7900763018657118e16042928101065600241c285850be21dd44258061003a05a4335401d8c06195c46385810a4a04041958009070a0c6c00288d7120623541e881b90949005e0db844707a21fec089859b0a361264293893f057e15042c785b70a1615542c082ad00d206f41c38128800b002432b83850656005c002810111ae009c011801d00d6189c4ac84e510020a242ff83c50bf501ae276806b000a005c195895e80d7007401180170656001446b81010012195c1c2849d08461e4c32a8637111a180c28f8154803b001400b832b09860072019c05d0a51009e21280050202005c004865706560dbc35c87790f261384013806b0c4d009e32b8009065600140808425002e0dbc3bc88d706360e1403081b0800b005c18d832b0cae0e1424e8005084a009c3a0835f001a01c416386cb024603c403a832f04421ae44548037069600ca038c005004e1d0421280170cae01c422f807300ea13b43644075870a1274078894280e701c400284cd136101c64658004804f00140308425002e0034091817f0012195c3228627108a05043914005800a008e20f8026800b002400b801d00e613b419580710d86087c002846908d6100c3b5802304da0d5443780cd03660a52002c21f128a13b403a80050ed60ec41358411119a2162002c21f09da13741aa826d000901d616482c711c21ce426e4073823e09b413581910df501c632b832b06be002431b86030c4e07fc0614027803a13b419580170cae0d7c055812f10e5007600480170cae18dc0a08644802f009c19580710cba13a422f8423023e23cc4ae84dd060a007400b407180120c6c32b8385093a0cac23784e100921edc03b8073010e23cc48584cd0be2102c2c8865505760342024c4e108de0d9c40d8075009211ac25a840d1312133c0a1807080e7195c270846f00120c6c1c2849d06561edc03b8087121601cc07685f107261644266878901a1021e11380b480ef195c2708009083e1d0432a8637037e19641e987fe80e711bc003849d0e821bf429e406b86561edc18d8385093a01ac32a8637111a06dc3a0813d11761ffc2f885f505ee16142c885a707aa0172035c32b0f6e18dc32a84ab0191009e26880268093109420f8007027a1134035402780120c6c32b8385093a0cac47980270cba1384024881b102604f432a86370be212ac32c81bf1019012632b800911e6009c32e84e1000e0c6c1c2849d121617c42f985910b120122035c4e100d5012627088f309b20124035c413083e01aa024c8f3096a102c1ab836705760344076402788be108c07a83148013002426780488013002401381f30202087418d8657070a0cac43989a3000e1d0432e838d0cb201be2f583d304a901260048027043a012423486ab00e50126013821d00121274024826900de21cc23f87a91346001c3a08413013d01be268804880d71d0407f40498012009c0f98101043a0c6c32b8385093a0cac26e84df09d213b4485807303e207bc2f885eb0f6e05142c28573065a01bc1ba82a7058a0a92013c009004e1e5c0188049005a13b426e404986560024013800b08fe195c1af814a806311a423580230906230a005c9ab0ed6002c35584690059002e10a847f0da220740058502805b1aac164876906a9009e0048657070a1274195802d004e00c448582cb121900c6016808308460dbc3bc402786560024016831b0cae0e142f88585004e139404184fb07861892013c32b004e00b61b786f2804f195c1c285f50b4e0cac46b810107f500261958009005a0dbc016821d004e08cc11b864504d213b41488095056d009e004802d0caa196c042803106ae04040ee831b0cae0e1424e832b004e1384424873f0be217cc2f585850b220f2c2b9832d0fb6084c3f6837505b60a6c063806b0a4614c42bb80d503120ac2013c02d0012195432d808500620d5c080831b0cae0e1424e832b004e19641e880350b1e1fd415e80410be217ac1e585290ae6023c3f681b904761f543f740358bda0102018c0090165009e10e865d09d21f7200dc31b070a127427088490e7e17c42f585f50b0a15cc2d3832f065a0dd41bb80c105c2009c14d80c50562000c2ba801b08ae05b434b402d801200c4059802c80631bcc487402d80620024379808302020c6c32b8385093a0cac42485f10bd617d42c285910ae6169c1bb80350092149c01680770c4e08543db83cb0c8a1cfc01b873501b6234c301407787c6040432b81bb0caa0d64390829905c2000a024c03507c600c400486f3010621242fa85a70cae04041c285f10b22161402486270caa01761ac87f5053e2272024c6e907b21eca01ac0310cba236c00481010636195c1c280310de6020c42485eb0ae60ddc24e8527005a01740ee832b00ee08543db831b070a020c42485eb0ae60ddc01683750bea169c2f885850be6127439f832f065a030417080a9018a00dc14d81d9020e00d402485c70a56006c27c845704ba034a03bc8490bea169c2f88591070a127431586250c5e18c41ac87db010e) (ReplayFast.packedGroup 6 0x405d801506fa000c04e865d0cc6110c34d4003805e109420f8123122e000c322402f800202ec4c08039005e088436381db0c8e181447f897f036900e64c082150d8e002a017c981024617e401086c70c8a17e401080bb06fa18dc0418237000612242468043005e22542fd88610bc500be2b6856b0ab6166438e87cf06e9000e05d837d0bf218dc04180150bbe000c01786ce8043000400a88ff0131006600d8321003202ec1cc8039091212ac31b8215078600843fb887306ae137c26684d10f5e1b441be890b0576017c19f402180320f0c003806901760e6437e80830df20df4322834d046e008200cc019030100e605d803900a30d743014039867201e401c847f042a0f0c37385dd00a20a5c30186590dfa001c05d86450cba039c190843709ce03fc2e685cb0ba6164428e85a710aa0ef40a48698807301e405d8399067218dc38380390d3a180c003806a807301e401c406b86422614396858f0ca2147403b403981760e6419c87070c6e0c8401c806b122e26b430040398c6e0c8405d839906720214393803f0c0200e432e4079864202ec1cc807900f618dc04287270c05021605d83990b221694041837d07f501ee03c841f01760e644a884d10da2017c42a80550b1d008e0df823708720df401184c680d713940874039837e11bc2738437000e1dec2e685cb00d600e203bc32107a62174021871080eb108c09340738bba032c42940718d5201ec09f406b8086249a034c21b012e1712031c6550732189c301823506ba039c47d837d09ca1cfa010c35d0041017602e801d00b7016c32e405d803a020a02dc015003a1c5c00384390239016600e801511b2007432e86450c2e003c00a845d0c06013e0d482370bad007600e80f30035007600086530cb6013c00e8339042a009c31b401d803a013e27486c4803b1914027833900b218dc115805b06f2009c274801c80b3013c28887b9054e196447a8508809f00544994027804e00540df81dd0caa013c00386170cae1974270837d08720164276864504b608dc1d485f30bd6170c2b187951326024c118405986c21b143e588310442016c214808d00b1016e1b083330f9a018c071404f86c20a4c3bc4027802a009c1cb805b09da040409684a9037e0d8434f88b90f96201c02f82bb0826079c027855d000e1fca02dc027072e04b40a780150952077408083610d3e22e402f82bb009e001c38b869307fd013e096814f095206fc27485cf100e236c28880e0804f02ec32a8361029e0774027805b00ba13a4013864480bb10b443d864480b7173c32e80550b6e239a02ac65d09c210e4015404f8ee608dc272855905ea00ac32e85cf0e81011e0ba866c804f1e940134041809e1d14473403f8bf6261430d403b8b460fea01cc321101900ce1b0852c805717b42cc837d0f0e12340218374804f016c07140118f2a02bc16a8010804717c42f585630ae60ddc1ba80a3014a010c16a82d30a520f84117401d8cee00043328579105e13cc1118621078a18c200dc6530003005400040058c5619ac30d86b70c91000600280010cb9002617982f909fd001632b84e1000a002418d8385093a18dc32d81bf095210e41ec8898802f1394367400189d2000419580170036173c213888480370cac00b87b70012001446a8101000225d432b8511003a236c31b874106360e1424e8655037e111c29385470b5a16042ca859f0cb2185c21e85710fda08ec0a94017800213a439b849312ea11bc00280090636195c1c2849d002e144446d87410c6e06fc32d84a90a52149c30188ab113217c42c0853f0ab216dc27284c9065e08fc30b84a9037e04b410280a10e5e0ff40f3826104c60bf404481ab02ad005e27480010e6e25d400280090cae127444085f9002e183448881b50c9d005e000888109d21cdc4ba80090cae006c2fc849d0006180c0778644800717ec33086148003189c001801700c20024000881b01b2195c195835f0185005e00e80170cae0e1400d8645107a06dc18d849d07b214a200dc0090c6d005e002865b00121db2001c0050c4e236c00481b9000625e431b40038636195c1c2849d0a5217c411e804080030014004831b0cae0e1424e810111aa000c0428001002e11bc270802306b2006c3118631125618bc37a844300aa10542f885f30bd622ec2c884a1031202fc17b80690a41006e270831b070a006c2f885eb0bea16142c885730b4e0dd443c83590fea0c7c150805c80370e143ba86f5003619da011c8d50c7618ac07b8039104d005e32a80230cba000400480050202195c1c2849d0c4e235432d831b0cb218dc322801712ee185a00bc35903fa005a011c0010c4e195c2728009000a2354080831b070a1dd42f885eb0bea16142c885730b4e0dd41bb802b12d1000632a8001003b001432d40018c4e000c004800511aa040432b835907c60214004831b070a127400e865d084e18dc04381b70c8a13943ba80010be2163c2d18585006500761f180850cae007400dc4e106b20c6c1c2849d00361aec2f68599014e0cb43d3813b02b20dd200dc4e106b20c6c1c2849d0b1e168c00d832f0b0a17c405687a70a6d006e2708359070a168c1dd858f10aa031c3fa82bd008e00fc29b80e9049614d400d83dd09f100762708359070a0cac3ba8245024217c400d858f0b46161402e40038012))) (q (q (ReplayFast.packedGroup 5 0x2c04180050016000c02d400d800a0d8400180e500b9001600d80030c4e002c00a88d900161974002800f01ba104c0c5800d03ba000c32c81330ca9003e05d801d002a04041be802900750036002847f0cb50016007800d06d601143d584df0c8a196c05d837d002a040400188f50016197410e8019002e17dc2878021071e18ac30d80050352081c13e877d01b600dc469402181760df400b85eb0ae617cc2c485f108260c84253823b06ee028c052801f037214a41ed83dd0a0213f4033812b0892145a00fc0030c4d006600188fa801f003c20f84130031007602886548033002c0038003002a197404186f90239003e005800301760054022801909be1974007864500a20e2200cc045096a0d5c007c00b01760054041810106fa0fec02a85a28017002c21184e9001e006400584230ef2000400e8637004212ac32f40198016268c0fc80bb06fa00040018015003218a44b5864700521b942ac856b003a18dc01087710f3608a40a88618803b002c4d180bb06fa0874091802e8033002c2748423001f1f2c00786df00e9003e00a800b084613a43e587a10101002e00d800b06c20dac006c0030176018c322400b81760df4274801b000623d42e787790972219c21581f9003a002c46a8741099217c42ad830d06421a2a005c003017619143d580628007006c0018015013a0dac029800e8007000c05d800b0442006400f8007001a236c00d832b0d8e020c37c84130c8a0df41d485f10be617ac2d885890b8615cc2188433008605ac0b8816f0cb6197432c80110ec5007e4ba800a801b002c110800d085220ec06b40198032002c11080bb002a25d4322810106fa00f437c802b0b46180c07383bb06ba195200cc00b002a137c3b788d88017000c05d800b003a007c4988019008e193a00cc0150176000c005801d003e18dc49888d506fa00bc080802706420064026859d0b1e0dd402183a0803f02ec498800b01161d04001851101760df400a801d09d21b641ab8917005e0854039807102061c6411984c90bd615cc01a85a303b2015c12b817301f20404204844b07720c8428482df06ea0ddc14d85d08017000c32d800300021c5c00f80390cba02ec04180030e2e001c005865500b215bc2c48972801702ec041833900a2002a01cc0150c6e009c19c808080430084000897e805f076c00a800112d6191c36785f50b4e02ec30280e711ae04041dd40198c6e02ec2ad8591022200fc4c287730c01002e05d837d002a040432e86030c8a185c1fd806d009d000e00c8655002a00bc212800f0006085422e800b0f2e0d84362834f09a2101a001c02f084a003c20f81230106) (ReplayFast.packedGroup 4 0x6fc1cc861700a2180c0328205064221542c785970b32158411d882b03ce063c131812d0cb60df400283750056110428a400580021384014865d0c4e108c356400380a2180c03284ab10aa163c2f6800112ee197403080bc8003191400180010c6e12ac19080bb0732002c32e84e70045000e32a801b0c8a0ce4000863700060fdc01340038cb6007c00283e306c20ce435784df000218dc0fd823504b6000c422800b0176127c014837d0cc21f942ac856b08320734343865d01be17640d380fd01f6045c0c685390a5e0092002c01f000600044228637001608d40fd8005001e003432d86fd02ee187c00b89bb006e004408c40178176139c00585510b12001c21b80fe802302ec1b0833306f20122006c0bb001e139c000863703f608d412d83610656000c4228867005215ac3f8810b06fa1ad420c85f10bd600dc2a7856300660cd408c809b0572210c0528297009619da002c00b0cba000431b825b0176139c3da856d0a9e176c32c40018002194c002800d0f2e00c445c869f005a137416482c700fa25ec3c68147021212bc4b3400d801a196a007c00b0cb900361fb80050016000c05d8653010623d4006800f04361b1c31386450cba196420980290ace0f440d1807f08860df42e585f30bd60f9c08681150b8615cc008400f87ee)) (q (ReplayFast.packedGroup 3 0x432a83610de613b431b80050db6009c32d40058002000c32a83610eba089430b857b0c0613b43e586f30c6e005432b89450cba189c47d80cf09c2196402087b2800702ec001800500020864058865d07321acc190837d083e001c32c874100de1bd2002c0010af6001419c800100060ed40288603001600240d6899a8017014419c80b30002000c10c83990ece19742708269087200ac0f8858f03a100160008977000a014430180610013197427083390166196c1cc8659122e110c44983d106420df401586f51176001c44c886d0b1e17cc004829d038a21540c48012800b15ec0004003800215ec31b80030956) (ReplayFast.packedGroup 0 0x1b0006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1825498 : (runProg 6 (evenMask 217) (s1825498,get4 s1825498 0) p1825498).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z536 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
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
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  intro h36 h60 h63 h100 h122 h123 h125
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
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
  have u2 := (R (R Z3915 u36 36) u100 100)
  have u66 := (R (R Z3916 u36 36) u100 100)
  have u3 := (R (R Z3955 u36 36) u100 100)
  have u67 := (R (R Z3956 u36 36) u100 100)
  have u8 := (R (R Z3991 u36 36) u100 100)
  have u72 := (R (R Z3992 u36 36) u100 100)
  have u124 := (R (R (R Z4110 u36 36) u60 60) u100 100)
  have u127 := (R (R (R Z4112 u36 36) u63 63) u100 100)
  have u126 := (R u127 (R u125 (R u121 Z3132 121) 125) 127)
  have u117 := (R u127 (R u125 (R u121 Z3142 121) 125) 127)
  have u109 := (R u127 (R u125 (R u121 Z3143 121) 125) 127)
  have u93 := (R u127 (R u125 (R u121 Z3144 121) 125) 127)
  have u29 := (R (R (R Z4078 u36 36) u93 93) u100 100)
  have u45 := (R (R (R Z4104 u36 36) u100 100) u109 109)
  have u53 := (R (R (R Z4108 u36 36) u100 100) u117 117)
  have u62 := (R (R (R Z4111 u36 36) u100 100) u126 126)
  have good : Claims4 f s1825498 := ⟨⟨⟨⟨⟨(R u1 Z16 1),Z1380,Z2620,Z4019⟩,⟨(R Z522 u67 67),Z1619,Z2907,(R Z522 u67 67)⟩,⟨(R u1 Z809 1),(R u71 Z1991 71),Z3321,(R u1 Z809 1)⟩,⟨(R u70 Z1100 70),(R u45 Z2334 45),Z3707,(R u70 Z1100 70)⟩⟩,⟨⟨(R u71 Z313 71),(R u124 Z1416 124),Z2677,Z4042⟩,⟨(R u45 (R u29 Z590 29) 45),(R u1 Z1659 1),(R u57 Z2954 57),(R u45 (R u29 Z590 29) 45)⟩,⟨Z889,(R u57 (R u45 Z2076 45) 57),Z3385,Z889⟩,⟨Z1170,Z2389,Z3758,Z1170⟩⟩,⟨⟨Z433,(R u62 (R u29 Z1491 29) 62),(R u62 (R u53 Z2762 53) 62),Z4071⟩,⟨(R u70 Z679 70),(R (R Z1769 u3 3) u36 36),(R u62 (R Z3179 u61 61) 62),(R u70 Z679 70)⟩,⟨Z935,Z2193,Z3509,Z935⟩,⟨(R u57 Z1231 57),Z2466,Z3801,(R u57 Z1231 57)⟩⟩,⟨⟨Z478,(R u29 Z1545 29),Z2838,Z4115⟩,⟨Z751,(R u6 Z1923 6),(R u62 Z3278 62),Z751⟩,⟨Z986,(R u124 Z2252 124),Z3579,Z986⟩,⟨Z1343,(R u57 (R u53 Z2506 53) 57),Z3841,Z1343⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1387,Z2639,Z4024⟩,⟨Z529,Z1629,(R u57 Z2914 57),Z529⟩,⟨Z847,(R u71 Z2004 71),Z3333,Z847⟩,⟨(R u7 Z1116 7),(R u62 Z2343 62),Z3713,(R u7 Z1116 7)⟩⟩,⟨⟨(R u1 Z376 1),(R u124 Z1421 124),(R u124 Z2688 124),Z4052⟩,⟨(R u6 Z635 6),Z1698,(R u57 Z3014 57),(R u6 Z635 6)⟩,⟨Z902,(R u57 (R u45 Z2083 45) 57),Z3410,Z902⟩,⟨Z1181,Z2415,Z3763,Z1181⟩⟩,⟨⟨(R Z442 u2 2),(R u62 Z1497 62),(R u62 Z2768 62),Z4092⟩,⟨(R u7 Z700 7),Z1789,(R u62 (R Z3183 u61 61) 62),(R u7 Z700 7)⟩,⟨(R Z945 u67 67),Z2203,Z3545,(R Z945 u67 67)⟩,⟨Z1269,Z2483,Z3826,Z1269⟩⟩,⟨⟨Z493,(R u127 Z1567 127),(R u127 Z2849 127),Z4124⟩,⟨(R Z760 u8 8),(R u70 Z1947 70),(R u127 (R u124 Z3295 124) 127),(R Z760 u8 8)⟩,⟨Z1004,(R u124 Z2261 124),Z3614,Z1004⟩,⟨Z1348,Z2563,Z3868,Z1348⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z1403,(R (R Z2646 u113 113) u123 123),Z4032⟩,⟨Z557,Z1636,(R u57 Z2922 57),Z557⟩,⟨Z858,Z2039,Z3341,Z858⟩,⟨(R u7 Z1129 7),Z2366,Z3719,(R u7 Z1129 7)⟩⟩,⟨⟨(R u65 Z396 65),(R (R u29 Z1451 29) u61 61),(R (R u53 Z2721 53) u61 61),Z4057⟩,⟨(R u6 Z651 6),(R (R Z1716 u2 2) u36 36),(R u124 Z3097 124),(R u6 Z651 6)⟩,⟨Z916,(R (R Z2164 u105 105) u122 122),Z3424,Z916⟩,⟨(R Z1210 u72 72),(R u127 Z2427 127),Z3778,(R Z1210 u72 72)⟩⟩,⟨⟨Z457,Z1519,Z2806,Z4098⟩,⟨(R u71 Z721 71),(R u53 (R u45 Z1860 45) 53),(R u127 (R u125 Z3241 125) 127),(R u71 Z721 71)⟩,⟨Z952,(R (R Z2219 u105 105) u123 123),Z3568,Z952⟩,⟨Z1293,(R u57 Z2490 57),Z3830,Z1293⟩⟩,⟨⟨Z504,(R u127 Z1579 127),Z2865,Z4140⟩,⟨(R Z786 u72 72),Z1958,(R u127 Z3299 127),(R Z786 u72 72)⟩,⟨(R u53 (R u29 Z1022 29) 53),(R u45 Z2281 45),Z3619,(R u53 (R u29 Z1022 29) 53)⟩,⟨(R (R Z1371 u89 89) u123 123),(R (R Z2589 u113 113) u122 122),Z3876,(R (R Z1371 u89 89) u123 123)⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R u124 Z1408 124),Z2654,Z4037⟩,⟨Z577,(R u1 Z1644 1),(R (R u57 Z2929 57) u61 61),Z577⟩,⟨(R Z870 u2 2),(R u57 Z2067 57),Z3376,(R Z870 u2 2)⟩,⟨(R u71 Z1153 71),(R u45 Z2383 45),Z3733,(R u71 Z1153 71)⟩⟩,⟨⟨Z424,(R u29 Z1486 29),(R u62 (R u53 Z2755 53) 62),Z4066⟩,⟨(R u70 Z673 70),(R (R Z1742 u66 66) u100 100),(R u124 (R (R Z3101 u122 122) u123 123) 124),(R u70 Z673 70)⟩,⟨Z928,Z2170,Z3488,Z928⟩,⟨(R u57 (R u29 Z1223 29) 57),Z2456,Z3787,(R u57 (R u29 Z1223 29) 57)⟩⟩,⟨⟨(R Z468 u66 66),Z1534,Z2812,(R (R Z4106 u36 36) u100 100)⟩,⟨Z735,(R u6 Z1909 6),(R u127 (R u125 Z3252 125) 127),Z735⟩,⟨Z979,Z2224,Z3574,Z979⟩,⟨(R (R Z1319 u89 89) u122 122),(R u57 (R u53 Z2499 53) 57),Z3835,(R (R Z1319 u89 89) u122 122)⟩⟩,⟨⟨Z513,Z1610,Z2886,Z4149⟩,⟨Z792,(R u7 Z1974 7),Z3317,Z792⟩,⟨(R u6 Z1077 6),Z2329,Z3641,(R u6 Z1077 6)⟩,⟨Z1375,Z2615,Z3881,Z1375⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z1381,Z2626,(R (R Z4020 u36 36) u100 100)⟩,⟨(R Z526 u67 67),Z1620,Z2908,(R Z526 u67 67)⟩,⟨(R u65 Z821 65),(R u71 Z1994 71),Z3327,(R u65 Z821 65)⟩,⟨(R u70 Z1102 70),(R u62 (R u45 Z2335 45) 62),Z3708,(R u70 Z1102 70)⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R u124 Z1417 124),(R u124 Z2678 124),Z4048⟩,⟨(R u45 (R u29 Z596 29) 45),(R u65 Z1670 65),(R u57 Z2955 57),(R u45 (R u29 Z596 29) 45)⟩,⟨(R Z892 u66 66),(R u57 Z2078 57),Z3386,(R Z892 u66 66)⟩,⟨Z1172,(R u45 Z2393 45),Z3759,Z1172⟩⟩,⟨⟨Z434,Z1493,(R u62 Z2764 62),Z4073⟩,⟨Z686,Z1783,(R u62 (R Z3180 u61 61) 62),Z686⟩,⟨Z937,Z2194,Z3510,Z937⟩,⟨(R u57 Z1232 57),Z2469,Z3803,(R u57 Z1232 57)⟩⟩,⟨⟨Z481,(R u29 Z1546 29),Z2839,Z4116⟩,⟨Z752,(R u6 Z1924 6),(R u62 Z3279 62),Z752⟩,⟨Z1001,Z2253,Z3589,Z1001⟩,⟨Z1344,Z2541,Z3854,Z1344⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z1389,(R (R Z2641 u113 113) u123 123),Z4025⟩,⟨Z532,Z1630,(R u57 Z2916 57),Z532⟩,⟨Z849,Z2019,Z3335,Z849⟩,⟨(R u7 Z1120 7),(R u62 Z2345 62),Z3715,(R u7 Z1120 7)⟩⟩,⟨⟨(R u1 Z379 1),Z1422,(R u124 Z2691 124),Z4053⟩,⟨(R u6 Z641 6),Z1701,(R u57 Z3015 57),(R u6 Z641 6)⟩,⟨Z905,Z2117,Z3412,Z905⟩,⟨(R Z1187 u8 8),(R u127 Z2416 127),Z3764,(R Z1187 u8 8)⟩⟩,⟨⟨(R Z443 u2 2),(R u62 Z1499 62),Z2791,Z4094⟩,⟨(R u7 Z703 7),(R (R Z1794 u67 67) u100 100),(R u62 Z3184 62),(R u7 Z703 7)⟩,⟨(R Z947 u67 67),Z2205,Z3563,(R Z947 u67 67)⟩,⟨Z1275,Z2484,Z3827,Z1275⟩⟩,⟨⟨(R Z495 u3 3),(R u127 Z1569 127),(R u127 Z2850 127),Z4125⟩,⟨Z772,(R u70 Z1949 70),(R u127 (R u124 Z3296 124) 127),Z772⟩,⟨(R u53 (R u29 Z1013 29) 53),(R u124 Z2265 124),Z3615,(R u53 (R u29 Z1013 29) 53)⟩,⟨Z1356,Z2579,Z3873,Z1356⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z1404,Z2647,Z4033⟩,⟨Z559,Z1637,(R u57 Z2926 57),Z559⟩,⟨Z860,Z2045,Z3372,Z860⟩,⟨Z1132,Z2368,Z3721,Z1132⟩⟩,⟨⟨(R u65 Z399 65),Z1481,(R (R u53 Z2722 53) u61 61),Z4059⟩,⟨(R u70 Z664 70),Z1727,(R u124 Z3098 124),(R u70 Z664 70)⟩,⟨(R Z919 u3 3),(R (R Z2166 u105 105) u122 122),Z3427,(R Z919 u3 3)⟩,⟨(R Z1212 u72 72),(R Z2430 u109 109),Z3780,(R Z1212 u72 72)⟩⟩,⟨⟨Z460,(R (R Z1529 u93 93) u126 126),(R u53 Z2807 53),(R (R Z4102 u36 36) u100 100)⟩,⟨(R u71 Z729 71),(R u53 (R u45 Z1866 45) 53),(R u127 Z3246 127),(R u71 Z729 71)⟩,⟨Z973,(R (R Z2220 u105 105) u123 123),Z3569,Z973⟩,⟨Z1312,(R u57 (R u53 Z2493 53) 57),Z3831,Z1312⟩⟩,⟨⟨Z506,(R Z1581 u93 93),Z2880,Z4141⟩,⟨(R Z787 u72 72),(R u7 Z1962 7),(R u124 Z3307 124),(R Z787 u72 72)⟩,⟨Z1057,(R u45 Z2287 45),Z3620,Z1057⟩,⟨(R (R Z1372 u89 89) u123 123),(R (R Z2591 u113 113) u122 122),Z3877,(R (R Z1372 u89 89) u123 123)⟩⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R u124 Z1410 124),Z2660,Z4038⟩,⟨Z578,(R u1 Z1647 1),(R u62 (R u57 Z2951 57) 62),Z578⟩,⟨Z873,(R u57 (R u45 Z2070 45) 57),Z3380,Z873⟩,⟨(R u71 Z1155 71),(R u45 Z2384 45),Z3735,(R u71 Z1155 71)⟩⟩,⟨⟨Z425,(R u29 Z1487 29),(R u62 (R u53 Z2758 53) 62),Z4067⟩,⟨(R u70 Z674 70),Z1746,(R u124 (R (R Z3102 u122 122) u123 123) 124),(R u70 Z674 70)⟩,⟨Z929,Z2188,Z3498,Z929⟩,⟨(R u57 Z1225 57),Z2458,Z3789,(R u57 Z1225 57)⟩⟩,⟨⟨(R Z469 u66 66),(R u29 Z1535 29),Z2813,(R (R Z4107 u36 36) u100 100)⟩,⟨Z739,(R u6 Z1912 6),(R u127 (R u125 Z3253 125) 127),Z739⟩,⟨Z981,Z2227,Z3575,Z981⟩,⟨(R (R Z1320 u89 89) u122 122),(R u57 Z2502 57),Z3837,(R (R Z1320 u89 89) u122 122)⟩⟩,⟨⟨Z516,Z1612,Z2891,Z4154⟩,⟨(R u1 Z795 1),(R u7 Z1976 7),Z3318,(R u1 Z795 1)⟩,⟨(R u70 Z1095 70),(R u45 Z2330 45),Z3642,(R u70 Z1095 70)⟩,⟨Z1376,Z2616,Z4015,Z1376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1383,Z2627,Z4021⟩,⟨Z527,Z1623,Z2910,Z527⟩,⟨(R u65 Z830 65),(R u71 Z2002 71),Z3328,(R u65 Z830 65)⟩,⟨(R u70 Z1103 70),(R u62 Z2341 62),Z3710,(R u70 Z1103 70)⟩⟩,⟨⟨(R u1 Z370 1),(R u124 Z1419 124),(R u124 Z2682 124),Z4050⟩,⟨(R u45 (R u29 Z599 29) 45),(R (R Z1687 u105 105) u113 113),(R u57 Z2956 57),(R u45 (R u29 Z599 29) 45)⟩,⟨(R Z894 u66 66),(R u57 Z2080 57),Z3390,(R Z894 u66 66)⟩,⟨Z1176,(R u45 Z2395 45),Z3760,Z1176⟩⟩,⟨⟨Z437,(R u62 Z1494 62),Z2765,(R (R Z4090 u36 36) u100 100)⟩,⟨(R u7 Z688 7),Z1784,(R u62 (R Z3181 u61 61) 62),(R u7 Z688 7)⟩,⟨Z939,Z2195,Z3515,Z939⟩,⟨(R u57 (R u29 Z1234 29) 57),Z2477,Z3806,(R u57 (R u29 Z1234 29) 57)⟩⟩,⟨⟨Z484,Z1565,(R u127 Z2840 127),Z4117⟩,⟨Z755,(R u70 Z1944 70),(R u62 Z3280 62),Z755⟩,⟨Z1002,(R u124 Z2255 124),Z3596,Z1002⟩,⟨Z1345,Z2547,Z3861,Z1345⟩⟩⟩,⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),Z1392,(R (R Z2642 u113 113) u123 123),Z4026⟩,⟨Z536,Z1634,(R u57 Z2917 57),Z536⟩,⟨Z854,Z2025,Z3337,Z854⟩,⟨(R u7 Z1122 7),(R u62 Z2346 62),Z3716,(R u7 Z1122 7)⟩⟩,⟨⟨(R u1 Z385 1),(R u29 Z1430 29),(R Z2696 u100 100),Z4055⟩,⟨(R u6 Z647 6),Z1710,(R u124 Z3095 124),(R u6 Z647 6)⟩,⟨Z907,Z2138,Z3417,Z907⟩,⟨Z1198,(R u127 Z2418 127),Z3775,Z1198⟩⟩,⟨⟨Z451,(R u62 Z1500 62),Z2792,Z4095⟩,⟨(R u71 Z717 71),(R (R Z1795 u67 67) u100 100),(R u127 (R u125 Z3239 125) 127),(R u71 Z717 71)⟩,⟨(R Z950 u67 67),Z2214,Z3564,(R Z950 u67 67)⟩,⟨Z1291,Z2485,Z3828,Z1291⟩⟩,⟨⟨(R Z496 u3 3),(R u127 Z1570 127),(R Z2855 u117 117),Z4126⟩,⟨Z775,(R u70 Z1950 70),(R u127 (R u124 Z3297 124) 127),Z775⟩,⟨(R u29 Z1015 29),(R u124 Z2268 124),Z3616,(R u29 Z1015 29)⟩,⟨Z1365,Z2583,Z3874,Z1365⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u124 Z1405 124),Z2648,Z4035⟩,⟨Z560,Z1638,(R u57 Z2927 57),Z560⟩,⟨Z863,(R (R Z2059 u72 72) u100 100),Z3373,Z863⟩,⟨(R u71 Z1142 71),(R (R Z2379 u109 109) u126 126),Z3722,(R u71 Z1142 71)⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R u29 Z1482 29),Z2753,Z4064⟩,⟨(R u70 Z667 70),Z1736,(R u124 (R (R Z3099 u122 122) u123 123) 124),(R u70 Z667 70)⟩,⟨(R Z921 u3 3),(R (R Z2167 u105 105) u122 122),Z3469,(R Z921 u3 3)⟩,⟨(R Z1213 u72 72),Z2435,Z3784,(R Z1213 u72 72)⟩⟩,⟨⟨Z463,(R (R Z1530 u93 93) u126 126),(R u53 Z2809 53),(R (R Z4103 u36 36) u100 100)⟩,⟨(R u71 Z730 71),(R u53 (R u45 Z1869 45) 53),(R u127 Z3247 127),(R u71 Z730 71)⟩,⟨Z975,(R (R Z2222 u105 105) u123 123),Z3570,Z975⟩,⟨(R (R Z1317 u89 89) u122 122),(R u57 Z2496 57),Z3832,(R (R Z1317 u89 89) u122 122)⟩⟩,⟨⟨Z507,Z1587,Z2881,Z4143⟩,⟨(R Z789 u72 72),(R u7 Z1965 7),(R u124 Z3308 124),(R Z789 u72 72)⟩,⟨(R u6 Z1063 6),(R (R u45 Z2297 45) u61 61),Z3632,(R u6 Z1063 6)⟩,⟨(R Z1373 u123 123),(R (R Z2592 u113 113) u122 122),Z3878,(R Z1373 u123 123)⟩⟩⟩,⟨⟨⟨(R u71 Z311 71),(R u124 Z1411 124),Z2674,Z4040⟩,⟨Z579,(R u1 Z1653 1),(R u62 (R u57 Z2952 57) 62),Z579⟩,⟨Z880,(R u57 Z2072 57),Z3382,Z880⟩,⟨(R u71 Z1156 71),(R u45 Z2386 45),Z3737,(R u71 Z1156 71)⟩⟩,⟨⟨Z428,(R u62 (R u29 Z1488 29) 62),(R u53 Z2759 53),Z4069⟩,⟨(R u70 Z676 70),Z1760,(R u124 (R Z3103 u123 123) 124),(R u70 Z676 70)⟩,⟨Z931,Z2191,Z3500,Z931⟩,⟨(R u57 Z1226 57),Z2460,Z3791,(R u57 Z1226 57)⟩⟩,⟨⟨(R Z472 u66 66),(R u29 Z1536 29),(R u53 Z2818 53),(R (R Z4109 u36 36) u100 100)⟩,⟨Z746,(R u6 Z1914 6),(R u127 (R Z3262 u123 123) 127),Z746⟩,⟨Z982,Z2230,Z3577,Z982⟩,⟨Z1322,(R u57 Z2503 57),Z3839,Z1322⟩⟩,⟨⟨Z519,Z1613,Z2892,Z519⟩,⟨(R u1 Z798 1),(R u7 Z1977 7),Z3319,(R u1 Z798 1)⟩,⟨(R u70 Z1097 70),(R u62 (R u45 Z2332 45) 62),Z3651,(R u70 Z1097 70)⟩,⟨Z1377,Z2618,Z4016,Z1377⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z1386,Z2630,Z4022⟩,⟨Z528,Z1625,Z2911,Z528⟩,⟨Z845,(R u71 Z2003 71),Z3331,Z845⟩,⟨Z1105,Z2342,Z3712,Z1105⟩⟩,⟨⟨(R u1 Z373 1),(R u124 Z1420 124),(R u124 Z2684 124),(R (R Z4051 u36 36) u100 100)⟩,⟨Z607,Z1693,(R u57 Z3013 57),Z607⟩,⟨Z898,(R u57 (R u45 Z2081 45) 57),Z3408,Z898⟩,⟨Z1178,(R u127 Z2414 127),Z3762,Z1178⟩⟩,⟨⟨Z440,(R u62 Z1496 62),(R u62 Z2767 62),Z4091⟩,⟨(R u7 Z691 7),Z1786,(R u62 (R Z3182 u61 61) 62),(R u7 Z691 7)⟩,⟨Z942,Z2201,Z3540,Z942⟩,⟨(R u57 (R u29 Z1235 29) 57),Z2482,Z3823,(R u57 (R u29 Z1235 29) 57)⟩⟩,⟨⟨Z490,Z1566,(R u127 Z2841 127),Z4119⟩,⟨Z758,(R u70 Z1946 70),Z3284,Z758⟩,⟨Z1003,(R u124 Z2259 124),Z3613,Z1003⟩,⟨Z1346,Z2562,Z3866,Z1346⟩⟩⟩,⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),Z1402,(R (R Z2644 u113 113) u123 123),Z4028⟩,⟨Z556,Z1635,(R u57 Z2918 57),Z556⟩,⟨Z856,(R (R Z2033 u8 8) u36 36),Z3339,Z856⟩,⟨(R u7 Z1127 7),(R u62 Z2348 62),Z3718,(R u7 Z1127 7)⟩⟩,⟨⟨Z391,(R (R u29 Z1450 29) u61 61),(R u53 Z2712 53),Z4056⟩,⟨(R u6 Z650 6),(R (R Z1715 u2 2) u36 36),(R u124 Z3096 124),(R u6 Z650 6)⟩,⟨Z913,Z2140,Z3422,Z913⟩,⟨Z1207,(R u127 Z2425 127),Z3776,Z1207⟩⟩,⟨⟨Z453,Z1518,(R (R Z2803 u117 117) u126 126),Z4096⟩,⟨(R u71 Z720 71),Z1852,(R u127 (R u125 Z3240 125) 127),(R u71 Z720 71)⟩,⟨Z951,(R (R Z2217 u105 105) u123 123),Z3566,Z951⟩,⟨Z1292,Z2486,Z3829,Z1292⟩⟩,⟨⟨Z503,(R u127 Z1578 127),Z2859,Z4128⟩,⟨Z781,(R u70 Z1951 70),(R u127 Z3298 127),Z781⟩,⟨(R u53 (R u29 Z1019 29) 53),(R Z2271 u100 100),Z3617,(R u53 (R u29 Z1019 29) 53)⟩,⟨(R (R Z1370 u89 89) u123 123),(R (R Z2588 u113 113) u122 122),Z3875,(R (R Z1370 u89 89) u123 123)⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),Z1406,Z2651,(R (R Z4036 u36 36) u100 100)⟩,⟨Z562,Z1640,(R u57 Z2928 57),Z562⟩,⟨(R Z868 u2 2),(R (R Z2060 u72 72) u100 100),Z3375,(R Z868 u2 2)⟩,⟨(R u71 Z1146 71),Z2382,Z3724,(R u71 Z1146 71)⟩⟩,⟨⟨Z421,(R u62 (R u29 Z1485 29) 62),(R u53 Z2754 53),(R (R Z4065 u36 36) u100 100)⟩,⟨(R u70 Z670 70),(R (R Z1741 u66 66) u100 100),(R u124 (R (R Z3100 u122 122) u123 123) 124),(R u70 Z670 70)⟩,⟨Z926,(R (R Z2168 u105 105) u122 122),Z3472,Z926⟩,⟨(R u57 Z1220 57),Z2440,Z3786,(R u57 Z1220 57)⟩⟩,⟨⟨Z466,(R (R Z1531 u93 93) u126 126),(R u53 Z2810 53),(R (R Z4105 u36 36) u100 100)⟩,⟨(R u71 Z732 71),Z1905,(R u127 (R u125 Z3251 125) 127),(R u71 Z732 71)⟩,⟨Z976,Z2223,Z3572,Z976⟩,⟨(R (R Z1318 u89 89) u122 122),(R u57 Z2497 57),Z3833,(R (R Z1318 u89 89) u122 122)⟩⟩,⟨⟨Z510,Z1609,Z2885,Z4147⟩,⟨(R Z791 u72 72),(R u7 Z1971 7),(R u124 Z3309 124),(R Z791 u72 72)⟩,⟨(R u6 Z1073 6),(R (R u45 Z2299 45) u61 61),Z3633,(R u6 Z1073 6)⟩,⟨(R (R Z1374 u89 89) u123 123),Z2594,Z3879,(R (R Z1374 u89 89) u123 123)⟩⟩⟩,⟨⟨⟨(R u71 Z312 71),(R u124 Z1414 124),(R u124 Z2675 124),Z4041⟩,⟨(R u29 Z586 29),(R u1 Z1656 1),(R u62 (R u57 Z2953 57) 62),(R u29 Z586 29)⟩,⟨Z886,(R u57 Z2074 57),Z3384,Z886⟩,⟨Z1168,Z2387,Z3739,Z1168⟩⟩,⟨⟨Z431,(R u62 (R u29 Z1490 29) 62),(R u62 (R u53 Z2761 53) 62),Z4070⟩,⟨(R u70 Z677 70),Z1763,(R u62 Z3172 62),(R u70 Z677 70)⟩,⟨Z933,Z2192,Z3508,Z933⟩,⟨(R u57 (R u29 Z1229 29) 57),Z2465,Z3792,(R u57 (R u29 Z1229 29) 57)⟩⟩,⟨⟨Z474,Z1540,(R u127 Z2837 127),Z4113⟩,⟨Z749,(R u6 Z1918 6),Z3264,Z749⟩,⟨Z984,Z2236,Z3578,Z984⟩,⟨Z1336,(R u57 (R u53 Z2505 53) 57),Z3840,Z1336⟩⟩,⟨⟨(R Z521 u67 67),Z1616,Z2906,(R Z521 u67 67)⟩,⟨(R u1 Z806 1),(R u7 Z1978 7),Z3320,(R u1 Z806 1)⟩,⟨(R u70 Z1099 70),(R u45 Z2333 45),Z3689,(R u70 Z1099 70)⟩,⟨Z1378,Z2619,Z4017,Z1378⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1825498 ok1825498)
