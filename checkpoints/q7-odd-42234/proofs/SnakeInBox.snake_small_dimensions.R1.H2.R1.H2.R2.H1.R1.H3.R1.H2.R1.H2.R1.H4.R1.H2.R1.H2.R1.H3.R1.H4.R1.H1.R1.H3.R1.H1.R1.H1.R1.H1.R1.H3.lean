import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s1822003 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 132507192058031) (lf 286739) (lf 286739)) (node (lf 100617059360931) (lf 3391829) (lf 100617059360931) (lf 100617059360931)) (lf 11953940565911115702338) (lf 68725987057755)) (node (node (lf 117110136316053) (lf 17248887001) (lf 117110136316053) (lf 117110136316053)) (node (lf 3288703013) (lf 3539315) (lf 3288703013) (lf 3288703013)) (lf 128106595131529) (lf 140202699579551)) (node (node (lf 50031738724379) (lf 17249050865) (lf 50031738724379) (lf 50031738724379)) (node (lf 33538661834773) (lf 102266795671606) (lf 33538661834773) (lf 33538661834773)) (lf 16040845519) (lf 129757741613220)) (node (node (lf 1297089471455674396) (lf 3375401) (lf 1297089471455674396) (lf 1297089471455674396)) (node (lf 33539064504365) (lf 125358956118106) (lf 33539064504365) (lf 33539064504365)) (lf 103367511432038389123694614) (lf 13355938164705535475786))) (node (node (node (lf 630813) (lf 62129856946257) (lf 630813) (lf 630813)) (node (lf 57727649128485) (lf 3277149) (lf 57727649128485) (lf 57727649128485)) (lf 47833655337027) (lf 123709890978005)) (node (node (lf 10256777044239291965458) (lf 1925339) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 15906349229) (lf 3473791) (lf 15906349229) (lf 15906349229)) (lf 120410282221763) (lf 106390194929471083827036192)) (node (node (lf 1946378261) (lf 3514795) (lf 1946378261) (lf 1946378261)) (node (lf 846777897163456660) (lf 117660227125306) (lf 846777897163456660) (lf 846777897163456660)) (lf 123709085556937) (lf 128108608413863)) (node (node (lf 6644097059) (lf 3391797) (lf 6644097059) (lf 6644097059)) (node (lf 1135011022429913260) (lf 139653278580836) (lf 1135011022429913260) (lf 1135011022429913260)) (lf 48934106505241) (lf 68726792478765))) (node (node (node (lf 1543675923) (lf 141303419347177) (lf 1543675923) (lf 1543675923)) (node (lf 128104447402121) (lf 3391845) (lf 128104447402121) (lf 128104447402121)) (lf 127008023044291) (lf 9298154428528259072156)) (node (node (lf 1253401) (lf 16980484285) (lf 1253401) (lf 1253401)) (node (lf 16040468655) (lf 131951596797976) (lf 16040468655) (lf 16040468655)) (lf 7315628109) (lf 8302034753247350751392)) (node (node (lf 14832378013) (lf 3490067) (lf 14832378013) (lf 14832378013)) (node (lf 104465886920854) (lf 1917034) (lf 104465886920854) (lf 104465886920854)) (lf 1744981) (lf 57731139051561)) (node (node (lf 10773132750418941878306) (lf 3178813) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 140200551866551) (lf 14564384921) (lf 132507057823949))) (node (node (node (lf 29139004465171) (lf 811091) (lf 29139004465171) (lf 29139004465171)) (node (lf 58827831861283) (lf 3309933) (lf 58827831861283) (lf 58827831861283)) (lf 99135164195684672269221896) (lf 69825364451359)) (node (node (lf 101715631349911) (lf 17249067231) (lf 101715631349911) (lf 101715631349911)) (node (lf 97318457409704) (lf 138549740404776) (lf 97318457409704) (lf 97318457409704)) (lf 5302214727) (lf 59930162520133)) (node (node (lf 86441664369572614550798358) (lf 3195163) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1531963) (lf 123159530176596) (lf 1531963) (lf 1531963)) (lf 120960776315028) (lf 15638241481)) (node (node (lf 1368103) (lf 3457353) (lf 1368103) (lf 1368103)) (lf 6644392003) (lf 51133398278219) (lf 69826572574823)))) (node (node (node (node (lf 1597587) (lf 131407411994831) (lf 1597587) (lf 1597587)) (node (lf 819750800968704162) (lf 3539285) (lf 819750800968704162) (lf 819750800968704162)) (lf 125907840311491) (lf 51133398294557)) (node (node (lf 954862087519248530) (lf 17181769944) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 7315234853) (lf 3219847) (lf 7315234853) (lf 7315234853)) (lf 8560262142083443769480) (lf 9371954918371161129118)) (node (node (lf 10404368998033204142098) (lf 1157564759124345056) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 93091568025198314593337364) (lf 117659958689846) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 62127843434569) (lf 61029808365639)) (node (node (lf 123705863938201) (lf 3522857) (lf 123705863938201) (lf 123705863938201)) (node (lf 68723570860061) (lf 138553095848026) (lf 68723570860061) (lf 68723570860061)) (lf 122609976533143) (lf 16040960235))) (node (node (node (lf 1679517) (lf 111225898279995991999184976) (lf 1679517) (lf 1679517)) (node (lf 89462576903014139050622984) (lf 3342687) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 56630687899719) (lf 139103053766869)) (node (node (lf 100615985504407) (lf 2072701) (lf 100615985504407) (lf 100615985504407)) (node (lf 3288719399) (lf 98966247473176) (lf 3288719399) (lf 3288719399)) (lf 981897982156300482) (lf 123710025179345)) (node (node (lf 4093911069) (lf 3178765) (lf 4093911069) (lf 4093911069)) (node (lf 93696104730989123407855638) (lf 126456320278586) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1080978823360118984) (lf 127558852591782)) (node (node (lf 11476967587) (lf 3522869) (lf 11476967587) (lf 11476967587)) (node (lf 1564735) (lf 139653412798566) (lf 1564735) (lf 1564735)) (lf 53332287234073) (lf 68727060930637))) (node (node (node (lf 1812127763) (lf 9445818464107210014896) (lf 1812127763) (lf 1812127763)) (node (lf 101716705222793) (lf 3539301) (lf 101716705222793) (lf 101716705222793)) (lf 1035945575462789314) (lf 53332690034767)) (node (node (lf 31338296188951) (lf 1153060608667254972) (lf 31338296188951) (lf 31338296188951)) (node (lf 12819226791) (lf 100066832859176) (lf 12819226791) (lf 12819226791)) (lf 14027432133) (lf 9445746396616225063072)) (node (node (lf 8117414157133615939732) (lf 3227925) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 31339772715033) (lf 116561655005256) (lf 31339772715033) (lf 31339772715033)) (lf 46734814781461) (lf 15638257893)) (node (node (lf 125905424130211) (lf 3547567) (lf 125905424130211) (lf 125905424130211)) (lf 1144019321196298414) (lf 14564368585) (lf 139104127590605))) (node (node (node (lf 46731190542357) (lf 8389566565) (lf 46731190542357) (lf 46731190542357)) (node (lf 102815948431523) (lf 3342703) (lf 102815948431523) (lf 102815948431523)) (lf 99135754527527676485861384) (lf 123710025195735)) (node (node (lf 119307280490633) (lf 141304358756543) (lf 119307280490633) (lf 119307280490633)) (node (lf 3691421747) (lf 1474612) (lf 3691421747) (lf 3691421747)) (lf 7449731143) (lf 107598678076773038304280612)) (node (node (lf 14966595743) (lf 3440927) (lf 14966595743) (lf 14966595743)) (node (lf 33539064487979) (lf 131955623329876) (lf 33539064487979) (lf 33539064487979)) (lf 1761367) (lf 16175145129)) (node (node (lf 56628003282983) (lf 3195211) (lf 56628003282983) (lf 56628003282983)) (lf 111063963566275) (lf 12765570287955625001034) (lf 69826572574767)))) (node (node (node (node (lf 145138219417609) (lf 9372026984762366017742) (lf 145138219417609) (lf 145138219417609)) (node (lf 1035927981531652258) (lf 3473751) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 125908377215173) (lf 68725987057749)) (node (node (lf 47830433718291) (lf 140753059381432) (lf 47830433718291) (lf 47830433718291)) (node (lf 11611234469) (lf 3441021) (lf 11611234469) (lf 11611234469)) (lf 50032947060803) (lf 53332690051161)) (node (node (lf 102814874558611) (lf 3219847) (lf 102814874558611) (lf 102814874558611)) (node (lf 103916265447589) (lf 126456051843126) (lf 103916265447589) (lf 103916265447589)) (lf 62128917192781) (lf 108203214782563847118798918)) (node (node (lf 123156108116120) (lf 3260715) (lf 123156108116120) (lf 123156108116120)) (node (lf 11658900734477227884572) (lf 128657893703776) (lf 11658900734477227884572) (lf 11658900734477227884572)) (lf 999917878962077846) (lf 62129722712165))) (node (node (node (lf 647199) (lf 111225898279994892218925104) (lf 647199) (lf 647199)) (node (lf 89464347826477860678582280) (lf 3473761) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 12027736546106405347394) (lf 123709890928797)) (node (node (lf 118208171532435) (lf 14020102025498824900668) (lf 118208171532435) (lf 118208171532435)) (node (lf 4228243499) (lf 109961363914776) (lf 4228243499) (lf 4228243499)) (lf 5436448843) (lf 123709890961617)) (node (node (lf 6241624093) (lf 3293453) (lf 6241624093) (lf 6241624093)) (node (lf 105015777091751) (lf 139650460008506) (lf 105015777091751) (lf 105015777091751)) (lf 6107603027) (lf 62129454243941)) (node (node (lf 29139809902627) (lf 3473719) (lf 29139809902627) (lf 29139809902627)) (node (lf 69823216705583) (lf 138554572243056) (lf 69823216705583) (lf 69823216705583)) (lf 119311441764553) (lf 110016382146554406048989228))) (node (node (node (lf 82814444134824463330082835) (lf 9445818463007429755056) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 8560118009301034123400) (lf 3457383) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 48933166964805) (lf 69825498701911)) (node (node (lf 84626873552489231146975240) (lf 69826438225983) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1450033) (lf 116559507521576) (lf 1450033) (lf 1450033)) (lf 15906480325) (lf 6778806307)) (node (node (lf 4228128799) (lf 3277079) (lf 4228128799) (lf 4228128799)) (node (lf 12416639157) (lf 125357748158536) (lf 12416639157) (lf 12416639157)) (lf 102762974708232082422267924) (lf 132506789404873)) (node (node (lf 99517413531813) (lf 3342661) (lf 99517413531813) (lf 99517413531813)) (lf 1597507) (lf 123709622395033) (lf 8855504637150434525356))) (node (node (node (lf 10182981046451145187346) (lf 7852564533) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 837765199746654370) (lf 3457393) (lf 837765199746654370) (lf 837765199746654370)) (lf 110514274869385) (lf 123710025162959)) (node (node (lf 7969822190145161576596) (lf 2105473) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 3959873587) (lf 119858847760436) (lf 3959873587) (lf 3959873587)) (lf 14027448519) (lf 107598678076773038304034852)) (node (node (lf 12819095703) (lf 3277089) (lf 12819095703) (lf 12819095703)) (node (lf 11584834534455804051498) (lf 123159664394326) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 52232641470487) (lf 61030211084387)) (node (node (lf 56628540203047) (lf 3457357) (lf 56628540203047) (lf 56628540203047)) (lf 46734412128323) (lf 12765570287405265141786) (lf 69826438324303)))) (node (node (node (node (lf 11275534473) (lf 9372026984762097385646) (lf 11275534473) (lf 11275534473)) (node (lf 22542605918217) (lf 3359067) (lf 22542605918217) (lf 22542605918217)) (lf 1026937276696404162) (lf 68725718556749)) (node (node (lf 47832446984211) (lf 2072763) (lf 47832446984211) (lf 47832446984211)) (node (lf 12685025453) (lf 3359103) (lf 12685025453) (lf 12685025453)) (lf 58829979639883) (lf 53332555735073)) (node (node (lf 837756402579759250) (lf 3350935) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 103366442524836) (lf 139650191573046) (lf 103366442524836) (lf 103366442524836)) (lf 12396716473473078771788) (lf 108203214782563847118569510)) (node (node (lf 3422855203) (lf 3211569) (lf 3422855203) (lf 3422855203)) (node (lf 139100906021021) (lf 126459138850916) (lf 139100906021021) (lf 139100906021021)) (lf 48934106603593) (lf 68726792478821))) (node (node (node (lf 1695903) (lf 132507192074449) (lf 1695903) (lf 1695903)) (node (lf 128104447402149) (lf 3195235) (lf 128104447402149) (lf 128104447402149)) (lf 127007486189767) (lf 139103053717661)) (node (node (lf 963857191877664914) (lf 114852675792886373586534460) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 7449600047) (lf 123155503644696) (lf 7449600047) (lf 7449600047)) (lf 6241787981) (lf 141302345474209)) (node (node (lf 12684861595) (lf 3244303) (lf 12684861595) (lf 12684861595)) (node (lf 104465954168998) (lf 1785946) (lf 104465954168998) (lf 104465954168998)) (lf 5839151171) (lf 62129454243881)) (node (node (lf 29140078370853) (lf 3391803) (lf 29140078370853) (lf 29140078370853)) (lf 11732412989545260630046) (lf 15101272279) (lf 139104127639781))) (node (node (node (lf 84672462880915) (lf 958515) (lf 84672462880915) (lf 84672462880915)) (node (lf 58827026571307) (lf 3359083) (lf 58827026571307) (lf 58827026571307)) (lf 57729796874309) (lf 52232909938767)) (node (node (lf 84628054252200188107194376) (lf 14093889002892771967038) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 62125695672361) (lf 125355600674856) (lf 62125695672361) (lf 62125695672361)) (lf 5436465227) (lf 7181459523)) (node (node (lf 6375596059) (lf 3424537) (lf 6375596059) (lf 6375596059)) (node (lf 12416622761) (lf 138551887888456) (lf 12416622761) (lf 12416622761)) (lf 121510599237781) (lf 128108608430249)) (node (node (lf 810742502202319010) (lf 3342663) (lf 810742502202319010) (lf 810742502202319010)) (lf 6644342851) (lf 1794139) (lf 62129856929895))) (node (node (node (lf 117108525670547) (lf 8523800631) (lf 117108525670547) (lf 117108525670547)) (node (lf 1417261) (lf 3391859) (lf 1417261) (lf 1417261)) (lf 128106595147913) (lf 140202833862815)) (node (node (lf 1269787) (lf 70926889525345) (lf 1269787) (lf 1269787)) (node (lf 3959840787) (lf 128654940913716) (lf 3959840787) (lf 3959840787)) (lf 14966972619) (lf 130307497435301)) (node (node (lf 1318945) (lf 3227941) (lf 1318945) (lf 1318945)) (node (lf 12819341499) (lf 131955757547606) (lf 12819341499) (lf 12819341499)) (lf 103366625961301253300994070) (lf 59930564976683)) (node (node (lf 127004935774371) (lf 3211601) (lf 127004935774371) (lf 127004935774371)) (lf 55531042054213) (lf 999920078253801626) (lf 110620845065368920025317422))))) (node (node (node (node (node (lf 548883) (lf 140203907735759) (lf 548883) (lf 548883)) (node (lf 127005338427555) (lf 3424597) (lf 127005338427555) (lf 127005338427555)) (lf 117111478853827) (lf 53332555816989)) (node (node (lf 117110136348821) (lf 17248886969) (lf 117110136348821) (lf 117110136348821)) (node (lf 4094042157) (lf 3252619) (lf 4094042157) (lf 4094042157)) (lf 8560262142083443769540) (lf 9371954918371161194702)) (node (node (lf 50031738740763) (lf 17249050849) (lf 50031738740763) (lf 50031738740763)) (node (lf 29140480991253) (lf 1490998) (lf 29140480991253) (lf 29140480991253)) (lf 8781650092566125297862) (lf 1062977070777794724)) (node (node (lf 88521357631641) (lf 3408169) (lf 88521357631641) (lf 88521357631641)) (node (lf 33539064504349) (lf 126458467762266) (lf 33539064504349) (lf 33539064504349)) (lf 122610110881991) (lf 13355938164705535475754))) (node (node (node (lf 630829) (lf 62129856946225) (lf 630829) (lf 630829)) (node (lf 57728185999397) (lf 3342685) (lf 57728185999397) (lf 57728185999397)) (lf 56629748359235) (lf 123709890977997)) (node (node (lf 87421443301523) (lf 1925307) (lf 87421443301523) (lf 87421443301523)) (node (lf 8707709976289488486564) (lf 3506559) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 129206375243971) (lf 106390194929469984315408416)) (node (node (lf 4093878299) (lf 3547567) (lf 4093878299) (lf 4093878299)) (node (lf 1499191) (lf 119859250413626) (lf 1499191) (lf 1499191)) (lf 132506252353741) (lf 131407143297191)) (node (node (lf 6644129827) (lf 3424565) (lf 6644129827) (lf 6644129827)) (node (lf 1135011022429913244) (lf 128658296356966) (lf 1135011022429913244) (lf 1135011022429913244)) (lf 53332287332425) (lf 68727060930661))) (node (node (node (lf 1812111379) (lf 132507057856721) (lf 1812111379) (lf 1812111379)) (node (lf 101716705222821) (lf 3424613) (lf 101716705222821) (lf 101716705222821)) (lf 127008023109831) (lf 9298167940976408625308)) (node (node (lf 18143619768341) (lf 141304224653533) (lf 18143619768341) (lf 18143619768341)) (node (lf 11745452199) (lf 138548666662936) (lf 11745452199) (lf 11745452199)) (lf 100344827939109294114947140) (lf 9445746397716005191840)) (node (node (lf 12684861589) (lf 3522835) (lf 12684861589) (lf 12684861589)) (node (lf 1515577) (lf 1966192) (lf 1515577) (lf 1515577)) (lf 51133264076883) (lf 62129453998121)) (node (node (lf 10773348923201055662114) (lf 3277117) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 140200551833775) (lf 123709622493385) (lf 132507057823917))) (node (node (node (lf 46731190509587) (lf 811059) (lf 46731190509587) (lf 46731190509587)) (node (lf 10994520702001000833058) (lf 3342701) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 99135754491495030974873608) (lf 69825364418639)) (node (node (lf 101715094462601) (lf 17249067199) (lf 101715094462601) (lf 101715094462601)) (node (lf 131953275027628) (lf 139649252048936) (lf 131953275027628) (lf 131953275027628)) (lf 6375989323) (lf 59930162520101)) (node (node (lf 10805829787) (lf 3244315) (lf 10805829787) (lf 10805829787)) (node (lf 34638710399027) (lf 125358553464916) (lf 34638710399027) (lf 34638710399027)) (lf 118761551593620) (lf 15638241449)) (node (node (lf 30239321546787) (lf 3490121) (lf 30239321546787) (lf 30239321546787)) (lf 13356277955) (lf 51133398278171) (lf 62129856897103)))) (node (node (node (node (lf 1597603) (lf 131407411994799) (lf 1597603) (lf 1597603)) (node (lf 1035923583082487970) (lf 3359063) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 125908377182403) (lf 68725718605901)) (node (node (lf 1237015) (lf 17181769912) (lf 1237015) (lf 1237015)) (node (lf 7315365933) (lf 3375485) (lf 7315365933) (lf 7315365933)) (lf 8560262142083443753096) (lf 9371954918370892693662)) (node (node (lf 87421711769747) (lf 3162371) (lf 87421711769747) (lf 87421711769747)) (node (lf 93091568007182266614972436) (lf 119858981978166) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 62128917192783) (lf 61029808365607)) (node (node (lf 88521290514584) (lf 3162411) (lf 88521290514584) (lf 88521290514584)) (node (lf 68723570810925) (lf 139652607492186) (lf 68723570810925) (lf 68723570810925)) (lf 122060287959238) (lf 15906726091))) (node (node (node (lf 1679533) (lf 111225898279995991999184944) (lf 1679533) (lf 1679533)) (node (lf 89464347826477860678582308) (lf 3375457) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 56630687883331) (lf 121510733455517)) (node (node (lf 118208171548823) (lf 70926889492573) (lf 118208171548823) (lf 118208171548823)) (node (lf 4228259887) (lf 100065759117336) (lf 4228259887) (lf 4228259887)) (lf 1053955576194228418) (lf 141302345490649)) (node (node (lf 6241394717) (lf 3195149) (lf 6241394717) (lf 6241394717)) (node (lf 93696104703966975552176150) (lf 128655343566906) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 1080987069898670284) (lf 1071984270166769830)) (node (node (lf 11476983971) (lf 3359031) (lf 11476983971) (lf 11476983971)) (node (lf 34638576148527) (lf 131957099724906) (lf 34638576148527) (lf 34638576148527)) (lf 12691792317210438565960) (lf 68727060930605))) (node (node (node (lf 5570224147) (lf 8892402629997261095088) (lf 5570224147) (lf 5570224147)) (node (lf 6789194545579406164104) (lf 3359079) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1035945575865442498) (lf 69825498701915)) (node (node (lf 18143619751945) (lf 2089087) (lf 18143619751945) (lf 18143619751945)) (node (lf 16040452263) (lf 102265856147496) (lf 16040452263) (lf 16040452263)) (lf 14832771277) (lf 6913040483)) (node (node (lf 1302559) (lf 3277077) (lf 1302559) (lf 1302559)) (node (lf 31339638497305) (lf 117661166649416) (lf 31339638497305) (lf 31339638497305)) (lf 102762974726248130400632900) (lf 128108608659657)) (node (node (lf 99517413499043) (lf 3178821) (lf 99517413499043) (lf 99517413499043)) (lf 1144019321196298398) (lf 119311307448473) (lf 139104127590573))) (node (node (node (lf 46732801155093) (lf 8389566549) (lf 46732801155093) (lf 46732801155093)) (node (lf 129204227498147) (lf 3375473) (lf 129204227498147) (lf 129204227498147)) (lf 114912455614661) (lf 123710025195727)) (node (node (lf 101715631349897) (lf 17114718431) (lf 101715631349897) (lf 101715631349897)) (node (lf 3959857203) (lf 109963242962996) (lf 3959857203) (lf 3959857203)) (lf 7449862223) (lf 107598382910851810972958756)) (node (node (lf 10671579287) (lf 3522847) (lf 10671579287) (lf 10671579287)) (node (lf 33539064487963) (lf 138552693194836) (lf 33539064487963) (lf 33539064487963)) (lf 52232775721043) (lf 15638012073)) (node (node (lf 56628540153895) (lf 3244363) (lf 56628540153895) (lf 56628540153895)) (lf 1613893) (lf 12765570287955625000986) (lf 69826438324327)))) (node (node (node (node (lf 145140366901257) (lf 9372026984762366017710) (lf 145140366901257) (lf 145140366901257)) (node (lf 1384489) (lf 3490135) (lf 1384489) (lf 1384489)) (lf 125908377247941) (lf 53332555767837)) (node (node (lf 30238650343447) (lf 2089213) (lf 30238650343447) (lf 30238650343447)) (node (lf 12684992683) (lf 3473789) (lf 12684992683) (lf 12684992683)) (lf 58829040083011) (lf 53332690051153)) (node (node (lf 120407060603027) (lf 3227907) (lf 120407060603027) (lf 120407060603027)) (node (lf 103916265447573) (lf 128655075131446) (lf 103916265447573) (lf 103916265447573)) (lf 62128917192777) (lf 108203214782563847118798886)) (node (node (lf 1335331) (lf 3309867) (lf 1335331) (lf 1335331)) (node (lf 103916399665325) (lf 131956428636256) (lf 103916399665325) (lf 103916399665325)) (lf 122060220711062) (lf 68727060930667))) (node (node (node (lf 647215) (lf 132507192107241) (lf 647215) (lf 647215)) (node (lf 89464347826477860678565896) (lf 3490145) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 12027736550504854511682) (lf 139103322218701)) (node (node (lf 118209782145171) (lf 14020102025498824769596) (lf 118209782145171) (lf 118209782145171)) (node (lf 7449468971) (lf 116558433779736) (lf 7449468971) (lf 7449468971)) (lf 5167996997) (lf 141302345474265)) (node (node (lf 85837127663781805736280084) (lf 3326221) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 105015777091735) (lf 1638472) (lf 105015777091735) (lf 105015777091735)) (lf 5704933443) (lf 57731273498697)) (node (node (lf 55528088969251) (lf 3506487) (lf 55528088969251) (lf 55528088969251)) (node (lf 69823216705567) (lf 139654083887216) (lf 69823216705567) (lf 69823216705567)) (lf 14564384981) (lf 132507057873125))) (node (node (node (lf 10134659219) (lf 974965) (lf 10134659219) (lf 10134659219)) (node (lf 8560118009301034107016) (lf 3506535) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 57729259987013) (lf 53332690001951)) (node (node (lf 84628054252200188107210772) (lf 14093889002893308969054) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 26941189365801) (lf 117659019165736) (lf 26941189365801) (lf 26941189365801)) (lf 15906611405) (lf 7181492323)) (node (node (lf 6375612447) (lf 3326231) (lf 6375612447) (lf 6375612447)) (node (lf 12416639145) (lf 126457259802696) (lf 12416639145) (lf 12416639145)) (lf 102762974726246480931749908) (lf 132506789404841)) (node (node (lf 125905692598437) (lf 3162439) (lf 125905692598437) (lf 125905692598437)) (lf 4765294659) (lf 15101272217) (lf 9298240007368015970476))) (node (node (node (lf 99516071190675) (lf 7852433461) (lf 99516071190675) (lf 99516071190675)) (node (lf 1053937981860438178) (lf 3482023) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 119311039013063) (lf 140202833862871)) (node (node (lf 7969822186296669536392) (lf 70927023841393) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 3691405347) (lf 123157382692916) (lf 3691405347) (lf 3691405347)) (lf 14966989007) (lf 130307766132933)) (node (node (lf 14966579351) (lf 3391779) (lf 14966579351) (lf 14966579351)) (node (lf 11584834534455804051482) (lf 125358687682646) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 47834326425623) (lf 61030211084331)) (node (node (lf 10847144912193109418018) (lf 3440975) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 55531042021443) (lf 14967087323) (lf 69826438324271)))) (node (node (node (node (lf 13423018121) (lf 9372022478413690945710) (lf 13423018121) (lf 13423018121)) (node (lf 31339370061863) (lf 3391835) (lf 31339370061863) (lf 31339370061863)) (lf 1026937276964839618) (lf 68725718556701)) (node (node (lf 47832447049751) (lf 2089195) (lf 47832447049751) (lf 47832447049751)) (node (lf 15906250925) (lf 3383707) (lf 15906250925) (lf 15906250925)) (lf 58829979607107) (lf 106390194929471084095537232)) (node (node (lf 981871590655615122) (lf 3416479) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 103366442524820) (lf 1523770) (lf 103366442524820) (lf 103366442524820)) (lf 123709085573321) (lf 108203214782563297027211302)) (node (node (lf 6644080675) (lf 3309873) (lf 6644080675) (lf 6644080675)) (node (lf 139100905971885) (lf 128658162139236) (lf 139100905971885) (lf 139100905971885)) (lf 48934106603545) (lf 59930565189709))) (node (node (node (lf 1695919) (lf 132507192074417) (lf 1695919) (lf 1695919)) (node (lf 101716705222823) (lf 3228003) (lf 101716705222823) (lf 101716705222823)) (lf 127008023060679) (lf 9298167940976811344076)) (node (node (lf 963870386017198226) (lf 17249050861) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 11879702699) (lf 125354526933016) (lf 11879702699) (lf 11879702699)) (lf 7315529805) (lf 141302345441489)) (node (node (lf 14832345243) (lf 3260687) (lf 14832345243) (lf 14832345243)) (node (lf 104465954168982) (lf 1835104) (lf 104465954168982) (lf 104465954168982)) (lf 5839151123) (lf 57731273269289)) (node (node (lf 55528357437477) (lf 3440955) (lf 55528357437477) (lf 55528357437477)) (lf 11732696719070832476190) (lf 123709622509721) (lf 130307900350669))) (node (node (node (lf 1220629) (lf 974947) (lf 1220629) (lf 1220629)) (node (lf 58827831877675) (lf 3391851) (lf 58827831877675) (lf 58827831877675)) (lf 44535120437257) (lf 69825364451415)) (node (node (lf 88520954929301) (lf 115457138711701987074490430) (lf 88520954929301) (lf 88520954929301)) (node (lf 1369121227842879528) (lf 126455112319016) (lf 1369121227842879528) (lf 1369121227842879528)) (lf 5436465223) (lf 7181459491)) (node (node (lf 4228112407) (lf 3490073) (lf 4228112407) (lf 4228112407)) (node (lf 12416622745) (lf 139651399532616) (lf 12416622745) (lf 12416622745)) (lf 119311307415701) (lf 16175145189)) (node (node (lf 1026915284316102818) (lf 3375433) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 5033746499) (lf 52233044189267) (lf 69826572574827))) (node (node (node (lf 117110136283283) (lf 7986798679) (lf 117110136283283) (lf 117110136283283)) (node (lf 3288703019) (lf 3424627) (lf 3288703019) (lf 3288703019)) (lf 119311039013061) (lf 122610245099727)) (node (node (lf 50029859676187) (lf 17249067261) (lf 50029859676187) (lf 50029859676187)) (node (lf 92484965266054652776169490) (lf 131953475846196) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 16040714443) (lf 129757943210180)) (node (node (lf 53328528793625) (lf 3162407) (lf 53328528793625) (lf 53328528793625)) (node (lf 12819325099) (lf 138552827412566) (lf 12819325099) (lf 12819325099)) (lf 103367511432038939215151126) (lf 61030076801099)) (node (node (lf 100617059377319) (lf 3244369) (lf 100617059377319) (lf 100617059377319)) (lf 55531042086981) (lf 1810525) (lf 132507192090855))))) (node (node (node (node (node (lf 141841429446674) (lf 140203907735727) (lf 141841429446674) (lf 141841429446674)) (node (lf 127005875298467) (lf 3473749) (lf 127005875298467) (lf 127005875298467)) (lf 125907571876035) (lf 51133398294605)) (node (node (lf 810733705035423890) (lf 17248755897) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 7315267629) (lf 3449251) (lf 7315267629) (lf 7315267629)) (lf 8560226109437932765320) (lf 8265145767599913156766)) (node (node (lf 50031738707987) (lf 141304224686305) (lf 50031738707987) (lf 50031738707987)) (node (lf 93089501971846011145191444) (lf 109963377180726) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 1712209) (lf 1892455)) (node (node (lf 123705863954589) (lf 3424553) (lf 123705863954589) (lf 123705863954589)) (node (lf 68723570860085) (lf 128657491050586) (lf 68723570860085) (lf 68723570860085)) (lf 122610110881943) (lf 13355929156955920744490))) (node (node (node (lf 147339658756124) (lf 62129722695761) (lf 147339658756124) (lf 147339658756124)) (node (lf 57727112224777) (lf 3277151) (lf 57727112224777) (lf 57727112224777)) (lf 47834058006599) (lf 123709890977949)) (node (node (lf 100615582834835) (lf 1794235) (lf 100615582834835) (lf 100615582834835)) (node (lf 1433647) (lf 3539327) (lf 1433647) (lf 1433647)) (lf 120410416439491) (lf 141302345490653)) (node (node (lf 6241361947) (lf 3383707) (lf 6241361947) (lf 6241361947)) (node (lf 30239992635415) (lf 123157785346106) (lf 30239992635415) (lf 30239992635415)) (lf 132506252353737) (lf 130857454854342)) (node (node (lf 87650737709102135901454371) (lf 3473717) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 1135011022429847708) (lf 131956831289446) (lf 1135011022429847708) (lf 1135011022429847708)) (lf 53332287332377) (lf 62129722662989))) (node (node (node (lf 3422724115) (lf 141303419314385) (lf 3422724115) (lf 3422724115)) (node (lf 128105521160357) (lf 3457381) (lf 128105521160357) (lf 128105521160357)) (lf 963883583378350274) (lf 1826911)) (node (node (lf 13745439023113) (lf 141304224653501) (lf 13745439023113) (lf 13745439023113)) (node (lf 12819226795) (lf 139648178307096) (lf 12819226795) (lf 12819226795)) (lf 13758980293) (lf 9445746397716005126304)) (node (node (lf 14832345237) (lf 3178773) (lf 14832345237) (lf 14832345237)) (node (lf 31339772813353) (lf 2064508) (lf 31339772813353) (lf 31339772813353)) (lf 48933972369429) (lf 13282160193960349040712)) (node (node (lf 95119098552483) (lf 3277119) (lf 95119098552483) (lf 95119098552483)) (lf 140200551833759) (lf 15101272277) (lf 139104396091597))) (node (node (node (lf 46732801122323) (lf 679987) (lf 46732801122323) (lf 46732801122323)) (node (lf 10994736874783114616866) (lf 3285391) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 99135754527523827993837576) (lf 69825364418591)) (node (node (lf 101715631349909) (lf 141304358887647) (lf 101715631349909) (lf 101715631349909)) (node (lf 131953275027624) (lf 100067638165556) (lf 131953275027624) (lf 131953275027624)) (lf 7449731147) (lf 59930430971973)) (node (node (lf 10805829783) (lf 3277083) (lf 10805829783) (lf 10805829783)) (node (lf 34638710399019) (lf 126458065109076) (lf 34638710399019) (lf 34638710399019)) (lf 120960574849172) (lf 128108474212521)) (node (node (lf 56627600613411) (lf 3539273) (lf 56627600613411) (lf 56627600613411)) (lf 13624713411) (lf 52232909905995) (lf 62129856897071)))) (node (node (node (node (lf 13020446866) (lf 140203773452495) (lf 13020446866) (lf 13020446866)) (node (lf 1035927981128999074) (lf 3408215) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 117111747322053) (lf 68725718605853)) (node (node (lf 17044108140563) (lf 17181638840) (lf 17044108140563) (lf 17044108140563)) (node (lf 90673421238059478307651620) (lf 3391869) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 1663051) (lf 9371950412022486253726)) (node (node (lf 102815008792731) (lf 3187075) (lf 102815008792731) (lf 102815008792731)) (node (lf 93091568025196665124454420) (lf 123157516910646) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 53331750395977) (lf 56631493189671)) (node (node (lf 123156108132508) (lf 3195179) (lf 123156108132508) (lf 123156108132508)) (node (lf 68723570810909) (lf 125359358771296) (lf 68723570810909) (lf 68723570810909)) (lf 122060287959190) (lf 1071986469458493610))) (node (node (node (lf 13691617436) (lf 111225898279995991998988336) (lf 13691617436) (lf 13691617436)) (node (lf 89464347790445215167578120) (lf 3408225) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 56630687948871) (lf 123709890928845)) (node (node (lf 118209782161559) (lf 70926889492541) (lf 118209782161559) (lf 118209782161559)) (node (lf 7449485359) (lf 102264782405656) (lf 7449485359) (lf 7449485359)) (lf 1053962173398221003) (lf 141302345490641)) (node (node (lf 4093878293) (lf 3244301) (lf 4093878293) (lf 4093878293)) (node (lf 93696104730989123407757334) (lf 131953878499386) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 1080987069898670280) (lf 130857387475110)) (node (node (lf 93469629776035) (lf 3408183) (lf 93469629776035) (lf 93469629776035)) (node (lf 34638576148511) (lf 138554169589866) (lf 34638576148511) (lf 34638576148511)) (lf 12691792317210438467608) (lf 68726792429645))) (node (node (node (lf 3422773267) (lf 9445818464107209818288) (lf 3422773267) (lf 3422773267)) (node (lf 8560081976655523119240) (lf 3408231) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1646665) (lf 53332690034719)) (node (node (lf 48930482233365) (lf 70927023726687) (lf 48930482233365) (lf 48930482233365)) (node (lf 16040583343) (lf 1376296) (lf 16040583343) (lf 16040583343)) (lf 15906513101) (lf 7181475939)) (node (node (lf 2214846491) (lf 3162391) (lf 2214846491) (lf 2214846491)) (node (lf 101717107974313) (lf 119860189937736) (lf 101717107974313) (lf 101717107974313)) (lf 102762089264516544363790356) (lf 128108608659625)) (node (node (lf 125905692565667) (lf 3195205) (lf 125905692565667) (lf 125905692565667)) (lf 1144019321196232862) (lf 14564368537) (lf 9298240007368016167116))) (node (node (node (lf 46732801187861) (lf 8389566517) (lf 46732801187861) (lf 46732801187861)) (node (lf 102816082649251) (lf 3408241) (lf 102816082649251) (lf 102816082649251)) (lf 119310502125765) (lf 140202833862875)) (node (node (lf 6789122479188201341064) (lf 17114718399) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3557187619) (lf 116560312827956) (lf 3557187619) (lf 3557187619)) (lf 100949364644900102929465414) (lf 107598678058756990325784612)) (node (node (lf 12819095707) (lf 3178785) (lf 12819095707) (lf 12819095707)) (node (lf 33539064422427) (lf 139652204838996) (lf 33539064422427) (lf 33539064422427)) (lf 48934106488855) (lf 8855486620552901755048)) (node (node (lf 56628003266595) (lf 3260747) (lf 56628003266595) (lf 56628003266595)) (lf 46734143692867) (lf 12765570287955624935450) (lf 61030076833871)))) (node (node (node (node (lf 145140367032329) (lf 8855513644349823500462) (lf 145140367032329) (lf 145140367032329)) (node (lf 26940786663461) (lf 3539287) (lf 26940786663461) (lf 26940786663461)) (lf 954875284611965122) (lf 68725987057741)) (node (node (lf 47830836387863) (lf 2072811) (lf 47830836387863) (lf 47830836387863)) (node (lf 15906218155) (lf 3506557) (lf 15906218155) (lf 15906218155)) (lf 58829979623499) (lf 53332690051105)) (node (node (lf 102815008776339) (lf 3260675) (lf 102815008776339) (lf 102815008776339)) (node (lf 101716973625493) (lf 131953610063926) (lf 101716973625493) (lf 101716973625493)) (lf 12396644407632502292552) (lf 108202919607636519910162470)) (node (node (lf 2617548835) (lf 3522861) (lf 2617548835) (lf 2617548835)) (node (lf 103916399665309) (lf 138553498501216) (lf 103916399665309) (lf 103916399665309)) (lf 1777753) (lf 62129722712141))) (node (node (node (lf 148439304618014) (lf 141303419363565) (lf 148439304618014) (lf 148439304618014)) (node (lf 97318121824421) (lf 3514795) (lf 97318121824421) (lf 97318121824421)) (lf 127007083520195) (lf 139103322218653)) (node (node (lf 118209782210711) (lf 14020102025498287898684) (lf 118209782210711) (lf 118209782210711)) (node (lf 4228243495) (lf 117657945423896) (lf 4228243495) (lf 4228243495)) (lf 7315497035) (lf 123709890961569)) (node (node (lf 10805813403) (lf 3162383) (lf 10805813403) (lf 10805813403)) (node (lf 101717107859607) (lf 1736788) (lf 101717107859607) (lf 101717107859607)) (lf 5704933395) (lf 57731273498665)) (node (node (lf 55528357404707) (lf 3522871) (lf 55528357404707) (lf 55528357404707)) (node (lf 69823216672815) (lf 139654889193596) (lf 69823216672815) (lf 69823216672815)) (lf 119311441764505) (lf 132507057873101))) (node (node (node (lf 10403094675) (lf 958563) (lf 10403094675) (lf 10403094675)) (node (lf 1400875) (lf 3539303) (lf 1400875) (lf 1400875)) (lf 40136939708425) (lf 69825498701903)) (node (node (lf 84628054252196339615170568) (lf 14093889002893308969022) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 62125695688749) (lf 119858042454056) (lf 62125695688749) (lf 62125695688749)) (lf 8707854109071898132676) (lf 6913024067)) (node (node (lf 2080595991) (lf 3375385) (lf 2080595991) (lf 2080595991)) (node (lf 12416639129) (lf 128656283091016) (lf 12416639129) (lf 12416639129)) (lf 102762974726248130400518164) (lf 15638257865)) (node (node (lf 125906229469349) (lf 3211591) (lf 125906229469349) (lf 125906229469349)) (lf 5033730115) (lf 14564270233) (lf 9298226494919463764140))) (node (node (node (lf 117108257235091) (lf 8523800679) (lf 117108257235091) (lf 117108257235091)) (node (lf 1053944579064430763) (lf 3506545) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 128107132035271) (lf 123710025162911)) (node (node (lf 7969822190145161576584) (lf 70927023841377) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 3691405331) (lf 125356405981236) (lf 3691405331) (lf 3691405331)) (lf 16040730831) (lf 130307766132901)) (node (node (lf 14966841503) (lf 3457315) (lf 14966841503) (lf 14966841503)) (node (lf 11584825526706189451290) (lf 126458199326806) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 52232641372183) (lf 59930565173323)) (node (node (lf 96218610196643) (lf 3457359) (lf 96218610196643) (lf 96218610196643)) (lf 46734412161093) (lf 14967070923) (lf 69826438291535)))) (node (node (node (node (lf 13423149193) (lf 1974385) (lf 13423149193) (lf 13423149193)) (node (lf 31339370061861) (lf 3440987) (lf 31339370061861) (lf 31339370061861)) (lf 1026937276964864197) (lf 105180088500219139439820828)) (node (node (lf 10256632915856673923090) (lf 2089179) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 12684992677) (lf 3408255) (lf 12684992677) (lf 12684992677)) (lf 12175256455500821782594) (lf 106390194929471084095537184)) (node (node (lf 1286173) (lf 3449251) (lf 1286173) (lf 1286173)) (node (lf 101167217803412) (lf 109963645616186) (lf 101167217803412) (lf 101167217803412)) (lf 132505178595529) (lf 131407277777095)) (node (node (lf 2886000675) (lf 3277107) (lf 2886000675) (lf 2886000675)) (node (lf 139100905971869) (lf 131956697071716) (lf 139100905971869) (lf 139100905971869)) (lf 53332287348809) (lf 59930565189677))) (node (node (node (lf 13825851550) (lf 141303419363537) (lf 13825851550) (lf 13825851550)) (node (lf 101716168335497) (lf 3342691) (lf 101716168335497) (lf 101716168335497)) (lf 118211393151171) (lf 9298167940976811344028)) (node (node (lf 963870386419859607) (lf 17249050845) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 11879702695) (lf 126454038577176) (lf 11879702695) (lf 11879702695)) (lf 6241755205) (lf 123709622460577)) (node (node (lf 10805813397) (lf 3293455) (lf 10805813397) (lf 10805813397)) (node (lf 101167352037526) (lf 1867876) (lf 101167352037526) (lf 101167352037526)) (lf 6107586627) (lf 62129454227529)) (node (node (lf 55528894308389) (lf 3506491) (lf 55528894308389) (lf 55528894308389)) (lf 105015911309487) (lf 14564384969) (lf 130307900350637))) (node (node (node (lf 29138736029715) (lf 974931) (lf 29138736029715) (lf 29138736029715)) (node (lf 32438747488291) (lf 3441003) (lf 32438747488291) (lf 32438747488291)) (lf 48933703852041) (lf 52232909938719)) (node (node (lf 101715094462613) (lf 14093884494345342271550) (lf 101715094462613) (lf 101715094462613)) (node (lf 1369155862660497452) (lf 128654135607336) (lf 1369155862660497452) (lf 1369155862660497452)) (lf 6376005711) (lf 106993846205060452603936802)) (node (node (lf 6375596055) (lf 3522841) (lf 6375596055) (lf 6375596055)) (node (lf 12416524441) (lf 117661971955796) (lf 12416524441) (lf 12416524441)) (lf 121510330671253) (lf 132506789388489)) (node (node (lf 1026919682631049378) (lf 3408201) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 5570617411) (lf 52233044189259) (lf 62129856929871))) (node (node (node (lf 99516339658901) (lf 7986798647) (lf 99516339658901) (lf 99516339658901)) (node (lf 3020251173) (lf 3473779) (lf 3020251173) (lf 3020251173)) (lf 128107132035269) (lf 122610245099679)) (node (node (lf 32437539397651) (lf 17249067249) (lf 32437539397651) (lf 32437539397651)) (node (lf 1482805) (lf 138550545711156) (lf 1482805) (lf 1482805)) (lf 14966972615) (lf 129757943210148)) (node (node (lf 53328528777241) (lf 3227943) (lf 53328528777241) (lf 53328528777241)) (node (lf 855787295844155546) (lf 139652339056726) (lf 855787295844155546) (lf 855787295844155546)) (lf 103367511405016791359471638) (lf 61030076801067)) (node (node (lf 127005338443943) (lf 3342673) (lf 127005338443943) (lf 127005338443943)) (lf 11953868503918762827842) (lf 53332555817045) (lf 140203907735783))))) (node (node (node (node (node (lf 1335443) (lf 140203773485287) (lf 1335443) (lf 1335443)) (node (lf 127005875364007) (lf 3490133) (lf 127005875364007) (lf 127005875364007)) (lf 117111747289283) (lf 68725718605909)) (node (node (lf 954848893111279762) (lf 15638143161) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 4094009381) (lf 3187075) (lf 4094009381) (lf 4094009381)) (lf 8560262138234951729288) (lf 9371954918371161194654)) (node (node (lf 10404224882845128286226) (lf 17248952545) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 93091568025198314593337380) (lf 116560447045686) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 53331750412361) (lf 61029942616163)) (node (node (lf 123705863954585) (lf 3457321) (lf 123705863954585) (lf 123705863954585)) (node (lf 68723570860077) (lf 131956025983066) (lf 68723570860077) (lf 68723570860077)) (lf 119311441649815) (lf 13355938164155175485482))) (node (node (node (lf 1417373) (lf 62129722499121) (lf 1417373) (lf 1417373)) (node (lf 57728186064937) (lf 3318163) (lf 57728186064937) (lf 57728186064937)) (lf 56630151028807) (lf 121510733455565)) (node (node (lf 118207768879251) (lf 1144052859522465978) (lf 118207768879251) (lf 118207768879251)) (node (lf 3288719403) (lf 92369177608216) (lf 3288719403) (lf 3288719403)) (lf 129206509461699) (lf 123710025212065)) (node (node (lf 2214830101) (lf 3227913) (lf 2214830101) (lf 2214830101)) (node (lf 93696104730989123407855654) (lf 125356808634426) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 1008921229322191048) (lf 130857454854310)) (node (node (lf 11208532131) (lf 3506485) (lf 11208532131) (lf 11208532131)) (node (lf 1135011022027194524) (lf 138553901154406) (lf 1135011022027194524) (lf 1135011022027194524)) (lf 48933972287513) (lf 62129722662957))) (node (node (node (lf 5570207763) (lf 9445818464107210014928) (lf 5570207763) (lf 5570207763)) (node (lf 128104447385737) (lf 3506533) (lf 128104447385737) (lf 128104447385737)) (lf 1035941177416278210) (lf 53332690034775)) (node (node (lf 18143619768329) (lf 141304224522429) (lf 18143619768329) (lf 18143619768329)) (node (lf 16040452267) (lf 98967321215016) (lf 16040452267) (lf 16040452267)) (lf 15906480331) (lf 9445746397715736690848)) (node (node (lf 14832607389) (lf 3195157) (lf 14832607389) (lf 14832607389)) (node (lf 31339772813337) (lf 2080894) (lf 31339772813337) (lf 31339772813337)) (lf 51132995624981) (lf 132506789404901)) (node (node (lf 99517145063587) (lf 3350935) (lf 99517145063587) (lf 99517145063587)) (lf 860289795624386718) (lf 123709622493337) (lf 139104396091565))) (node (node (node (lf 29139004497941) (lf 13651122103079349665842) (lf 29139004497941) (lf 29139004497941)) (node (lf 102816082665643) (lf 3309935) (lf 102816082665643) (lf 102816082665643)) (lf 99135754527527676485877768) (lf 105784551419033653416149022)) (node (node (lf 101715094446217) (lf 141304358887615) (lf 101715094446217) (lf 101715094446217)) (node (lf 131953275011240) (lf 102266661453876) (lf 131953275011240) (lf 131953275011240)) (lf 6375989319) (lf 107598678076773038304280644)) (node (node (lf 12819112095) (lf 3490077) (lf 12819112095) (lf 12819112095)) (node (lf 34638710399003) (lf 128657088397396) (lf 34638710399003) (lf 34638710399003)) (lf 990910679573102740) (lf 16175145161)) (node (node (lf 30239724216359) (lf 3162443) (lf 30239724216359) (lf 30239724216359)) (lf 13624729795) (lf 50033349713947) (lf 69826572574799)))) (node (node (node (node (lf 40134926082057) (lf 140203773452463) (lf 40134926082057) (lf 40134926082057)) (node (lf 1035927981531660455) (lf 3424599) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 125907840344261) (lf 53332555767885)) (node (node (lf 30238247673875) (lf 15571026104) (lf 30238247673875) (lf 30238247673875)) (node (lf 11879686315) (lf 3416479) (lf 11879686315) (lf 11879686315)) (lf 58829174317131) (lf 1843297)) (node (node (lf 120407194837147) (lf 3195139) (lf 120407194837147) (lf 120407194837147)) (node (lf 93091568025198314593222676) (lf 125356540198966) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 62127843418185) (lf 61029808136231)) (node (node (lf 123156108132504) (lf 3244331) (lf 123156108132504) (lf 123156108132504)) (node (lf 11658617006051033448476) (lf 126458870415456) (lf 11658617006051033448476) (lf 11658617006051033448476)) (lf 118761685827734) (lf 1941613))) (node (node (node (lf 385055) (lf 111225898279995991730552880) (lf 385055) (lf 385055)) (node (lf 89464347826474012186542088) (lf 3440993) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 12027664488512367419458) (lf 139103322218709)) (node (node (lf 100615985488019) (lf 14020102025498824900700) (lf 100615985488019) (lf 100615985488019)) (node (lf 3154468903) (lf 1245208) (lf 3154468903) (lf 3154468903)) (lf 1679437) (lf 141302345490593)) (node (node (lf 6241361941) (lf 3260685) (lf 6241361941) (lf 6241361941)) (node (lf 93696104730988573316399126) (lf 138550948364346) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 5839167571) (lf 1908841)) (node (node (lf 1351717) (lf 3424567) (lf 1351717) (lf 1351717)) (node (lf 69823216705591) (lf 139653681234026) (lf 69823216705591) (lf 69823216705591)) (lf 123709622509781) (lf 68726792429613))) (node (node (node (lf 5570256915) (lf 9445818464106941382832) (lf 5570256915) (lf 5570256915)) (node (lf 8560118005452542083208) (lf 3424615) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 44535120453701) (lf 53332690001999)) (node (node (lf 48929945329673) (lf 70927023726655) (lf 48929945329673) (lf 48929945329673)) (node (lf 8781505959783715651750) (lf 109962437656616) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 14832738501) (lf 6778806339)) (node (node (lf 2214846487) (lf 3211543) (lf 2214846487) (lf 2214846487)) (node (lf 101717107974297) (lf 123158724870216) (lf 101717107974297) (lf 101717107974297)) (lf 102762974726248130400632852) (lf 16175145191)) (node (node (lf 125906229436579) (lf 3227973) (lf 125906229436579) (lf 125906229436579)) (lf 1144019320927797406) (lf 15101272265) (lf 9298240007368016167084))) (node (node (node (lf 10182836931263069331474) (lf 7852564565) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 129204361715875) (lf 3441009) (lf 129204361715875) (lf 129204361715875)) (lf 128106595147973) (lf 123710025195679)) (node (node (lf 7969714099905612644488) (lf 1153061708313116862) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 3557187603) (lf 117659824472116) (lf 3557187603) (lf 3557187603)) (lf 14027448523) (lf 107598678076771388835266596)) (node (node (lf 14966579355) (lf 3211553) (lf 14966579355) (lf 14966579355)) (node (lf 34638576115739) (lf 119861129461846) (lf 34638576115739) (lf 34638576115739)) (lf 52232641470535) (lf 1925227)) (node (node (lf 56628540137507) (lf 3342667) (lf 56628540137507) (lf 56628540137507)) (lf 55530236715075) (lf 12765561280206010400794) (lf 61030076833839)))) (node (node (node (node (lf 110512261243017) (lf 9372026984762365821102) (lf 110512261243017) (lf 110512261243017)) (node (lf 31338833174565) (lf 3178841) (lf 31338833174565) (lf 31338833174565)) (lf 1026932878649893058) (lf 68725987057693)) (node (node (lf 47832447000599) (lf 2072795) (lf 47832447000599) (lf 47832447000599)) (node (lf 11879686309) (lf 3539325) (lf 11879686309) (lf 11879686309)) (lf 50033081278531) (lf 53332689952801)) (node (node (lf 120407194820755) (lf 3326211) (lf 120407194820755) (lf 120407194820755)) (node (lf 103915996881045) (lf 138550679928886) (lf 103915996881045) (lf 103915996881045)) (lf 12396716465226540220488) (lf 108203214755541699262988326)) (node (node (lf 2885984291) (lf 3178801) (lf 2885984291) (lf 2885984291)) (node (lf 139100906021037) (lf 139653010145376) (lf 139100906021037) (lf 139100906021037)) (lf 53332287348821) (lf 62129722712109))) (node (node (node (lf 1433759) (lf 132507192107217) (lf 1433759) (lf 1433759)) (node (lf 101716168335525) (lf 3162467) (lf 101716168335525) (lf 101716168335525)) (lf 118211393167559) (lf 139103053717709)) (node (node (lf 819742003801809042) (lf 14020088509751603462204) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 7449468967) (lf 119856968712216) (lf 7449468967) (lf 7449468967)) (lf 5436448837) (lf 141302345474257)) (node (node (lf 10537361557) (lf 3211535) (lf 10537361557) (lf 10537361557)) (node (lf 105015642742935) (lf 1753174) (lf 105015642742935) (lf 105015642742935)) (lf 6107619411) (lf 62129454243913)) (node (node (lf 55528894275619) (lf 3359035) (lf 55528894275619) (lf 55528894275619)) (lf 69823216672799) (lf 123709622509769) (lf 132507057873069))) (node (node (node (lf 10403111059) (lf 958547) (lf 10403111059) (lf 10403111059)) (node (lf 32438747504683) (lf 3309929) (lf 32438747504683) (lf 32438747504683)) (lf 48933703852103) (lf 69825498701855)) (node (node (lf 84628054252200188107210760) (lf 14093889002893308837950) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 62125695688745) (lf 123156577386536) (lf 62125695688745) (lf 62125695688745)) (lf 1695823) (lf 6913024035)) (node (node (lf 4228112411) (lf 3408153) (lf 4228112411) (lf 4228112411)) (node (lf 101716973658265) (lf 131954818023496) (lf 101716973658265) (lf 101716973658265)) (lf 121510599237829) (lf 15638257833)) (node (node (lf 125906229502117) (lf 3227975) (lf 125906229502117) (lf 125906229502117)) (lf 5570601027) (lf 8265118743802991411352) (lf 1957999))) (node (node (node (lf 99516339626131) (lf 8523800663) (lf 99516339626131) (lf 99516339626131)) (node (lf 1053944578930204834) (lf 3359091) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 119310502125705) (lf 140202833862863)) (node (node (lf 7969822190145161560200) (lf 70927023743073) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 3959840803) (lf 126455917625396) (lf 3959840803) (lf 3959840803)) (lf 13893198023) (lf 128108474179749)) (node (node (lf 8191210140627843104918) (lf 3178789) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 11584834533905444192282) (lf 128657222615126) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 103367511432038939215151174) (lf 59930565173291)) (node (node (lf 100616656707747) (lf 3178833) (lf 100616656707747) (lf 100616656707747)) (lf 55530505183301) (lf 14967070875) (lf 69826438291503)))) (node (node (node (node (lf 368669) (lf 62129856946281) (lf 368669) (lf 368669)) (node (lf 26940786647049) (lf 3490139) (lf 26940786647049) (lf 26940786647049)) (lf 1630279) (lf 105181121531399715726917660)) (node (node (lf 10256777031044749778962) (lf 2089147) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 15906218149) (lf 3441023) (lf 15906218149) (lf 15906218149)) (lf 12175328513094859710530) (lf 106390194929471084095471648)) (node (node (lf 2214830107) (lf 3482023) (lf 2214830107) (lf 2214830107)) (node (lf 103366241058964) (lf 116560715481146) (lf 103366241058964) (lf 103366241058964)) (lf 132506252353743) (lf 131407277777063)) (node (node (lf 3422871587) (lf 3375413) (lf 3422871587) (lf 3422871587)) (node (lf 851282596235411612) (lf 138553766936676) (lf 851282596235411612) (lf 851282596235411612)) (lf 53332287348761) (lf 68726792478797))) (node (node (node (lf 1204243) (lf 141303419363505) (lf 1204243) (lf 1204243)) (node (lf 128105521160359) (lf 3375461) (lf 128105521160359) (lf 128105521160359)) (lf 127007486173379) (lf 9298167940976811278492)) (node (node (lf 963870386419851410) (lf 17249050813) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12819243183) (lf 128653061865496) (lf 12819243183) (lf 12819243183)) (lf 7315497029) (lf 9445746397716005191888)) (node (node (lf 12684894365) (lf 3326223) (lf 12684894365) (lf 12684894365)) (node (lf 855785096552431766) (lf 1884262) (lf 855785096552431766) (lf 855785096552431766)) (lf 6107586579) (lf 62129454227497)) (node (node (lf 55528894341157) (lf 3522875) (lf 55528894341157) (lf 55528894341157)) (lf 105015911309471) (lf 119311441666201) (lf 139104396091621))) (node (node (node (lf 46730922074131) (lf 974899) (lf 46730922074131) (lf 46730922074131)) (node (lf 58827831894059) (lf 3457387) (lf 58827831894059) (lf 58827831894059)) (lf 99135754527527676485877828) (lf 69825364451407)) (node (node (lf 119307280507029) (lf 17249067247) (lf 119307280507029) (lf 119307280507029)) (node (lf 132503030849705) (lf 131952670539816) (lf 132503030849705) (lf 132503030849705)) (lf 7449747535) (lf 1876069)) (node (node (lf 6375858207) (lf 3162395) (lf 6375858207) (lf 6375858207)) (node (lf 833265998702641304) (lf 119860995244116) (lf 833265998702641304) (lf 833265998702641304)) (lf 120960776315076) (lf 132506789388457)) (node (node (lf 1026919682631073957) (lf 3424585) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 6644359235) (lf 52233044189211) (lf 62129856929839))) (node (node (node (lf 117108525703317) (lf 7986667575) (lf 117108525703317) (lf 117108525703317)) (node (lf 7315234859) (lf 3506547) (lf 7315234859) (lf 7315234859)) (lf 128107668906181) (lf 140202699579599)) (node (node (lf 50029725442067) (lf 17249067233) (lf 50029725442067) (lf 50029725442067)) (node (lf 33538661834789) (lf 139650057355316) (lf 33538661834789) (lf 33538661834789)) (lf 16040714439) (lf 127558718357668)) (node (node (lf 1297054836638056472) (lf 3309863) (lf 1297054836638056472) (lf 1297054836638056472)) (node (lf 1548349) (lf 123159932829786) (lf 1548349) (lf 1548349)) (lf 103367511432038939215052822) (lf 61030076604459)) (node (node (lf 127005875314855) (lf 3375445) (lf 127005875314855) (lf 127005875314855)) (lf 11953940561512800755778) (lf 53332555817037) (lf 132507192058063))))))
set_option maxRecDepth 524288 in
private def p1822003 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x7ac4338713123629e26bcc3271aef2a7c4d7ca85135d35d654f8a4f950a293a6b9c05b0aa535c65098a35136535be5068a8f14f135b643d852f08520fe42bb8be30a9533066608d5a941721fc5054d6b90e6349a505c0970af524964ff887f012e2494505857a9ac7358c1844d6987f2152a6b3c8f9115d3596297854a9ac732fc4cf4d618fb6234a6afc41f090932ce36687910fb623dc65986e89abb0d644454d5b8a5e153a6acc17b0d41355e10287289aab1fac3884d538ca2234a6a8c51311f220c26a7c8b7123b24745214d4d86a20c626a5c5131051352621487169a8f1fac3894d4587ee1b9a6a1c3ef084211926a0c799116134fe0f587169a7b184c299853517a534ee366879b07f61b9a69cc74f1202222a4aac9ab1536255269bc05b063934d617888669a6715f422a80d4921f2a244874bdd97ba00d2698c09706552f2e2148513105229ac54d887b179534be3c38783096a1272696c0670611319e0358c669a570784389492992520092694c6450d89349e2978d2580d6153a691c3f90dcd243662386e6921724344854d21885215da68fc06b061134761fc8d1b8dce29142a54a67806a1fe449e8a2714cd346612d82610bd617a40808105093612545e949e7950e279a1d1c3e5098a106a1d0c3a3004e0e8268bc1a7066a0c7268ac8b31516249454c8bc89a2707fc1284d11899a132437d4d0f9002080c3934ce38886338a686c10f0bf1342e26784149a13110468287250b2620043ff8d07816a00f2682c00b0882340e3928d018e5220041044cff99fe2d3c2dc8b4a99ff16f42e78b7099fb133c20d4cf399e633f4567873f16a133f63a1873d15b133ee400884e99f32dcc3988b7499ef2d6c3a08ba099e733cc5ce4cf58696003c06c4cf396ae1d0456f4cf194b22d4c3a08ada94b31ccc39a8ace8bcb22dc545892514b229dc3c085e510cd17462e886c699df10e43924ccb8ffa1c924d0cccb134133b62da858e99d71d443934ce983c208ba673c8510582211a672c29f0059278653989e099c71ffc3924ce18f1e1bea66fc6af01e933763fe872699b70ebc6494cd9853a00b266bc35b111933561ad888a99a728fc3f0892515322372668c1e10679333e4578ccd986a2a2a665ca8f1305332654d8a3e998f19446498cc5984a15da661ca85141d33065f18576997f2a6c5054cbd97c2234a65dc29d063932e66088a3e877300d41dc89c5927629944e24cb788521c424a6c94d150e25b226fc4dd09bd24fe5148919806a246449f4cb5870a0dca659cca711a532c65258a9b13b532be63e8468940328045478a2c995b0f8c2234cab90ea1fd44694ca986a2223a4c4c7c10059248e4918988930b2a144c24ca7986a28fa652c17505920f32651cc9d116532866238c0c993f104437d4c7b8f8a31ea64ec91d1345326e48e8a0299331f8464bc6cb0e211bc636587168dd71bac42a86f0992b07fc3934c938ca221dc46b4c919482260a647c43b0e4932364698c8b986a28aa644cc8112ad321e164803c97c32f8454c4c858e9e2222641c3511119270635084df89be234a1c8c9c10721320654789a098ff19a42c64c7d93ba29065478a4098f71f1c0164c79979a26024adca3512b531de3b3888898eb1fac38d495f950e257a639c76b187131c60ba83ce8aab235c27588d48a9b153442b855498df00d4084893712c32a244b04c6d8aee13a44694c6b94a21c5a634c4130059319e297855098cb0d4419d4987934a08bc48fc91f130d318e3e5802c951b2a3c5464c61986a267a62fc5b3111d31762d9888c98b716f44444c59979a267a48dc91b1499315e32588d698ab19142c64c538ce61632628c67d0b25313e3eb8726989b0c2c4d4c9231351312e1a6833c924324845034c4992062232623c551148b29145398a04988b0c2c621ca07188328d44d34c3f93ba30f65478a00987730d44ed4c3986b2223a61bcbe9134930d654d8a9898671804459497d884e1c42187ca8312f90c161828859061d30c61b889b7924a26da617c43b183930b63a4888893c724844f14c2b8b922222614c42d0aee13ac3884c278aee2374612ca0f150a2a7a611c43b0e51308601a843313af24e454189d68cb321ec29b8659085a15da60fc3c5078600f260ec5b10b1d306e1a8833c9833241c4444c1788761d543944c1592ca2646532899098270bac1c2830698232a6c5254c0f899e00b2606c86f07f21bb2605c6cb0dd1302647f85d31119301e2988866980b16cc2c64263854e098a601c9e7150e272a600c6ff0dfa13443e1802c97ff1bfc37e84d108292fce27f8bf297fb1b343c8878297f707e43ab872897f31b343cc878097ef2a2c5faca9b14b12fce166803c97e3026c04c8bea97df2ae40358af297db26c4528ca7314a12fae0f781f117832f040024be9923e29125f3c09706512f960f5832697c7282c5f0c92513fd2f4638086fb0ec607621ccc005037e2f421cbc399072e00b25efc4c700592f7649b8bdb804a2446488892a97b31f64389490b921600125ebc06517ab01b45e9c00517a300944858a8712512f3e543890a979b2a6c4d54bcb94961c425e4c879075e23525e3c43b0b152f161fc8b4e978721ec38844a5894a0fa25e0c035121e2a2449b4bbf926e00d248ec91d15212ef6056858e977707fc3944bb98102158a5dbc1370059) (ReplayFast.packedGroup 6 0x27ce5478a1a93732a3c4dc4973953625ca4e4ca9b14310a364e4828c82c327240b04051939201424dfc9c9137d25764e4895c826728d40994933946a24ca4f8ca35143d267651a8a1289db29cc27644c394e6130a0d2ca730349219e5408866932b29fc433497594f6219a4b9ca7710cd25ae53e88668dbb28e436e4969946e1b724b3ca3d0db9250e51d86dc89db27d4276494193e613b2261c9f109850bee4ce82fa851b265414641a592ea069249ec973034905864b58160927725a40b0413392ce04ca028c94300a124ce4a08050806b24f401a492f927600d2012c933004924b64968024922f24bc0124005922e001248ac9150009244e48980049b7721f46dd4de58e62379275dc6cd180d0eee3f083ba9b3f21dc6cf4e5d90f639726f4c7a31bd1382e4388e0a9bf721bc6fd4e058d96381268ec7331a3930a643d8c289c7f217c71f4ddb8e6e376a6b6c86f1ad93a664368e989d3b21e474e4e4590f23912751c86d1d4538be47c8e2e9c8321fc7204eb990ee354a64cc875193135064348d4098eb1b4c63a4e7b86ba39ea72bc7311cad39be1ae8e6e9b4f21b46d34cc98e6a332269dc86f1a75304e4368c129c531d846c1426384f6098a704c4c51c11389e7148e269d6f1d8c4474eb5851e0b8a759c02b074d3ac6221872c9d5f212427a88509d5b113c4144ea187c61ca252fca7314bd296e61a88d293472a144d14937951e296a495cea30fe200d449b8a8912563a843d0879f00493aae20787029d53017406947b58f6a1edc0164935926a00d2753c29504e536362148d8c9d4b119c23483d308013a8e30b838d11653a8645888af071a0e2c30a80249d3f0ae415b83269d3b0edc74dc65711ad3a66033838d06113a5e09783089263009451389309d2b196c29b85769d2721843734e918f2622c2747c60116bd367e47985131b3e354a538ca7114e628c2746c2e910fe025c1a3832b1ae215fa745ca8d14193a266b08e87999a36ca742c6cb16c5243e48780049d070b6c488c025122226624e7ca83139d3a0602d83089cff27e44e6ca891399283e5428a0f0af539f63c88b669cf71dac2ea88909cf3015409b80889cef141420f84889ceb1f5c739c41f0e4939c654c882a9cdf005c2ea80f49cdb18044574e6b812e2aca734c00700ae0df44518272938b21f40f786d70e250eee3f187e5006a27141dd4e67898e1f4a732c76b0b7a2242731c7eb11a5397672e87109cc31d8c4454d9d9052292e6ce8a4a9cbf14dc5af4e5d90c215f272dc82b116239665468a6c9313103c37d47cf8f8626223e6c7cd00561f3a4e9ca8713a5395e36588750fc21c4a72ac1ff0671394e17883af06e539465e48b029c9f393c43c887f16f9393e5848877163139365d4887716e9392e10283409c9300a401387d09b7f216442b8853012e36fc72043cb82e205d460243c9879600dc1e44e47952228bc30b88b302521a72722c3b70cca235a721cd9f1791390604b85a10af938fe4318e3d9bbe235271dc44509e213fc4254e3986fa228c16382729c6f18e431b802c8c6718cc31a802c873f00a4015839e9c6b0d540568e3501ea11e42c74e35827a06340b4858c9c6705d41e64e3191fa2222717c5130fb21cdc3c988289c5b165c6b24e2b863a0c640a180869c5322744528b309c4f2e2c44f8b229c4b13342934d1d8d963472711c7691ab9346e29885a31a3529e653c88669c431d6c59e4e1f8a9630fc2324df790fa07ac6fb87109c3b0fe45994e1b8d0219fc01e4e19963e2c745928b231c2f168c70ac5311ad131de2de8c769c2704e40164e1185d60ba45804e0f90e621c45b14c0787f2301c3738be914f9382e0de8e0b1991383636586cd174535be43f8d359a6a35bc5054c91992208ba49aca871269382e61b83069c130f942554e078b922d32702c71119721b9a701c8671ade15da700c5b30ac137fe01a809d127629944a84dfd85d60c1a6fdc54b148a1bb26ebc87b1bad37e66ea85769bef2fb41934df585d22f9a6f9c799115d37c639886e69bdf21ac3d183f91bdb22bc6f5cc9b0a95280e5428a028aeb15d42334de990d223e439e88af1bcf24743744a43950a290a4acca8512b1377e6ef8aa09bcb1e8c64c8da1115d277e54289de9bc716c45e34de1935e0ca24dac9c91369377e52887109bbb002422080b70b25376e36587a31a4537660de830a9baf15dc3888dd594a228426e9c73110ea32646ba88d69af716746bd4dd19aea234a6e7c3a9067137363a487269b97107c2bb4dc9954220bc6e3ca7314e131060ea874d0dfd281e5038c41061137163c88dbc9b871f842148dc1998a234a6dfcd71065136f636686e89b770ca45f88326927324e401a4db98e8e1bea6dbc7d7109936d66bb8328946728d45194db38f2622ba6d8c8af1b5f2fdc3c14dad88161bec38e83e89b57369434e4da98f1e1bf26d3c3851165369665f8a2a979f00145e7896c9b471f844694da198222a2a6cfc82915332a646ceca9b14d5366e04080f69b3333344594d97999a234a6cac69d1166364e5468a2c9b230d5407a4d8f8fb2363636987109b17016c6c54ced815a33b26c5c3eb0ac5332643881bd181526ae66489aa9b13170466b4d87842a20aa4ebc9d70069361621d87550b7a12226c1c5bd111d3606035830a9aff07ac3894d7d8b4635ee289869a9237)) (q (ReplayFast.packedGroup 6 0x14dc59d859d0b3e2d1c1758f431d9e2a7c4ba86cb167e38645994f43911a0d545574f359e6a2cea7a0caaf1e7f173479ec35511193cd679a8ae89e7304145e94f35959a3ce417585371e6a27d454e8f3b91ae2d1a79cc1bd05d614dc2a08f3512e626544fa8e031456267c4ce89f1153a15ec5a38f1b82b60ec446984e9125e24d44a589711e6e17ac34e81011e353cde17586030bfe24a41c0830d1bfa01041a580709e6b2d143668f33912a2d0278dc36702fe0d2c6fe4ef78b9238663aa8888929b3bdc1d48e191636253478d8b3b0c8e2ce2797ca330aee3c9e790869a929b253459a8b370b2e224c5ca494d929a224c5cf4f2387fe00144e84f2187be136c2a7854b00ca113c25b8f20929b2cd44a68f1b91262dea4a6c94d16713c2e4da8326929b2cec574894d11262b8270ccf0b1c313c3e17589f49c333bc45928b1f16622c9c5738b23164217f42cb88d71e5e14c454f8c3d13e6330c70c8e2d1ab617ac2f4844d07e601b40328f329e172cd47788b37167214bc7858b8d15ea2e842fe859705d6235c54f8a9d1546280c661897513e628cc2a58d5b0aee0f7c2f4869b0966113c0328f229e173c6c2978f0b15fe2b1c57988d70bfa2a7c54e8aa31406330c4f98a330a96356c2bb857b0bd21a741fc83fb07e6049c0208f269e173c2c46b8b97129a2b8a785c2eb0a5e2a7c54e8a03198625d44f985771e1e17f42f484e11e153c3e7878b949def3bdc47787d71126226c5b58b2f17122e5457e8b7b15c22e7c5d685310bfa191c2cb81bd0d9a253443d8ba70ffa2ec439f87910dd228fc78ac9c917ea34643c14ef79de23c545928b1f16622c9c5738b23164217f429888770b2e3cbc61e89f31c32152c6ad85eb0bd211341f9806d00ca3ccc4ce8cbf154628ac46b88d30d3a054427282b91dee041a799c5770af63c940aa89f5020e3cc6176891312c53cbe58f8b250b2e21dc59185310bfa28345168a9d0aee15ec34d869d11ae234c26d814f0572246449789d913fa259479885eb143a280c70c854b1e5e11341fd87e10a2d3cc60a78049023e041a797cb1f164614c459285fd1c32152c22683f308613c567958f149e5b2e8443b8b729e572cdc43b8b469e530d544454f159e2a2ba2793ca4109c23c944fa82f712263c344f5892d0e6a127c3ce8a3c9e4b1b2c3688f0c9e2b2cd478a8b3c9e471384790c3ff1396274c48586d708613c7e2bb857b09c2113c34d8a2b186a235c75e8f1d876237fa78acb39159a3c5459b8f1b8b2e2cea78ccebd1e2f27d454e4f159de22cdc4a68b3a9e1f0bac4fa86cd1dfb22545c8494d8a620bac2fe8f0f141a28b42bb857b0d361a7426d814f1dfa0d141a5894d0bd628745018f0b12e925360a78101020a05fc4a6809c9dfb136c0de85311e2a1b3c3688f0b13fe28244e489a90bd617a46fe8101020a12c477e4f0b8da21b3c365854b1ab60fe40328f0a9e2b06f429882eb12ea26544338a1d124226a42f585e91ab637f408084b100d60e04789c17f1e23245c4b84f0f8bfa14c41758c3d13e627d42a58d5b0bd617a436586cf0da21b341fc83fb00da01ac03281031e1a15dc65f8a2b0d361a7426c89ed82fe127c4f689709e1b1384785c4311e1300144ec4f0785d630f464089f5061637f436786d100da01941c0890b1252183c782c3fb0a953c0e578864715dd3c065b08b5f0c8e2d7277ac6cf1de93bfe55c8ef9156d3bf61c08bd29df725b40bf4ef98a6217f434d869d09be24bc4b8817f023e049c2f5854f1406287277bc961177d3bd63688bc09de33bc47798b7f0cb62dc2779c64b0ca22dba778cb9716fa191c5c54eef85e20c9a776c56307c6163a775c4f309fa1222774cacd0e7e2d0a773c5110a162f72772c0970afd3b8e5898799161d3b860b7811a9dbf0b1c16581ac9dbb080c3964edb89fa13e41f44ed995822af47178ab09daf2ab475e8aaa9a8f1b4c43a8d469dab2e443008b849da73b3c58d4ed1875e2c0a767cebd16053b167628ecd975e1e645d04ecb9d7a3b2658a8d6116253b1e3ec87809d8b2ebc75f8ba09d873834760c7990dcd3afe36686e69d6b3ad45d5879917393af643c83af11ad3aee289800f08cd34fe5d08ae317522c64365887d1a7d1a1e01b868a8d071a1c01c86829d7305cc05c4eb58f261e8c5cd4e35971a18045c04e0b961e2a1c5724de5956e025c5854ddb9a3a18fc2af4d6d8816003268ec563028a157a64cc0b306752a060038a8098eb369c45787a315e92a6e1c287a3150e32744584a8f80520462544c6cb03d627d438b85738ae60caa532c1a914c92a1e0de8c12950b1cc456d4a83961e0d5455d4a8180f629fe18e831b053a076a53ec4170abd29ee2e48a798eaa223a2e5c5cb111e02b471a8c1d01e611c42b14a778b9229ce3b0888e94cb0a440ec4a3d8376302a51dc8f31bc928e64378eba946f1cd47054a3590de3472513c86b1bb5287e2cc8d6c943723d475c4a198e623262509c87518e9271e15d8eb4804b271c0124005938e00124a9c9c712a500d65138034925f2994497491794ca245a48aca65122927b653289ec92872a0c4a149139506244a4bcca8312f125265418948924f2a0c49346dd95121b724f4ca8913d12636544898c928f2a244a34969950e25a24c5ca87131525ee543897a92eb2a144ba49f5951e29e249eca8f1279) (ReplayFast.packedGroup 6 0x1e1e3c184b50f0d3f564b0898d04ca0dd402181089fa71ef43804fd1801e11a27e7c7470df93f360bf869e9f9706f4375494d929a3f2644b8b4498df0acc6374f5980863d627e3cf7d06e525364a68ae89f8b1b5436b8bc09f871fec392494d929a2cea7e0c7db17913df64df8aa49dff1d243ad8b8f0fc22e4a4a6cb471efa253477f8acc9e0f0c2c2a4c8610a921bb277fcb451e0e3ec477f4fbb8fc22f2277fcb3911a6235c1d883b305d60d8459a85310bfa3f041b38fbb0b2a170477f8895145e28b455f897513e61dec2f443678bfa14c4175834b00d63ed44ff8a09139226a42f5836706113f060de8fc10b2a17042de8fc31dfe2ac451783f91406152a7e1c34b05a53f06446834305a631167a18ed285a701ac6228fb4851b0f8454e89f3154a346436d849509321dd4487890b12522efc1c081b905a60a32783cfb11e0e2ce27bcc5330a6a242a783ca9f14063c1c7bc8b350a6217f47da8fbb0b82225455f4fbb91123d0c7dccf6d1ed22c0a7c5cd7d15813de654f8a031f16165454e82eb1f462a8c51989f3166a14c42fe89750bd63ed434e86db020204147bc4f8b85d6222459a85311e6e3db67c58b3c9e0f2a7c5018fb91e0e0d0c1a5888d0b2a17042de8ab3156214c42fe8d689e0f06f41758fbb153e280c4308f070b2a17047b64f07953a2cd43658861167e3c1c70c8fbf8b462cca7dec5130b521a6a7ddca9d13ea14c444a8b669f732a7417586cd13ea3ede2988b349f6b16946924fb380d62a9a7becb3b1efa2ba27d5c53f12253df67be8faa9f63192c59c443387a610ca7d5cf3316893df65668b471efa25341758fab0c8a192c5c086cd037a16cc7d6858b111a1cbc20f83431f5229345368d551706378c6428b4d170e1e447d7c5130fb620a27d5cfab0e5e3eb62d988889f572cf40de8cb31f562a7446987eb0b662d0c6428b3e9f572cf47d5834318b93eae0de86cd05d616cc7d4445188a2113c34d4fa9948232043768d8b06153e9e2da8fa5815a16327d1c6d90a7a27d20d2ca5105d61b4c4fa853f0a7a3e8438987ef1272244c13081b103493e860f481e517813e7e2ff8f9d8a1a1a6a7cdc6ff0df60a7c0ec4f999a22149a7cbc0ad067506561198231032a07ca7bec94d168a3df45a38f959672192c59d4f7d9efa2ba27c7c1eb1a8d3df659d8b471efa16cc44487611f1e3e2a7c9c53f0a7a3e460818bc09f1f2b347b48b330b523e367a18b029f171d2459f4f7d968e0bac2d988890e921d6c6ab8a9f1546268c5198f7d0bf62cec3b0875b1f131a6c7c3cb330a262d0a7c2cbab0a262d527c1c49f1f03279c4944f7f8e921d6c7af851317493df62d9888d0686222478fce010abe016c379830906fe23226abcf5511a525364a68d571e3e2d12797c5970a5e2a7c5518a0319863cbc4ba4f7b9402152a78fcb471e3e2cda7bcc915020625c40bf4f738fc232346be4f1f9de23c7c57488951de20bac7b985951ed638647bc852f0b2e2e4479b8b8e9ef32d7c5b28b670a6e3cda7b9cb391ee62cea7bbc55106163dd61f581af0dfd3dce17588951de214dc7b98f3716813dce29b8ef11ee62cfc70c85d51eea283461e8f6c9eeb2cfc29b8577083e3d443eb88d3153e280c7b6caaf1eda2cd27b9c3611ee6267455188891116175c1aa8ed29ee714dc2bb841f167e3d44394888911160b2c2eb83551ee308247b2c00b034e2ffa78fc75b0ec23dac78f8aed15e62bc47b28afb15d614bc2fe85771edf36946bd4f6b9ed62d842cc8b4e9ed7165c2ce8b489e3f1d843a4875b1e3e2d7c5a68b87170614bc6e14f27984a234a78fc7610e921d6c29b8f1f17262e3c6e18b4e9e3f14dc17587610eb61b7c78f8f6b1e4e15da7b5ca0d133a30f455188d30fc23dac5b48f6d80d617f42a74f278a6e10a45a48b570bfa1f844698a9f1546280c4ba8a331e4d3dae4ce8cbf154628ac46b88d307660ec43f08ef916d13c7e29b87490eb62d947af8ba50bfa35f45178a2d1406330c4f9854f0a9617ac2f4806b00ca040c78f4d57929a355c5a24f699d7a0ebc1a28f6783d63d9a6abcb471aae2ba27b3cd771ddd3d963a4876115ee10a45754f638852375a6abcb3b1de2355c59b85950b3a167c1758f431d9e2a7c4d78acd16663b445818e19068a0c9c7b0c1eb167d3d7e3a4876116a5355e7788b371aae2ce27acc10900e225244b14f4f875e0ca26abcd5715993cde36987eb13ea3c6e54e88d29aaf3c6c79986d30db21b6c7ac87491112222c2e685c91e6e1efc7a786fb0816155c464829d06be07640d38d570e4e3d7627f84449e6f1dbc29b8f370aee26745518f5b9ac22d0a79bc7490a6e150420f8f510e521f5c16588d3102e2a7c55184d709f6268c6618a331e9215ec7ad8f3716853d6e01f8099012200341028aaa9eb33c6c7abc6d3167d3c6e29b82eb0a82380c4fa8973132a107c5068a2d153a267c4f8857b11ae234c78d87d7035e3d447a78f55967e3d4e3f08b429ea31d243924f4f8f7e3d363ad86fc9e6f001448589d9128a10c46bd86030bfe3cdc0dc89289e971efc37d4f4988160fa24a6c94d16793cd616b882e929b1a0c1b08f3512993d1e1d983b117b93cd67788b371e6a2ce2488c91105b93d163a7888a9e6b3cd42ca85371e8a2bcc2ce859f15d62aa470c8af70d963cf457f8ae51d9e0bc478b4f458b2a))) (q (q (ReplayFast.packedGroup 6 0x167c2d488d30bb2013c3f3850d966e2ccc63b8b42818f0ebc46985d9009e32ac3f38f43162a321458840138bb2031c009838505d6268c184805d1d3237f40d88a871fe626141d883b30eee2a4c5458a9514be26dc61a8a330926234c286904312520dd44c590531269143646983b1075e0ecc17583850c2a401434e869b006a2efc0658ee70a1a25fc4cd8a5720a23f52249c3b107660bac1c2865511a224e45df891317b63f54249879f0db21e023bbc38505d6268c184805d1d32016c5438ff31bfa0ec41d98da71162185482189291262412c49a8a610caa1ddc1ba89bf154a234c49587e70f611dde4d18e990c2a24a44c585fb036206844ba85390d2b2cd47008b368027268c1c282eb06120ebc2ec8695152a28cc0098617024e1a74322865120b21c2c3a2cf431da11c2e2d985cd1569004e34a8a9514662a2c61a89b713463fcc1d883af0766004c32a900509be1854383cf130d41004e1c289a31bfa06c454382eb06123fcc4c2892f006a24e45df894b12e225fc4cd8a57124e2f6c7ea807102fe185402386a312ea3b9c28686d305ba004c3a24695870a268c6fe81b105d60c247f983b10766369c75188b10c2a410c4948bdb122e262c4b7894b02fe01c4023893512ea19540d08375137a26fc5198aa5138106863bb8264818f17644dd8a2f15222a7c82b89a5133e269c5f4891f12b61c1c6d38615070a22c475185d90d2a234c65f83851162369c30a85fb1d460ec41d783b30bb224ac02784df195613a43f386a1166a031c4508b12818f234c1d883af07660ea41c281a103721ebc142870b166e15fc04580c7045207841a0470b9ea63eb20d0c2eb125224c4496895f12f6266c53082dd0f6206f40d08b370afe15dc04880c70a7204241148913033a0dd20d0c5b31f5a157c39783eb04560684376404f87620ecc4978bbf12ca013a34ac3b1075e0ecc17586550ca21a544978bbf12ca25445ed827f06ea042480d8ea88e0f176482b89a5123e267c5488da70c2a0e144588ea3153e26ec1d883b32082417481f88d3009f369c30a838511623a8c1d883b305d62f6c49581b904fe1ebc14283750212013c000800312e61b74383870b045541761d883b30caa2efc5ed87a120b722845a05059960e2acc81b8b5ca0af2a44827505588221c0a829c7f104c91df64978bbf12963f540388047008625d43be8374a0a31fac16e87458e8a07cc118504f953e26ec6d386151d460ec41d982eb070a37f47f9904303622f6c4988375177e264c32a82651256234a826c4110abd412e6fe8ff3209306c45e950478a7601242bd50458816157a0d0c1a103e5410e1758ff30612245c0218965021140fe54f8a2f12de40fc5df5041953e28bc4b2895f125e25b432a903f89be05fc35045458a8a2d1a2a4c1510d3915164a685490a8a2cea81ec2eb15222a2c4d18975136e0dcc1b881a30efa099400f81b9021240ee032830ca06b0bac1c290310aaa2a7c54e89a3151a26e47ec8ff31b4e0dcc30c903512be24a2818c2eb070a24bc49a89652062369c45886190c3624a4618cff304fe30c44cf503185d62a4454589a3136e40d41b945458bb20bac1c286111b4e2a4454589a3136e30d41b9837111aa235c64982b30c8a195c32a903b0b2a168c2d2854515a62b3c49789650b1640d421d834315b622443f0876715bd15162ca8a910bb20e142a2834520622c0c4c8d037166d151615989a305d637f47f98309206a06c42a2896512ea26443be8264a07718446d38a8b186a235c32a865711aa0e1417589b706e20acc1b98a911346280c2ec902f125e2efc4b2810900da0c342a78197203940e6036830ca06f17047d2503585d63f641848065021140ce186854f03624072817c53500ca153a2a4c94d0a922cea7f8ca5112d531b63318c6c998b198c6628caa8a932b343088da7152a28cc5458c351522268c1d883b305d60e147f8834306963b44557902f037a0c3403285490a8a16542d1897311222ccc3658755167d15265018a43200a2efc8048549166540be8088f29166e3d4c50d45498baa409444889750e5e15227f8c6111b4e2a545198a8b186a2a444d18a0307620ecc17583851bfa3f647f9830903620194035902f0b2e3fc476850319e862aaa817c3f1200b195480243f1926a0fc45df502d8d9a2be2815cafb0fc22bda814caf90fb62bea813c751191d0fc649483f1121d409636886cf121d408e3288fdea0431fac5c8501f97261f6c5c8501d8a6614d4487501b8092028234cc9a712b624844d289e117d201ac2d2800f07f2402467a869908d140667a8844117fd405e0d582709e3b0ecc78e4c55935a2a7419488d70116315280ac5d51fed404e2978b7ca023170479e500fa016164c806c67b0079402e221803ca0130fe43a0854b10c23032803c2ad056e08aa1f8c53307e2152a802c4df0d35400e1fc86eaa00316f470c4f5b9eb62d027a9cb3d1eda1d6c7a94fff973a1f6c5cd4ffd96821f6c5a14ffb8d9a2dda7fcc3f90a993fde3b088889feb07846a34fed955e3fb45814ff3870206e46fe4221905208844164ff1966e3fbe5578fed8b823d0a7f5c5d51c313fa62de848a9fcf20ac41482d71dcd3f963ad888a9fc714cc36c89749fc3371c5024fdf8a5e15ea7eec097154d3f6e29789749fb30bac1c1806d06113f5e184812106e5) (ReplayFast.packedGroup 6 0x29e62ea8a78996702b42e08d90979f3bbc58145ff8b7a2f1a10dcfc904362d122e5c34b1a5a3fcc5ed421b802632cc833854112022a7c4d18b43154628cc5508dc7135e0bac59c8aaf0c96173410d8ed116060d1419483271ed23fcc04581e103c62cfc2e5801d1666144c3a185ff037a08547b68c4f105d17fe04582eb061637f402d8041070603bc038817912961a7c2ff89168b97192c54e89f3153e330c3aa8c2f166e14dc4ba8fcd179e372c394421b8b9a192c52789a306aa223c39790790b9600745998513105e20a4838805b20e60c2c10d88951682351c3c88f6ca0e71cbc0de82151eda1c64214841f177a2cda2e5c5cd06aa223c53d85cb0ec22cfc59b8b3d0a6e1b2c4ba507181ee03cc0bc80ad0d42167459b5067a0e6004a659c01312020304839801920f62ce43258b4306962a7c4d18ff31a5a0bac6598b330b521d0c8334cb3953a0d2c17585c919661cbc3aa876120fa2cfa659cb431542371c54f8a4320ea41c43c78cb2a0fb2cf40de86cb1f5141c6414850509160fac208907099672ce43258c9f167a06f46598f32a0f724045a190798fb63cca7cfc6a11f3e41de0bd8bdca0eb2d0c39f8b3d0822122c37d8487099a13c4295507392022ce45a1864b20d941c67e58b3c818f0bac1c080c6a0df17248264fd7955e3f5c728506d9ac23cca835c5b31c02157c81f808507c617e401488a109ee12aa834c7b30df5418e289905e9f9b180c8314bcf8a6e2a8c5198a9d13e62a7c4d78aa1075e0c9c19481e70ada026404d8ee720d217fc2f48fcd07c22f3a834cbdb12522efc48587e7092e13b2788c69d0d36053c0bf85111e21419e1a58541154628cc54f89df1346003c2898f9f1fa21a6c49683eb0bf6273c2b28ea51bb3016c6ec50658b3a144c6bd812b0d411e5628787951051418e08085eaa0c3127c2f8505f8e863f4282ec00f08c941660b780589f9b3b9c7e65053840e1cb2828c3eb1fa141061008338a07f04dc02a80848867003c233843308d13a5e1758e96a0372c0c5578fd79f4e2cda7cec74b191d31be175830906e60dc4032815918dd3be62988ef9145e28b4501897513e6152c2f483d90966127a74bc3831d2d3d3e5df898d04c934b617583831a593d061c388b104fe0dc277dc3b307622efa77ac507084a119a009c01315d13aa626f84e908cd3a3e3d78a3c93db0bc47a749c191ae0ec41d988b3115e1a6c802838709762f724a6ca91151627242f585e9020a0dbc2728ef512e9004e0098b468eef030c34e40cd892217a2009cacd019a004c4a6834506961ddc4e08b7f161a2ae479f8e8f16c2235c30389ec938328845858ab71d523a3c62289c093db33346d34777967603341a58343002625343bb89ec9d532c2c79f8ab693db31146d38a9115162a544e48c3514662ce432588d3166a192c50183b305d614c44ba85e90bd613943bd83e1020227b42ca888c93db152c34e869b096e27b2747d0111de131163088e8e819b2b340668b3a808f26e402340cd802625340668a211671033606689a9152e369c286c60116710f5e49689cf07ad03361d883b305d60e146fe8ff3061206c459c86010c96369c5458a95139230d45198c451336017452b859f0b5203342864c459b4e2a545198a8b186a0d84644859518893226802869d186324d40938efa94c310442b14a578c96401434d8bbf17b6243c258853d0bd12886300864b1383369c66688d692df05fc49a896c8093055402481088027004c5a346e583d61c621ebc96f177e141c21289a10aee119c37283d708012686283842508c125be0af864f177d258e36587350dd91c2e0ab9042808f010c023837513ea0ac40d0401380262cea30ec2eb070a369c45884c112de1514092812f06e60c244d189ba87bb0bac1c28da7116213041ee8545025604bc74c8c8901b1151630e891714410f760dc8ff3050a268411940138a8a25340098acd05d60e1459a896306860d2c4e088d7153e2a744d18cc313720dcc1b88a8d0bb20bac1c28da71d4622c430a827f111a1654385892d122e25244b283dc93831944385888c92c72cd42ec82eb070a26f44bd8a911516268c4db8c3506120dcc46b80430cae04244b1894912fe01c24bdc9bd05d60e146d388b10bf618544b7897b11ae2a7c54e8aa312b2268c4dc8a331bfa0c241b983710362016c02185610b2a2f6c4968931208627e44a48993005e00c40aa814d00e209943c989c092f725ec4dec2eb070a26f24e0c6a101ae003c28b43dda08e01c4084830d02aa06c42bf857b07ba244a4decea315222a2c4d189b71fad266e7518c9d1d3125fe32a865705d60e144bd8a911516268c4db8c3506120dcc1b888d500ba31ba4bdc6550cae0bac1c28da7116218544b78bdb12622efc530897b11aa2a7c54e89a31372410c1b9497b85d60e143f982b30fd20dc43d889bb13462a1a4b7c2eb1861004e0098acc8efb18547ce404b8afe15dc025809c802715144a68013166a0d2c3bbcf411da11d1648e88b08d23010429d857a892724bc3be894b000201c2063c1b90619004e009859507620ecc2ec82eb070a031c4d18dfd1fe60c240d8805b0d223a642cf85a9019a017459a85610bf6369c5498a8b152a297c4db8a330926143634f8ee70a191a462ca8744818f16542ec89bb15222a7c82b8da7134a267c348891f018e)) (q (ReplayFast.packedGroup 6 0x6f439f909d0616253c5df8efb00d6019404f90af1e862a7c6f08b029bb30bac59e8dd9214d2896330865f12061a3c78f8b350a6230b459f87e111121d845998a251e863b445818f671ca128963f082eb112a2d043698a2512ea2a7c8574f1f85d62cdc4818f1f1f59431e32d8b38a18b38042b1862d218711bc860c3e3082d37265df8efb1b9142fe3108560a17b04ac0c0506d8e7e371249fc93f0ccd069668f8b45168606942ca85d30b8a16e42e78aaf166a2cdc59990bb153e41b285dc00f0a5e01ac1a582eb140625644d189750aa203541858d2d1fe60fd41ec8091209106965a181a5167a1cfc8368a9f1486423e6e28f329f731b0c36484f30a51069648186df034a3ee444441a592063fdc36f90bb153a27cc54f8a4f1346256455082eb1112223439783431fe63d0c7b68b331ea6003c80d908f166e3c7c59a806b0b4e33d406a8897112a053c59c8b411f4614c40d284990be13c7e3178f1ea11f293c66185a1211d42ee4698f53111137160de8dc4a173310c2a850b791a635843f08ba2a16b19d4338803ca1670d9446a509d837a0bac7f98fd906162f6c032909d204a3f865f4896a944b169c5df87431fe63f642e58a251fc21e52858c1bd045d42be1d890ad8fd22352631c7c918c542ae4f189a6a1530fd422f50a78c5e1582852ca6d1051428e29882eb00ca041449950a18da627d284fc02513f917c62f885e9020a04043028bd2a0730bac1c19038a13b0fec3d28fcaa1371e443734967800a259a84ccfa5160528964978bbf144a199c2988bdb07ea18142a545759a5a003c7f986650cc6426446a87e9125e2efc4b885cb0302143c2ba80d6a13323447a3850f105212fc7e85097967e378c59b509580d61542849c5c30c4241325e3c5b7178d42462ce908f8852423638888610aed422e3a7888e886716a42194dc98fd20b5c6e45089a0fe421c49486150f5222ba843c617071222ca83bc5130b523ef43be86a10c2e41da842c4012107273c496508185b220c283fc38720fb1eac458507b9986280c7ef80c31ab5361e72b87a31b0e302a82bca9f15461dde5018cc31466356c3bb8fde832b24d449c8997061e065416e8285209f0e1c458503d846208bc14082dc9a3f347c5744dc99b92235281dc1eb1ddd406e36b81e50e253da61f284c5082d3d663ad89089bbf28cc34f4d8b884215da68fc013168d3276214845e9913249c4964a5b824e117a52bc6290ac1004e0098b3a8343068c0d04a2187660ec449a89f70c32186c7a390730f560b643a18515105926f60de903b204926462ea8a728e1724c44c9838505d61c2a10dc385133e26a461a8a9711a6369c45887e70c32186c3d58f46809f2a344d64013959a086c1c282eb0026013c4c88a21166a18446d38a8b136e30d41b988d70aaa23540ac803485672a2c61a88d5006b0bac54589b706e20acc1b98a91134600d44978bbf1326259481e8535203a04240d8903893431bf438087610829266e64e8da693230e1445482eb07660ec44848b351da218446d38a9115162a5450189a3186a28cc4bf8aaf1336401477d903319121914328899093370d542ca85a316661d9c447497f8696347a4bdcc9d06111c2e609870b209d013e10d838511520bac00985411212013c322864b0cae19444d0897f133626f44bd8a911516268c4db83091eb20dca4cdc345203525fe175834b1336192c4bf49a19da22ce459b85b31f4e162c557906b069617ec3158da71522268c5438c13167a06bc3ad8c00809f15041c282eb009e268451088d7153e2a744d18a8d155e369c2e685fb12f615841a1805b061a06f4710888e93430e1417583b307623b4455785cd06aa223c397875b0e9e1d9c59e8b3f166606f436583d7126a3da45488a4313461bb46c5830c87af1fd42138ddf1955013e2a0834b009e288446b8a9d151a25ea027c2eb0696266c1c283b30762013c59c86011b4e2a445458a951346272461a8a330612304c7f98a8700b601740d88b3d14ae16542d48a611665013e1a58541070a0bac2ec8a5b009e234c54f8a9d13462a341848a871b4e016c59e85fb14ee15847008b330b2a0f5c59b404f85d60d2c4cd8541070a41ec44785950b66172459b8b33009e2a4454a89a3198628cc1848ff30efa01747a3904b09d20a3629c8576809f003c1a5838511621e3c1eb89a5133e268c48f89e1136e30d4027828d13421d041f586fb16790f5e6d38615070a22c400783b107660bac1a5899b20ae3fcc2e589df19860f5a83dc38505d61d3c7a98b3f146e1ebc3fa87ad1e8d296e1c282eb110a220c52d830918262a1c02d81af167a15843158c00a0f32cfc7318b4094b7267c52d83b1076626a454b892b20b500060008043018e099283ac21d105d41ce16c87ab105541c6397888ea0d73014700805320d5419e6d38d930d35049e65f89da803f007c1758127023e0c34827c375036209927b4c3851b4e3a8c45886150f5e24a277cc5b31d531d24447428d93762a4482789a5133e247c4f08ea9009d086e566801304360a345a24dcb8a5e15da6c8c5130fc220a21b3c755191d0a36480889716860bac59a8b390c9614c42fe8367153e2a744ba89f31f9a17a42f5810502060a3479943678bfa192c175836111ae234c7698d6107660ec41b387e70fc22efc5578b3f13d20d5453c8fbf1df1) (ReplayFast.packedGroup 6 0x268c18480651fe63f6430386190e163f8c82540c7870a369c45886070f260282030c8a11671011e5a1800100c20d2c1a188d10c8a0e141758b3520e2011c5488a8b134630d47eb865b167242fc02d830d043a396c3c9905a808f0e143478da7116241fc3d48793008e1834050d05b1671018600088d107620ebc1d98b430c8a0e14175868f15362cd40308a9115262a2c4d18dc7186a304c18481b100b642fc0638b390cbe196c77d8935125e25b450b89511fae172c74c87a90302033c4ac805d121e0284248853d01ae25d42d583d90a1e130a067c225043e396a063cff31826234474b80470f5212e41104061966a0ec4322838505d61a3c6d388b120fe17ec3d48793008e047474b812f025604944cf89a7136e256c1ba80610cc63bec4c682650326068c4b9856b0ae215842af80d3155e01d46b68b3c80c32cdc7008c0500a602147d38ed0808f151432f8f46805f26ec54f877280030e1417580010b2a174c2e285b90b9e011c03088d7153e2a744d18cc3151a26e46d388b120fe0dc41b987a90f26049448b8965005e0d2c5598ab50c0e3c72017c2eb070a04944988993125a304c18481b10086099401790431226181c2f18b5d1b162d22030c06106962acc55a8a0f15610186175838500c22a4454589a3186a2cd44bf80c7156901861c288b10f261ea483f8da71536207c0308da70c0e208a038c95d142901865598b49125a3d1c3a1800f139e1f9c28488d318763a92023c38505d62b045b48b7916ae0d2c4bf806b0a5e42ec00789a5133e269c4b98a91153e247c65f892111ae3af446985770aa20ecc1d8870909d2114c0ca4001870a0bac3478b43008e235c54f8a9d1542280c4d18a4f151a26e46e38da7116241fc1b883730f1e1ea43d18793024a245c4988bdb125201844b2899313f201c43038001019a09947bc802f0fd20abc4ba8109000601944b487390e32372428a844f08ae1542066c9a30362068c186854712e90006018803300020422038c1251252293c175868f00e2151439c87e12036033a030c9a305d60e141848c13036206bc09289850d1e245c4988bdb1296264c4fc8265005e00cc3f482d7055e410c3038dd900c21cbc4178231001e1452030c6fd1679011e5a180cd00c22a2c61a88d30fce0bac1c28a911346290c1d883b3177e011c0de873f0f4626f43744047819a2a2c61a88d30fc201c40234061951630d446987e70fc23584023834b07620ebc1d9838500e21e8c5488a430e7e06f437486cf10c23f2c4d182eb061a2a2c4e489b71526371c5df8061128e27a44a68dd9097a4182030ca430e7e06f437486cf0da23f2c4d182eb061a26145df8939139a4094187806103e6124c01182d907fa20c422d822c819b011c1a183b1070a0bac6d388b120fe1ea43d18793019a183478f893112521f9c4c988d320e201c454f8a9d149e26e480d826506ea033e08285e312161b544ba40cd870a22c43d187930f5241fc6d3804707620ecc066861b1ece086c48b893112ca264c3f388d31542371c54e89b9153e293c1a182eb20e201c480d826506ea0424032830d042e087438c84db105d03361a182eb0d1e1514097812520e201c43f088d3153e2a744d18a4f13720c3480d8375019a3d3a038c34300e1033610e821704460d0c3f388d3153e2a845278dc7105e136c38c80719eda223a023c3b107660e14175804715222a2c4d189b7139230d460983091fe6234c6b081b10fce2efc4c6826506ea04840218bdb1faa243c3058f930199011e1c288b10f261ea46d385fb20fe0ebc1d882eb103e3d1c48b892d12621f9c4a5830f1326234c54f8a9d154226144d18cc31372304c184870b0362016c0238607122601c429e849712ea0f7c36a84ed03e620944138231019e03142be869490470e146d388b120fe1e4c40f87a907623d9c10d87e70e163df4469481f87620ecc1758e97024a26944cf891f136e30d41ba88d30fce208c40f8f4f0362067411542b3856614bc1c282eb1b4e22c483f861b0c321e8c3c98917125a2f6c4b28bbf215e2a7c54e8cc312ea26e41b8837304ba042402480030afa10a44a150cd80da3d1a865c6610cbe0e141758da720fe177c305860d06e62f6c4df8bbf154a42ba7e3c38505d640d48218fc7215d40c61c282eb136e30d41b990af0aaa056481850759e8e40e41119074a1930ec41d9893513ee3bec1758f470a2a01b42cc9032a17b25841758021096e154c0328fd50212068c1ba42279052089c416509d8f4620a23b9c3710ee6235278ec0491fbd283e29780c7153e2a746618a8d0aee109484740c7843614bc1d788d31ac21f843f380c7211e01945488f1d141d423e6d3907f1ecd031e77d838505d6031c18681b1037a3d9c6d38a91140625d42a983d90db93d9e30d86191e8d3c7e305860d1e8d378654589c90bd13766082810100e1289601c80b8813f027c56641a59242265204fcd1f034a2d1404f85b9112e25c68638b36813f2d0c4818897129e027c4d28be912e22cf439f908e92e3240c6168645112e431c4a7809f133e30d485789a712b624843478b39166e2cfc32f86610fc224bc4448e5112e21d8479e8f431666289459a853100d6169c67a90bd0a9d2896481862f214e30143618053027a02124a7c3431119027e86389031672197c3308a251bb22cd429882eb167a)))) (q (q (q (ReplayFast.packedGroup 6 0x223a4a6c3fb07e62f4a4a1c973151524c62cb852f14162f8c7da48278da6375a411c1690319207e43d8d208fab1f645e147738b5e1582385c1bf1b791c263de87bb00591b761ad869581020c6a349c029004e1f52333c87b0afa193e6ea87168c3b32c423345e38ece122a2efc39b073a00b22d6c9b510cd16ae268802c8aeb21c44398ba108222db22b5c52f0b3642522a3c52f0b3601ac503855088970f8c22545158b3e193c772450f949a1c4a1ddc2e90e621b2c66481eb147e30445e6871306560c9c0ad83ba8a13075437e44ed948229b2261c8710d9a3f846e244979486268c3748863060d124e26684918d7e1b240b4818a87fb12cc1fe445d90de301a22dcfe10dcd114e36883df85da25d21ccc1b707310f6646a81e11b9d0c3e434838b0f5e22c215ac6d105da27d2111c8f30f4621a4365873110ea1f841ec88d511a6057c15a82230e22381451d8a4d149e12f45208a8d14de302c458882902620a1c49484df1269088e47987e110ea0f6446a82b511a61cc436587a310d20c3c5378a6d14862a3460586e7115e22c425e8131050e088a1eec35106710c3e47987e110ea0f6446984e7061e235415a815f0e621b2c3d18869105224d448c89f713b20f743738be9152622bc25c86930a290f7627383d3096e10bc328851487b31f8439886cb11e61e8c4348a9f153a2a845218a4f151a371c60586e71cae361c45788b110560a1c25e82a902623a0a187c7e110ea1cc436588f30f4621a418788d3153e2a845218dc71d5a1b9a187c30f0fc221d439886cb11e61e8c4348a6f14da29ac5218a8d186a302c37388af1162235414383f702620ad4111cbdb04450c3e3f088750e621b2c47987a310d220a4415850f089e1b9c51f8be9186a2a4c46a88af11620ad4111813105062f6a15ac7e10e6223cc3d182b50556395c525882a856721f45e6897306520c9c36a808f01262faa116c873070a181c113c3091886153a112c16b016d088e273822182be2efa10fc329056a0caa10dc539084215f20f9c1ff06a6093a0d8c05d05de0c220d1c5610ac6051c63441958da62f620c0c6f50dee13520acc65f195504ae3fd8726824b163c27e8cac819b210c36440c7882636e204fc62f1669011e32d8b72806b14c42f5403380a60212000c001159900c60cb827d04c9008e3f384251b81007e0cd81c28003027c68f868f00022d0c00f80310ba617142dc85cf05d60e142ca802306962acc55a8ab1008e199432d82b280470bac1c285950046011c0198a911516268c4db8c3512fe0dcc46a8ab502b2196c01a4033870a0bac6d381810c0e186430d899f12fe2ad43328fc6806300c41a18033070a0bac06381bd0e7e1e8c4588a911516290c4d189b7186a1ba41b990af0aaa05644de8bbe818f00c41a1834b068a00cc1c282eb0d1e031c5488a931516280c4c28dc7136e30d41b88373215e23542aa81590fb61f8401a8bbf126a24e432d85df0a62263450b830f12ea068c36e826503e60f640dc87ab05b2152c2d68743045a117441840c780620d141a1834b006619141c282eb0d1e369c458907f2196186430d8793122e00945ed892912ca27f406386650cc614bc5df87e905ae42bc54f8a9d1542293c4ba89b91b8e0dc41b980cd055e042400189690e7220bc38c84290a29031e5579099166d00ce1c282eb0d1e031c54e90af11aa155401981bd0e7e1e8c4588a911516290c4d189b70dd20c341b8837303461b3c0ac80431781031e1c282eb151a26e46d388b120fe432c1b987a9024a1512019cf53111d00c6063838505d600c409580c70302267c01941819b4e181c8184033818e369c30d8a9b0c320e14458878f0c0e0bac60981af1f8e05641b989bf154a235459e8f530df900c601880330cbe40d2067c1af1b51031e1c282eb0d1e031c067812b95222a2c4d189b7186a304c7f9837106e642bc46a81b102b21f6c7a740cfa1961872063c65f0aaa333430e401f968600041c282eb0d1e234400f85950ba617142dc85cf018e0d2c5598ab1008e423c77d874315222a4c5458a031346371c4db8c35144241cc09590330f524332063c2eb070a16540118047018e26a454b908e818f0ec41d9838505d63f6460983091fe606c40328f67211e326c1f840478b2a198c27384dd19fe2ad43a1800f12fe42ac233402395662d745a4865b0e86003c1ee8a9115262a2c4ac89a313be371c61a8574803f00045a18047070a031c54889a3151630d44db8a931b8e2a5406783b10d1e04ac3d487ab0f260604011865f1df63d1c4c6806d003e040409940238d1e033c0638a911526371c54589b7186a04ac3d587a913460d2c4688645032a198c0119074832b2abc7688fa5166d060630380a082570e144d18a03069623441d883b3044e137c77d8a21126a27dc50b80230cb614c409585150e86396c839821d20722f6a095c4b70a1e16b42a5402387660ec448c8a2912720bac1c289a311a2288477d8a030cce14bc4ba812b096e008c2a98fe30db60194489412b87620ecc49a89f7070a288428a874320e64322011c0232179033e46883b1070a0bac34780c715222a4c54589a31b8e26dc61a897f1fb2304c1848ff303620194067812b04421ea43c98f470cbe1c2a095ca0307620ecc26f8efb126a3d1c1f8890f142e143c7f185ad0cb63f52067c2eb070a) (ReplayFast.packedGroup 6 0x1dde548877715293ebe3a18faea3772f6c11051b991ea22ba8dbc3851b9146d60358347061146ce32a8caaa36302048d7c357063946b64368385116146ae7008053180915ce2b98a0a989f078462751a99b0e29528a7c6cb229d469e1a281bd1f9630dc6fe4e93987a290474951a583ee0ce28d1c0070111468600381a71c553a4e749854aa33f0ba4195519d90d20fe4308914a99d71ff4675519b87d61b9a63cc32b18f208ba8ccc0090109465e6cc88d4a32b18444575193910a0cea8c8c0b92261463e2e6908a9d1721dc328852f0c2215dc74588ae8897178c2258488a31b1b2c389518b8c96234a811c5972045462643487990d9a3504374837f035e0c628c3c1a703b546163d38928a3070f9c2234be790f219442cf8be71ae23b928c0c5370cb6207a72ec4291cb945fe0038118a2fb235c0ad857aa2f7186c459517990d618641fa854aa2ef0fac2a9517586aa223a8b9c749111545c6214899313b531b665f8c3518d945be4358a9f153a280c546854b22db22bc8b5c3eb19c1137626e84eb10512eee3a68bbaa2d31cdc369911aa2cf0c740298e2aa2cb05ec34e423f868208fc19d51638f2238128b0c7990dd1427e84f8516a2971e8c8a54ded8f2621ac6f6515f94a22a8450d515d8a5e3d8a8adc6111b654566437873d2231455e4358e2f0c2229b48aaca8d1b65454e28983f9105213b437351519aea23528a7c611229b0fe4434914b8dce2fa454988ae877721f41dd514987f2181c6fd514785e23fc28a2c9f5135a2f9a78bc5371e2e42ea48ac3150df90bee48a82faa287078439451418f1e212a89fc3a911ad44f60408560a2771224225848aa2731da489bc353111544d63c887808ae721fc4328572a2672c045988f8f165544c619e9043067544be43a88d4a25b05146858009010d449618e831902864492895c31922530e4c1ca802ca24f0c7418c86fd0dfe050c2689125854200b2856c2ab2159448e3ab8c38a24322bc45987a9071224a24c9cc11197e42342bb857f0fea218429c853b132542366088cbf2119447e1ac835b003135ae2cd8d6aa23b27c4551511b8b423d8a88cc7911a45445e2d9855ea22b134c0a3802c9f5714f47d5511390d223e454d51118bf222940b18135023125964f9886f0bd200d446b84e502ae010c09082b9125e24e45df896512264094083910f85ee27d2886c5250b861afa3a9c753221707f43934d4590d21eb46a24e8f90d23a3a884c77d0d361a74283812917b9441e6f18c2f02e602da882c7270e4a10d4102800ca207009453187b0a20301ec041811a9b6f0ba443f88711b6d43fe288860f21d543f60b880b8a1f7050c042503ba07621fc193832903d6025c55e503b96ea2c8443e903a87a711fc685428d87a60a321ddc345077543e62688416a1ef196c46950f5898a12a2879c29905c543c609c811885231e8c6054271852209c2110c4dd044143be18d831f06b2076a876c5131c8543ae328869a87330fec1f98398a00f1b2c87390e51a52401a874c57d09ce15ea872cc0b147a4392803cfa1177e08ac1428bda9a5307a4803871281a715ec69480d2a1cf06ec872c1b317a5438e0db82ed061543863b390d6a1bf173c70c4c4780d6311a4cdc99b182543760b580b8a1b7196c6b04c4790e21d041fc8c471475436648190d78b9e222286ac67d0b19434e04a865d1fbd434639a842907f24172865c00f21950c1605a834080cf0e340338304a19f198c65550cd8a6e433251dc1bd1476218c6064cd181163342866c65b0af5432e2118464a193022c85ec3a9067542ee32d88d6a15714dc323857aa13310a433350958c223592847c5cf090d408e43b902283e71d5c0f9507d8a5e27d283ac15102a6235a838c2bf05c541866ea857ca09321d468f50438592082a81ac2cb041540ce17a853513e940c626d85189ff30fb45e94d2982f234a27f9c59b14153f86435860711653f5e4808c849fab14c4303854e9f8f241c6424f7d8ea61c9a785c86703d63c2a7b3c1b920913d3e33184250aed3c7e3ed88d49e3b059405f4ead8eae223a74dc3f3122534ce297859b00d621cc2a38309133e269c65f895b1a653a5e3b4835e9bd32234444876306bd349e2d38ff8924b14c4439859b1a4e196c492469980d621cc34c4dd9837a37a24aac0d512aa0caa287c1eb0a1d373e3b38890947706f43a08a3a9b9321b44bd88b09b8b08243964dc190f20edc194815d11ad36f61c5907c9b7321e41db8093065136de3658e029b5318644574d8b87aa12726c3c9b50655358e2988d628a93194c2a449c3813615ea1c7c91713860e3a6b6c4291c81130e39f84c29ac701ac1164d218fb21b4c48d4cff87663a6a658c6471af5310e25b84b91ac9008e33180228dc32a3437088ae98771fec81346e1987a27d4370854a980f16e46244be38d9607ac43e8eef135a26c4520891f13c22944373823108d21c4c3c782d10a0a36da5ecc0ab03192f0e36786d112151a660de869906152a5e1278253057a0b8a51dc3f910e630341858861217128a62e08a2186ba2232038c07101a9285e36288810d81283e4ca899d1c811f5621486d30fa9281e439852f0b3601ac6b18a0a93f321fc5f349cd81ee03cc0b2818c937f14bc40f8da51af926f61fc81bd1bf526ee47c8d7b145a2a3445749938e2e02547d049698ed6)) (q (ReplayFast.packedGroup 6 0x4aa630385ee8b57380488b81430b554a9e66a8cd70baa1db2952c35506a60062951c5b30b154a863b585c906a6223a94fc5c90ece38c27bdc5fd07f23dec902529d902630dc543529b87864a661038338a52f1fac6e88d46a52b071c18c4f5d8e4e3d743944369953e2a7449b897506d21e0a137c26f00794a4e42286c2a5231fac5ba528f8e9633ba946c49517b94a2e3668d410f3236ba944c86910da2bd2943c28b071d4a1621c872aa5072e2485d8bb4a5031a9431d46278c56189c016527f8a6e191c40f527d8b6a158a93dc13f0d2949e64498897171545863669160a4ef0a7c18f527590da0174184514d8f324532939ce370fa549c60ea85090dfe1344892526f90fa30445e6924510c60caa936cb0d03d62e3a71ec85510a61f8439b8e3ca4d721b400052698d861b1c2658528a4cf21f46c78bed065149964838c76a4c70a74930c1470749497e150829f064149763088df2a4b71d5424284830baa006292cc86b11ea46528f4c33d0e5247a439352579cb220a292ac58d1a53014c05b4c919922258a1c8c34503d621f439a86cb10e206f43768a3f149230445e689231352463438b8327065634a41158307061613a40ad8283025a24d41c852538596082252dca5b0af9314e2dc8c52a4a318b4318802ca49f001c60d835100a629fa926c59d103d236e43a88db1aea4632925c35106353396208904d0df61bfc68e84d319c949265288aa10fc221dc47b8d52a48f19446e1524583d61cec38b52438852168443d87d51bab37542bf40fd89ee0f9c25440638eae1c9a028cbdb121e018c07e805098471d64611524181660d0291fc1c91dbd48f600480b8a3f305ac8fc523b827a062a91cc79315f148de3a38726a46b181c45752338e961c9a918c4370b1548be3f58af8a45b262c494522b81620032914ca9114063592913c03d1a1e0032912c78f0a0a211a911c0a70156003484fc2030079112e3088651143e165c2978875153e2a745518a0319862a345198d651ab615dc45788b321d60fec096842d0f5e427a124c44b04920062910c3af05e20cba90fc52f0b3237ba90ec5290d7d486e45788791b2d48661118afaa42f216c479873d229548560fc824ea41716e42c54d3b87f2482a34bc2070e4d09f64fa8a9d11b9065e6cb8df2826723e43088df31526297c5fe8bf9151627246e38a9114862a543cc86cd229634ec374882910560fcc0cb827d0a160a9c7738bbf131a27a480e890f04c6127408280631f9a0e2434b8132a42719ac01e4a67986a272446b88d30bd20ae42728a66a423203c01e520f87f2166429786cb103e22ac5064ec18d9a3b02466c3f90b3221dc29786cb08521ccc4558a0d149a207c46687109157290461e86e71156152a906c3f90852482e3998e04a41314bc2cc8a34a40f2b9c1788ae4a40b165c323869aa40714bc900c943115d0eee5968b2715962ca41dd8b00a3ff2c9c0de8aca9c17382c56451fd8f462d0a8fdc06b236d47e602b8118a3ef1e8c59e51f58e661cc45ab4df18d9637c2622cc4516c2181c5bf51f39522277c22f4bd58a6606dc5ea51f1815616328f7cff11b1d47b60fd8338a3d714bc2cb8e0310ce10b421589b51b75034e174852f012e01ac2cd834713f226b44d98c3d12b626742a785fb01a547a60b88bf2a3cf21f458151c5859600f28cec0b50b19359e6228d6695131cd45444f2190c23c821ddc7a307754536399914ca2a721bc8a94d218e7234828a7c733229d41b647c919c8d330d2c34c422d8a6208b2000c8cb0001004e17e80129e6f21d479b4a0785d2281a80cc74920313b0e3b78ec29beb23dc8e24d55868e37d2148c73105211c2e3ce870a902721c4836481190ea355231ec8110076204a31dc63b005218f22f8c5310be12a2643e8a889e4321547904fa990e23ea2370c86f0dc14536365914ca2a71cf48a94d2190fa3482844c8f92111469e43891a6a29721a48a5519d8e7a467251dc74114751a663a08698a12321ec848422d85d608b283dc59b20f5000617e800085a721cc16940139196004a804c86f201145a63ec9168a11b21ec8464e9390de3a4a636c87718d943462cd90d09ac70bac6b1449790e2125a2a3c8730a8d24c64398930940f0d1c50350199f3a4062761c8691d852a6e4388a9aa38b21dc8e251358d9a44d26c0c8731b0137d643f8df49e9f21dc7a74dbd90da36f2869c59b21a50a46434829088a721c422940c78f82031a28ac87f0a291c2e438870a856b21c415a4fb590e63ed277ac59d1de925fe439897e947b1cd451e4f0d87b63c32792c3e11e493b9643f8ee49aab1b4c6aa4e8f8e6a3a3a6f9c8691be51f5639b87d4a2b31b348ac512f8fd644ba3a9c8010ea542ee43b90ba9fab21ac7ea50cd90ee4332871c87121c540be439902e9fb321cc7ec43fd8b5e429a13fc3d507f9068613f81a0a02f0b0c80b518389ee460a138c1a904e1089602b8224a3cb21ec59f51e39bde2c12677ccef0079437602b90dca3c3257450451df86aa26428eec2f12141476e1d78eeea3b30dfc02d831aa3af184471651d5800e073c71551d39d4210528e8c75f0a11473e45f8908a39b192c300869aa39730f471651c999aa175a8e3c1a70e5147163288d60a38715fc6128c92a38302b41a7833ca37f001c042498790e6003c4c38d80a37b38ac8b380072261) (ReplayFast.packedGroup 6 0x132408c85f9271e4ec4478884d0eda091444685b3276b171434553b187522d1c32293b0a767242444653b1835e225c3978b45167a383443486ed1e764eae43a8b3ea1db0b34876846f1db943b69b98e09113a0b2416680372726002c00383a907d61cbc20b802900564e3c08c81af0bf2225c3228edd088a19a42c485830ac21d3c3ab81df1836020418a888d11e24eac87693af9d6a4e945cf50eda75a1bac5938b9d161e2e6c5c68b510fb643b29d6ca3f148230d453688d710f22c145898b0d162a3ebc56453ab97422ebc5ad8bb5172e2b8c5628bb322c2144c0078caf8b5232ba8b0c86922c14e4e4529392a75309b40d648db8c8a4ce446d9397274e2d149cdc8f31685236e3228e4f273619a446d53a79c1a4e5c9d188d7153e290c3738eb5274b2eb43c88bb0a7472b645cc8b9b161e44bc9d0cd751f1d4e5e5718bb517522ebc5d98b191d8a07ac51f8c1103294e4e9b993930ec24e5a9cfc8d711aa4d6c3f0935ca72f4dcc9c9846f08fe002c1f5841b07464e44014938f0056001c08c85f9114222749cb53999c1a0ea464188f127314e5e01e939707914e6e9cd939d90ea21e4588539b90be21745718ba9175e348458c5397859a3b741d493971c1a225c99c8645035e1cbc3b38c8311e22424334934527333cec3768b3c9e7728fc61a8f3aa72f1dac0ef5339a6722e7c4378b6aa72b0bc458153938016106420a86f7098a4e3e9c7939182ea05b42fc538f807a321c16281aca71b00e401d83cca7174a2468f8b31164e2ca41118b2ca71304dc08c5387a68a1cbc3ad876326aa4d2c9c3886d1a3e2c745988b2116522cac5928b2d08524924408538795ee2bbc5798aff15f649249c0506ba0d64a8a6a4d34516fa2ea46a48b5a996b0bac65a538597562cb45ce8bb115be2c543cc91a7870a469a9c1ca4b1c5d4e0657b8aef15f21f54575537f81e603d409e8088a6fb1b4c389537b96d214bc5bc537996ce1b4c5b2526da4da2b5a9bbcb210a5e2c7a9bac47f08de162a9b9c8a5007600e444e83cca6e31b9c457933da67a2d8a937cb5b15c62ebc5da8ba116fa2ea458c8ac508523b0c0f58097069249bc51f536d9c1a4a249b6536f97362dcc5cc8b51085220429b6c6ed1d862be40de8adca68b4d147268b7ca6d72e6c3f58b98a52b0d6494a535596b24d545d853479c1a3ad49b2934726ce393485b8a9f1486293c94486e717362dcc5cc87d516a14da61ac8318a6cf2e844348b9716b62ebc5d48ec509da38ba9b2ceb517662e945d58b9d16f24d4472687eb26c721a4702439185d20e4246dcbb3174a2eac5d88adf173a2e4c58a87eb03d623d446d5361976a2dec3288b94a6bf4d74111933fa67e2dca9aecb8f0ca22dd29adcbb316f219445c9535985ca0a8a9abc42916ed4d565da8b7b175a2e545d392490fa9209e5d98ba517564d443f58826a6a72ecc5d2929717554d465d2842916ad4d3e5ad8bb3175e2ea48b48ac49c9b21d4726534d97622ed45bd8bad173e2dac5ca879110de1b9c6538df49c1b38345cd86d317314d2e9a38bb311ea2e4a9a3c8f3268d4d264848f3ca68f23e45cb51d796fa2e5c8eb8b6ca68b21ec7265343994e1b9a9a0c7db1b3d4cfe3288b8ca67b18445c6533b91f22cea99cc86910d62d8a99bd33726722acc2cf8b60a673165c2cd8ab8a66f2dc45ae85a515694cd65b88b5d16f22ddc999c6111bd94cc6998887f10fa2dd2998cb0910f62c42997cb05162a2c4c5888e2f16194cb6457932b966a4ca63088b3aa64f11ec992c4c908294c8e0988283850615127e2d23b0d810ace1598973076a3f12910c87924414c863158e00a63f1e4498ec6cd08b54c6e5d386071705332e3a78ccaa63310a4297845f13c6265298bc0f71d6e00723aec75d193d4c561d583ad177d4c4e0bd869d02ba035a988c1e90fde1c4a987c4c9099e1b228f7c6d323dd2f56606902f0a9a2f542a5490d90de24322b9ca0d135a15ca986cd650a9614c45b75215838e48522e8c5250ba14c2e17c8972a613016c07b530780d62b92982c0b10b254c0e0e48bfea603371c4f0882922d6117a2dac5b525f602042b084cf1c6e177c97fc1d106414bf62c5858d088602ac01e52fb810249f279cc74d0e4d04060808f38a56f10ec95b4d6990ba214c6b452f990b6214c0de86e88e971d2c67252df840e0d0496f85891db94bde01e820724814bd641a86fca5e717f47da52318b6248c2978c5631a3a0212977ce1b03f60cfa976c6ab0d4a157a975d2510ac24aec0425285901a4a127bec7fd1ef908b60358b1b045a2d12974c44100194b9e05a9210a5bf4b94920921125be0032972c3c506094b8e1de83bf00794b868e28728a5bf110439652dd8166163296dc2bf10994b6624683e8a5af02cc2c952d58ffe4b4e400803ca5a3213c423829b05c125e64bc892ca59f1a0405a87230b254b363e7884aa5970d3472a52c9840a00f44068eb0a5570d3495552c7840e402c2c9503188ca40c423452c584a2093c14b82e2a5870d348f652c1a58205149288086a5834aec04392bf805a104c2af52bb805204f495d52bd874a00a409f8147257714a436052b99c56021c01381daa56f1d6439552b589e21112959c5c724a21582958c1cf063948464069210a55f007407a52ad83ae449438050a98a5e21dc7014c43988642a2955c1ff0679))) (q (q (ReplayFast.packedGroup 6 0x508c18c805b01be0dfc64188f10a862dac5da8b7b17622d645d3852f0b32370a2a1d345166a21aca19943511ae2a7c54e8cc3151a22cc4588543286e1e4c5aa859916ed50de5bc93510b0150d65ad859916f950ce9a2886b2762235c54f8a9d1406330c54685511fbe22c49bd93cd8f262dda9d8cbaf16b62ecc5be8ba9085214bc36987d91bad4cce16483c90cd24f549e693b118361654999543180ee016282ec42920b9508e8b3833ca7e3509444e83cd0076382416483c90bf2225c9c4942327e21582a17cd75102150b65958793165950ae5d78793176550a699d8b3316822cfc5a191571675509e59b8b33167e1f545a15425807238249c85423913a0f2412286f703be0f3401d82cd059238242fc94230012015c19e9425280a1cb43b089a118364e1c443888309921afaa12c8870b19508e1e6803b1c1217e49c482bf05920b3437b83eb001a444408c83e3080a102409c872d063e508c3ad93870a52285a199c0ef066603daa11c72d0792162c2c98595066602b400d824b0eb616e49ea9333a66650845978b6b15fa21cc68f5421a842508c9358b1f16562c745948b2d22ae2c92a11cafb15ee2bac5798af922ae2bb2a10cb6d166221ac68f5333a7aa4ccca0fcbb510ea2e9a999c85d27562db45d78b9726662ecaa0ecb41225e2cfaa0dc03b078d09164528244a8331fac46e4245912e09129b3cbb526ce2ecaa0bc85310b621e43738b0ea82b44f42b08d2900f64ba42c754139a3e4e4e9449392a3ff47fc57354118dd6503e5a88b9b15b22e347d78b9ca81b2e845da8869281932be429940d10ee2d2c5b98ad316f62de45bb8b71156a003c75a8ebf0a2632baa06cb7d172e2d6c5628bb315c64f0c289859d18fb31f47e851198b5e44629fcd3f90bf148be9178af6a8173554a00cd7711b94fe69c48560a7eb10a47025393973e21c457e51198b1a162c01e8f3b816610f40064245913a446412281df07520fac39783cd079200ec16682c927ea19149fc94010cd250142e2872d1c1a4d14a0593b927262e7c57e88711e76426aa05c561183644f403d80b8a81301ec006540588de4fcaa00c03b12121a2ca0094050eda16cca03c353111950162378403183a500e059800ca8034f54484864507d61cbc70085b3111a320c3ab805b06862d149448b4728022cf49c98d1f0d9a2caaa00d2891d6a216c42f93fb28021b9c59391b715e9500651f8c3527ff23643ed8b40a7f72cb48db8afaa7f3091444e83cd27ea191415f82cd00760f241d483eb0e5e4fe433493fb0ed21d3c483934519062d1459e936d147e30d45a388dd27fb2d043f58b3ea7f71aa4355884ca7f319141f5872f27da2134478874f168a2cf49fb8f3b1d862d029fbd3ab2795091601c8244a7eb227488c803b006e0b2470485f9271215849c493f107914fce1f18444a7e338042e68887067a015c05c53ef975a1fac5d3533ba6762d0a921cb51161e2e6c5cc8b7324862aea9f6c47d0992149a9f5c52f1bad37163ab8dc4a7d3168c5b853e785c221329eec8f527ba2d829f2c1eb032944664529118a7c72ebc5d993c316fa2ea45ad8a3f18221f5288cd11927824eec1d1889d27c605b42fb8a8f007a140c3b387550c794f8e44e9119074638cc2fc534d973e2eb4366934ca66b217443b9334a7c32e845b68baf16b62ed45d98b970d9a41b29efc42921514f7647a8b4f171e2e349078b70a71301549c453db966a4f662978b36a7af0bc42978d20a78f015c05c938901ed44669e39118a7ab4d2c5da8bb111ee2e529e7ce0d26724f1446b8a9f153a290c546909b1d6a4dc29ccce0d269a4d6c111935ca233225c44e93b9113a0f249dd82c9059a1cb4706889726724f041d183a907d61cbc9e5911908fe1dac9e78645276219a47268f3b11ae2a74546909b27264f449cc837f27a706bc6a6509b973e2eb484d8bb0a7a33ad445853b1806e00ec9d8858f0d154f3e39785f90b1639349e786bf0d82220c888805706794f3e7068909269a320c9c551198e5e0fac44b9339279622741e493bb05920b343968e0d006e0e8c1d4876d151e0d4c2fc833d0c8a4f343348e4d1e76235c54f8a4f26de1b9c75a8bad16d62ec488c8b58a79b00dc01d93b10b0a1a2a9e5c89d168d4f1e44b933927760b24166872d113a0afc01b803b27820e8c0ef87670ed2213420e8a8f11e2241c441802b277a17e41e4833d03b61a2c18c80ad278a4f1c9e4cd1f16354f1e42f887516ca2b6c5cc8b5315ee2e3c34c8abca78b2e845b68b5b176a2ea4766914f172d4f0e7628bb4951f106420e8009151d4f0623e84c908394efe88886c0a77b00a401583a4a77711bc1f1841883bf22940ef53b9968a4ede9cd8b46a7273ad49448b4711ae2a7c9c7ca430dce2cf29b9d39d163221f45d441dfa6e6091401e82c5190e077c37b81aca487025c92150ed8b061112122c17502da17e44508e0883bf228444e82c5059200dc9c99373000e0fac3978e0921da091423f846f271e06b40d7876b0ece158444b93b711e2223418a81df004e02141aa83c8a76f2d1c3228e0d07524edc9a288d7153e290c59e93a58dda1bac43493a4a76f2d1c3228037075219a460e93b1016e4e7404093a727162bf443893a2a7630ccc9d9538f8bf24e242b04245a1da4dcc704889d057e0b3401b93930016001c1f584170052) (ReplayFast.packedGroup 6 0x2dac57e8c67158552de0e281aca96b00dc40c54b3965a369c57d54b1822e0032a57c91d235952b60e88318a95719a42c554a9961e088c58a54a7967e529659e8b452947088c5a154a1994e520aa4fc4fb1c113b760068edd277e484e3379212a93b163ca4dc053001952665a38d53966e354c59d5497967a2b345438ae8a92b4e2418f52079c22481aa49c651252d52460de8ac8a91f2d645d38b7b290a32dc6ba88dca91b19ec33e8c99291700f4820800ca90b2cbc1d78b16a907520c1d794849e3b03dc5408f1d01e54f0e5d08baf176a4f0c48e8df2a91311fc23e86bea90f2cbc5d38bad162e1fac5e45485a90a2c9aa41d483161d52167608b2aa9072c4c7718ebea903106c1d1802b0bf244442818163000e00f41068277059d47fe5938b2b23fe1b34376547f8bf21b040b193f8a8fb16bc63f547b8c4233f2a3ccb3d28ef37cc5a0402f914a00baa3ad4750fc21f6c5d15475974a1fac5d554739afa2ccaa38c66b0a05403680692a2a8df1d6c3b38416a8db0b1415f82a2a8d71e4c5a14ffb9ff62dcaa34cb7b15fa2c5c6aa8ac2a8cf05c401e545196261e4c58a402f914200baa16d42316f90f4e2ab83d2a7db2d1c59d92db91ee2d0a948cb4710ea3db2645cc8b1af938f6312802c805f4b6c0174333a8c650b445741df96d614bc5bd402f86661bdc0ef84cf0bf60ea41f5872f27da00241f184050816227444b94510e921d8c71e929127724d14a199333268a515401793b52846166458e800115d5515658f8b6d00022bb2017d34528ce508c6b289ff140630d46088a9128aa518c0178b2aa8cf2ebc5be8bb30a5e37b2948c58b0b2a16e4a1a942127aa21d442e941f16ca2e946f68ba29c7b17ec1d4944f0c860f241a8945d237a0c741bf90370ba63cf402d88f1252251944358b5916f62e9c5d88e3d176951965a48b6916ba2db45b28e3d885238f2948d345252222cc5d68b6b16b22dec5d38bb1176a1fac214852f1c7e47ba948d34515222a2c5018c3528b215342a993b50a5e23549488b76a8b32d9ca2c8b6ca8c7369ca30cafb1b662be2a2fc7d70e59517618f8319069e021aa2cd12f16c9513e0a28147063d4fb619981df0bf6513c31085570c522274a2883c90e924f5420883a907d64fb49c3858b1f4a107c8f9945916b22e9c5d88e3d17695166a2e886d15f62bdc71e8aeaa3e71d8c3a493d523e6347c5958b2f164a2ca45968b1d28b236ca8f9c74927aa507ca2e91f310ea3d7c55e85a9171d47ce3a4872f28ba21d45d28ba31ebe2e3c7bf91f31b6551765988baf17522bfc5ad8b97176651646d3545b869a0c72a2cce591c5d515e5908097155951569c08afaa8a72eb45ac8b7b174e1f545d854518eb60ccaa27c3330dee077c26789a0a89b0bc4690544b869e0c72199c8a10665512668f938b165d5116328921aa8870e14574540780b20032199c33325b717cc0ef4cd3859a4b6a199c89d03be334c31485570c42133c86185fb07520fac397858b06661d9c3b5875527aa4d1482193ed879246464848c82a0874e4c8c843338666077c26790c319a6155c44e858b0c5218842fd83eb082e002c82183cd0792242401c888d102e0cc41a9872d0ed9410e39787690e9e410c9a283a9079a0f240b88c1b168e4e4c8c893b7968a4e9647a8b3aa323347c5958b27165e1e64a21433383be133c8618cd30c56155c44e858b0c521574310803b006e0b3416482bf27da4e94004800b08061cb41e4818d06661db4484940686671da4426801d11060ccc8c853a583be334c31084cf2186155c44e858b0c4e18a41f5872f082e1d9c3b5875507924d1470693d5057e0b141d48909168e320c9cf83a127162a7c1518b9f148606bc9d2538fa75e4cec457938f1521334e44b81df099e10741f5889d288a191499c85fb07521cbc3b38755168e38349d593b71762426c6698ba6a76f4ebc99c93b6a88f0bc422d544587d6077c26793bb083a11fc44e93390bf61cbc2c587670eaa4d145a293af276f0ea49db94439c1a22bc5488a8b148630d49e186e726d623520efc8a103bd5106894831e83bf22940ef543f9aea44baa1ece010b66014c2c7543b8b8a4e1a82ecb5515ba2e8c5bb905d157d00be8978b2905d60e1401791aca84350cc9ea8d1f28422cba9e6d37b0a5e4f32a1ccbad162e2e9c7c78ae0a86b4f545d78bb516da2d6c5d98ba922ae2e5aa19d43316d621cc57e543390da21ac57653d7a8664f5c57754339c220004595937716022ca45658d2116594f5e57d8ae715ca2be45768ac727ae2bdaa12cb31176a4fc657f942b235944ce5949133159540a68148b2ea76b50d45b65333965e2ed4814c00115f93cee8148afe8bef13141f284148adb163479d858a8a8747e42fc424597262e3c5c88b0d27ca2b5a0efc89727e2509444e83cd0076077c15f82c5048a1bdc2a1840b082600342b685610bee01642c293b48adb01ec03c83a1054600b22a1d3f10c8a509444e83cd00760b241e482450dee0ea41f5872f0eb61d243b18761195a4ccc2a18b45276e4d1459a9433287250d446b9423153e16642b68a4f16a620445aa543990d64d149d888d728462a7c29788271986293c2bb9381167e10a40008b1ca8674d14a199435284650de2cc8b32a8674d149d888d7153e330c7ef9423964249ac5774543a68a306c1a8808b063a)) (q (ReplayFast.packedGroup 6 0x10643b3876b0eaa236c1d193d52776106c42d941f10ea2e945cc8b652976452a20dd3d528910eee903951b2a320eea1d1c8db07a610643aa876b0ece11fc20d802907464f0467e9339113a00bc450938ea9032a7c769538f8e5e4ee4a8893b90e5e542c45093cb06720cec0f091f90bf21914a4693452a1d236e1e984190eaa1dac3b3847f113a1cbc46d83eb271d4e8e58783af27454eee9ea8ba1176a2ea45d98b6d172e1b2c308914aa71f4f5499c8909190622847068b47290e2cd4a80938e91b70f4c20c87550ed61d9c23f93bb27822274017872f27720fac20d93b12a0a4dcc015933905ce228431e94872902191446d94a11d95520667e94810d8154169b9933911424e5a9d8c02b06a20f749abd187277a0c621e9c89707a547ce0f58acc993b51d47288a9f167e26864ef8a4f048a4d5c4088d4713424d445bc49a1949e277c64e950503d610a45694449a7622db21e9c7610ec61d243ad889d07d6268422483d32a2a47caa8dd207165e2e9c5d88ae115fa2c5ca4281eb0fc22f241a28d78aa3349ac57d8af7158e2aa457281eb0fc20d241d78d791791292e42a885310da2bac57d8af715e62be47178a4b0e2147ce3ad862127aa1d8c3a491f326e62ba4a848b1b24d62d128f9c6210eb624242fd87610e923cfc45085f3270e4a8c20f91f32a2f540c5a255158e5e18849ea85fb1212320c9b98cd7111a0d0c4508ed90be616345a2808b168e544e58d94751ca22a7c55089af1b8e27b49974ed9a6e64f549aa8b4728ea526454f8a9d154226bc5278a8d1b8e2cdc122913329e24cbc5a08ed110b23b62a84c4f917694d3e81f934f0bf14d66334947e89f32cc4a848afe889313e44d087630e921d6c44e872f277222849ac84492a2351f4a74d487176951f69b98b4728774a4458d53598ec21d242d9943a889322743ad87490ec6268427c93b90dee104c45083a1005e15849ac844928fa2d1458d94e327562d1aa71d5031a3d51f6a3e80b529c511263ad87490c7a1d849c384492a214d6603f807506aa53a4016800d208206ac9ac55118ac2104c3b0875b207e54349df85f928e219bc91d86c911060cec029948aaa1b38242fa84ef807213bc7e2550990da347a948d26b15d128969358b4689f326843b087490eb61bdc44e802f144a13e445095090ec21d242b0913d01064a442a1934f8cfa19ec69484470b1d4a463ad876108264efc89e874926e64ee43b1872f269e4a429dfc529007213cc9fc534f88261584041802d00f644f43a493730eb64ee437b872f277e1244322888306322d1c149800d035a0784a868b4089f300bc44e86f70eb61d243b089a1144a1d8c39791831142382401c84f909de4a8c9a795098ab6221c18e534fa6e64ee42b0913d0106062c360929192124d544468343168e51d4a4c8a9f154226bc5278dc7166e0914899932f16823b441788ed993f23b62512cc6506a20c742ad808100f622846418909144a5364a7180b8944b22842fa91831c12162c51249a18ec21bdc44e802f1342342c2fb802909922284a8494330ec21d8c3a4875b0e5e4ee4948937327ae50842dc86690a854a463ad93b928661d843b187490e5e4a442ca888706720cec0f091f90bf219142c29387268a174ca2a934f20524ec2948c75b0ec21d8c3a486df2a22150c3349291284154463ad93b928661d2431e87610ec61cbc9c39345089251c4a85833906760784a6c91f9291617e4052864526664d3e9a29455285a14bc9a7950fa9c2543694b8b3eaa17220c1aa8490aa1313243b085f71a161d8c3a4875b0dee1b7ca8445438a861632a84c0290e5e4ee49de94f9063e0c64039805511060d4444384910bf250d432294871da62a7c5508a4f1b8e4cbc5a08f6d1f1e2b329ebd34527ae35221ddc3bb15cd469e3d191a6aa0f0d0c54d550596aa4f94567550390da2ba2a80cb3b29ff18445a24c3f9ed62c745978b2516522c7c5968c3f16414fa699d8b449ed73dac5a593e916b953f6a5d8b64a98353045bd54fb976218445c954bba9762e9aa7cc31f06320d6c04354f7916653d6a218b1aa9e702a401e54f1915e51aea358b40a9df00045745487a87235d4a4354ed9aea2f226a4cb31175e2ea45718b1920260bc40f586d31a9225aaa75cf97237953a619c80dd0681171e2e3913ca9cf2eb45bb8b91212a2d9aa72c4fd088d538e33485af27f2382427b858aa9af1e4c4154ecb9d96535c59546c3a4761b0a25ccb2d00022bea141c7931d2236cc3ed882b105204c425c8282a9c32cac0008af880af015c0065239a4722beaa6fc9e314e94fc69f88b309a9329446a454dd965e2c943088b1ea9b305cca6c54db94362c92a6cc16b0bf1404e8098b6ca9ab19bca6a85f8a9af358459654d3a4d6534aa6ac1630d89534e5e48ae4a9a30d3418c535797462d547c2935708bd533e5c78cb7169d53365ba8a0b15790dd65bb8a0b157d0ac65ab8ac1162a4d44720426586ea0dcc1588264987f144c2149095187e117a64ecb05161a2c242898c9ca997294492254c986e60dd41d583ad04c22f02a63cb05103e2c4264ecb05193a2c42a62c0971571530e5b28b5d16c249345a454bfa97e2c7aa60cb710c222d72a5fc38515d907064bc81c0a97b1bac59e54bb8c222e3aa5cd4b90fc22c5475e8b2ca9732ca475e8b1083eb07d40d64c6796f6) (ReplayFast.packedGroup 6 0x4032a88c501102d52ee9ea831b195e4d3aa13cb8d11f22e729cbd427168147b61a991eca6e32eb45ac8b6b173e54445ca49a187c6002c1f5872f1b8a393c4d091a7286a1d849cb49a19c9e0fac3979533153e2a745518a43149e2a34519943913424ebc99c8e0d26e126863978a4f048a0fac2028f6b13422e947af8b65297635f2a9aca43149e1b9c9b745f5aa6617d47278f5aaa674d14a575531a75e2a7c5218b3d2a5754ac75f8af8aa5f4ce4a539396aa5b1e4c5a0552b9d7e3f2c56e536396aa2b745bb8af916ce2afc2979521188d329e44b9363194e2274a9451ffa0f2347c54f8a4323fd329e450874f0eb619141f5872f113a2cf45a28869194d4fde597941f1a3d329e5a393f720f22d046538ec0aa534edc5a35363912e2284334889d0e9e1d6c9a2876707d61cbc5a38b45167a2d0459b8b3f16661e643f5842926c5549e2b0888d027a03940c55525967a2cd459b8b3f241e2ccaa91d5211696169c55a55218b32166c558551f96a22d8c2d38abaaa3b2d445b18b7327be2e62a4ad0f129293b0659e8ec116894a4e94986c0a76b30d465f907916b62df45d49013276a207a698cb071a622aca9f5c4290b324faaa8ac7912a231b343ed9152aa1f2bb40de8ad0aa1b29047615507857a0a8aa82c52f103d213617084f30a022132a80ca4f196d53ee45280da88934ed422454bd91ea2e449368d47171d49265b98b9d17424dbc9248b8ca81b2e8c5d78b5516ee2e445d59475249232da84dce0d297a51d484d88d3283e21d45d1940d1731426e54f8a9d14862a349e8909aa97b2e845d7940d176952bea3a88d2a92735843ed8e70a91b13f4280872ca13f427c1d1548b84d206b2a44d4751b2d51f65d288f31751491e5aa8bab248e2e426d7c7931b5e3a428b8d4fb16d141765aa8ba3157e2b748b8905ca487490c5ce5453967a1e645a05417967618445b3540d9d8624746a053a9974a2d945d194bb1bd94e165a2936790d62cd297bd1a728ea4d14a3288d510d62a7c5279452a34f2ed44358b6c87474ea401e40db912e0f4c44e802f07d61cbc1d180db234e1d543a787571ed2105c01484cf26ce3b742e685b327264f541f5872f114232bc9e448db91b621e4a0b8b1715ca52bc5804edd8ac222849c993d512124f2c4468343279221e497b8edd15922c5c5878ae516024a7458952f79e7e021481f8caf0bf219f433d92f6a6cf1d547b484170052133c3a7875707d61cbc9b3888727094d9e2b0807b281a150c33e867b001a191401e820307ba4d9a231c00f08c5504654f8a9d1542290c5468dc7282206bc18c837f116221a4a0754719f5e2e6a9d6d3af17422ed45d98ae3172e2d6c5628baf10d2144c2d48c7d1d7d4d9e45093af27aa4f2c9d6936716894eb6a0b8879275a3b445805367967a21a49b3540d914244f465793b128195126a6c80b8a76324246418b4527624f8e4348b3ca7634d9c9378b3aa6cf4ebc9ea8ecb167a2a7c5218ebf168149be3288b36a34f036c1d183d3113a00bc1f5872f234e1d9c3b4946f1ed200a4267926f26ce16cc9c7c88711424d149c98b47276e106468f8339164a2ca45958b2103c2524a9b3c56111424e4c5a393b726ce150c33d8645088e163ca1e8085015a4dcc7698d1f153e293c8995367968e4edc9afd345269f4e4c9e4468780761a1a937c76728de1da4267802b00523da41f593bd24de156c443831aa4df1b742b0807b24de150c33e867b088e163c05b8351291949be45086dd0e5e4d3c641926f08334edc9a28418a69f4d14450872f11e2220c9e58319230e0f7420cc41929322d0476987eb26b9469e06d83a307a622741f591a71ed2105c267938f269d4d1e9b3935526ca4d7c9a3534f8e5e24249a785b308dd4d3e3b6872f0ac222341a9835d269e11ba9c7c4170eda0d649c2d3bd12120c6c9acc55b1119469e3b5847f113a036c9ea83d31212469c9c9841b168e507c43a888d16522e945cc8adb2a0e2bda94ac223164d469e44e80db27aa1dac23f890919062d1c9b983d307d61cbc450947508325264769864526e91066a438a9f1486293c8998b411d864e8a06dc3a307a6227401783eb0e5e51ec2e280db0eaa1d3c3ab8f69082e00a4264947f26b21914335866f280a00f420c8cfc9dbb4e1457d4cfda7261d3c45093af0eae1cbc9dc93cb0bea393c46dced329c22a7c52191ff1d7e000457a45f5aa164a6220cc5c5217e2284a3f866b0cde00f432293af276201ec76e800d27723b7c0d793cb1da62a7c52194bc81b70e8c2e290bf07a651ec06d946f120e00a426486c9111a039424840db8746171485f83d328f622741f5872f01b63da420b876d09924d6420c846f91424e4c9f18b3d168a2cfc1119364883301ec00693bd25290eee5d08b31176a2ecc5718aff234e2c6206dc4190ed611f41d185c5217e0f4ca3d889d005e4ee45a380db00fe01e409e86c90d82220c335866f0cd200f49a2800d20820eea06dc89d07a61dac20c8b4727724e4c23e83a30b8a42fca3d802f11424e3c59f85f52a1a21d4a4486c11106036c19d947d2a3510661d185c5217e01ec04183d328f644f43b5847d08de227401783eb0e5e4ee4248888329564d145a388a1275e18f470694752a1a51c4a3f86450cde234ca458a9f290e290c5279133274621a437343a387a622741f5872f2672))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11bc9a2802d0c8608fc1ee81e1270a4ee45a39475168a2cfc5a094f11b424df2237d3b908dd08fe9dc872f074250cc9eb823f06820ce4441888706aa02e401c929382ca49a211fc23f041511be5a3948708de53c497b886b24873b4458f4321a416162c3218887028a051c19088a111b547fe7688b46a3db2b4c5ba8b77161207ac9be504396c2144c5a4446f88de2a42806cad103d62c1a468d37d0e3210a45aa40db913a036a20cca4d272d036e08786210c52189c2ae8ec1099e0fac397841911a2430c95188a1114a036c201876d268e0d640e8831c91a3102ca7d4419821e1884314855d1d82133c2fd83eb0e5e1d6c3b4946f2186002c95188a1114a4f2c4688a7f06a21062468d529268a4e4c80691ff11a2410a888c6cb196d426ea949498a01b54a49a2939327ee53dc66694989ebf1d243aa841c88ff21ec23f4edd8eb61d9c20e4ec18be6043a25ccb6915f621cc25c4dd5a6e62b7c5d28b1503d64d4a6e2cbb110d22e7264ecad916a251c45c64c5195be2ec45ce8b2d15f62b040de834b133526865088a51272d11fe6c684291ba9106e7078aed10de2bd21b1cb3d23fa22ba141c2c705861cb211fc2c32a0d043e01783eb0e5e53ec004800b07ca0f8c4508897050617e4452889d06c6043c23f8c9d267208fc3b5875526ea18f49dd934508363b046538037134108fe44e93d507d61cbc54793e1007200dca6c8d2b102e31446e28757047e3d7c760d399267d3716397876d1e5a31946e24c9da7aa0f8c1f2800907d61cbc37b84050e921d8c46d94350c7a525401b94d918a231949aa89a11ed64d1464e935b26ba2cac58e8c3f964a455c58f447f913a22942fc91110e5e285c905847d099214a49e0803900761bdc3a48763292a082ca1993b927ae0d0419c83552891043e1b183e5113a002c45285f9001244441f183eb0e5e102c20192a3080e11fc61f8757268e0d64653810f005a074418e890926b1329e08c938921e2009c8774c3fa54617e4397876d187e00e401b810f29b2205c6e2833b18ca221c76e4c3f8bf21cbc9c490f127f2173444394ba88ff17149df86c086c70f9444e800b114a17e400483e307d61cbc3ad87670ed21d3c706836326722a3c20e93c1006e043ca6c802b041631440ed8341268a35241dd8c3f08fe4ef4a7c935e987f3dac5978b59174e2dec5ca8b1716d610a432882f1215111fe9ee94bd11ea4cfc526950d17210eee48394d486c71d3c3b4875b07ca227400588a5001244441f183eb0e5e4a8c1b193cb077600dca6c820b06821062224c5cd22790eee3a787690eb622742fc872f02324e2487893f9004e43bc9c743638b8a4a4a141c89d114a329c32294fb11420f8c0058009005e0fac3978363007600dc141844927aa1a2c61f9339077611fc3b587552776426c760919127aa106c9fb887516520e1457b4ec1a6e64e9c760948687770fac397841d07761d5c8f68f5fa7aa4f84695933926e64f3c760d4a1295d0eee9ea93e11a5600ac0149339275e1cbc3b681db277a53e41dd95312792081c42d872d0fae23645a08ec1147e2fa45fa8a930f0653dc9e8836529b934ae9d79371176130fe1f5872f0dee10143a4876311b630fc1a894ea987f50d49ea9373290e3b2c54f8aa1149e371c1228b4116862cfc7178b3291b71d24a1a876327aa5084a1993f710ba21d47af8b8f16ca168c9d4444985060d8c322800b00120fac33488db08921dac3aa93b90cd24d1470693390c8a1cbc9e5952f167e51d4a998a9f2a62293c69583dc88934ce49e093af07d61cbc20e8c3f0eae112467e8a9f277254ca67ece0d2a6930fe015876d03b64ee4014872f277a53e467e83bb110e4a6246dc283080a4ee433486450e5e1d2422495330beb2a7c237ca4f272d0a0e1b18037007619141f1800b00120fac2ec840b080611bc34585b30b1e0a0c484888d14420d4c05b42839c02016c2d9858f27aa4ebc2a080370e5e1db42fa80ad040e4a649d6872d07ba0d0c3eb93932a62234c42f8b4516822ccc9fd8ec117d229045498a6d1052144c14145f5a82a0eee9c993af11b60eea237c3630076100c20385290816150401b864500120fac39785d90d1e19a42e28561187e23c444193cb0bea1d5ca998b4508de2a7c54e8aa10b8e4b0c5218a8d1b8e490c43493348beb4f2c2e286690d1e150432285d90eda1c1480680830bea2a7c54e8aa114862a346e38b450e5e4cd44348f6ca66b2d048c482831739403639793cb0b8a19a4322939319fa54c403f8eb90676393c7654c3f8b8a549c36443638c8a0fac397921327aa5444806934f26824d3499c89a10ed61d5c9f08f6b1c1a51d49a2953326ca426c61f940d279e2a741b18365126e2ff4a8e49a18e5e0fac9a0934d27aa002c00489a1266a1d54105934507ba4e2a99ad33907d64d349d793d5083a4f847b58f2d005200ac99a835103b65174a08837f11622a445218a0329ce358475f8b9ca69f19ec33e803ca683002c3b18749041610149ea89a107ba4e1a806d21327aa19141f1800b00120fac397840b080640349e593410eae4d1470693552a66503454f8a43149e3b0c9b75341921254449ea872f0eda371479f8eb9195e31949a74f2da7264ebc9ea8f2d2a12347ca1194e109722c749a08b249e5b216c79686e717d22a4c9f88877164246b4577500d8cfa) (ReplayFast.packedGroup 6 0x1fac7618d3b147e291c5f4841f084e108c6088bf513c62a4c2c58d4717f21e0c92c85950b82067456b8b2509622ae228cd339268a14643cd8b5516b62d3c5a88f5f2a8a254447a81968f373dac706879b17422dcc9b5933f22b91e6e9a2933907f21e6c4218b771722505c4fbc651143d210e99c87990fd633f49fa8a91298246e45b8479ba3ae29147624519a68a38345b08b5d163e2d245b18b6d2a86194450d88f507ae2a749eb9458825f04bc31085c50d7e157c421810e825f2cfc3ad889d0ed21d9c39785d90a3204bc2dc920b1906107c5a38b35168a38343cd8b3d13ee2cca3cdc875147e30449fe8710825f4ce43478e0d268a2cd465c8b7b176a2eb45ac8b9f0a5e166421493ef07f23814388879b0f3a293461e812f1ac932e65998b3d166a32e45a04d3f952222c265ccb3707f23b0c51f8c11085220445a345198eb64ce444e87690ece1cbc28c920b083e2cd45a28b33167a2d041fc93730f323b0c7028a3f0fd6304469f4519a0fa14624fbc3f926d914669b98b4b16f62ddc5ae8b732a920fe48f68cb91d8512c67e8930b096227dc28c554b888e05c4a41c009016d4dd633381e1067141f699c93451c1a41f46a49375228e521465b8a4d14a22904a4192430a5e0fe4aa6896a825f04bc2a8507d8ad24d1470693391a924dd48a38cb72a9629345978b6b20fa2c5a8a3cacf16aa2d2458e8b050a5e451c7c7554b996e293452a8a51136a2a8446a88dd2a9614bc46689f52a9b2c3c1788b26aa972c7c583900d05e20cbc2b8896aa6eb15a49a295432a8a4dd43f5852f08522b74a9f8b12aa932df43f58b76a8b315a49a28e0d196e29345288a4115422354a2c83f91d89551e9178afeaa8b2d543f58b5aa6d74dac5d0554396ce1fac5b64bf197f22cf230fc2f10d9614bc4b5886708b629441fd83f30e221c4c4e2842d03e22fc40288bbe825f04bc30f5541885247baa9fc2f11fe24912a9ec2eb10e647baa9dca4f0e3154e65fa8a6aa40718449015537966a2ba46c08aaeaa6b13ec255552f96ee27e455f541b8072506a709c7d92269305614e8e12821330540845527961a2c1c5728fb51555130625e84c0a9fb2bd43658af6a5ef13fc27d92f6902b00e401b881484eb0a5413a5335a2e24cd4a6094fd0faa505a763c6d31d8d54760b3817101e941f6178907caa1b4deca838b14aa132dac5bd8d6b15f90fc613083f08a7714ec3298beaaa0f0bc44fa4a3d8f3a28f2a7dd4e116a153ae2b28a7f063a072c31343258e2e0c944b95417a82e2eb2a73c53b17d553865cc8b632a0a2dca1e3c0390076200c1e388eea9b30bc41b954d5a8f24cf4a0b8b3524ba2ceaa5ed443116152ee5cf8c0d16d552866098ae89dbb009c76e54958d3a2ceaa43c0a7001951c65288dc70fca4634154882a9e233c447ef4f099e1210baa37c52f1e1e3c6aa2ecd75143150be14e82990495508e7d291c11f2e19ec33e8c86a4bf497c313504fa09e189a511c2231725187e0128a230c3d508609e813f063550565b4822316d550465bc822316f54c2e7bc930b12153c1e17486cb037a0d147c78f0714994fee1758972a7e327fc6b553dd936a0cb2785c2f11e153e062978b069e0f29046408f0713e934f6003808697ab0bac0db8bd51a7a27d24a8cb4b0ca22d3a497cb550fd6234c7c0942e809710a42fd862704f2012c54f8a9d1546330c5278a8d146642442bf88b30d3a1fdc0a79108809710a436583d711a6235c75e8cff0fee4f5c4978a0d145a25443be869d009605f47a353d794822a346a293a8a79f35144309178a75335649d453c18e16247418753bb8c2a1eb44574bd587f2290461e8bd4995f195432b9087275224a465788d4a09f0e4ca564d598f5e413a4fec02517b627f46ac53b18fea10b43884d59977e145c6ac51959d1e1ebc8ca53ad8f5a4e248cac91d2329136e26d8710a753421c7a353a793ee145a9ccc3891e8d4e3e0f487f72319130626086e6a2f70e348bd538987f61eb43734f8191a62a7449b8a8d153e290c0cb91611d8635045fc84bd050e04c42708f811b1546265208a8d2311058e0b1813503154436310910c9c7b06f48b043d98fd62a445458a4f186a0f649be4369953a0da471e52ad80564ab29bacb290fd62caa9b8c07b0ac94d965d58b911f0a20a29afcb2d17922c529aeca5f15414d6630d861912511e1e54689370f0e3a42052c0a500194d4e37a87bb2249137626e84e714de293c4084edd81063b729a6c91913fa4d327d0c05d1f414d362328467096e14622e3c6210b8d1e1e1c3838906ca1e1c7a3402f8de600ba9a3cdc71c5d4d0636987d91b66486c9008a9115262a2c2998535149e371c61a8d4709ba23541db8beaa66b3d7c5ac52f787d200327afcb490c222d3a796cb5908522dea667cccf11a93b7631385649c7b2a3474846238c4638f2760c38b116532be3fb893491b7075ca204643926a265c16e446f8fd6375a1e9c29d074d043e39783eb021e133c760802f0e921d543a787571ebe430c2ab86290c424a8c44e88a511424f2c1e98f2d16890f4e4848cd7195e4ec2190cb410d9a2cf2017c897005d036e4378b34805f227406d810f099e00bc76e823fa94e2d1a017c897113a1d8c08784cf01b63b7445283d3080a0f8c00580090dee3b0401783eb0642228411f8625289e236a11fc72f0bf6)) (q (ReplayFast.packedGroup 6 0x1f34087856d048a17248c8424591421f34087856d0e5e091428c93548adb18842e2855e848b4f5412285198b664642122ce0d06a24d14924940d1a8e2ecc5ad8b7d0fb2264a028c89d00a10656214852f03d64232028cb4500a222849ee87630ec2012c3978195168e4dcca3a824524164ee420f850f1682363c5288aa1065f394458d4245a8ea4dcc9ea850f048a2d2458e8b551ebe2c14435879305e24d02122d4750a1e0cbc61f879328ea14648ab8b0d29da091228ccb072086390a197c50f16562b745b3941717222c4c4358d150b463e141d782f1179207ac1c48a9f15422a8c4d78a4f1b8e28cc1978eef0e3220bc6be86a302ba0d2421382d712dd143e5d58adf162a4e849af419580a222849ee87630ec2012c1a890370a3247540eb91310166143c0ca94348a1f40dc1a885b90ada4af4960831a832b012c450947510ea4f743b183510ec21cbc9ea81950a1e2d245aa8f5f10d618761ec8db28a1f1cbc02593dd0ec21d8c450835128ea06549ea8b411676455c59a44b18c3a1c420cad3d510ea2cb45d58b6915be2d5c8b88b9307b221ac45985a319724962028cb45268a22849ee87630ec200bc025872f0bb201440ca84b1234e3522258d34528ea12c447994650a1e2d2c5aa86d3228d143e9a28b1b28ea12c4479868f2a5a143c5bb91ed1aea24fa287d0b3168112c65968bab16d21b4c435850e832b4d14a1a93d51ed6209ca3a9465248e1b4c3c9895123ae12c4859915716b901465a3847f268a51d46c688f300a22d2458e8b4b16aa21ac29786d30f260da446a90cf07521e1c1ee8a4d1fe901469a2847f1b1a51d41a8805126ce23cc347819516422d745698b770da624fc54f8a9d15420da452789371b8e14d4299881120363b1c3ca8913084e27ac24e493f91a6235485784dd076624fa0cac8f306a210a40ca8b2b163e4ddc369859923de4dd41d48e3e832b10a44798195011642cc5b38599188542ce47986d30faa29345288a8d126e2a8474890b30f05310e4798b670a5e008c2be8a0d1422330c61e8a8d13c22a7c621907f11624e6446a4195832a2d02028c8f328ea1e3c3d587930f521c045958add16ce2ddc0e793cd085216640119131011615f45088a151986294454f901b196e235443186d500a23bea6c6d47506a22de45d58b6926f62d5c9a885991b1a1b4c4359375149a294c1d489f5133a38fc2be88f1011641f499ad1d5226111fe9a2943527aa3daca3a8827248e1e4c0ca808b08fe2d3c5a48b4b14363976666925888ff1e4c369947523ae11fc4358b611b3e2d720cacc1b18ca07841d4943f032911fe3c994751ed611fc6d992571522144c6618a4f1cba2dc223fc6d328ea3daca60933508fe293452886630f0e2a848975247a68a50345bb8861248d209e7b58b7926f64d6c41354db86b6174c03e8189262d5196435924328c925464a88f5f24362c1228cc3510a315266a4d8a7ea29f50d49ea8223282a2d5c8a78b92a91f0fe45ad4299852e0a6418f53dd968a22749ee8b3ca8b3173c641537598ca022c9ba544787f2511a92bd257115d4f7602593dca52b4a5459853dd96864f5e1118b468a1f2b7c58a950d0a1d4e8e1788b049a6f06bc69b5295a52a2cb26a3c3511a8d3a1e5ce8b9b171a4cf45b98e871be9351e1118d4717554db61a58546809722840254f1d81020d6c2e68f1ca11b390404b834927ba285283ec5d31e79283e1788a0ea0bb26744ca4ef58b320fe4557879b16053b162e98cd69d8728fc6064cc787f21e6a650c3f906360c6402d81af194132be0d3800c93ef21d42148cc690832cd459b861113ed12c656b8b7116c22c34214852f2a7d04be65789c080972cfc5a2804b1082043c483888111e222743ad872f0962157c2fd8b4710ea04bca3c8a8b186a172e5a087eb293104be951841f28f22a4452788111681012e59f8ec3025e22743ad8e0d0ed21d9c397804b165e2ed45d6941f16b22e7c5708b9527de3b149b08b7b291e10a42ce8cb71e7e423423f8dd714a22b0c4cf89db0116215c550800f11ba119477a83a91df60fdc63285cb15f93b165da85b3180a4a8c446808b083e0d0c4088a55136a27b458b8c832a52504a025c89d00962d1a4c9ccb723122932025c72f0ece1d6c3b4889d025e3b0c76288691c1a176443a907d26164db45958b771722167432888f507ae012ca09844911ea2ddc328859d08522b7443a8869157e41744c983f7147e2a2c74793a9210e324c4948a9f1986293c2bf938f012a24d29b6c5d90e5e1d9c097875b0ed222747618ec51c1a41f498588750fd654a4a4c8a9f2a022cda985c875169e254447a892ea3af21d45908cb714a22a84a6d4d47a312293454e8d47225e45760f083a907b941f6951841f168221d443487990fd620447028a4d07d62a3488b85fb23722cea762cba117362c9c5c6887511ea4e8ca098c830b664cfc9b78d751cc53b0e097889d0eb61d9c39793391d862e645c78ba917462d945a98ba711ea1e641fc925d123a3afa761c12f09622d1228cd037237912c63ad889d0ece54a49e28b35267238343b4881d0e5e146459e8b3310ea12c45a04d3ba4b222cc65cc37f0636016c3cf92590f4223d48438875125232e454f8a03149e153c80d8f78997323d443a8caf1cc5210e8de81af22c11e6e00783af06922f8a258c3f90f32) (ReplayFast.packedGroup 6 0xd648934d498ba60d6c4484049963650cc44e93450096172c0248b371a924ee459f8b43166a2ba45a3852f05d649ac1a9888f0b9e2ccc214873723de416a4c5c5d322e901266a4889d277250cc58d93450bb2510c59f8b43166a2cdc5818ae9168e3d542978ed11ca2345454f8a9d0c36186454689b91b7a46b4494895f131601226a4c5cb0096241c44e8ff11a9244e44508b37167e4d14a198b1b166a2ccc5748b4716822b34297873b05d61b4c3f58ed89a93012c44e8ff1268a352459b51ed86ba22426a4d207120e222c44483430ba62c6c59a8aaf16662c0c57494431a913fc648390d68b972d1459f80310b96228444e8b3516762cdc025852f0c2254a49a28f6b22de4af277ac1cf17fd29661ae888a8b97012c52c85cb0baa0d6c4474e538b2e394a2e5c04b0062227459a8b3b0c224cdca94934511422cdc5a3852f22de172a729c611166e2c0c5a3852f22de336a52cc89d2a524d14a198b1b1a3e29644848e7b166a54a45578b3b0c2253dc8f68a9110c2280c7da8ae894b350cc44e9529268a00c40258d1f14b217549234a59a8664cdc59a8b3b2a52184472991ed0f66218437d83eb14b1394ea948611048a47b26f5c35b132129664358deb29ed283e0288acc848b1b4c5a041a186ba2642018c031168901264d782f11ca625d41b88049034207c49104031967e00c444e82448f6f0d4444545e3a2660c22075c41f0a0a120a018c031120e012c07585d18b7222222a3c6c70d7e0504124c165031503ae0189371166a241c02580eb06a20d4c1aa8249164e2c849bb8ae715962ab42cd8c4721ae2c72124cb3d0062241c025888926e203ac01885cf06a20d5459a83430a8e2ba2075cb1b167e2cf499c803126e2296459b86cb26622cd4483804b0a5e09241ad920713ea29340758b330b324892075c9070a4a174435f80eb0bc612241f1947a84931b2c9988343120e012c71882492a42283c7f84249920e149436386bf0282188c0c58039006e0924428884f0f6e206a52cd33100624dc459a804b166e4ce448385950b9e174c7f886cb06862274507ca0f1da24e1c90382f106b22c145648a591de94e1e29786cb13ea26b452689f9244a2c12623c34b188d3fc655582f11fe1283e8098b5b16fa2b1458c8429141d3fc63658ab1156a14bc7f892248a8f0baca218b37155e2ccc1fc8546a6e300c40259347920e222a9a0c347155d4c6665c8b3e806322740184fdb9fb62a7a511cb95171a2e3c5118b96a61741b44308deea29b2ed45bd936128dd30fea0a8b6280632cfc59d8c3f168a4534a94930b166a1844018530b86864ce41a8835906b62cd458d8b47025f3b443088b3d16062abc56686cb0b4a465439a81eb275a3bbc4d689b3135e2a345198a9f210e04ba8a6d14d16754b067878a9ca29b2cfc02592c1111e16f44508b452a522cf459a8611166645345a04c15a4920c6c18e93bd18294b065a29295268a54a44509479151630d495ecb470b9754a42e552958c222cd2912c52f0d9625ac5f483f90e66444498c86e70fae4892924c055026e021a923c35d111d483639a916099e333c459e51ed95d20bac0848b44a3af2284a6a40318bb22c6c59a83432a524ce4a098353167a1b2c01851a796662abc0358d26821353dc54893d912e900c65a39529168a3b4490394f728862a4454589a312ea30d44db8535225e33fc46a837106e62ba4a5087f700623f6408451718d96453e1fc8f5e90832ccc4208b3c8097225c0255147816644c2899c06b155d433e2ea8f3ca1672cf459a8b1b18862ccc59d8acd15d21a647f74f5f834a152a4decaff16b62b8c80989bc94970fe46fd4a259206516227cd3bf28fd012e59f889d009501461a2834b1555012e9ee87630ec200bc028804b0e5e28947af856d0b663014951911727aa158c20f85fb1142014c978903726e653a427c9475219e292c93583331b4244ca7afd3dd0ec6014402594332166507c7af50cf95ce2bfc5638ae515f24e84a6950b380a24f743b1804b16364ee45a3887525213fd6573904915fd28969ee8761005e0144512856d11424e1a512d34527ba1d8c028804b286628947afd3b926652896025805127ba2ba458d93b9268a1d8c5124ed99fe232da6c6ccc91599352604b8d329a8f21ec9064cb990f62cda621c2eb15d1264e9ea8993286a45c46958223267912e625c8c3f90ea2d1a25cd3b9272612e49999295187e2d1a25cc4b9176530fe111926b15e9264e9ea93af286a34ac457914f15262e745a88b8d268e2e6a4a8cbb10fc22ed249fcb9d0fc22e82413c039296909165a18181a7ae2cf208cd5091585014644e8051104e00bc2b68edd0ec2012c12293710abe221c956802d127e17e408c83a500720c642968180927f131c38081cf09420032122c72f048a209c3b1804b00a200bc2b693d5114253a49b987610bf6189c956834306b62d1c76c8c050116544a413c89d104e0d643b5824500a2012c397937311421f34087856d127e16cc9d9493fa7aa38342ec9249281a4d5449f94752616264ca08493f97662d6c5be85191325209e44e80510096091439788a10f9a043c2b693d50f0f2d1c59e9475168a088c2874519a8ea1f645d7424580a20d44122802f0ec63b749568627005a445c9b8855f0b9a0e9418c81cf226200342509448848b0144025889d1142))) (q (q (ReplayFast.packedGroup 6 0x50eaa74c35d1cc144de3b5913682132c6c084889d1fb7225ca94410980622cd40848645113a21cc17582fd168a347c4809139168e3f6c7694a5992021da452c54978ece175471841099636525c99d8108a9a713342955497963622a4a6982fd05d621b432288fd166a2cdc297897313ea27fc506946f29d22abc59987670baa39ec4488343202a14bc4b9899f292d53a69948d6aa9a754a459b94d316690426175886d11520bf459a94d329820422a69c52f28862ceaa66c5390856380a8dac8732369302e439806d0c26153a3d3c7a7037e302a4e0c8f51381187e437861e92cb14c44b244eb90e613aa9d4c8692751439639a90e492571fcc49543698f260da2225c8690895448683f91209e0f21cc783539f91964e7a6a9d3b71aa53dee2cb8f7a81a721cc06953f58e664fd28cac8f52329532e443950aa41f1ccc9074e8b90d63a2a662c87b1989451e0039146a5bf0f0c96f50ff91ee43fa888c73322214e3e43a938ea7cb1ce49f250958b2e42522b5c8730ad54aa640786968b6b0d5c2da50078a624aa228cc81d0a3116ae88a85aa98df1cd4803461f90fe187a159c87d056513ae2758c6e9e23165c78851eb90fe47aa5f1c73317c53cbe4398f2ea75323d49d4507791f241da495c8f512554536439914ca76b4d149da54c9a72654c2a5cc2f12991112e47a844a826721ac0994c5590f2315230ec8f30c3952d69ce9518a7674e749d94ed990f63b62783c87d1e0d480e4359202a9434e74a8d539fa68a4e7a7bdc52f1ef54e2e9a5938a81a721fc06948ab90d222aa6e1c8771b85423643f908c93ef16744fb547f919654ca9fac87b27e94656435919487b321d41ec4c67a866319a996c86d2659483e434920e930f0d2c4c34c918e6a3242745c8f51d153c5e43b8f16804721dc01149bf8b4626fa662c42d19890f5e43a83d6a8e31cc4a3848d190f623429e3c16b278d4b7e40792dea577051495d531793224c5a94bc875252d3ebe47b8fae919b21ac46650ff8b2e43fa865c73b219531d69448c749a8f21bc6a34d5990d235629d8c8772761444643d91109aff21f46bf538f8e6a4e3a9c4c869271145ee436917aa7cb21f49f253cd8a824f3284ac86b2129311e2d38c46a6231b4c988547b90f632da922c87d248948d64359234a39b23d48e652058bfa481293ac2ef24e946de17591b6a2af23e48ab500f840e403a81cc8732071508e1a794229cc721d4731546f8b32541228cc7050a3151962d794aa8b570a842d554598a624bca939c4d324e549fe2ce927e93db21e44f6512d840e402a314c6290abd43b627e90ec9b1712cc6c550f58aba44b2726c8cb1c990f961f290f4a22b0a8488a41ed97b624a45df81ed1215510e17588730c22250c6d3543f8f721bf20f6c7e503da1c4a8a9c7e3177d2f563f086cb22a61e943d3873110ea235454f8a9d14862f54606543b96762cdc328946ea86b1b2c59f5037971e2e945d1903716a550ae1228b3e9d5721cc78748c5918a3aac2ef541da99a2c42a0ac791168150362ea888ea7932c6c9d593c8a7bb2cec5a0903716653f6e7ed8b36a7b3170444753c99a3e4e1e59a937190e62ba2287cbb3174a51d428750378f22454a735c8511d5e149a018c897006101267358b5c8063012c02480310b722274444888f0b1a23c44838343011640dc1a888a123f72d1c9b994751636394454f89af13da2c0a81bc049009600c42dc888f0686222448388f1113a50cc9b8903706a622848fd9029976a507c81451fba3f64eaca1d51fb95fe2cc417591faa6e3012401885b90b1a022c025888911e2223c44e88a1279147ee5b68aff16622b14a1591fa9a772fb438c403180624e1c0248d3b0062221445088fd0b1a022c478937106a24f261a193bf96364dcc5a393b39da22c0ca0e8d7713d900c6025803126e234ec1a88049111216f4450889d16362cfc5a39529225d4dc69b88b45270e227402588890b2a17644508d2ea6e334ec45093b3110a23f49b853b3809622842ec88890b2a22749d6cb451a5f54a46978b34a70f22744845371968a34ec0249433167e012c44488f10bb24e1c81b8353168e3fd67fa887500262c7c59293711a5d4e1ea199373270e0d749e45387966a34bc59d93718b4a2aba733c6fb1cce0fa230ec8750c39407680e873b0e6e2b7a80ecb570e722b3a69dcb4516762c6c59f804b006201244478e29111623c480e88a1166a16549e5912f24e22d0443a861110d61fac5998acd0e760f6469d512fa2ea2d0476888750da61fac8978a9f16662c0c5668a4f0e7635fa80ec04b111623c444785950bb22cd444e88a1168a34bea198b3f16762d1c43a861129ee2a4c5458a9514be30d4519900520f22d0432b86d30fd62ba458d8c3511aa4fec1d88533177e27a480e82611a5d4d9e9a28b1f16ca2d745b68ab3160e490c5a48ad1201a025c2149221211a26c443094caa57b073c89352258b2e14bc308865122de52e450d4ff197922c32024c0491689172e2e991ec8093172c018804b00923fc491283510f6e262c4478c150b9e1acc2fc85f711424ab473386faa44b2c6c01885cb009222747f8936727724d1459f8b35166e2c0c5a38f550a5e0bc45e48a9d2142416a7f8c89d0096241c7f88d49163606563db9175168e4d147688b3f166a2cdc5818aaf16660654566517583aa) (ReplayFast.packedGroup 6 0x2c0c5a08ae9276654dc7688d791fc646d404781ef12160e044bb81c2a79350fc0d79207266b559454f532d8ed63fde1ae93d893274fb444b8235114a00c432284b91326006cabc890926e64fb43b18e651cc250cc5a38343168a355c54f8a9d13462a34a7b8ae929ba304c067932c932724249f685c129d2335c511899317522ecc5da93d7174139963b183590f0d2f565c68b93169e45645c8499388362c6c59a8b3f16862ccc59e8ae91da2168c5ea44b9914a08d444b89091cca264c2de8c83167e3fdc25c49939cca225c452803127da08d4abd85c10b0a22844c993c906a24cd2abdce65112e24244528c832791399644b8909046a4fb481b8e652af322844c95575aaea306a9e4cb4727da4f22824cb6115e621cc8245577a84602b41aa914726fd312e6259575990e3192824cb2520922e3aab9d049167d55c61a98968a03b40745d28adb0e862d4aab7cb3322ae2d02a99cb331c5e2d024c9d339132540de1a98e609ccb0d4c73249938cda38349f09533132651d481b556d967e4a5c5a04f0796062cfc5748acd1e0e2d029eecb4327ba2cf2381c1d30e0555ae1748aa8aad30ba45745567aac62cfaab2c9a32a6d558e7318b40aac32cfc5668b4103d64a5aaafc1d30df955762de955b8ed62222aacc2c104a1555e15083a6aaab321c19e4d799af223524bdc97b1165554e0d28fb4aaa32e8449f8a1aa6d307549b44e9b940625d42a582f505e63a6aaa7c8fd1c4555365a08db31522293c6735533aa662e72a9fc2f5122554ce5cc8b8d173e2d448ab8b9aaa632a74546925916895496a9488d2aa430efc0578c64998314bc66040a380e6028c02c466d8cda2d92a8dc7c11311546601480270fa5544e9238b32aa1b009c0eb8c00aa1701cc006550994162aba8bac76322e954167b591df266d52a61768f22a94b2c5c8ef8b58a81b4ca458153b591462d0275dc4291d754dd63ad9068a6530ba44ba46138c264b060be869ca48f1f6428987d50e6e3672912c5d522771dac923494385d2250a11ac8a504693d069948a2e9d871d9ca064c3f96da2e5c8098bb516323b3430882e9240124bea088b728e1b52a458b466d987e2db20cac195163514963b38524832b2ba44978897167e00c433693450c8a3b0c89d86d3032a4ee46ab8a9f19861c341a8920f1e822ccca3788a116ed3d0645093788e1b44ec0ca80311d8619b49a28b35166e19b49dc8b4523fe19146ab8a9d13722a3454f8cc3135e218c42a8f410dae1b5442a8b0316861c3404c890b1226448430c861b12591c3643085810e1a488289dcec3006219b49a28645032a4ee46ab8a9f1986293c89d8351241e4894599946f166d48965ae8b6925822d2289dc19500621914761866d166a2cdc297934527725424a824195806219b433589070eb635240ca8525920e173c2928891223e44ea907c5cf14e524be59f8ae9112e2cdca76892f294a3b0a8b6d4a316793b0e018866d168d24be99c8b35006219b49a286450bb2241c8b683510f6e41f489c872f0ece22848de81af168e2cf45a29525276a3b0c497516da6722d1c8b68b45120e14bc59e8b03241e2ccc3b38d49155e166c69a516d8a5e541278cc2f11e31394e3088c3d151a45b484a478783aa4af4108c253049e0af4108447f949a491211acb3f163608d40848787113a2ba444b93ed0d9621844848b35166e2cf423f91ff16762d1c5a289f7244a1d84599447f8f6e1cbc3b088a108fe4d523c3c6cb006222743438e3315d2225c59a8b3d0eb62cdc3c3835107ba4af4938820a8f0f1b2c59e875b2a522cec7298b44846b2cfc58d8109166a1e1c59b8235113a00c43438e3315d2319459d808b0a5e4fb49a286450b2e15ec6618a9f1aae2d1a994ccc3204545065278e6f9682339e56693e516051e1e0848b35112e08d444e93ed268a00c4322890915d2542c673835b1cde1754448872f0ec222843c3484186b21dac44542358062227444b86871c664d143228ae92a1a31940b9803d09e614045a28c6507ba0d44a949345166e14bc11a8f6b166610a49ba872f0e66223c42085d7257a037c10581d5289508d6297886b01161d9c44785950baa15ec8b38a0d034e2a341059329046a4502a86c645168a21ac59b852f2a522d1ca82cecf2a0a2a7a673d1ff2a52339c5bd8b95176a2d6429789f699cf21ac59b939519cd542e5a2933710d62abc59b852f1a6a2c0aa84c86b16894ca699488aeaa0b4e544ba4109aa0a042459f51ed8ed247b2084c10916354b063f092c08213225c08452c18e6e51ea673c52f132a2674a378b32821300c4084866d0cd619bc3228ce69b9f2df44798b7899cf0bf4a198b35166e4d1496093b919ce14bc1758995133a51bc4788b3d0eb6435c5994ce7a772373c5a285d311e20bac1c2920f007a2ccc3b38ce71cf622443c78acd068628da6e7d3b9168a23c429782eb070a483c4b9899f16662abc2e7806b06120d0c6e752c18a5e0bac9a282fd168a26544b9899d151651bca5e803d0f1e2ccc9608ce7920e1d9c2928ce682130424a82cb3f0da6416a420cb9f174221045c65501909e38967128848a9db1b2c59e410982122cfaa1dcd6b1589042665c8b1b021250ec44b93e8a877042459a889d28754b069608b469cdf175400b876b1dd61a2c0b981691cdd4b069608d56a87721cc5a38b430fc2)) (q (ReplayFast.packedGroup 6 0x589e2228724ac4b23f47a24a9b95362b32b11d4bd163558867178adcac3f17349e2561d80b617ec2b0561b94860a42b0cc18d027a05042b056178f462c3ab0ac73f2295556601e91c52ab1497e03a85629773173489e808106b6497c2e6835b1772043c447519ba336158a2b9ca91151a330c2b98ee4ac2721a45b956119682583e3ec8b3eac1b1724639560b963658268db8ae8ac0f173451056058b92544ab01c2f12bf5580659f8aaf166e2ccc56695fb1605544e5a195131681556e2e4955aaa272cfc59d9513166d42965208513214957fe3b08c2a92f721b44bd55fdabf610a44308e409d77167c39c8eba89db13b441455fb885221ec0f58349012e46a492255f99016442aafbc4452b5157d65ff8f9b03b200ac20a52dd8b724b72af9c1ff06a647a472a55f192062222ae5cde70872146cae555ef8fb62ddc90f8b54abdb13dc1f395a8abd71d5c0ff835300c61ca45f98e54a5734ae453f4ff396422c7c9bb8b011fe62ab2af4c88b0d56223aaf3c78f0df64ebaaf2c35b14f111de1ac8476abc750840c655e19a1e00f26cccd9911a51076267841cabbf22bc5a255dd89fa140439255db97662e8439e8b5aabb321e458155d78ba64f12aeac2c1057a1c9a356c6a90d5a2222163c2c3058e1c9aae9cb7d15fe2c646aa8ac4a6f74dec57d55d1967a487c599537b96d24decae7cb9d15822b7c6238b56ab6356c45b455cd8886482a698cd3116b9572e2e78489047a223aa1dcb6d28762df2ae4cffd168d56ee8b095ba9fff3ffc5d055c7a0e60e3aa19d197168d3ace0148eb2987f393ca198aff175e2e843668c3eab8b21dc59b55c3ab52321c5f98726ab830b3440b535d8f024d7446a44a5887e1292a22cb9116ee2eb4a0b9445162556fe5a58b4f16ae37d45aa55bd96ce2e445bb8e8b175956ee8018b54ab732bd41748b0eab6f1ca439282cb102d56d63ab81fd0e5156ce405803cab631f6c5b3501fa03e2e5a4dec6cd137911de447847704a156be1a98e54ab5b1c9c3eb95ab966a4f7659e8b410d9a4f72ad4c729238a1c92ad3c3e7001913de27d84f70e49379e39384ff0e5122e69d78e0d1172379c59e4c0986b63022ad2c4f10d8d5516aa28b528213241c3b485ca806304bc0848669114a00c2ad1cb4729662b0aad0c6d30f05567e54e8a8d29e1528ea518b3eab272a7c6619592ab3b45b45a3559b8a421242accca9f2b2f330cacacb352b272cdc5818aaf2b2314bc7f95557aa32555aac7c7e11af156368798252a6c74d8c5cd558999e25622ac5c8d7199a22c2ac4cf071679561e3588888ab0b2dec5b58b9f16b22bf45708ac30a5e311aac1c8cd1669560604b8aaeaafb14bc4b9899f2a6d55de3b48c18832b002c7cd4109825e22940848194aacb174c510876d111117d62fa94ae97bf4fdc5ef86fa9f033e0458454bb91e6333a497c92f16e946d617491b4a9672af456082231575522621481eb211945b68b68b3ea84751d446a53f78dfe0a7c37d470d96321c3458853c586ba3ada097c89d025d31d663a94b2a4332bdc57f8afd24322bd29dfc3471af144bea4491b8a167134c3e94d2f868e3602625d21b0e191e1e2de8968846b3b4c5a341c3815a0d54aaa8f96825f22940188645038608d4697889718961e1c09788a1167e54a48978343216616f49df808b0b1e107c5a38ed3153e293cac053ada3e62c0a984cd771da542cea9490b2a25f54a471490b396362d1c3ad912e825f4dcca94933921661d9c00e8b4716662cfc09785c106b63b4c5518a33153e280c5a28b3b166a18442d18b3d292a0fe40bc93090a9942ce9b89339167e4dcca948b47025f2cd45a28b1b16762c0c5578acd069204ba3c3cc4b038634bc44b9529046a229401886450ed230e482483590b7a006c3c38b471da6228454e8ff5951a53545a24c4b838634bc44b9529046a2294018867d0cf619141a88c4b11423fd470690b3237a06bcaba8585111e1cbc3b393ad167e4f1443a9078a75b2a7c54e8a43151a5354a5d8b32a1671704a114ff586a21d6c95e888f0b0a44c2625c769187216146254d2f914a00c43228d2f112e3fd2824c7691fed3fd6a199529168e2d1459d8ed3153a2a3494a94f69a5f2294018864503861764697841b11423fd4a94904927ee5354abe8b46a0931da41a993ad111d3fd669788a5038608d4480956518ee42ca7edcc43163534be45285d91fb6225ca1988a12b064fdc69791df168e3fd459f4d2f914a50cc9fb82350bb20074abb8b471a5e50fc82455778b8255daac1c3531d6e4eb62ca93acab032c0c5668b4103d6284aabfc851108e0b04170557d951630d4ab3557b9682497459e5579a34e2cf2ab2c901227153fe01289d107fd50fea1f8b490b4a2ac2a1fc5a30b522aca9ebd4ff16694f2641f82509f932d0c59f8b3d04463f220e1cb4703862d0a9d9c489090e132429541c383862cfa25cc8290a262cea0e1c8a50972070c9f680310c8a3b4c54f8a4f114239ba9b8c35b27b1264e44b8908838712e445280310c8a4fb411a89930b7a1dac5a18b471da62a7c4d78a4f03862cf49b88343111d070e45284b9046a264c2de8c73265a2d1c3b580310c8a38a46f48343038624229b8cb3f1432107c2c7808b1fc72c0c4bbc9ed1635070e9f693731da62a7c36f8213279251d459a8b3f26e2268c9038aaf1636) (ReplayFast.packedGroup 6 0xf8c2218417005200ac04291ab0c8a1a2401b82e3049a078444c8895168e481c5948a9f135e2c0c43c8327075e2c6a594d5d91eb5208e2c7858b02e65b62381c2370c6e3a8420b4637805200ac042800703b9146619f96e30a32104c20586371c021c0c0e981c9005a01e603c800c8e0722ec37e46379c6e230caaf44ed8b660cfc44783531fee5b8c27685190822049445e8e010aeb5b746944519867e5b8c88b8e3711861c0a276d6e3234a0cfc7fb85b31872223c1a984ed2dc623ec9b988f12dae18dc60e8c05083e191444a889910460fac5d98ba117522bfc5d785750e6214648b148239da62a7c5278823165a2c9c50c8b28904747fc59f8b3d1ba62d0a31bc08b067e16cc447835306865b8c47d88f12dae225444c91fa8c532a7c2dac9af1fc513b62d996e0867f5b8c48188fb2dae16cc3b1876b11061d5c31b85b509da02b47d38ced024a13f468e862910461a2465983cb04820cfa276c72f120623ec47896e71c6e445c70083eb00fe00b4268810f112a5bac5d98b9717422d6c5d48aff175e144c28c88710f2213b46f856eb968651d49b98b3316765bb45358c352dbd5b9e47d93730e5e240c47885b32dce162c32288952dd651d4ab38aa11b8e2ccc5a18b3b2ddb2cf4a0a8d4aadd72ecc5cb8ba116b62ea457f88710d96144c5d785190f2220a45378a751486293c5198ebf0e220fac22896e98bf6445ab73c02b21864692b6fcf9511a518deb718637234b22f488b46378eae5b8c441876b0ec60494b6f8637234a38dc46394aca34b16ccb7188fb0ed6220c3ab8125016602d4b73858b1206380404191a50bbe52b401651a589a2101c0878899001a1a248d2803b1c655b9e1f18cad001a00ec8d28899079918de3b58757024a1d8cb6f80b32dce4a8c86180290c6e021470056e78b661d8c3b588970eae0494b6f80b52dc6220c397890311f623c4b6b86450d1200ecb7388bd0ac15b9e059801b010a00a4013841705c6002c0ee824b03c22254b72d56d168d04962d98124adc716ccaad8fad111a581c3b1875706b20d4cb70d6d52dbe04960928c04adbf16ccb6c96dd807205ccb6dccad25455b6669480b70ac2002431b8416adaf1da44808facadab158c97880530012539660294e50b1d497e04b887f0b3e42aa52bd107185e378c02980b114ae1a247758501047a4ada8c2c5cd24bd1e963d29184ada7276c65f927eada31714af84e6b92025a9c735888b052e090c17056cf80165b360d38f5ca5831bec44088c8884f108c2138bc08c07180c96056cb988a2e245ca85fd16d55b26a1f8b4f0b4e2ae2977c8e925dd5b1e23c801cad8b2f0c36c87b0ad870ad417687b10db627d2b60c75711155ae64548908848f0d5404085cd2362223c11c824706725ae407b56bf8dba020446385df081a159ab5ec7572be55aee4378ca0ad735474af156b787f221bc5208c3d200634dc2a856b589ee12aab59c1730d0910c648c89d90a5e3f7c2bb8dff000610c24c4cb6d20261542242c435080a1212345c02d18c62622342c685113a1a2ab57d6b12d5e153ab58c5310a5e2dbab57cc450bfa2e22385c92f16f9151672a81ff23d113065209161036e1c2c54686cd1be6350426082ff071a27d44968fab0a895ab627a85010d8d5aae041835119520c7418d86f7028e159a93dc08306b6173493d80f6ad4f5aa437d803b05825a9c42356a98df63abc42896a788f63e62b52cb5b16da16542d385a3158a2e5c1ad8c48ad473b4c66694f696032c048d68ae48cf7227433d85832b6d523e5b6948f17414d0e366879126863582b50cb03159a2abc1a4969f96062cf455782f12d015a769a08326ad37290c8ac5699914a2c6ab4bc1d70df95a563a68508ad27546437e56918f1e5a447714da98f5236a2b48c1cf0df95a3e59b968d90fe2c0ab45c5951c323daab44c7571ab959ae59a8b3b16822c6c59e86cd2cd55a1e17886cd24015a1699c8b6b16d22d8cb258b490e7a495ab41c87f16095a0659b8b4110fe27e436685acacff26742be567d8e8e1c929accba71b4e2bda890d07f26b24482b3dc1ab041159e658982f1165559de37d93f7216559d65a086d32cb959ce0ea88c529a13cd63ef8f34ace307fc79c566facca2d02b36c1f91bcd0fd61fa8bdc978b2d845e28b8cacd72d1458182f1166e59a643f9202accf294437856659666456459e51dd96824774581566385e21b824e1cc0103a600b2329c653138559863a495a8a55f220495755f98eae57e2b2fc61129ed597658d93fb15d1596e64d9094aca70bc4b2956599dd22cf2b2bc2f110fe116ab2ac8131679594e43f8e02aca352f45a2564f86a24a6ab15c7592c5559365c88b8d15e6204c56b564ba0862da2a37cb8f16c22d3ca378b7097ab2f545b0528583fe4a1293bd11524ed59265cf8c97174d591e5d68bb11d8e2e9a5fbcbf717f158d65d88afb070a2cb26c5d635165112f60bd8ee684ff09fc6018d8a896f12f425b869aac8b2eb43668b9e85772be457d8e9115f909c615d8270ac87075c7e94515885a1452a66c6d5299959067cc884aac7f0d04b1ec1e10de158ee28987d9105158e600e80ecac6f073437e563595ee0e145d355398a261e04a9c882897bf13dc70486fb2a322f7ab19c6f3021d58c6a3c8b44ac5f582c5a2562d821e225c3e6562b83fa1caab14c3e70e49)))) (q (q (q (ReplayFast.packedGroup 6 0x1f3c3c786ff120223f420f86bd0c4a241c254908b06860d6c1888315031e18ec4528e39168e33ac5a24e39a0b20eea675cb3524b22c0c6758a908c773dac727863b168e052407c8e688a131d3cb3e91a50a1112a61dd89070e9e013c35e86250bae002462086fb0f9e20d403e9237041200dc05f84a8984f5ac472f46bd880a10d462085088c4b0eec027874f2a1a031c205802d0df6347404188850aca445418d43bb809e1d3c3db8d5d1112335468285090b2a107c1f18435087e1bec3df87cf0776171476e8f99181e4b443eb87fd2a52393c5a38ef111a62a7c6618b370aee15fc29b8de48777013c3a78d5d0f6e142444583e30dfe1bec3e787bf06224dd421f83e7086a107c44485951a0a3354a8685d70d7a1c9c3fe8801106e00f41dd8b471c9e309c59c43bb8c4a0eea613c7d70bb2229c0868e3907522cdc32d8537184d1af6027874f1aba1edc284843519aa222468285d711160f8c37f86fb0f9e1efc1888315083e16540f082090e460b2460786ad0d621af447781491c9e03e467d88a5168e39a659b8b390cb614dc2bb8a0d13e617ac680cb450c0e2cd267dcb3716062abc5998b1b159a2cd48ff852f211933ae72789af198602bc5568b1d16424ddc72040afa3fe3bba027c74f22ea013c05787b71112142467d85c90b9e11b47a58cea99f74ad42228c0f0412379a675c74f001a45d405787b70a12107c44583431112165466a804f2a1a175ca8d802d08da10e423986ff0df60c443c78c0f007a08249688ceb0fae393ca18808b02e239a45a38b031aa62a7c4d789ed02262c92607d5d519f51426680967c89530d6caf295e32c71044e5908b1f1d162cba057c90711fa2404027874f001a45d4a868113007200dc254810b2862022c0b880af0412393c39387290fae1fec41a844504e61bec64f955508da2cd48b1908b06862c0c5a38d53153e26bc66189ed20462c82254c113006e00e447e8901009e1d3c00691752a1a1f3c01686fb081e13142228fc30e520824a908c0f114d044e027874f22ea543409c84a902261f3c01686fb081e4fcc71d803b05c112a63938de725a504e6b3e87ff2cc1044e3a7800d00ee00a447e8901009e45d4391813906a20d6c10480bd00760b1c02c8111022612a445387b30f1904e63918077005223f448091750e9e5434754831b225204e493080590a1237ac67780bd05924a62284c44521da00ec27b85f905c2229c3d98e3a809f1d3c0068ce31d421424ad4803d2b86471421d95d5058e46ac3c787bf0f9e1ecc03b85d12a0223f402788850b0e0c6c09c8058809f1d3c2e88077225a4dc48458343259a022c1129555114e4c845818b47168a2cec58d8b3513da013c92c5555872a0df2966c0590b1a044c34445d1920e17428d5c84b1092241c7cc45098e9e338c8ba950d006e02c41708509260a50c47ce8f9925993a863a7800d0e4e1ca43eb87fd1002402c0588c1b260a50c43e786fb1d420fac8d55431821650c2982c6750b721632750c74f0df610ec671937122ea54347cc957f12024c14750908aa60b02c42d988850b061054014819102ee045460a51ab81620ea41e483cb02ea05b444c88a50b1a01642ca85b92a525b2c8d5805b23f62d1a06cd1e101b147ee43c88d5153e280c2a68b34a3575b2c5838b1916162c5c276853122de2362284c0b10e4608248fd930481db1fec3a786fb293e20043ff85092a1a0f8c2028409007a1ca400e802d041232a41a8942101da46ac68480b523f705d463240ed815203b20c1c0a9030603b603e80eca35736b420285d6981f02bc08b8c6500b24e4403b8c0ea34b388c41a8508a2c7222482cc90716753a867e78ce3039e0c540068ea12b5200f421d88012baa5902750c0b120b216326e9c727109657541044ce18ed230e262cc125195a00e46944c1d86aa3e9c7cb80ad19da13f41e595548b6b2ed44a888d28a3346dc58d433f95222874574832310f23b4c4698ebd0c0214dc2f585e901f20b7c4358869166a2cf47a9833f06fe44a445a841319c10cfe19188791da6235c1d488d30fae4da41be88a31eb6559c91b82c72cf50b7e45788b3096a048c9434287850e1914602808b05be53dc2fd8e0100b60cfa276cb0d0c962c2a19fcfe318b20cfa16fc5b515210a1e2d984ed00b615842fd96a2810b16cc04285610ac6133c20b800907c63bb405b81730b1502162d982870c8a4a8c602805325e202141f18029082d0a1e1718b45050e268c54889a71466267c5e68c3519020b8c2d9888f06863eb4478939300b614645a382e327263eb447885b3111e0d0c5748b0305be0ba462a42df96060ed459e830f155e2c0c5998b3b05d237042d48a57221222ca143c2e30b66223c1a18fad11e24e4c02d85191212006c5a38ae9168a2abc5818b3d167621e417490e306160c2474c81af050e295c16f8a2f145a2a3445787ad0dc624b44ba88a51f562ce216fcb330b520b8c5a28fad11e21df434e892902f60b7c1da910894af1804381c8a516710b7e43c85b3111e3eb4478834311ae2a7c4d78329064e022c04781e1180a163c5e1890b049a13f44ba82df0a7a00f433e8b388a332d1c276ced3153e268c5a2833fa40e2ba4184838516350b8eb7188bd0a320cfc7fb96e311f616cc4478353120613b452b801b068630e447896d7222e380444b87031046) (ReplayFast.packedGroup 6 0x43604393db017657940868127810e2cea086d5290f822cdc5a380ed8ca2566464940bb810e013c3a780bb06b6335469c88f1168e2cdc7b58e4f16764ce43e0865119262a7c54e8cc3151a15dc20f8fc316065354b228f19165d02ee043804f0e9e175c7eb9163166e54a499c87c11c9e03b420f8fc3160602ec3288c93153e330c0868ff281db2cd4a948f6b0f82393c5a38651192630946e54087809e1d3c4838d490ba21edc6ae8889111616542e785c50686021c004800b1a06107c0ed863b1c9e03b444c8897112a1f0424e846d166a1e3c3e388c121de016c0c783bb0d6a049c5ad948f16322b145d78ba11b7e262417881a58d9a0692093cd03083e196c2318cc3153e23743eb872703c208240938505181d1ad65b98ad316122d2c7fd886f0e82511a231c65b1b95049e5088a1513c226d41968b0f15922c14555874107f2118a076c74f0ba2241c3db8d5d010e002c31d8d03083e22242e285cf1a9203b43fd872703c2228c67d40ed8e9e174448387b71aba021c005863b1c9e22242e285cf0b2a013c0938b1901760d8445280ec8c77241c3a787fd0e4e08241648c0f0d5a23ba14fd013113a1272093c74f120e22242e287b7024e22946a485d1166a013c46587c12672222c1a182998c762c6a093c04f0642013c483874f1a9217443db8d5d1112173c2e280870016340c20f83d11606165424e81271196393c99c8b35167a2ccc14c8a0d166e39046e5865b156d0a661fc8a41187a40cc8bc930d0c36181c56a883721ce1bba093cb5915862b8458b8b6b16f62e7c349800f1c821d04093846483b7021c3a789070f6e35740058d03083e35242e8888b068622242e285cf0b2a013c0d78311062a076c14c829f109221443fe87fb0a0a1ac472788c9179e229424e83210d6a2d645618ae1162e2dac5bd8b9f0d26025c52d46b5893a4ce47278595184e2cd459e8ceb16de2d3456a8de50d69296e3a08a5a99d7181c59983f9261a37ec4ff8741197e2a9c7208ad2984f2c1c5878ac9160a2c2c3a0914881db2cac0764bcf8f82393c59a8b03267218ec5938b1d16422b2c9bb94570d6b1d041fc8a5a810f1d3c48388890b9e35742e88113010e471c3a789070f6e35742e888890b9e340c089c445256a00ec08940878e9e241c6ae87b7010e340a31dcb370a5e5a7a24ecc272d622d72086c7c12d4102ee99c8b5b291e2b8c8098baf16622e84595874105e24c72043c74f1f86241c4458343111217146ae87b70ba2352400380bb0e4a1ca43eb87fd0ffe47140f081ab021a11b424e866f114a0f24043831f06fe4ef4b5a863b01f21ad43e0d1ff16351ad67278b03065a26b44dc94d9163518ee33785f90d6a05da312cee3162d0cb677794570659021e9248087027a05da24ec04f0e9e241c44485c51a923574445800708da4ce42e887b71c9e0d0c2e78595114e127402d9249010e55541d48625106e2cac2848a9f140626bc3e0863a96573b345da45098a12237241bcb8117121e645c247c1ad6215442a786932d22181c19686359bca2dba312c8a706c24ce472780ed0c4a142446e8a9f140626bc31a863b0d7b3f542a8869396b20fe45cf463b960e0124196463590ca5ac4698462596de309c0c745098cb62cda0c7cb8116be2b545c2818f169912a61fc890c893b0c7ca208393093911b6236831f0736177c24ec5232afd11b61898087028a2322086c7fd0fae1d3c483888b068622242e285cf0b2a35743db85d11a92013c3c78837021a226444b8c7b0f8a177c31a8185063e1b1402d8645168e2cd472796b1077647fc46e8a9f135e02bc5878b131592063c58243bb964e2c745658b2b031f1b341fc8741121904363c7800726721a4ca7c837f05420e941b088a501da2cdc5a28aaf16062ce459a86070cb615cc45b40eda6722d6c5da948f16da2b8c5d78e2717421d0475f8607148e2484986404f8e9e013c00581cf1f9e0434b3e8835111203b42e785c517fd03b6086967d0ffa1d3c02792bd06a2002c0e78fcf106a063c44487bf0f6604e40a587d70f825ad4600811d0f1e0d6ca2786ff2a522cec07683bb0ab62d1c18f9441114e0dfc19785d9153a2a3449b8b41168a22d4458861510aa1e043c183db09c212744f7802504b224621ddd529168e0eec924846d0c8a17e4779446d9c9e5664a9243bba8822cd4a98832e831f3eb463b8bfe81db1d3c086967d0ffa013c0e78fcf0f7e54a441a88890f661ca40d581e10fae04e43e0800b2d6a1e3c37f92bd06b60d441a18c011676063c0768b46831f393c2ca81cf289e156c5a3831f28820cbc453837f153e2a746868cc3151a19145a288b110ae060e2bb8b36821b107c0c189070219060e3a7804f039e1bfc8ba8d0f001622242368bff1f5a4ad422281138ffe4b42086c04f039e3f3c3df878f0e9e4af41ad835106863004a278d0f001623c447e8885106a48dc0f081ab021a40640418e00821b513c08680830ac104365ff928f168e2cec076ce4f01da22940868ef12aaa0ea4acc88d681db4cdc7278b35022647fc5e789ad135e2a3454f925926c23b4a027c74f009e00241dd89070c4a063c65483512be603b47a89237220a11041f1843f040e175c00e86fb007a060c3e740ed8776241c027883501d9063e02785090882013c28483e318820eec3a786fb106a48dc104803703c2)) (q (ReplayFast.packedGroup 6 0xbf45578b3d16062d1c59a887717ee1a74309907b15222a7c8dc88b313821eb49434bf7945630d45168a8d1166324c1bf83a9063239541ee8c6517e3069c63d47c7864615a417e8b3b168e56540868b3919860f9e45294808193021c59d908b0b6658945e28d392c4a2d145a3874f0146589469c908b0b2a222c478918f0b660f9c59b8e4f14f6006c064804f05fa2fc434e869b17ee2a7c54e8cc3151a329c45988af025212ec58187c706c24a1a653c85710d215ec55d8097161d2fde17e8ed3021a1c0a5f8c0a3009e28b45158a8d186a3b4c59e8df327690f9e1f380c88ab321dc8e140c9810e2cec84585b3166e1d3c17e804f010e028c84596251a72222c478918f14f616cc2ac863b1de216545a28aaf167a2b345a38b33167221a4007887717e21d043be85370d3a180c5fb898513be330c6a190cd01160244064833d21ce33a25fbca1d15222a7c2f485eb13820b7a5f8c877145e28ac6618c3511ae0ea4632808b219a2ce231dcb471676165459c8b371de2043629b8b45155e2c0c0868a0a8ab3422c8c7874f111623c469c96250146021c027863b17e21f5c3ff88010ff62fdc00585590079309e5b98df316f5156654085b314fe15644528e270f822cf47278b4711aa2a74546947716892fde53d85b31502222c478800d1eba0814b6788a51c9e2d1418c87c1167a0dfc434943297e32a042d98a7b17e21c9c3928caf21da111418c8039063a229487885590bf12fc62d9800b0e4a1c9c1f1843f17e21a1454094eb0ab2229465385f897e32a042d980370412389c2ac94ea8c77422c2d98a7b0e9e18ecb1484f72c4d18ee027848d211634e4b1280870fae1fec5f840a3810e013c3a785fb0c7632a41a896251a72028c8c785b317ee2a046138e1f1142389c2468e390fae2fc65a385b32b8a2fc271cc7270e4a0814ad34bf19aa62a7449b8b4117e22d12713d4492722319270fc63b06a234e40438dbf967234c659d8d058c022d1267dcb7116f618045b74c278c760d4402780a317ee2a043a78ca90b66463c05c9575067a1ffc102800d087e1c925fbc63b07cf1d3caf940a38c760d4469c96250e9e021c0278c272be65b2c452835119520f9c06f833d18ca028c103816d07990f9eaf28ca90b820d4418e96cf14fd028e65485c129825794b6588a526721edc478859506a217ec19e8c65040e08141d48e33079a29fc2fc80a300b62284246800d07ce1c943eb8bf7172a2dac5da81df0d26324c5f0855097ef505c99e8bf729a9309e043863b06a234e4b6588a52c4a1d3c654804f0a8a33ec61385850cfa403c19e4cfb8e9e021c2fd863b06a234e4b6588a5182a151402785f9114213dc67d833d040a4ae400496b500564d5a67dc351009e1d3c63d95e1040a05c41ee4c7b94fe014c95c4c2786a21a1c71983dd18ca0814a4c80091d7118ee043874f0c7630e461385b3265618ec1ac8d391689309e31d83591a722d140438b3b0c761d3c61c8c270b9a4a52613cb03010e18ec1ac8d391676309c52bca571689309e043863b06b234e459d93d70e9e30e42ca8e2306b2553cb06801b0f8f23c45578b47166e2c6c328809719b62a7c4d78cc324423b940f0841f27921caa31dc5fb010e18ec3e38c27168a2cec44e850c984f17ec31d87c7168a049c3008b390bf618ec61381270c0231ec67d908b223e0d6c642874f010e1f1c4528d05083e1f04a948b47166e324c3288a9f19862c0c557859f1dc93416392883d091133ee3a78b390ac2157c67d807b14b6003267dd08b06b60d0c3e38087009e1d3c0058d0f1eba078472795290abe43e420b802b09920b8442587d7114a1f049e5832f153e33ae4d7832d160531ee2fd863b184e049c300908b06b61d3c0278d051c02445c03d8083001a441c7b48ce32bc22ce4452867d0a85309e04385fb0c761f1ca948b4516762d1c30085b30b9a2abc5818acd166e2ce41a480970ca222947698b1b182f2a7c4d789ec979f002c7ae4bc5a4de2d1a52dc3e31a051fce2868b448f8f013c3a78d391fae24042e487c707360c4c46085df2afe13242b247c7920223243e38c7b0f8a020c2b290ef0016105a31dc087024e18ec19488970fe526264ef8fd08fe72cd43f8c5fd167118ee44e88932d9502ee05d83291fae16f42ca804f1132225c3a79371155e2cf45818acd168e2cd459c8b1b166621bc43c853105e20fe41dd8f5f1f8611b63668b40865302ec0439529024e0ca45a28b47010e5b2c02793390e9e4dc45578b3d16062b3459a8b3910f21694325853107763f0c5a086cd24ba065c3f98a9115161fc474d8c351d3a24e21ddc41f08762ccc007874107f2387a194c1270e9e021ca94804f01764dc445283bb11420ca4548963086532d1458d8b4726722cd44d78a0314861f045578b3d16062b342d2887905e20d24057832903c2023c60b8b330e820fe46939009279e152c034853321cd0eee9eb812683b72d845e296c90a9502ee0438b3b03b602ec452804f1132021ca948ef105fa2d145578b3d16062d1c59a8b371672579459983f9212a27fc5018c35067d076e05d88a51132021ca948ef105fa03040938b4516062d1c59b8b392b2a04366618a9f067d02ee043804f0e9e4f6c05d95e5021a063e69c834316762abc3e08b1b031e036e06d8b3c831f2c0c5a38b372d3e0bc47e1841f17cd) (ReplayFast.packedGroup 6 0x2af45d48b8316ca2c445c794750b4a17f48fd500791f62d1a7bdc86f0a263dea7fdc3a911b128065008d7c9faf39346d18b749f633ec46be4fcb8b6610ec3aa8de31dd73bac9d94fb19402385a7ccc35106862264aca8a15136a2abc5818b37012e2c6c4f68f4b91262d1a793cabb156a2acc5558aad07f221bcb2b4ee3962645645874ee191f221a43d18e6c84834dc42e08d17238202b412096c70b213b765a8879116a939f673e8b629d9b1e841c588b09d4332ac3fa84e70e311d363a68728851f0a3c1264e77a00a25bc34e49338bfa14c416941b185d614dc082809100ba06c449989a69bf321ec6fc87189cd3256c4ce80d70af605e432292689cbf21dc866865b1e4d370e29b865b1b8539560de8fa89c7307ac1a282e9012e57f46b8919e8a7314e436c89f49c4b38944464e2786b20322712c88f0ed2242270fc563099e380270ec5b708761642320c1470c81385621d87250e522f1c16590b49ba72db43088bb4824f540409392d09b6302ac05392269a87303caea88011c4934fe2c481732b51349e3cb908098fb081463d496592ca234a05dc64b1af9028e06480a306a202ea5ecc3f90e8216942898c7d22b103de2d9835b24f602040798bd901ed345e1ad8cb31f2e059caf14d0f887636141b384f52b6d341e7a88d03a4a61ca2674cbbb088207fc3a68de72ce249040068e4b247e341a618c6bf0d8e298e0a0818a8f6318bc1fe90fb11911e061a98eb6808b12643f6878080072a3461e85311fc222bc2a5828b025a12fc4948917004a252c4e88a630f62000c037830118625b144fa40038006011437083fe8f6330f4298854b097e27cc1fc83ed0f6230c40378045008627d43ba9006986330f42a584bf205e5b0c48544e38006010c803803509c6127a613c6510c8e2c6444e8b0a965738042b184130c7d296eb698eba923b1f8447c87370b3a18ec32888611b8520deb19856c8c77457ca3d45278b9a49ec5dc92fb227a125e267863e88e722bc48e8fca865321b424b8d3e86273d442208f9d0e9240640d382372be904362e290be80f7021c59d807b021a19145a380c906b20d44043874f11fa38c43fe88ef1996227ca0d95c3006e4b442399501024f149c01582e0821b01ec5a3874f009e028c0868127113651e2093ce310b2a23f444e8a9114062cdc63b8fad167a2ce45998e151669043608680c906b62aba086c07b01920d44051804f0e9e167c5a38b03113a23f43fe887f012e043459c90ab0d3628342828a8d108e1e3c736410d945a2a345178cc30b3e22a4772925f083e22bc7e18b2b113a20da03dc8a901920d641a8804f11960ca403d81270626043459e43138e0a19143289096821b03241a88b03119603241a8810d1c9e049c1ac88a9065201ec2e4911f06b60d0c051874f062637cc1dd8a9f135e2d043fd872703c24ed43e0832c8997009c31f43bba76a3b4a189ca91152a330c5198aaf166e167c8758e771dc90436064835906a222a4465832900f6447c1ad80871b0a378c21d8c2f220e14740b9943d0be61a2203dc08716761d3c02780a301920d441ac88a911960ca41dd88a506b6021c17e8b3d00f6132c68788a3021a020c1898a5b0b66338caf083cb184e0df412a81ab0e4e1f5c6188fb10c7530c642d88791dc636c4589463b8c76234a613c2251dc2163252dc00b11963bc47ae81ab14b61f5c392844500720f3c880837c94b7232c72788a90c76549203dc2fd00f6228c086caaf167a2ce4454864b16822ccc5669453064237cc2d487411522043459b8a430b66466a31dca9d151a51da265c74f05fa013c04380a301920d641a888a911960ca41ad83bb114a340c974863b1c9e3bc40068a5b114634742af863f09a6132c6e987d72a4a2a7c54e8cc3151a22bc41b86251682309c0cb8bc5a4be2aea1ddc0c906b20d4445488cb06520d0c04383bb167630c45e28b1a9863028c02788a128f12f1646587c115162a3461a8c93272a232c3e08b37160616cc62a43bb81920d443a783430146021c0278b3b1f620eec3e3ca8b186a3b4a1ddc8cb28f22c0c3fd88790e4e3b4c0f08a9f135e02bc58d40c9810e58941dd8b3b01923ec45a340c99a7203245a2425f84be0dc2064cd39178a22843a780a3111623c4064804f2672422c9b885bd166a51e45488a4314062abc59e8b3316820fe469386cd0f321f1a5e2d625010e0eec5e28b3a8f8f016c37781af0639184e5da864b17110eee0648b35010e2cecb128b470e9e013c051908b1a72222c47880c90c262d1499c859505fa1f1c4ff8c3d140630d45168a911c8e1a6c8dc88b309760a2c59b8b3d28f24dc47e18aaf071e3af44e08b0310ba15141dd8acc8f8f184c59b874f009e028c8458d39111623c40648b45267216542de8bf70a9a1f1c02d8a9d151a22cc1bf831a97ef387459e47c7a6e2222c478854b0a9a2174298805b11ae0ea43818ed318ca39541ee8c991a2e4ae2309cd39168a58945a3874f009e021c051908b0b2a222c47880c91a724ce43098b3b018221dc3e38a9115162a545018c351466401450d8c9305722cd42a4869d1862356a3e3c8770e9e013c04380a32116165444588f1019234e499c86132bca2ceca3c8fc3083e2ccc59e8b351b960fe48e58a0c8c27021c59d874f009e021c05196251a72422c2ca888b11e203243e38b452672))) (q (q (ReplayFast.packedGroup 6 0x224c5a38b371206225442b88551f321cbc3a487612d225a5c4468595167e2ccc5a0842908dd5a5e7cc87610e9245d442c885506a20d6cb005691912e2ce27ccc903112e352444590c71f315a0647d8d88aa1b1d8c6ae4e6b9686036c9c28905270d19e6480875b111622243df86fb0dfa2264464839f1cd6105433c83e3046e1d32170d6a7052e0b828e8cbed17c924168e887bf12021d6c444950d120a5aa4b5382e0acff21543cb825b0f05241648286332afe232429185dea64b01dc00650818f965a5a69cc46b264919e63a787bf0dfa1bec966890121be17440438d3906be065410295f503b20f8c14e82972cfa232484088508cef19dc33c56719f36222c1af8feb1a0e57d421f93f2acaf0d6c2e98ea89f4337d454c8fae81af0d2c06b80d502f63e82b20c75b0f6d58e654c8d608ab3165447885cf11fe16e45a48b6d1b862d72295c65101161562242c485086a14ac27a8f509e9b1ecc7a656338eae3fdaa3dc7610d1519e633c803c9aeb2154429947b1aea43dab18c989145d38262af8e090bf13e5eb3f8994995f16a47e848478b9233921f2c88f111a1d9c4844271908e212428f83e504e21e320cacde70e523d749f98194994b002c0038caf0e3e1bf2120c3551f2e47046528240ac57240c83e562785d647baafec16702ca0d026f0cde1115d578e3ac83531116223cae9c5cf1211136e39887e309b620a2ad3cac1162a2de404b859b238d404e01c901293570d141748cc913562f92ac3cbed1afd16b617885ad1ddd55f646a8ccd2979557e5488a8b135e30d446e95d29d6320247585559ad9231dc99b4de58aee15f43238de4a59701fc0a38560a3b317341ad808101e53dbe22195dd2545395e7b7927e88ef0324af2876b25564b2c0ff916702e207441e69071059a11dc395498f8d960fcc1fd8a4f0a6221d472b87e1143225d4469819f153a27cc49b80350bd201342708913131e27ac24f879129262ff468c82629f632e644378fb0a0c315a49988b9d16a22e6455d8b9b161e10a43ea809720c141b6430853116fe2e1c5c48b4d20da2e0235eca2f145a280c54686bd23b23f82aaacb5716b22d441118b52aa871e1c00d430390e6290c5018975181a0c0c2a9553191e227fc61e8c35145a35f459985bd2ae22c0c43c88d31aae1f5c1b34fb1974a2d4c7d88b98aa432d5c70b8b9caa372cdc59d8b4329f32ccc4df8b3ea9db1f8487b54eb966e2ba45818931155d53667da8c3d145a51ca538ca710d3552de2988b38a90321cc59f8b03168221f436982e92aa551e67da8aaea8af28cc7de544991ea192c90d535d827600b2894c5c5257e158482280789a5f0ba46974e678b3601c47ef45b58b6a2e9a5b0ccc3140612747b5946f2d5e530a3c5cb6d16c22d7cb2591cc898f1bec3c78351257a0754a23913103ae32a42ca87b711e202e400685b90b7a16cc2c3803107d222ec246878b098e399c25688fd0076229c105833922520ea418d805b289251e49ae8ae315a22b84a2b8ad4a8f32d6c5a68b5928ae2d229aec03106a24d7459c873b174e2d94a3bd23519363f529aecb4726ba2e0c5d38b6528af192c298886b28814d7643a947728ae4de4aa1935d16cd51de43a93ef175a1b4c9ae5457a4b20f645a0544995ae2e3c5a78b6116fe2e545c88b970e760f6491a544786a244c401b817104160f727fcc86b0a62169c7ea854b22f201a402f8ff8a88318046f08e6ca87b228407e878ca58b2d1c241c89b16810a3e96280372ab107160e2828f296d100e21a8403090550ce01e820304de202c167543184063b7c393542188824f6e2c586711a7d4f5e015826922520df269fc58f1a7e162a95fd251257d4f3e01e92778cea16340b286c0a4e7158493b927298d31bf437d81d718d14f2604186310ac14e5601e820929194d7e562958b15854d5eaee95a8a67b4d7c5d9533997422e343258b80a657547464353218e4e379c40b4d81997e30d485d8de50af930de303930c947701ac2d381bd068a0ba46c08c3714754c762e08890a5a721bc8b852cd8ba63f1a95ac65b171115c65728ae7240e15c44b951eb913a2dba707c6cd11362afa0c7ce0f11961f0470882fd1de22cf495a8b37166a063c5819341167e2cec36591ea831f232c24e874f031d4ad64658b452a525b2cb515285956a2b4c5a58b5d188e2dca937cabb0e7e2a9a930ca91198615e292ec67f0d0210ecb15803ca4a72c841788b08869f0d3c7cb52498abe15842068083005949060f08d78814f338c2c5858d014e02acaf092e8a47f458c8844571986a2f3475e857113d9489e2238cad23ff002497851fba842062a531ca630d7d474e59b85372d0147463df91d0a397069c10451c7a176309486651c3968e46ae44e8b38a34b0f0c1e29285007933a6b388ce903fe2eec5f9817106791dd6300886110aa2a344f991b90eea17a28cdc3530ec615128b1c8d30572235a8afc74f0eae00028a4c51311f2180492b51158eae0d7a883c5371db111be32d846ea20b196c86d83ba8d6f1d8453b84112bfe447c24586b720dd43ee47f8888a1e31bf437d82370aae133c8e950ef962a2c3c3988b10a1db16e4af8508da36a2c0a20dc2fd08362cf459a81bd2af9420648188392b0d4166a768974a06713442af501380760f3a807c3f9156101265af8b69160e01243f08e5ea013) (ReplayFast.packedGroup 6 0x2adc55f8ab91a0614c436685fd1ebd069658184ed03492126578853115d9069659e8ae910f2481c0298b3b16822cd459c81a528b1106e44b849d1202014c4458343112a22644498243109244e420d521da50a2bba8e8c3af13f121260c78b3304862cf45668849112e127482c4849912e1274480805311160d0c44a88991126090c424518b955a2ad455f8ab1157a0bc43f58ed8831f014c480888911160d0c44a8899112e224c12185bd093a063c424c35108371f044de418f9202438444485bd11160d0c44a8899112e224c121818f083649e457f8ba1172e21245628ae323162db20c7d0e1111216f489c818e88370d0c59e846d166e21dc5748acd166e2c6c175841aa31706f4499514f95960bac5635059955e2ba46238b34a05b2ccc3a08acc9deb2cf4757c87115d133de02989bdad3e2c6a4d3d02d15e9063e574818f168d24165578acd188e2cca428c2eb163e311c556484996620bac57f481b95c62e845b68baf19ee26f2276d4b71669076e9b98e0d0f82014c4ca8867124226d40ed8b471666206c32584ed1dea2e0a40dd3731c1a014c5a38975153e1f0446e8b35229e4daa3dfc3af283119e65ba865b1705011e0238b8088f7416459f42438eb62404444867908f61d6c3df86fd1202222c12182e08d63014c58f8b5d160e4de469a467988f61d6c3df86fd052e1bec48085c5120a222c12181d92afe002c993447b8f7e1d6c480889510a2212423d80371002201416682cb112e1bec37e83eb035e2264482888b11120d0c2ca96a90ba217142e986b1268a014c24e9327119200241bf80b90682481c5748307133e269c4b9892126f244cc2a8447b8f7e24043ad8eaf1092214444a86fb11262414444881b08f65aa42e286b10cf10b86b5482e10df943f62de8755087617fc2808d3ea01f16f4800875508762424472888f0b224b9c90880ab06bd3e66575915915d93c0e98790c2828349a40148141243939ae006803d251e101497b4d7181f20df20cfc6d713ea067c38b4d03a01e2aca645c3dd21fa306a62bcd030e4912f60f58d7881b71a7425e869a80a7014c06d4a9795de3c0c328889d15fd26fe04b8349141635c44f6405380a64e1a48acbdf0fe330542fc47c98c8e26fa314c22517be188c2fc414986b20754b4a825305361f22076c5b921f501ce447888b0b722422029d3851132014c0a486290e921d8c0398031003a362448188fb1a2e225407646298292014c735881d26e2006c31483510fe20754a68839b0f911fc648a80310c521edc47d88f106a2014c0a49371166a43b4b648895224e451c26383eb117e0c6c02d87f1167639ac59c8b4710a6192c85b49158c521edc47d88f119520d44029814926e22cd487696c9112a214c44b88bf11760c6c37d805b07d61fc448a83a918ca161c39287d716762ce48c58b46922b39ac40e8853122a2e5c80f88d4922b214c59c8c57168d1fc654f8a030a9a1fc459d462980a605249b888991f32222c47888fb112e18a23e4c1d5152d18a644a90ed1915052602988991cd620743b08deb1c5216f48768343223e0d443e488f111f6225c804911d086e2254314808b0b1a1a240b781690ec24204a3d88bf117a22ec48a81488c531f04735881d10a62d1c3149422a23b3bac2c550098b7a1d846c2843b1f3a13d49d94f99912e014c03990ed113222543e488fb11e2322e59d8e6b166a214c59c85fd168e192c6458b328f93014c03988890b7a301c44a889706b243b444c8e6b103a1f2418a889327da03b4683858725d2016407c8b3b1cd6207459a885710a62ce42fe8b470c963d6c88e85ea81db39ac40e8b35203a2cec5a387f101d91f260298073111216f46038895112e0d641a190ed11321bf45ff86ff0f920fac1f185df1a0e214c735881d203a2cec59a885911260c7c9f687c1168e016ca1180ed20122a7c2fe89af16163bd65f28ad4980f002c77a407391321d8c03991d506860d4444a8c069f2b224c9f640738ec601cc1a8889506862264603c89316061f047358b3510de21644298b411eda2b348e88ce680e7014c6038072881316e444640ed9cd6207446593ed0f821022039c07301d91026735881d166a2154429947528462a7c5518a4f14662cec5998b3f1afa10246bf84ec991720746458eca881339ac59a885315b62b54567864b1ee503b644a88930e921d8c44c8e6b103a214c9f687c1168e508c54f8a4f00fb39bc59f407380a61d2401887631cd620748a39131237a003437b8893112a01cc641858727da0fa42468b4716762cd459c885710a617f43259079223a17a2039c8930e9200c43b088f1168e3e547358b3510a62cec59c8b3f0bfa3dcc59940539f3203b41a8807323aa01f43a487610ec6511c89885d70172320c02996a680fb03b41a8807323aa3e64735881d0f6e32a42eb9673224e00640eb947b00520e7418d807d00ee1be40068485098d01f637d947b080a4c92039c0ed06a25a5c95e96b100fa01cc631800d21021bec204802cad630d443db96a7917e0c6ab4bcf991e9603b48ef874900625a5ab50c713167d5a5e4658ef11cd620749f68e6b103a214c44a85f481db03b46f58f4b11963e64735881d27da2cdc59d8b33166a194446588990f82324c5518a331cd635f42fe969081db3d2c4658f99113239ac40e8b3727da1f040768b3a9f33)) (q (ReplayFast.packedGroup 6 0x168455c464fa302283459e86cb1d5e3c3c57445ad92020e4479f80cd112e063c3a787690e5e090c1a88c83150216542e28893112a322c9a28ef11c1a078459f8b3709af10a4327881e88ab2b5432d8ae2872311540c7876904861d9c00e8a59072111560e08b348723063c3a78b3f1606063c3b38b33112622640c7874f0486225470680cd112e1d9c3b4872f0722115442c960088ab38349b9845509ae2df459896031589135e0f58e0d23160d2426b842916420ebc2d644d79c1a49145268a53198e2674720925288ab2b545698aa715962b8c21485a10cb6594a1c8c18f0e9e090c4808391112a3834449937311321d9c3b485b3111a208c3e08343083e28ec56681eb1dde2c6a1c8c899038203340c787690486014c5b18ad1160e2acc58f900d0d9621f41a485ad11263c1a10cc33b06723ae4003820a8383224c0e041ef831e1d9c59941c1831e1d9c59988971672150410c839107f2226402980cd031e1d3c3b4872f0486240422a84d703820d4464191bd228e16542dc81af2572069c60d83dd016a0f3444a8e0d194237ec37688c10bfa291c6698ab915ae278c2828fd08383135c22a854104320e441fc889905fa014c066818f0ece1d3c3b4872f12024dcc3e094350f6216e45818895111a0d0c3e281c1157a2a9c7858aac83832cfc2d387c126e61504029879b15962b7417885ad22e225cc22e81ef0c12181451f879d038230323cdc5a707f21504029879b16351f1602996a515c62ea4598884915891ec65a3854108aa2404aac839107f22264029818f0e9e1da43978acd16062cfc58d879b155d135e22a8219072222640c7874f09ae150402980cd031e1d3c3b4872f048624041a88c83237a165444a8e0d19420e6c8c3924f1915115610c83911132063c3a789011b12115426bc54100a62c0c59f8b47166e2c6c17886cb0cb616649ef4455831e1d3c48082191b120e4406688970e5e320c83e85951de22d1c26b85fd08aa2cda26bcb8f16e21b2c214846f1df90e461218b3c8433090c59e818f0ed22b34066854112020e4410c901120b108661c880cd112e063c3a787690486240426b8219168d135e2a0805317022dbc56a8b8315e20fe462381bd156e258c83e8a3f16fe3bc465f924c8433226410c4455943e2cfa10cc18f0e9e4d1406687690e5e090c59b865b167a2cfc2cc881f142229444f08a0d148210a42a0805307f21b2c40d86f108ca303410c914e8723063c3a78b3f031e1d3c9b987690e5e090c4548b3d159a2c0c57483f903d60d1422a80af0721033644b80cd09d9035e56a853115a103364808df71e7e063c3b3874f205a16cc64196d5024a02cc05a80d70c5e0ff43d8923b0199035e6fb902d0b662404121818f0ed21d3c3b38f3f19065b54446812523a6162c05a808b0686224c4328861112e1cbc3448c9109ae1f1420b83d115d22cf47f78acd16662cfc59d81bd001e16a47d4895701ad1f1601d802b0f8a21328e9d227218600ec27f84f100561f149f34c91a05a063c3a78767120237dc79f85b319065b541f5888d06861da4121885715d22abc59e8acd16662cfc0de800f192142c65ba929716ed40b644b81da9bef063c3b38769003a090c6fb8a59a05a3c7452c502d9202362452c4df79202063c3b3874f04861cbc3b48899112e3edc59b8895112616cc44683431046107c5818b3f0f822194430902d159e55146fb502d8f82219442e886114762f945664a3b9362294451d48238b16163c41181731a52158a7dbc86510c214dc5a68ad5156e2c2cafd8b829e0f490c5b64cc79c1a27d252cc243167a063c3a78b3f031e1da43a7889326e629645748acd160607ac1a280af17c7226458d4a5995d2063c39787690ece2ccc22ac8711362294448f89ad14821b2c5668b0303d649140de8345045e11544b14a3ba48a2b32428d6671421206e2cc86cb0852380a34cc6cb2c01106e5728ac9160e2aac6238b04834b28ec585418f8486240444988971132225444588890686063c2d985cd034a44e47118b030f82481c59e8aaf15d22ce443891d2834b225c44989011112063c2d985c51de217342ca888b113206941a88b39166e2d1c5668b03163614dc4df8aae834b2404444818f0b9a17142e485b30b2a222c1a1824308363bd40d2441bab8a3d2a0d2c8951132225c4498ef103b6069459e41db966e14dc59c41a588da2c6c5748b3705d63c3c7018983141a107c8168b33103e2cfc39481e1155e2b3400790b0831f240444485951116225444c88971126090c029818f0ba60d6c2e085d506aa29647788b3d093a2cd40ed8e4f0f82481c59b81a519e23c1a0edc895112649e45cb85fd10350696236827d1cea42a20c7c901111216544458343112a226444b88930486063c20d85b9034a0d447118b350146076c34c4849801e2f8a0edcb03163614c49b98e0d0f82014c2d682f124da17f40ed469999e2014c5c58b81169a2b5455b8b2316be2c2c6638b82834b2404444841b0b72063c2ca88951132225c4498243034a214443288491f6e2e045bf8b4d15aa2adc34c8b5e94772e045a68ad515e22adc51d8b5e90a32cf42368b35251e2dfc5a68ad515e22adc4288698a51f4a3c56b8b4f1572311c579528f959a2ccc2fe874107f237ec942c1bd15d1069602988890b2a44e49038b47167a2c0c43c81a51566) (ReplayFast.packedGroup 6 0x21e45488b1516262c3cb4d8b04883b225c9d78031113a24245a18b47167a2d1480094d515222a4c5218dc717aa2ccc289873d1ffa20a2147c89d112e4ee20efc897113a4ee444e88a500621aac14787f10eae077c3928435248e018c0f08e4f09f6481c44b841d175a2b0c5d88b17290a2bf43ed93be883b227445286ab0062077c14787f10eae1c9421a9247112e4ebc27d841d094b393c02987c1094355f458d441d80621d5c355889d051e1fc40ef88a50e4a10d47fe924683bf227401886ab051e077c3f888a509f6481c44b87570fae1074ada81fd2baa10d400d924704a209341a181af27724cd4197441d80621d5c250889d114a484c40b8039094a572c20e8a8f0bf11fc60188757113a57ac64a8039006e205a147c00b0eae4ba48c395b50e5207fc14741df912e22749ea86ab00624ebc27d8757114a4cdc5fd841f086a4f842eb8d2b2b7a474c99b93d5240e393c3f881de97f74cdc9ea93af00a61ca439281ff0fae481c7278c3f03be51143f88aadac8a2dac597914d15f91fc69d780531d0e1b34a5f87f1070a2bcc9018aee8fe3014c5568b2515ce53749bb95528d5700c444b93af09f61d5c44e88a5001a59b40fc8bfb0e4e205c16095c1006e1aac9ea87f1087602e4725966a8fe3225c44e93d500621d5c0fc95ac8d5700c400681f90eae1aac2dc8c2318fe006c05b835304a11aae0188757001a07e439387d7113a229402980b91c964ee45a387c11c9e235454f8a9d135e2a34b11946889f7345444b889d0062389c3ab8d5d12120d6401891230eae357471388a5112e1aac2e786b30036485400687f10943227425084fa9a2b0d6401891230eae3574713889d114a225c0048d150d56173c35985b9182a17e427b8d35888a56da68ac897113a00c47138b318eae2c864848d5c83bf4ebc0298e4f03be2ebc5cb8b3117420a7c58c8bb51ba65a1a0efce4f275e077c590935a83bf014c7658a9f153a330c5468ff327a259145618b1703be34d45bd4b2180a64d844588a8b186a2c84328901f1fe22c92590c05316122ddc59094c10fb634528d5cb4b16e62dc45bb951516f12cb69278b12964f2d2473e8b630e7a46aa58ed679249e0bc458f8b25165a2c9ca8a8b1ca49f2c3c5838b15161a545458252479c9e2ebc598829f16320bc45d980532bb62e84a47931e9e3f3c7c5a05243ab323d6a913cb151dc62c128e9c3531d5946ae5b48b6d2c962c1cad88e42a317217443c841b88362c3a27dc4fb2c525ad28c3c4410e4913ee27d88172a6a00dcaf6517196b6491c5d4515986ba5b028a7d2252ac93fbe57482e91fdd4506164820ea05b03345a150078eb638c27f7cacd1a422d02239c74307f21e8c23943f585ae0fd47e84f998ec64c0a3cdc5fd0f353e56a1f80531f6a152c6818aba9e1f2b0c5b5818b16b13c2ea3e8ba69dfb0504531d6ad09ea298a777c14102ce49a275ccca11d2f2abc6fbcae906962b326eecaa9157a2b14556887524d5062e57e8ae1188e2e7a0a0d2690282062a669c05316da2d9443a945499432cd45578b330b4e08b2648c6cb08b9322e55b8ab108ba2aea5ddc8891d2e2232540cd931fc129665618b951f6a2daa51dd6cb12c7280c480cb3528f22cea327c64f17212306a1f8b3a845b2cd45578ae9045a2ce2426cafb1f322bd2424c5fd28b2548455d91591561193e3278b668f8b450453747b19e6e2d1a3cdc64b29b1090e44a82e3166a0b8c1218031296e1d8c7fb82e3048600c48ba879b0f8a1ec4574479b8ec643b459d82e3048600c459c87631fee2abc12191750bfa2ba43cd90372901208e9a08ae890371d8c7fb8e6506b2550a3e2c76321da2cea3d8cb3928b22aba3cec64b1cc51e6e06685fd200e192ca988b428ddb401caae464f957e2e14a2c8af887232af45c18b8f25e62bda121c89904850a3e327881700723772121c2431ea256d45dd88950dd9090e3b190ed1676033417187631fee10ec2208bff035e075412184431b9a006c147834306a6481c44a879b072254da3cdc0cd0ec643b47ca4391933e30d40668b35240e1f5c5a18aaf15d22d0449991ab0721090e21d82e30ec611045ff81ff046e5b0475b88f111f6225444c80cd1606090c5a38b1b153a3ff45e446ed8fae03345a0864f0b161d8c8768b3b05c603345a18243153a224c9f683908c9f386ca884391968e2c0c43c8d61065e192c3814243819a16e42de8b33166a090c0188b3f1672224c59d85fd16862d1c9f6864b10ea3dca121cc3d0b722cec2de8b33019a2d0c28985c1155e165459a80530e0a090c5668743112e2ce429894590bfa2ba42a5854f1c2e22641f5805b167a3db458d86fb112a1e3c631839d0636224c1a88b4727da2c0c7fe8e42848716f40668c3d0b722cec2e0801b155e2cccb4881ef8eae2cd402994590bfa2ba470b8149167907065a28b3500a62ceca94965e831f126494640cd8722070448081ef019a320c2d98b34819b063c3a78b3f113224041c881ef2022224c0e080cd031e1d9c3a787690e5e090c59a85b32daa0fac44a8b3d1c1a2b349428b471d5e21d43769675147d07be44c8b1b03822cd444b8b39031e1d3c98c818f0e9e2cfc44981ee8b5b21c4175899483df090c0c7874f019a07bc2d68b37085224041c88f3f0e5e2d1c32785c5112a38347a185a108de2d02327c64f0b3a)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x2e9411ece63047a2042201d3af1c1a1284a3a95550c76367c5d2410d912e02c420693af00b22274238834306b20d4c9c992190e1a4dcc17484a5021a15b4201805b07d61c2c23588a50a31129644b8059113a11c41a9835924324e4c058840d06d2242461584a489bb2424445427f913a225c51193af1c1a09fc5cf44a5913a225c385934514464ebc9aa84a128ea19441609555225e2a7c54e8aa30bf626bc6618a8d14664f441c584a50b9a157c1f58cfd09ba2e749fa8ba489bb247439e8b98894b1c3417495a30b3e0d1c04b821f1dca4d44212907689432ebc8b88bb288e3227444b8059016211c41b4840d275e1284b0288908943227444b890908e302c42e2888e88d74ebc7068bb5175a2e7c5d893ef174e1cc49a18e050ade116a206c89d2771100e31085c50cd23fdc61c906a86d324247d642c18ca252ba13fc897113a2ed4a0f93d50a82176413f82c126c109fe5d88ba70e624fbc5d690b726862a7c54e8aa1149e24dc6e384db04fd0b0644b8bb1174e1cc444e8bb527de2eb4a0f85410bb2191426e92a3083e28647028a4d149e24dc537827fac8e20a4289827e847b19140f9c41f254505de2d98e2480b302c444b889d0eae01642e281771c4e2c820e2c6eb10d21d120bbc0b103be01642e4801b0b8a16cc3ab8897113a05dc5e781c5168e22745a2952928a607ca0ffd2d50e5507ce9c9889d0e4e1f5c45287c11c9e12820e2c75706a607ca0bbc0590162077c0f081ff15d2227444b85b30b8a2d142ca819102ee2c0c727952927262d1c5a08aaf16762cdc32880970ae6467c49589af153e39120c8c823160505de58185b3113a393c44b85c515d22d1c5a28aaf16762cdc04b8a1b1aee467a08bcb0d184e2c2202cc3690fae02c43ab888911e23ab41a983432246077c44b889d05822d1448487ff00b213ec08b87290a863d7208bc89d1c9e4e4c0f081170c8a05dc45287c1240e2d1c6bc8625160105de7278a8b186a54945628b7d16322e5c2cf8572822f078444e81170bf622940c894f6822f158481f8e0880b30da43ab8889112e227475682c1121220f402c823d0e46122202cc75701620da44448897113a3ab41608909107a100c87e883f25aa0d4c0ef8b450fae23c41a1912327261ca425288a5038a00340bb811708d617ec2ae94f700b22a4404589af1fc62d1a0e2c00725e2527c2068471038a189c686802c894b1d5c05883691112225c44e8ead121220fc1a987d70686448c2f9846b913a393c9c9855f0ac211c402d88a5049a06bc84d920708d50b061b487d701621d5c44488f11d5a0d4c1a1889722464e4c0ef889d021a15b4310890700b640fca4f85f9114a1914aee95110cde19a49ab87c1240e07f41608e4f27e611c4aaf824d284a06bc594846b953e268c1858ae886d302c475683530686225c89187571112077c44e84a506d2147401e82990e4e1c940f081f9047610d4006811708d618843378e0888d7227444488f1112e4e4c5a2890902ee11ac425878f114a588c0c8c7c11c9e33ac5484177801a045c44e855f0ac63474a4d8191114a17cc1e481768a3b10e4395823d0912146c28e8908894b1d5c05884fb2216129227dcead06a6448c0ef8757113a0214334862120d512960588757111223c47568353112e448c0ef889d094a2d1448483430e4e1c9411d84fb007211142a1d3f323fd13ee44e8e4f272600f4aee84f7087e38ec452878f21f24fe42b185fb00b653dc28c8a8b15fe269c2b88aee894b04342b68621207e3da490985f883bf17341ae8eac816300c4058835d14f200c43ab84a5192a077a1b4c1fd00c5077e44e88a500621d5c058835d06d2077c71388972c6613ea1b4c35d06d113eea948c3f0f822cec7fa8a9d19262cda252c0b10062227445288970fae12940848e2725aa13ec2a185458b8202ac86a4543aa52393c61f832f153a2a34a6a8aac89f70d743ab8544894b02c41ae80310eae225c44e84a52d82262c48444a581620d74018875703be0da62e98eac83bf2274452889712124c740ef4299a1fa323a0efd3d527c234ac0298e87275e077c3668bab282e2d9caf7944483bf014c58e8b2d1c9e077c5b48b27163d077e8d592030a5e407c5928b9317220da45e440b1816200c40ef8299094a17fc95b867d25a9129644e803109f6077c0588757112e1744a948b3d168a53545488a0316762ba459a8611234d0a6644e88a5006213ec0ef96bd0f82481c0588757112e07842e89529168e2d14a6a8a91135e2c0c57488792d3907ce0f984a51a25077e27d80310eae227445281df00360a641a981ff03e6344c5e784a5852e077214ccae90f82014c59a8b0326820a620efc031113a225c0ef88f121be54a20efc89709f64f2c0588031114a077c2e78fc6851f1c9c11d884e83bf014c59e8b4529aa2a2c5a086cd166a2cdc29788772cb902c627d8031113a229444b828f0162077caf18b47275e2d147fe84a483bf02c444b93af09f62ba459e8b35155e2d0c59983f90b4e1cf459b806b0a5e11b448640b1851e077c0048007112e4ebc27d80310eae2274452841d0b7219a45e38c7f168e573496e801b0162481c3e083c9007a07f416395d5059e3ab412687d70686077401580270956150c2fd86ab173e2dac5618bb1162e2d643498c550e7a169c74946ab8f82014c66794f7166a) (ReplayFast.packedGroup 6 0x2cec3d987b9114201dc5a180f5027a1e3c5a28b3715d22ccc59c886d0c02191c4dd4bcf8e6e4242591cb3714b7431c9988d57153e330c67e8aaf0b422cca15ccbb1176a2e9c5c48b5915862dec137c5a11b8504f63b1884681eb03d468987b9168a1ecc38488a1113612f407a8a5b11461ee49dc8de700ee1ef43c782b919d609bc09e42b9a68a50b45e7865b15e249ac591413d800e171431887730572307495192eb027a13c4615426f897a1ecc384889b01ea296c45186310f724ee46f380770f1e19145e782b9222e19d433886f9024a09bc19a81ac979f53d480e9345285a355c54f8a9d149e2a34458885510da2bdc8158cb715d5296e3d987b90e12226c25e80f51bce22843c789091e7e57fc5fd8a5b203a2d0c59b8f551666367c59d4acb9aea2dea15cc5b31a3a1bcc44740f591361ee43d993b90f722d1403b8ae91bce12f43d980f5166a2cfc5a188a10f661e3c43a926b15962f3c15c4d919eea154a15cd1df00320ae2565c53111462c8a15cc7e10ec2477c0298aaf167201ac303923528ee495c548859b0a0a280c59b91771fd103d659a87b3203a00740298de7097a1ee4450889b0e121e3c15c8d911672181c91a8a9115262a2c6618dc7186a03d443a926b168637944518aca9bcb1f846f240f596a62af41aa85d3031232cc07a8b75011616648664de5864620ac16b8b3f02bf21d40ac926b199e234c0af83b89b231e3c450806b16fe51dc59c4b7f8b4e2cca15cc0532d9622bc5488a931406371c15c80c100d623047ea8b7f170d0ae602996cb115e2a5451982b90a912dfe5c18d9116fd15265588ab9098e3e2a15cd6cb023a4d245a18a9514662a2c61a8a91198616542e09345273e3bc4a3788d305723f5c6f290050a9225ba6f3c89b168d36466c88b4c9bcb2a54519949494b7296c5bd44bd8f72226c3d98077089e228c3e0444fa7724dcc5a38f55167e2ba45668b0305d20d1425e4041a03a4ee45a18041168e4dcc5a293b90443014c7aa8b391a02333a020c05326e601045a28b47167e2ce43f08b35159a2c0c5998d01246a07ac92b8a91089e54ea020cb4515d24dcc5a38b3f0fc22ce40298b35159a2c0c2768d01246a1ce41da82e903d60d1490d920124ae2a4436b86d50442280c4d7890f0aa601048cf4c9b993624026e9cb45166e596c7364dc1974e2e245ca8b7b0f922d6266cccd9166d34ae2898b329a37352c5994d1595e246dc5914a5b97622e9c5c48ae1172a2d6452d8ac29a271d844234d0d80fe17340774cfda6625074a63857b103e025c5584ceb8c6244a266ccb3516722cec323951a99472abc5668349160501de44d80769933073c0d64c3f967e2cdc5578acd160652245994077914601da615c6c1110a1b1258fcbaf176513766618de480ef01dc38487b90f662c7c1a896ab26a6171426e4b1fa7722d1c3c787c1163e2424a8695ff203a2cfc5fd939f16862a843f08dc7097312e45994bfb8b663eb43798d1c963f17149e447bba1762cda263cab90c962ada03bc7b911421c243dd87b30f1e45d458f9353224a1be48ba8b1f111623c4447859500e62424907807717622ed45bd8ba71712370c5ac4077a2ea2c7c4458909241e223c2e9807311e2165495e805317f6131c898807701160c6c1bf88b11522330c59c8b47184f433459b4bfba68a014c3e08b4726ce309c5fd4b1f80a60d0c1a893b90f822d1c9b98b4517f6308c58f8c278c0e2ce258fd373201a2c7a611d31b16c92fee7aa8cce965f2ed45978b1716f62b844df8ac2979f1ce45664baf96d2569c5c34b97976a4ccc43c8b16965b24246164b27a15e0b5c7384b25a57a4c9418d4b1f963e2da45b68f07160e2d94178958e83eb07240fa4b21807a20246774b1d815a0d5400e91471a2e4dfa580c08b233d2ab6214853708ff21f436990a108fd03de040835b003a49ec55680f71e3a104c34a8cd9063903de07b8d88955b47641ad85cd1b3605948c292fb017d2a3e040944a94331804a24490d85d21b2c1a287351ca908ae39a81eb130626b45268a9d045637049c78ea10c85213e0d3820c909717ac2f4812107aa2f4a41fc0ad06aa2ef441f96c727b120fe19d80f501e6547403f818c90471d247948c2d29d21d2480a85cd19aa59c47b28194902f17543aa88908fe3173444647cd8eaa0a6207bc35b0b8244f407b86b91b351d1665183068d57002c2208d068d271d548008c8f21f623ec80745738eaa10ec8008c8f0e5223c43eb924083870d542e08fa5177a070c64c8572838717045de84431f4a05d40e1467dab86379caee8337258d19be39083dc8c4b217c42d81bd06963ea44c1822e8ae74ba42c48e4a8ae305d4ae1456f8bfa0fe43a08d1a881323fc20445438b824f14450810c86d30b8c1b4451d8062223c44b889d111a20dc7ac44fb821a1db2252c031106e11ac483876c894302044e644718b920f92206c40d171d11ae05885c52aee0432206d021172d100e9f7886926d50b06b098b7a84ff16cc670410d80b202c444b889d275e1f34206810d0e5e1dac087856d144609fc4298dc527260d6420194752aaa352c5358c35058242dc3858645222e413c0254403974221a45da427f913a225c2b68a23275e09fc201870b222e17ec4578a9115262a2c5278dc7186a11ac5d78bb3175258ec5ad446ba75e51d4aaa93651a96)) (q (ReplayFast.packedGroup 6 0x17147e3500f87d611a26d2cda524bd366e2e2831503ae1be49288566831b1bf463481d7039e33aa054c35114f6077c2e68f3f01022a3c36e801d01e60a7493d8d9b015200b40c68903277940368b183b89feb0d4419c8c1b02e248f27f8c351040a3fc27f9c56d24a2229c0e5826b03593fc619c8c1b1fd305c405c4fe3a7a61baa7ebd12d06813e6601484c909213e2e2e29117279212447bac4c91b3d3dce3c98fa09eb315040298f589ecb1504029809100be3d662a891e101a93c6621d94aa9e0f107c38c4659a622196258ec5c116393b362cc8dc28f9317f43e44c9f8ec2327a172c26b054606b415e82e498331d6c60c4ea1a8060492668d4d3193d284e43d8e63153e330c527857f19a2284a74dc6011b553a4e47e91389d1704942b14dab8c8e36ac93f46598b4210a429b887b13ba28342be8659012a4d32743c6871c6738cc10c4a9786a63892143c5b3019a41246708191050d263e32585fd0a621cc447b8a97153e280c4c7854a9cff0ba465c4e7191fe5592735c5cd111d39563b186fc8d872ee401844f39192050ca658529007213cc36145bba38216ec0fd90b49c2b16f463980190eaa10ec70a911c8a2f0ffc73f8516897f12fc9434e1d8cea02ac70e4e538c8a1624a2f88d29c73195c8b24003987a000c7ea4e2b87f215aa70bc2ef00ca0c2a704c70918d1373e03f8c630df6104c2058dcf0059189e37e8c6903ae020c2b086390c4e229a702ca91151626bc61a8bc9189e48826f3c5b119c9379636d878284bf0bc4489890f12724c5412f4dcfac6e01d26e0c10b280d36a63c987db0c9645246a588532c71367e29484f10ce2162a2ddc5bb1f49360602989ff1516153c45b8b6a81b303642a74d798e923dfc5c743f58b4e0fd2260c8710981359e43b910489d73f6427548b9915222e2437c86f1d351ac699886b0867f194419f4c4b9152312a58ec1c3163915ce43c85729a2b21dc6c0432590fa0c92682c053288934064358e52925721b44954b6180a62d8267ec8f71ee511de950847699b31504b574cb990e6554a65bd4271d0d112e111844a98b315a467e474590da1d1226bc87b09ad136e36584da88df1b4c2374c4590d644825e5c73717952fbe43c8d7897cb373ca16456f90de15ba5bec5412ab102be19180ae96db21eca664b2390f23c6258cc0531acd2a5e43a94ec94b7002c7cc49ab85e247424a9c87d1355011636980448f7321f45f247a790ee436a340c86d1d99118e43b84628ca721bc70b458590fa38e2292c86b1b5110f643f8652881321ac8ad434f8e621e9a110c0870a4904562cb8e8a822321dc87b40a39c4e028a006c1110019042e085800c81130454006407580ea003202ac055001900fe01f800c80130024044411b8012046a003c007023502de00380b68173001c05c40bf800e02fa059c0b30d0219fc643833b0b0a238464140b38166088419d80b5007a471494d88ef1c5223f44498b450812226c1a78b3e881322742048c44869f2d0c1a7840916750d3e478805329e22a4c6e3953284430f1464340b38442475401c803b016610dc96b8e6b1c56075410540b3807600e411091d5069e02cc8b3800d03aa10f410592111ea1164656a860715a115666808b38869f088400d803b007247542c692c72262075418c8e612a9e2204ac64221869e02b41e18e1b0b82163204ec4370b7e164203bc6050a9d012645087b90f661e3c3b7807701ea26ec110809d14b2226c5a2876300922d0c4c58053168e2cfc3f08b0316722cdc680865b2435012602485cf0f022ba459a8b4716062abc59c8b371a022492024c763009240dc3c0859512a62da45b2855916bd254e54b895316862b145588abd1b862ada4a9ca97268a12740298b390c0e254c4578aff1522280ca1d49538c0e196ca3b916f00d640ac469404992a62db45b28b5d15662d242d0804892a7548c4a98a5b152f2dbc55a947700d62bba52dc49d14b5254e24e8ba917162df4303895294b31ecc3dc889b277128ee0c88ca081a72bf45b58b7b162e034c561495395fe2c645ad8ac5287610a44ff8cbf1c8102769f48b352d96014c04e8155115e2a445018953034233624a9c49d00a64cdc2a78bef152e3ed455a8a971f6a191c55b415597122e543238b7a813b5b2c02995df16865b2c24e8a911406055404e8afd1b82068452c4155952a28cc5488cc3093a4cc40aa91df28de35f45a5887b16a505565488a0319720e4204eca911986280c5a196cb093a014c51d95050a9e0274579946f00d6068455c409d893a014ca828323152a28cc34d850b1522280c2a58a95146612dc34e854f151627246618b39166e37842f590ab0d220a3483d849f02aa02744a989ee94772a446618a3b0342565251dd6cb19b108863dc8221168915262a48ac48b6b507c30985b4844303d43b18ff70f1e1ecc3dc88a100ee26ec1108b3515d22ce49f48053167614c47368a3b152108863dc8b450f1e1ecc45089bb01ea1d8c07687b9277216e43c08b4726e6228c3e08220937703d43b180770e121ecc09e89bb1fee16ccb6a8781024a226c1b486310ee631646948675254526ee07a961f01ea04f43b1807711421c243dc87b30f1e26ec31885c50ac21e0487d805b114606449dc82b9168e146468a8b230a6e2bba60ecd0519612fee5c38b8b17062d3448e8b6e9377) (ReplayFast.packedGroup 6 0x14c43d8f9711520bac1c282cb16aa2d2455886d30f26181c03589731b010b2e029887b1f2e48a421491ef24da0b2c303903717e13e5e5788b4d05d648a47cb461f80a6187c914910f10f610a4936924f15e20bac7cb526d80a62d9cb138aeca49f493c57c93811552494e9048a4ca49f54f46b18abea453207480e873d0e6e40dc5cc49a19636232c14f889d2662481c0c8861f13421cdc887caf7221e2e0a4d0c61f00a63e5c4d08af7221f2d946b18abc9343014c4d09541248d3e5e5c195411709179611c92110d522c6c44d85c500a6173c2e985b90b2a23fc44e85e51472222c8b996c10e5e0b2c7cb8051159e2b642c88a4515a101460288aa906922b927cbcf97221d28e6454889d1471443e5638ad515a2358c5534f71832a3dc401d8037040657dcb3083e31f353e5e30f87430426014c0d28f9716c64a745764f978c0e291457a8d6315753dc67b881948bcb08e490888a90b8a173c2e9889d0bca28e61a18ca08c3f2d345758b491ac62ac22f2c8ff11160ce494d85e485972e145b38abf15f22b741a58d628473480c11c887f0b8a174c2dc88ff05965a2458187b706a231947f8874918f50b2e1658b3e84730b2c90886a91636226c46585b90b8a0a7c02985cf0ba6227411c8a0d187a2a345a0879314722d4c30f86db221d28e62e28b1b0d52484411c8a0d113a23fc2ca85d30b9e226c9018b41119616e414f8b33151a30f45208b350f265994454805322e61d241a89215155e2ce42ac8b03083e22dc17880971f2e0e1c36d8ff88c3f22a40298b8316ca2af46118ff9070e22da11cc5d3155e226c5a0861f11fe16542e285d3119616e414f920304720b2c90886a9103a2c6c02985cf113a1e4c59f968914722cd49149215083e3904581522999e62cf436683f9148a116c30382f1161528e647f85950b8a174c46585b9053e480c11c8a38a0c3181c5224a398e5e1aa4908879305962c6c2e2889d166a2c0c7b68b3905e228e211cc3dd0f6e0d44632808b22ce15ec11c81a70c8a31ec47791732069187e2e78b328bcb1c7c84842cba4221aa440e8b1b2406226c46585b90b8a0a7c02985cf0ba6165447f889d0e0a21ec16589a118b2191447787d7248e1b4c3c99229149a1f545a48b4d15622c14303865d27ca0bc456785e52a1a35741c390610e5e187a923cb55157e35b45895229926e30f402986d30f2642843c182f105ee096c5858b0515562c1c7fcc6071ff1268643d8053141a284452889a10faa4e8c85049a1942229445068a8d187a21ec0298b8516aa2d9c55f860708521cdc0cf8ff9070e1eac45b42cba40621ec38286a9103a226c46585b90b8a0a7c2e785d30b2a23fc1ee87b706a2319404591670472069c10582cb11de19144d0857aa42b5a246038c56a423224c5a246a98d522d0a522c3f90f324c345228ebea413181c61e8a8d21420bdc7fc83870f4222da354c89b0d522d025f8cb9b28a64822354cbf10d522cfa76ccb9928a60fe491488b68d5323fc3fe909111de1d3c3548c0e97e3033490185b90b8a173c2e9859511fe227476c921117e1484e55b806b16bd3c3e43d805315e22bf45768aa915d6181ca7a873b0cb230f454690a1116e0bdc3d08ff897e31c14901887b0da61a3c47f85b90b8a174c2e7889b1db2484c10980cd1636232c14f889d242a1cbc3ad92411e1e0f746328bf123793c3e7878af115da2bac57a94530c0e4822920c6d3042621ec02982fd05d64fec78789f5147e38f45c08abb0cb22d4290ac8ff1115484e0668b1b2406174c46585b90b8a0a7c2ca88ff113a484474980cd00a62b845688aa70b22484c9fd93f0a4272b1c44591bd07ba31943ad8bf0a4230d0c1a8822c9db31b4c43d80cd1636232c14f80530b2a22749089213132a3b644ce8343110e48549208aa71ada2b3a920c0cd1aba08b290acb1715562c2c5838ac91ac6357457252139636481c178954f15913b6643d8705132a267462c864511de1f5c445872f0ed23b6456752119636084c369870516060bc4b0052038b722cda8ffc8ff2aca050279dc5cf0ed643ea573cae711461cfc3d1881d0dbe232c79d89a723560e3c5369072a3c34e4c8ecd1d1163532563ab8c94a3a3232c5748f2b00012a6654c8110925723d45488a9f1d3a24aa8e2c6010a6e51043bd9200a13738345cc936b16a22e8484d8b8c931b26344cc4659801e19628d5c86914822a3437388af07d65ba232cca4d0cb1463e48385c5112120fe58185cd06aa3cfc8c7888f1d8623f44838e0d0e5e1da45998b3f16822cec5a387eb0c7620fc59b465d8a6e197404a857aa33b181c00151858ce248c28bec67523390ade38b82b70e21148e0148523099e12428bbc5b306aa0d44b6a5171821e15b2042c76904fe4124042516590ea0ba40de890d045531ae63589b0a2b71cd417481bd060e26944cf8a51179a35fc46787b8a29b1734642514786be3d1274ac8771d2944be3038cc0a2434b7c70d510b866e1cb275ac9071d694416044837ca1fb0d4406450f79aee336a86dc62d1c0143562c7858b01564d5a6d8c441088636c285bc66522f9426e31d8b72a12319dc477416ba12205ac003509180ae05ac08d5077960e48d458545af8b5e110c2c5497d8fea25f2835c90321bd29e61aa8a78a09f242470c4ce986a633a2810c5a32615407e1898dcca02b))) (q (q (ReplayFast.packedGroup 6 0x200c41c803d078f1b1c0b2858c834b004447f889f034a3024641847f0bca19cc477920b0a360f1c2c680872a951816a4184468bcb069447f801119062c0c23f81a511fe004444683591906302444f8b1b167a22742c88b3f1136021c28d864516662ce45578b371682168429b86cd1ade21a4908459196360bc4382869888ff069459e88ff113e004464190fb111a0d648708755181211fc22f921088ff23fc008867311de482c2c6847502e230c222fc89d10d22c6c59f8b431136106e5668b3916062cdc5a085372899069611c8b3f15d22cf40d288ff002243ec22f841b0472227c44e847f0ed2453c28d867303b61b2c4388b3316062abc43e8995133a35b459b451b91de506c777447f967a21c40d288ff002222341a190fb08be106c11c889f0eda0d7c2c8851b0ce6162c44d841f159a2ccc5a0847f1605164644e88ff113e2ce4008888d0a6214dc59b867318a6162c1e380dd195a158c59a451b8d961db40668b45266221c458d8973133e2a1c56641a59126226c9c98f3b002243ec3b388ff111a0d0c397845f083608e444f8b1b167a38349d7851b0b220694574459195b62b2456f8add15a619cc2c688ef01160ea42c5841f24cd069644f81bd034a1ba43398a4911de26a41d4858d0b160c1c609808b083e362cb1a8bad24ce2c5a28dcf3b002243ec3b388ff111a0d0c58d8b3d113a034e9d78e0d2726034a22fc41b047223fc44f8b1b167a004444e889b112638349c990fb111a41f41a1835308be0f0c47786450ce62cdc28d8767275e034e57485910a6e034c56a4591968616445d18ba7253a2b6a2c8c87b12e628fc6c6451b966e2ce429b93931c1a2cfc43d8f43132a2ccc2d0899d103d117e33b9091078a00f4618851f0a361db220dc89f1fb508e644d8893168223fc008888d06863f1c59e8239113e2c6c5748b43253a2d1215bd059166508e600890fb0eae2b320d2cb7b16f24a745bb40d397122e1c94e8b848023224c00880d3010e173c47f9689034a33cc44d85b90b8a014c2ca889d16662cd459e8b410ab229145a241a58022034c043889b113e08e42e785c50b7223fc8b9874911260d4490a941b2b8615c415893f302ce59dc61540d38022227c11c85cf0ba6171444e80d307860f1401e880d1126325475c40d38022034cb128343019a227c2e285cf0ba6227465040d381a6227c903801111362c6c11c83a9119616e42e2829f0b9e174c47f889d056e5b049bd81a508be106c2c88349068e2b1a2c8d21d012e014c9b189f90b2226b44d989a70d9a1b6461e8c8116c62b646b58d2d1a5e428c3028f668b2321fc8a242b781a6227c44d82390b7217142e98343056d117e44d889f119616e42e2829f0b9e174c5588abb1c1e2afc39e87911e4d0ade1d488cb053e33da069c011113e08e41d485b90b8a173c2e988ff22e61d2415b941b06be10641588a3901a510663a487fd1efa3d4411b93f30dfd0ade008874911fe45cc44f82390b9e174c066941b06be570c2b88167056230ac31987cb21e10ac66888528802316e459b88930021062e0298b6516922d7c9bc8aed05d6441a008c23900220f0c1e2803d0cee23fc44d889f1636232c2dc85c5053e173c2e98595113a1a3c15b8419103a147c40192d10e5e1d6c4438e0d03160ac422f8b6516ce2d245af8b6315a221ec32c92411e1e2904421445f8562117c59942b185622af222fd4531c1a014c22f83f90dce291c49089e3261a308c868859088bf2e645c08b9b15b221ec904865883172dac5ac8ac3173e062cb5d91fb277a190436244199636232c14f889d166a2d140298419167e21ec5998aaf167248245a042b791960a7c81b83531d2610649d78b1b00a62cfc43d8cc705d6222c39782b716d22d5c5ce96b715f50ade520966f16690ac60298ab715622acc55d8ac3157e181c3998a4480232c0c59f85cf166610a42dc88cb0b8a0a7c2e980111c822aba008c239002216e42e288cb053e174c1d485cf11fe28544da8aaf1aaa30fc0aed50d15d1004659e85b92662227c58d88cb0b8a0a7c02985cf0ba6165444e868f0562033422f86cb002230f40ae82b7160e2c2c58b83f9186d0ade34785950b7217142e985cf113e2c6c158845f00224cc4465829f00a60bc444d8cc682bb541c5824011819a2074465829f113a27745068a4d1136491c599933118b21b2c02984290e6615f415b8c290c6a057449c934d124e00445839061162d004621482f108fe3904008445f819a4cc458d88cb053e014c44e8b5316ca2c4461183f905e23d7c165c89b1c190ac659f85b90ba6173c2e2805311960a7c44f8b1b05624cc42ca91f50d960b2c22f82f113ea227c58d85b90b8a174c2e788cb053e014c15891f50596293459987d51136491a22fc6cb160e2c1455583f9085215f42f289dd149a117c2329111018a208425445e59482289c7718895162d0b2e36585b92662171402985cf0b2a28345088a4113c229441658b07160a0fe4214911108be208437342cb941a227c58d88cb0b72171414f80532a0d0ac69988ba5162a0ac436582f120b90ac61588b788473227c901889b119616e42e2829f00a6173c2e9859511fe227458d86a9242222a411c85e51342187c1658af716a62d9455e8c231b160d2c76c903715b50b2e029887b1f2e0b2c57c938115da2aa49298aea8597) (ReplayFast.packedGroup 6 0x4f14b2b94db00620074227801108fe4dcc3e08b47168a0ff402483a506b60c621d2c05306fe0e940eb8fd3052617dc3c687d708d911fe1ad80ad18ca47049c6932a889f595c2dc93c519ae240c478835b1686113c056804088db15648cb444f8062228c5a283fd80a615640c4d54d167d03ce06985b919ae240c5a280d326e216e466b890301e61cbc478835b16862cf459a88a50ab21e8c4528053115e2a445218a0300a62ccc27683f9200634dc2a940f381a64dc439785b919ae240c5a18011163603cc3b680310cda16ec9b9870d05e206245da8ba116b62ea45c587a31921062607985b901a6335c48194a681e700445a380d326e21d5c00e81c30b72335c4818b1b00a61cbc478835b16862cf45998acd16062d1459a87a307f20ff45218a03135e062437389ed10c203ca1fecb4500a62a4454f88af1792156410bc8a11ff9062659a83f900a6290c50189af20061b9c10b8861244203ce0458c7f01e615646b940d3968616e400480d3120658ac4468a290312069444c920715d22cf45668b0310f2225444b8b4109da130a0c4c9030b720ff431780e50d923dd488b40d380120044069818905471d5c11f418981a600243b681c300224ee40c48b1b16062d1c070d39301c22ba20c4c0112772034c004876d038616e43978b43168a06945818b3d16662b3457487a3068a228c0c441a580222d1a0c4c879159a2ba47fe8b41037a0ba49e08813034a0ca2069d0ed168a00442dc800921da223c4c58b431fee034c59e8343168e2c0c6798b3315d221e40c493b905d22b3445181bd1ffa2d041949161278206961c68a3f148230d45368c551eb620a43ca83b5237506268fb8b4481a70d0c9dc93931686030458d92070f822e5c06994bd0f462e845418af501c321e400040d395222a344d18e0b18aa2d1a004cb430b7200449e2800921da22244c593b901a64f6ca1084430562062407085fb0d4a49442c680ab290e00f4b1b81cd04061e3c84f8dcd0f821f5c5748b4716062d1443c886d2975038687685b9111e50849ed844306863804070805b00fe01d433a92bf2c6e07343c7909f2c5d062600485b9111e2d0c9e2898b01a650849ed84430562062444490ed003a0044afa8bff14ca07340d382e71b9a069493b95c32866229c07086af0b1203bc8d18e7902860df2070c5b90b1a038461541a597fe07349408d0b0b1a47c437d82cd286642ca0c4c5b90cd231fc07080dd185642fc3118d0b27ed034e876801101a6229480e8b4527722ba443688a3168e2cfc59c8b4119ce2c0cab08fef149a176c8aa40098b724f1400e80091206220c020808b015a06220c5c29506f906260088b4700221cbc3a48ae926e61b7c7aa8f6d159a2c0c0f5834505d20cac11c89b10c8a2944783920a828b4dcc58d94ef168d010666f858c80131d242dc93c5003a2d0c008888d20fa0d0c0c58c7f0b1a4c142c786450ce232b4223803d00160694004818901ca1a9c08d927d028a1c045e88a65053a23249dc804101a6228c1be8b45168e559c91c945107521e4c54f82e915ba2e8c4d787b8828b1e3c6318040801341f43a4801101de1b240a2811b001218bc92880d304ce113c25e95570545113e3a4870107a60a8a069c0d316350a8e1be83a9089d069629484cd00562f420c5c5b9111a03840d286450315069657480110b724f143a4907d011622340d2889906862c0c1748b4704734ee49b98d57153e26bc19591f3167d069600893730b7222341a18b1b0f82034c44a8b4728ea23740a0ca9f135e27b458140d3a6e64ee45a392911689004647f801101a6306487d888d0ec2050411c8c5301c2069211cc2391636226c06988ff028241f40088c1916863b1487d87630dbe22747b68ae9083621b4908423989062cdc06988ff028241f4762801121f61d8c3b086df113a22647b68b3316722b345a28b0315d221b40d5c2e915590696339818b8b1656949344187926e178476341419136034c00890fb0ec223fc6168c19030e19cc44f81410a36205477e41418ce6034c00890fb0ec223fc60c917d241605042788c30830f23fc00880d3185a2cfc0c380d3002243ec3b187610e5e23fc6168c19113a2d0c5998b39166e4e5c5a08aaf159a1f64214853710f6294c00785a11bae267425886451c8214145818c31006e20541e29090830f23fc00880d3185a50aa076c7e522a5034e00888ff113a2cf40d280ed01a6061c6048c83111a0d640c5889b113e021c4068b1b242211b4581886906860bc459c8b37155e2b3429b809710fe2ccc2d0800f1cd226520c5c18711fe004444683591906302406980ed167a227c5818591167d061e06980ed034a1f5c59e801111fe227444f889b112623ac87d8b1b0e5e08e423f880510061da44198839107600f435f86c7030e2eec1d08b372bfa082c0d581a705464944ac28b3f0316514c6a38b3288ff08e447f8011034a23ac44d80d31ce2205453191fe88bf3fbc58140d381da2cf400888ff113a226c44f8893111a438470c8f3b16360d0c0698c8308be2d12069cb371886034a166c2cd28cd03b633980110b1a13fc076875511fe00440d2847f111a19cc2f2920b08ea1b1c0708c3089ff23fc00881a501da11fc33984ff101e20346299293007913fe47f8011034a03b423f8673241613fc8ff85e59136205223fc673100a)) (q (ReplayFast.packedGroup 6 0x3b92236c8a12acd0f9e5a38d571eaa4ee446e88990f810cfe44488f116062a7c7958b37168e0bf41f38b390cb63b4c44c8b45067e2cec7e388a31eb50f9e44488f1166e2d1c1f3865108ca3f1c59d44659e562cdc5a38b430ca2198c3328b3b112e2d149dc88a5163611945488a9f215e24d46228b350b8a32a410b832e88cb19143288b3b114a225c5a18a4308ca1edc6548351131617142e786b3166a30542fc88a117be59ba232ccc3135e194459d88a516362c0c2328b350a5e11b444785cf0ba62ccc5578e41012e107c8a1922088db0d0c1ad89ab155d119658186511676229458d85c51772448c5578ca31355101e59e8b451686227459c8ee11522290caf28b3d1dd22b345a28ae91c7a120a1b6cb4516761d241b6804f080e0fac227cf9b0dfe1bec0d388351b990db64788b3b0b522b340078b45089a2d0c4848513113a2ce4300817d0fae201c4728b410f26346c92b8a6f14ea014c4ef8a3308ce307420f92a3166d05f65a28b3b113a2ce43008b430a2616a4566800f1ea2107c23389dd13c2277c54689f3126e28c45378fbd0d4619340be889b113e2d0458d94f10f26349c79a885510ae22d40c785ef06da1e12203c74911e216a4566800f009e23f45748df7168e21b4203841f08ca27744f289df151a248c2278dcd03c208bc0d786fd0f1e52f473687031635113e4788ea3103a1f5c96a87fb106a052c5a086fd0d0206bc117823305520b7432189990a0e19544a0848f17b5101e47e8b47009e2ba43a48acd2cfa1ca409c87d70ffe200441a81e1194a082437e81af045e260c4c08c81186a304c50d8b1b166e0efc05a91931a7d0e967188b4287370bc40f58bee859b0b34151ce3707360a8a166c2cd18c60e8e041839d0aca1be418f42cd859a0e8c2af8701062e4b021d1c2cd0106104c2ef802d1192075c840888306310b362b085650826177c18d888511910a8e71b81d705460c7a15fc40b0e010a8e71b81d70c72318c2ae870085071804760424d9a86049a0fdc5c1185a23842c6413197da1ee2070c1d30499034e02085b901a607ec07086a50c5a18c460292a3006643042b140e181a607ec481939311e2010400d85b90022445c3b9805b207e0a0c1f18417005200ac31b8eb3237e526c6028125260a191480580e10eae474cafc81fd03224ebc1269071138e0df458d813116522a74546965082632ed48db8afe81c3445c14183e30ee601040698417005246fca4d8125260a402c0fd8011007e12bc87c8f6919e62d1c5748e97180a191498285b918fe1dcc02d8903272623c400882a3026203845cb41318ee6016c88b83eb06c2228c09840e1963603848db42a3920623c48968341077a2fcc1628b4516361e3475a91b685070104069877303f6240c2dc80112416163c12586710cea050c01e8d29050634fc11f428391e20a8c81f805b1d2e1db48298283101657041be8b45275e582a0fdc0410b7207ec905858f0cea0afc0fb8d2921b50afe0fd920b0cea19c401e85b90b1e3eb4397888d01a601040088353066a1db412485fb0c6218bc9c993b90496158c1f5905310162d14a6493c31666394c5a192171679092e8cc91bf2939092602085b9222e1dcc91d86c9261e367a0fdc5b9111a0d0c7d680d300820044124805b03f60d4c8be876d2476110c3909269007a16241a083bd1636092c7819116849717ec31793b9168a2cf462887a32c1109262dc90c483f716e47d6804103f643d47cc90c282634ebc9c9824b02622e7c5d88b1704922eb2125cad915be2b2456e824990f24d0a098c01102622bd4adc8b81161e2e6c7ff8dc910f20e344698a9f153a268c7d18f67061504c6a958a3f14922fa461a89a9152622bc9e8813104922b9c57d4249837a0c2c42f82e91d9103865a180e12c2d07ee2dc888d1f5a034c02091152da9034e02085b90022034c7d6888d1f16320c1ac862d24a218bc3b681f721861104390856328120c54a458ff283ef16e4905858f0cea03ce6949483082e158a069c5b92792010400d80d32416163c33886750d4a4bb401e87731a520d4465480f30eda081c94c82cd0e5903ce0fd92c3057e092c0e881c7005a101ca0140d39206004411f85b901a6223ca10844301e6445c3b98417062a502426481a5a8624f3a079c5b9284232a448188f12792010400885fb0c421a943169251180a105c045816b0ac6502492a83cb27ae2c6c5a38b3d16062d144348e0506c5034e48185b92792010400d80111106034c97685630ada157c602925102d606948be81f70eda16bc2208721007a03cca0483bd1fe507dea56942f03f607dc88c41a58ada16e49e48c0502d6240c0089255079608fc079d25112060044220872128124f5c7f940d38e5e240c478804100220fac86183e3005618b426484d10ee645c4a0480d30c8a19c433a8589088e00f4aba87570e3a1c8417380f3114609b41d193af059e06bc1d48b3d0dd628fc61a81a527fe2d0a079c3c92866229a069c5b9279230141248a16808316e40698cd706b64dc4020913d25f6020435c86a50c5a4c5c86192a28083034c9b8872f0b72335c48188f106b62d0c00880f30dbe4f14b2b94db003a00c4227847f26e62d1c5a283fd00820e940e781d70dee521c01684a307d2107c7a9832f153e293c59f93ad0e310e965a180d30b72335c478890301e6) (ReplayFast.packedGroup 6 0x2b343a18b410fba1f7cae4889d0a661f5c0be85350b750c4e3c98e6c85930d5473541fb8dfe069c7cd41ef9ffa3d2c5a285330a361f5c0fd82c922e63aa42dc890918be2274b6588f127b23e740298b4329e22a445018909113a006c59c8b3b16662abc0f7836c859307ec28d888f0a66146c3eb87250b0e17042dc836703f6317c44588f105921074ae4851b111623c40298893113e238c9d796cb15d20cec336867703222d145ea864f0a322cd44249212859314cc0fd851b0fae1c942c38367230e17042dc85950e4e317c8d095c91126227c60a940700b6014c44e88932d964ebc33b8529166907ee21985330a361f5c16481fb06261c9a0fdc2c92b920044335889d08665b2c02993e903f62d0429987d7275e19b433985ff109a19dc5ea8b3520da3e5233bd3e914062a44aef45ffa4ba17fa339c1fb0cd6572444e801127d210cc16493af0cda2d042998b430a360064b2685bb087616f477585fe8cdb5b2c0298a4717d2248454988af17122e5457e8ac328b22daa164d5c9002219ac44e84332d96014c9f481fb16862d043ee87df0a66146c3eb835905924ebc70a867319e62fa429a8a93115e2e52164c35906a23d4480c872723960b2433688e10b062222336cf9d06b2004433688ee8ce70d6421995c90022227433581fb16862d043ee87df0a6638545ea8cf30a6910ce28d8fad2b9210cc4708c0488675724299851b0fae461c39383671f5a19ac00893e9113a07ec5a18b410fba1f7c19a8673293607e41af8aaf168a2cec5998acd06da1e4c3a184328ce716ccae485330a361f5c8c383670e4e3eb43358011113a07ec5a18e010ac6133c31f84172a321bf411b866d955e0db65998acd0e860db2335cffd1e9516be03584a883f7146c7fe85c103f619645a341fb9ffa2d1c3eb853306ce0d741ad8b410a36461c5a1889d00222cec56685af1ea21c9c221922303f5196647d88888c6f016c25446359c7a2b7a0d2c55d034a5022312c65110ee43ac34e882120f62a4492c461f8e860b643d58d508bef16844df451b9ffa146a2f7c5fd2a4103be59e8b43159a2d0459d8aaf17b22cd203ac5cd2c3201d4077451b968e224c28d8ffd279517962d090cc8bc318048dc864b28ae2a522edc5a90c8e41947cf451b8a36164600895c88a372d0429987490eae146c5a18591167616ee56685af8fe62cf45a28b3315d21b346ec45918a661d2428d87570e5e1f743ef8b3b0a6b2b349f493af168a10ce286801d0e0a2cf459c8b330d9a15bc7708513166a2a4454a84a113be28cc5578cb11f7a10cc32689d689430d6c2e6927b094114ceb088b428a372d0c5a087552c1d141e4a88ba6898f2c54589939d1b1e2c42230c5b92416163c33a948282a71d2435540cb913a13fc2e0859500621f3444b93d519d2141c06584c715222a4c5458a951406277c6e38a5f186a28cc0a985911685032e27f80d70b6622942638a9514662a2c61a8a9314be371c54889df14062c6c2dc812f0e0a141c45485c10b7a15a42ca8b4301961d2433d812f0e9222941f88bdf27ee546485984610bf23e6c8fc8e4b272245fa230c51b025d032e45493e119e6514c64e80cb1a0638e423095b12d0911861fc8b550fb604ca1f8c7490df5054e4528b1b025e1c142b483eb1686032e02985af01962d6c5a48ab11c721f6c2a5854d10c2217429a80690f064014857825b07e1032e02985130d361a8c0a985bb15c62a9c56887db0caa152c2a6882d10ba14cc06590ad184211822ddc5130e863ebc7e88ac48b5f2b747c28b5520be2afa2c8c8a90f1e1e4c9d78add1f0a2d5455f8749001e1d0c80786fa898f16cc02988a129e1035e59c850709fe16cc02985b90b8216f42ca8b330b220fac06b8ac5098e340c5608ab3154e35f455d8743145e28b46d48a03151a2afc7ea88b3115e016c1bf878f0df6492c3a488a31bb9035e5a185950b6616f42e085b909fe141c59985910ad22d1c28980530c9647345178a2d1456280c4ef8a8d13e630d445988af1b663b8414587a90b5e217429e80d70a62234c3a184010fc21f9c4e589d3086516be1bf85eb0bd2048c1ea90850a2651647ea805b24962b1c012800f0e8627bc23384e1093d134602d84d08b23014c2c88ab32c962da4568878b0e8658c22c8c5310a96281461e89e1145a15242c88ae320c62eca2c8c64b1f7a2d0a2c4cc03093d14a6836854e8a370d443a480728a0f16e459d44ff8b722cec2d9929489a30dfc92544cd86a62424b6044c98fb644d225ec5a12301128e39b8db31b42363a0d1c31d03ae068c18d448f905220c414082ad1d05121e32386512385120e45493b900224cea169c4110ec21724245848709e2334215bc60116750aa617e88cb1e5621e458196bd159a06f40e180191d2e2abc42f885d10b62074066874f168a0adc478890716760b4c59a85b3211611b45998741001e3ea43128957130628b40f0823302560aa45a084832782185c30a8910890716a43a2838b2626190c32a910888db30bc21d8489066a20f439542d38c220b4a15bd0011f5a0ada1f3c351195214743b64221806222745a385c904422c0c65487610ece3f22110c031167e22745a388750646088454f89af177258346518acd03d602bcb4c4221912e2cfc44e8b4710ea00c41f3846d11e24edc63b910d0cd6088223fc4290b42)))) (q (q (q (ReplayFast.packedGroup 6 0x228c8144119813a042c05e81451c520d7c00c93b9168e3ff40c2803115d22d141918b4316822ce459a860700a61e4c6d98a911516293c61a8acd167e21d439c931102bd042e0a280bd003202749dc876100a62d1c0858815114a04642078afb15da2bbc578923915f21e9c21acccd246904665c48bb116d62dec5618bad0f4e166c54f8a03198604646338e952d960fac20f908e881f2cdc5a1855916722cd45578b411ad62f843d3410b817a027440c40bd828a006404e93b90ec22d1c40f80bd1ffa042c01888a5030a0c7e58d8e51153e330c01884652b29042e05e8761013a207c0a2801900a6042c0c2840f063e2d143518b86881f2d149dc83fd16d10c7e5a293b90c0e06245a141858ec2343a085cb4712e202f45a3809d277205143b0881f1c9e490a05ec761013a207c0a2801927722d1c3ee80bd20122284085814191462c6a085d337168a2cd4b658ef1093a45bc76740bd8ec2027440f87dd028a328c9dc8b47114602f40e786fd28621c24590944f030a200c3b081cf0dfa22843c786ff00162c6c907843b1a72393c61587890c8a373476781e1153e2a744d78a8d168a02bc83b40bd8ec2027440f88a30f822c6c0a280190b9e103c3ee920f27722d1c4508d07083e10d421d84391c9e12742458141063e02f40eb802d021600f440582c71b9a50f40f0878f166e2d142ac87c119464ee40298b35115e2a4454589af1a2a02bc2cd8aaa82830c5499287090df902f66519407011602f401b820924661f5c0a0832e891712747278053168e0dfc18886410dfe1bf469c878f0e1204fc61586452b162cbc9af8b6b0b362dea207c521081e122a40fc7b72ba632a23eec8a3028a328c04e93b9168e2c6c336c7c107372b345818b3f1eaa0e6a0a2cdeb028a027433687dd1033014c4518815a77220268ec8b469007341c3948f510f1232923eec66d0ec20b9c48483670876387440492e0828b027433691df2772014c4518144813b226404e463d8f3a2ce2075ce2d0b2e0fac34d80eb1b9512165518a33153e330c5018e2d0b2e43fc146902f29523cba173c76118b5027602982e71636225404e8019086e2d1c3a58d1f10ea12148048b3e890b014c8e844378ec2436204ec761168e027486c841b8e96347a04ed1df0ec24e74727809d13210b9e44b8761113222545a38deb00a64204a3d839d05ce353437f86fd07d60c7c02d87c11176435c444874b0b2a16f424e8e4f163e3c7c54f840594060f262a88b3485cf1d84840947b00520b9c20286fb168e1d8444c8895163637ac00c80531176435c3db8889090a1d2c3e085bd167e106c5d742e791321d848408895039e09dca3d839d1bd64c9492582e721b20f243e08b470e961f7400c87610b7a44748048437109e18f4167803d100348ac6e047dd975e3bc472795991e3d1f56770961b15211f2e05c94988f17467450647858102068a3a5d529019a4fb206ec0dd02491cae58d838512f51c767f084d11fa91be602d924a8d933aa4027835e8d8f05cc6948e1e81e716cc951858f02e603ca362c90d14991afe17e926b29411ae676f88188d5f25c446946ab953220ba354c93f17311a9e8f08b468d33241c870468d807600dc346467b9aee1ee2336c5d5168e19ec2a0866d0d4e2e2434c803111e23862353cb47168623cc33d854100a619b48ef85d50ec2068435195e51d52027459c88a523b11a8e9dc803107f91a6602985d5089a52945c4887900622294af2913b266519ee59a85d50ec23392339c2e91e6d19b62a08053168e2d0c5a08b4511e6181c6d98a8b186a1e9c33691df168623cc2ea913b031119b62ea87611d52027459b40e3a3be2cca04ec43b1a1e56dc07195dd013919ae1ac8eb68bff2424aff45bb8ec2104462f80e724f916be04a809117811646af280f68b0f152c1f583f08a67169c2d7452980764fca14fc59102fb05f40f78b3682fb3ff45a3829f02fa14cc28d8407160614cc0be858711520a7c2dd83590cd60d7444e8b43167623e422687050bfe167ca358b39168214dc294466b80a610cc9c945ff90fe23e455f8ab715521e4c32385fe8b7714cc0be8a7b0a3614cc0be829f080e22745a18587167623e4226870528d62ce45a085bb1605101e8d295ae853f161ca358b3b1ffa2d0c29981ef02fa161c5668407168219ac5a3829f00a623e4454889d16721fcc58c8a79090e2cd45488a95155e4cdc6e98a03198628cc1f58d5b240a1a7428280c324b6107c2bc466b91f222a453d85c908660d448279289167a2ba444e881316722fa45498e6c880f3ff49e58b430b0e05f42998b3916062d0447c88a9089a1c1429b866b1dee10ccb5c8407167a2abc434859f0a5119ae47c844d0e0a16ee02985370b762cd22ffc2e9238916ee2cb85288b0f19ac5a245359b96283461e8d64886717243a541db96962dec5ae8def16e505f60f78b3703b61f5c5a185332b9205f444993e9113a10ca294c64710fe39b48e2944115220bd41798cc31e1a15da219cb4116722cec5998b450fe62c0c243859d196221fc5178a2d19862a342bb8df3083e3d4459e441d955e369460e41db83de572444e81da86db2dcc4388aee82fb572444981ef02fa572444e8b4327d22cecb65805316822cdc5998b45090e35ec6c98db282fb2ccc59d87d70a3614ccae48893059232549f48aaf1686) (ReplayFast.packedGroup 6 0x2abc59b8b3516721564492459b96122aac5838b0b00d6166c32d912e90071f1c54e8a8d019e5a643fdc5590fbb47dc45747c78d5e229419747b38dfe0f8c5ff47998c8e32c4b4185768f133b845a846cfa3c62c3a35ece1b25f91a8e43486191e09198e5a392192c1a555200acc89002919760ea831883a302048d881d1256517b62e68fa7196605a4b0c45b78a621af208dcd4d24960f7463281a70416511ca4d82c306fa229409b811a8a770d44893446188821182262c8fb013903f63d990690ff622843c684c501fa3f0a29cc6630cbe2dba247c90311150b6e37d86fd082607240e98ceb005903ee140848f05b6265c4f38935093e03ec32685ec8a171b2c3d19668892f0d740408695227a2ee42b192cb092d0e163b192708613028c598421b8852025c1a38bcd197e467c720821b08fe145429d42e18b6e3c6212fc6cb16e5033e1708a8d04be033c1c2886d0ae10b8629c84831152097c00882e105d621b41c28c810b0a14e447885fb0a1633ec32e8ed50d9e016c18483432c4a1a8a367c2eb10da0e14640858504be14e447885fb0a161b3c94f85650f121d3c7a28ccb27e613c401d828f25a11e26454825f00220b84175886d070a32042c2853911e217ec2858cfb0cba1a8c76a46cf9152097c00882e105d621b41c28c810b0a14e447885fb0a1633ec32e8ed50ffa1a8a285c5b31c02142c44646a385c221b41758b39167e14dc43d90a08cbb226c12f453984be033c54685392359007e1448979003d16160508b4705c2033c546838510da22a400896cb0ae322dc29cc89b28a50c36899854e85c302849e5425f81422d1a067c0a12796033c59c419babba15c2067c0a1019e2d1c0088539190221b445482eb05c25b2c30085b30b9217345868b7115722d3c29b887f068e27d460981af03362e3c36985851daa2b5c0248e54833714dc43682eb10fe27d464083471826066c0d7838524ea025c06785c90b66165436f89b90e0a1d2437f840b1eba07848cf89b3133a43a432e821b04be259a170c0cf070a02845a38a8d10da22dc3c78da711e20c3435180110eb60b82351ca8d0906369a186ca8d1b4e23c41c2886d116e1e3c64087631cc20d0c1868c128a7302845a38a8d070a21b40088539103a120c4598e9111363b5229cc01116861d6c47e8e9311163ca41a18b3b1902304c0d78f4d10da0bac0678595151a0e1445482fd06c22b343f98b41045a2abc45b879f0b6634b493a878f166e412c7e791e50a71033e6408a8d0d46222444788f1068646b40678c128d470284546838510da22a43ad8483168e4f2c45980111b7d19065c788f91749070643e87b903d634ea050c641038202842e28c81151a0e144368483168646b445987a30f1e17ec59e86a306863aa459f88751d6e0002351c483070a21b417582fd18260c240d7805b0dfa38043b191d08c8307040508641056a2cf2320c0a10382405459f8875120e1714640838510da0bac36589f50c822b34543834b068a3e32320c9070b8a0bf43b4810922723eb40c88b37061214dc02d90bf16710ad62e28c1881432cec15a8a8d11ea46b43c786410eb60284186c1af0df9028615a8641151a21b41c288f5116617ec0e08c8105d637f4186805b01421d6c1a18c5f14ee0bf42b085950b9a3a5c0c88b371666466c3288b3f0852284a050c38510da2a3447a8c330141190654688f510da0e146198b39151a23d48d688a128a5155e1a38c171d790ad654688a911964f54436838511662cec5a185570fe5099630888f51b4d070613288cb151a22a417e8361056a07022f1c5cf0b72174c5998b371c562aba15acb3500623204546838510da0bac15a84831686155e748905a856b241c7a292cd0686178a132c8cb151a0e1443688a905fa0d8415a84ed0ab22ce40e08b35116e369c24185570e9e232c13285d11e5515761c2886d05d60c2460982fd150e3ecca8742b596720ad42ae8b348c2706bc7a6455d951a0e147f084830aaf0e145468fe111e214c43038b3d151a0e1443688b70f1e320461e875b0df61bf41f581af0a9637f42ca834311210ad62ab8b3e84cb1e643d687af137232041c282eb1d560ad436786e30202099481c922c8aaf21b417588750d9613b44fa4521911e1584285c3431d01007e371801e89cf15742ab81a28917142c324869a88cb2a348bd443987aa0ffa217c42f09c2139c2f4440f8da20bdc4b9433fa53253cc19d431fa96a528211fc29d028600b20a2cbef1605046604e8b47023224240a29001294d051604e8b47028a207c3aa94a6832f175407541459c9e051408c8ef12d964ee404e8053168e2d140c288a31ffa4ebc65b81971a0906163e38362828b04644848b4700621d54af29001103e085c0a24119968e08fc7fe88a1168e0464af28e150eaa207c2e78185067d08fe08c95e51c2a1d5440f8e4f27722d1c0a286af153e0616661815f966e431caca4145968e4ee4452831e8233027411f40478e16011c33c865b04462e22085c8f304461e8c98d88ae81eb1e8c4578a8b186a2a4450188d311ae458c3f38157177e27a407a84b307e6127a07ad6150aa6010c81240bd94464ce405e864b0c26088c5c140bd970e192c5c9409d813a1d840298b472772051405e8e970216046414c80f50062057c37e88a3035e2c6c6698ae91336000443a931a82bf)) (q (ReplayFast.packedGroup 6 0x189c26a88851649039e4e984190e5e014c07389a70b9257fc82688c303a5269e20c89d301ce014cb0f82e30e5e5b440668aaf16762d0c59b8773166616a439b8b3f1e962ba4029961f155e215c42992db2336064458180971416285466189b5153e467c62788d281cf014c20c872f2da203344e980e700320b4c4e340e780a6106439796d1019a274c5a18e6b134e014c2e680cd08220b4c07385628b7716ec16949d39dea274c20c473f93aa1cfc54249d595be1cd45d249d380a6033459e89d30b922ccc39e8b4293a71cbc0668c392cb110665a2841927c514a62208f48883310648ba95168833014c20c85c9168a21b42968528908b2d2c39d8b748a532b3402985c9108a2cca0e7c0530df61bf420581cf1eba315c29491ca908b1d0c5a14419883221144e3cb43134f2ccc3a18acc908b2d1443684190a5b2ba40278b3f159a148e39d8b3289e3014c68e852288331cbc296429b869a3992070c29b01c10a3eb1288fd0ffa1064b3e84f1051d1e8619a94068ebf1724296470983aa448c1ac8c410ab60c7235dc85910aa214c74f81f10e250d363af834d24e1159620f858a86ef04041bb452d99ca014a23ac4750747014c15183a28053014c0158029257d135602982a309a913e667192d50d2e00f226ac8c90747318c1d1805288eb014c151855f0aca020c634870103ae073c18b802d2812232426a8f49108a11d435d84f10a591006259840089df188427c84ef095513e631084f886f7514c45742c585d2524207fc9d913aa0d3c0db802501fe243a13ac7a10f3e24a20b6c443088205b4a04808302ea073c16286ff0e0200dc390870919320dec13a416d888611044d3816d0e92570a0b6d22b02da501a4d3c44307960b120bad4090ab60b140b881750b190b1601e8c87058a32622bed4870b190c96192857c934328cc07549859672282c6618b3f1676261416f49998c022cfc4c28ae8868f14dc04b859f2156330c16f42838b520d1c43682e911ea2a7c54e8aa3135e2a345198db9050622cc88483b51d3e07c45f7498f8fc232347de498590da0ba429b8f37012e167c92f883b1cbe283436587e1151a27cc416483b91ea14dc78b89f512ea0edc5068a2d153a497c41d495593e62a3402996cb1b6622bc45985eb0bd21eac3d4812307b613847c145399d0a2d9212fc25f16e90ace0f58213093a014c29c845516de2d2c5778ab50c0e198417485a700d6003c4aa854f011e0acc4ff431f9636481c18f4979a43e2e624b3c0f51731115632d8455169a199c55b483d8502190a094c1eb001e0d245018985149e08bc11889c505023fe206cc34914de2a4454f907311662f2441e812900d2036216fca1d15222a7c2f585e91d7a0b7a4a0caaf0ccf1cec333493f973a03345cf4927943e2cf2431cb43203a2cfc3f0849d166e2ce45668b33166a196c0f584290b3237e225ecaef15e22aa425e8aea80e301c48664667885207ac04b85a1069239043338a1510c6361a488c76906b2463a486cad3121a2b5456d8adf154e09bc567422395b6088c56c40478e16196c0238b8690172e9c40585071e5a3744b24490d95be23cc57042218ee6088228ac51529cd1dce59d8487166d18ce2cb898e8b871d6c291c7cf18d1124e19e8fe90671072e92885c32491071e06f88f10396069c0e781c7001600445a384930c664ee434c8cf1003a148c3b98b370fa2243478e8fb716722cfc59e8aaf187e2ccc32d86cb119e446a486c90d166d1dce008863327721a6467888f1035e36242dc888d062a171c59f8b3d155e2ccc2768b350ab21b2c2d38a4a8b8f49443b945238062171c2b685c50a46105a486cb3f167a2d14ac18b328fa3306c1ee907d1fd118ce0088b4711e2033444c88971636243459b86330eda35243db8fb71da230fa319c8f10b9e18cc44a80cd1d8a223418887d0921b18cc44a80cd1b1221342dc90ed06221db43e8c8c91c92566c3e8449381be00445a388f10396073c0e3808721be3b149dc8b33113222543198b1b112e24342dc888d0622232472484930fa1243659b8ff116062ce45668aaf0b4214dc475c65b137d037e0d3874b01be23fc9f488eb167d23fe449874a91d71d3c66e40df8e96224c5a2874b113e2c6c06f8b0305e221f444993e90e0a073c44d8e0d113a071c0d7819328a6212451f8be918222a4c59d8b3d10d22ce43f98acd12e622dc39a81eb0a6e13b47d5837f07120e1c38b8b37253e1b74496841f095e03ca06fc74b11264fa444f8b1b11361c1444e88f1034e073c0e381af0326306c1a887b719061d9c06f88870b66014cb658b35168a2abc42488eb148e0e1c4908b391ff22cca06fc7050e9622742e680df00a65b2c18d837f168a23aea298d4f1091221e60d83dd078a02e2430cb0b161e2c34564856f1609213e60f8338909b222c44685bd0ed9212659f8b3d159a48345a048439d6256ca41ec8b30a4a0e3a41dd1631c8e39da07ac6070a621e8c6f088af151630d44e48d6101ea17aa3acc1d709ce1c022dfc759087616fc86a48399b120d4462e91bc906746a438b41d3a0aa074c71b4271920e01249ba8f4d114609c2416c8f50c0239b445985e90bd60a2c25a812322050bce179953e903f1d44607481996ba17f45b84815aba22d12405d2b516f5045e5e4811711a517863d185e08d9f1b3c58b459b8b36) (ReplayFast.packedGroup 6 0x696079824900a616cc24693c9257e00ac0eb8d9f0efe14a43a48f6f031a38249fb81a524e51dfe12480530b6603cc9e492bf0056367c0ba84f1119615d41a486bf01ce21643bf88830a8e163409286452c8655822a3c8cb011608e432285468eff014c2d993c9257e063470493f70a1e49ca2bac0530b663be462e81a31212020c95f92ad0a1f15d409244cf96b221a45a84255958a2b0a0a2cb9510d22e32079c145168e014c0798c5d18be143c38284f10492034c35f80e71212225445e8b2081e703cc0a2c893149503ce5258175049213c435f805301a60d0c5a393ed112a0a7c44c8b1b0f820cbc0a281e1153a24dc54f89af112e03cc2878443088216cc58189ed0116163434480372642133c18a9409035a09545a18b4117fa2cbc56c414590b20512287c17500a6092406986bf01ce1db47d688f11496225444b889911261dfc28746bf80a60b8c35f86c7a2ea292a267c0530b663804267856283fb3dbc0fc81fd216a00f49158c048d7f014c171951689e3092402985b3008213c4171961f092e4e4a278c17500a603dc2788ef48b6b285c42a885316361afc572902b15ee35fc1d7915089e3014c0ba80f704922d0c02085b310a6545c44a889911260a7c3e08b470e96235454f8a4f00fa30b43a488bd1b9e3802124c0cd168a09240298175209203dca814249819a014c124827f2a2d09260668249149503ce02985b30b1e03cc363858a849305d406680530b661d6c36495170b8613c404181251c02022ca2781af159a2abc599800f01ce328c42c885316063d8463c417580a616cc5928781003a2cc40ba85b504921d6c65495168b6b17b402943d98b523f444ed89e1186a28c48e685b4849305d459880530b662c943c080e710a609241a88c831df2242444d88e12546107c1ec8ae1159e2b5c56f8add15b64e0c6c743d982ea2cec02985b30492320c0ba8b3112122384951841f11360a7c1a88b251df22d0c5578b3301ce21544298513001e16a42588b3e866b2b0c4368aa885cb2d644368aea84932cc4a8b41759662014c2d98b25056a01048be82491c02445c822923b0826367c3608671007a545c1a8940902ea4102136c03d077a40fc1728079028609b41be42e5849600cc7eb844684932c94598824900a60ad42d98a5300222d1c02085fb24a218c435286210c5a30140b582e5114e0e8401985630816500c0e6948b04d2081419a833706fa0dfc3de8b4501ce21b491c88b507b22bda3decbad10da2be21d0c35103ae44aa172c0530b661e043de82e506a21d62172c7bd1146014c01983a10ac6102ca0181cd05c9092602985b322fa0ad40208011185a320c7d68c5d04925b5441b925108161bdc0928ea1066a522c0d6826b114d2cc602985b3019a2cc4317890322fa0922598c893168e226458d80cd112a0a7c02985b3112e2c943c0801d0dbe17b49f6902d159a2cbe07380530a82215c4298aaf16662d0459c8b3b001e16a432584950a26358454f8a9d13be27cc49b8ea51f9a59fc8414b2580a616cc0738a4b019a225444982e301a62d1c00e85ed1dea32a4641876d117a1c14590d11707d62b565a18b3316762b344c7c513155e3db45a085a91fa21e44a6f8fae8a3721a45a88dc5171a144c478939301ce214c474898f1136238c9d783dd03c2146a4c7c869171a2d440738b47131e228456a4b1f8b8a241c6414b0b90ae215447a8b078ca227dc8ae84d695ff29bc5358a4f186a08f20aac85710aa2b0c5d38b5916f6055488d4af190ae21545d38b5916f6055426b4aeda80644c228dcb9b0a3636749be4ae7a812511c91e4ae3adba04923afc7610ebd133e26790c301e5263e4348b8d10a64ce471a898e95ab2d445cd84fb1b522e02565cae110d22b62562c869157523a65cc8869174d239e5658ba68f0b307c47388e90a050dce2e6835b0f090abe2cf8c58833b039c42c885510a62a7c54e8a4f13721c4c388837106e613841ed82af033a04147c8493d8fc23d2a463c827079904c609893e48c8f2d343238b4e8f9727cc7e6477fa7da2d1c14f88530efe294455096de8eff214c59f80530b660a7c42a87110e26107c0f0858b0b1e05cc344938d07ba39ba3b2c3dd1fea05c43e546bbac1a172406696bf254d19fe42a8853299e2dc22ddc6892db510de17180cd086e0b4c2dd80188c734a9416941d38eca18e463181d286af020471b88c706ad132e33f9230884f00ac265408f801e07ac1a480e710b221544298c79045e024c0478983130230445e692451afe1aec3bf893d084d2ab642b88551ec52a665a8887115d52a167578f6c95072be44388b9a94eb23dc469435786ae4bfa538d4090ac117de5a382c110ae2c6c2fb886915862d649b085a1165d17de55d8ad9161e2d4499f85f68833168404b8b3b1672352c20c90aa94c71d245254a53a77200449f44a4ba7c62d123afc75f00a528e65ca886d15e5289e5c4886d15e1285650a8052944700ec01b95f6942f2b844368ac6942b10cc0ca4a13976221b457d49e990a62d1c9ea88d293cb2bec438893e93c72b644388ac693b32bc44388b8093af144c5388d4a93ab167c55749d3971a21c457949a7961e21c457248c391ee390a2efcb81178a2c3a26ac2e306be317a20ccdc71421039e4e984190e5e123402980e7074611d444c84130816225444985df18d2))) (q (q (ReplayFast.packedGroup 6 0x26c9ea8053011e039c0d2837305723bc44f48a9f1546293c519867f17f618040ce8b7516a63dfc2ce90ea833b2a7c527807d011e0d4402880e710aa214c38981e107ba306c7fa84930752526c925837f06f2067458d41a591964f5442a8853058205146e288e92aaa202c3f0863a8347026c03e808f06a2014402985c5163e223452981a50346371447487e103a1068e047805306e645d40d141d19196039c029885710aa214c160876d11d25554405804703a2446ca5941a5914212920d1c0530b8a023c9e4807d163e026c1a888cb00a212343b683e703464afc01583a103ae4ab44538d4d224a102c273829328121e3476f88270d7213d446382191f89026e03e808f06a2014c10f85c51891023e03e88cb00a2023ca8b80cd112a225c04d81e3034a00a606680530b8a240c31790a7111a157c1a9876d00521bcc279421f819a225444b88cb00a2069677888cb10a606920f1c09b2a2e033444a88971196014402988532da23bc40d2c74b0be9026e03e96bd16662b34a8b8895112e226404d8b1b019a0a7c454808f119601440d286df205a1d2c59741a591963bc414f80e710a6274c4f2836d1506276453a88f70a263e8424c8aa30d561e441428a3305ae176c55d409b8e0a014c54296d0811f01f4465805101ce014c2e68f3f059223c404782e527261e043ad87490136228c4508a27034a40ac4368506834b232c42988e710da2f946ba8af68137014c03e82c9011e4e4c3a4875b0b9a0b9479f88f106aa0144073829f0a3a540c4738a26811f014c03e8f3f11e2232c0288853019a225444b8903053e3bc44698a9f149e3bd410f939680fb232c028805310a6023c04d81a5019a225444b829f27da078c03e86ae83c7173407b913d06ae335a03eca9f149e0694066808f112a2d0c0f1807d1dea087e02985cd185a1d2445e81e79b9e15820f1c08f034a03345a1889500a2039c029961f03be4dbc4389380834b026c04780532a2e05d62e6849701ed026e04780530136545c072c1d101ed026e02985cd019a18bc48190a70abe1fc4072930f1f71023e0288b37034a0144029885316062abc0ba808f019a225444c809b053e2c6c5a78b4d075e1714481865b111a23741a18a9f135e26aa047c175155e2c0c465805110a6545c04781e704722a7c35781e311461f0410f8869250508e604b8cc31666179459c421f812e232c4538b3d00a617149e488cb10b2215c4299175056a382465187490472115433c41e784922c0a0bacaaf1606069444b88a1114a023c0f381751729079e58d80530b8a078c1978a9f135e26ac1a18ca3111e1d8c23541e380a61714465829f056a3f1c201409b80a6216442980cd112a225c44c829f16360ebc10f8ab9157e2adc2e289032da2126424d865b111a23741a18a9f135e27b41968dbb0136026455e8757154e078c0f38bc0843f226458d83af019a225414f889700a6087c15185c5120637a477a42a39196214c5798ef12815087e44c8b1b019a225414f889701ce168442b88551672087c32d911b167d087e029885716762ce42e2865b224626fc56641a596060694328868f00a2215c10f8ab10b3e282c6618a9f0546033444a95be8547087c0d2868f02ea2d6210fc1a50d1e014410f824982ea2d1210fc59d0ca2215c42980cd112a225c44c829f16360ebc46e8a9f153a2a8c66189371466282c21e837516862adc24a851311ee59fc8328706834b014459b417580a2545c047886916762ccc42c8855167a45d40ba804f2c0105d68ba8aaf0b3a194442b8a0b16862b346618f73153e0eea079c2af18b21674558408f91962d14434874b11e2014c2e288891c42294a028c0e700a621542d98175049213c435f80f3034a285c509833527260b9402882a306ee5b540928ae307d6102c0458d29016e380401f85fb043e2c6c1d188f11f5a00bc0478b471e1627b447989512b0d023e513939300a616cc008889b14722cac3de88f9023a125424d8afd174e3d9c04743a396360a8c50b800f1426039c42a85b5168e004444d8a39053e16a4289846913ba276c5468c111afe4d6210fc2a3142e039c44f88a511462d1c51387bd0932126c10f89b114a250e47c7886d15ed087e42c88531b72087c1958bbf03c6243a1bbd39300a60d7c77c42a3962e21b457241a581e61afc278824902ea014c2d980e710b222a444a88971132224c26a829f16362d1c0d2874913c6034c4e98a99134e279454189d900a2144c1d788f7092a126c4618bef18aa1e5c3bc81e313720dda0d2c05302ea13c407984d50d7e09243b685b32daa04945718d291c0222f46f440f389e205d402985b3091a03cc0d288951132224c15183a308ea380431387490a1d06961248a530d7e09240ba81a5168e004444d829f0efe2cec5a18ac3167e1f1458181eb15c258845674ac381ce21544298b33168a2d043c98d4b14de293cb504a3190aa214c52896a08eff05d427886bf00a616cc0d28b471946092444d829f002203cc073885910a630b446f88e11b9a30140f0808b16762c0c19589b11b8e2d0c37bcb45258a1e4c68d41a582ea069458145758b662cb20d2c6bf159a13c455788cb01e613c4124817500a616cc2ba81a5121230b47d686f71a3a157c2b183150e02134c31f88a50be6012a37bc0530b6600bc37b812515c634a4700944f1655) (ReplayFast.packedGroup 6 0xa560e69637052a06b20facfad18be1a943388675052600f41638203193207d41af42e185c200c224cc761053204ba248c87d0e6229345368c97138a136c78442c3858659ea105c1a70415044e47e80110ffa332c34b8127087e044a23ed01106a2319462e904118f508ee47e80110e9e1ff4b128ce30e4e350ca80823b024d11d647e87fd190a23bc2c18cca88df226c9d744698f1e0fc222acae9019e29b425c44199fb224a2200ce4f1a3d0f9e5378a9129ae1e546d993231d210eee240856687471e4c52e8a911d8e1774457437996e21f545bc4377a47a526a1bac04f27c601ea1b6c75519dd0a5e5bd8b7316f21c2c77091ea84a3093c14b8250866b1d443fe881f25a10cb63f48b26864b0d444838087163e3b148de430790ea1b2c0de886905d20d141838a3722b632043d7822a85b323d443493ba85af02a407b42c191ee29b45358a8d186a422467f8934857b134445942b981ae4642157ca0319862682151d28711650a4e88b850f1c010a161ae8e6a84ab16cc88b8d1d0c7d094e44d829e84931e8c3bb91b881d3296c0ea866b043e006c07491ae8473477c2e08781003a17b458e4139920e344c04e40fd8eb610cc0278fcf14ca03f44538139033a08147b784f925c60c1209cc04f1f9e29940ec829d052e04e41df910482731d6c09c84f91c75087e0ea876306b2093c12982bd029243cc6a682108433090c06684370139078e5278cc3179d07463a18791214a204a0e7c03b006e1a120d2c86510b2304465f832483474df44688b76833b5b3437e41758fc21cdc6ba40fd8e8e03f20b0c3490f71039e80b878d0e3e40d2064c349135635dc7e0408f90a60ebca0089aa811b4e843df407d885211ba028c07d019a2d0c03e88951682032403e889300a2014c689889511322c6c5a381610e96172406688971dea023c14f80e710ae214c5578b39167a2cec24d84950f22192c0468b2711a6524c1d98a9d05b21f2c0c7416180a617246898893019a3bd4047862f2da205d423e855e811b1e445a3885710a61d2c59d88d5164e192c54e8aa1154a524c4f989371b8e0b647e68bfd105224b47738261122605ec081808d02c105d6481862f27921242064c05100a6344c77a960d1599023e02986dd19ae02041ad91cf19764aca03ec05300a2344c525405180fa2d1c449951700fa2d1c44986c700a2023c59b409b91fa5902047c09b06a2014c04785cd0b2a01f45a388930022227402880e702ea032447e87b70eb64f8c57881e11836221c5738a7e82eb01f45a3801100a21dcc0ba418391f2275a0bac07d168e224c5a2807d168e226c14f889d0022224c44f8b1b011e014c2e681751676023c2ca8b4300fa2d1c44d829f113a039c47c952d0a1a275a0bac59501ce014c42b885515622d3c3238b59159e2d547038b570c0223e43c98f15145629ac34e860320e605ec7f341558f26275a04dc05100fa2d1c0088053011e1734449889d0b2a2ccc525889b01ce216442a8b3b0ee658043f9804f0e92073c14f8a5316861e3c4eb408f80a22cdc599807d168e224c0298011011e05d444e889b1496401c5a18a53053e039c4298b4501362ae45868b910f26106204dc07d168e014c0088893011e05d4028889b0136216442a96010b3a01f45a3889300a2014c008808f02ea227444d809b1496401c5a18a53053e039c42b88530e9230b40e788df0f1e1c946a5841f09ba29ba04dc85519c245d4891829f14a62d0c47481450582133c9d78bca811f01f45a3889b1126004444e805101ce014c1a88ca9190623f446f829f011e3254123838502aa146c12a408f86a201f45a38c8311c60cec04583dd03c2226c47e829f11e232a4449801100a2014c00e84a1011e1d245998b3701ce215c42a809b0b3a426459f409b90ae215455c8b8f0b424262047c0e7091a1db40a282c11b8a133c56593af04aa081439085130b3a346ca4c83e914de0fac4c4407d80a2039c246805300fa023c1a8809b0e0a43f4b5e81830e92067444a889901523fc453f94091fea1c841f483eb0ab622344818ad4833b026c531818282cf48ec0b381650675060e03e809b011e43f4465805319521edc2e2890900fa023c3db88f100a632a42e2859500a2026c1648ff121fa0d44465848d10ae214c44a8897117e0a7c778831b11a6156ca048a9f07d2330c20f8182813701f404788cb00a2014c429809b19521edc2e288f1033a033444a88971de217d20cec07d011e026c3db805319521714465890900fa023c1a8809b01ce0144654859500a617143db88f1033a4af416488cb091a0d342e1808322620c6c04590dd028e069459f81a31665069632285f91de1068e59b87b711e232a42ca885710aa214c2bd84d71986078454f913f07b9067642b8855058205144748b07099d026e03e808f06a20144073805310ae2154429809b034606743ad8769058205144748651099e49342ce8cc309ae2a7c0f083dd18360ea446b88f10fe21d920cec1a300fa023c1a888cb00a2014c0ce8bb91142229402584fb0d0e45d4719419d8346232c04d93d5011e01f402880e700a615040d286df06e645d415c890d033a139414f8eff0ede2fec0e881e316ae1f845a941e380a60dcc46593d503c616a41ec8d790a262c2c5bc41e3956a2d0c48e8abc83a30f5425985890801067646580510346)) (q (ReplayFast.packedGroup 6 0x514c1bd944115d251dc548823580ca114c7864197832e09249128260832f065c4528b390a620924148886b046a4dcc22d8a9f167e2c0c59e86cb2651116e11a937316762d1c0cb88a51672192c124829111ea355c9b98b3d167e1b2c82483478a6218445578e7f160508d62a08197114a2ce4298824905222cec5a388f50c2222a42df85071876326cabd419784922cec5a388f50a822c6c2c28a9d032e08d43258b390f9a00c20cbcb3b04922d1c1328a91140615042c28a9d145a283417e876b11ea184443587731c9e3af47c09527032e2c22124c2910a822d1c59d9225068e00c44528b1b0f9a1dcc99b8e4f0492028c574424991ea184422d852f04922aac76b8abb05e21b8454e445b91ea2de45848b731d7a1e8c72e424991ea1844435845b162a0924587445b9d7a3094ac843478ed622a45748d5d12122cec5a38b390c9648943b588f50a82184443580a318724dcc2de8aaf16060d1c59b429183420a4440e842516762d1c47a85410c2221ac5578b0315d2169443c80a30062206c24e8773130a2cda212c6df16762d1c47a85410c2221ac1308499167214c43258aaf12022c0c2d2806b13fe280c174887928ee30d44e48a911972234c3b8882c84c30bf459d861104c10a460d088a91676184448482e7108209863b994ea81b7458c06d425b8d961e8c4ff8a05140625cc5f48a9105220bfc45b41d18a5e1e8c4358a9f153a290c5018cc3151a1b9c2a88493188904b6298886b187a2a344f991790a9622cc6d983ed025a24b4494891313ce138a0d8ca9f1542280c5278dc7203641cc7fc405f8c0e207480e8541118214c42ec88a90c96017c55e8b5315b6144c6be800f145e28b44ef895508cd017e32586070a62150402987e110ea33f44698ab1159e2a7c54e8aa11406293c54689f31b8e152c2a7901b0a4a41cc02f884a831f2d545d1812915b9050e43e92d2813f2acc55d86cb191502365a2888d011a157c0298889005203345998b43013e226444a8c8306b22c6c44b8b4101de2c0c56684ed0dbe0bc46908f6c813f2cd45578b45019a2d0c0148b3b15d2224c44b8b4727da2ce4276879a811b2d144468889005203341f58893112a22645a393ed053e2c6c44b8b3916762ccc5a18aaf1682192c28985a9011a2ba404f879d16523db41a981d11599027e3978a9f1542277c6e38fd110522b343c88763167902365a0872f19060d645818acd10f202344c7408f80a60bf48af8757231500a65a28899168a146c01440778b7200445a3920b0b1e19140458db511b900a644b850f155e2ccc58d8011168e240c0668b39005222545a08077167a543416689c7159a13b459a85a7011e328c58187c102621d2487688eb166d023e0088b4719061edc2dc8f6d00fa2cda03bc8951682033414f80111672143c5578b4316662d1c36f873d0f221b3403b84ed166a59942d384a9147e017c0348bf509922ff424d849504c2096c5e94077920622545a086cd0dbe033414f850f155e2ccc0088b4701a6171459b888d190614dc32d85a106862c0c0478d6e8053004459c850f155e03345a18b3316362ba41758895053e2d0401480770dbe1cf443887910d9a14ac59a80d30c5e171459b8f2b0abe14dc1f5845a80ef2d04066829f16362ba4175801116722abc5a38b3d0a66027c02984ed166a01ac2d381b107020e0c0a190ed091e2cdc1a1865b00ee1b6436d839f186a32fc4e488dd21a617c41d8818e873f27fc4cf8f7680ef196c17593fb215209f44ff842500ee3d1a0a1cb3d16820a7c57482eb155e2d0c39787631eda47bc74b8acd0da6441c850841f001e2cdc4ab80d50b72022c2c7409f92065b4431785c511921bcc2af402996362ba4175850f155e2ccc481837f073e147459e81b1166a027cb6885c5208a1cbc7b687491bd2157c2b086d30052050c8df91071d422cda0d8c533167a2c6c57482eb00222d1c48188730a62169c2a2899f186a32fcb2e86d30db21b6c59f8f6d22e643b41a18b370362196c7a7890f1df623722a2d08d12fe40dc566453380222d1c43a8f2b1eda43b228ecae90a1e2abc0668b4316661b7c39e87910d9a1474295c5310a6514762878b35013e17142b08143233229f2287c011120603342e98ec5008258ac5a18a211c9e143c59e889716722c0c5668ae9166e0ba429b84c389863cca287c9030ba622341a1962b002203345108899185a143a28dcb450b9e57c43b58acd168a03345a188950a362d045128ae90a3a0bac5f1451da0d62cfc0088b470fb6173caf887610e5e225c59c844d10ea2cf43c88813098628fc29b853d0a7e30445fa8c9720360114784451b802241ac48185cf111a0d0caf8876b019a2264287c895163614363e0813196822d0c5818b3f159a0bc409845079212400227dc6cb123513ce452825102324782278c877141a330c61e8a9f1aca153c1f98964855f2a7c1578aa289bf2a744f98a9f140618242a781210bd5124e3488bc284a35af4018424f9fea52620eec3530ad2124c128824f03ba306c1ee83a90a55137626f8935274d135e7e58de31b0a1d5435644d1a1ee27b2267c5c912d112e636586c51afd0f667d28bbd0c8a107ca2e88d280eb070c0a985c10eb6338c027801d0ba2151469f95e11b6201d4afa410f87d61bcc08783d9167112962d993c906a24afc576840b2559) (ReplayFast.packedGroup 6 0x18440518ae504ca2a445019527209201d208ac541167600fc59c88a5163600c45a388f50c2221ac08a80a31a3e5a8ca7b94f51da21dcc5488a8b232e41244d189b7032213ac57441158a82036c59d803f1672228445280310e922d1c47a861110d622a414f81152bce1f04667411582461dcc2a0802101b62cec01f8b3911420a7c43580310e92229458d8115168e23d430883eb055e347ca318ff715222a2c5018c350a9a2f249838aaa855f2cec5a381230caa1dcc32285410042036c01f8b3911420a7c018874911522f7c43588a5163623d48ba8c0702a6341c20a8d0b088612bc2fc94b1007a0a94157933d17922c14589945115920b047d742af8cae195447a861110d62a7454691b91166421c1458bdc82472cec01f8b39114221ac4528b4711ea1844acf8eca822b16547b5943f278a4dc420d403f81b62cec5a388f511521844298803f02461d248b781150b2a2cb2091cb3b0c222d1c435803f153a2a348dc864b0a6227cc2f484b511ea22cc14585eb02462a8c5198a9f149e036c36f8115055e0f5401289d107fe168c6be8451239a2e94416845910210abe9b98115007e2a7c5278a03153a2cec5a3864b0a62176406d802111ea22a42a0861110d6152c2ca85a3287e4f145828b5316ae2b3c80e87e112aa1b9208ac03f153e280c54e853101b6008459d861110d604543ad8611168e21ac546916b237100fe59d8b470c9614c406d802111ea184443582af007e3efc2a583eb05be4dd4ab342df968e4dcc6ab403f9676008406d82af168e192c29886df11ea1504308886b0e920b7c46987d71ea21c9c20f87b3034e00fc3c783f107d604567df854a807f2d1c32588f522c6234c46b85310c2221ac7369441022a2a445458a9509ca272451985eb02ae24d45df89cb12c200fc75e82e70aa6153c1ea84b30b460ffa173c0430242041a01fc7d70e0a2d1c32585310a822c1458485a31afa461c2a58b1514ce00fc1f680a30ef6243c1ef8ae485bf036c3a48b3b168e192c298802111ea1844435854110f2393c58285a30a960fac37d878f1cda2a545198d7d162a028ca9390490b82113c61642af968e192c29888f50c2221ac4ff8a0313922a448dc88b32bb20a4614585eb024617a425a88d711a6458c0ab84e517b909265828653161d08d6308886b153e2a745518a03151a28cc2f78d7d0f11065e14f8d9706f5036e0108b33167a2cec3088b4711ea008411a8b39032e2a4450190210b4635a459d8b4711ea15040108235167222943e080db11ae1dcc1978611032e2a2c4db8a9113462c6c018886b16062d0c3a780a329ea347c57484eb1fee4d0211ac0db168e23d4308886b0a62192c59e8b330b46194c4ff8c3d140627245168a910bd61a748dc88b3046a05341459373247d08d63828b4711ea18447708df31606192c29888791d3a299c59989ff0ca5036e5a388f50c222a74546819701b62ce20cbc86b0a8222cc01888a529ea028c1b140db8c222d1c47a886b153a2a341bd876f116646e41458aa3146627cc54f8a030a62192c2f485eb096a048c06d86531665036e5a88d7d220501a654e8a8d11662a7c1b5847a80432cec5a388f50a8208d40188b390c9601a412480211d9e2cdc59f844b167900861248b3b032e08d406d881d168e15040188b390c9614c49b9844d11ea18444358b1b05222a445458a95186a272451988d311ae458c59e85e90bd62cfc27281570d962efc4ba8961009a041c010811f09ba1a7a148cb3b168e23d4124861110d60a26451837a849301a459d8197046a2d1c2a080311672192c47a82492b2609861158ed28493036c3b38b470a8200c459c864b26e623d4308886b0baa37acb518b37055e08aa034cb3b032e08d406d8767103a2d1c2a080311672192c47a861110d601a436f824926e25a8c115864b0a6223d44358a9d151a27cc5818b3f15d219cc4164249960601a40cb8b3b046a036c40e8425168e15040188b390c9623d41248b1b1da61f0459f82f1153e2abc56689af02c1092632588f50c2221ac1b0822b153a2a348dc8fe1155e2a7c50185310b4a137c25f854a8457228cab34069967a08d459f8b3b032e08d41158b470a8200c459c864b0a624dcc47a861110d61b2c12482fd16062abc56682df0b4a465450186a30a9e21bc034892c84931b2c59d82350a8200c459c9373068e2ba2115c0db0ece20745a3854100622ce49b99371167e2cf436588f510d614c457482231fc2503454842238d960e2c5818acd05d20d140de89f50455036e5a3854100622ce4325937311ea22a4308886b013a0464386921905d2036c0608b4304460d1412487e103d6312c6cc88d317de1eac3d4838d15460ed41db8f131dce377a124c86b12cd036e454870d05d2192c298937311ea1844ad18a0f0b4a01ac7da8cb9126651dc4bd89ff187a1b8c144838d186a28b406d8b9c846b1d540cb8b3b168e23d42a0861110d608d404e80a304921dcc7278b372d46165c2978d01114a45bc5068b3911a639d423142498eaa0b9c21d8f9d1a0e1ca441a8ca4846b1f343aa8705032e113459d8b4711ea22a42a0861110d61dcc7278249030a04644528b37167a2d0c59c849d0b2e3b843d18a9128822ba408a823528ed09267278705168e23d42a0861110d6028c59b8b3d2d46165c29788a5167213c4231841f1f86))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8545fc8ae90e2a1234632841f0f09008611c80210006227459c8b3b01ae38a4241835116862abc574889b28b22d045018a910811035e001889b004250a2065c793229100feab78b428043000c44e8541115223f404d875b18ee222c8088343113e3282001cb47000621d459f80db01962cec3088b47004200fc47a85410e9e039c0e18e970532035c08586450c96342459c8bff114a06bc58d899b15d1035e01080e70386032c59d8611168e000c42e88f50a8221aca1f81151522280c2a78f9501ae35a457a4115851253da085c02101ce070c01f874f01b6032c59d8611168e000c42e88f50a8221ac27c8ce3053200dc05a943f22de042c1f5854b13fe280c4e48a91237222cca7b878f06fe22941df8fcf167229946b885ea82171d3c2278f9b024e392c3eb8ffa81cf3cac00140db968e008400196bd2755032e5a38021007e000c43a90fd167d028e46988a3245d000e01f802116762d1c47a886b0a82000c59c8031114a028c58d82511a3d000e01f881d16762d1c47a861110d614c4325800306c2032c61a89c911ae234c8b18cff0bd217ac272810506de2efc4b9877b07c2299c36b890e8197008459d8b4711ea22a4308886b13fe2a2c45994f706fe032a001cb3b168e192c2988021064623d4454861110d6017c4ff8a8b11660dfc0018ae901970d4418d805b0a9e16542d183e51665000e59d8611168e21ac54591b911ea1504459828b145627fc3258531007e2074010945912023a8c1aa8ec31666168c8bc80030d3a2a7483a8f1280bf30d44e488d700be234a05ec64b186a272446b9163236617ac0ab83b880bf458c2f485eb02ae13941dc403f80422cec5a388f50a821844435803f0ee602f406580311c9a017c36f810b153e2a7406d8a03151a2d0c20480e723be228c327410b967600fc3b980cb168e393447a8d5680bf15040188b39168e393447a88a924321c2c02f844d1aae15040188b4711ea22a4308886b153a2a345a1810b0909039e5518a331afa2d2c2428aea81b72a745468b47017a2cec47a861110d653da065c0e716762d1c47a87550e9200fc3b98541004222a430880bd019647844528b39046a12747b58705064621ac5a180db0fba076c469916315222a2c54a8c6d198628cc85b8d7d0c4a10c2073c541167618445a388f5004200fc3b980cb115221ac48488891e525a2c2eb809d09e62ce424e8b430fba2a445458a95140630d44e48a3319b217ac34e848b166e04840a6887720f6458c4b740cb9152133205ec541115202f4184803f00422cec5a388f511521504308886b02323dac0658a9f153a280c54691b911660dfc925805b0a9e336445093cc819700fc2a088a902323dac05e802106a21dcc59d8b4711ea18444358b430196036c46b88d307521f5c7fe8c6507ba0cfc10288a1014a2ce434184a7087e140c7a885050b6e473206dcb4711ea22a42a0861110d6217443b81db169635f45178a2d14062a342a591b907d611a2065cf6b06a23fc42eb8ea918f631941d48c9311ae21740ed40bd804200fc3b98b3b168e23d445485410c2202f408c80db01962d0a06dc54100621dcc0108b3b168e23d4454861110d62a7c54e8b61151a0af2065ce4d273e234c1d487e118ca2d4c5ba808b1e8235f205ec02106a20e142a0803116722d1c01f8e4d0ee62cec47a861110d622a4385859700be4894ad19057167622a438585970a8200c424e8b390ee600845a388f50c2221ac9cf8a1b07523194045902309e21aa202fc8f50c2222a4aaa82351f62287caa8403f80422cec5a388f511521504308803f06a2017c0188b390c9602f43c380e92aaa3ec443a8cfd168502f601888a9057101d68c180e680bf008401f8b3b168e23d445496bd00ea0ae401081c30a8222a428388c12d7a2cec5a388f50c2221ac450829f00be0dec679945315262a545a181831b8e28cc64e8ab116aa38e4099407580421504454850716762d1c3258b391142017c14f8b3b168e23d49ee405f8196036a01fc02116762d1c47a861110d622a403a805f15222a545018a33017a070c283803f114a2c6c68f885d15d200840e185411152141c460886b1676184418640d795d601ac558403f807e2d1a05ec05f151630d45488a0300422cec5a388f50a8200c459c8b430a62192c05e839110ea368a05ec8a901ad017e03a8021115202f402f80d79212404205ec07500422cec5a388f50c2221ac05e80d701b60dec4518c751635036e4548b2c817b21ac45288a10665017e5a388a90a82017c04e94a680bf15040188b3916762d1c47a805f017a2d5a03ac02116762d1c47a88a90a8218441a9878700ea036cb5e80311672192c05e8b5316ae2bac55888750fc232f4a2c40bd96762d1c2a080311672192c29888f50c222d0c6be8a2f140602f41c840db804222a45a38b3b0c2221ac0e18b430b82150c08593c516a24ce45cc80bd90ea33f203acb47152a28cc03a81c3168617042a193c52aaa02f46be4075952a28cc5488a03168e1504b5e8031007f2ce45a185490c9651646be8aea80432cec5a388f50a821844435802101b600fc59c80310e92228408a885d10f2393c5828b130b4601d45a1829f28a2144c2048ded24ae2a441f5874314061bfc56481d51fee549a03ac1151c9e2d1c43c885d0a822cec01f8b39114a2c6c01880db0042) (ReplayFast.packedGroup 6 0x216c06d80d680872cec3088541266e1dcc54a8a330d361414010800300862d0c47e874f1c623a4c19a85d680872cec3088a951466150499b8773166e1a6c282869d0006227459c853110d62a44501854f151627242f581210bd2152c1ea84b307d6010c6618a430042144c07f885b020e030c599804d0af1041e55d8ab10f461d54203926f154e439c37440ff913a2ce42988a030a960fac661907b1b962ac4026c41f0eaa101c92d40218646000c44e8b390a622cec308886b00421dcc0268595038e03fc09188f111fa041c0f68a9115262a2c54a8a0319862724519854f0bd61a7459b8b430916010c0a6907b1fbe37fc55e8abb0f4651c20f6c1070246000c47e88f1167618444358362820f0134091888511e203fc0108003113a2ce42a0810723aa07b47f0837f06364da4898944706ed07b636f804d0246000c47e88f1004203fc2a085d7089a071c2ca8773113a2ce42988b3b0c2221ac5488a8b152a280c4e48a330a9e152c2f485eb0d3a2cdc5a180db008612cc1ea907b01ae3c8c36b8abc820f1b7c026812311e2000c01080ff0a82175c22681c70b2a1dcc44e8b39167618440f6889b020d07b6435819f913e53da091c19f0245041e298861110d615045488a8b1406330c4e4854f0a962cfc32785e90bd6010c25983d507fe1b4c0908f23139625d44af82ed05ee2aa457790d3020d067e1a8804d0686000c07f85410b2a2274454812d913e08b2091c003004203fc2a0804d0bae2cec308886b226e222c39787610ece048c24191bd02ae06bc44d88b881ff01342ea8b33009a17542ca80210ee6000c44e8b3916761844435854103da04b40cf80ff29f6283410aca8d0ae1067e30888f9150235f2096c04d0baa00843b98003113a2cec308854111520dfc09688f111fa2d0c6be8a2f16c2016c9258182825b07b402685d5038e165401087730006227459c8531167618444358541115208545a188f91afa28bc5168cc3149e2d8454694e11632255481b828b1b964074096819f16e9085640e80ff167907b60e3804d0b2a00843b98003113a2ce42988b3b0c2221ac36f865313fe280c4e48a910bd6227c58d857106d64b4c59f41c780424c6207fc355168623f47f240d78a62184443588f91fc236545488a8b152a280c4e48a330a9e152c2f485eb091612dc6be804307aa05341ff8f231396257c4f3893505ce127c3ef825d1b5d013601080d72632013206bc0030042035c59d80ff02ae060e44f94f482af0dfc44e8b3902ae353207fc00309061dcc59d861110d6060c5168b431afa227c07f94f48307120c080ca8d01d7226ca7840db86fe120c3b98003113a2ce42988b3b0c2221ac5a18d7d01b651640718aae81b7036c2d2854f0df22ba206dc1830b2e356c02d924b15d6477c554404d81ae000c01084830ee6227459c8531167618444358fe115222a2c54a8a031986272451985eb168635f406d810112e601340e380ff01d5071e36f87730006227459c8b3b28b20bb40c18597212a0a3425b8f228203036c36f80d700060084241889d16723f8454a8a3316761dcc3088b431afa2a446618a0310d604040759459022a060e55a91df169504562cb8dcb1e424812075caef15d61d8407541018006227459c8b3b0c2200843b980d709063f8454a8a33168635f407fc35114e62cca06dc0d700062d0c1658003113a2ce401087730a622cec30880d709063f8454589c90bd621ac4b9804d01b617a45488a4306461504574835119521cbc07f85971ed62dd45b9957106f21e8c6f8938915a606ec0d983d502020bea07fc5310c22120c7f08a91140621ac2a7805b02ae0c7206dc003113a2ce401087730a622cec30880d709063f8454589c90bd617a454a8a331522330c50182fd168635f408a944316360f0406d80fe822b097c2cb8dcb240a411c7928f2081ff14c43088fe1151627242f585e91522293c521886b06760ce404581e1022a168c2cb825f16ea2dcc67c86f127121f541ed80ff085d0456298861110d63f846ca8a9115162a545218a031986293c4e48a330a9640bc60590ab0bd217ac24584b707aa097c5ba8b7319f205341a781ec81b70d4c09140d78006227c00188fd190622742a088a91d2638c479e8e970ece3282010c003113a035c06d80211d2623f4718889f0ece320c08540218006036c06b8021113a2ce459d8541022a55c40918351237a055e0d7813396862cf43ea8b3e8247000c44e8b3916762d0c59e8b3f15d22b340de87d4822b120c01080e71675036e0108003167616f406d88f111fa039e3088b43167a408459940db8042035c2de80031136514c08a80db053e38342ca889d167214c459d861110d622a433b848315d217bc2a7837b06a21edc02d8a91109a1cbca2d8a43229206bc073411580063a4c44f85bd01ae008444e8115078611f40854115804216f40018e931136227c06b889d16761844435854102160d4441c81af0416306c63d81c706f62a445218848821715044548eb881cf1ba45a840db8006227459c8531167618444358541115219dc7ca40d78006170405683550a82404406b8b1d25de3e9206bc003202223f45a1835527b202b401092251136000c47e88f10e5e2cec308886b053e38341bd945315222a4c92b8a43149e371c52f850510562cf437488fd053e2cfc5668b411992)) (q (ReplayFast.packedGroup 6 0x2cec08a8123025a2cf4061c5310c2221ac365814915223b8458a8b5705d2030a0a4c531140625d41748248825b04b4aae8064825b048c03280e701ae045459e81278042000c44e8b390a622cec308886b16861b2c47c87a30faa0b1490041158086000c44e8b391676184408a8b99174a190477090210f462a445a98a432aba1cfc97c8ada822b000c010889d16722cec308887d161e2c5447c90210faa2c140de955d1591035e001804301ce0b2c010811501ae2c0c43e8b3e822b227c70840d78006227459c8531167618444358cb912e627fc06b86531679035e06b8aae81cf01942b480430042000c44e8b390a622cec3088ae515ee53f457a887d00da2bec47e889f18ee481c57580c38b464b4a036c87d0a62184443588f91dc240843d187310faa2a445498a8d2402452c0cc8a4f1b8e51c417a83f307f6001448784db092227bc5df87d90c9a127ca20406580860084001889d167214c459d861110d622a43b9933101ce030403680c3103a23e4093859700ca2b9457b94fd15ea3b843d1850b0e622a445498a8b2882330c4379471034a138421e893880cb165c47c85310c2221ac0328a9115162a545018cc3139228cc2a79095205e42ac2f485eb1af61a741468115029e25d4a218f3105cd04562cb8dcb205e3c9408a406591f23b845cc87c900c9049e9988b0915de0a5c12f894281872cdc0738b4300da0084021877300062cec308886b024e030c4938b3e81874cc459f859711fa227459c8531166639ec5668b3d16060d14061412795ee2bd4a4b8a1f15d501b659b806d0247010c59f406d95d22cec2cb80e70182008402193310ee6000c44e8b390c2221ac03684290a6a0fac09188f111f253a45a1937516822c0c0d58acc80db000c0368b4301af525c599406d8dbe0304001889d16722cec032c8f90b2e14c4308886b00ca30f454689f308ca152c6de85250bd20f54a7f406591f2165c298861110d6283451680650a9e280c5488e471b7a3c42032c8f90b2e1844516869d141a42ac0a78dcb085601b40328f1102fe0e2c4b680d70dae242a091c59710d649fc3e4878a8217177c5b940c385d22db43658db7037a27d44b5886712e63d7c2168983141a29345f489a913fe0fec21e8e17181631ba021c10b0086150406193370ee60084001889d167214c44358b03155e226c59b8b41167a227c3668d6f1635042e001889b00061d24085804f0086150406193370ee6008444e8b390a622cec308886b02460fac2a589ff197e5652091c8a909061504308886b2bce22bcacb8a908217010c06180e78ee6008459d861129d5030e0738b3b00060484085823b0185048680085bd0876162c472925c8217039c3ab829901ce000c3ab8043003608ec0a4889f00420644001889d0a8222a465041079136000a07fcb410f262ccc4e3914881cf000c44d800300860064073823b1152120c4658b3b0c2221ac14f94f116862a4c6e389c70ded039e3aa90010b7a10ec47e911c8087000c02195e50eaa175471880e70b7e1a4a073c0431fd61dcc59d800300861d542ea8e31168623e401095e50c2221ac44f88df0e4a53dc20f8b371522165c661968d1b95010e021800301ce2d0c47e87fd0e9e11d48ac88ef2bba073c09340e780062cec308886b01ce03ae44d88f9103a170435e80a5101e2224393918711c2080c2be40e78006227c58d889b167623e440e8021113a2ce4298861110d615047b580eb29e2039c59b8a91152a208c6618a3311be39cc3cc40eb8a823dac40e829f167623e40108003113a2ce4298861110d622a4397874928a6076c367925722920bc47c28b510d9a59a2073c81d167623e407340438006238c02140db8ca62b62052c749053e0dec72c80da80872cec00180211fd645640218b4311f2094c44e8b390a62184443580eb15222a4c54a8cc31b8e28cc05240db91f2036a052c8f91fd6227444d88ed014a036e397874901b502967f58b3911121c942ca85c1083e1e6459b4043913e1ff43a7941b04990086001802111c20292010c0030042010c0e1877306aa227459c85311676184443585411136227c8b988172d82589414f8b1b19e6514c5a1914916322d545a88a8b0d9a3c52052c02100860d5400180a5101a307c19f40a580860d540108003167602948b988172c4a030e24180e6814b000c052802100860d5494d8b3b0c2221ac47888fd01d62a5451980c281b7514c68d40c391e2010c00188fd16862cec01081c30ee618446be83c506da2cca052c0030042010c0e1877306aa227459c853116761844435854111de23c447e80eb14f20cfc19d833915222a2c7b58205140627242a580a50bd20fac21f92d8808715040018021008601ecb5e889d0166227c1b3810a81672034407803d259e4b9203dd64f1c3601ec60f880d009901ee1a896bd18ca0f740598c7c809b307c221910b0b25010e010800316761844435854100860134075807b033d013699b889d1152294c87e9625068604b2021c5410006008444e8b390a622cec30888a91522280c0218a53120243f45744043952a28cc2a080030042227459c8b3b11522cdc0218749009a113460e85d7074901362a080030042010c36f8b3b0c222a5451993370ee62cdc44e8b390a622a2c4e485e90d361364282869d10d62a44501854b07aa12cc28b80ff103a) (ReplayFast.packedGroup 6 0x3d4566401798e60462002c00524ca000a002c7cd16862cfc00180110301000e001801f1685000e001889b000a2cec00f8043002e00fc5d14017803e0a7c0028b3b11f2027c00b80430042000c44e8b390c2221ac3c984091526371c997802516a640848a48b9910364072012cb3b0006227459c88f908122a445278005013e15a400b80430042455c9f2802516a2206c5674005800a2cec47c809f0ad2007c00b80430042000c44e8b3910d616f46398b3f16062b34012887d0e7207ac59e8deb0ec2006488e889b083e0a7c5a08719149e0e8a002c0d700090096365806c800b2cec47c801f002e0bf4001889d167218444358b1b000a168c2d280250f461eac3d48aaf00de0d8c6f58b3280df14c45488a8b140627242f485eb1f9a041448b892d1296273c03784390aa500960028b3b0b4a2abc001889d16722c6c2988b3b0c22150458c8a8b139217ac08181051f9a2a545198a931b8e2a4450188f910d6510400285a50b46027c00b82fd26e21cbc07380ed004a036c84e869f10620ab44b740ed90d6184447c80e7096614442a99257106201bc15689491271039e26c84e524ad009600b809f26e21cbc1ad8003113a2ce459d854116322a4c52f8a91140623e417e80430a62184443580f10aa601bc4a2894b128e24d448b82d5070e396c01280ed16a5036e0028b3b11f2000c44e8b390a6221aca2084d90a222c6c308854116322a2c4e485eb020604147e685a501b624a477389e71786452c1ea849f0fbe3c5206dc003113a2ce459d854116322a4452186df140623e404f801f002e0bf402185310c2221ac1c380db128a01bc2a983d502660a040da8e5b122607bc4f5876f093d036e5e1914b0dd20f540da890a800b2c6c59d88f9013e007c00b82fd0006227459c85310c2221ac2a0800501824dc406d872f1afa1a6c245851101ce2c64a208a9115262a2c5218a0314be27242a7854b0bd63f341ea8105020601bc078894512962f0c4858917036a1ba2073cb3b0c2223e46be801706b61e8c599802593222cf2002cb1b167623e404f801f0086000c44e8b390a62184443580db1afa1a6c245851101ce2a445498a8b1406297c4e4854b0bd217ac7e683d5020a040c07887a3020207bc3b7849f13de001401241018a62184454589c90bd604142f4886b1522280c2a583d51f9a04044a689290da2279c78a849e820314c43088a8b139217ac08285e910d62a44501854b07aa0e1c00289ef093e346494540058dbe18442988a8b139217a44358a911406152c1ea8005036a04ca078c3d507fe3c8c4e589d113ce24d4012849f0fbe09643d58de481cf2cec2888505163623e404f801f002e010c010861110d62cfc457908706c641fc5818b33104a20845ed881b05e216f43b093150032328c5668489083e070206dc86b020228b204fc01f16762d0c47c854101b64cdc001889d16720084021877301ae027a06dc0e710d62cec001889d167200840218017003e1dcc99885310c220d6c2ea899106c62cdc5488a950b2e280c6618a3301b5039e59d8043003e1dcc5a1861129f22cda06dd0ab0a9e1a74045805b02f203c206bc89f000503162a093370d362cdc2828d5f1b95007e001889f000623f400f8c770ee61504a4b93370086008444e8b39013f14c458d889b10d62cdc5818aaf16823d5c6b7401f800623f400b8541003e027c803875b2391027e2a0801f1ed6008402193310ee6000c00b954f113a2ce459d8cf10246041c706945310c2027c061c89f1635027ea2985310c2221ac35a82f11c062db44b98995085228fc4ff899d13e22d4456793891ab61a447e690e4803f000c44d8017000623f46c48b7d113e2c6caa7881d0086008444e8b390a622cec308886b0a82007c6788e0d28a6218417880c310fa25d44b9809f198e2a444ff8981135a293445b854f070e031406d8ace818b21f417881eb069205846bf871706560eac1d684e9018a190c11840c397322b6c2b78b52803f010c59f875b002e000c47e8d8916fa227c58d954f0042227459c85311676184443580c305e221f400f81af0dfe0fac1228f5e803f328c298886b00ca2b3400f8b3280cb21f4178898321422d0200fc73b03d608bc0078aae802f2ba400b80650042000c44e85411152007c47e9007113e31dc2e08a3a803f048c06b801700ca000c44e8b39167622a452980e7003e17045a193c501861844435819f05d214c4308886b15222a4c50189751b8e1b5436b8b33159a168c8bc861f17ae153a00fc0e71152294c09180d7002e0084001889d16722cec0c88b0305d2007c08a8a90803f1504a1f85310c2221ac75188af16662d0c55789010f1e1ea42898737197224cc50281af003e2784828870081cf22a4529812301ae005c03280210006227459c8531167618444358e290686039c1af821316060ba408a8a911d4622bc5578cb912662d0c3d4801e822b000c44e8b390a622cec308854112c5039e5a181a11136117a06bc043167e21f4061c0211605005e010801723ce048a00bc043167e2cec001889d16720084021806501ce035c08a88f1167a14c4308886b0a821b2c09380c30ed616f409682e905de43bc58a87d504b6452c0d7952707320d7400b811d0422468c4e6412d8006227459c85311676184443591fd2401045606b80e700ca0084001889d1672))) (q (q (ReplayFast.packedGroup 6 0x25e2010c0050006007c83e89070082005c0088b47115200848f0401f800600445a3803f003e241c0238bbb0b72009403040478006007c483881d15d2005c002854100222d1c43585d3259a47b4018937319e22cfc59e8b390d9614c4303822311662ccc54883f90605007e5748017000a22a42a0800300222d1c4358b430092174c0208e4f00c6229459c87fb003e2a2c1ae8c351d5a011c6ab4063800a000c00b8ae9009201042e988a90a8200445a38b1b0d4e16141ae8a9d1d5a3b4c01880468093000c008854116862d1c0c880630062229458d92070f8216144d68a9d00da21e41938bc9009249aa036cb0f15561e8c035851880c70014454854110d62ce43fd86071522280cabc40498fae0784031403f95d200fc00b8005115215040018011168e21ac024804116863ff472788028093000c01f85d3002e00140088b47120e4b348f69588807f005c0028541000600445a3803f1c9e009459c8031114a02c458d8ae906be49ac0479346807f005c002800300222d1c2a085b9007e01243038b39114a02c458d918b252101265a1886b0fba2a4452180052cdd00fe4838bba802f00140018011168e21ac00b8b390c0e01b403785b9183201045a1803f26e601240738a8b186a559c3228b3f16822ba4905809f083e128c5584049807e01b4002806f000616e460c804101ae06443b180171672181c0088b4710d6012445186fd163653dc90387c1035e266c5468c5515c900fe001806f0b723064036854101ae2d0c75b800514b61d8c0208017167250849ed803f0f661c8c0d780ed108648ac98240ed8c0e21ac2a080e701da2b9404f8aaa81db2a444d1819115d20ba4a9b40e79b662d0206bc00500de000c2dc8c19008201b406b835f1d51035e002806f000616e460c804100da005c59c8607115200445a3886b26e60c7c4518ffd01ae198432f80e715222a7c7f088af28c2508c145838d28a20ed449a80ed04ea2eaa076c52517b9039e001800500de16e40088b471152150400b8b3900da3064020831f11463ff406b86452416107c80e8a4f098e0ff480e8ac116ae2b7c0948ba481af40749b9860710d652bc6ea8a9f153a2a344578db328a2063c55f406f80da005c59c86070a6200142a0800300222d1c4358e4f01ce01bc06b8c190b2a174c076865b18b228346618a8d13e62a7c7f08291115d03b606b875b0006241c44583431832174c2a0800500da005c59c80e700de00447278b4715de2c245a58ad316ea2ad417481eb108a0acc4c386132161035e03680171672039c06b8b3681cf000c0088b472bae009206bc0e700da005c002854100de035a073c005286e2cda06bcb43000a2ce40018011168e2cfc6e18b3280db000c008806d0e92035c3ad8017167200145a38b4301b72ccc59b8ecd167d035e03687630eb6005c59c80050006150445480411d2e2ba406d8ca080db005c59c806d15d2000c2e880110b721e044c58005168e035c9358b1b01b7228c557809f80d62ccc5a1809f1681035e00185d11152004403983431316181c002885f16862abc035872b11462d04599809f8f26169ca3b406d8006262c1918017167200140088b4700da40dc4838b4323362ccc5578b3704de2cfa036c0171d2e2ba400180111e562ce43038531000600445a3806d155e2cdc32d8d6b00be27fa036c0050a8222a41b08ca0802f00142a08003006222943a48b1b002e53d406b898b00da06540fd83eb159a2ba41758aaf26da2cda036c0030a8200c43a4806d002e229458d8011013e2d1a06bc003000a1504018806d002e229458d874900222d1c037809f8ba24a42037c7491ee101b600b854100621d240028003002222a40368e4f0ba201041af807280db000c0088b4710ee217c42e80170a8200c43a488a5000a21ac4c594f500da30642e88595032a2bbc55a8ad303f601ac4bf83eb217101b62a080310e9222a400288a117be000c008898b1e5616e463f86690b16508403995cd0f66500c15881cd0c4617e40b18c2a8087004448385d12272393a00bc0030a82229458d8031000a00445a38017120e44e47a2803f0fae010c728403f8e923ce47a882370f65005e2a088a5000653d458d88a1006200445a3829f002e2a748cd832e802f21ac2a088a9151a161415d4005915215040018011168e173c0028c19013a55c400b939b007e2ce445282e11636393c10b87c700872a742c28ae8807f22a400185cf0022001460c8541002e2d0c5a3939b10d6181c01f94f71b664ed201fc86b000600444548541000a1d842e78c19013a005c303922515d214c453983431522280c4d1803f05d22abca9b806b1b2100fe00180110b9e001460c8541013a55c4581402595d22abc3038b37124a2c0a002c0030d32000c0128011000a2c6c5a3886b273600fc021800110ea1f3459f4043800a00fc0018541004a0b8459c88a90022173c00b94f5168e4e6c7f08a8b186a2a444d194a70b9e00445a38bc70b7e474c322908d1dad00fe0018541115200442e7801715d100964548541000600442e7801715d222a42a080030022173c00b800529ea2d1c9cd8b1b0d4e44ec5578b4305d601ac0018011168e4e6c45494a7167a474c3d181911b91001600180050d3200860018011168e4e6c4528b390c0e21ac59b865b10ee228c0cb401f90d62cdc7278b3d0cb6) (ReplayFast.packedGroup 6 0x2d0c0318dee807f2cdc0108b430a5e005c01f8351004a0084002854100920ea41ee833b011601b459c803104a2081459e88a1166633cc5a08a7f0f461664366863680db000c0088b4710ee0084002886b1152196c03685950b322d44aaa80f523a62b3a036c00300222d1c866806d141901260128b3d000600445a38877007e15043d1806f167209440128005004233cc01f88a1009101be21a90ba8093005c1a88021000600445a38ffd11aa2a748c48b40807f009400b8541000600fc02485d306b6223c397806f00623ab458180030022229458d87c1166e393c0028b47167a14bc43587a316662b341fc8599243e008c196861b0c3201cc1c38929126a391433281d080e7562c0e2866503762f72037cb371672181c00295d0809300fc012800511521504a91804916721274303881503b501260018011004a21ac45287c1114211ac59b8ca30a5e26f201fc021168500960108b43002e001401f80490e921504454802101d2301c68387b303ae000cb2b8ca300222d1c43580250b7201cc0a9801f062a0c440378b390a62181c04788a316361f0458182f118aa30f4546923500c61e3c2c3408f9152229c047858d280e191407c85eb13e22a54073408f844a48ac8058075ab860b1c1be406f8b721d244508c7f0cd218a2012cb370006004401f8e4f000a005c02496570a8200840748ca3168e21ac2978025167222944508b1b0f823ff47288b03153e2a7417889af151a25d44bb952f188a1b6c36c809912150096001803f000a005c02496572a461d240124049802e00142a0802101d2000c0088b470062407459c8049168601044318b0516223b34584403f800a005c2a08021000600445a3803f2cae2d0c020803101b62ce201fc01706a200fc45485410042000c008806f0e923aa4af480730d66023c59c849d166e000c0088b4710ee01d2047c74906a22294450891480eb005c1a88ea90b2a1d240018011168e181c036865b22de283446b90c9219901be0108b430a8200c459c8607002e0d44002802101d246f40eb901d23aa000c0088b4710d62b345578b33167e3d5406d88750b72223c0d886f511aa234c30e83a90c8a2d041ee858b114601d2036c017187a2a3438e403f802e00142a0802101d2000c0088b471d8a00fc397874900622ce40248351190647542ca85b9288e44c491e808b2936492c1bf8fe100d32a446618c2680930014024806396fe2aba024c54100622ce43038531002e001401080e905fa000c0088b4710d62b345578b3316062cfc7aa8b43001e04a406c403f8006005c762802100222d1c444888b0f6e16542dc83431c9e009459c88a511422c6c3e08ffd0f8e2a7c4d78b0305e22abc4fc8b36804b000c0088e4f00422d1c298860722de1f1c14f88a30f821eea010c0170a82000c0088b47120e021c0188b390a62181c0108c190eb616542dc87b7268a45bc3e387d704e2559c32d95490cf100860318003002e241c7628e23010e150401085b9004a0c941a8820b18361f4463d40258006004400b80870b72165401f402180c6001400b8003120e388c0438cf110d6320c010851f007a052c0128a4300d201244518e0d167a348c5994049800600445a38541002e021c0188b39120e320c01080630a3e00f40a58049004a290c0349235151a2a2c5019373111a0d0c7628e23000a2c6c3e08b3300da14c44358b0f15562b24588840f1d1e3fe2036c2f118a901a600b8003010e00449b9854100622ce43038531120e3b14002945311462c6c5998069153a2abc59e8b030b4e598a034c00300221f0400b808726e62d1c2aa832f002e000c0438011168e01a43fb8b3e80d3514c3b78025103a24e448c8a690ff2005c001808700224dcc2a080311672181c29889071d8a00145578b3d16062ccc36585a710dd009600b8003010e00449b9854100622ce43038b4710d62a4454f92351fc20dec14588a316361f0459f8b3d065e0e242aa87ad0fee2f72010c063002e000c0438011120e320c2a080311672181c2988ec51c4600140349523004a0082034c0690cea0f1a034c03d0ce230c2031c0370076005c0018087120e3b1400280630b72320c0348645241618142c64069800600449b98b4704c215040188b390c0e14c44358a9d151a27cc1bd85eb114601a458d4063806e00ec0018017120e3b14711854100920d44aba80b918f501260028003002e241c76295230006004400b8087007f0014483854100622ce43038ec5168e21ac59e8b3307f24c344ff8cbf02bd009645187c1187d0086678886b28a62ccc59e8a35148a2e8a00fc6712b99005e00b8b3d15d200fc012801f0006241c89c8021167214c40028904807f009400f8003120e44e40108017000a21ac2a08031114a3f1c7a28b1b0b720d0c450945326c652f45488a43134600fc57a8ac715d6011e1fc87411d7d00fe2a0855d167900960108017004a00fc4528b1b15d23a5c4509453226646da01fc00516662ce430380250042005c002886b0a8200fca8f85a715522a9c2398b42807f2ce43038531004a008400b8005007e181c2988af51bde2bea01fc86b0a8222a4ae787fb1bde2a4455d8a031a49009600f8017000600445a388a92d7a529a010c01f002e00144548541000600445a385d320fa241c5a18041004209448e98b392aaa24bc30385991b86)) (q (ReplayFast.packedGroup 6 0x2c6c4528b3911462d04024805d16664e5c0208e97008d01762e28781002204e4aff404780222d1c59f887500864e6c43680050b8a005c45494a70f02000458d88a511462d045a18acd0e722ce40248811083e1e4c7aa844d272e010457f858f155e20a4045800f008d012643a8a51149e2a841d194ae808f2d1c436823d10222a7c54e845712b22a3406a961d01cd010e00b8011168e2cfc43a80050b8a0ad448391390d322cf47a18acd166633c40de800f0086011c5a088490fd628fc61a8c1111ba444440886450aca2cda023c5c5120e22341a181bd0d9600445a3887510da22844518b391636033c1758a87130629344cf822f12fa4e3c4db897303ca3e4c65a40438b8a241c446834322722b3415a8b3d037a00445a382fd008e010c46787eb06522d0445194f4808f241c89c869916662b342e28f43001e22341a182b5167a06f4365881d00222d1c43a94530f5e228c58d80cf07620ecc4c18a4d046625f43214043920e44e434c8b33159a17147a1800f111a0d0c15a8b3d037a1b2c1918011168e21d46648a3f148e29246088bf512b6248c4d4911112fa406c388938f04662a1c0338b37083e108c1dc8b1b28ca056c0a888a3167203445a0805d17f25684485849504f624a200bc011168e2cfc00285c51606005c56683450086207415a8699167a33c4183838b22ca22b44a988cf0971010e5818017167e0ba40088b4710ea00142e2886d2736000458d88a5007f2ce4451803e802f2c0c17480050b8a00445a3886d05fa22a4abb939b1686529cb0f801703222d043c9803f167242fc452805b0a3100fe5a08f5516864e6c59f803f0cb6009459b403f8f2621d4a578f372436061c54e40258da621d432286610cbe0e8c2c58a4f12ea107c38d853d0a7e2faa010cc251d29005e3b189bb05b5001659a800391521504435800300222d1c0028025007e514c5998b3d16821b341fc8021159a010c023874115d2291c5f489211526005c0188b3f167213b42ac88750091005e0018011168e005c01f802100862ba459e886b004a2d040028b3328a62b340238a471242178c7e3939a809311742a98301116d00860018011168e005c0028b33007e2cf41fc802516821b349cd94531152150443580b100420424276855915d2018cabc8a35140a280c59f8be915225af437795d9116e0bfc7af403f800600445a3801700de00940018011168e005c478800511521504435939b16662d0459b8f2b18321d6c29785990ba6222c5578343007e021c574806b00922b341af8195001e0c8c0f081fb040a0facafa856b1eb23d941e883e313fe281450480951ea230d465f89c9123e25743eb8f4f19ea01b41b088a51672156432d85090bd200d41dc8495023e0aac7b3822880db000c0088b47002e4e6c454886b11e20014599802516822cdc7958c190ba62abc01f808715d21d6c024819503f60fac2b58a0913522c6ca7a82eb0a8901260018011168e005c9cd8c190ba62abc454886b11e20014599802516822cdc795803f010e2ba4035875b11160d0c2cc852f0a8240dc58182e9012e0e7c6998cbf29ea2294024403f8b3214bc2a08031167e2ce42ac842900fa196c660873b00d605745664025800a000c00b88f100da3b140399523004a00445a3803f2756228459c860710d64e6c5998b37167e4dd432d842907d614d2039c025002e000c0088b4700df16e460c939a80db00940018011168e005c036875b273501b60128017007e29642a0800511422ce4303800300222d1c478886b1116222437d86fd068616542e985b907d606bc98689ff141232fc4d488a31636443c60984bc809300445a3903702bd00fe2a080251142000c00b88f1115245cc61683430b2a174c01f88a3045900fe00b800300222d1c043939a804b009401f80438006005c4788ec500222d1c479800511521504347886b27362ccc59e8acd155e018c04383f90e82003c0188b3f09da156443a86cb1bf628d47af88ab035e1eb44ee83252062432c58182f313f500fe012800300222d1c00b88f311e200142a0886b168600fc0188cf1167214c402180c115d22ccc59e8acd167e233436581bd10ea2cdc6068a3f12e60ba47f6404395d2000c0088b47000a009400b88f3168600fc2a080311672010ca8f8abb15b20d2c6b1814080872ccc557854100622ce42988c47159900fe01f801711e23d1201fc025000600445a38017000a15049cd8ae916662cf4566874f025606f43a081e1007e0d5482c8aaf10ca261a01fd2cd06bd00960018011168e005c47888a90a8221ac01080252d7a1d5c2e5888927362ba42dc8fc30086107c450859a804b00840018011000a15040188b390a62181c012835306ba4dcc5818ae916662cf40318b3f05d24b4a012c00300222d1c00b88f1000a00943b48b33167a2cfc44888cd240500960018011168e4e6c00b4021800600445a3801711e623c400288a906b2388cb44888d16ae2e74a3e85b9119a504200bc021002e00142a0800300222d1c4358025007e16e40208049167200c44528c7f0cd2448c58d858b2b9a33cc45084411ffa2cf40368a91153e4f445e4837f1606500c92592bb1a7901b6a29808b0042005c002800300222d1c2a08a43135e56ec0d7916706860d444f69226809300140108003007e01040128b3d0c0e14c401080051666) (ReplayFast.packedGroup 6 0x32a4385876d22fa072c8c28393007a0ef408d41018dbe17144548b472d7a40545298ee901f22cdc07dc29f0dbe514c434865b10ee04440cb8a9f153a17ec5218a8d0abe22c41f5837f1fc654aa07cd0150f9a034a07ac8a328a503c615c8b4481db2de45b88b7316ba20645a58a010ca5008601090ba81d317f459d40e78a6221d43258cfd15d6536455840d9913201f206bc49d298503565a388750bfa192c1a992252ae21dac6c185950d3a2cdc83d86331575034672f8b36818b2cdc2fe8541266e014c43b8111153e2a8c5018cc3146635941f580c48197167439b8aac81872a7c0f18b36817b2a846e38a9f1486346cb2640b18e5e222c44483530b9233ca04fc33d234244c2047c5b114c1021e22181fe80fb2cd40018b4480df01bc1be407389ee12b2037c2c704e501b619b91e880cf317c2d996d50ac60c5437f4063915200a406682d280bb1b4c9f54049945e2a4454f8e470d3622bc45989c109764a1a021ce4d04724e7201fc01710da000c4548b3b166a2cfc0178013253e2d1ca94803f166e01240219225050e295c02e404380062cd400985c9005e1d9c01f8b37002e2cfc0248de7167a2c0c94f8acd0e6a010a02ec2fd00062cd43b380491bce22a494f8471168e54a459d886d06be0a1c451886d16820dec02e8b468093000c59a929f168e21d445495290b922cec43682fd152e347c58d88a31682295c024805d951630d43ce8702809321b4689837a807f000c59a88a9002e004c017929f08e20d0c59f8b4710ea54a43b385c9089a207459d8487007e012454b8355159a2abc672859f167a1b2c39a81bd00ba2a7c54e8aa31486268c5278a8d14663a3c033938f27620b644fe405d8b3e0c8c58d8487167e21d4655916311ae0ee44528b390fe614dc71c80bd1455012600b8003166a004c2e4802f253e2cfc5a388751676121c01f8b1b115211c41a1952910da2c0c1748049159a0174451956280bb000c59a929f168e2cfc54f8a9d135e293c5468a89167a41bc3ae85fb0f1e46e2024cb0305d2121c43a886d244a2abc2cf809716da012454f89af198636e48cf8515141501260018b35244a2abc2cf8b03090e21d4655916311a63a7449a813d167a01245468ea305b20c3c4944049812e26b4506919f0e1e3b9201fcb47115254a443682fd06c2347c0678a97153a3b4a009cb3f00062cd400b886d05fa22a459980130b2a16cc3b98b37263210a401f8b472a52012458d8d1f019e283454e857f1da6235c045835321790126381803f168e005c454952900062cd400985b326322cdc3b985cd155e16545998b3f16760bf429b927f1d3626644fb8cc5141a330c0bd80cf153e403201fc003166a004c2d98b37002e2ccc59f8b3b113a2ce493f8a0d019e030a009c02f007e2b3400988fd200e223459e8343037a226c4248a4913522a1c0614013807e005c454952910da2cfc5a3887500262c6c599801d00922ce459d87f31146005c59d864b167e21d4566873b00062cd44368b412ac255b43ce86d30fd62c0c0f48a9d15460f5c31d8d99151a28cc59b838d1cda17b413a8aaf126a16a471c4049807e005c454952910da2cfc5a3887500265a62023ca4d153a08f2021c017115254a44368b3f168e21d40098b1b11462b3459f81eb068a2d1c43a8017115254a45a095611f1e19143b98a550b1a26d4580403f966600bc0018b35167e005c59d886d05fa22a43b48e31050a2d1ca948a97155e064443a8b030b520ba401f85fb0c2a185c1498773166e10a410d847f1d1a2f9c4cf8cc303e20edc2908a9f071632ac5ee403f805e1da47188017007e2ce44548a9700062cd458182e9002e2cec599802f0ed20a1455785a9167e2d1c43a82fd032222a4a94886d00861dcc59b96a30852086c74688a317ce2a2c51581f116820edc45986812211010e5a388a5050d00fe0018b35002e22a401787691c622a5c5818b3f168e21d41428aaf2a522ccc59d886d05fa180432596a3050608aa017cb3f002e2cec43688a909062d0c0178b47113a2ce43f98049007e2cf40998ee10d961e8c398914b037e06dc0de8a9115262a2c1f58acd1346330c6e389c900862ccc28991491aa20fdc1f78e2f0fca1f8c07d4043967222a459d87f300062cd44369571099e48945818343155e0ba443e8e9924be480459b8fab04aa12bc496403f802e2cfc4548483168600bc5a3889d16722cec3f9804900062cd401f80430c7229da021c017167e22a42418b43005e2d1c44e8b3916761fcc024803f00062cd443682fd1666011c02182392da9011e0238b3a8093000c59a8b3b0b9216cc59980478ee6395c59b403f9152005c59d802f168e22743f98b391686120c59f8003166a00fc3b98b371cae2ccc83784110ec2327c9fb89bb216500fe5818047005e2d1c2418017167621b4021803e808f0d0c1a28eb71599010e44e8b3916862cfc0018b3508222ccc39b889b168207bc065403f80062cd458182e9113a22a459d87f305fa158c02d818312f500be5a188a90906000c59a8b3f002e2cec43688cb10ea529c48485ff1666144c48e8737166e16cc7d6876300262b3458d804316060ba4017855f0bf6228c0c4402f9152529c017803e808731747d685b311963d0c0879176802f21b417e88a900222d1c00285c5167e21d400b804327362d0ca5387810002)))) (q (q (q (ReplayFast.packedGroup 6 0x2d1c43c80590b22228c325810b1eb615d454e94530161042e30088a3053e1dcc070c9c716662d045a18aaf0b520552037d25f155d016606c88a300de226489187092c1a389c5a285c528a6016414f80791671031e516807280f32cf45998b3b168621a439e914880df2264037889f0f9a03642d9875703be228c00f801b00f24054069846103fa0b6c08e808581c21f4a03cc0d90eae3eb42d9801f121202140638ce3114a1d4c6ed803d0816270c03a81f903924bd479c407580f22002039cd2b0d3501be037889f168d01be451807300b203643ab806f1112171444c8b45274a042c574407381b2077c00f8899168a1d5c03788890b8a16540c8889f2a522cdc574801f113e393c5a3877301b2077c4518b0305d201cc54f8b4111a624ac59d4073935e330c09381e10e9a107c74a870280df226406c81df003e06443ab88a3160623c403980110b8a40545a38e4f053e22943578a9f135e01bc21982db0036546495f80e103c204da037c8f1003e01cc0088b471146036480a829f1c9e22943578a9d151a22645a29453251222c41bf837b0bf62a7c66189af167217140ef81910eae2c0c2b0855f207e2cdc29b865b00ea48ec03783e30e4a048cad44075807200dcadb9321083e07842c08127012e55aa037c75700de00ec03a406f81b2405400887571146007c990803d079e07e4ae5806f0056105a039c8a501b2077c00f8b0311322d14a8188f111462ce4039945302022a44661810b15e62bbc92f8aa88217007c58180d903be22645a288a32a062ce4a298101027604f40f08a9119861dcc3ab8b370a6e1ca420f810b0b0104ee451801f16062d14a818b3928a60404548819115d204ec09ec87f166d04ee4d7919f0217042ca628b7082170ba4661810b167104ce59b8cc3026504e654889af003e06445818e4f026f55a40934073967203640ef801f160622645a295030ee61d5c4518433026e031c47e8073168e04e40f08e4f167606445998ae905d22d0459b859d166e180409389ad0eea20ea09cc433246e3d7441a8dac826f226444f89088217042c59b81338a6e497c4ba86cd157d04b6411835f22e504ae10c8b3c825313b44ba40e981d22cd2093c32b2b022cda091c50109ea1b0208ec4d32065046e29b905d0af504665a28115807e2ba2083c5b31c3d007e452889f003d03ee0a383a6803f007c07ac899168901b6b728069968a033439f893f17321ce456c405f826e04ec700401f80d222a45a3806d294e01b4454801f168e4edc0348b3901b20c8c1b088a3107e017c2d98a9701ea192c5a3810710ea2e6407d8ba2820f2ce45a388a9276e514c0588a9d11a64dac07d8b4081632a344f980b081f72ce430088a9168e4edc6f98a8b186a398c59f40f59c1a514c5c68b91171e2b5c068c735020d017ea2988a9168e4edc59c877300be2a7454689f30162051408040b18c0239b4051c85700a217a202fc773268a514c4548b47276e2ce446988d7081a100c1d486012372017c548808b1986028c1a884712a8a309c2ce85a91569028e5a3934511a600fcaa3405f8ee64d14a2988a9168e4edc1918c65251204045458c3511a6017c206406d914622a400f8b47276e01a459c80d900da17fc4849037203a2cec0438ba5174636a45a9408791522d1c9db808701e20222043c8a9168e4edc59c8b3b0c9621d42fa406d803e0364043806d1675021e3ad884680db2d1c59c864b0eb622a400f93b700d20364043834d06a6317c9a2806c810f03643ad8069010e16cc654808980262ba2043c0d90eb60b24034808706a24af48988ae706360e542e1408780d24d145a38b390c9622a400f93b700db004c06c875b05922bdc0518c25097901a600f88a916722d1c06c80b108661d24af988a3276e034487e8087032a08140fd840b01fa1e3c3e187cf00f2003459d87a1280e1804845808b00da1654037837f00d222d2043c0d90e92228c06380732be6021c27c8529060a03f410287c30b56022403740d191522d1c9db8b3912121edc7d68b43056e0422058c8a316722d1c00f80f501a24a2445493b702022a2c058832306c203ec3b98b3b00bf180459b8f2b0a6e017a080ce6d167503ee06c874f0b66021c07d92d50ffe0c143918d3e810f1d3c06c8c5f077e0ef41988087007903ee3a7918701b20b24b5e80190b663eb462f846d09f21c9c10280890202105c01580fa8203036488b8255084e03ee759806e816322a400f80d1251203d459c80d912123bdc0588b33114605f459d91491685034607a801f11522d1c06c835121fa29ec9a58909111a317405896890b2a1dcc451817d01a2022c63283a911b22a745508dc726ca4624a0740d181a22ce200fcb3901f6040459e80d91152405452985c523a62d1c21987491d520b2465488a3003e06541038205066207ec20581150ac217ec0848b42822b40fc08a8079021e1bf208acea72aae0df2087ca6507a60df2084cb41166e3cac574865b10da3a2200fc0d90b8a1d246548433059245f400f942127b619f4136912d0b8e0d0414a94028203005c0808ae901b217141a8810924a244a49588083257d042601583a082032cf407dc0d90b8a2ce45a388a3020203ecabb94a281f7228c06c8b390202005c07d8b1f15d1041e8d5804681f703644518101002e1b7c2e288a9168e294c39f921901f6) (ReplayFast.packedGroup 6 0x41142fd840b0ac6347400688a3003e2c0c8cc8899113e170c5a288a5168e0a7c59c8025220249543228edb0d1200f4928826714a6559c1c981d7153a0df4a3689f30f1e028a012c007081600342d98d1d0ac646646898067114a2264822800b114600dc1e58025180a4c140b78026804b00dc01c88a51a2634742e188990ac6228c00f822502ca05cc01280278c7e109c08e82730e020c5c1be4025a4a249a444192ac800f003400f80551a26001c40d80f7001202dc01c8173088e4a8a004c5b329c9001e02a8d130b66003400f80072daa049457180b6800f015401281cd291609a44528d13113e001c2d9800d003e587c1079141007600dc1be84470542162c37e86890eb60022012c02700aa229459c8899168a003400f889f26e62d1c2d988a3160600b495f8413020e0474380855f00b61bec0d781c90bf61d2c3ad829f16860164174886d004a1e4c56e8b91068a192c1858c61295d0096091921b172200945c74059a472016202fc00d0229009e02a88a5167222645a2800d003e227c68980070b66228c0138d1d024a2b8c05b961f259601fc2b085c70bf616ec3a5901306fa06a402f878f0dfa1d6c5a195170311017e006801f26e62d1c451803f00b3551c0918af280ab001c2d9800d1146007c02a949b2456023c2b1856100b2009c31581470c62227c2dd803b04e60f3c1be405980aa526c083802d11b60154a4d88a50b66003444c8b451656015e00b8ae880ab16cc0068c050b1e13f46898446800f16cc006800700aa015c0478e8a800f017c452816b000e05bc602400d803e036402c810b01321e3c05380bd08661d241f886fd0826102c53280bf0b6604041be800d2c6e2edc9ae8560801b029c02c810b01321e3c05e80d90e921bf4532801f08660fc420580bf02020df444c8fad114a003407d41019ede0f2cae140fb8b6605ac02a8c0516561a942b040bf833a06545118208817b026445180bc814f228c04c80a7017b514c07a40a781321e3c085805901b210cc3a483f10dfa104c205823f053a07641cb819d01f6380204cc8a3003e2c0c04c88a51672029c14f8899113e2d145a3934b10f2048c59d40a7913e033402c80d9017a10cc00e87490132042c00f80bf0b663dbc3648d3f1b62029c0cd868902d205bc686810f180102fe06c80bd0e920164085801f0212113c2058b39019a2d1444f8433003a02640ca8a2303c20b0c10491cb033a300441a8f51088a00e480980bf0202343409a813f06f904065a393a52a0604e408040bd8132227c3a5801f1606227c5a38879017a1c0a084d14d228d02f609b810b017a03349c98b45021222bc548874f0132042c9c9805901b2228c00f8b0306be2ba459e8c5f05d204cc59d41379146042c05e80cd27262d1408488af1522290c3a7809900b2036400f8b030b9a38c45a3887916822cf459d8acd15d2192c50c8e3d05d21f5c8e28741166e409c5994109813202f40668d30817b22644528b39017a02645a2810b27260424451801f16062cdc080887f0a6e2a4457482e9064225d205ec10911460a7c04c8059017a2ce444e88970a0e33cc59d8137148229b409dcd1b168504de05e8b39113a026445188970a0e042c9c98b4502120a7c02c80d9121204dc7d68a6d2c5a2a345a191170bf61f7205ec89f017904de59d8cf31a364d9457d8635173902f63e6801f16062d1c43c810911460a7c04c810b00b233cc59d864b11a602f45a141098132227c9f64099914a2ce400f8b0300222d1c43c88a301b2405414f8899005217140858059026e10cc3a48ea914a60d0c1af800916860654357810903c22a7c2fd860b0c1a268c4d7856100b62cdc29b8ae905d221b48cf830b12ea2b345a080990db23d9a09bc0d901f204dc39788a5003e2c0c0088b4710f2228c06c9015053e2264014868f0216150452986af15d22d0459e84c1153904de452801f160600445a388791146036480a829f0b8a042c02c888911e21abc5a18a9f14862ba4093cacd2caa2d02085c0d9114622645a2810b026e049c38141378f1e514c3a4818c824f176400f8b03021600445a3887900b203642c88ca31132405452988a3053e17145a282fd06c204ec7ad8a9f153a26bc54689f30282028c2fd860b0c1a051409b813d0e923aa4822818d1eba366c0f086ff024e104c42c87d3116209e41c7413d9146226406c810b202a294c0088b47003e2c0c43c813b1eb62a846e38b45053e2a744f980a30c1a182c54682fd00b20d845a08b3d027a35020a2c8a311320364085901514a600445a3801f160621e47ad8a9d151a2a7c6618b4500b216440a4814501a60dfc59b8aaf166622c42d08ca68293036408590150b8a004400f80590b22228c822874914e257740fa8d348147028c90d4145803e042c00880d9202a034c3468c71114654442e2814502de44042b0414581b2042c2e28059003e0df4161855f0e4e1cb4a4694048283228c44c80d9021640545298011168e007c581887902763d6c5508dc7153a2a3402c829f0b8a2d1417e83610d6e4f8c0cb88b10c16183409ecacd16865964ae3413b821600445a380d90e0a191432d9097166e04de06c810b202a171400f80590b22301495180d3279208943a492bf02da06341c9818a8247192c0588f1a82172cec38180d91132227c5a2801f2a520dd44848ef71606)) (q (ReplayFast.packedGroup 6 0x1c58d8011168e00a43d1832d10d2171403288d529762a7c55085fb1486371c2af882b07d608743754065805221a40038b1b00222d1c14f87e711422ce48e38537217616bc54f82f70da225d2030c029115200445a3806500c20d0c04c406180ca00a44548011168e018404cca7b294d018604c8007163600445a3835106b62c0c5a180a3166e2b3455780c913562d044d78a9f1ace0182051c099223e019401488a900222d1c26b94a68133019401488a90022001c04980f90d4d024e01488a90022005c90c40658b8a00a435b843300ad017e02f8029115200445a385b9000e2c6c069804100ca4f2495f802b1b3e019c704964316061d2409282f10526151c44184e680cf16e49e492bf03ae45f41a88ca91d524d4c8fd84a50eb209ac0d686c1040242d2032c007163600445a392910051017e01485b9202a241c00b80591606320c5744059920e31742e8872f003e0ad49329015000e2c6c0148011168e16e419182f1075e315402c8a8d0bf618b402f80f703ee107c59f800716360bc459e8aaf159a1b2c0f58c6b02c1017e454939329ed0036066887d0646001c58d874b001a0d0c6518c5f01ee1d6ca09400d8e9616cc0668b45000e2c6c5a383af05e20c8c62a80a1001a0c8c14985fb155e20740038b1b075e0bc459d8b33159a16a439d81eb02c2003c5f789b113661fdc3fa891f146608bc1188e391079007e2e295768013226c0048b37003e0b8c56640598b66158488b80dd0525007e00f803d968a0a7c008889d16722d045a1803f159a1e4c574917500f1007e2d98e310ed22b32004c89b001219140f58213002221f459b85b3112630149518b450116107c00f829f203a1c645278a6f168654cc59d401f83d6084c43e800716360bc447e9007129e383467888328013226c908801116762cdc00f85230011007e1098323007e2abc006c0f715d100260f5889d167221f40038b1b01820d240068b33001e2d0400f85b303d6084c44e8b39000e2c6c004829f0fb21fb480389351272265c59e903d10d2260c0328a411f5606cc4244009802222a444e83230526109c0f58213167221f40038b1b05e24df452a8923136a08c4117832b0f720b440d7808b0752301400481251c36002c12a820d04ee134c16782bf100a016200fc00716360bc415287ef0756386c0f981c0801b0bc40bd8093075a040c19589af1275001e01e8067003e017c003800d11462cdc5a08b3f007e2cec5a280cd1686339c5288aa1112637d45a3403d80ce007c581805f05d20bf400680072662228c01e8053114a127459c877316822cfc01f8b3b166a03a48508b4529d629340669225272d00f602f800d007a00fc5a2403d807a17242e68067000e003445180cd112e023e59c8055966e1dcc5a08b3f16862abc599853722d100f6033801f1606017c17482fd001a001c99888a3007a2d14066889716722cdc3b98b41167e2cec5a185370da6023c1ae8aaf0b3e025c8b4811b1666015477a408f9146225c59c8007166e14dc0068b3f1682019c3b9801f1606017c17482fd111a3adc47888fb1dea1ec201ec03d00bd019e02f800d002e00a202fc00d003e017c0088029168e22a40018ae9166a023c033837301ca0d6c7358767294d023e02f802900062cd42e28ae9115200445a3800d122219aca534067955e017c0148003166a1714574800d167e001c59b806700222d1c00f933111462c0c56681eb114a2ce429b865b0cce55b459987350d6e2cf2033c05f00222d1c01488f311e2000c006801f000e4cc44518b0316862cdc5a08b3f15d22cd487086d312223b145998acd155e5804432866680bf003400f800726622c0c02f80cd168a000c03388f1166e2cfc574874b166a388c44e929f01ee2b347db89411665019e003805f019a2d143b98003001a228c00f8b03166e2cfc5748b3500ce22741108b4717722cccab18aaf153e330c23f40679676003459f88a31682001c59b805f019a2d143b9836116721fcc29b8067166649fc2ce8dab141a2a344f980b10bd617a43cf811f00a20a8a033c0cd168a000c59a8b3b001a2cfc4518b41003e001c998929f0ece17245a387eb02463394a29405f800e0034451801f00be2d0c3b98b41167e2ba459d8899168a000c3c98b352a2658341108ce700ce2ce2041c5c90139019e0588a4c80ab074c83740398106170a003c007167a023c03388a3000e01540668b4528a6227c5a38039001a383404c8b4101a22b3204cc00d167d023e02a807f819a01f2033c055019a2d140018039000e003403f808f16ca2b445b1873500cd023e03f88f1000e3eb43978067167901fe44f8b47001a228c9fe406780aa03345a28003166a01540668b4510d2227c5a388f11146001ca29881d00720034706801f16060d8462e8c7706862d0459f803f159a2ccc5748f8f03d636245268a55155e290449b8923001e1ba451e8783046206cc15382dd131a098a02fc89914a5015607a889f00a90166a29807880ab001c006959c80730154574800701b20b8c006803900b2228c0868b39168a0a7ca2985b318e601e202cc05501b216cc6708ae880ab03641718b45007b003401f403985c62d142d980112aee034c22680170cc500b60298b350a623fba013c24300f900961898da127c9001e44c8b45000a001c44c837300be2d12003c5b3000e) (ReplayFast.packedGroup 6 0x13c450874908660a7c44b8d53168a242454f87b7135e2c0c6518b43166626ac5a08f73154d0216003809100822ce404280951606028c04c8433112a294c5a1841d1665028e00880770143226c3a5406f998601ba04cc095010a001c59c80910082121c2b48011113622545a3874b168a242430096891dee17dc0c24095810a2ce40038091008200441a890fd14f6226c44a8b470e962d144849173167a21a45578b430bc22cca042cb390a6e001c0488041090e0214429887710fe2d1c581835121fa025475491731126165447888df11c62d147a88c650c0253c420f808b24c1025687e829f06a229ec0088893168a4ebc03c40918152077c2c840858082275459c8091010a5af41a890fd14f62cf414f804100222b345a08b4316661e4403c8fa10131021600380910082121c59e8b0316722c6c04a8ef711e201dc14f8aaf24be28345a08b43126e021204ac0070082121c59e8b03167214dc58d8095019a292c5a08aaf0d9a35ba04acb03167214dc0208487053e0252048cb390a6e0104243804f08660a7c0488b03012b0254a8440999e962d1204acb390082121c6618a2f153e2d0c53a8b4711262d14529860100e50246027829f0e1210cc3a48041090e1edc478809118ca022c72f8b4711262d14049c60101c1024647880070752238c5a3938d0042107cadb40858a6e1b3489a80511add01de0668375168901c694f823b0019019e3a7811280cb29fc573913080c3306c443824e80bf0044171817680b3033c54e404785921734008800709420204547801d2496498c1dd402b913a2ce40088b3b159a2cfc5998ae9166e004c93f8b451422033447d89e116863cfc75d8aae80532ba40099210803f1d2c4498a52801f00345a18351003a004468b8b3f001a40745668b33155e144c2d4800f003e227459c8893168a01f462e889b11c20a7c5a080ff25461b4c429841f0961007e5998b3f001a00445a3801718be31743b682cd1211005e43a8b3500622ce432585fd19f9003659f8017019a2d1400285b3200e1d6c62f8011007e2ba41a8800c802f03345a28003166a2cfc066801d0022007c29382fd002e33c45a2802b18ba23f45a38029145a2a740238b4111422ce459e8b3b10d22d1c0ac8875000e2c6c300864b159a2ccc55788d70b521df430180491e8e290c7474029968e33c40038b1b168a00445208a8d00522cf459986cb167635149d4865507ad00a65468b4710ea0074008852719e2001c58d8b450052228459c8b3d10d2356402086010c9630cc55788d7159a2ccc2d48a9f1546293c519938f1c724422020c011167500360068b028057007c2b4801106a22c0c004800c8053514c59e8e0d2355007e57480cd00262d1200bc0cd168a15a400888f10e962cfc62e800916060d440444011800e2c6c00880291152000c01588f114a62cd480a82b5003e1a642e28017167e2cf45668b33111a2ba4365834306b60d4458187c105e21ee4b0089b1052629443169245083e07da015c02900062cd40038b1b00222d1c2e2802b202a241c00f8889111a0d0c0208b1f06b62c0c3e0937300b2015c4d78a9f1d9e1914025897080af001c58d8b0305e240ec4f68fdd166d01060158029202a015a015c5c5000e2c6c0148011168e00ac020805f00c21e04b0f8b030f82481c0c88b3718aa028457440618056010402f85c5000e00445a380932d7a3ab43ab8b030f82481c1a18879166e034c21d8c8f0fae01da02fc5c5005222a400891232c1a19ac069870a808300a44548011168e171401580410cd6448ca534041805617140088b470052001c58d804101265af475681df16061f04903834300be22842354041805617140088b470052001c58d87812c3e2c0c3e092070322010402fcb3921762a7c54e89af014227e455440418b8a1e04581961f0ec600a44548011168e15b484984130036228414f8bef03c2021416d402b80ca1b7c03085c5000e00a44548011168e2ccc5a18acd00822ce4033885310da2ba41b98aaf00e22cdc0158ca300bd01c642b80071636196c0ba85a100e101065668b4300ca01842e28011168e00a40038b1b106e010459b8f2b24d62ba41b993c919522abc7048b0301922d02020c5c50ada104c3109045217e001c0208669114213ba033c061166601942e28007005222a40088b470bb2024459b804100562c0c651887900bf017c453402b8b8a00a44548011000e45f40158ae900261d249ed912d114e210c6e6402b8082171401488a90022001c9e492bf0056367c03388a681232b3436f8007163615a432d853723a20dcc55785a104de01c64df8f6d19522c0a032c06100222d1c01480071636034c679809916862cdc5998acd167a3cac8b688690f46474419682d7155e003c2d080a30cb614dc4df8b0306a201947f883a914fe319402d808b00e101962d08007163600a40088b470a6e008c32d88690042471c2108091012a16bc5df8065204a0bdc13e40a380522cf43d188691666000c3478b390ada0fac4508b41053e3afc52183e681332d0c03085c50686223c3b68cf301a600740038b1b005200445a38b3716662b3459e8f2b10d21e8c8e882d719462abc7f885a114fe50240b383d101320ea4632808b278e48f40b980a3167214dc8668023141a2a341b188b120fe182c9cc40a38c4215b47b485f88133))) (q (q (ReplayFast.packedGroup 6 0x355c54f8aa3140628cc03985ee8087010c44a807c808702f40108049008658340538d13112a03160208011168a1dcc02b889d16724a7c3008a53166e14dc0378a1d152217a4028836280df2c0c037804080af00443b9874b00ad029e024960d0086008468980bd014e01c445080c3800e1f04008874b168e2c6c58182f11946010459c864b167e3b4c33d8acc817b012400883511136225423840a78022226c44a88a10e96029c5a24049912a012205dcb330fc2030c6ab40a180221dca024c0110142226c02440a99cae2d0a024c0bb015200845a380492a1a388ca5340bb8152001c58d8021002216cc62e8c8306860d6444d800d168e1d2c33640a98086008400888f11136242403b80a900be0032054cb3711e2226c5a38021268a00443b989090086006c024829b00ee38942ca80a9153e293c6618769016f006c0208b3f155e2ccc59e847f08521ccc581963d03b902a601080071da6235c59f8b3716662cf41d484290e6631941ee808b03c221442bf4049968a00443b98021268a2d1c02182fd00822cfc02b88a1167218045668b37155e2ccc39d859f24fe2c2c6618048814b010459c8021167e025654f8cc301032cdc93f8b3280af2d1c00387c11946015a03bcb47000e0084008834306b20d4400687c10ee6015e98480568087226c021404f810217341ad8e6b0022128400384810d2a0c749318566808f23ec03e4043808e0dcc03e804706e62cd40208021168e00443a580471bd622840668b4300862ce43258d57154628cc2fe9472808f001c5a380110e96008402080470d862ce4325804f1da62a7c661889500ed024629c85fd1afa3ec43658b508107581c1ab844880ef01045a380210d862ce4325922506b600445a28e25000617042e680d6809f00843618b39244a00440038241048e127403f80111ed6014c9a28041168e192c3a58b431aae03b454f8cc3298653ec2fe86331f61011e0278895168a011c002404f86b622545a28003009e3b0c07b8b34809f00840088909254d0086010804f019a225414f404f809e00840668041002201dc3a493711c2a225c59c8083287e224c5a3874b0c96021442e8b4310f22c0c3db88bf1176492c1f8805b07d6024451780e900e50246a1f8053080902160208b390c9650fc4698aa314662cd42fe8f8881071d2400388950b663eb444988bb0c4d01de01080cd1686013c0108041000e2c6c03b805301064dc46c495e503861cbc47888fb16062d1c5e48a9d15422a8c4f98dc71466346c04288a116722cd42fe864b0a6235f401a8b231f9a2d440828bc30f49021644b8e7d1dba2ce42fe80ba810701dc0278021019a004470a8083010a02360778b32810b0084041804f019a385403b80112d1223c4ad54083912a008203bc021112a001c010807711e2013c17180cd01223854679804100f629bc4ef8acd166622f4289911707d632bc557407b99e6346ca0a8b3c80ef013c01082e3019a001c0488e1519e616cc454804100222c6c44b889519062ce4581808d112617ec5a3874b0c962f245508aa31b8e28cc68d807316821e4476e85a9157500860108b3700ee00440428757003a02541a88d17010601ec89085b318ba162c471866e810701dc04180850eae1d24008809514960d445298b450006010407889091906317427f8b691142029204ac0850e92020c5298b45002202545a380a70152292c1b185fb23ae1d2488b88a12c5902a60038b1b151630d472888a1053d029e5a3800700822ce459e86010c9621a40c24095913a02143ab8b390e92020c03b8b4527c6028a042cb45000602141ac8c5f166902160418077168a021444e8b39012a028e44d80999686010414f80fe812b01dc5998083138e2d0c5298b4500822154028889b053e2d043c99538810b2d14001801112123eb459a408380ee2d14008823b0e960dd203bd5e5009e400470a88f100ed013e59b8021809e01f400888ff0ad2013c0088021019a02543a490810146175c345839d1126021432e8082812b03345a1804f166a013c04c87550ad200440109337000e025459c849d00a6010424385fd167a029c88f8019111623ec5a3847709e2057a053c095167215a4027801100424cdc24e80531e9601042fe8755090e15a4008887709e2031473a85768147223c32c8084813315a4027801100424cdc04a8b3900a601042438b350bfa01cc5178a0317ee4c32010c01111fe15a40108823019a2d0caf280951672013c0208b3d16663dec59a4021809e00442b495e51ed603345a1835b012a2ce40208487000e2c6c47888fb168e02643e08ecf0042471c54f8aa3083e022c5018a33014605e405388952b6e13dc478804f002215a4af28f6b012a2ce447d8b47000e02643e08021083e1274029835b117e0c6418d96cf00b6542c1f483eb0791029e3ab92ae81471a8434e85fd2085026647d80cd112a2d1c478804f002215a4af28f6b06b6001c04a8b39053e044472f8a9f0116330c60d8c6525563a54103938d079a007420f95c12a3a22043924095809e225c03e4085968e00443a58041000e2c6c1a1835b06a22c0cac084d0809f0044042889d0e9601dc0278085113a2d1c43b85691142004444e874b168e01040868897275e0a7c4848d531dee2a846798dc70275013e042889d168e21dc00380910ad201040088b1b0e12) (ReplayFast.packedGroup 6 0xb2444d8893001e0a7c44e8b39008200445a28a530ee6024a007c00f0e9e009447e807f253e3eb4021800f0e9e009447e807f1f5a5a3c0668b4500062cd4007802511fa1d3c94f8fad006e010e7498066806f03345a2800f0e9e009447e8fad229a4a7c44d8041113a2ce4300800d000e53d45818109240e540c1478b3d28a622dc0998a90804b03345a2800716360034008874b004a00dca71403d8bf6192c2f44037819a2d140018b35001a2ba4006800f004a2d1c43c8b031e5600dc1548b3c806f1d3c7d680cd000e113c27c8101081600dc05a8c051c964d3c03a80fd0f6a229a012c0cd168a000c59a800f2d7a00443a58b47000e03345a2800d004a540c1434025801a00440038b1b0ee62ba402c8ece804300345a292a10111005e0068ae8801f03345a28115001b00341ad8017019a3b0c5a2800f0009005e006835b0042005c4c880250d76013a012c00d0042005c912835b13224a9c47880431c1a010400880071636014c0188b39166a000c2988b4511f62d1c3258b2316060904036947f03c22a7c60d8cc30116408c59b40178042003c0188b39001a2d0c00b937119aa2cd44788003168a23ec06d8b46802f003c03e8b330e5e003c5a18025004200c459c800d00822cfc59a80170f922d1cb408b36804b010c14f800d004200444788b35167e2d046c48b370ee6017200dc053053e2d149d7800322922d22007c00d002212842e6801d0106125a006c04300420094006821306b2003c00d804500720124171803c80930034021801b008a0434010802500820044a1f8b39167e2ccc59a84ed01d22d0459e8b430f2228d201cc05f0091006e007800d019a09fc03e400f801a009400d80430042003c01c8b47268a028483c8a9f1986293c0258ce10ed2165414d80b7166d012e0078043004200e49a28b47014241e454f8a4f004a4e5a022c00d06b2009400d8763257a087a01cc00d004a010c0108011113a2ce4aa78054806b16a45a5400f801a00940218021002223c43a58e23113a023a006c021167e004402080210086009401a8b45001e0034022800716362c0c9988039113a2ce430080050ee600247db806f01e6287450685e900a24772022c021004a003c0068035168a010401c889d1672180400283510136019403081a727c635341bf8215141a020459f40398042009400782fd007214b467840398042010c0128035168a003c0068b4700221d2c03b8057268a001c3b99079153a2a7c5278b41008a2cfc3f580a5025e068c8c481e12136306c1ee8ff5007214ec86e938d24965acc93193bd095617e2022c72f0eb646249b7400f806a2d140018043004200440038b1b166a003c48480450b66317464183430a1901160228011006a003c4848021000e2d14021802500ae0d4404387b71d0e012a007c021167e00d45a2889d167200840018025166a018c02080250042010c008800f00a901a62cf8ab080c72d14020889d167218045298b030012121c0548b32806b224c0038b1b006a328c0218021019a143201ac021167e225c59c806311f623c401a80250042033480e82cd0171018e01a83510086225c59c8025004203340088c5d00a900d602180cd053e225c01280210022224c59f8b470e9621d40424025806a1d84031802506a21edc53b807d019a1312031c0350ec20d64b0688410cba0754462807c804b00d401280cd1a2601f2012c045003200d43af8043004a018c449809c804b2c0c0208b4514a601a444e8b3916862b340128b4080d300442ff809c808b008459f403580422cfc01080431c1a01040088007163601c459c80450a82000c2fe853100a62d14066829f014e0d4405e91bd013e01a463d819301be46841ee83a902e2224c1e68b47054a192c43a8d5704fa2a7417c8e3f13e600d42f4810307b613845e040bd86a2000c5a280cd0a82014c59c80410042004489b878711e223ec7789345168e355c54f8aa3146603545a140a7808601c459c804500062d14066829f0a82014c29880211c1a00440038b1b16060bc443e8975153e029c1ac88410f0e23c447d8117168d029e0388b39008a14c42a0805300862c0c010800716360bc40018b45019a0a7c03480a680e3010c0108011000e2c6c44e812f112e2d1c3a5960d08e20d0c1a88b030f820bc45a087eb23e62fba022c021008638340208011000e17640228071166a17246418ca911e21cbc3b380b911f62d149d7860102ae22d45488a43167a21a437486e7035e0fac6a693bd1bb502e6021829f06a217640108e0d008200440038b470c9621d46ab8a9f149e1c4c38881e1083e306c1ee938d02e21a2495180b900c901c6b068b34808b176402180210022001c02283592c1a31cc3c38ab30b2a127478086b0808b2b342ec8021008a014c038929f018501c60288b030042010c706829f00e202f46bf87391b8901c60218a4d126e2d045a18e131679011658181eb10fa001c58d82f10086008403887c1167a2cd45a0929f0e7e0a7c5a1918d014e1e44526853d0a7e26e449b913517fa01142f38365297101c6651800716362c0c17885d9008600843dc89b114a202f403e80c5018601c409840bd9c1a22a4066829f00d235fa053c87d167a13ec5664073967e2ccc0a18b3c809300c459c801101d201040188b39168e192c008874b287e014c59a8fb110ea)) (q (ReplayFast.packedGroup 6 0x2c0c0068ae9159a0d140048b3f001e2d0c2d98007240e23ec32c8c5d185a226c5428f6d06be049c0de800b1492016c6264001802e2c0c0068ae9159a0d140048b3f000e2c6c2d99207001e01040088b470e961f0443c926b000231545a2885700a23bd454289f3185a008426a81e7007a2ce2004c0191666003c5a1800d15d215a400b8b030022001c58d870510fa1cdc0048013168e1d2c5a28f551f760b8c5508d1f159a07ac5184021801e004444e8992801716cc00c8017008200442b081070ac617ec20b800b08823bb495180ab0be64e5401d868901d6484200cc7cd002e2c0c0108acd001a2ba40078b43003216f459f802f0e722d1421b8b3d127a12e200cc019004b011459a4021801e006446586ed001a2d14090802f15d1006600b8b03001a00440038b1b168e1d2c43c80211a3e00643b08ef48033001c58d8011001a005c5818b4710f21d2c0108d1f0032003c7d6890904323bd2010c019001e00443b583688033008400c812b00f9008600b800d0022001c58d8b03168e21e43a580531a3e4cb40c887c1240e15ca00cc00f000e00345a18053002e2c0c5a388790f82481c02080311672192c59f8b350fc21b2c298827c802f003400880071636005c00c854100a6009401580210b7a55c40149573168d00a60228018804300ac00c80410a8200940188b390bfa005c006801100662cfc58e802101ce00a45a34033802e00ac00c80410a8200940188b390bfa000c5a2800f048600d42e08b431f4a00cc3228b471f6221d43f08cfd07b22d4201ac01900062d1400b824306a600940078893007100ae01a8018804b00640018b45002223fc00b81c32d7a00643e68003168a003c44b8b39168600760078003168a225414f800d15d201042fe8531001a3a5c2a0943f00a6003c008800716360bac557890116662b344e3806b126653645028513044e06e4324864d1b8e2784417838307e9006659a80170032007489080b32546301402688ef0886110405a9403259244b442788832551007600e8b3e8033008400e8b3f0022005c2d9800f001a01040038b1b2d7a070c74b8019168a24246168ae9167a444c5664019802e003c0e196bd0032135c008874b0b6600340208897112a0a7c0128749185a3dbcadb841f117a22ec2b086fd00b606bc5748041168e2ce4325800d1d2e00443a5800f000e2c6c1758aaf1666271c7c385a926022694550830b10a6234a012cae900f629bc5218126803b003c5a1802b003a009439b8b35002e003444e8b39001e01042d982e30f022d14237825327264522019c353015a17047d292ef111900ae00e8353002e017c59a401d802e0034012844d0e0a003c0208011000e407400e802b168e1d2c66985b30bda5b541f580210a262ba45578013159a16a47e88b45112a276c44b8b41186a18f2015c025089a1c140068028804b0094007870510ea2d1c0068ae9005e4842012cb35004a4a845994025801a0094382802b2726001c5a294f5001e294c00b85b3008200449c5889d167218046198a91149e2ccc2658c1f006e2cf462886cb0e62452c1f58d1d0ac6092c019841f2c7d00de00b8011059217b423c8cec8057003c52980170b660034008800716361e0411c801905a600a41728d1e804b005c01284371665009600b82e311260034008800716361d2c01b4021801e2d0a00bc021166a009459f8b37004200940188b390082005c0078b430f9201240128b33219e48940154017801e01245a1835500420094018849d000e2c6c00b82eb00a623c45298b3f166e4c6444590cf0e5e2ccc214889523de2d02025c011001e007a024c021004a005c59a8003168a001c58d8031093a2ce402085fd166e0bac59f889510f62abc5a086d3197100960108b350042014c01a80452d7a0092022c003242100d60018b45002223fa012c00f001a001c4044021801a2ba402280252d7a4a84007800d008200440038b1b05d600844788a531666581c44b9037167200d459e8b3726321dcc77a86cb085214dc7014021801e2d0c02280252d7a4a84007804100220084b038049168e4d14484889716723bcc04a8d568093009401096072d7a003c47d802f168900860038b1b008a009495080410042227459c8049206e2cdc599853710f649fc4ce8b3d0d9616b2010c045004a5af495080212d222d1c9a2800f0082192c05d4049808200d400880071636227459c88fb168a1dcc30080cf018d011601296bd167d00fe0ef8b3e805723c40078b43001a0104008800716362cfc5748b3726321dcc01f8b4511f62d1c68f87e10196038c77a4025804a003c006800716362cdc5748acd16864c64175803f168a011444e8b39005614dc68984c31679011698c800f16862cfc0208487001a00440038b1b168e1d2c0218d1f0fc2344c0658b32804b0034012804500921d24164819503f60fac59b8041006a001c58d8b4700221d2c007800d10ee347c5748aaf16662b344e38b4310da144c7e88b4513b6225444b8c3516821e9c59c4049804a010a022c0250866010e59b800716362d1c008874b001a21dc01bcef51a3d0096007800d000e2c6c0128a791dee10cc74b88f111f62d145a18b3d15362ba2012c0250e92226c3978893008500d601b80351569010e007829f000e2c6c0068011168a2d0c52993af08a900de2ce8068804b) (q (ReplayFast.packedGroup 5 0x2c59a955b11e2155c5a3889d167223ec8558b45019e2832005c09710fe281c498806b0c1e0e041c180151ccd0016008800f003e000459b8009155e005c5818097001a00443b98ae9000e2c6c2ab8005168d00260008b37001e2d0c0068ae90006005c58180410022001c58d8009168e1d2c66d8a9d019e2d149128b330b3a002c59a8897007e370c59c400b802e2c0c0208001166e001c58d801100121d2c5a38cdb154628cc0078b43000600345748a9d244a2ccc28987730b3a1a8483289b9153e330c3e080c1240e14bc87f843d00463c4c4b7838104ae0dc2004c00306ba00145998e7b099e011a002c89d112601040008b370b3a003c5a1851300221dcc0068ae9000e2c6c5a28a530fe6419a001c001000a010c0038b1b000a2d1c00180170002393c3e080110e962c0c007800d00822ba459b8acd19b60d1454f839b135e1d248ed81e1142900160028001002e003c00680410022227459c8b430012002c2198749025a065447888fb03f62d1420587730c0202fc3c780b1145a2ccc6588b368017001c58d800f001a005c5a18b0300822ba45668b3d068a444c9084009967e003438288930231001602980250007000400b800d0022001c58d874b0801000600180090002009a001c00100061c140188b39001a005c581800f000a2d1444a802d1685002600187050032005c007800d0012004c47d800b109a1db41af85c10cb1002e00980090016001c00080030e0a00c459c8019001a005c9038b0300820044a1f8b3509da03a40394013800201f2005c8fb14510026003800100061c140188b39002e2c0c43e805300320034903800f008200445a3874b0c962d0c7698a9f154628cc048812880072cfc00080530032003c0068009000617045a1804b0026227459c800b0e923aa432c901f168a201c04c4013802e2c0c0068011000e2c6c5a388791a3d002e0048019001e33cc44d889d1672000400c800f0082224c00d40038012000400c800d002e003c008835f000623c43a5889b22e60232001c009000200640078b351686000c5a28897003a2ce2004c00100a600640068007002e2c0c0208b1b0eae00240058b45048658cca1f8191167a2cd45748b33155e0fe4035801313fe267c8d38551236a438c3078f7907021062009c01716062d1c43c80110e96001c58d8c35179a394462780ae801700040024009804a000600c800d000e005c903800f008200442d98ae91686002459f800105c61d5cb198b4514a60da40c894f5113a2ce444d87f3053e2d044bd87450f26016c0d780792d262caa000c00f001a2ba400c8001113a2ce40058b4510da028a005c001002e) (ReplayFast.packedGroup 1 0xe2c6c0088041001a005c58180010006084c5748b370ee621fc0048191155e025c2cf80051666))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1822003 : (runProg 6 (evenMask 217) (s1822003,get4 s1822003 0) p1822003).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1469 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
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
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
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
  intro h32 h60 h96 h122 h123 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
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
  have u2 := (R (R Z3913 u32 32) u96 96)
  have u66 := (R (R Z3914 u32 32) u96 96)
  have u3 := (R (R Z3953 u32 32) u96 96)
  have u67 := (R (R Z3954 u32 32) u96 96)
  have u8 := (R (R Z3989 u32 32) u96 96)
  have u72 := (R (R Z3990 u32 32) u96 96)
  have u124 := (R (R (R Z4099 u32 32) u60 60) u96 96)
  have good : Claims4 f s1822003 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z2839,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z935,Z3708,Z935,Z935⟩,(R Z1718 u2 2),Z2332⟩,⟨⟨Z463,(R u124 Z3095 124),Z463,Z463⟩,⟨(R u6 Z1069 6),Z3841,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1841,Z2427⟩,⟨⟨Z590,(R u124 Z3301 124),Z590,Z590⟩,⟨Z1275,Z4063,Z1275,Z1275⟩,(R u71 Z2004 71),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R (R Z763 u8 8) u32 32),Z3508,(R (R Z763 u8 8) u32 32),(R (R Z763 u8 8) u32 32)⟩,⟨Z1486,Z4133,Z1486,Z1486⟩,Z2196,(R Z2721 u61 61)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2862,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z964,Z3746,Z964,Z964⟩,Z1748,Z2356⟩,⟨⟨(R Z500 u3 3),(R u125 (R u121 Z3148 121) 125),(R Z500 u3 3),(R Z500 u3 3)⟩,⟨(R u70 Z1103 70),Z3884,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1883,Z2460⟩,⟨⟨(R u6 Z638 6),Z3337,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R Z1321 u122 122),Z4080,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z2048,Z2630⟩,⟨⟨(R u1 Z808 1),Z3564,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨(R Z1529 u96 96),Z4152,(R Z1529 u96 96),(R Z1529 u96 96)⟩,Z2232,Z2762⟩⟩,⟨⟨⟨(R u1 Z370 1),Z2896,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z987,Z3776,Z987,Z987⟩,Z1786,Z2380⟩,⟨⟨Z527,(R u125 Z3193 125),Z527,Z527⟩,⟨(R u71 Z1146 71),Z4028,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u6 Z1925 6),Z2483⟩,⟨⟨(R u70 Z674 70),Z3408,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R (R Z1374 u89 89) u123 123),(R (R Z4097 u32 32) u96 96),(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,Z2117,Z2663⟩,⟨⟨(R Z866 u2 2),Z3598,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1573,(R u124 Z2259 124),Z2791⟩⟩,⟨⟨⟨Z427,(R u57 Z2926 57),Z427,Z427⟩,⟨Z1022,Z3816,Z1022,Z1022⟩,Z1821,Z2398⟩,⟨⟨Z559,(R u125 Z3240 125),Z559,Z559⟩,⟨(R (R Z1210 u72 72) u96 96),Z4046,(R (R Z1210 u72 72) u96 96),(R (R Z1210 u72 72) u96 96)⟩,(R u7 Z1971 7),Z2547⟩,⟨⟨Z709,Z3443,Z709,Z709⟩,⟨Z1428,Z4115,Z1428,Z1428⟩,(R (R Z2166 u105 105) u122 122),(R u124 Z2687 124)⟩,⟨⟨Z898,Z3656,Z898,Z898⟩,(R u1 Z1659 1),Z2281,Z2811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2844,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z945 u67 67),Z3715,(R Z945 u67 67),(R Z945 u67 67)⟩,Z1725,Z2336⟩,⟨⟨(R Z472 u66 66),(R u124 (R (R Z3099 u122 122) u123 123) 124),(R Z472 u66 66),(R Z472 u66 66)⟩,⟨(R u6 Z1076 6),Z3868,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1850,Z2432⟩,⟨⟨(R Z602 u5 5),(R Z3314 u96 96),(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1292,Z4067,Z1292,Z1292⟩,Z2017,Z2606⟩,⟨⟨Z778,Z3515,Z778,Z778⟩,⟨Z1491,Z4138,Z1491,Z1491⟩,Z2214,(R u125 Z2728 125)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2880,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z972,Z3757,Z972,Z972⟩,Z1754,Z2361⟩,⟨⟨Z506,Z3158,Z506,Z506⟩,⟨(R u7 Z1116 7),Z4016,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R Z1900 u69 69),Z2466⟩,⟨⟨(R u6 Z647 6),Z3372,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1345,Z4084,Z1345,Z1345⟩,(R Z2060 u72 72),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u65 Z824 65),Z3570,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1534,Z4157,Z1534,Z1534⟩,Z2241,Z2767⟩⟩,⟨⟨⟨(R u1 Z379 1),Z2907,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z994,Z3783,Z994,Z994⟩,(R Z1796 u67 67),Z2384⟩,⟨⟨Z533,(R Z3210 u122 122),Z533,Z533⟩,⟨(R u71 Z1153 71),Z4033,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u70 Z1944 70),Z2487⟩,⟨⟨Z682,Z3415,Z682,Z682⟩,⟨Z1383,Z4102,Z1383,Z1383⟩,Z2126,(R u124 Z2675 124)⟩,⟨⟨Z875,Z3620,Z875,Z875⟩,(R Z1582 u96 96),(R u124 Z2263 124),Z2796⟩⟩,⟨⟨⟨Z434,(R u57 Z2951 57),Z434,Z434⟩,⟨Z1035,Z3825,Z1035,Z1035⟩,Z1825,Z2409⟩,⟨⟨Z568,Z3247,Z568,Z568⟩,⟨(R u57 Z1220 57),(R (R Z4050 u32 32) u96 96),(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u7 Z1977 7),Z2563⟩,⟨⟨(R u71 Z721 71),Z3463,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1433,Z4119,Z1433,Z1433⟩,Z2170,(R u124 Z2691 124)⟩,⟨⟨Z905,Z3663,Z905,Z905⟩,(R (R Z1687 u105 105) u113 113),(R Z2297 u61 61),Z2815⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z2853,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨(R Z950 u67 67),Z3721,(R Z950 u67 67),(R Z950 u67 67)⟩,Z1733,Z2341⟩,⟨⟨Z478,(R u124 (R Z3103 u123 123) 124),Z478,Z478⟩,⟨(R u70 Z1089 70),Z3876,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1857,Z2436⟩,⟨⟨Z612,Z3320,Z612,Z612⟩,⟨Z1306,Z4071,Z1306,Z1306⟩,Z2025,Z2615⟩,⟨⟨(R (R Z791 u72 72) u96 96),Z3522,(R (R Z791 u72 72) u96 96),(R (R Z791 u72 72) u96 96)⟩,⟨(R Z1505 u32 32),Z4142,(R Z1505 u32 32),(R Z1505 u32 32)⟩,(R Z2221 u123 123),Z2754⟩⟩,⟨⟨⟨(R u7 Z296 7),Z2885,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z976,Z3761,Z976,Z976⟩,(R Z1769 u3 3),Z2368⟩,⟨⟨Z513,(R Z3180 u61 61),Z513,Z513⟩,⟨(R u7 Z1124 7),Z4020,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u6 Z1909 6),Z2472⟩,⟨⟨(R u6 Z653 6),Z3378,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1353,Z4089,Z1353,Z1353⟩,(R u57 Z2070 57),Z2648⟩,⟨⟨Z847,Z3577,Z847,Z847⟩,⟨Z1549,Z4163,Z1549,Z1549⟩,Z2251,Z2776⟩⟩,⟨⟨⟨Z391,Z2911,Z391,Z391⟩,⟨Z1002,Z3789,Z1002,Z1002⟩,Z1801,Z2388⟩,⟨⟨Z548,Z3231,Z548,Z548⟩,⟨Z1163,Z4037,Z1163,Z1163⟩,(R u70 Z1950 70),(R u57 Z2497 57)⟩,⟨⟨(R u7 Z694 7),Z3427,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R u124 Z1405 124),Z4106,(R u124 Z1405 124),(R u124 Z1405 124)⟩,Z2141,Z2679⟩,⟨⟨Z882,Z3641,Z882,Z882⟩,Z1640,Z2267,Z2802⟩⟩,⟨⟨⟨(R Z443 u2 2),(R u57 Z2955 57),(R Z443 u2 2),(R Z443 u2 2)⟩,⟨(R Z1051 u69 69),Z3829,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1829,Z2413⟩,⟨⟨Z576,Z3264,Z576,Z576⟩,⟨(R u57 Z1229 57),Z4054,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u71 Z1991 71),Z2567⟩,⟨⟨(R u71 Z729 71),Z3472,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R Z1450 u61 61),Z4124,(R Z1450 u61 61),(R Z1450 u61 61)⟩,Z2183,Z2701⟩,⟨⟨Z916,Z3675,Z916,Z916⟩,Z1698,(R Z2302 u61 61),Z2820⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z2857,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z954,Z3733,Z954,Z954⟩,(R Z1743 u66 66),Z2346⟩,⟨⟨Z490,(R u125 (R u121 Z3138 121) 125),Z490,Z490⟩,⟨(R u70 Z1097 70),Z3880,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1866,Z2450⟩,⟨⟨(R Z627 u69 69),Z3328,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R (R Z1317 u89 89) u122 122),Z4076,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R Z2035 u8 8),Z2619⟩,⟨⟨(R u1 Z800 1),Z3546,(R u1 Z800 1),(R u1 Z800 1)⟩,⟨Z1517,Z4147,Z1517,Z1517⟩,Z2225,Z2758⟩⟩,⟨⟨⟨(R u71 Z312 71),Z2891,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z981,Z3767,Z981,Z981⟩,Z1778,Z2374⟩,⟨⟨(R Z522 u67 67),Z3184,(R Z522 u67 67),(R Z522 u67 67)⟩,⟨(R u7 Z1130 7),Z4024,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u6 Z1920 6),Z2477⟩,⟨⟨(R u70 Z667 70),Z3385,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R (R Z1370 u89 89) u123 123),(R (R Z4093 u32 32) u96 96),(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u57 Z2078 57),Z2654⟩,⟨⟨Z856,Z3591,Z856,Z856⟩,(R Z1555 u32 32),(R u124 Z2255 124),Z2784⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),(R u57 Z2918 57),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1008,Z3801,Z1008,Z1008⟩,Z1811,Z2393⟩,⟨⟨Z553,(R Z3235 u61 61),Z553,Z553⟩,⟨Z1176,Z4041,Z1176,Z1176⟩,(R u7 Z1962 7),(R u57 Z2505 57)⟩,⟨⟨(R u7 Z701 7),Z3434,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R u124 Z1416 124),Z4111,(R u124 Z1416 124),(R u124 Z1416 124)⟩,Z2156,Z2683⟩,⟨⟨(R Z892 u66 66),Z3651,(R Z892 u66 66),(R Z892 u66 66)⟩,(R u1 Z1650 1),Z2276,Z2807⟩⟩,⟨⟨⟨Z454,(R u57 Z3012 57),Z454,Z454⟩,⟨Z1057,Z3835,Z1057,Z1057⟩,Z1835,Z2418⟩,⟨⟨Z580,Z3278,Z580,Z580⟩,⟨(R u57 Z1235 57),Z4058,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u71 Z1999 71),Z2586⟩,⟨⟨Z739,Z3491,Z739,Z739⟩,⟨(R u125 Z1458 125),Z4128,(R u125 Z1458 125),(R u125 Z1458 125)⟩,Z2192,Z2710⟩,⟨⟨Z928,Z3690,Z928,Z928⟩,Z1707,(R Z2324 u105 105),Z2829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2840,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z937,Z3710,Z937,Z937⟩,Z1721,Z2333⟩,⟨⟨Z466,(R u124 Z3096 124),Z466,Z466⟩,⟨(R u6 Z1071 6),Z3854,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1846,Z2429⟩,⟨⟨Z596,(R u124 Z3302 124),Z596,Z596⟩,⟨Z1277,(R (R Z4064 u32 32) u96 96),Z1277,Z1277⟩,Z2005,(R Z2593 u122 122)⟩,⟨⟨Z766,Z3509,Z766,Z766⟩,⟨Z1487,Z4134,Z1487,Z1487⟩,Z2201,(R Z2722 u61 61)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2863,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z966,Z3749,Z966,Z966⟩,Z1749,Z2357⟩,⟨⟨Z501,(R u125 (R u121 Z3149 121) 125),Z501,Z501⟩,⟨Z1105,Z3885,Z1105,Z1105⟩,Z1884,Z2461⟩,⟨⟨(R u6 Z641 6),Z3339,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1322,Z4081,Z1322,Z1322⟩,Z2051,Z2639⟩,⟨⟨(R u1 Z811 1),Z3566,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨(R Z1530 u96 96),Z4153,(R Z1530 u96 96),(R Z1530 u96 96)⟩,Z2234,Z2764⟩⟩,⟨⟨⟨(R u1 Z373 1),Z2897,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z988,Z3778,Z988,Z988⟩,Z1789,Z2381⟩,⟨⟨Z528,Z3198,Z528,Z528⟩,⟨(R u71 Z1148 71),Z4030,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1926,Z2484⟩,⟨⟨(R u70 Z676 70),Z3410,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1375,(R (R Z4098 u32 32) u96 96),Z1375,Z1375⟩,Z2118,Z2666⟩,⟨⟨(R Z868 u2 2),Z3602,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1578,Z2260,Z2792⟩⟩,⟨⟨⟨Z428,(R u57 Z2927 57),Z428,Z428⟩,⟨(R Z1025 u5 5),Z3817,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1822,Z2399⟩,⟨⟨Z561,(R u125 Z3241 125),Z561,Z561⟩,⟨(R (R Z1213 u72 72) u96 96),Z4047,(R (R Z1213 u72 72) u96 96),(R (R Z1213 u72 72) u96 96)⟩,(R u7 Z1973 7),Z2548⟩,⟨⟨(R u71 Z714 71),Z3445,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1429,Z4116,Z1429,Z1429⟩,(R (R Z2167 u105 105) u122 122),(R u124 Z2688 124)⟩,⟨⟨Z900,Z3658,Z900,Z900⟩,(R u65 Z1670 65),Z2283,Z2812⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2845,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z947 u67 67),Z3716,(R Z947 u67 67),(R Z947 u67 67)⟩,Z1727,Z2337⟩,⟨⟨Z474,(R u124 (R (R Z3100 u122 122) u123 123) 124),Z474,Z474⟩,⟨(R u6 Z1077 6),Z3873,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1851,Z2433⟩,⟨⟨Z607,Z3317,Z607,Z607⟩,⟨Z1293,Z4068,Z1293,Z1293⟩,Z2019,Z2607⟩,⟨⟨(R (R Z786 u72 72) u96 96),Z3517,(R (R Z786 u72 72) u96 96),(R (R Z786 u72 72) u96 96)⟩,⟨Z1499,Z4139,Z1499,Z1499⟩,(R (R Z2217 u105 105) u123 123),(R u125 Z2734 125)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2881,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z973,Z3758,Z973,Z973⟩,Z1760,Z2362⟩,⟨⟨Z507,Z3172,Z507,Z507⟩,⟨(R u7 Z1118 7),Z4017,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R Z1901 u69 69),Z2467⟩,⟨⟨(R u6 Z648 6),Z3373,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1346,Z4085,Z1346,Z1346⟩,(R Z2061 u72 72),(R Z2645 u123 123)⟩,⟨⟨(R u65 Z830 65),Z3572,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1545,Z4158,Z1545,Z1545⟩,(R Z2244 u60 60),Z2768⟩⟩,⟨⟨⟨(R u1 Z383 1),Z2908,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z998,Z3784,Z998,Z998⟩,(R Z1798 u67 67),Z2385⟩,⟨⟨Z538,Z3211,Z538,Z538⟩,⟨(R u71 Z1155 71),Z4034,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u70 Z1946 70),(R u57 Z2490 57)⟩,⟨⟨Z686,Z3417,Z686,Z686⟩,⟨Z1389,Z4103,Z1389,Z1389⟩,Z2138,Z2676⟩,⟨⟨Z876,Z3632,Z876,Z876⟩,(R Z1583 u96 96),Z2264,Z2797⟩⟩,⟨⟨⟨Z437,(R u57 Z2952 57),Z437,Z437⟩,⟨Z1037,Z3826,Z1037,Z1037⟩,Z1826,Z2410⟩,⟨⟨Z570,(R u125 Z3251 125),Z570,Z570⟩,⟨(R u57 Z1223 57),Z4051,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u7 Z1978 7),Z2564⟩,⟨⟨(R u71 Z723 71),Z3467,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1434,Z4121,Z1434,Z1434⟩,Z2171,(R u124 Z2693 124)⟩,⟨⟨Z907,Z3665,Z907,Z907⟩,Z1693,(R Z2299 u61 61),Z2817⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z2854,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨Z951,Z3722,Z951,Z951⟩,Z1736,Z2342⟩,⟨⟨Z480,(R u125 (R u121 Z3132 121) 125),Z480,Z480⟩,⟨(R u70 Z1091 70),Z3877,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1858,Z2437⟩,⟨⟨Z613,Z3321,Z613,Z613⟩,⟨Z1307,Z4072,Z1307,Z1307⟩,Z2028,Z2616⟩,⟨⟨Z792,Z3524,Z792,Z792⟩,⟨Z1512,Z4143,Z1512,Z1512⟩,(R (R Z2222 u105 105) u123 123),Z2755⟩⟩,⟨⟨⟨(R u7 Z297 7),Z2886,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z977,Z3762,Z977,Z977⟩,(R Z1772 u3 3),Z2369⟩,⟨⟨Z516,(R Z3181 u61 61),Z516,Z516⟩,⟨(R u7 Z1126 7),Z4021,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u6 Z1912 6),Z2473⟩,⟨⟨Z656,Z3380,Z656,Z656⟩,⟨Z1354,(R (R Z4090 u32 32) u96 96),Z1354,Z1354⟩,(R u57 Z2072 57),Z2650⟩,⟨⟨Z849,Z3578,Z849,Z849⟩,⟨Z1550,Z4164,Z1550,Z1550⟩,(R u124 Z2252 124),Z2780⟩⟩,⟨⟨⟨(R u65 Z396 65),(R u57 Z2914 57),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1003,Z3791,Z1003,Z1003⟩,Z1802,Z2389⟩,⟨⟨Z550,(R Z3232 u61 61),Z550,Z550⟩,⟨Z1164,Z4038,Z1164,Z1164⟩,(R u70 Z1951 70),(R u57 Z2499 57)⟩,⟨⟨(R u7 Z695 7),Z3430,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R u124 Z1410 124),Z4107,(R u124 Z1410 124),(R u124 Z1410 124)⟩,Z2142,Z2680⟩,⟨⟨Z884,Z3642,Z884,Z884⟩,(R u1 Z1644 1),(R u124 Z2268 124),Z2803⟩⟩,⟨⟨⟨Z450,(R u57 Z2956 57),Z450,Z450⟩,⟨(R Z1053 u69 69),Z3830,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1830,Z2414⟩,⟨⟨Z577,Z3266,Z577,Z577⟩,⟨(R u57 Z1231 57),Z4055,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u71 Z1993 71),Z2579⟩,⟨⟨(R u71 Z730 71),Z3479,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R Z1451 u61 61),Z4125,(R Z1451 u61 61),(R Z1451 u61 61)⟩,Z2185,Z2704⟩,⟨⟨(R Z924 u3 3),Z3683,(R Z924 u3 3),(R Z924 u3 3)⟩,Z1701,(R u125 Z2305 125),Z2821⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z2858,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨Z956,Z3735,Z956,Z956⟩,(R Z1744 u66 66),Z2348⟩,⟨⟨Z493,(R u125 (R u121 Z3142 121) 125),Z493,Z493⟩,⟨(R u70 Z1099 70),Z3881,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1869,Z2456⟩,⟨⟨(R Z628 u69 69),Z3331,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R (R Z1318 u89 89) u122 122),(R (R Z4077 u32 32) u96 96),(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,Z2042,Z2620⟩,⟨⟨(R u1 Z802 1),Z3550,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1525,Z4148,Z1525,Z1525⟩,Z2227,Z2759⟩⟩,⟨⟨⟨(R u71 Z313 71),Z2892,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z982,Z3769,Z982,Z982⟩,Z1780,Z2376⟩,⟨⟨(R Z524 u67 67),(R u125 Z3186 125),(R Z524 u67 67),(R Z524 u67 67)⟩,⟨(R u71 Z1139 71),Z4025,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u6 Z1921 6),Z2478⟩,⟨⟨(R u70 Z668 70),Z3386,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R (R Z1371 u89 89) u123 123),(R (R Z4094 u32 32) u96 96),(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u57 Z2080 57),Z2657⟩,⟨⟨Z858,Z3593,Z858,Z858⟩,(R Z1558 u32 32),Z2256,Z2785⟩⟩,⟨⟨⟨Z421,(R u57 Z2920 57),Z421,Z421⟩,⟨Z1013,Z3803,Z1013,Z1013⟩,Z1812,Z2394⟩,⟨⟨Z554,Z3236,Z554,Z554⟩,⟨(R (R Z1184 u8 8) u32 32),Z4042,(R (R Z1184 u8 8) u32 32),(R (R Z1184 u8 8) u32 32)⟩,(R u7 Z1965 7),(R u57 Z2506 57)⟩,⟨⟨(R u7 Z703 7),Z3437,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R u124 Z1417 124),Z4112,(R u124 Z1417 124),(R u124 Z1417 124)⟩,Z2158,(R u124 Z2684 124)⟩,⟨⟨(R Z894 u66 66),Z3652,(R Z894 u66 66),(R Z894 u66 66)⟩,(R u1 Z1653 1),Z2277,Z2808⟩⟩,⟨⟨⟨Z457,(R u57 Z3013 57),Z457,Z457⟩,⟨(R u6 Z1060 6),Z3837,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1836,Z2419⟩,⟨⟨Z584,(R u124 Z3291 124),Z584,Z584⟩,⟨Z1237,Z4059,Z1237,Z1237⟩,(R u71 Z2000 71),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z746,Z3498,Z746,Z746⟩,⟨(R u125 Z1469 125),Z4130,(R u125 Z1469 125),(R u125 Z1469 125)⟩,Z2193,Z2712⟩,⟨⟨Z929,Z3691,Z929,Z929⟩,Z1710,Z2329,Z2833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z2841,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z939,Z3712,Z939,Z939⟩,Z1722,Z2334⟩,⟨⟨(R Z468 u66 66),(R u124 Z3097 124),(R Z468 u66 66),(R Z468 u66 66)⟩,⟨(R u6 Z1073 6),Z3861,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1848,Z2430⟩,⟨⟨Z599,Z3304,Z599,Z599⟩,⟨Z1290,Z4065,Z1290,Z1290⟩,Z2011,Z2594⟩,⟨⟨Z769,Z3510,Z769,Z769⟩,⟨Z1488,Z4135,Z1488,Z1488⟩,Z2203,(R Z2725 u61 61)⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z2871,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z967,Z3754,Z967,Z967⟩,Z1751,Z2359⟩,⟨⟨Z503,(R u125 (R u121 Z3150 121) 125),Z503,Z503⟩,⟨Z1110,Z3886,Z1110,Z1110⟩,Z1889,Z2464⟩,⟨⟨(R u6 Z642 6),Z3341,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1336,Z4082,Z1336,Z1336⟩,Z2054,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z814,Z3568,Z814,Z814⟩,⟨(R Z1531 u96 96),Z4154,(R Z1531 u96 96),(R Z1531 u96 96)⟩,Z2236,Z2765⟩⟩,⟨⟨⟨(R u1 Z376 1),Z2902,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z992,Z3780,Z992,Z992⟩,(R Z1794 u67 67),Z2382⟩,⟨⟨Z529,Z3199,Z529,Z529⟩,⟨(R u71 Z1150 71),Z4031,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u70 Z1938 70),Z2485⟩,⟨⟨(R u70 Z677 70),Z3412,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1377,(R (R Z4100 u32 32) u96 96),Z1377,Z1377⟩,Z2121,(R Z2668 u60 60)⟩,⟨⟨Z872,Z3610,Z872,Z872⟩,Z1579,(R u124 Z2261 124),Z2793⟩⟩,⟨⟨⟨Z431,(R u57 Z2928 57),Z431,Z431⟩,⟨(R Z1027 u5 5),Z3823,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1823,Z2401⟩,⟨⟨Z565,Z3245,Z565,Z565⟩,⟨(R (R Z1214 u72 72) u96 96),Z4048,(R (R Z1214 u72 72) u96 96),(R (R Z1214 u72 72) u96 96)⟩,(R u7 Z1974 7),Z2553⟩,⟨⟨(R u71 Z717 71),Z3446,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1430,Z4117,Z1430,Z1430⟩,(R (R Z2168 u105 105) u122 122),Z2689⟩,⟨⟨Z902,Z3660,Z902,Z902⟩,(R u65 Z1673 65),Z2287,Z2813⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z2849,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R Z948 u67 67),Z3718,(R Z948 u67 67),(R Z948 u67 67)⟩,Z1730,Z2339⟩,⟨⟨Z475,(R u124 (R (R Z3101 u122 122) u123 123) 124),Z475,Z475⟩,⟨Z1079,Z3874,Z1079,Z1079⟩,Z1852,Z2434⟩,⟨⟨Z609,Z3318,Z609,Z609⟩,⟨Z1294,Z4069,Z1294,Z1294⟩,Z2022,Z2610⟩,⟨⟨(R (R Z789 u72 72) u96 96),Z3519,(R (R Z789 u72 72) u96 96),(R (R Z789 u72 72) u96 96)⟩,⟨Z1500,Z4140,Z1500,Z1500⟩,(R (R Z2219 u105 105) u123 123),(R Z2749 u113 113)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z2883,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z974,Z3759,Z974,Z974⟩,Z1763,Z2366⟩,⟨⟨Z510,Z3173,Z510,Z510⟩,⟨(R u7 Z1120 7),Z4018,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1902 u69 69),Z2469⟩,⟨⟨(R u6 Z650 6),Z3375,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1347,Z4086,Z1347,Z1347⟩,(R Z2062 u72 72),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3574,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨Z1546,Z4160,Z1546,Z1546⟩,(R Z2248 u60 60),Z2770⟩⟩,⟨⟨⟨(R u1 Z385 1),Z2909,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1000,Z3786,Z1000,Z1000⟩,Z1799,Z2386⟩,⟨⟨Z540,Z3219,Z540,Z540⟩,⟨(R u71 Z1156 71),(R (R Z4035 u32 32) u96 96),(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u70 Z1947 70),(R u57 Z2493 57)⟩,⟨⟨(R u7 Z688 7),Z3422,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1403,Z4104,Z1403,Z1403⟩,Z2139,Z2677⟩,⟨⟨Z878,Z3633,Z878,Z878⟩,(R Z1584 u96 96),(R u124 Z2265 124),Z2800⟩⟩,⟨⟨⟨Z440,(R u57 Z2953 57),Z440,Z440⟩,⟨Z1041,Z3827,Z1041,Z1041⟩,Z1827,Z2411⟩,⟨⟨Z574,(R u125 Z3252 125),Z574,Z574⟩,⟨(R u57 Z1225 57),Z4052,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1979,Z2565⟩,⟨⟨(R u71 Z726 71),Z3469,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1436,Z4122,Z1436,Z1436⟩,Z2179,Z2696⟩,⟨⟨Z911,Z3666,Z911,Z911⟩,Z1695,(R Z2300 u61 61),Z2818⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z2855,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,⟨Z952,Z3724,Z952,Z952⟩,(R Z1741 u66 66),Z2343⟩,⟨⟨Z481,(R u125 (R u121 Z3136 121) 125),Z481,Z481⟩,⟨(R u70 Z1093 70),Z3878,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1860,Z2439⟩,⟨⟨Z618,Z3323,Z618,Z618⟩,⟨Z1309,Z4073,Z1309,Z1309⟩,(R Z2033 u8 8),Z2617⟩,⟨⟨(R u1 Z795 1),Z3534,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1513,Z4145,Z1513,Z1513⟩,Z2223,Z2756⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z2887,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z978,Z3763,Z978,Z978⟩,Z1775,Z2371⟩,⟨⟨Z519,(R Z3182 u61 61),Z519,Z519⟩,⟨(R u7 Z1127 7),Z4022,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u6 Z1915 6),Z2474⟩,⟨⟨(R u70 Z661 70),Z3382,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1356,(R (R Z4091 u32 32) u96 96),Z1356,Z1356⟩,(R u57 Z2074 57),Z2651⟩,⟨⟨Z852,Z3579,Z852,Z852⟩,⟨Z1552,Z4167,Z1552,Z1552⟩,Z2253,Z2782⟩⟩,⟨⟨⟨(R u65 Z399 65),(R u57 Z2916 57),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1004,Z3792,Z1004,Z1004⟩,Z1803,Z2390⟩,⟨⟨Z551,(R Z3233 u61 61),Z551,Z551⟩,⟨Z1167,Z4039,Z1167,Z1167⟩,Z1952,(R u57 Z2502 57)⟩,⟨⟨(R u7 Z697 7),Z3432,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R u124 Z1411 124),Z4108,(R u124 Z1411 124),(R u124 Z1411 124)⟩,Z2143,(R u124 Z2681 124)⟩,⟨⟨Z886,Z3644,Z886,Z886⟩,(R u1 Z1647 1),(R u124 Z2269 124),Z2804⟩⟩,⟨⟨⟨Z451,(R u57 Z3010 57),Z451,Z451⟩,⟨(R Z1054 u69 69),Z3831,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1831,Z2415⟩,⟨⟨Z578,Z3267,Z578,Z578⟩,⟨(R u57 Z1232 57),Z4056,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u71 Z1994 71),Z2580⟩,⟨⟨(R u71 Z732 71),Z3483,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R Z1453 u61 61),Z4126,(R Z1453 u61 61),(R Z1453 u61 61)⟩,Z2188,Z2706⟩,⟨⟨Z925,Z3684,Z925,Z925⟩,Z1704,(R u125 Z2316 125),Z2823⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z2859,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨Z962,Z3737,Z962,Z962⟩,(R Z1745 u66 66),Z2351⟩,⟨⟨(R Z495 u3 3),(R u125 (R u121 Z3143 121) 125),(R Z495 u3 3),(R Z495 u3 3)⟩,⟨(R u70 Z1100 70),Z3882,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1874 u5 5),Z2458⟩,⟨⟨Z633,Z3333,Z633,Z633⟩,⟨(R (R Z1319 u89 89) u122 122),Z4078,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,Z2043,Z2626⟩,⟨⟨(R u1 Z804 1),Z3559,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1526,Z4149,Z1526,Z1526⟩,Z2228,Z2760⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z2893,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨Z985,Z3774,Z985,Z985⟩,Z1783,Z2378⟩,⟨⟨(R Z525 u67 67),(R u125 Z3187 125),(R Z525 u67 67),(R Z525 u67 67)⟩,⟨(R u71 Z1142 71),Z4026,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u6 Z1923 6),Z2479⟩,⟨⟨(R u70 Z670 70),Z3388,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R (R Z1372 u89 89) u123 123),(R (R Z4095 u32 32) u96 96),(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u57 Z2081 57),Z2659⟩,⟨⟨Z860,Z3595,Z860,Z860⟩,Z1571,(R u124 Z2257 124),Z2786⟩⟩,⟨⟨⟨Z424,(R u57 Z2921 57),Z424,Z424⟩,⟨Z1015,Z3805,Z1015,Z1015⟩,Z1817,Z2395⟩,⟨⟨Z556,(R Z3237 u61 61),Z556,Z556⟩,⟨(R (R Z1187 u8 8) u32 32),Z4043,(R (R Z1187 u8 8) u32 32),(R (R Z1187 u8 8) u32 32)⟩,(R u7 Z1967 7),Z2511⟩,⟨⟨(R u7 Z704 7),Z3439,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R u124 Z1421 124),Z4113,(R u124 Z1421 124),(R u124 Z1421 124)⟩,Z2161,Z2685⟩,⟨⟨(R Z896 u66 66),Z3653,(R Z896 u66 66),(R Z896 u66 66)⟩,(R u1 Z1655 1),Z2278,Z2809⟩⟩,⟨⟨⟨Z459,(R u57 Z3014 57),Z459,Z459⟩,⟨(R u6 Z1063 6),Z3839,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1837,Z2421⟩,⟨⟨Z586,(R u124 Z3295 124),Z586,Z586⟩,⟨Z1269,Z4061,Z1269,Z1269⟩,(R u71 Z2002 71),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z752,Z3501,Z752,Z752⟩,⟨(R Z1475 u89 89),Z4131,(R Z1475 u89 89),(R Z1475 u89 89)⟩,Z2194,Z2713⟩,⟨⟨Z931,Z3696,Z931,Z931⟩,(R Z1715 u2 2),Z2330,Z2837⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z2843,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z942,Z3713,Z942,Z942⟩,Z1724,Z2335⟩,⟨⟨(R Z469 u66 66),(R u124 Z3098 124),(R Z469 u66 66),(R Z469 u66 66)⟩,⟨(R u6 Z1074 6),Z3866,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1849,Z2431⟩,⟨⟨(R Z601 u5 5),(R u124 Z3307 124),(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1291,Z4066,Z1291,Z1291⟩,Z2016,Z2595⟩,⟨⟨Z772,Z3512,Z772,Z772⟩,⟨Z1490,Z4136,Z1490,Z1490⟩,Z2205,(R Z2726 u61 61)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2875,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z969,Z3756,Z969,Z969⟩,Z1752,Z2360⟩,⟨⟨Z504,(R u125 Z3155 125),Z504,Z504⟩,⟨(R u7 Z1113 7),Z4015,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1890,Z2465⟩,⟨⟨(R u6 Z644 6),Z3353,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1344,Z4083,Z1344,Z1344⟩,(R Z2059 u72 72),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u65 Z821 65),Z3569,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨(R Z1533 u96 96),Z4156,(R Z1533 u96 96),(R Z1533 u96 96)⟩,Z2238,Z2766⟩⟩,⟨⟨⟨(R u1 Z377 1),Z2906,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z993,Z3782,Z993,Z993⟩,(R Z1795 u67 67),Z2383⟩,⟨⟨Z532,Z3200,Z532,Z532⟩,⟨(R u71 Z1152 71),Z4032,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u70 Z1941 70),Z2486⟩,⟨⟨(R u70 Z679 70),Z3413,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1378,(R (R Z4101 u32 32) u96 96),Z1378,Z1378⟩,Z2124,Z2674⟩,⟨⟨Z873,Z3613,Z873,Z873⟩,(R Z1581 u96 96),Z2262,Z2794⟩⟩,⟨⟨⟨Z433,(R (R u57 Z2929 57) u61 61),Z433,Z433⟩,⟨Z1032,Z3824,Z1032,Z1032⟩,Z1824,Z2404⟩,⟨⟨Z567,Z3246,Z567,Z567⟩,⟨(R (R Z1215 u72 72) u96 96),Z4049,(R (R Z1215 u72 72) u96 96),(R (R Z1215 u72 72) u96 96)⟩,(R u7 Z1976 7),Z2562⟩,⟨⟨(R u71 Z720 71),Z3456,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1431,Z4118,Z1431,Z1431⟩,(R Z2169 u122 122),(R u124 Z2690 124)⟩,⟨⟨Z903,Z3661,Z903,Z903⟩,(R u65 Z1679 65),Z2294,Z2814⟩⟩⟩,⟨⟨⟨⟨Z161,Z2850,Z161,Z161⟩,⟨(R Z949 u67 67),Z3719,(R Z949 u67 67),(R Z949 u67 67)⟩,Z1731,Z2340⟩,⟨⟨Z477,(R u124 (R (R Z3102 u122 122) u123 123) 124),Z477,Z477⟩,⟨(R u70 Z1086 70),Z3875,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1855,Z2435⟩,⟨⟨Z610,Z3319,Z610,Z610⟩,⟨Z1295,Z4070,Z1295,Z1295⟩,Z2023,Z2613⟩,⟨⟨(R (R Z790 u72 72) u96 96),Z3521,(R (R Z790 u72 72) u96 96),(R (R Z790 u72 72) u96 96)⟩,⟨(R Z1502 u32 32),Z4141,(R Z1502 u32 32),(R Z1502 u32 32)⟩,(R (R Z2220 u105 105) u123 123),Z2753⟩⟩,⟨⟨⟨(R u7 Z295 7),Z2884,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z975,Z3760,Z975,Z975⟩,(R Z1768 u3 3),Z2367⟩,⟨⟨Z512,(R Z3179 u61 61),Z512,Z512⟩,⟨(R u7 Z1122 7),(R (R Z4019 u32 32) u96 96),(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1905,Z2471⟩,⟨⟨(R u6 Z651 6),Z3376,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1348,Z4088,Z1348,Z1348⟩,(R u57 Z2067 57),Z2647⟩,⟨⟨Z845,Z3575,Z845,Z845⟩,⟨Z1547,Z4161,Z1547,Z1547⟩,Z2250,Z2771⟩⟩,⟨⟨⟨(R u1 Z386 1),Z2910,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1001,Z3787,Z1001,Z1001⟩,Z1800,Z2387⟩,⟨⟨Z542,Z3220,Z542,Z542⟩,⟨Z1158,Z4036,Z1158,Z1158⟩,(R u70 Z1949 70),(R u57 Z2496 57)⟩,⟨⟨(R u7 Z691 7),Z3424,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1404,Z4105,Z1404,Z1404⟩,Z2140,(R u124 Z2678 124)⟩,⟨⟨Z880,Z3635,Z880,Z880⟩,(R Z1585 u96 96),(R u124 Z2266 124),Z2801⟩⟩,⟨⟨⟨(R Z442 u2 2),(R u57 Z2954 57),(R Z442 u2 2),(R Z442 u2 2)⟩,⟨Z1043,Z3828,Z1043,Z1043⟩,Z1828,Z2412⟩,⟨⟨Z575,(R Z3262 u123 123),Z575,Z575⟩,⟨(R u57 Z1226 57),Z4053,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u71 Z1988 71),Z2566⟩,⟨⟨(R u71 Z727 71),Z3470,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1440,Z4123,Z1440,Z1440⟩,Z2181,Z2700⟩,⟨⟨Z913,Z3670,Z913,Z913⟩,Z1696,(R Z2301 u61 61),Z2819⟩⟩⟩,⟨⟨⟨⟨Z187,Z2856,Z187,Z187⟩,⟨Z953,Z3725,Z953,Z953⟩,(R Z1742 u66 66),Z2345⟩,⟨⟨Z484,(R u125 (R u121 Z3137 121) 125),Z484,Z484⟩,⟨(R u70 Z1095 70),Z3879,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1863,Z2444⟩,⟨⟨Z619,Z3327,Z619,Z619⟩,⟨Z1312,Z4075,Z1312,Z1312⟩,(R Z2034 u8 8),Z2618⟩,⟨⟨(R u1 Z798 1),Z3545,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1516,Z4146,Z1516,Z1516⟩,Z2224,Z2757⟩⟩,⟨⟨⟨(R u71 Z311 71),Z2888,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z979,Z3765,Z979,Z979⟩,Z1777,Z2372⟩,⟨⟨(R Z521 u67 67),(R Z3183 u61 61),(R Z521 u67 67),(R Z521 u67 67)⟩,⟨(R u7 Z1129 7),Z4023,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u6 Z1918 6),Z2475⟩,⟨⟨(R u70 Z664 70),Z3384,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1365,(R (R Z4092 u32 32) u96 96),Z1365,Z1365⟩,(R u57 Z2076 57),Z2653⟩,⟨⟨Z854,Z3589,Z854,Z854⟩,Z1553,Z2254,Z2783⟩⟩,⟨⟨⟨(R u65 Z405 65),(R u57 Z2917 57),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1006,Z3799,Z1006,Z1006⟩,Z1804,Z2392⟩,⟨⟨Z552,(R Z3234 u61 61),Z552,Z552⟩,⟨Z1170,Z4040,Z1170,Z1170⟩,Z1958,(R u57 Z2503 57)⟩,⟨⟨(R u7 Z700 7),Z3433,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1415,Z4109,Z1415,Z1415⟩,Z2154,(R u124 Z2682 124)⟩,⟨⟨Z889,Z3645,Z889,Z889⟩,(R u1 Z1649 1),Z2271,Z2806⟩⟩,⟨⟨⟨Z453,(R u57 Z3011 57),Z453,Z453⟩,⟨(R Z1055 u69 69),Z3833,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1834,Z2416⟩,⟨⟨Z579,Z3272,Z579,Z579⟩,⟨(R u57 Z1234 57),Z4057,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u71 Z1997 71),Z2583⟩,⟨⟨Z735,Z3488,Z735,Z735⟩,⟨(R Z1454 u61 61),Z4127,(R Z1454 u61 61),(R Z1454 u61 61)⟩,Z2191,Z2707⟩,⟨⟨Z926,Z3689,Z926,Z926⟩,Z1705,(R u125 Z2318 125),Z2824⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z2860,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z963,Z3739,Z963,Z963⟩,Z1746,Z2353⟩,⟨⟨(R Z496 u3 3),(R u125 (R u121 Z3144 121) 125),(R Z496 u3 3),(R Z496 u3 3)⟩,⟨(R u70 Z1102 70),Z3883,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1875 u5 5),Z2459⟩,⟨⟨(R u6 Z635 6),Z3335,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R (R Z1320 u89 89) u122 122),Z4079,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,Z2045,Z2627⟩,⟨⟨(R u1 Z806 1),Z3563,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨(R Z1528 u96 96),Z4151,(R Z1528 u96 96),(R Z1528 u96 96)⟩,Z2230,Z2761⟩⟩,⟨⟨⟨Z368,Z2894,Z368,Z368⟩,⟨Z986,Z3775,Z986,Z986⟩,Z1784,Z2379⟩,⟨⟨(R Z526 u67 67),(R u125 Z3188 125),(R Z526 u67 67),(R Z526 u67 67)⟩,⟨(R u71 Z1144 71),Z4027,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u6 Z1924 6),Z2482⟩,⟨⟨(R u70 Z673 70),Z3390,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R Z1373 u123 123),(R (R Z4096 u32 32) u96 96),(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u57 Z2083 57),Z2660⟩,⟨⟨Z863,Z3596,Z863,Z863⟩,Z1572,Z2258,Z2790⟩⟩,⟨⟨⟨Z425,(R u57 Z2922 57),Z425,Z425⟩,⟨Z1019,Z3806,Z1019,Z1019⟩,Z1820,Z2396⟩,⟨⟨Z557,(R u125 Z3239 125),Z557,Z557⟩,⟨Z1196,Z4044,Z1196,Z1196⟩,(R u7 Z1968 7),Z2541⟩,⟨⟨(R u7 Z706 7),Z3441,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R Z1422 u96 96),Z4114,(R Z1422 u96 96),(R Z1422 u96 96)⟩,(R (R Z2164 u105 105) u122 122),Z2686⟩,⟨⟨(R Z897 u66 66),Z3654,(R Z897 u66 66),(R Z897 u66 66)⟩,(R u1 Z1656 1),Z2280,Z2810⟩⟩,⟨⟨⟨Z460,(R u57 Z3015 57),Z460,Z460⟩,⟨(R u6 Z1067 6),Z3840,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1839,Z2425⟩,⟨⟨Z587,(R u124 Z3296 124),Z587,Z587⟩,⟨Z1274,Z4062,Z1274,Z1274⟩,(R u71 Z2003 71),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R (R Z760 u8 8) u32 32),Z3505,(R (R Z760 u8 8) u32 32),(R (R Z760 u8 8) u32 32)⟩,⟨Z1481,Z4132,Z1481,Z1481⟩,Z2195,Z2716⟩,⟨⟨Z933,Z3707,Z933,Z933⟩,(R Z1716 u2 2),Z2331,Z2838⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1822003 ok1822003)
