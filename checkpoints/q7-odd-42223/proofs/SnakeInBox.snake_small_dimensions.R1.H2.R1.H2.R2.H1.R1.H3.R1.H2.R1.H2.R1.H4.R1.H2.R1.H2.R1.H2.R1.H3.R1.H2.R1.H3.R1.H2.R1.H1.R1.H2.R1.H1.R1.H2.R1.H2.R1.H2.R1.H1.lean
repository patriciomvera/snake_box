import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit013446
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 6 z).toNat + (adjacent 36 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 6) +
      (l.filter w.contains).countP (adjacent 36) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 36 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 6, 36, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 6, 36, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 6 (by decide)
  have h2 := bound 36 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit013446
namespace Q7.Orbit013446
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
    (ports : Ports p a b c d e len = [0, 6, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit013446
namespace Cert013446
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
end Cert013446
namespace Cert013446
open Q7.Orbit013446
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 6, 36, 56]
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
end Cert013446
namespace Q7.Orbit013446
open Cert013446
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
end Q7.Orbit013446
namespace Q7.Orbit013446
open Cert013446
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
end Q7.Orbit013446
namespace Q7.Orbit013446
open Cert013446

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 6 36 56 = [0, 1, 3, 4, 4, 6] := by decide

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
end Q7.Orbit013446

namespace Q7.Orbit013446
open Cert013446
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 6, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit013446


open Q7.Orbit013446 Cert013446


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

theorem spliceBase {f : Nat → Bool} {depth n : Nat} {s base : Store4} (hb : Good4 f base) (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth base a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hb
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2481176 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 125354526933016) (lf 155653) (lf 155653)) (lf 1026913085091496068) (lf 110514274869385) (lf 1049465172316979368)) (node (node (lf 647185) (lf 123158187999296) (lf 647185) (lf 647185)) (lf 7315365937) (lf 8265082710607389065360) (lf 549504032302579762)) (node (lf 84022336846697872777953286) (lf 531458844581576726) (lf 6241869907) (lf 3211529)) (node (lf 35736342700049) (lf 35738356260913) (lf 6778806307) (lf 3211615))) (node (node (node (lf 1409359877) (lf 15436316774) (lf 1409359877) (lf 1409359877)) (lf 100616656707747) (lf 1695949) (lf 1639370194860933196)) (node (node (lf 2214731789) (lf 15435874371) (lf 2214731789) (lf 2214731789)) (lf 7449600047) (lf 51132995510293) (lf 17114783975)) (node (lf 119307280507017) (lf 101717107974297) (lf 1567303803656110156) (lf 3227927)) (node (lf 123705863938193) (lf 1597507) (lf 486444291670442020) (lf 3195259))) (node (node (node (lf 188423) (lf 100067638165556) (lf 188423) (lf 188423)) (lf 468400752277372936) (lf 7315628109) (lf 17114718439)) (node (node (lf 11879587985) (lf 15033172047) (lf 11879587985) (lf 11879587985)) (lf 106114751783081) (lf 4353854988144777773078) (lf 69827243532351)) (node (lf 10671579283) (lf 12752076954) (lf 53332690034775) (lf 3309875)) (node (lf 11208532131) (lf 97926090784102505085681668) (lf 4353927054535982596134) (lf 1105987))) (node (node (node (lf 84122371432581) (lf 109963377180726) (lf 84122371432581) (lf 84122371432581)) (lf 8560081976655523119240) (lf 1712335) (lf 17248886961)) (node (node (lf 46732801122323) (lf 17046683734) (lf 46732801122323) (lf 46732801122323)) (lf 32988906012708) (lf 53332287332377) (lf 17249067233)) (node (lf 6375858207) (lf 12953575583) (lf 1843297) (lf 3342663)) (node (lf 29139809902597) (lf 927851487757353094) (lf 57731273269289) (lf 15436144742)))) (node (node (node (node (lf 1106053) (lf 12080873524) (lf 1106053) (lf 1106053)) (lf 30239321546787) (lf 7969930299079227113608) (lf 7449960547)) (node (node (lf 9961593105864873607174) (lf 13422362691) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 486421748326416420) (lf 5704933395) (lf 16510632146)) (node (lf 100615582834835) (lf 135802505339063) (lf 4501428942933745877018) (lf 3195149)) (node (lf 10625612834976808763408) (lf 35738289143856) (lf 106993846205060452603936802) (lf 3195235))) (node (node (node (lf 2483134469) (lf 105564391079976) (lf 2483134469) (lf 2483134469)) (lf 127005875314855) (lf 1794255) (lf 1941733)) (node (node (lf 5435957257) (lf 13422420040) (lf 5435957257) (lf 5435957257)) (lf 16040452267) (lf 414377900465750036) (lf 8523833451)) (node (lf 972865490711134344) (lf 106115288703145) (lf 14832853149) (lf 3326235)) (node (lf 123708011454617) (lf 811075) (lf 130307497435301) (lf 10201653272))) (node (node (node (lf 1237127) (lf 109963242962996) (lf 1237127) (lf 1237127)) (lf 92919941079177) (lf 14832771277) (lf 140203773485231)) (node (node (lf 1204243) (lf 15435874383) (lf 1204243) (lf 1204243)) (lf 12953460905) (lf 1777753) (lf 572024230804963390)) (node (lf 121506840682651) (lf 35738356211759) (lf 53332690001951) (lf 3211583)) (node (lf 15235113123) (lf 125908377215173) (lf 9076870068535266394310) (lf 1695751))) (node (node (node (lf 92919001391241) (lf 12214517814) (lf 92919001391241) (lf 92919001391241)) (lf 1400875) (lf 1712209) (lf 1153052362329948336)) (node (node (lf 46732801122309) (lf 126459138850916) (lf 46732801122309) (lf 46732801122309)) (lf 12349513892) (lf 53332287234073) (lf 17248821441)) (node (lf 12819112095) (lf 140200686117047) (lf 436900847076180000) (lf 3260747)) (node (lf 6778429477) (lf 40136939708425) (lf 7047028777) (lf 92369177608216)))) (node (node (node (node (lf 1204359) (lf 1597596) (lf 1204359) (lf 1204359)) (lf 56628540153895) (lf 647245) (lf 16040960235)) (node (node (lf 1695889) (lf 14227767363) (lf 1695889) (lf 1695889)) (lf 486421748326367244) (lf 102157552558725185994768402) (lf 974935)) (node (lf 1253401) (lf 135801968320663) (lf 14967070875) (lf 3244303)) (node (lf 123705863954589) (lf 35738154827808) (lf 15772475619) (lf 3309933))) (node (node (node (lf 4630814725) (lf 11274936360) (lf 4630814725) (lf 4630814725)) (lf 8486285992611741450374) (lf 1925339) (lf 1957999)) (node (node (lf 2951695242168969035784) (lf 123158724870216) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 3288719401) (lf 120960776315090) (lf 17181802716)) (node (lf 972878685320454280) (lf 864792845495992488) (lf 123709890863261) (lf 3211559)) (node (lf 1335331) (lf 1859779) (lf 1062975421309026468) (lf 11275395112))) (node (node (node (lf 22541666164741) (lf 12080300084) (lf 22541666164741) (lf 22541666164741)) (lf 101716168335497) (lf 15906611405) (lf 17248936169)) (node (node (lf 3422740499) (lf 14227783764) (lf 3422740499) (lf 3422740499)) (lf 3691421747) (lf 48934106603545) (lf 1153061708850118878)) (node (lf 990879889489084556) (lf 69823350956063) (lf 105784551419033653416149022) (lf 3350935)) (node (lf 29139809902627) (lf 125908377182341) (lf 9076870068535266164902) (lf 14228185172))) (node (node (node (lf 6198790635083801870468) (lf 139650191573046) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 15772016811) (lf 12396576851988690042896) (lf 974947)) (node (lf 1237015) (lf 12349513892) (lf 123709622493337) (lf 3227907)) (node (lf 14966579355) (lf 12819292319) (lf 141302345441441) (lf 3244369)) (node (lf 125905424130211) (lf 57729796874249) (lf 128108608659625) (lf 10201096216)))) (node (node (node (node (lf 1597603) (lf 14228357204) (lf 1597603) (lf 1597603)) (lf 88859811084653856798556166) (lf 876623) (lf 1071986469458690218)) (node (node (lf 1695903) (lf 15033172035) (lf 1695903) (lf 1695903)) (lf 7449485359) (lf 981901281160872082) (lf 8523800631)) (node (lf 396334361072549896) (lf 1107986675685179542) (lf 53332555817045) (lf 3178773)) (node (lf 88521223381137) (lf 1153027620231119024) (lf 1876069) (lf 3309935))) (node (node (node (lf 13221798021) (lf 123156577386536) (lf 13221798021) (lf 13221798021)) (lf 26940786647049) (lf 7315529805) (lf 13503516619794991923246)) (node (node (lf 14026940557) (lf 14227767375) (lf 14026940557) (lf 14026940557)) (lf 3288670225) (lf 52232641470535) (lf 17181802716)) (node (lf 87421711769747) (lf 1556650) (lf 14832803997) (lf 3326247)) (node (lf 3422871587) (lf 55531042054213) (lf 61029808365639) (lf 12214919222))) (node (node (node (lf 40134926082057) (lf 139650057355316) (lf 40134926082057) (lf 40134926082057)) (lf 97318121808009) (lf 663631) (lf 17248919785)) (node (node (lf 14161240211) (lf 139652204838996) (lf 14161240211) (lf 14161240211)) (lf 3691405331) (lf 5973401673) (lf 1148553160883421374)) (node (lf 4228128799) (lf 11732696719620923834398) (lf 140202833862815) (lf 3211591)) (node (lf 55528894275619) (lf 1630279) (lf 57731273498697) (lf 15033491552))) (node (node (node (lf 112710479126669) (lf 12885549120) (lf 112710479126669) (lf 112710479126669)) (lf 4094042155) (lf 15101206729) (lf 1007667)) (node (lf 47830836387863) (lf 30239992635415) (lf 123159866671256) (lf 3293443)) (node (lf 1318945) (lf 140200551833775) (lf 9445746396616225063072) (lf 3195229)) (node (lf 125905424130181) (lf 3837319128084159971336) (lf 15638241481) (lf 13892780056))))) (node (node (node (node (node (lf 286725) (lf 126454038577176) (lf 286725) (lf 286725)) (lf 1026919682161262724) (lf 119311039013061) (lf 1925227)) (node (node (lf 385055) (lf 125357211287616) (lf 385055) (lf 385055)) (lf 4093943821) (lf 1728595) (lf 2023651)) (node (lf 84023517438318590189256710) (lf 531454995955236886) (lf 8255152219) (lf 3227913)) (node (lf 53328528744465) (lf 35738356260897) (lf 7181492323) (lf 3277151))) (node (node (node (lf 2483101701) (lf 17046929534) (lf 2483101701) (lf 2483101701)) (lf 127004935774371) (lf 1679555) (lf 15906726117)) (node (node (lf 5435957261) (lf 15436636262) (lf 5435957261) (lf 5435957261)) (lf 11879702699) (lf 414379549934633028) (lf 17114783927)) (node (lf 119309428072601) (lf 106115288719529) (lf 15101305051) (lf 3277079)) (node (lf 123708011454621) (lf 565315) (lf 486445941139210276) (lf 3219847))) (node (node (node (lf 319495) (lf 105565196386356) (lf 319495) (lf 319495)) (lf 468400752277356552) (lf 6241755149) (lf 16040911023)) (node (node (lf 14027071633) (lf 15034081376) (lf 14027071633) (lf 14027071633)) (lf 11879702697) (lf 4353827965996922093590) (lf 69826438225983)) (node (lf 120407194820755) (lf 4362575925) (lf 69825498701915) (lf 3195197)) (node (lf 11476967587) (lf 97926681079912863791333380) (lf 4353900032388126785574) (lf 1597575))) (node (node (node (lf 92919001325701) (lf 12214460470) (lf 92919001325701) (lf 92919001325701)) (lf 8560118005452542083208) (lf 1695943) (lf 1153052362330144976)) (node (node (lf 29138736029701) (lf 125359358771296) (lf 29138736029701) (lf 29138736029701)) (lf 32988906012692) (lf 5973385289) (lf 17249067201)) (node (lf 3468267126628559306774) (lf 17114341567) (lf 53332690051153) (lf 3162443)) (node (lf 55528894308389) (lf 1035941177349128326) (lf 7047258185) (lf 17046683655)))) (node (node (node (node (lf 1204357) (lf 12215091254) (lf 1204357) (lf 1204357)) (lf 56627600613411) (lf 8560226109437932765320) (lf 8255299691)) (node (node (lf 1187975) (lf 13423370312) (lf 1187975) (lf 1187975)) (lf 486415150853947404) (lf 6107619411) (lf 2023543)) (node (lf 100615985504407) (lf 135802102669463) (lf 14967087323) (lf 3244301)) (node (lf 10625756950164884619280) (lf 35738289143840) (lf 15504023779) (lf 3228009))) (node (node (node (lf 4630618117) (lf 11274838056) (lf 4630618117) (lf 4630618117)) (lf 127005875298467) (lf 1925327) (lf 15906676941)) (node (node (lf 3288604689) (lf 13893173320) (lf 3288604689) (lf 3288604689)) (lf 12819226791) (lf 414379549934518292) (lf 8523833435)) (node (lf 972878685320454294) (lf 106115288703129) (lf 15101305045) (lf 3178785)) (node (lf 123708011454609) (lf 1614019) (lf 1062977070778040516) (lf 1277959))) (node (node (node (lf 1368199) (lf 12080242740) (lf 1368199) (lf 1368199)) (lf 128104447402149) (lf 14832738501) (lf 9372022478413690945710)) (node (node (lf 1543675923) (lf 15436734566) (lf 1543675923) (lf 1543675923)) (lf 11879653521) (lf 53332287348821) (lf 572024230268092478)) (node (lf 121506572230797) (lf 35738356211743) (lf 69825498701855) (lf 3244351)) (node (lf 1017906985415508131) (lf 117111478853765) (lf 9076870068535266394278) (lf 1105999))) (node (node (node (lf 110511187435657) (lf 123157516910646) (lf 110511187435657) (lf 110511187435657)) (lf 7181000739) (lf 53331750395977) (lf 1153052362061512880)) (node (node (lf 10182836929063844724740) (lf 139653278580836) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 1507509) (lf 6510288921) (lf 3162371)) (node (lf 14966595743) (lf 140200686117039) (lf 436900846807679008) (lf 3342667)) (node (lf 6778298373) (lf 44535120453641) (lf 13282128667113555558440) (lf 98966247473176)))) (node (node (node (node (lf 1335431) (lf 13423050824) (lf 1335431) (lf 1335431)) (lf 56628540137507) (lf 745549) (lf 15906726059)) (node (node (lf 1302663) (lf 14228676692) (lf 1302663) (lf 1302663)) (lf 1433647) (lf 14698586323) (lf 974903)) (node (lf 18143619751945) (lf 855785096552431766) (lf 14698569883) (lf 3260687)) (node (lf 106113677910169) (lf 106115691389105) (lf 15504007331) (lf 3211631))) (node (node (node (lf 11074084997) (lf 13892911144) (lf 11074084997) (lf 11074084997)) (lf 1384489) (lf 1053962173398220994) (lf 69826438324327)) (node (node (lf 9731940489) (lf 125357748158536) (lf 9731940489) (lf 9731940489)) (lf 4362477615) (lf 118761551708356) (lf 2097388)) (node (lf 1269787) (lf 864792845495894168) (lf 15101304989) (lf 3227943)) (node (lf 2617548835) (lf 1613893) (lf 1062977070777794724) (lf 12080021511))) (node (node (node (lf 40134925950981) (lf 123157382692916) (lf 40134925950981) (lf 40134925950981)) (lf 128105521160359) (lf 14832738445) (lf 16040927409)) (node (node (lf 5570224147) (lf 123159530176596) (lf 5570224147) (lf 5570224147)) (lf 3557187619) (lf 53332287348809) (lf 1153061708850118846)) (node (lf 120956816408716) (lf 69823216672815) (lf 105785658228184424664121374) (lf 3178821)) (node (lf 55528088969251) (lf 7822338331541218279556) (lf 9076870067985174806694) (lf 704519))) (node (node (node (lf 1155085) (lf 12885450816) (lf 1155085) (lf 1155085)) (lf 15771984035) (lf 123709085556937) (lf 974899)) (node (lf 17044108140563) (lf 1499191) (lf 119311307448473) (lf 3252619)) (node (lf 12819095703) (lf 17114325175) (lf 9445746397716005191888) (lf 3342673)) (node (lf 125906229436579) (lf 3837319128084159971396) (lf 15638257865) (lf 13087473688)))) (node (node (node (node (lf 873787397950718084) (lf 1278038) (lf 873787397950718084) (lf 873787397950718084)) (lf 88859811120685952419553286) (lf 876611) (lf 1941613)) (node (node (lf 1695919) (lf 15033983072) (lf 1695919) (lf 1695919)) (lf 4228243499) (lf 1744981) (lf 7986798679)) (node (lf 396334361072533512) (lf 1107989974220062870) (lf 53332555767885) (lf 3195157)) (node (lf 106113677893785) (lf 1153027620231119008) (lf 486445941139456068) (lf 3342703))) (node (node (node (lf 882795696314450053) (lf 125355600674856) (lf 882795696314450053) (lf 882795696314450053)) (lf 216195324652584968) (lf 5436448781) (lf 13503584176538449985582)) (node (node (lf 10805715081) (lf 14228774996) (lf 10805715081) (lf 10805715081)) (lf 4362477585) (lf 47834326425623) (lf 2089087)) (node (lf 10671595675) (lf 1556634) (lf 14832738461) (lf 3195179)) (node (lf 3422904355) (lf 55530236715013) (lf 56631493189671) (lf 12885426183))) (node (node (node (lf 79790579942186610048679940) (lf 105565330604086) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 128105521160357) (lf 647239) (lf 17248919761)) (node (node (lf 115459056910483) (lf 15033172054) (lf 115459056910483) (lf 115459056910483)) (lf 11289650596080848748562) (lf 5973401625) (lf 2105599)) (node (lf 6375612447) (lf 11732696719070564040734) (lf 1008928926708908190) (lf 3227975)) (node (lf 3557105701) (lf 56630687899719) (lf 57731273498665) (lf 15301640199))) (node (node (node (lf 112710479093893) (lf 13893107776) (lf 112710479093893) (lf 112710479093893)) (lf 4093992997) (lf 123709085524113) (lf 811091)) (node (lf 47832447000599) (lf 34638307581975) (lf 123159866572952) (lf 3326211)) (node (lf 35736342749209) (lf 140200551833759) (lf 1859683) (lf 3244381)) (node (lf 125906229436549) (lf 3837319128084159954952) (lf 15638241449) (lf 116558433779736))))) (node (node (node (node (node (lf 286739) (lf 139648178307096) (lf 286739) (lf 286739)) (lf 1026919682362613892) (lf 128107668906181) (lf 7449976939)) (node (node (lf 647199) (lf 126456722931776) (lf 647199) (lf 647199)) (lf 7315365925) (lf 5839167571) (lf 2023635)) (node (lf 84023517546408279781031942) (lf 531458844581478422) (lf 6376087635) (lf 3326217)) (node (lf 53330676293657) (lf 35738356162593) (lf 6913024035) (lf 3318163))) (node (node (node (lf 4630585349) (lf 98967321215016) (lf 4630585349) (lf 4630585349)) (lf 100617059377319) (lf 1794253) (lf 1941739)) (node (node (lf 2214731785) (lf 17046683715) (lf 2214731785) (lf 2214731785)) (lf 11745452199) (lf 414379549934632980) (lf 16577781943)) (node (lf 119309428007049) (lf 106115288719513) (lf 14832853205) (lf 3326231)) (node (lf 106113677861009) (lf 581699) (lf 130307766132933) (lf 3277179))) (node (node (node (lf 581639) (lf 12080144436) (lf 581639) (lf 581639)) (lf 97318121824421) (lf 7315496973) (lf 17114718383)) (node (node (lf 14027202705) (lf 15301640271) (lf 14027202705) (lf 14027202705)) (lf 12953460911) (lf 4353854988144777674774) (lf 572024230805094494)) (node (lf 14698111123) (lf 173727132655668) (lf 53332690034719) (lf 3277117)) (node (lf 15235063971) (lf 117111747322053) (lf 4353927054535982366758) (lf 13422362631))) (node (node (node (lf 110511187370117) (lf 13893025846) (lf 110511187370117) (lf 110511187370117)) (lf 8560118009301034123400) (lf 1827023) (lf 1153052362330144944)) (node (node (lf 46730922074117) (lf 126458870415456) (lf 46730922074117) (lf 46730922074117)) (lf 29140413874196) (lf 5973385241) (lf 2105569)) (node (lf 10805829787) (lf 106115691372719) (lf 53332690051105) (lf 3195211)) (node (lf 55528088969221) (lf 1646665) (lf 7047258153) (lf 17046757502)))) (node (node (node (node (lf 1335429) (lf 12886179904) (lf 1335429) (lf 1335429)) (lf 30239724216359) (lf 8560262138234951729288) (lf 7449960491)) (node (node (lf 1302673) (lf 1695811) (lf 1302673) (lf 1302673)) (lf 486421748326416396) (lf 5839151123) (lf 1040503)) (node (lf 100615985488019) (lf 105015642742935) (lf 14832853203) (lf 3162383)) (node (lf 88521357631641) (lf 292768064666468384) (lf 15772459235) (lf 3178861))) (node (node (node (lf 2483200005) (lf 13087604776) (lf 2483200005) (lf 2483200005)) (lf 127005875364007) (lf 1794243) (lf 1941709)) (node (node (lf 5436088337) (lf 116561655005256) (lf 5436088337) (lf 5436088337)) (lf 16040583343) (lf 121510330785989) (lf 1702429936633856090)) (node (lf 972878684850667656) (lf 101716973658265) (lf 123709890928797) (lf 3211553)) (node (lf 8265006124671624773776) (lf 1630403) (lf 1062977070778040484) (lf 1278087))) (node (node (node (lf 1630343) (lf 13893009460) (lf 1630343) (lf 1630343)) (lf 101716705222823) (lf 15906480325) (lf 17248936173)) (node (node (lf 3422724115) (lf 17046683727) (lf 3422724115) (lf 3422724115)) (lf 12953460881) (lf 48934106603593) (lf 572022031244836926)) (node (lf 87971467575436) (lf 69823350956087) (lf 69825364451415) (lf 3277119)) (node (lf 1351717) (lf 125907571875973) (lf 8781695141208057757862) (lf 1695879))) (node (node (node (lf 110512261177481) (lf 125356540198966) (lf 110512261177481) (lf 110512261177481)) (lf 1342130966160039970) (lf 53331750395921) (lf 1153051262549885104)) (node (node (lf 10182981044251920580612) (lf 139653412798566) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 12349513892) (lf 5973286937) (lf 3187075)) (node (lf 10671579287) (lf 140200686117023) (lf 436899747296051232) (lf 3178833)) (node (lf 55528894275589) (lf 57729796874309) (lf 15638257893) (lf 100065759117336)))) (node (node (node (node (lf 1335443) (lf 1278031) (lf 1335443) (lf 1335443)) (lf 56628540203047) (lf 876621) (lf 16040943787)) (node (node (lf 1433735) (lf 704579) (lf 1433735) (lf 1433735)) (lf 3288719399) (lf 14295916691) (lf 8523800679)) (node (lf 396334361072549908) (lf 1107989974287311014) (lf 999920078253867162) (lf 3293455)) (node (lf 123705863954585) (lf 141300197744825) (lf 15772442787) (lf 3244399))) (node (node (node (lf 11074117765) (lf 116559507521576) (lf 11074117765) (lf 11074117765)) (lf 26940786663461) (lf 5436448837) (lf 69826438324271)) (node (node (lf 10805715085) (lf 126457259802696) (lf 10805715085) (lf 10805715085)) (lf 35737416622121) (lf 120960574963908) (lf 2097372)) (node (lf 155037179559963) (lf 864792845361676440) (lf 14832804045) (lf 3260711)) (node (lf 6644080675) (lf 46734412161093) (lf 1892455) (lf 12080701492))) (node (node (node (lf 22541666230281) (lf 125356405981236) (lf 22541666230281) (lf 22541666230281)) (lf 128104447402121) (lf 15906480269) (lf 17248936145)) (node (node (lf 3025491222364862709779) (lf 125358553464916) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 3557187603) (lf 6510288983) (lf 1153061708849987774)) (node (lf 120957017759884) (lf 69823216672799) (lf 105785658223678075989245982) (lf 3195205)) (node (lf 3557072931) (lf 8412634141899923931268) (lf 1908841) (lf 1106006))) (node (node (node (lf 1207006482650996740) (lf 13087801408) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 128654538793122) (lf 14027432137) (lf 1007715)) (node (lf 30238247673875) (lf 34638307680295) (lf 123709622395033) (lf 3260675)) (node (lf 14966579351) (lf 17114325167) (lf 9445746397716005126304) (lf 3293523)) (node (lf 99517145063557) (lf 3246987285079943315464) (lf 15638257833) (lf 109961363914776)))) (node (node (node (node (lf 1089541) (lf 15033663584) (lf 1089541) (lf 1089541)) (lf 88859811120685952352403462) (lf 876635) (lf 7315742821)) (node (node (lf 927837191354318982) (lf 15301640259) (lf 927837191354318982) (lf 927837191354318982)) (lf 4228243495) (lf 51132995624981) (lf 7986798647)) (node (lf 88520954929289) (lf 106115288719541) (lf 12839366271999406669900) (lf 3277077)) (node (lf 123705863938201) (lf 1153027620231053472) (lf 486445941139456036) (lf 3252619))) (node (node (node (lf 1105927) (lf 126455112319016) (lf 1105927) (lf 1105927)) (lf 468400752277372964) (lf 6241755205) (lf 16040943847)) (node (node (lf 11879456905) (lf 704591) (lf 11879456905) (lf 11879456905)) (lf 35737416572945) (lf 52232641372183) (lf 69827243663455)) (node (lf 10537361555) (lf 12752076954) (lf 8265136760400524181660) (lf 3309867)) (node (lf 6644129827) (lf 55531042086981) (lf 61029808136231) (lf 12886007872))) (node (node (node (lf 79791760533807327459983364) (lf 12214362166) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 6789194545579406164104) (lf 778319) (lf 17248919729)) (node (node (lf 29138736029715) (lf 15301640278) (lf 29138736029715) (lf 29138736029715)) (lf 1482805) (lf 53332287332425) (lf 17249067233)) (node (lf 4228112407) (lf 12953575607) (lf 1144037465621381278) (lf 3260743)) (node (lf 2751766533) (lf 98530627489893313900199942) (lf 7047274569) (lf 15301927012))) (node (node (node (lf 112159850864772) (lf 116561118134336) (lf 112159850864772) (lf 112159850864772)) (lf 4094042149) (lf 14027399313) (lf 811059)) (node (lf 47832446984211) (lf 279253416822489110) (lf 1794139) (lf 3350935)) (node (lf 53328528793625) (lf 9371810785588483047582) (lf 6913040483) (lf 3277149)) (node (lf 810740302977712260) (lf 114912455614661) (lf 128108474212521) (lf 10201251864))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 11275567144) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1368103) (lf 8560262142083443769540) (lf 7315742763)) (node (node (lf 647215) (lf 139650862661696) (lf 647215) (lf 647215)) (lf 270242368740163596) (lf 6107603027) (lf 1859795)) (node (lf 87421443301523) (lf 105015777091735) (lf 8255168603) (lf 3178765)) (node (lf 53330676293649) (lf 35738221944865) (lf 7181459491) (lf 3342687))) (node (node (node (lf 1409392645) (lf 100066832859176) (lf 1409392645) (lf 1409392645)) (lf 127005338443943) (lf 1925325) (lf 15906726117)) (node (node (lf 3288473609) (lf 17047249022) (lf 3288473609) (lf 3288473609)) (lf 12819226795) (lf 396363501956268052) (lf 139654554501302)) (node (lf 828750302635278472) (lf 101717107875993) (lf 121510733455517) (lf 3195163)) (node (lf 123705863905425) (lf 680003) (lf 128108474179749) (lf 10200743943))) (node (node (node (lf 1122439) (lf 13087703092) (lf 1122439) (lf 1122439)) (lf 101716168335525) (lf 14027432133) (lf 140203773485287)) (node (node (lf 7674638256168252833928) (lf 15302516836) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 106114751733905) (lf 4353854987594686316566) (lf 572024230805094462)) (node (lf 981871590655615122) (lf 1564735) (lf 69825498701911) (lf 3326269)) (node (lf 11476983971) (lf 125907840344261) (lf 4353927053985891008550) (lf 13422878792))) (node (node (node (lf 110512261111941) (lf 116560447045686) (lf 110512261111941) (lf 110512261111941)) (lf 8560118009301034107016) (lf 1958095) (lf 1071986469257216176)) (node (node (lf 46732801155093) (lf 139653010145376) (lf 46732801155093) (lf 46732801155093)) (lf 32988905898004) (lf 6510288969) (lf 2105537)) (node (lf 10805829783) (lf 106115691372703) (lf 436900847076180048) (lf 3244363)) (node (lf 3557072901) (lf 44535120453701) (lf 57731139051561) (lf 10470227992)))) (node (node (node (node (lf 1597573) (lf 1278019) (lf 1597573) (lf 1597573)) (lf 56628003282983) (lf 8560262142083443769480) (lf 4501501009324950700074)) (node (node (lf 1433745) (lf 1597519) (lf 1433745) (lf 1433745)) (lf 486421747923714060) (lf 6107586579) (lf 974951)) (node (lf 711652314142883974) (lf 135802505322647) (lf 14832853147) (lf 3211535)) (node (lf 106113677910173) (lf 35738289045536) (lf 15369789603) (lf 3195245))) (node (node (node (lf 4630683653) (lf 109962437656616) (lf 4630683653) (lf 4630683653)) (lf 6715398561535624495238) (lf 1925315) (lf 15906676941)) (node (node (lf 5436219409) (lf 13422477384) (lf 5436219409) (lf 5436219409)) (lf 1450033) (lf 990910679573217476) (lf 17248919773)) (node (lf 7969822190145161576584) (lf 106115288604825) (lf 15101305037) (lf 3244321)) (node (lf 8265006124671624741008) (lf 1728707) (lf 1044961022799544484) (lf 11274616839))) (node (node (node (lf 1122313) (lf 116560312827956) (lf 1122313) (lf 1122313)) (lf 97318121824393) (lf 13758931085) (lf 16040960177)) (node (node (lf 5570207763) (lf 17047347326) (lf 5570207763) (lf 5570207763)) (lf 864788446912512144) (lf 5973401685) (lf 141304358887615)) (node (lf 120957017759898) (lf 69823350956079) (lf 69825364418591) (lf 3326271)) (node (lf 2751766563) (lf 125908377247941) (lf 9076843046387410583718) (lf 14227767303))) (node (node (node (lf 110512261243017) (lf 126456051843126) (lf 110512261243017) (lf 110512261243017)) (lf 11745452195) (lf 53331750363153) (lf 1007735)) (node (lf 10182981059645083369476) (lf 1482916) (lf 123709622493385) (lf 3195139)) (node (lf 12819095707) (lf 12819292335) (lf 123710025212065) (lf 3211601)) (node (lf 99517145063587) (lf 44535120437257) (lf 128108608659657) (lf 105563317338136)))) (node (node (node (node (lf 1597587) (lf 1695900) (lf 1597587) (lf 1597587)) (lf 88858040197222780681601030) (lf 745551) (lf 15772442795)) (node (node (lf 1433759) (lf 1597526) (lf 1433759) (lf 1433759)) (lf 4228259887) (lf 14698569875) (lf 8523800663)) (node (lf 396330512580509704) (lf 1107989974287310998) (lf 1810525) (lf 3326223)) (node (lf 123708011454623) (lf 141300197695649) (lf 8634112179769926238370) (lf 3285391))) (node (node (node (lf 13221601413) (lf 11274993704) (lf 13221601413) (lf 13221601413)) (lf 57727649128487) (lf 6241787981) (lf 69826438291503)) (node (node (lf 11879456909) (lf 139651399532616) (lf 11879456909) (lf 11879456909)) (lf 4362477609) (lf 120960776315076) (lf 1933532)) (node (lf 155037179535378) (lf 12819194011) (lf 121510330736797) (lf 3309863)) (node (lf 2886000675) (lf 55530505183301) (lf 57731273252903) (lf 12214255623))) (node (node (node (lf 40134926016521) (lf 126455917625396) (lf 40134926016521) (lf 40134926016521)) (lf 101716705222821) (lf 1695823) (lf 17248936113)) (node (node (lf 10403111059) (lf 126458065109076) (lf 10403111059) (lf 10403111059)) (lf 3691405347) (lf 53332287348761) (lf 1153061708313116862)) (node (lf 2214846487) (lf 11732417495893667069982) (lf 140202833862875) (lf 3227973)) (node (lf 6778298403) (lf 8412670172895966150788) (lf 7047274597) (lf 15033171975))) (node (node (node (lf 86321394720901) (lf 109964048269376) (lf 86321394720901) (lf 86321394720901)) (lf 3288686629) (lf 14027432081) (lf 1007699)) (node (lf 30238650343447) (lf 34638307680279) (lf 123159866671304) (lf 3285391)) (node (lf 14966841503) (lf 17114325151) (lf 9445746397715736690848) (lf 3178845)) (node (lf 125906229469349) (lf 3837319124235667931144) (lf 128108608430249) (lf 10201194520)))) (node (node (node (node (lf 872488965) (lf 15302099044) (lf 872488965) (lf 872488965)) (lf 96218610196643) (lf 12175328519692063703106) (lf 7315693645)) (node (node (lf 1187857) (lf 15302418532) (lf 1187857) (lf 1187857)) (lf 7449468967) (lf 46734814781461) (lf 7986667575)) (node (lf 119307817394327) (lf 101717107974313) (lf 1567305453124927564) (lf 3211543)) (node (lf 106113677893777) (lf 1153027619828400288) (lf 468429893160960036) (lf 3187075))) (node (node (node (lf 73735) (lf 139649252048936) (lf 73735) (lf 73735)) (lf 468396903785332744) (lf 7315497029) (lf 17114718443)) (node (node (lf 14026940553) (lf 1695830) (lf 14026940553) (lf 14026940553)) (lf 11215908654132681310224) (lf 4353854988144777773126) (lf 69827243663423)) (node (lf 14698127515) (lf 1392794) (lf 1826911) (lf 3178801)) (node (lf 3615787041520735256611) (lf 55531042021381) (lf 4353927054535982596166) (lf 1597447))) (node (node (node (lf 79791760605864921497911300) (lf 13087719478) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 8560118009301034123428) (lf 909391) (lf 17248886993)) (node (node (lf 46730922074131) (lf 15435874390) (lf 46730922074131) (lf 46730922074131)) (lf 33538661720085) (lf 6510288981) (lf 17249067201)) (node (lf 6375596055) (lf 12953575599) (lf 1144036915530023070) (lf 3293511)) (node (lf 6778331173) (lf 98531217785703672605851654) (lf 7047274537) (lf 15435874311))) (node (node (node (lf 253969) (lf 12885606464) (lf 253969) (lf 253969)) (lf 7315267621) (lf 15101206673) (lf 679987)) (node (lf 47832447049751) (lf 531458844581576742) (lf 6376104027) (lf 3178761)) (node (lf 53330676293663) (lf 1581121) (lf 7181475939) (lf 3342685)) (node (lf 1026919682362613922) (lf 119310502125765) (lf 15638012073) (lf 123155503644696))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x23be43484d510d5 0x23c646884d511a5 0x23ce26a84eb0ff9 0x23d646d84d91161) (w 0x23d426a84e7115d 0x130433f830091eb 0x3fc2a4834b11ef 0x14a429d843291f3)) (q (w 0x3ec26b84c291f7 0x19f417f48fd8d3e 0x6a47fc2110b82 0x70c13a842f885e) (w 0x17d411482649203 0x7bc0fa801a9207 0x6840c8809c920b 0x241e28b84b48323))) (q (q (w 0x21221bbc3770139 0x1bf437d490985de 0xb2c33546fb800e 0x1e743b3490b88fe) (w 0x2436003841f0de2 0x7a4484490f877a 0x22cc2be859d039a 0x22d4359861b0c52)) (q (w 0x1202484c6d10d42 0x111c16583d30a56 0x1ac4332866303f2 0x20bc31485ad0b56) (w 0x17542eb85df1166 0x1a0c35088b51212 0x2426455888b0da2 0xb8a47dc8fb1025)))) (q (q (q (w 0x222c47d491185a2 0x242431f86b51156 0x1c37986f091f7 0xb441b988608de3) (w 0x1bbc3d1870e8de7 0x802484c0070112 0x1672489c00b002a 0x245e2be891583be)) (q (w 0xe2a48cc4970d11 0x78c170491b830a 0x247e1b986d4923b 0xbfa47fc69d11fd) (w 0x7a417049218422 0x24960ed82e09247 0x1bf604486fd0e2d 0xcb417847178ec2))) (q (q (w 0x24a619b814c924f 0xc0a495c5fb1165 0x24b634e85c10cfa 0x17c386879f0dfd) (w 0x7342d6492f8112 0xabc329864f047a 0x24c62ef88b48c9f 0x12c2499c1f705d9)) (q (w 0x136c4574935892a 0x24e610885c0926f 0x15a249dc5390d6d 0xd341c4493d8a8e) (w 0x250629c86b4927f 0x1d924a1c52d0961 0x22420f870f0f46 0x1cd63cb8734928b))))) (q (q (q (q (w 0x251e195832d1051 0x238a495c92b105d 0x24124a4c8830352 0x36a482c88b0f8e) (w 0x22ec04e494b892a 0x11e4207494d8fa2 0x224e449801a929f 0x2546196832f1085)) (q (w 0x1c9a39dc7a30e75 0x121425347278f46 0x12ca4aac4cf12a7 0x111c1eb49578d0e) (w 0x12c2223c40f081a 0x7bc17449598926 0x257619682ea92b7 0x99c13281c10405))) (q (q (w 0x257e0b4809c8407 0x2724b0c2210625 0xb44172436186c2 0xeac1d6840c92c7) (w 0x167a4b3c01b12cb 0x16ba4b4c57d0bae 0x1e5c3ae496b8792 0x1b4a4b6c7230ebb)) (q (w 0x8a4131496f8c82 0x113422586b092e3 0x25d631485ac92e7 0x98a4bbc58b0b55) (w 0xa9c04e497983e2 0x25f6112809c92f7 0x25fe13281c104cd 0x13d42bc49818bfe)))) (q (q (q (w 0x260e299819d08f2 0x9b24c2c6870961 0x181e14382910c0e 0x261e112836f0625) (w 0x25ea4c4c373062d 0x25ee19d833f02d2 0x151c364498b82ca 0xd7e1af8360931b)) (q (w 0xd8609d83710675 0xdda4c7c6291105 0xb241cf437786ea 0x264e2fb88849323) (w 0x16b24cac765083d 0x1b9435a49978b1e 0x266e09e894a9333 0x267635a85330fcd))) (q (q (w 0x16aa4cfc6df0d65 0x1b9446949a18792 0x19cc33c86c89347 0x1b3433786ca934b) (w 0xb8c33f84a68d97 0xfdc05483f28d9b 0x26a624284c0934f 0x26ae30286090b35)) (q (w 0x26b605380a5071d 0x144619d85110db1 0x26be1f185f707c1 0x16724d8c7a30ddd) (w 0x1d8c20f49b38afa 0xb1404e46ed8dda 0xf2c20642c5859a 0x16342d5406580ca)))))) (q (q (q (q (q (w 0xb0c04e47638c46 0x26de24984ae936b 0x26e631e85910b91 0x1ac24ddc6250cc5) (w 0xf442d749bd8c52 0xf2440949bf83f2 0xf242f785ae9383 0x124c25a49c38b16)) (q (w 0x1bac3cf8718938b 0x272076c00701da 0x27260b589c78182 0x1d3638987970e99) (w 0xba21adc08906b6 0x184c21949cb8656 0x3410249cd88a2 0xd7419d41ff83fe))) (q (q (w 0x273e07382e6840b 0x51a4e2c5251389 0x1a241a0849302da 0x274e1a1893e93a3) (w 0x27562ed82110479 0x275e02080430605 0x16ba490c69d1241 0x13b408b49d9879a)) (q (w 0x1b9447349db80b2 0x277e10885c293bb 0x1bde20f86f70ed1 0x77412147698efa) (w 0x278e110831493c3 0x5524f2c5ff0cd9 0x279e0cd86b908aa 0x129a4f4c0e705c9)))) (q (q (q (w 0x1a3c47649eb81ce 0x27be1a3831493db 0x254a4f8c3b90955 0x13744f849f38772) (w 0x167c33d84a693e3 0x13840c2811493eb 0x27e6103823c93ef 0x107a4fdc57d0b35)) (q (w 0x1a4c43847678ece 0x27fe2f685ac93fb 0xba2500c2b70485 0x28160fb8a038652) (w 0x281e1e385f90b55 0xc52504c4850949 0x7a44b44a0b8452 0x283e15b8390941b))) (q (q (w 0x170a387c70f0111 0x1a7c1804a1187b6 0x19fc2524a1381f6 0x27ea50bc2e5142b) (w 0x78c4b149fb8772 0x3dc07a89089433 0x287633b84a49437 0x287e2c185851219)) (q (w 0x199a510c0e70235 0xaac4af4a238c2a 0xfe24afc319062e 0x13bc25b4a2588de) (w 0x149428a4a278a5a 0xc5c128831a9453 0x28ae29c84b084a3 0x1ada516c2d10605))))) (q (q (q (q (w 0x81c18d4a2f8c36 0x1dae3b5841e9463 0x1ac2519c4fb096d 0x14344e64a358c5a) (w 0x14361d786b50d66 0x273635086410b91 0x130a381c79d0e05 0xecc2514a3781e2)) (q (w 0x28ee03782649473 0x1a3abc79d0ead 0x12fa375c79f0dd6 0x99251ec48b0a82) (w 0x53a51fc2cb00da 0x7e42d64a41827a 0x291630a82749487 0x273250aca1505c5))) (q (q (w 0xb1c1cf49cd8b16 0x291e24284c2858f 0x19aa524c3630739 0x2642525c46708c2) (w 0x16342d64991865e 0x293e2fd8a4d8c46 0x29461bc837b0139 0x76c529c2d105c1)) (q (w 0x24c6498882e94ab 0x24c42f485dd1079 0x295e1b186d69263 0x29660f481db1075) (w 0x296e1b383650139 0x27b252ec0f10981 0x42409349ed8d1a 0xc941ae839a94bf)))) (q (q (q (w 0xc54085897c94c3 0x127c2cf497d862e 0x78c172449f8cf6 0x121426784a294c7) (w 0x299e168891c94cb 0x19aa534c1790739 0xf5a535c5f30c82 0xd7c1ce43d78756)) (q (w 0x29be16882fe94db 0x29c6348869310d1 0x236a539c50f0675 0x248253ac4df099e) (w 0x7341304a7785a2 0x137c27287fe94f3 0x27f634689fc94f7 0x1c4a53ec4bd0b85))) (q (q (w 0x1d3404447138f2e 0x13c094474d86b2 0x1c343cf872a94ff 0x2a0604481890e57) (w 0x2a0e2b383e7097d 0x16aa395c72b0111 0xcea542c58b0bda 0x2a1e1b182c50276)) (q (w 0x2512544c49f0945 0x20ca545c54f0a9a 0x2a1c5244a8d8bf6 0x2a1e30983389493) (w 0x2002547c0e7142d 0xc4a548c7e903c6 0x274549c0490096 0x2a5e2f28882952b))))))) (q (q (q (q (q (q (w 0x12c3f286a30635 0x13945474a998092 0x2a6e28586d4951f 0x18e43b287a30f25) (w 0x19f4172441f883e 0x19f42ce47658b3a 0x2a7e07382e2953b 0xfca550c3b90b45)) (q (w 0x18c42e04aa38772 0x2a9e108823e954b 0x16c2377c6ef000d 0x7843784aa98d06) (w 0x1b62555c2d505a6 0x26c438f4aad8d46 0x1c4c04449b1800e 0x1302557c7230e27))) (q (q (w 0x1702558c48501f6 0xaa45224ab38afa 0x192e233864a948b 0xf8a1f0c3ad07c1) (w 0x11942ae43e3875a 0x156e232855a8abb 0x165a2afc4650abd 0xeac1ea45978762)) (q (w 0x12661d7849887ab 0x8ba478ca7511e1 0x12c118422f8096 0x43e024810e8463) (w 0x1c2240c4610901 0xeac1e94071808e 0x272623289c887a7 0x40a53ac3731559)))) (q (q (q (w 0x10408241038082 0xf7602283dc820b 0x16a1efc04507bd 0xfc02e405b807e) (w 0x17e01f805e80bb 0x154a1e0c3a30781 0x11742a8455388ba 0x155622e85548aa3)) (q (w 0xf0a31cc45f0c71 0x116423843c38746 0x18ee22f863a88e3 0x12422c4c3a90b11) (w 0x10c10d4491874e 0x86602182188437 0x85a080c0410201 0x10c10e42178086))) (q (q (w 0x26be1d689ae843b 0x1924d9c5d71365 0x124c514406589e6 0x28fe2ff8a3e9453) (w 0x28824f3c53b13cd 0x13445584a2189ca 0x24be01f892e955b 0x111a48bc5db122d)) (q (w 0x2644c5444792ca 0x262e2678a0892cb 0x107a504c3a9143d 0x1a7c47c441f88be) (w 0x286e0208a1a91f3 0x2a0a4bec32712f9 0x1bd40034a1f89a6 0x1e37c80068deb))))) (q (q (q (q (w 0x22237cc7110111 0x1c54044470d8e1a 0xb6e3a082da8113 0x1622248c7750921) (w 0x1e8435645898f12 0x1ab63d286ac8e23 0x1c22386c79f0e19 0x1e8c38d47098f46)) (q (w 0x1c6e3d187428e2b 0x1de23a0c7a30ea9 0x1e8c3c747438f46 0x1bbe3d186ee8eab) (w 0x16223bac7a31329 0x1e8c38845898f46 0x1d6e3ce875a8e23 0x1cca390c79d0e41))) (q (q (w 0x1e743c547338f3a 0x1bd63cb86f48ef3 0x1a3afc7850ebd 0x1e1404440078f0a) (w 0x12463c284908113 0x1c92382c7510e09 0x1d4439447258ea2 0x1ce63a887388e53)) (q (w 0x1d3a3a3c7510e8d 0xec400d474f8ea2 0xeae1d5801a8763 0x6a211c4230035) (w 0xe8400d43af875e 0xeb61d6801a8743 0x6a216c42d0035 0x223c00d47518f7e)))) (q (q (q (w 0x1e26445801a8f0b 0x6a3c5c82d0035 0x227c00d478f914e 0x1e76408801a8f2f) (w 0x6a3cfc8a30035 0x211c00d47a1912e 0x1e9643a801a8f47 0x6a3dfc85f0035)) (q (w 0x226c00d47f38fe6 0x5e00b84328037 0x10ca007c00f0865 0x1f0c21940198032) (w 0xf761d283dc8867 0xf721efc3a507bd 0x116c1ef43dd88b6 0xf8623183e087bf))) (q (q (w 0xe821f1c46307c5 0x1341d643a18f82 0x1d4601e8750875b 0x10ca3c2c7cb0f09) (w 0x118c4d744338f9a 0x1e263e387888f87 0x1e3a3c5c7b10f15 0x1f743cb478f8fca)) (q (w 0x1e763d6879c8f2f 0x1e823cfc7e10f3d 0x1f4444947a18faa 0x1e8e3da87a28f5b) (w 0x1efa3d2c7bd0f49 0x1ea43f947bf8f72 0x6e3ec801a8f9b 0x25923e8c69f1559)))))) (q (q (q (q (q (w 0x1b8c52447f38126 0x20b61d584b49023 0x10b2423c0170f59 0x1a0c2e8485f828a) (w 0xb4418045cd8b9a 0x201c0f1881e8ba3 0x41c0a080da90eb 0xdcc19c4107892a)) (q (w 0x223e42f833a9117 0x224e228844d0969 0x225e16982d50de1 0x226e035847d018d) (w 0x227e26c84ed0ff9 0x227e44f89370fe9 0x228e47384d511c1 0x23cc46d84db0ffd))) (q (q (w 0x22ac27388c2914f 0x261c034809c91e7 0x24de0848107024e 0xe861d087851211) (w 0x259632385910c31 0x226446087d71211 0x20c44158908932b 0x238c2f28838935f)) (q (w 0x2a0e0ef82429493 0x2ab610481cf047d 0x1e72423c019108d 0xa42558c019002e) (w 0x1e6431c429180e6 0x3c3d24ab58112 0x1e8a55bc019002e 0x2ae600c8017001e)))) (q (q (q (w 0x1e5a55dc4890949 0x60c08d4abd802e 0x152c4a24abf80aa 0x1cc0aa4ac18a86) (w 0x2b160e286889587 0x2b1e2f383b913e9 0xf7a564c57d0b85 0x2b3637c8acb8eb6)) (q (w 0x2b024c6c6971319 0x1daa567c46f08d6 0x1bec568c5190a36 0x2b561dc859e95a7) (w 0x2b5e07080e91219 0x8c256cc98d10d1 0x5c3df42ab8556 0x2b6e4328019001e))) (q (q (w 0x2ae256ec1851039 0x186c48a4ab9909a 0x18bc3138ab895bf 0x11c4376876c95c3) (w 0x15f42ed859c95c7 0xd3c1a886f895cb 0x2ba62a5810495cf 0x2bae1ec86310b91)) (q (w 0x2bb6020803f022d 0x2ada558c00f1561 0x3c4234ab790f6 0x2bbe31386b6908f) (w 0x8f42bd82070b95 0x17bc2d54af18b3a 0x146425243c7878e 0x1ccc10e4af3890e))))) (q (q (q (q (w 0xd9e1b382c4843b 0x3c00c80170f15 0x10142d64af59066 0x117c22e86c495ef) (w 0x5640ad86c895f3 0x129c21e83c295f7 0x1d4c3778489094a 0x41257ec70d0e1e)) (q (w 0x12142448aff9362 0x14642a185089603 0x151c0824b03890e 0x121c27f84a4960b) (w 0x1b9c36d8886960f 0x2c2e37288c09613 0x129a586c2af0479 0x147a587c3a70746))) (q (q (w 0x12144aa84a5087a 0x1c4c3bb87830aa2 0x147a2a8cb070e1a 0x129a28fc6f70efa) (w 0x25523bbc4a5087a 0x11742b54b118786 0xec43444b1388b2 0x14408d4b15875e)) (q (w 0x2c6636d88cc962f 0x2c6e21b84350955 0xbaa4eec6db13b9 0xfc08c4b1d863a) (w 0x16142e14b1f8082 0x2c8e28c85689643 0x2c9611e80230481 0x129428fc7770a3d)))) (q (q (q (w 0x60408d4b27960e 0x1bc45734b2980aa 0x28c61a38a309657 0xba2596c15d0229) (w 0x74c2ce4b2f863a 0x2cce0f187649663 0x2cd61aa83530e1d 0x207a59bc1850721)) (q (w 0x1a444d44b398c52 0x2cf631488549677 0x18b400c800f1579 0x18b455b4abd918e) (w 0x2d0615c8242967f 0x211a55ec6291579 0x3cc08a48479176 0x902079c4e501be))) (q (q (w 0x111403a4b43853e 0xf4a5a2c289050e 0x60437c4b478bf2 0x73c104823c9693) (w 0x278602889e09697 0xe6a5a6cb4b0de2 0xd9e18e839f06ce 0x231444e87db1289)) (q (w 0x2bb45878944969f 0x2cc62c08b3095db 0x128a5a8c9d70f6d 0x159a5a9c3a70746) (w 0xfe25aac45908ba 0x1da428e4b5780b2 0x2d6627688ac8ed3 0x2d6e0be80f70231)))))))) (q (q (q (q (q (q (q (w 0x46a31ac6350d8d 0x7944fa4b5d8156 0x8ac2e54b5f877e 0x17cc5b0c6a50b26) (w 0xad41a7838896c7 0x2d9e15b8b3696cb 0x25125b4c2fb0481 0x1bc25b5c7ab101e)) (q (w 0x170a5b6c7670b02 0xa6411e4b6f8cf6 0x57c2b44b71853e 0xb643404b7382ae) (w 0x2dde2bf891496eb 0x254a5bcc6090d01 0x19ec251495389a2 0xed44a24b7b8b36))) (q (q (w 0xed626e84ab15e6 0x1a5c25f8aeb0d89 0x1a5c2a386c495d7 0x2dfe31885be96fb) (w 0x2e061a686990d91 0x16ba324c6490da5 0x277a5c1c3c912ae 0x19f449049df8d3a)) (q (w 0x27524efc5e113be 0x1d043804b8583be 0xb643774b878782 0x12344864b8985ae) (w 0xc8418c4b8b8916 0x2dde30e8b76971b 0x16fc107871707b9 0x1d6c3b347178b82)))) (q (q (q (w 0xc025c8c3dd171f 0x26d25c9c2d1069a 0x71c13a49b58596 0x2e5e09e833a972b) (w 0x2e525ccc1ed05c9 0x1d641ee4b95854a 0x5fc1c54b9b8dde 0x12ca5cfc34b173b)) (q (w 0x17ec4ba4ba189e6 0x12d42d486b692eb 0x2e962c585ce9747 0x1aca5bfcb7f0da1) (w 0xf6c4ef4ba78c52 0x2e1615b8b8493bf 0xe3a163c19f058d 0xf6c2df4ba9830a))) (q (q (w 0x2eb601c83d29757 0x2b5e28c851b15ad 0x2b925d7c3d90989 0x19fc2604ae583c6) (w 0x3ec26b8a131763 0x2ed635586c49767 0x1a225dbc5250961 0x19ec2df4bb98b22)) (q (w 0x2ef644b82e49777 0x4025dfc6ab1289 0x269417f4bc181a2 0x2f1624284be9787) (w 0x1d25dfc6a9177d 0x16aa5e3c70d0e0e 0x18bc1e94bad975a 0x2f262c785af0b5a))))) (q (q (q (q (w 0x1ada5e5c1cd05dd 0xc6a5e6c6b50cb2 0x1a025e7c6a50456 0xf7c51e4bd18c16) (w 0x2f56065810097a7 0x17125ebc46b1289 0x2aac1714bd9840e 0xd444a24aab85ce)) (q (w 0xf2425b4bdb869e 0x2f7e0f185a297bb 0xb8a5f0ca9d05c1 0x1be4377889701ba) (w 0x38c44b4be38e1e 0x12c25f2c2e705c2 0x14fc5bf4be78a2e 0x15242a0894496ff))) (q (q (w 0x2fae0c3839097d3 0x61c4a24bed857a 0xe241c88b9f0692 0xbfc11a82e097df) (w 0x29ba11ac2d10712 0x8445f8c34d0d32 0x2da65b4811897e7 0x2fd606f80e50ddd)) (q (w 0x1c3a5fbc3db148d 0x8244844bf99712 0x1e042a94bfb841a 0x2ff61ed84c48aa7) (w 0x12fa5ffc1d517c5 0x2dbc25f4c0187b6 0x2a4052856a9807 0x1b440bb86d2980b)))) (q (q (q (w 0x2732603c6410d42 0x114c03e49cd8bda 0x272604c14f029a 0x16442e54c0b831e) (w 0x67c6054c0d8c7a 0x303e31686b69817 0x19f42cf4c118a76 0x19f448e4c1385c2)) (q (w 0x1b6c350896e923b 0x1a94193831492df 0xa542e04c158452 0x58437c4c178532) (w 0xa5c2b68569015e 0x4b40b389b49833 0xc9c11482650262 0x4c40b3812c9837))) (q (q (w 0x25c6193897082cf 0x307637587530781 0x307e30d85170d71 0x166a5b6c57f16d9) (w 0xb92610c4a70cf6 0x308e0f182d501ba 0x46a612c32b05d5 0x271a274c05909d2)) (q (w 0x1a9411849c782ca 0x19d43624c27845e 0xf6c34b85470b7e 0x205e40b8ab09853) (w 0x7e40f883ad0b9d 0x2f41314ab18b16 0x132c41b40bd84be 0x12da615c8351072)))))) (q (q (q (q (q (w 0x5b40874c2d89e6 0x30be036826682db 0x12a61d383a30951 0x30c623384650da1) (w 0xe62619c6450da5 0x12c1324c3586ba 0xa9c13a4c37808e 0x30ee31885cc9873)) (q (w 0x11c261ec44d07ad 0x145c35a4c3f8eda 0x310e52286d89883 0x31160f781f50f1d) (w 0x19c623c1f904cd 0xd3c31b86c69893 0x35c0b64c4b8d2a 0x5b60ea86f081af))) (q (q (w 0x313603383cd0815 0x12d2627cb6f0985 0xc52628c9bf0d0e 0xc62629c22506f2) (w 0xf5262ac0490096 0x315e25984b10896 0x163429b8527001d 0x31464df83d118a2)) (q (w 0x31660f781f5075d 0xc5262dc3730da5 0x12fa62ec31902e6 0x317e2a3898d0cee) (w 0x2842630c46f07f5 0x15aa508c5d90afa 0x61c2b64c6388de 0x195c12f4c6588de)))) (q (q (q (w 0x2b22633c2290b9a 0xb046054ac98bb2 0x1ae2634c3990736 0xdbc18a4c6b8a76) (w 0x1341f04c6d844a 0x31be31386b287c3 0x296a5d2c5f11749 0x16aa163cc69058e)) (q (w 0x150c5c84a5b8bfa 0xd7418a4b918a8e 0x8a43528ba498d3 0x31ce34185ac98e3) (w 0xcfa5ddcbbb0985 0x2c218888f1872 0x9d20a2c145002a 0x17642ce488f8386))) (q (q (w 0x1a144a14c398afa 0x6400b878e98eb 0x7b42cf4c77919e 0x8407641ed8776) (w 0x31ee0fa82ec98f3 0x2b562be85d915a9 0x2fe602a805117f1 0x31da63ec1c70461)) (q (w 0x186263bc8cf001e 0xf8a63fc2a7055a 0x1343e143e3809a 0x2a163148a848f87) (w 0x1fca63ac4f118e9 0x133c59d47f3811a 0x281e3158a069677 0x2c0a1e3c58b078d))))) (q (q (q (q (w 0x162c4ff4b038d56 0x314e3518c5293ff 0x3132624c5fd1891 0x17644fd4c4d8bfa) (w 0x320637386b493f7 0x257a558c5f11561 0x1ebc4d7495f98aa 0x2dae40a8b6a935f)) (q (w 0x2e2a580c0411601 0x345e44b8b874e 0x30761d18c1c9793 0x2e42163c323058d) (w 0x1a6c5dd4b9188ba 0x2b0622e8ac09777 0x24da1d0c7510741 0x11745454937864e))) (q (q (w 0x2ece34f8bb29517 0x23da5fdc04317f5 0x11745f448f78d3e 0x317e34b8c5e97d3) (w 0x2fe2567c45d159d 0x17d460d4bf9807e 0x30665898c189837 0x1542593c45d164d)) (q (w 0x12a41da455188ba 0x12a65878afc876b 0x2bf623184670b99 0x320e025804d0b99) (w 0x2c020a2c0110289 0xe945c84b01874e 0x24de00889369723 0x1672587cb0f164d)))) (q (q (q (w 0x321630d8b2783d2 0x255e1e484f312ad 0x1452343c6870b55 0x4fc0a94c87827e) (w 0x1a6634c8b929913 0x2482541c5e71505 0x1cac0c54b93934a 0x17438287608e57)) (q (w 0x151c25f8c0507be 0x7840e886f09917 0x323e02c8118991b 0x3246475834d10d9) (w 0x1aca520c19d1481 0x189456d4c938c4a 0x1ad264bc529192b 0x32c08c4c998a52))) (q (q (w 0x327609f833a9937 0x1b9c3598451192d 0x327e31185b0992f 0x16c42d6844b168d) (w 0x2d1e04487988b63 0x32860c180550231 0x328e36482a10d89 0x3296371863f0dad)) (q (w 0x53a653c6250d71 0x32ae64b8ca98276 0x29b2656c13f15b5 0x219465582c50dce) (w 0x7cc1774a6d8f72 0x32be0f482e69957 0x19a20a8c13f02a1 0x329c6564cb18c7e))))))) (q (q (q (q (q (q (w 0x55403c814f0dce 0x1a1a536ca6d192e 0x1a1e25a8a330bf2 0xe62656c2eb1081) (w 0xe5c35a4cb38dce 0xb146598a6d192e 0x29b443287b9031e 0xe5e5c885be831f)) (q (w 0x29b40cf835f031d 0x1ad20c7c7b910ca 0xd8c19c4a6d8a66 0x1adc3178ada86c7) (w 0x37c55d4b9195de 0x32ce0728b5e992f 0x53c0a980b500f9 0x289602b8a24996b))) (q (q (w 0x114635984510d69 0x323a56ccad910d5 0xb445094c8f81f6 0x32e60e6859c996f) (w 0x2f5265dc0cb17f5 0x26c607480e11362 0x1bba10ec21d15cd 0xbfa65ecb5301c2)) (q (w 0x2352338c67d0ce2 0x62a65fc8350bca 0x19cc17e4cc18e5e 0x3a444b42fd860a) (w 0x1794412430585ce 0x31b404e467390aa 0x14cc2ba4cc398ba 0x620d1c6e90346)))) (q (q (q (w 0x2132662c53b0a52 0x3d41814cc785de 0x119c52b4cc985b2 0xb245254a5788ca) (w 0x76c1444ccb8bf6 0x7a46634ccd856e 0x26ca663c61b1366 0x17d457e4ccf83d2)) (q (w 0x331e66388cb19a3 0xee445d8941102d 0x10842f988ab0b46 0x17540ef84290856) (w 0x33564d988ca99a7 0x77c30d865919a6 0x2bf466a4cd39066 0x331c41981df19a6))) (q (q (w 0x68c40b4cc78c36 0x2e540e18cc68347 0x26c2158abd04ea 0x1aec1be4cc78852) (w 0x213465c82ee99a7 0x2c9e2be85d7164e 0x2c9a65cc32905d5 0x7344d94b278c36)) (q (w 0x336618f82e899af 0x7340f48cdb909a 0x337e18f82ea99bb 0x2af2618c6db1861) (w 0x232c214842b164e 0xaec3874cd199a2 0xba2670c7750566 0x232a122ca4b048a))))) (q (q (q (q (w 0x338e2fa8b27964e 0xabc4e94245848a 0x17d41148a4b10ca 0x274e0f489b31196) (w 0x233c61886a1164d 0x94c1268a4a964f 0x9144e9884c849b 0x2af4126861b164e)) (q (w 0x91666884290856 0x332c3358ce3118d 0x119c122887b0592 0xdf419c424588c2) (w 0x3352126c09b0132 0x1b6c126822919ba 0x186c214842b157a 0x334412286e7198e))) (q (q (w 0xda436b42459066 0x94e1ed88be849b 0x2bf24e9c1e3047d 0x26cc4658a4b93f2) (w 0x179430d81df056e 0x914314887b118e 0x231c2f28a4a95fb 0x19ac15781df19aa)) (q (w 0x231c30d846108ce 0x9143148afd0dce 0x1194233824c9497 0x22fc64787f8849b) (w 0x15d427884c902f2 0x2bf623084650ae6 0x8fa593c1df19a9 0x130425f82fb07d2)))) (q (q (q (w 0x2bf2647c547131a 0x323c4614afd8a56 0x19ec1dc88bb15fa 0x136448a85a30cea) (w 0x2c9c2f988ab117e 0x219434981df0baa 0x323c45f4b27919e 0x22ac47986750cf6)) (q (w 0x232c2f989150b46 0x77c2ea88c31366 0x2bf445d4c8f8d26 0x335245dc8c71542) (w 0x323c45d88ab0be6 0x17544328a57119e 0x22fa45dc8c703be 0xae41f48ac1097e))) (q (q (w 0x81c11e823f0562 0x15ec33d83b70ba6 0x23cc5bb89150b46 0x1f2423184671186) (w 0x22ac34686a5111a 0x232c2f981a303be 0x22ec12688cf122e 0x10ac23084650842)) (q (w 0x1754122861b0852 0x68e4638a4b0cb2 0x1a2c3468c31119d 0x1a843528b26849b) (w 0x2454103857b0ba6 0xadc4d988cb047a 0x175430d846308ce 0x21ec0ef88c70cb2)))))) (q (q (q (q (q (w 0x292c12288c70346 0x1b9c35981a38c52 0x7b4076424590f6 0x118e25d85c283db) (w 0xbf245dc32105d5 0xadc1c448bf8422 0x223e447833891e7 0x36a525c1870df9)) (q (w 0x295e09e8b97060e 0x24940f48a8d118d 0x2a361a182d114a6 0xa7402988970df1) (w 0x8f4121818702fe 0x249415b8a0f0712 0x17e441988ab03b6 0x22343e484570bf6))) (q (q (w 0x2faa57ec3430baa 0x2fae5738b278576 0x225c3b385430d92 0x187453a802f119e) (w 0x19f454e859f0c3e 0x7a417082e70cf2 0x2a344328afd118e 0x115c23284670686)) (q (w 0x230c2ea888d0f92 0x17438186f888cb 0xc841be888e911b 0x26421582eb05de) (w 0x70c177488f8136 0x26c215833904ea 0xadc66f883294eb 0x29d41a3837d071e)))) (q (q (q (w 0x1b6c44787f9030a 0x264232884d0d66 0x230c1bf81a30136 0x1ada04cc245049a) (w 0x1b6c35942458a2e 0x20ce29986b888cb 0x10a42158421102e 0x26604c81a30dca)) (q (w 0x232c46382531591 0x2d844f18c73042e 0x8cc19382590362 0x10ac23382cf04ea) (w 0x22ac432809b0122 0xc9c0e1826300de 0xce41678275172a 0xd3c57388650e66))) (q (q (w 0x61c1c48347069a 0x26c048842b0722 0x230c15787c908ae 0x21ec3728667049a) (w 0x198c36d88cf0dce 0x93623384610346 0x21ec1a1888f1099 0x966107824084a7)) (q (w 0x1b9c36d82530499 0x68c23084670cc6 0xd0c0e18cda849b 0x24421582cf04ea) (w 0x219419c887b0136 0xe441c78347069a 0xabc12687f9030a 0x1b9446188cf10f6))))) (q (q (q (q (w 0x199c33186e70db6 0x2640d1846108ce 0x2660ed82e68123 0x25d204dc1090631) (w 0x3c426241a383ee 0x94e0e3822e849b 0x7ec167c495075d 0x186c145442183e6)) (q (w 0x10ae06b83128853 0x168a22bc517145d 0x6cc48444618766 0x1f2637d876088cf) (w 0xf723fcc72117a9 0xee44f5484d8eb6 0x21ee285898490cb 0x14e42928535102d))) (q (q (w 0x22ae29c87ce911f 0x10de2b484370ad5 0x230e43385391015 0x166a0d0c1a102a9) (w 0x31413248c7945e 0x39c4fb48cb817e 0x6460488190919f 0xd7a04ec0910139)) (q (w 0x2444bd435f8122 0xb1604882c49213 0x257a286c0910a19 0x24454a495f8122) (w 0x25f6048897c92f7 0xdda408c0911021 0x24452843778122 0x66048801894a3)))) (q (q (q (w 0x5a49bc091126d 0x24400740178122 0xd9e0488366801f 0x302a4dac0911369) (w 0x24460d4a758122 0xb1e04882c6951b 0x271a54ac09118a1 0x24466149c78122)) (q (w 0x2460488cc495fb 0x15525ffc1e717fd 0x1552605c56d09fe 0x124c57a4c1b8f0e) (w 0x31460c281189863 0x2802639c6410b95 0xd1c1894a0183b6 0xa5c5f14c8f840e))) (q (q (w 0x33160ae81189987 0x208a663c529108d 0x2062665c8e70a66 0x12c2668c8d30a66) (w 0x1a444704cd58a16 0xf245424cdb8d1a 0x338e29c881c99bb 0x26f2672c5391041)) (q (w 0x31042b44ce78db6 0x2cfe3128b3e99d3 0x2502675c5391019 0x25044104ced8db6) (w 0xd0c5074cef8db6 0x33ce00c878899e3 0x2a1267ac37312dd 0x17cc3314cf78766))))))))) (q (q (q (q (q (q (q (q (w 0x14ac35a4cf98c82 0x33f64a0882299f7 0x5c00c800f0f3d 0x5c00c83aa99ff) (w 0xf441e784331a03 0x341623885669a07 0x22ca683c00f03f9 0x6a684c5e90bca)) (q (w 0x342e00b800f0032 0x1e82686ca6d1045 0x343e00780170032 0x31da688c3d10965) (w 0x16ba689c5350a4a 0x89404e45af9a06 0x345e1b9831a9a2b 0x1ad268cc5351a15))) (q (q (w 0x248c4744d1b8db6 0x347e2c586889a3b 0x348625883ff0969 0x237a0c7c18f1015) (w 0x2b6a691c68f0d22 0xd6a692c5290a76 0xd0c4434d2782c2 0x34ae536880a9a53)) (q (w 0x191e32385910ba5 0x17d4696c6410b99 0x174c3e185ca9a5f 0x1f0e2728b588b97) (w 0x2d6610383d91875 0x28c61c48a310475 0x30ee19382290631 0x272698c1990261)))) (q (q (q (w 0x1ac6984d3380d6 0x234426988ac9a6b 0x132c26e88ae9a6f 0x8844bc4d379a6e) (w 0x3154528897c92f3 0x34ee11585ce9a73 0x2a141f083fd19f1 0x19921fec9cd0c52)) (q (w 0x34f63318cf9818a 0x240a69fc539096d 0x643cb4903936a 0x2726a0c00f002e) (w 0x5c3e64d438332 0x6940c9809c9a8b 0x35261a189249a8f 0x336a6a5c34305c1))) (q (q (w 0x1b6c1fe4cdb99ea 0x28e628b8a3887fb 0x351267ac53b001d 0x5526a2c00f0032) (w 0x14d46a24d4d80f2 0x29c666d8a709a9f 0x119266dc0691205 0x1bc0964d518c52)) (q (w 0x29c65388d229aa7 0x348e01980390815 0x257a69dc5931a75 0x53a6aac1230332) (w 0xdbc18d4d578122 0x2726acc6a5045a 0x266a6adcd5906c2 0x3a4595499b8212))))) (q (q (q (q (w 0x321a595c0cd05a6 0x18404e4c878926 0x328c20f86c49abb 0x317409089029abf) (w 0xf4c01c89fe9ac3 0x15a21e9ca850c52 0x2a244f84d6382fe 0x160456b4a898772)) (q (w 0x167c5448ac70afe 0x55256bc1e30772 0xf4a6b2c53b00f6 0x359e31486b70a76) (w 0x2f1a6b4c49b09ed 0x111401381551156 0x9a4666828700e6 0x61c1a38af90672))) (q (q (w 0xb9c33c817902fe 0x76c49283910712 0x22ae1a18b65056e 0x2bd46b5c13f1451) (w 0x157435b86250c5a 0x22ac6b6c8350a72 0x35ac55c4d6f86c2 0x157435b86250c5a)) (q (w 0xd846b7884f0a72 0x2bc44754d6b9ad2 0x76c30d864d0c52 0x1a9435b8bcd056e) (w 0x23644a08539107e 0x216441f88b70bd2 0xd6a6b5cd691ad6 0x8f40bf8187053a)))) (q (q (q (w 0x35be0ed8a0f0712 0x8f416981870439 0x24945078b650712 0x17a41a182b703b6) (w 0x204c40387ab102a 0xfac5a1421d8b6a 0x263462f86cb177e 0x11ac1c3817f0706)) (q (w 0x151c63285670ad2 0x35c615b823c9687 0xf4a10ec21d1045 0x20226b9ca850896) (w 0x8766b582f3043a 0x1ddc6b5c6a90ecd 0xe0c5ea898d15e6 0x2e3a6bac48502fe))) (q (q (w 0x1aa435583df086a 0x263462f8a650ace 0x291c3e94b8f8a8e 0x22526bbc041008a) (w 0x24926bcc3a518be 0x22f437c81db060a 0x2b3622d8acc860b 0x2f12182c8950609)) (q (w 0x2b341828d7b8a8e 0xf940bf81871afb 0x35f26bfcb651aee 0xe441c582bd06a2) (w 0x35dc1f285b51afe 0xb8a6bec4c916ca 0x36065ea810101a2 0x36025cec3511739)))))) (q (q (q (q (q (w 0x35ec59d83df12da 0x35f441b896d8a8e 0xf942da82f30222 0x20d26bec4c9173a) (w 0x35f62798d7d1156 0xa7437f805d0475 0xb541ad80e90dd6 0x24941c482e705a6)) (q (w 0x5fc0c382b703b6 0xf9417981111b07 0x236446688a50fc6 0xd0c6be883f141e) (w 0x206a6bec21d09e6 0x208c40c8b9d12da 0xbcc0888d7d0686 0x13cc1f285b50992))) (q (q (w 0x2f04340496d843a 0x2df44c6860906a2 0x14643ba4bc18d52 0x2b326bec569086e) (w 0x5fc0c38d7516ca 0x1d6c3928bc11afa 0x2cec1ef87590ec2 0x213c2a384851af6)) (q (w 0x212c42c882510a2 0x13cc4b687b3108a 0xbcc088821d07ca 0x214a10ec5b50992) (w 0x32343ca496d8686 0xb8c170863901c2 0x2bec36589a50d52 0x35d65b2835102b6)))) (q (q (q (w 0xa1a3afc75f0e6d 0xd1c19c826903b6 0x1cac15e80a10712 0x23042da81111aea) (w 0x35d65b287d71132 0x2b343908d81148d 0xe2c15e835115ce 0x236c1f28d750722)) (q (w 0x16d4179811109ee 0x2d9424d87d71182 0x25b426488531072 0x186c148496d91ce) (w 0x1adc0aa82b703b6 0x20e450781790a72 0x35d615e8ae68523 0x234c1a182911039))) (q (q (w 0x87610e885312da 0x40688a630785 0x2f54080877712aa 0x1d643b087410e4a) (w 0x35ec59d83df02ae 0xf9443f8547090a 0x16d417981111ad2 0x644088870992)) (q (w 0xd5a06ac13501a9 0x1aa44c68ca302ba 0x1d643b08d7d0e9e 0x151c6bd8b3b07be) (w 0x46b483e510fe 0x21cc43c85b505e6 0x221c41488430992 0x2cfa000c21d1102))))) (q (q (q (q (w 0x53c09ac6b7027e 0x47c6aa42918a72 0x18e21abc6a50522 0x1dfc3cd8521083a) (w 0x41ab887c8e9f 0x610e880d043a 0xb840f081d101d9 0x87633f848d05c6)) (q (w 0x1a9418c8c551ac1 0x600083270452 0x99415789ef0711 0x8a4352806f0bee) (w 0x27bc4c64357864e 0xc624b6c2290d4a 0x1a944b6867714ba 0x25b643f85470452))) (q (q (w 0x35c2000c8bb0001 0x151c59d49ef839a 0x2064531c81b14bb 0x7cc0fd87a49aab) (w 0x172e15685ca9ac3 0xc6c19c82a50461 0x361e1a188f29b0b 0xce26c4c529029d)) (q (w 0x16b20e3c31b038e 0x9026c5c6290bf2 0x18dc592888d911a 0x61c25f86cb0b7a) (w 0xadc2a3838f02fe 0x212c42b88510bbe 0x120c1f28d870f66 0x18dc2de888c9b1b)))) (q (q (q (w 0xe3c365817f030e 0x35ec15b8547003a 0x213c42887a30bbe 0x361c3d9884b10ae) (w 0xd1c6c68a57111b 0x22326c6c3e50222 0x2b9a446c3e50222 0x15a45ea81870e42)) (q (w 0xd442a3898b1676 0x2be45e34d8f96aa 0x61c33c80e9088a 0x249466682e7050e) (w 0xd0c0ed82b7141e 0xce41348d771b23 0x364e455834f06a2 0x184c6cac62d1571))) (q (q (w 0x21446c785170d6e 0x22346c987b3109e 0xcec5cb8339027e 0x13dc17981111b1a) (w 0x2142446c4c90002 0x11c6994d8d9b0e 0x15ac15e8ae29a67 0xce26c9c38f086e)) (q (w 0x365e1b78313054a 0x1aac22d81791b25 0x263462f81270d52 0xd1c6bc8d8d0a8e) (w 0x365c1188d330626 0xf9400084c9111a 0x1c4a446c36109ee 0x1b2c1c58637030e))))))) (q (q (q (q (q (q (w 0xaec1c84d99973a 0x1c845f58d989b37 0xd0c5ce8d810e46 0x151c6cec4c11b33) (w 0x20d441b8d9f890a 0x20f441288310f5e 0xbcc088888d1b43 0x213a446c0010992)) (q (w 0x1c8c5ea4da39156 0x36965df87130eee 0x18dc6d3c34310ad 0x5fc0c38da516ca) (w 0x116c3658b3b1b26 0x151c24286a90d56 0x35e46c6898d18be 0x304400c4da99aee))) (q (q (w 0xcec19c813f04e6 0x36a66d48da29b57 0x22346d583471b42 0x426482f30222) (w 0x3692446c4f707ca 0x2ae26d0c17f030e 0x36b60a7813f1b0e 0x364c15a83db083d)) (q (w 0x36be22d838f086e 0x1aac6d781791b59 0x263462f86cb0d52 0x36b66bc8d8d0a8e) (w 0x9a455c83431999 0xd1c19d8339027e 0x186c60886251b5a 0x1324666c5390d6e)))) (q (q (q (w 0x151c6cc84c49b5b 0x1ebc417883707b6 0x36b441e88251062 0xbcc088888d09e6) (w 0x2082446c0010992 0x2cec22d88091b32 0x206c2a38d771af6 0x36ba6d9c8191b63)) (q (w 0x1aa435586371b42 0x12142a3898d0d96 0x36ca6d0c45b074a 0x13126dac4c905e6) (w 0x204a6dbc041008a 0x36ee4108db987b6 0x87425f4dbd98be 0x203c40983db0686))) (q (q (w 0x151c6db81111042 0x206c4048dbf8992 0x4446da849b09e6 0x2234403888d0002) (w 0x71e0e38d84911b 0x5fc0c3820f06b5 0x361c0ed8a0f047a 0x36d62ef8343056e)) (q (w 0x23b26e0c53b18ed 0x20fc0008db59b6a 0x216417987e3119a 0x36ac6c2488d911a) (w 0x296052872a9b0b 0x283c5b283510486 0xd0c15b8d8703b6 0x1f5c46081111b87))))) (q (q (q (q (w 0x20e44728dc58bbe 0x22346e3c8e710a6 0x9a46c8488d8002 0xd1c1a8834f0672) (w 0x35dc6c8cda31b52 0x36b427b83e51b46 0x132400082f30222 0x213c27988489aef)) (q (w 0x151c2628b3b07b6 0x35dc6d4c85710a2 0x223407880010992 0x151c59d8d6c9aef) (w 0x42c0788d77106e 0x14a467a4d77911a 0x23346da883e99eb 0xbcc6bb88590fc6))) (q (q (w 0x36fc40d4d778002 0x3c46aa849b09e6 0x36a4000888d1aee 0x223407880010992) (w 0x35dc4118d77100e 0x1ada446c0011b8e 0x6340a64d558c52 0x1c8439781889aef)) (q (w 0x159c5b98bd5015a 0x2ef20c4c98b0ad2 0x25a43b383bf0942 0x76c6aa888316ee) (w 0x177c3dd887310f2 0x220428c851b0a2e 0x22141798b3b0312 0x220444385471052)))) (q (q (q (w 0x5745eb83f28313 0x19dc25a898d0766 0x289431986370906 0x30a42628a3d097e) (w 0x13cc29c887707b6 0x21fc2a3818910fa 0x1eec43988790222 0x132400088850bbe)) (q (w 0x220444388291086 0x1cbe446880d111a 0x3602446cbbf0d01 0x151c25f4bbd8e3e) (w 0x2f5e1d283a7112a 0x3602614cc050485 0xe0c2b44da98e42 0x36d60568a809b5b))) (q (q (w 0x342a63ec2a518f9 0x1ad422886250a52 0x1cbe45d872e9b7f 0xe2a155c2ab1719) (w 0x1af42e04b8d8686 0x18cc5604dc78cea 0x36726e4c6c71896 0x151c40487ab102a)) (q (w 0x2a4c68a83129b3b 0x1e846cf87a29a2b 0x24009803d0f96 0xbcc4c3809d0022) (w 0x4440cc818d1b3f 0x49c39783270992 0x1cbc1938d6900de 0x26941a18d1c9b97)))))) (q (q (q (q (q (w 0x151c5c785171aaa 0x215c45088c911be 0xf9400084c91b96 0x6640934d1d9ad2) (w 0xc9c1b08d151b97 0x35a40378d1d068e 0xbcc0888db10e5e 0x1e8268ec0010992)) (q (w 0x226c4bf8267006a 0x36c603785ff136a 0x31b404e4dcd9676 0x2726e7c3271b9a) (w 0x151c1938c6d1b62 0x297446f4dcf9b9e 0x343c6b287a09ba3 0xce409f826f04e2))) (q (q (w 0x2cec04e8d658676 0x36c44bd4dcd9b9a 0x37342a383271aca 0x3c408f8dcf061e) (w 0x347402481090216 0x298c39783271ad2 0x350a187cd1d01e2 0x261c093897b831a)) (q (w 0x1a46e54a63864e 0x197432c8c369a3b 0x25041b086b7013a 0x20b261bc539130e) (w 0xf6c1fb482d875e 0x35a61ed8c5e87ef 0x13dc61bcd1d186d 0x1e826d8c72f064e)))) (q (q (q (w 0xdc44b087891ad2 0x11c0318069013a 0x2e326b4c327130e 0xc9c6b4812702f2) (w 0x16c1fb84709ad3 0x99c37f876d0baa 0x8cc04f80c10e1a 0x3043f981ac8183)) (q (w 0xecc01c881b1b6e 0x15ac21b8517096a 0x49c0bc8b130ad2 0x1a143ce801d00c6) (w 0xd441a78961062e 0xc9c0888d69068e 0x19dc6ce881a8183 0x4045fe43f78d92))) (q (q (w 0x2b9c3b9872108e2 0xd3c40d8db70dfa 0x15ac21b83f706a2 0x5e404e8b13013e) (w 0x440648937020e 0x304083c2f30222 0x13244048327130e 0x3063978db109ee)) (q (w 0x235c4108327186d 0xc3c39780010182 0x24de2a3881a8183 0x2532060c0c11b62) (w 0xc9c4c383611a3a 0x1cbc06084f31032 0x3c10140c1861e 0x189432e8659027e))))) (q (q (q (q (w 0x355435b814f0c5a 0x1312101c5391282 0x24dc32ec81b1b76 0x24de26484f70406) (w 0x1eb44be80351135 0x99c132897f0622 0x1b241a385ff136a 0x23442a384c10cee)) (q (w 0x47c090893709e6 0x3c402481090216 0xc9c00084c90182 0x3452060c30f0e5e) (w 0xc3e1938d1d06c2 0x2df249bc18718c5 0xdc404e4c378c66 0xc9c68e8987061e))) (q (q (w 0x318e0c6809c861f 0x35a60318d1d024e 0x3043de830f0e5d 0x1b2464785c29b3b) (w 0x323e25f86770cf6 0x36760608d9d1019 0x21da6d8cb3b10fd 0x36c443e84f317fa)) (q (w 0x13246ce80f110fe 0x2ff60608001110a 0x2ff46cec54710fd 0xc9c17540c18182) (w 0x30645d80c097fb 0x36c60f781f50f41 0x85a6e5c7d9061d 0x25826e6c6ef0e62)))) (q (q (q (w 0x2f641894dcf86e2 0x20725ecc3470d86 0x34746314dd39b96 0x13dc101881c98c7) (w 0x238c2be8c168407 0xabc0558c490e56 0x1f5c460838b0712 0x37564da8c48982f)) (q (w 0x170416982d51b99 0x3754471857d0d02 0x305c1a786c30d82 0x1f5c44c8233003a) (w 0xacc39546c18fb2 0x305e1c583890156 0x9726ebc1c30671 0xd1c6eb8dd9936a))) (q (q (w 0x1b0400d8221182e 0x230419382f30222 0x1b0644087d90fae 0x238c4bc8dd50035) (w 0x376e3ec85d50bae 0x376c44083430d81 0x121459d854f064e 0x236c10184f311a6)) (q (w 0x424085811f0242 0xc9c4298dd301e2 0x30400088e50e5e 0x7bc0fa801a8183) (w 0x1cbc5fe80c0823f 0x80e3f28a628183 0xc34691847d12f9 0xc9c4da826504ce)))))))) (q (q (q (q (q (q (q (w 0x17fc531c10b00de 0xabc4c04d238fca 0x278c1a383430712 0x4241938d230f1e) (w 0x2606443806f0406 0x348e2ff89b504c9 0x42c4c083110fca 0x208c03783270406)) (q (w 0x1cbc1f1849b09ee 0x130a4c0c0c10002 0xc3a6e9c48d0196 0x352a187c8230fca) (w 0x1f946ec4ddb839a 0x19ec2e182071bb6 0x42c09084c30cfe 0xf6c2ee832701e2))) (q (q (w 0x23b446c84f3116e 0x23844c0830f0992 0x30444380010e5e 0x45fe88588003) (w 0x3612000c72f0182 0x76c11d40c1868e 0x70458a472f856e 0x36160bc8cf09303)) (q (w 0x3632591c5431645 0xc8440d88370182 0x35946ae87a08183 0x1a141848a571b56) (w 0x409480470182 0x206c1b088511b0a 0x1a22060c321106e 0x55429d800f0c2e)))) (q (q (q (w 0xce40e187a1006a 0x343a6aec33b027e 0x180460886890b1a 0x4441f28d908c03) (w 0x206c42887d305e6 0x16340074d918642 0x35543d086890a76 0x180456b88dd1792)) (q (w 0x12646ae8d91115e 0xc1c185833b027e 0x177c6c280c10212 0x1f4c44a88511036) (w 0x126c2da8837117a 0x36a457340c18642 0xc2e1a882bd0702 0x36dc17981111b31))) (q (q (w 0x35ec22d85471676 0x1d5c5ea8b108c03 0x1aa456887670e4a 0x78c0f085bd0d8a) (w 0x116c2a382430482 0x146428d85df07b6 0x369461b89449623 0x146c28c8b11180a)) (q (w 0xd441a78d8f0616 0x36dc5eb84851b42 0x35ec22d85471676 0x215430d89168617) (w 0x363c28b8d550d6e 0x2cec30088251b42 0xbcc0888db71af6 0x137c06085470642))))) (q (q (q (q (w 0x137c0c4887e8183 0xc8442185b50222 0x145c6aa40c18182 0x18061908ccc8313) (w 0x28c453fc17914fd 0x28c615b81db19e2 0x76c6788a7f0485 0x42ef8a7f856e)) (q (w 0x2f2644788189623 0x368a61bc4d51035 0x343a300c3210c02 0x14e41e286b70c26) (w 0x135447888f51a7e 0xcec19c813f0c02 0xfc63c46018002 0x90c17382d305aa))) (q (q (w 0x31e615b81db124a 0x8726aec11117ae 0x151c6db84c10686 0x30dc078881b17ae) (w 0x44458883070c02 0x1134618421d8182 0x14e435b84b10c4a 0x2bc2b543079a7e)) (q (w 0x20d400083068c03 0x87440380c1043a 0x13546668808843b 0x2094060884f10a2) (w 0x307210ec321043a 0x30c61698b11887e 0x355430d8ae51105 0x21f440685390d6e)))) (q (q (q (w 0xc8442180c115cb 0x2802060c21d1052 0x177c6c28131009e 0x4b46cb8d32843b) (w 0x2cec1ed80f1105e 0x20dc1b085471af6 0x87626f821d100e 0x4ac6cb80bb0139)) (q (w 0x30410e40bb825a 0x368c40c421d8002 0x87616e821d106a 0x4ac023818d0175) (w 0x3c44048a01825a 0x23c442885471352 0x410e82eb109e 0xd0c04c421d8182))) (q (q (w 0x36161a188088133 0x304175821d199a 0x20242ef8d5c9b23 0x87424d8ccd1b22) (w 0x2f7a6aec0c105d6 0x1adc1d988dd0c36 0x2f7e69f85391aaa 0x357426a88511036)) (q (w 0xbac000821d0bbe 0xc1c4034d5d8182 0x410e8d5d060f 0xf242fc8406843b) (w 0x20341b080ba9abb 0x21fc3de8b3b01e2 0x21fc421854715ca 0x87441480010182)))))) (q (q (q (q (q (w 0x30a205dc0c105d6 0x22ec42940c18572 0x2ec44088391b8a 0xd3c0c383048177) (w 0x36341a18cf106a2 0x355446e421d91a2 0xc165ef85390bca 0x87618287d30439)) (q (w 0x872182c13b1aed 0x28c210ec8510002 0x87440d4a318686 0x29fc6bf8930843b) (w 0x3c4000834319e2 0x29fe42b88d71ba2 0x368c4d480f11461 0x135466685470002))) (q (q (w 0x17a428b8b4295cb 0x1ac059884902aa 0x212c26a81990252 0x35de28b8d8e97bf) (w 0x4a41c480b302aa 0x1ed46ad819917be 0x2b944d480f1056e 0x333453f86a51b46)) (q (w 0x2ec00082f30222 0x13545eb85471b6e 0x24940788bb094ff 0x29fc10e4a319462) (w 0x1a941a18a3094ff 0x135453f88211012 0x2ec000821d0a8e 0x2f046be421d9176)))) (q (q (q (w 0x29fe3918d809463 0x2b962428a1f14c9 0xb7c3778b9d1779 0x3a45b6859f03b2) (w 0xee42f1895501c2 0x146c28c8d551076 0x20ac4188ae50a2e 0x13542a389a90f5e)) (q (w 0x1c940bc8a3092ab 0x34cc3ac87610252 0x35644aa882f07be 0x12144d480f106c2) (w 0x44441a88071af6 0x2ec41e800105e6 0x20942a3882b1062 0xc1c10e883709aa))) (q (q (w 0x87645d821d0002 0xee428b8d5510a9 0x2b92253c4a7094a 0x2cc43b81550a2e) (w 0x2cec078812900d6 0x2cec0788d5b0332 0x2214000887f0a8e 0x203410e87bd0176)) (q (w 0x3014120406b843a 0x874035887c92ab 0x8b432c8c0c80d7 0x113404e8493156e) (w 0xd8435a84b10332 0x14e469f82910d6e 0x221400086a50f7a 0x2ef60ae84c0845b))))) (q (q (q (q (w 0x2ec035822d1019 0x14a424c406b843a 0x162c6aa8b970d12 0x370c6c38a49068e) (w 0x220441c87d71182 0x214c3528111103a 0x2ee03580bb11ca 0x14e46e18d551491)) (q (w 0x1f5c4608111103a 0x214c05d88811072 0x1ada035c8bb00d6 0x2ee29c8d3f0b4a) (w 0x323a10ec483097d 0x17741ed822d849a 0x1266084812c849b 0x25e44b381671ba9))) (q (q (w 0xc9c03784990bfa 0xd8469a809c8b4b 0xd1c6de4bdf98da 0x23d432e80f1062e) (w 0x197640d83270a8e 0x42409780c312bd 0x103c20683cd12ce 0x1bc19385fd12f2)) (q (w 0x2740348d308187 0x257e1938c6d06c2 0x175c1ed85470459 0x283650688de991f) (w 0x212442888f5191d 0x31544af4c8f90ae 0x197403583270002 0xc9c5ef465d80d6)))) (q (q (q (w 0x19741938c550002 0xd1c1fb495f80d6 0xfde1798111062e 0x23c440c8b3b01e2) (w 0x2f7e40d85471042 0x298c666c97f12cd 0x41c08585ff136a 0x206c2a38c6d07ee)) (q (w 0x208461b806f064e 0x257c5ef8c5507c6 0x403583270cba 0x290c4bc87a0820f) (w 0x14ec68786270bf6 0xfde46e8d550a52 0xd840978d971a85 0x13141ed88ac8cbb))) (q (q (w 0x367c4a6495f9676 0x66408883611b2e 0x1ac1938001025e 0x151c4af80f114c7) (w 0xc9c000849907ee 0x2f7e47a868300d6 0x4746b2854712bd 0x261c1b780f10212)) (q (w 0x11c1938361013a 0x1ac5ef811d80d2 0x6245724bdf91ea 0x23a446f88b50a8e) (w 0x28ac0838bdf11ae 0x2f7e00081070d0a 0x18a4521897912cd 0x12459d88d50bfa))))))) (q (q (q (q (q (q (w 0x12643418a6301e2 0x4035832700de 0x1e7a4b3c8f10a8e 0x17f42068979079a) (w 0x259c1fb4c3791d2 0x12643428a2b0d06 0x4035832700de 0x2f7c0378499186e)) (q (w 0xf8c03583270002 0xee450643f7820e 0xc9c64788af11a2 0x474531496780d6) (w 0x259c2a3895f01e2 0x4b208ecd3700d6 0x3c4500495f808e 0x408e88d71ba2))) (q (q (w 0x348a08ec06b064e 0x298c1b080490622 0x23c4035806f064e 0x1f8432e4311823a) (w 0xc4446b8dd101e2 0x47403783270002 0x451583f700d6 0x36ca083c1070d0a)) (q (w 0x41c179811111e2 0x36ec2ee822c823b 0xc9c40d85471026 0x1032188c8f51042) (w 0x207c1fbc3c90bfa 0x408e831100de 0xc4608383e300d6 0x206a32ec06f07ed)))) (q (q (q (w 0xc9c0964967820e 0x3332506c06f1403 0x298e2ff89b500ca 0x283402481090216) (w 0x8b41ed881300de 0x151c26a83270bae 0x4744b383e31042 0xc44083806b0002)) (q (w 0x4760378a62820f 0xc9c57e8c5d19b5 0x1a9462a82290d4a 0x41e0358107064e) (w 0x25c2116c5930b95 0x8a435285f11562 0x21f42418a2a8623 0x28040788b3b0982))) (q (q (w 0x1354126887700de 0x21fc40683270a8e 0x172e0358001110a 0x172c43f84d512d9) (w 0x41e0358327020e 0x26a445880f11aa5 0x22022e5c327049a 0x33024b3c8530686)) (q (w 0xe2c6c080ad0e42 0x280402783f912ce 0xf6c26180f117b2 0xbcc08888b10bba) (w 0x172c2a78485064e 0x41c440885311a6 0x1b024b3c00100d6 0x280408583270932))))) (q (q (q (q (w 0x238a360c5d700de 0x259c1a186c10b4a 0x234c24285cb0a9e 0x239442988810fb2) (w 0x4035810711b6 0xd1c69a897c8b4b 0x153c1ed8c171162 0x1a141a184c10986)) (q (w 0x372c51580f10906 0x230419381110b4a 0x214c44087d90fae 0x403588db11ca) (w 0x1a14636454f820e 0x34d45158167013a 0x153c47888f500de 0x1f6403583270002))) (q (q (w 0x153e083881d020e 0x1bc24c81670239 0xc663528318823b 0x6c04e822d13c5) (w 0x1a418c81090216 0x1a943ec832700c6 0x1f64546422d8452 0x4083854f045a)) (q (w 0x1ae0358bfd00d6 0x7bc62c83ab0965 0x4b41768c7b0092 0x7dc1678c56820f) (w 0x18c02382ed03de 0x1264083412d80de 0x35ba083c327025a 0x22dc2f482b70686)))) (q (q (q (w 0x4b646687e305e6 0xf941a18d8319e1 0x1f8c1798111025a 0x239c41f88cd114a) (w 0x2162096c06b110e 0x1ac096822d9176 0x9941578390825b 0x89445b85ff0686)) (q (w 0x664261809d07b6 0x4c40b380f102f2 0x137c19387e50406 0x208c470848511da) (w 0x4096888711ce 0xa4c389420380d6 0x2f54095872318c6 0x3c42b1846f094a))) (q (q (w 0x12fc52383f90a92 0x1bc45b85dd07b6 0x23842428203009e 0x4179811111da) (w 0xc9c3f288cd0fc6 0x239c26f8823025a 0x1f94546420380d6 0x4b4101800100d6)) (q (w 0x1ac40e68c66859f 0x2db4642859f0bea 0x3a428b851b0a32 0xee44f98a6501c2) (w 0xf845d288eb0bc6 0x2384167806f116e 0x1f8c10186a50452 0x239c26f88cd114a)))))) (q (q (q (q (q (w 0x4b6096832700d6 0x8b2101c7150e3d 0x1ac46c806b025a 0x4446948c78825b) (w 0x8b6443849b114a 0xb3e16982d501d9 0x4b445b85e90459 0x14e45ee422d80d6)) (q (w 0xb540178b108633 0xb9c2cf859d05a6 0x17940f1891d05c2 0x8b41f2831911d6) (w 0x126c3f180011a52 0x20fc411806b025a 0x22ec035885900d6 0xb40d980ec845b))) (q (q (w 0x123417182e10b86 0x3c4261867f0cf6 0x4442ee83db061e 0x22da187c8a50fc6) (w 0x228c1f1830f023a 0x126c3f288ed11c2 0x4760838859064e 0xecc187c1e91825)) (q (w 0x2e9447585e31a7e 0x8a41ab88b707c2 0x2164694811d0d4a 0x4096822d020e) (w 0x1ac411806b110e 0x315c01c84b28003 0x41e1088d7080d7 0x47638982bd1649)))) (q (q (q (w 0x40c38f87231712 0x117c31b83a50a96 0x170c16c89a50082 0x248445f88ff0ce2) (w 0x3584177412d8422 0xc660fd87be845b 0x12660fd81f30f15 0x4b22a7c3e509ed)) (q (w 0x20dc096c5df069a 0x21fc2b1c11110d2 0x219a2d2c8df0002 0x19dc49084c11b42) (w 0x36dc4c68c5f134a 0x2341be45cb8a8e 0x114c360c2a700fa 0x16f43654453867e))) (q (q (w 0x2e0433c82ff1af6 0x132408885ca8e2b 0x219c6bb8d549147 0x444451834d0f6e) (w 0x1c5248ec4c90002 0x151c4138835069a 0x13242d2891d0e2b 0x1964205491d8002)) (q (w 0x1adc2348035187a 0x554620856b05de 0x1edc4338d8f0a2e 0x444451834d0706) (w 0x49409184c90002 0x4961f184f70a8e 0x2b443908bc11351 0x12146c78ae70dfa))))) (q (q (q (q (w 0x2174431886717da 0xd341a8834f0f6e 0x44448e81251146 0x169438a85470662) (w 0x1702092c0010992 0x15f4451c6810d7e 0xbdc5cb822d1106 0x12145c989a9068e)) (q (w 0x20a443e82110bbe 0xcc4264812510b6 0x4962d285470002 0xbfc48ec20d083d) (w 0x1aa4355851b0d96 0x2e045c789678cf2 0x221446b886f069a 0x49445088c9107a))) (q (q (w 0x16942a384f707ca 0x167a092c4c90002 0x169636486751796 0xe3c5b882bd0e1d) (w 0x146c2b286c70eea 0x167c54486750afe 0x25b62a585430772 0x53419f853b0d81)) (q (w 0x1b065cb813d1aaa 0xbbc0fd81f30f42 0x32ea4b8c1230002 0xbfc180817f030e) (w 0x25f65aa89a50ad2 0x1c0c02e802116bd 0x5fc0c3820d0df2 0x17941c7823d0486)))) (q (q (q (w 0x27ce1df859e8e07 0x734500c2b70e05 0xf9417787d3117a 0x44427b88d111ba) (w 0x2ad2506c8690992 0x1b2c3548b5108be 0x2832531cb81134a 0x25c6000833112e2)) (q (w 0x44b8834d10d1 0x1d6428d877492e3 0xf7c35486ab171e 0x35e46bd898d08b6) (w 0x534229814e941b 0x7cc3d6813d172e 0x1732229c2ef03f6 0x81c1ec86310be6))) (q (q (w 0x19dc17f84bf0d96 0x219c2a38b810cf2 0x2a361f285b5141a 0x1f24bec97d0949) (w 0x55435b8b5f88aa 0x42648a8c971f 0x2a364b884f7024a 0x1d840c387251461)) (q (w 0x35ec1ef8acd0eb2 0x219c2428a319352 0xd3c3db885d10c6 0xf94546834d06a2) (w 0x4444b8854709ee 0x4942da84c90002 0xa7c399821892e3 0x160433887670d8e)))))))))) (q (w 0x110428c86750afe 0xee42d18a890b3e 0x2e964b88836951b 0xd345d2854f1419) (w 0x44b88827106a 0x153e09285b50992 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,9371954901326381654134),(3,14942159955973048942596),(7,128657491853445),(11,128657491853459),(12,128657491853475),(13,1008895386771816544),(45,9740061028098951421956),(46,9740205143287027277828),(47,9740205152083120300036),(50,8560248627436069265541),(53,8412688192243150422181),(56,756688309946753156),(68,14942214005766452543494),(72,128657692844189),(76,35737685008404),(77,9076626847212990832787),(78,95668115996806),(82,237708063293524588112805699590),(93,1049464621755965597),(94,8560118005452542083217),(96,31435650401717404431581201),(97,4990039804325714370577877165088902),(106,698225386013387028763422916627),(107,10403119255),(118,207993875130454222513822023684),(121,382823562593116179),(128,10256632915856673923090),(129,10256777031044749778962),(130,10256777044239291965458),(131,3837386673831025123364),(135,86871620378770),(142,66629662852455980773400603277773553669),(143,8264956589474239889504),(146,23203903383254975219037563301466197760992475005025),(150,2576158204646452404358483781427224),(154,990897481675137088),(162,1794195),(168,990912325283455116),(179,972878685253345416),(182,119988322805680797674160132),(196,1876061),(199,12953501750),(200,1013405584475791494),(208,1013430872974696588),(209,125909249466537),(227,9076834016645281546390),(246,1159776240684575314030217704103534202957479942),(255,125356406538405),(257,2285845),(258,12953510042),(267,10846928735012546469922),(268,10847144907794660253730),(269,10847144912193109426215),(270,7785057475544413298758),(278,1031429879932010560),(279,819750800968704162),(280,1035923583082487970),(282,35665710034617308832768041),(290,1933405),(294,3732416491514034475475223639154761),(296,9076653868810956357769),(297,819750801170038951),(300,3837386664484639416328),(328,959372284484886592),(341,4990042272649342409390900605296790),(354,106114751643782),(355,9445602261084029558918),(359,207993875831552096154192756740),(365,14905212434527920865298),(382,34088551759894),(386,87421711753356),(387,118761551364136),(389,1416257950499659309808363085838320298279378968),(391,468429891147628597),(392,69823915515782244624121992),(396,69217718603022603664900150),(427,69822882498114116888567868),(429,311984466277931287501548421126),(431,106115691053190),(432,12282224797),(433,17114341546),(435,9445602261084834889862),(443,140200551514246),(459,172883050740102098074403659647592524513352),(464,3286111874179291240596150509764612),(469,887298196832829572),(470,109412279795844),(471,950348591616016516),(472,1022406185653944452),(474,144295842330118957532808900163662967341062),(480,11953868503918762827780),(481,11953940561512800755716),(483,1062976521022054601),(489,1040457422232715464),(490,1026932878649892996),(491,1026937276964839556),(494,179226167279687),(495,179227241021511),(496,1638599),(497,1884359),(507,69218973125754597615673480),(510,17114652901),(527,33551602663466231138893870),(528,8449568168490229342342),(529,923326993851793540),(532,1067379502784741388),(533,7010591510957521068184),(534,986377388634980484),(535,1058434982672908420),(537,128657491853447),(539,436900846807654432),(547,574473094970082794893887996036),(552,2097357),(553,5152299079945669800902805075238996),(555,893021),(560,887268507200036900),(561,292185285143130405016711774231),(562,2089196),(563,12961311711839042777250506621497425924),(568,1513254010118275088),(576,1008921229187940496),(584,14942268070955837972498),(588,8449424029661579591720),(591,3837377677628765667349),(595,54404908892466338945466388),(596,1115157053444316988857010559924295777032126468),(628,3578997135614587117588),(646,17181597867),(648,1148553160883396798),(655,17614218285756137261368010798925365268),(679,23203836471490642180218967772992342365123791036481),(680,1947346557157528768147616300138502),(681,14462814860124271362078),(682,12913288357382577635358),(685,123160269373598),(686,139653010940062),(687,139652943790238),(689,3691814541963902509666441387229249),(708,14499618279578013556770),(715,1053968771944571042),(722,448172681969980455278126596158),(727,70730720768154582065520804),(728,71335072983983906331328644),(741,2364126737711252508667925644005696769951604760),(742,1071984270166769830),(744,531458844581601302),(768,3579091737046426058769),(771,90067187386776791959224332),(794,4686022498755132506159),(796,1648378493627318318),(797,1648386740300103726),(803,9408947492308324499622),(804,9445881518899972260015),(805,1144045712696983726),(807,72241767348670681707782182),(814,69218973125754597615673497),(824,54429986775078),(825,1026919682362122292),(835,71335072974976157388144792),(844,571992890495377430),(854,1801509128436007002),(864,628942758044515584577123803268),(869,69826371108926),(870,3247009800328629886996),(885,14351864145614343290884),(886,14352044320389790793794),(887,14499438098204019703812),(888,14647012050793696116740),(889,9408740302525538148403),(890,14794586003383372529668),(891,14794766178158820032578),(892,14610172612439680614406),(893,15089733908562725355524),(894,15089787958356128956422),(897,75586034004680468006624550559210089085457916697444358),(898,3350793),(900,3219725),(902,14351918195407746891782),(903,14462598659850004201478),(904,1769983931044413530),(905,14794640053176776130566),(906,288589690493619209703621491334016441786408),(907,1315893708236805254329856215789287278739849222),(909,3219773),(912,3252503),(914,3350807),(915,3219739),(916,3350811),(917,237708063293524588112805756934),(919,292763115588993032),(921,3252519),(922,3285287),(924,3350823),(925,3219755),(928,3219781),(929,3219805),(931,3350845),(934,311984466314865308045613858822),(935,123314529237294834260738094),(936,89070240825351),(938,3219821),(939,3252549),(941,3252551),(942,3285319),(943,2679079),(945,129208187396292),(946,3984965149811403948052),(947,14610298737421724516418),(948,262472305979671137239970709570),(949,15053020595190753755202),(954,14499618272979467206722),(955,396363501956341780),(956,3252585),(962,89070240825423),(964,900808995714924616),(965,756693807639068712),(967,1144003375592931454),(971,1026909785281298532),(974,89070912028804),(975,1035916984536039526),(976,89070240825430),(977,810737003167514676),(978,864780198695960640),(982,954852191243370580),(991,819744202422255670),(993,116561655046169),(996,12064467880474358890500),(998,729666712316706840),(1000,423386199433338905),(1017,1319071),(1020,14646958005399547207701),(1032,1148524018590261382),(1035,128657491853468),(1046,8117526748223073468548),(1049,140753327890589),(1059,1053962173800874068),(1062,218258830065735),(1071,986377389238960260),(1074,30528623955077412745027609),(1082,1026913084486623269),(1085,1022439725658210517),(1093,17114259626),(1094,1416257949668587551536609857461702753658208262),(1095,15705284821),(1097,130306423800013),(1099,14647012061241271173124),(1101,7416383839136856023180),(1103,13423018073),(1105,2576158204948905274243567503949862),(1107,15033630809),(1109,388751560084250667537781923881),(1117,12282405017),(1119,463904850170945558),(1121,121508249370678),(1123,990849099404951620),(1125,8560230603689764896913),(1127,3579051192005664382998),(1143,123157516853302),(1144,15034122329),(1145,35738289143849),(1146,15034024025),(1147,3468384250457521315862),(1148,3579064714899979952159),(1149,1153061707239194696),(1150,3579060208551909056537),(1151,4058752127206357917737),(1152,6420237143906712600708),(1153,69822255308815611099938950),(1154,7379512873936181411912),(1155,117112082825309),(1156,88521021980806),(1157,9445804950009054306449),(1158,2150158270771006118228631549427716),(1159,144296506903552030783294527340900364894212),(1160,32989040254996),(1161,125355601207443),(1162,486445941139456041),(1163,59380540940329),(1164,135255098613907),(1165,436884902144081945),(1166,2251609940124593074092594436579367),(1167,1153061708849987767),(1168,463904850171019305),(1169,55529364168754),(1170,32988906012713),(1171,99517145055385),(1172,860281547810644108),(1173,1049448671051579432),(1174,4058752127205888016406),(1175,193140408490553001469529890820),(1176,126457260343401),(1177,125906430894249),(1178,120960776315027),(1179,3579091737048036941841),(1180,35667370430758769427669033),(1181,15839436957),(1182,4685909894469522219040),(1183,571992890830938160),(1184,17181614237),(1185,1013428677710069917),(1186,2150158270771006118235229424582662),(1187,833265447134036008),(1188,8412440461270913384512),(1189,117108324352147),(1190,954858789118541908),(1191,8560302678878136615048),(1192,833258850064269364),(1193,391859901389021204),(1194,257520848090868980952139612177),(1195,1031449123533430937),(1196,120960977666261),(1197,101167217844387),(1198,12148088985),(1199,972878684850667655),(1200,7010591510957722460310),(1201,30240126828564),(1202,1148547663124029610),(1203,1416264758639401655007404495936381226739753001),(1204,56631627382820),(1205,8560320698775009566884),(1206,6378258778879422350995341158354105329372693436100248005279750),(1207,17114652862),(1209,17181548741),(1210,125909249368228),(1211,1062977070912282820),(1212,70126146975197199200444552),(1213,783714856385847430),(1214,95043462122094050348902664011175413204038174325940228),(1215,8560118009301034098824),(1216,9076550276122378551428),(1217,1153045213155139737),(1218,124809335472341),(1219,828762948495548566),(1220,1148553157259223190),(1221,50583374045204),(1222,572024229395619902),(1223,130305013612608),(1224,1153027618821636249),(1225,8597088067438211022912),(1226,554626153516774707917492453380),(1227,1062977070777532579),(1228,1843420),(1229,959367336481202323),(1230,140752589094936),(1231,17114693825),(1232,8707908163813708046537),(1233,141301472034900),(1234,69825297104947),(1235,3837319124235667931153),(1236,4353854988144777797654),(1237,499958389490360388),(1238,35738288791561),(1239,415961757322706005379592093700),(1240,14124386227962115924295612256487645190),(1241,59380540940324),(1242,97318121750662),(1243,990912329042010308),(1244,1108014716520554694),(1245,1153052362263036112),(1246,17181745372),(1247,8560320698775009304709),(1248,1031441425877925960),(1249,1040457422299799716),(1250,14698586308),(1251,797232802361991302),(1252,1004400035360940166),(1253,106115020128409),(1254,140203236565190),(1255,382838957232390169),(1256,609134811496384074597167980690),(1257,3837377660033761067016),(1258,3800484172986323378212),(1259,64874877435911),(1260,8560320698774203957381),(1261,328785314464317460),(1262,17248010336),(1263,3800421132488084480041),(1264,468400752277266437),(1265,9076653869361651851427),(1266,9445795929614049476777),(1267,1153034217501991065),(1268,382835108740366361),(1269,3247009808025748152345),(1270,17047535735),(1271,743151117483188262),(1272,3726679202636424093716),(1273,3837377684775725465605),(1274,31435797948646748888268820),(1275,3579051192003785310228),(1276,752158315597078564),(1277,486445391383535689),(1278,17047142519),(1279,129757876101284),(1280,9226810791586971192214910956934825323966060756998),(1281,106115020169380),(1282,125907034874025),(1283,125909249663177),(1284,255045572327589054522597621764),(1285,9076838520244976148649),(1286,2576158204344220958474122383917118),(1287,35738154770464),(1288,4353895527688249614374),(1289,391847256133091353),(1290,3394597273063037247508),(1291,3394597273062567346196),(1292,454893802491289620),(1293,1582191373794443236556237485244420),(1294,553993337607725076),(1295,292183169190877664491053064261),(1296,382835107532316680),(1297,8707921676260649337003),(1298,31435650374687562276347921),(1299,1013427027637207197),(1300,122060489269402),(1301,118761551708317),(1302,531454996156563478),(1303,1802349),(1304,428037700848167077011159934929510667129329431636993840985376987217926),(1305,8265132254051312369816),(1306,17181671629),(1307,5571448183400665071686),(1308,995403825450491986),(1309,70125113957525223174881433),(1310,4353868500592994476102),(1311,905324691513983121),(1312,1013430872974762131),(1313,8707908163813707686021),(1314,16040419490),(1315,4353827965997123420182),(1316,1026943871617933408),(1317,1012664271464551554390421651462),(1318,129208187396260),(1319,129207985578148),(1320,1148522920622030982),(1321,32989040255012),(1322,32989040255017),(1323,945857638855581843),(1324,125355600289829),(1325,8707894651363880632489),(1326,572010484829167638),(1327,6789226065828122878088),(1328,1153027619761160345),(1329,247746667006453188351885506676048682795024),(1330,50583374045252),(1331,454896551404675113),(1332,1153027620231053345),(1333,9445881510651823202480),(1334,17181712541),(1335,531458844581601318),(1336,119),(1337,14832853182),(1338,869290396399935622),(1339,463904850171043881),(1340,8560081976655522889765),(1341,123155503587413),(1342,292185285143130409415026720791),(1343,120894795813975281566416919),(1344,193137990638882247014325813254),(1345,454903697760395272),(1346,15504023748),(1347,15906726078),(1348,257522057127387096415266742308),(1349,2576128491667288936085706539925510),(1350,778596042343690642022935424289930035455796109915833303076),(1351,414377898519330841),(1352,8412471985915394564120),(1353,104465954168967),(1354,8560320691625230835845),(1355,1026926275203694633),(1356,104465886666878),(1357,9445881518899032973502),(1358,486445941139071012),(1359,382838957232504857),(1360,3984965149813551734820),(1361,31435797948646749693878342),(1362,8818075149170713051174),(1363,3837386668332527419400),(1364,1112518865702125732),(1365,119988322837214792702394374),(1366,468404600568045576),(1367,10293634499191645536262),(1368,74357461333478982599090322),(1369,4353927054535982620710),(1370,274854729019061305799199555590),(1371,1053962173263904832),(1372,1053962173263806516),(1373,414379549934125075),(1374,130307833151588),(1375,3579064689608527872017),(1376,2576128492272046993798200480104454),(1377,120957017759757),(1378,135254024429731),(1379,30528623955072462795079700),(1380,4353895527687310065702),(1381,218259903807559),(1382,30830265051100522454581254),(1383,2576128492272047016320048250077190),(1384,123314344747336099095494722),(1385,17614238568164229386743440200291106820),(1386,463926292661215268),(1387,141574248110168820057337192992446127349766),(1388,8264961069981236707382),(1389,1053962173263822902),(1390,1008892082800304153),(1391,1067410293070250025),(1392,1067479020399394868),(1393,262470492148165809933201719312),(1394,35666890770370808653717577),(1395,119688341966159519812812806),(1396,688333048816540436867087261714),(1397,40878466961410817424006821977403351122),(1398,144294679174493007316924108101138809782288),(1399,15772459228),(1400,40878588658345829868817308748528033828),(1401,436899197540278292),(1402,1053962173263708200),(1403,71335072983981706570145956),(1404,69827176611919),(1405,572024230804463647),(1406,74355727132370471042023558),(1407,1744450650320982405170890815881220),(1408,25692736069540179337207812),(1409,572010485097603098),(1410,688333048816540419273290604562),(1411,427891998285537300),(1412,17248010304),(1413,17247764559),(1414,797194311400996900),(1415,32040076422540174180368404),(1416,269896318663066720822047588356),(1417,53332220174368),(1418,1107974578573983876),(1419,3246811622151467204613),(1420,17248010319),(1421,396363501889232916),(1422,12953510069),(1423,48380659310599),(1424,4353900032386247475235),(1425,4685909893919766388768),(1426,468400752277372933),(1427,53330676514833),(1428,3246919713490326421521),(1429,172877567025483330987928963999356713828358),(1430,3246910701343672049684),(1431,106115154485412),(1432,486445941138989091),(1433,3984965149811403989012),(1434,118479416146543790589607942),(1435,436884902009765913),(1436,15906078820),(1437,51682885672982),(1438,130304208306228),(1439,130306759196736),(1440,468396903650959368),(1441,11601829017109211777988228838293073516571255971846),(1442,81000243739664874125524996),(1443,13540261456164526620678),(1444,980472087565787576298069237766),(1445,468404601037856803),(1446,8052374124127189899089050991738886),(1447,564532698138107373520033136656),(1448,100063477383175),(1449,50583441154115),(1450,53332488683599),(1451,31435318297265438485454873),(1452,1044962114592628775),(1453,3579064697305511960584),(1454,3246847647099859902472),(1455,130301792723076),(1456,1071984270166646947),(1457,1071983718397567139),(1458,571992890830872617),(1459,436884902009708569),(1460,2109588495269298967992738181750792),(1461,47152018080079915230937104),(1462,2048768509300306193827614299308036),(1463,4353900032387120152614),(1464,499956736397221924),(1465,436899747295649815),(1466,4501537032622733451283),(1467,58830852235305),(1468,4501537039771236974642),(1469,32644834507276465109377092),(1470,572024230268117079),(1471,5192928282308154978802777253994566),(1472,572024229194113079),(1473,8560320693277451428004),(1474,463926291318890537),(1475,9777152703221035737092),(1476,14499438109751106387972),(1477,262469585527588075253608267780),(1478,35738289086496),(1479,990879889489002628),(1480,1031445275578122294),(1481,4685936917165052977193),(1482,15704875175),(1483,12751970451),(1484,454892702778163205),(1485,212947450041573385342862540804),(1486,572010483352567839),(1487,436884902009823263),(1488,959382182841319577),(1489,1031445275242807461),(1491,2097381),(1492,436884902143983641),(1493,35667370430758769427931209),(1494,584377824689863854081204355237),(1495,7342335617775384059926),(1496,4353854988144777519126),(1497,3579091736497542848537),(1498,572022031244836955),(1499,120411020501202),(1500,135255702692050),(1501,33249297426088779860983830),(1502,35666780062882019517390879),(1503,2576170576490284032236265043787782),(1505,4686004471159463534630),(1506,4353854988144777797702),(1507,193141617416327572405648146436),(1508,128657692786772),(1509,1482789),(1510,1908956),(1511,1040435979809480854),(1512,4353931559784541732914),(1513,807172572689319261029171650632),(1514,10256632915856673923093),(1515,572022030372372547),(1517,21103644591356310488466182758950109190),(1518,1031445275444158665),(1520,3984965149811873849380),(1521,106179065827373837923690248959914928029700),(1522,119988322837214792366891014),(1523,118761551708253),(1524,2150175607069896720337866078683142),(1525,980486898087813609005347471366),(1526,436884902009708561),(1527,144295842289536806560234485352461299482630),(1528,571992890495377446),(1529,4685936901221664596009),(1530,118780098020886115820675078),(1531,35667112104275346490728470),(1532,1582191373794627758048966672064521),(1533,1582191373794258791636246970105860),(1534,100617462030489),(1535,12961311746505595449682730642621726726),(1536,35667112131297494145056841),(1537,292185285143112391168226803750),(1538,436900846807162889),(1539,140754603008159),(1540,720662262378004612),(1541,7099155351487940967603626408411166),(1542,1108014716520554662),(1543,1802445),(1544,1679517),(1545,3837377668281373466660),(1546,1040435979809530009),(1547,237708063994631483796039598086),(1548,980477830959744093445263982598),(1549,15053110669932885622814),(1550,207996898847158477818741964804),(1551,17180762205),(1552,32644834507274265884655636),(1553,454892702174224403),(1554,12953493657),(1555,1112484776747786402),(1556,257520848090868980952139595793),(1557,1008922876038553640),(1558,990909029500354713),(1559,70125113957525223174865041),(1560,2210990642487842662560749511032836),(1561,1153061708849725615),(1562,1153027619828457648),(1564,486445391383437348),(1565,9076838516395678572694),(1567,1747441190741540880),(1569,9408947485158747234466),(1570,9371761233896812986494),(1571,70126146975193350909526149),(1572,8449514110450958409861),(1573,572024229798092847),(1574,8449545644995675234437),(1575,292185285143085369019565654038),(1576,3579064702802667421704),(1577,1148519072331587753),(1578,135252279746695),(1580,7785341243557791547526),(1581,1153061708850118839),(1582,1107986675685179551),(1583,4685909892270431715390),(1584,31435650374687562141933576),(1586,3579082729848782200849),(1588,1107991623554752678),(1589,140753327726749),(1590,1107986675685253289),(1591,17181794533),(1592,1040457421293019305),(1593,9408947490659057287334),(1594,1112512817314111641),(1595,1144042962843959422),(1597,101167217844357),(1598,126455314186407),(1599,1062978719843868847),(1600,1802433),(1601,130857454854279),(1603,999920078253891741),(1604,120960977182860),(1605,172883050577820533488189513070848226959364),(1606,119988322805682997972582406),(1608,9371972910221762240575),(1609,2097387),(1610,1067472972145934390),(1611,414379549934166035),(1612,17181663389),(1613,3246771085906261729288),(1614,14698397853),(1615,1058471821681655972),(1616,3579064689608527888401),(1617,572024230804963375),(1618,1148547112495489214),(1619,17181794524),(1620,120957017776285),(1621,15369412771),(1622,101167284011060),(1623,55529364168724),(1624,9445881513402414268592),(1625,31435797948646747076239365),(1626,990904078744895620),(1627,391847256133115929),(1628,12953493673),(1630,7971214781801839203305697019215876),(1631,1026937274548166740),(1633,869818907756448972893133702926872613063016452),(1634,3246910701343672049672),(1635,8634071638575643074644),(1636,531454995149824019),(1637,139652808818784),(1639,59380540940341),(1640,121510262734932),(1641,7084410011900531949695),(1642,1004423127924121810),(1643,90716957892709),(1644,100617462030500),(1646,127008962683081),(1647,12282405033),(1648,2150158270771006118245676060229638),(1649,123160135114848),(1650,126458669998182),(1651,17114636508),(1652,1152974837229748256),(1653,121510330630208),(1654,17114505373),(1655,140203169325158),(1656,35737685008416),(1657,70730204146716229030150216),(1658,128657692795013),(1659,15504023621),(1660,9445804952208547651729),(1661,17181712597),(1662,140754535751806),(1663,1053968771273293926),(1664,8634058123378244501636),(1665,1053968221517553861),(1666,831925026319303464896424378384),(1667,70730204146705235390537890),(1668,125357748199465),(1669,1053965472738410592),(1670,140754535850110),(1671,128657491853398),(1672,1031443076219551877),(1673,1144042963045359742),(1674,57430765657765662059315344),(1675,1148553157191975062),(1676,8634085154323267493984),(1677,2089180),(1678,6789163013784072274065),(1679,135255434240210),(1680,990909030104375495),(1682,1053963821054664758),(1683,311989604766107508682594058246),(1684,1144019866924589109),(1685,140752589340726),(1686,1148545463832068262),(1687,1148544911861424294),(1689,905319193217540233),(1692,77078097627279823079678096),(1693,9076843046385531412643),(1694,1153052362330144913),(1695,118761551593629),(1696,1053967671761666148),(1698,1053962173263577112),(1699,869290396399902854),(1700,35737685082153),(1701,35737685082148),(1702,990904628702060689),(1703,8634071641874781896728),(1704,2089189),(1706,1876188),(1707,1053931933741064346),(1709,8523220007107351937158),(1710,8449581680390435315910),(1711,2576168112700570624422408457125954),(1713,3579091739248066830367),(1715,1040457422232682653),(1716,455614528965879823710009999493),(1717,119688342168835247946956866),(1718,76775054443565583826583592),(1721,1040457422836760776),(1722,980486897386778786308777385990),(1724,572010484896129086),(1725,38387748641263419956830278),(1726,7971249446843354487133664939884576),(1730,98966516015165),(1731,35738289086505),(1732,120407261946010),(1733,125909249630372),(1734,810695216289267753),(1735,172879561151485218824493981046802707841030),(1737,1182071540700742935863330639093768475816304672),(1738,1067481769178464308),(1741,35738154696721),(1742,864760953953837120),(1747,1035926877187350589),(1749,12752019613),(1750,29319919527920163474628669),(1751,10140349680523839737973929577654507862107072307232),(1752,815244452360765526),(1754,200569862779104514964201865222),(1755,531476438982516743),(1756,900805694293991495),(1759,1153051811768410208),(1760,9371999953267922804862),(1761,2576123540209031158528194403041286),(1763,38387933203288546393972774),(1764,1416263397509954253663455898288411655410941958),(1766,1338772745269375909803418336673796),(1767,6789226070776596390038),(1769,4353827965996116385811),(1771,12752036003),(1772,55616823449457564566225030)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2481176,get4 s2481176 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2481176 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19d4338891d0d8d 0x2a242cf851b0a32 0x25c61dc81df16ee 0x1aa417f820d0c71) (w 0x151c4c689a50d96 0x18060558600974b 0x2e5c120822d152d 0xbec5668c050c02)) (q (w 0x1e545d2834706a6 0x35ec07f83df0eb6 0x21fc1f285471352 0x216c414887d09ee) (w 0x4942da854f0f76 0x49626480010662 0x1c7c391811d0ddd 0xb640af86370206))) (q (q (w 0x2e4c45f88ff05ae 0x4761a682111242 0x2e4c45f867114f9 0x23922a7c2110bbe) (w 0x22041a6854f0be6 0x33dc5324a7d9072 0x2a2a54bcd550a2e 0xad43638605077a)) (q (w 0x19e454e859f057a 0xd3417f8671047a 0x2f6609f8d889783 0xd3417f8bc11349) (w 0x3f41df890e9783 0x19d435483010b3e 0x1b2c363854d0cf2 0x299422085a297bf)))) (q (q (q (w 0x182420f8c37877a 0x153435e82f90d02 0x17341ec84bf148e 0x8341048bdf0c62) (w 0x2a5c4718bc1040e 0x226446082ef039a 0x153c47284850fae 0x20e4440834d0992)) (q (w 0x443588db14fa 0x4469833109ee 0x2a5c52442f9824a 0x236c2a788e505f2) (w 0x20e4440834d11a6 0x496092800110d6 0x237a17ccd871081 0x172c50645638ac6))) (q (q (w 0x159c21a84a294fb 0x61c37e8bbf15a2 0x29f42e588d697bf 0x44427b83e50ac6) (w 0x359c2b1c4c90002 0x1bd438e80ea987b 0x128c0e981e50912 0x74e1dc8a8913e2)) (q (w 0x361c422897110a9 0x158c17c85b5187a 0x21224b8c0010992 0xdf24b8c9711b0e) (w 0x2be45b6416982d2 0x146c28c86750752 0x2a242cf80e101d2 0x27c60f183b91432))))) (q (q (q (q (w 0x158c4b88d671a11 0x25c46c3884e92e3 0x16d45068d8c92e3 0x1f241ef4c3d87ca) (w 0x31062648c3c8f93 0x83462bc18714c5 0x1aac53788f91b26 0x23442a38b810d52)) (q (w 0x219c42788911172 0x16d44b883e51882 0x158e26480010ac6 0xf7c3ad87951749) (w 0x13dc1f2887f1af6 0x216c421887d14ee 0x158e26480010ac6 0x158a4b8c0f111ed))) (q (q (w 0x8f22b1c12505d6 0xb8443783810416 0x323444b8cbd07a6 0x1c3c1da80e101d2) (w 0x14ec632860315ce 0x21b46aa85171a4a 0xd4443085e915ae 0x218c42e87b7069e)) (q (w 0x28c21dac34d10ce 0x21a42a384850616 0x132408883b507ca 0x21743db834f06a2) (w 0x41a6886710c6 0x42b1834d195a 0x36d42b3430b824a 0x25a46454a318ad2)))) (q (q (q (w 0x28644e980e90942 0x274e24285e503c6 0x145c4e98d551105 0x151c59d82fb1462) (w 0x44427b83e510fe 0x132443e87bb10f2 0x442d835306aa 0x2b5e175884293a7)) (q (w 0x494185856313a6 0x158e1a18a528617 0x1c5450649d394b2 0x20d426483e5106e) (w 0x20a427b8827069a 0x2caa185c0010616 0x33c417082e7030e 0xd346c34b2b8686))) (q (q (w 0x2204000886b174b 0x20e409282eb10a6 0x11844e241258616 0x18944368adb03be) (w 0x1adc6aa861b0c5a 0xc2e29c88610bd2 0xeba620c03707a9 0x5c00c8433001e)) (q (w 0x31044e284b518c7 0x5546aa84550c4a 0x14e427981230d6e 0x31e61a68d8c98cf) (w 0x19d456fcadf0d6d 0x2e9433988551702 0x14e463c85471aaa 0x409284f30616)))))) (q (q (q (q (q (w 0x35b40c68ca88617 0x14e463382eb0616 0x36ba185c1250936 0x19ce1068a63030e) (w 0xbfa18cc1f30631 0x1b2c35486ab0ce6 0x23e44c68c5f134a 0x19d410481ec98f3)) (q (w 0x23dc4c68a6f01fa 0x13f44a241ed8a8e 0x10dc2378b3f16ee 0xa440bc86b70ad6) (w 0x28640f6835506a6 0x21e424d8d551106 0x17a42a387bb10e6 0x319c17588430a72))) (q (q (w 0x21dc43f885b0222 0xc2c41484c909e6 0x25120f6c001024a 0x214a185c0c116ee) (w 0x44463382eb1b86 0x22c42f487d71182 0x220441c812509e6 0x4405412583da)) (q (w 0xf9453e881883db 0x10c17e48b189ee 0x49440d4c858082 0x1aa43558d929917) (w 0x322a647c34d1702 0x426481111162 0x7b609281ed069a 0x201a458c17f1495)))) (q (q (q (w 0x24720f6c12503da 0x1aa435582ff08d6 0x2e4c4d286cb0ace 0x7b4406491d8d92) (w 0x7b6092881d024a 0xd342a389df18f1 0x201c407881b1026 0x1b2a4efc4c91016)) (q (w 0x1aac6bc84bf1b5e 0xd345c086770d52 0x44ef4a4b8a8e 0x20340f684f3024a) (w 0x149468c41ed824a 0x4940f6881c93bf 0x7b617c8826824b 0x18dc6c9817f17bd))) (q (q (w 0x1b2c33b86a90d56 0x40f642f98d92 0x2f7e15b838e83db 0x7341de8b71083d) (w 0x1aa435582ef0b4a 0x179442e86c90d96 0x362c0e68b2a9917 0x1edc6aa8d250b1a)) (q (w 0x2caa654c86310ba 0xed4654886d03c6 0x218c42e87b71082 0x4433882709be) (w 0x2cae0008868876b 0x21b20f6c3b503d9 0x322c1f2886f1ace 0x137c2a38a7d0b96))))) (q (q (q (q (w 0x30dc18543b590ce 0x4cc4368b030bca 0xd3c5cb833b0632 0x7341da834706a2) (w 0x2cac2a381ed05de 0x209c433880b09be 0x4443db885d10c6 0x14ec6aa41ed8002)) (q (w 0x2fec2a58c8e8617 0x38407482bd070e 0x29bc0f18a190e06 0x22a442488b3046a) (w 0xc661a68c851112 0x107a1c3c71f0205 0x1aa435583b58a36 0x151c4c68b430d96))) (q (q (w 0x24c446f88c9116a 0x29bc1068d671af2 0xd34642823514ee 0x62448e423591e2) (w 0x8d442888490a8e 0x8d6478834d1af2 0x30f453e812d11bd 0xd34000811107ca)) (q (w 0x315c525488991e2 0x83446e854711f2 0x321453b8a6f13e2 0x172c4b34931869a) (w 0x21540e98547131a 0x342418c893110a2 0x40888889046a 0xd344788c851af2)))) (q (q (q (w 0x1aac339423583da 0x172c53786cb0d52 0x151c47c8c5f131a 0xd346bc88d1109e) (w 0x408888f1046a 0xa7c1da423583da 0x1aac5378ae50d96 0x1c545068b810d52)) (q (w 0x20dc4128c2b0a8e 0x411a882b106a 0x1e7a11ac1ed069a 0x17218cc1f303f6) (w 0x27ca339c241164a 0x22c43b541e583ca 0x159c2b484a3086a 0xbfc6aa829f0a2e))) (q (q (w 0x1b2c33b86a90d56 0x22261a686c9134a 0x1dac28b88b10ad1 0x26cc30d861f0d6e) (w 0x1af41cb493189be 0xaec1c743978d52 0xe5c6e486bd830e 0x175c4b483b9077a)) (q (w 0x117c44443978afa 0x22261a68c850d96 0xadc1c781790d81 0xbbc0f981fb0f42) (w 0xd346bc88890a8e 0xed457246c18002 0x1b2435586a914fa 0xed44be49678d96))))))) (q (q (q (q (q (q (w 0x259c46e85e503ca 0x1aa435582ff041a 0x269436586750cee 0xd346bc86c91726) (w 0x7344b68a00876b 0x11741a68c851af2 0x151c46e82ef0bca 0x44447886c1076a)) (q (w 0x1f40a646c18002 0x5a61be8169011a 0x1b0611a86c103d9 0x145c2b4817908a5) (w 0x234426a85471aaa 0x2dc421f841e88a7 0x7344b3c59d0b3e 0x32fc46a82ef0b96))) (q (q (w 0x114c33a86a90d56 0x151c26a898d0d96 0x444360889111a2 0x411a81ed069a) (w 0x1adc32c85cc846b 0x145c31882070d6a 0x2b9436582ff07c2 0x20f4506867907ca)) (q (w 0x30ac2a387151702 0x411a8835106e 0xed211ac1ed069a 0x44440d85471112) (w 0x137c40781ed0002 0x7b611a8819100e 0x355428b8b731461 0x269417f8301041a)))) (q (q (q (w 0x4446ce87bb10f2 0x21f400084df10b6 0x1bec5688a30846b 0x82443f80fd01fe) (w 0xbfc18081e5041a 0x1b244d286750d52 0x137c3dd887310f2 0x220c6ce85e510fa)) (q (w 0x442d8111046a 0xed66ce8a30846b 0x4d628b81350675 0x128c34083bd16d9) (w 0x286407080e9093e 0x2aca229c2d103c6 0x4d41da45cb8422 0x8d41a3835506a6))) (q (q (w 0x1eec43c8111101a 0x441484df10b6 0x1b2a09ac1ed10fa 0x7b65378d7b16b2) (w 0x14a411ac625108d 0xed635a84510d66 0x2aea0a3c16f028d 0x132c0f646c181c2)) (q (w 0xd342a7812c83db 0x1c5629c8d54825b 0x126c00088ab1015 0x201a444c135174a) (w 0x20f42e689d30176 0x81c1ec85bd0c62 0x19dc5f884bf0d96 0xd342a384d51702))))) (q (q (q (q (w 0x4944448827106e 0x340a05dc001026a 0x23c1be48898a4a 0x25f64618d549157) (w 0x16941d988c3096d 0x179443485470936 0x2e5c01c882c8b4b 0x126c40588c31a7e)) (q (w 0xd1c19c81c30f72 0xbbc4be886d0b4a 0x209c42080010936 0x2ec09a81250002) (w 0x151c26a8c788b4b 0x25f61a6884510a2 0x1354542891d1381 0x206c410880f0a8e))) (q (q (w 0xd346aa85390a2e 0x18b43128018923b 0x124c01c86b70402 0x27065158d3f0a72) (w 0x19d435486ab12cd 0x151c4c685e50d96 0x270440d881f101e 0x25f448e82ef039a)) (q (w 0x4d40928111025a 0x42d2834d0176 0x1e6c23686fc8177 0x16f4096c639083e) (w 0x12fc365856b053e 0x1aa435582ff11f2 0xd345c086790cee 0xc1a2d2c4d50a8e)))) (q (q (q (w 0x2ee09a81250176 0xcfa183c02701d9 0x1ada0a3c339028e 0x259e29c891d967e) (w 0x4d40928a2b0926 0x2ee05d880d0176 0x134c2f083db1805 0x177c2a7811c826b)) (q (w 0x2a5c46d411d869a 0x25c24bec8d30a9f 0x13c4d681291516 0x30dc1218179041a) (w 0x77c5bb838f1782 0xd343eb8899056e 0x21ac41c888111b6 0x23c405d81250002))) (q (q (w 0x23944be88e31492 0x20e444088d3023a 0x22643eb800110d6 0x47605d81111182) (w 0x304446dc6251a15 0x28ac29c84930d6e 0x2ec08e8125103a 0x4760ea82e08177)) (q (w 0x3a465e8125912e 0x2efc36448f1942a 0x1c3c478851b0aca 0xe2c15982bb0df2) (w 0x23c61a18b9d0712 0x25d452181f10f7d 0x34942c686270bf6 0x2c9c38749719aaa)))))) (q (q (q (q (q (w 0xb5407489758dde 0x7a417082e705a6 0xd3c5cb89711922 0x202c5ce88f1068e) (w 0x218c42e87b70686 0x1efa4b8c4df10b6 0x21023dfc1ef03ea 0x25c405d497d92ba)) (q (w 0x219c05d897d0002 0xabc53c49718002 0x2fc41c48a53040e 0x27061a185ff069a) (w 0x1b2c0f685bd1109 0x264a0f6c54714de 0x29bc36581ed0b7a 0x79c07649938a8e))) (q (q (w 0x1a6452980cb03aa 0x1b2a4f8c2e313a7 0x24ca4f9c45f08ba 0x25744044933865a) (w 0x26942de82fe9403 0x151c5068d7b0d96 0x25744284a19869a 0x25464a88ad69487)) (q (w 0x15b2525c0e91731 0x29e60c3838f015e 0xf6c531c29f14c5 0x23e46bd86cb030e) (w 0x32142a385a51432 0x28661a684df13e6 0x32144f98d7911e1 0x29f64b8834d09be)))) (q (q (q (w 0xaec1598aaf0205 0x358a545c389173e 0x28645e14a978a96 0x214450cc34d0a8e) (w 0x25c40008a7d108a 0x29f44ae80ba94fb 0x2a340d9821894fb 0x17c456888830e72)) (q (w 0x21dc2ea88851462 0x7b42de86a9053e 0x263407f86cb1326 0x174443f85471af6) (w 0x2ec119811114de 0x137c3dd887310f2 0x137c2f18a8883db 0x2a3653e887e9327))) (q (q (w 0x167c3b385e31595 0x1a0425086a912d2 0x292c0f48b6d12c6 0x146c28c81891106) (w 0x26a46bd80fd1462 0xd4c5468547090a 0x21e408881ed06aa 0x25c416887bb10e6)) (q (w 0x29f44a88a7d09be 0x32c17141ed8176 0xb4434c83431516 0x22e43e78111109e) (w 0x298a518c95d069a 0x2fc462f86cb0b7a 0x17442d280ff030e 0x22443e78001109e))))) (q (q (q (q (w 0x28c42a3834d1172 0x2ec4b881ed10fa 0x21f2518c0bb12ba 0x2ec427806f1382) (w 0x28c427388ad12e2 0x7b605d895d03da 0x1804260871314fd 0x1b2c1c486770532)) (q (w 0x151c43187b715b2 0x1ada4b8cb9d10d2 0x230c5ec8c11192a 0x7b40bc849b1016) (w 0x7a45f049c18002 0x355430d886d0bc6 0x27042b485170d6e 0x21a443085470686))) (q (q (w 0x40f684c909e6 0x18b45438ada9383 0x230c51586b70926 0x25c41a3849b1016) (w 0xd0c4e0811111de 0x274a461c00103da 0xb444eb82e31af2 0x13241a188ef869a)) (q (w 0x230c0f6849b0222 0x126c08888ee92e3 0x23be1a188c303da 0xb443d5880f13e1) (w 0x23740f48a529383 0x23d44e08d3f0792 0x7b424d811109aa 0x23bc1a189711186)))) (q (q (q (w 0x23be5ec8ab89187 0x5e435b8c110c4a 0x1ecc422884b0b4a 0x44be8a430a72) (w 0x25740f680bb1186 0x2ec4618a010176 0x230e4b3880c8b4b 0x23d60f685a50926)) (q (w 0x2dba148c2911019 0xf6c26284bf05f6 0xa440f649678bba 0xa7c5df42918b4a) (w 0x17444c686cb01fe 0x26aa4b8c54714de 0x272428a49c18bc6 0x89c1e8866710be))) (q (q (w 0x220c4c78d030446 0x18c44e086030b9a 0x1e6c5be85f50c72 0x259c37e8bbf110a) (w 0xecc4b8835506a6 0x145c234846f096a 0x5e42b484370ad6 0x21cc43c80bb0522)) (q (w 0x13542a387bd0f76 0x21dc000885b10fe 0x7b427983e10b4a 0x124c5db429191ea) (w 0x7b414888c30a2b 0x25742d288430b4a 0x55c39541ed8176 0xe241c582950156)))))))) (q (q (q (q (q (q (q (w 0x16962c68c9e8523 0x17445f883430521 0xd343eb88c10222 0x40f6886b1102) (w 0xa444ae88528523 0x119a05dc1ed0176 0xe2c53780ab052a 0x7544ba41ed8712)) (q (w 0x3840f683490523 0x2e7c14aca5301d2 0x1f8c694846785c6 0x21c416888cd114a) (w 0x2ec44388e70002 0x28a40c6855c90bf 0x189463b8bd9027e 0x236429c86b70c5a))) (q (q (w 0x2ec41180bb10be 0x21ae02b8bfa90bf 0x23b410889ef05dd 0x230e1f285e907a6) (w 0xecc47aca6511c1 0x22dc2fc85ab12cf 0x304463b858d1186 0x145c31488d90a52)) (q (w 0x230e4438d551046 0x1adc30d81df1541 0x1f8c08881d30a2e 0x239c26f885f114a) (w 0x23820e9c0bb0bca 0x29142e683d9148e 0xbbc19c85f30386 0x81c17d834711da)))) (q (q (q (w 0x77c11e870313aa 0x137c46687e3056e 0x4440e988b70bca 0x4438885f10b2) (w 0x23ac05d888711ce 0x21c442f88591186 0x605d88d90002 0x30440e9c62518ed)) (q (w 0xbac63385150d6e 0x108425947038a72 0x208a210c3c91386 0x216441f80010e06) (w 0x21644ae80bb10be 0x7b2000c0bb10be 0x2ee01685d10196 0x7b65cf8ce117dd))) (q (q (w 0x2db461180e10ff5 0x1d942d1859d005e 0x15b20f1c5e503c6 0x29ec3fd4703830a) (w 0x36b4364485f89d6 0x1e9a461c6ab0a86 0x25c602087cf119e 0xe8c44889eb0fe1)) (q (w 0x2c146024975874e 0x1c0438f805f00fe 0x21944f583bf0dde 0x219633f82d305aa) (w 0xfa42b58d7b15d1 0x1c7c3a983c307de 0x27ac01286ef0dd6 0x272633f82d305aa))))) (q (q (q (q (w 0x225c478cbeb11e1 0x25d45aa80e905c2 0x442f8a1512e2 0x1bc447849d38686) (w 0x3a44e981d511e3 0x2d541a18a150d82 0x442f897512e2 0x2bc5ff8be493a7)) (q (w 0xe442b6834f1832 0x274c3fd81851236 0x25c45aa8343173a 0x2be000885f12ea) (w 0xb4c16a80e911e1 0x43fb82e105ce 0x46aa880103d2 0x21944e448f18a2e))) (q (q (w 0x233c1c8834d0472 0x288448d8a9f139e 0x219628d88f1030a 0x180438f8b050231) (w 0x38c57386ef014e 0xb9c5f282d305aa 0x233e1a6818505c2 0x233c6aa81e911a9)) (q (w 0x22e40c2891b0722 0x2bc28b88650ff6 0x25c44ba8343173a 0x2c3a057c00110be) (w 0x238a432c6770d52 0x285428b8d5503d2 0x39c53d834305ce 0x405787ff11a6)))) (q (q (q (w 0x1bbc380805e815f 0x23c63128d44919f 0x25c629d85291a89 0x14f24bac13f1a89) (w 0x14a40a849c994e6 0x1ad422889c882a3 0x273e6b989bc9393 0x151c4a984370785)) (q (w 0x13842548005020a 0x12a66028118800b 0x288408a802515fd 0x26344f5854b0aca) (w 0x19fc16982d5134a 0x2a3c17289630cf2 0x138407387bb10e6 0x21f400087ef1102))) (q (q (w 0x14a455b4953815e 0x76448749d38a76 0x21e430185a51106 0xecc0e687bb10e6) (w 0x7a444141d98062 0x7660ec89d2921f 0x7660ec8d55121d 0x11c402f87050ee5)) (q (w 0x46c0548b1b07de 0x1c1627084ab0ada 0x12ac64b81d91019 0x220427080e715e6) (w 0x275600087ef03b3 0x2754487c189121d 0x254e057887d12a6 0x794378861d0ecd)))))) (q (q (q (q (q (w 0x78c2f2867d05a6 0x62444182e51846 0x21e4547851b0a32 0x1fbc07387bb10e6) (w 0x4057888110fa 0x11d4318866683c7 0x180c30e8ab70c1e 0x225c43b87670bfe)) (q (w 0x26d41df83b9167e 0xd844418269027e 0x27ac0c483390676 0x19e433e867f10b6) (w 0x146440682e512c6 0x21cc43c8a8f0a36 0x138407387bd0f76 0x20a400088810fde))) (q (q (w 0xd1c057887d03c6 0xa742e041e392a6 0x1fbc48781d883cb 0x2bc43e800103c6) (w 0x2b043b98d04815f 0x1fe43b341d98dfa 0x128c2a389a9087e 0x1ff41458603094a)) (q (w 0x1cc1348d450906 0xcfc60882f314ae 0x4f40a28333029a 0x1f9c17581791186) (w 0x1f3415b838f0712 0x1fdc17781f303f6 0x62454b82330fe2 0x78e00087ff14f6)))) (q (q (q (w 0xbaa172c39705f1 0x28343fe42f98666 0x19d436442e585ca 0xb941dc896d0b3e) (w 0x1fdc0f188010bca 0x1ffc53d87a70fe2 0x363c3fe41e38002 0xd3453d87ff0f4e)) (q (w 0x1894316897485cb 0xb9428b86b70fce 0x1fac0f183470676 0x1ff20f1c001015e) (w 0xbac18f87ed1432 0x43f487ff0fe2 0x7bc0fa87cc85cb 0x417287ea872f))) (q (q (w 0x28d20f1c0af03c6 0xadc5d442e58a76 0x15a42a38850894b 0x230e27081850ff3) (w 0x1adc21586251729 0xd3442083390676 0xcd415b838f068e 0x446185170466)) (q (w 0x2bc42981e3030a 0xc5c1528c26921f 0x21041898dab0672 0x2b4a4a9c347069a) (w 0x16042bf80e501be 0xee42f1859f13ea 0x25b628b8d5510aa 0x25b43fcc7f910a5))))) (q (q (q (q (w 0x138442588450f66 0x26ca4b6c853030a 0x21424bac38b0502 0x355442a8975141a) (w 0x214c1c787f90a2e 0x25d63128a228ff3 0x103a154c2a90c95 0xf643d1846900ce)) (q (w 0x151c6bd8dab0ad6 0xd1c5cb885109f2 0x25b442485ff0ff2 0x20940c284e10002) (w 0x2bc42981e3121e 0x2c7a033c0af1012 0x12940f147f989c2 0x243e15b8a82894b))) (q (q (w 0x1dd438686a90c69 0x18d6238876f0eda 0x11c43548d7d0edd 0x1db6589856b0d92) (w 0x20da4b6c5e71511 0x27562b489a98a8e 0x107c6aa89311075 0x1b2c36482990d52)) (q (w 0x145c41587af1062 0xe3c4ea89a90a36 0x61427084a51646 0x17ec33344a583c6) (w 0x1b1c31888dd0c52 0x2d4c15782b3177e 0x2a5c4f98993071e 0x11a42b4854718ca)))) (q (q (q (w 0x1294270856d08d6 0x26a60f181850ff2 0x4640df82130209 0x24bc13c87210de2) (w 0x1b1c14c86f9025a 0x39433f86770cf6 0x105421a8b1b0946 0x27cc64b8b530c6a)) (q (w 0x151c2b68a971646 0x6141c7891b0ad2 0x1fe411984e114f2 0x78c25289a9030a) (w 0x58c07c88dc84f3 0x24c439480f3026e 0x61420f894515a2 0x1b2c4f985190a36))) (q (q (w 0x2272079c6c90d52 0x3cc09bc3a30b42 0x145c6aa86c90cea 0x19d409b8bbe81e7) (w 0xee42f1859a82c7 0x27cc4a2860911ba 0xa6636385470a96 0xa6431ac3a9026d)) (q (w 0xacc079854b02c6 0x146c3fc86bd0502 0x9e428b8d550a32 0x6141c789f30716) (w 0x19d409b40f383c6 0x46a09bc6c90eda 0x168425083bf125e 0x2b0214cc60911ba))))))) (q (q (q (q (q (q (w 0x58c36382990c6a 0xacc09b854b0a8e 0xe3c07986bd0502 0x8cc270838b13e6) (w 0x146c0f181850ff2 0x129413c85171aaa 0x19fc10d81be81e7 0xfc425181378b7e)) (q (w 0x11c402c83ef07d6 0x2d4c560826b0b0e 0x9a419c416389c2 0x58c21d84390516) (w 0x1ccc361856d068e 0x2fd408c86fd0ee6 0x2b9c390810513ee 0x325c2b48547069a))) (q (q (w 0xd441a7870f16a6 0x58e0c284e11626 0x128c1358587026d 0xfbc56783eb07e2) (w 0x2fd40b182b7125e 0x4144fb811901ca 0x2b9c38787210e66 0x2d4c1a78351069a)) (q (w 0x151c2b68b13192e 0x13840c285690d86 0x9d41518666826f 0x58e2ea8339148a) (w 0x58c12185bf0435 0xf0c251867f037e 0xf74145861b0c3a 0x180c13585870362)))) (q (q (q (w 0x1dd45fa87350eba 0x41438f87230e82 0x28c08d811901ca 0x319423682bb0152) (w 0x151c3618469026e 0x2c4c59185690ada 0xd1c2708b53192e 0x1fe41a78351069a)) (q (w 0x4160f180f3030a 0xce435b82690851 0xd1c0728075026f 0xd3c38687070a2e) (w 0x7c5e3416386a2 0x58c08d8137003f 0x145c1a78351068e 0x13840c28b130a36))) (q (q (w 0x6bc0aa881a82c7 0x15ac13a8547012e 0x1cc0518a870386 0x4dc19c86b705de) (w 0x58c1a38185013e 0xa3a039c51709c2 0xce435b82690c36 0xd1c072807502c7)) (q (w 0x46c00f81628437 0xaec38687070436 0x138458980730702 0xd3c1a88347030a) (w 0x1fe4082851b0a2e 0x78c0c280670002 0x31746ec401f81e6 0x2dc4089855080e7))))) (q (q (q (q (w 0x177c55a40f38486 0x41611d8243053e 0x414089851f1439 0x1b2c33b86a90d56) (w 0x153c47241058d92 0x20e41218a490bbe 0x23942a78a4882c7 0x21943638c4b01e6)) (q (w 0x4140b181130aa2 0xadc1c7818102f6 0x1f5c44c88c11072 0x2232079c00114f6) (w 0x2cc42c081b90c3e 0x90c24f8055132a 0x7ec4718a49047a 0x37c17781c30036))) (q (q (w 0x1f5c44c88c101ca 0x145c09b41059072 0x2bb45e384870a12 0x2ddc4fa83bd177e) (w 0xbbc0fd88e31492 0x46c0288dab0036 0x337c41c88991182 0x207419d813d0266)) (q (w 0x12aa099c7d70aa2 0x1adc5e385170056 0xa24143861b088a 0x41459481330706) (w 0xcec09e833904d2 0xadc1a38351069e 0x230466f883901e6 0x20740008a7b0fae)))) (q (q (q (w 0xcfc15381688057 0x3ce0fa813d172e 0x207460882ef023e 0x4033802b05f2) (w 0x2fe200fc01f03c6 0x17a4121402b841a 0x39458b406780b2 0xdfc24d801e820b)) (q (w 0x4ce5e5811f8d76 0x1209bc67f0945 0x2b9c3ab872103be 0xd3427489f7157e) (w 0x13840828351069e 0x13840c28b13030a 0x58e0c28704800b 0x61448d827d071d))) (q (q (w 0x2b9c0e786f082d3 0x254c06f80f11942 0x21143d9811f000a 0x8cc19a81051096) (w 0x1fac27081851012 0x126c05781330002 0x47c0b486bb06fe 0x126c05781330fd6)) (q (w 0x161bf86bb0002 0x1c16d8d6b0d01 0x21540eb8b6d0de2 0x145c28d849d1aaa) (w 0x211406f80e51186 0x212c27081851646 0xd3400087eb0f66 0xdfc24d80af023e)))))) (q (q (q (q (q (w 0x982003c1330d76 0x27416182a50bfe 0x129c424892f013e 0x355442a81d71602) (w 0x13c01181630a2e 0xd8400381150236 0xd4442083391012 0x7341a3834d069e)) (q (w 0x61442587b5023e 0x209400087eb09c2 0xdfc24d80af000a 0x1fac0b481330d76) (w 0x2bc000811f0266 0x1635d837f0936 0x1c3a003c1f3132d 0x2f2c00f41058302))) (q (q (w 0x1aec24d80af10a6 0x282a002c00506fe 0x7dc24c401f8d4a 0x201c0fa879c823f) (w 0x58e6eb878a8267 0x5a624284cd1801 0x6061d283a90b7d 0x78e1f185ff129d)) (q (w 0x1a240a38513067d 0x7160e283b08437 0x9ae27a806f03c5 0x17fc4da8c2f0139) (w 0x43409c80da84f3 0x9e4112825e821b 0x2ea09cc5ff136a 0x164120429982ae)))) (q (q (q (w 0xb6e0bd8b488547 0x31a1e1c15b0e55 0x148c40b43f180c2 0x18942918d408853) (w 0x10ee35986b508a2 0x33ca222ca6d1011 0x412243c017001e 0xfc052410582f6)) (q (w 0x5ee3528314814b 0xe2c488829914a5 0x2e2418042998d32 0x38416a82e28933) (w 0x129657086b6893b 0x94a253c06904b9 0x113c6204253854a 0x13a63528d3a854b))) (q (q (w 0x2622284c6a10c8d 0x1a8c68b45138d46 0x153e29589de8a3f 0x29ba2a8c56110bd) (w 0x29c42e8458194e2 0x174635186888b0f 0x2b3231ac69b1421 0x1a6c0b44647808a)) (q (w 0x1b1e5388a2c82d3 0x35ea382c3271a71 0x176c2e547298d2e 0x176e3378dc68b97) (w 0xed2337c0091ad1 0x315457e472b9282 0x1d063528d1e8e6b 0x26723b6c3a916d9))))) (q (q (q (q (w 0x1b9421d478b8dca 0x4d634d81348877 0x4b2039cc5500e5 0x2d540ec412d88be) (w 0xa461a1829083b3 0x1c123ebc6e7174d 0x132c39447058d46 0x172e34e85ca8e53)) (q (w 0x2a8234ec6a51875 0x137454447f98bc6 0x2ee16f80ba9073 0x114a148c1e70521) (w 0x2ac1e1445394e2 0x2e3a1e1c38b0712 0x53c01a813b1156 0xc02422c15505de))) (q (q (w 0x214e0ab8afb0cf2 0x554177803502c5 0x67441288451482 0x6458a41638a66) (w 0x7242cb4845801e 0x8a418d41c98c2e 0x10c2e145978d4a 0x2941214617808a)) (q (w 0x2196029886a90bf 0xc9c037801f03c5 0x217c1c841e389ea 0xeaa42fc34f06a2) (w 0x17f45c1486b8072 0x226653880ae911b 0x3362315c62b0b55 0x18b442348ab83ee)))) (q (q (q (w 0x230e309833e9183 0x12540e38361021d 0x1c40198b82821f 0xf242068407017e) (w 0x10dc61f856a8067 0x71e2a38bb2817f 0x11c226bc4d71279 0x20ba471c56b086e)) (q (w 0x17942f188b5182a 0x143fd482f8bae 0x1a3435d837f0002 0x35142998ca69263) (w 0x1b944198c9d0c5a 0x24f61a389310fce 0x20cc64e8ca71b29 0x253e40486e50a66))) (q (q (w 0xee430d88331025 0x7a41708c13153a 0xd0c41789310dca 0x20be1a38931129e) (w 0x1eac42f88971ae9 0x2be430d8833100e 0x3a433c83a3153a 0x158417382e11826)) (q (w 0x1b944c1485f8d1a 0x17941a1885e92a7 0x78c52c8953100e 0x22ec417894f0dca) (w 0x78e4988347127a 0x32744198ca71579 0x207c417c6e50a66 0x78e498834703c6))))))))) (q (q (q (q (q (q (q (q (w 0x78c42fc6e51a55 0x20ca0f1c34d1262 0x32744d18ca71182 0xd1c0f18cd11032) (w 0x1f320f1c9310ac2 0x2bea419c0110012 0x305c1c582e10cf2 0x1e2c49848c183d2)) (q (w 0x24f655286648f17 0x1ad44a7c6250851 0x23ba4c1c6b308a2 0x14cc35c8ca70c5a) (w 0x1b9445d8809033a 0x1fe416f8c2091df 0x26261dc84e30bc6 0x12ac25182df093d))) (q (q (w 0x262430d86b90a2e 0x178c27183b9061e 0xd5c135430f8dca 0x2bec1e189af0f8a) (w 0x3a433c82d3134a 0x7a415982e705c2 0x2ac24e89f30ac2 0xd0c34683890716)) (q (w 0x24c44778d87061e 0x2372055c78b03c6 0xe2c0ad81571676 0x22ec42a8343182e) (w 0x1e2c05587db118a 0x2ae0f189310ac2 0x2920adc2eb0fd5 0xe3c121820d10a6)))) (q (q (q (w 0x1a340ef82b7047a 0x217c052c9f30bca 0x25f2106c9310ac2 0x202c4a98861061e) (w 0x8343c58931104e 0x305a135c1e30156 0x27cc346838b10a6 0x78c4988561190a)) (q (w 0x58c403426b84d6 0x58c4ae844482c7 0x8341bf83430dca 0x1aec05581e30f16) (w 0x24c2055c26b1262 0x219a055c0ab0876 0x361c052884f1176 0x1fec0f189310ac2))) (q (q (w 0x2302052c0ab11aa 0x78c49885610d1a 0x213c46a87cf1172 0x1fec052883512ba) (w 0x257442783430156 0x2ac3fd80a5106a 0x3a40f382e6814b 0x78e45d885082c7)) (q (w 0x79e31486e50d65 0x16b2106c0a51262 0x1b94536426b975a 0xd5e0f782ee861f) (w 0xc3e346830f0009 0x260a1e1c625102d 0x1a34002830f0dca 0x87e10f81ca861f))))) (q (q (q (q (w 0x1ad42288a6d129d 0x366a21dc6e50d66 0x167a16dcae705b6 0x14fc3e844458eda) (w 0xa2401480748edb 0x353404e4029851a 0x1f4c4a240758a62 0x7ec1774531912a)) (q (w 0x640c8807490a7 0x2f1203ac26f04e6 0x61458941918d22 0x230632086d890bf) (w 0x23be22d8bc51179 0x2cb2298c8bd0a61 0x1174477494f82b2 0x10cc00b884491df))) (q (q (w 0x114464a86b2908b 0x156c52286d69307 0xce4543813b0122 0x1ad429486b30676) (w 0x262424d89c89313 0x262636d83470876 0x114435986111089 0x184636986b51536)) (q (w 0x2cec29f86db0da9 0x1a8c36d8610932b 0x15c62b881548c23 0x25da4cbc62d102d) (w 0x31da4b9c9730c5e 0x2624686499d950e 0x267435949a9861e 0xcec4e4813f08a2)))) (q (q (q (w 0x262424d83471352 0x3c42cb499d861e 0xbac62283329353 0x4444118b9705de) (w 0x2624187834706fe 0x272666586b6935f 0x26764ce830f13b9 0x262466f8b67107d)) (q (w 0x26764ce89af061e 0x8f42b4829d1a4d 0x214c04f88eb0bca 0xbbc3c7809d039a) (w 0x2e5c1b0827304e2 0x23343f183470672 0x31dc17985170fca 0xe044118c110a52))) (q (q (w 0x26bc66f883f0706 0x1adc187898909c2 0xc3c4c4899d1392 0x13941228a14933b) (w 0xc3c4ce885901ce 0x267442c83431312 0x31da4cec989061e 0x26be64e8a870c5a)) (q (w 0xc3c4ce8823068e 0x14a40e949899312 0x267635a84510d66 0x246a4e4c34310b1) (w 0x2b741c549d59312 0x277e1b9831493af 0x102a4f5c63f1089 0x14bc214406d80da)))))) (q (q (q (q (q (w 0x10a436e86b48853 0x10a636e8a6d1926 0x236a4f7c6251579 0x114435989891236) (w 0x10a436d86b50a52 0x10a64c4842913ae 0xcd24ebc47d13c9 0x29b22cbc3170b2e)) (q (w 0x239c41189e593ba 0x10a6187842913aa 0x54e0a980b5029d 0x275613e82810b39) (w 0x146c28c84a10889 0x26cc350879e93e3 0x189455e8845002e 0xb9429486b30c36))) (q (q (w 0x7d40f78d1b0db6 0x44417c82ef039a 0xd0c55c42f986fe 0xb9429486b30c4a) (w 0xbe42148d1b0db6 0x2084535881285cb 0x15b44d9899308d2 0x346c35985171672)) (q (w 0x9f4140881d0db6 0x10a44c4838f055e 0xbe621d82e509ca 0xb9417c843b15b9) (w 0xbe61b9861085cb 0x15844f242e585ca 0x3cc6224611861e 0xadc41f8c1105de)))) (q (q (q (w 0x18444738185071e 0xb94187898906fe 0x18445d488e681e7 0x337c41f8989056e) (w 0x208c18782e501e6 0x10a44e482e5061e 0x30e2079c30f05ca 0x1a1425a42e583d2)) (q (w 0x18460f8825e8853 0x34ba473c58d1089 0x340c31549898452 0x272624988448c57) (w 0x2bd24f2c5271911 0x2d1c31d49f78a4a 0x110c1464a0b88be 0x5660ac8cc48887))) (q (q (w 0x1a441ed85dd0b85 0x69c6a38000941b 0x161e0af85869423 0xeb250ac5fb04cd) (w 0x28664e181f303f6 0x287636c86510da9 0x27aa510c50b0969 0x27ae29386d90a6e)) (q (w 0x14b42ad86a306e6 0xd44c04a238a4e 0x5d40a6894b0636 0xdec4f5816b02e2) (w 0xbbc3518a230126 0x5d6275880282d7 0x1e5e3cf85d70f2d 0x47a3cfc31f18f5))))) (q (q (q (q (w 0x156c62149818bbe 0xdcc19c83610386 0x27ae24982ef0d46 0xc7c511c20105dd) (w 0x12d425884fb0796 0x28b619089eb02d6 0x27ac5168ac505dd 0xe40e249eb8d46)) (q (w 0xbbc2e88b971532 0x5ac25a86bb06e6 0x28b601c82ee838b 0x20b46ad80350341) (w 0x2a64087807501ae 0x2e5c1b08c9d038a 0xdcc17783390676 0x5ac35186bb13d6))) (q (q (w 0xeba03ac321063e 0x214c54c810f83e6 0xdcc1778b97038a 0x2e8a03ac0750d76) (w 0xbbc1858aef1392 0x43e0fd810e82d7 0x20a203ac07505d5 0x257a0d0c88303be)) (q (w 0x27c441c41c58092 0x178c4fa80e101d2 0x1a021b0c3b909ba 0x8407780cf019a) (w 0x2efa26ec1150232 0x20e636286cb052e 0x130425f80ff0c8d 0x12fc07e87c892bf)))) (q (q (q (w 0x1f2626784851676 0x1d6c07e83df0985 0x15343b3890d1393 0x27ae26784850f92) (w 0x17d4518c6a118e5 0x29065848940946b 0x1a8c18a8a3f14a1 0x292629c87e6947f)) (q (w 0x540e1893b0435 0x186c2bd80a50402 0x1fa42f285a30b3e 0x25a440186a5063e) (w 0xcca525c8010766 0xe5e17582ef072e 0x1f9a52bc5251a9d 0x20042b089310e2a))) (q (q (w 0x1c565e587eb03d2 0xa624efc6a313bd 0x29243c54a63869a 0xecc51785a294d7) (w 0x355440085e31466 0x1e2c3fa87ff0e2a 0xe4525471594d6 0xbbc25a8397039a)) (q (w 0x5143c5837f05d6 0x18b43128d450926 0x1e2c524878b0d6e 0xe5e3c5871519ba) (w 0xd343f686a50b2d 0x131462f80f1068e 0xf643fe88a70a8e 0xe5c3ff868d06fe))))))) (q (q (q (q (q (q (w 0x28ce2a384c48b2f 0x1c845558bd50ffa 0x2fb45b286f90c8e 0x1fc43d38343173a) (w 0x1ffc2da868d0fee 0xe5c3f5871507ca 0x29263f488a705e6 0x19dc1a389a90981)) (q (w 0x18c42a38b7d0d96 0x8a42e687fd114e 0x1ffc3468a490bee 0xa622cbc5970e2a) (w 0x1fdc3f887a70686 0x165c3f6834d0d1a 0x19aa14cc3970fd6 0x5cc1be439788fa))) (q (q (w 0x165e44c888682e7 0x172c18182a117f1 0x274a38ac211117e 0xa8a3ffc80d0c4a) (w 0x37c4f842a38bc2 0x179c659896d158e 0x179e3208c5a81bf 0x145444ccc630961)) (q (w 0x25b62958998914f 0x20a444289171105 0x26a61a18cae9333 0x19744df81f10759) (w 0x340232ec88d0bfa 0x16c2446c3cb078a 0x40a524c00d03e6 0x292e18182ff02ba)))) (q (q (q (w 0xe7c1cc81a506bd 0x1bbc02983f8834b 0x28944a2870f08d6 0xdc22783d687f3) (w 0x113e267819087af 0xc0c15080fd07f1 0x19f42c285830ce2 0x283451e85c50a92)) (q (w 0x1a4410883db026a 0xf1461641358bd2 0x17e44d043c58a6e 0x39607289f487f3) (w 0x180441c86fd0e9d 0xe4421b84d7069e 0x151c5ce81851236 0x1caa235c0f314e2))) (q (q (w 0x11ac46f48398dca 0x11ae3ef88a11192 0x2084235883911c9 0x9fc1c8446b81e6) (w 0x134c237856691bf 0xf444e2800e89a7 0x40ba49f595de 0x1c120bac9ed11ca)) (q (w 0x27b619381091a3a 0xc9c11084a70e09 0x4241558316894f 0x2082155c321002a) (w 0x3cc46b807580ea 0x221445d88ed1006 0x2a1c6088cfe941b 0x2ea41a38c9d0d6e))))) (q (q (q (q (w 0x235c4108539056e 0x1a340008803000a 0x221450686bb0ac2 0x1182506ccdf107a) (w 0x1adc51384618c36 0x23a403385e5116a 0x73418c883d056e 0x14ac41082ef19be)) (q (w 0x23a64428a0d11ca 0x23a4512c8bb1005 0xc8418c82e891d3 0x235c07988030156) (w 0x2ae476888511d2 0x1ae218cc9431041 0xf54152844d0ae2 0x13bc410852d096a))) (q (q (w 0x125407988d70632 0x2c51280f311ae 0x221450688e50156 0x22d45e58066854b) (w 0x14ac25884ef056e 0x20f424a8a0d11ca 0x235c05582a51156 0x1d44428a2501e6)) (q (w 0x235c0798a2480eb 0x10aa03ac88500ea 0xcec19c8cdf18fa 0x2c7403a40ab9176) (w 0xa963128cfe80eb 0xc6623c84ef1ab9 0x114441085290549 0x10ae37386b50d66)))) (q (q (q (w 0x33fa2b8c1f70b65 0x20f629d85291926 0x1447688210db6 0x1d4437869311ae) (w 0x346c21588850876 0x1a4c46b800511da 0x221421d807510de 0xd465a48b58856)) (q (w 0x23a621289e5027e 0x208435b82ef054a 0x48c19942a5916a 0x55425b849518b2) (w 0xa9422a844d1126 0x1adc41082ef05d6 0x22d421580750fc2 0xb8a03ac8b519ca))) (q (q (w 0x232445087df052a 0x215c5cf82d114e2 0x33bc46b429580ea 0x298a14ac8ed052a) (w 0x29c446488a10fbe 0xa5614a807510ae 0x57405380231985 0x45408d838b0722)) (q (w 0xb8c16982e7030a 0x23b417c886e854b 0x11ac4014295852a 0xa5435d800102ea) (w 0x5d61bf856114e2 0x1d60ba80751b4d 0x2fea0bac4f31705 0x45c18180e301ba)))))) (q (q (q (q (q (w 0x2d6c1688a711942 0xbe61108610852b 0x2212215c063188d 0x1ad203ac0750dce) (w 0x69203ac075107a 0x1d44104455865e 0xe7c166835e80eb 0xc4173446b8736)) (q (w 0x32d2308c0e90d9a 0xd7419c46cd827e 0x285c60f87648fbf 0xab432547658bca) (w 0x1d421d88e48c97 0x197c32d85ac80eb 0x37407a80d48b5b 0x1d2c3a486f10e4e))) (q (q (w 0x1ee43e0803d06b2 0x24008878f0a3e 0x356024804b0026 0x9d206ec11109f1) (w 0x135c28b86b7150e 0x147c3f280950672 0x6143ea80490096 0x24008801b0f4a)) (q (w 0x2a1c21940f58026 0x24ec6088c9d0cb7 0x4406e879d0e4f 0x135a06ec0130012) (w 0x1e94057818517ce 0x4c00480110036 0x29cc32d40af8fca 0x1b9c35a86b308a2)))) (q (q (q (w 0x124025851f015e 0x1ee43ea868b0d0a 0xc7407a40af81ba 0x1ee454980af0f6a) (w 0x1ea41928000815f 0x124025851f015e 0x2be3dc8a930d16 0x31d40528599105d)) (q (w 0x1ea419287a50f3a 0x1f9400980090022 0x2a4c024804b0a3e 0x3cc393894c81bb) (w 0x1e9404580950126 0x1e7400980110012 0x3d600980110012 0x4c00480110f39))) (q (q (w 0x37607a80dc8cb7 0x2bc06e86e914d9 0x24008879d0f72 0x2e343da40af8026) (w 0x4419818505d6 0x4400487a50036 0xc24345843b0026 0x147c057834706ba)) (q (w 0x2be3dc80490096 0xd74346843b0001 0x12c28f87e50636 0x3cc41c40dd8092) (w 0xd743d280dd1066 0x24024804b0636 0x167207ac0130022 0x320c03a85d704fa))))) (q (q (q (q (w 0x19643ee8675071e 0x35544c681851236 0x1f541a380f50036 0x193430d851f0fca) (w 0x25344a085390d6e 0x1e9406e883301e6 0x124025831b06ba 0x24c00980110012)) (q (w 0x243ce808b012a 0x83206ec0130022 0x2bc06e40f581e6 0x66c3ce40af8f72) (w 0x836249843281bb 0x10ca184c7d70fb9 0x1e7228fc5290c4a 0x4c00480110a72))) (q (q (w 0x16cc4c080748d17 0x16ce2ea8629150a 0x1f52393c32d0389 0x24008801b09aa) (w 0x1f623d4c96d0026 0x1ea43d684df0876 0x1ea600980090022 0x24c2ad849319a9)) (q (w 0x28ac3428a1c8f73 0xe2c157834704c2 0x66c3d283310722 0x2400882f30096) (w 0x5e40e287b90026 0x73402380490252 0x2bc3da82d105c2 0x4c00480110f3a)))) (q (q (q (w 0x66c1a187a48f73 0x4409487b90f3a 0x11c00980090092 0x66c09447b98f6a) (w 0x1243dc80010f3a 0x440578693008e 0x288a3dcc0130012 0x1a14009800902d6)) (q (w 0xcac0d685390962 0x1ee439381c50252 0x24c04580470092 0x9d430986b682d7) (w 0xd1c19d83390292 0xcb43d882b7071e 0x22c0bc81ad038a 0x443d280950126))) (q (q (w 0x12409480130012 0x262c3ea4149808e 0xcac06e812e838b 0x2402380490292) (w 0x244206ec0130022 0x3743da812f8686 0x111c3e34149815e 0x7a422283610baa)) (q (w 0x11c3e5803d0fba 0x1eb407480e1009a 0x339c00980110012 0x1e9400081490942) (w 0x146c28c879d0336 0x1eb400d86930a2e 0x4c008800902d6 0x52605780dd0f6a)))))))) (q (q (q (q (q (w 0x16fc1a18bd103d9 0x1f744e680751412 0x1f1c1dc83ed07ce 0x15041d984350812) (w 0x1e94000848514ca 0x11a43ce819b0faa 0x7142b4856d01d2 0xf40bc81490d82)) (q (w 0x13402387c10f96 0x1ed4168801b0d26 0x240b587ad01ba 0x1ea405780130022) (w 0x37602380490252 0x32020a4c5e50611 0x24c04581af0a2e 0x2e3c32d416b81ba))) (q (q (w 0x2428b808b02d6 0x1ad436f878e82d7 0x3cc3e887bd0a8e 0x4c0048011015e) (w 0x267c29d851e835f 0x1ef42a3878f035e 0x6c07987d10f3a 0x20cc05780090022)) (q (w 0x1d20d7c01301ba 0x169c3e385cf07b6 0x23f4194820117ba 0x120c34282eb05de) (w 0x244c284b70962 0x2bc026804b0026 0x22fc1a38ca4838b 0x2bc17583290f62)))) (q (q (q (w 0x134025850900ea 0x149c219855b0613 0x6c3ce81c50a6e 0x2bc07d80090022) (w 0x253400980dd1066 0x22c04a8093035e 0x10cc301812c838b 0x2df428785370b7a)) (q (w 0xcec3ce84b10606 0x120c33f86770916 0xd4c2b384c1068e 0x151c0e38a3306aa) (w 0x1f0401e81c50fca 0x1ea400480110036 0x2bc07d816b0d26 0x253400980dd1066))) (q (q (w 0x22c04a8093035e 0x27042f687dc838b 0x4b43238c8307ce 0x2df431885bd0fc2) (w 0x13040c186770916 0x28cc1aa84d70ace 0xa743e0803d0a8e 0x32dc07d82d10606)) (q (w 0xfb605786930f52 0x1b642e9887b0ab5 0x1a84049804d0096 0x24c0d7894d0c82) (w 0x32dc1a3808b012a 0x1ed41f6878f015e 0x20cc0b587bd038a 0x24008801b01ba))))) (q (q (q (q (w 0x38c5cc44458026 0x1f1c06a83f70fba 0x13041ed85490a82 0xa74026804711fa) (w 0x8443d88213196e 0x2bc07d82d10606 0x46401086f081ab 0xd640c1874b022a)) (q (w 0x1f043e5803d0e9a 0x5840be856887ef 0x84c06a848d07ee 0xa741f6844500ea) (w 0x1ed41688cb70606 0x4400d87bd038a 0x5ac34987a90012 0x37441980af01f6))) (q (q (w 0x24c0d7894d0026 0x1e7206ac08b012a 0x24008878f19da 0x3540c284d70026) (w 0x24c04581af129a 0x24008801b012a 0x5ac00980dd1066 0x6143a640d58faa)) (q (w 0x32842fb87b081bb 0x18c43f086471906 0x19dc1818b7d0b7a 0x13041a983550cfe) (w 0x3ec2a381c71466 0x28820b5c3e5015e 0x1b64641855b080a 0x24e32086a10126)))) (q (q (q (w 0x5f61a380d50fc2 0x6be4d980310b35 0x233a0e2c1830951 0xf44a781590042) (w 0x28143de43ed8f82 0x167c0c287b50fba 0x9408a8963080b 0x2bc3d480210046)) (q (w 0xb401784048047 0x8c08b811901c6 0x1ec40e283ed0742 0x5f42db82110426) (w 0x5ac3c783e5098a 0x4c00480110036 0xa74246867b0906 0x19fc50980fb0606))) (q (q (w 0x45e05786930f52 0x1f2c14e803d01b9 0x845fd805e81bb 0x1bfc06e81150232) (w 0x1f043e5803d0e1a 0x5f614e80af0f52 0x2e2a049c09301a9 0x1f744d5859b0882)) (w 0x2eec25a83b30792 0x19ec24187cb007a 0x3ed8a2e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1144037463540572278),(2,1008876143438897217),(3,1062977070777671843),(7,128657491853445),(11,128657491853459),(12,128657491853475),(13,1008895386771816544),(15,1040435979876753577),(17,3428061498263426663003023072108549),(20,81002014753206636219023376),(21,1582191373794627735529869023584265),(25,574473397201542202150809305240),(45,9740061028098951421956),(46,9740205143287027277828),(47,9740205152083120300036),(50,8560248627436069265541),(51,328789163828871193),(53,8412688192243150422181),(54,70125372288515545213771921),(56,756688309946753156),(57,74355727132370471042187400),(58,1884262),(68,14942214005766452543494),(72,128657692844189),(73,631419243766727412238113030279),(76,35737685008404),(77,9076626847212990832787),(78,95668115996806),(82,1026937271796375576),(85,1035932380249383093),(87,1105974),(93,160626238498441842470970558828871288004614),(94,8560118005452542083217),(95,117269383594356077916061712),(96,31435650401717404431581201),(97,4990039804325714370577877165088902),(106,15034155143),(107,10403119255),(110,2738437286701651014128727815823376),(111,16783471058419256573356287085515055110),(114,257522056795314166892698214405),(118,207993875130454222513822023684),(121,5704785945),(122,116556756066369),(128,10256632915856673923090),(129,10256777031044749778962),(130,118477608307068424572575750),(131,3837386673831025123364),(134,945856537733341331),(135,8449559144797226287238),(139,554661520315943997422181179417),(142,32988906012707),(143,1031423831544315944),(146,119988322837214792299626500),(150,18445188629502782599727253331441336326),(151,35737819324436),(153,6678464537692285845544),(154,17115778057366090004492059910343041030),(155,414379549934518323),(156,60755311661705892692476038),(162,1794195),(163,119858177212562),(164,106111932637225),(168,120407261945996),(169,120956816408721),(172,396351403905458184),(173,101165270728728),(177,46733271146501),(179,972878685253345416),(180,463922444504834121),(181,497692701725139337054570340377),(182,119988322805680797674160132),(185,9371810785588483047575),(186,8560320691627378376857),(189,1040435979876753574),(190,183773415445812396657110288946716137898000),(192,531485236149411907),(196,1876061),(199,12953501750),(200,423386749323616326),(208,1026926279431553061),(209,125909249466537),(210,9445602261634255102086),(215,3984965150914137309189),(226,3579091737044815364113),(227,4685909891718998056985),(228,126459139874987),(233,1144044612111401086),(236,1416241615949024695872086655212401595296907270),(241,100615582302260),(242,35667370430758769427734575),(243,1876193),(246,17614238560734473457059873700251623430),(255,125356406538405),(257,2285845),(258,12953510042),(262,1053959424954695815),(267,10846928735012546469922),(268,10847144907794660253730),(269,1108009764556865682),(270,7785057475544413298758),(271,8338716544721338269859),(278,1031429879932010560),(279,819750800968704162),(280,1035923583082487970),(282,1067472972682985556),(290,1933405),(294,3732416491514034475475223639154761),(296,9076653868810956357769),(297,100067035119783),(300,3837386664484639416328),(309,71335183677961896250147016),(316,60755311621173496046141574),(328,16118471640268921975052720241322901510),(330,16118674494075821739879493659625963528),(332,8523404651941750906904),(337,3800358068347996520473),(338,16118674494075822108845906928278339590),(340,1144045712696983723),(341,74357424232831849524830355),(354,106114751643782),(355,9445602261084029558918),(359,207993875831552096154192756740),(365,8032148663392491817447551995682822),(370,486445391383437365),(380,70126146975197199670255779),(382,34088551759894),(386,87421711753356),(387,207993875130454222513822081030),(388,77077691970052485672919062),(389,15369609373),(391,8523522113),(392,69823915515782244624121992),(396,1031448024021803206),(427,12148088995),(429,311984466277931287501548421126),(431,106115691053190),(432,250093207523070283724399869958),(433,17114341546),(435,9445602261084834889862),(443,140200551514246),(451,14462634679850527547410),(459,9445804950007443751057),(464,3286111874179291240596150509764612),(469,887298196832829572),(470,109412279795844),(471,950348591616016516),(472,1022406185653944452),(474,140751716720724),(480,11953868503918762827780),(481,130306759295132),(482,959379434061930649),(483,1062976521022054601),(489,1040457422232715464),(490,1026932878649892996),(491,125358554259597),(494,179226167279687),(495,179227241021511),(496,1638599),(497,1884359),(502,19458481955629857616782725474799229590059117363204),(504,62870636594534725597626501),(507,1505471819332419674451840137603077236395786258),(508,1062975421309165769),(510,17114652901),(527,33551602663466231138893870),(528,69823915664425224804671622),(529,923326993851793540),(532,135804451725508),(533,70126146975193350909665413),(534,986377388634980484),(535,1058434982672908420),(537,128657491853447),(539,436900846807654432),(541,225),(545,3984915597021833199658),(551,51682885673030),(552,2097357),(553,11145109760887822527351889946669792161121425498118),(554,9445602257235738828934),(555,893021),(560,1067461420562292772),(561,292185285143130405016711774231),(562,2089196),(563,160629395800329801765866649343982511210502),(565,1153027619828269190),(568,1513254010118275088),(576,1008921229187940496),(579,1053962173263970376),(584,14942268070955837972498),(588,973056536625236998775969464324),(590,46733271146515),(591,3837377677628765667349),(594,1031445275578105908),(595,77075773301490041740353689),(617,3579091739247999787025),(619,4685909894469454659609),(622,45860840600734714319908656366332616726),(628,1044962120432017571),(646,17181597867),(648,1148553160883396798),(649,140200082071702),(650,14698610901),(664,32039855021072293331976208),(679,128657693253728),(680,116558433886297),(681,14462814860124271362078),(682,12913288357382577635358),(685,123160269373598),(686,139653010940062),(687,139652943790238),(689,35737819324452),(696,8707908163811694518441),(704,34088551882790),(707,427876053152079903),(708,14499618279578013556770),(715,9371954912322101182517),(722,129207985799332),(726,1157551013483913380),(727,70730720768154582065520804),(728,71335072983983906331328644),(729,1031432078955266153),(741,495452590638030889),(742,1071984270166769830),(744,140202900865207),(749,4686026994657910317094),(755,1153061708850061495),(768,436900846807425041),(771,90067187386776791959224332),(776,396363500479750149),(779,531481937547378695),(789,70730720768154582065520845),(794,463926292795432998),(796,1648378493627318318),(797,1648386740300103726),(803,3763460089245669244944),(804,9445881518899972260015),(805,1144045712696983743),(807,72241767348670681707782182),(814,567044850271465209527587250322),(823,55617007930405251917725829),(824,54429986775078),(825,653663775470538107444107870224),(835,71335072974976157388144792),(837,14832803975),(844,571992890495377430),(846,1040432130579177622),(854,1801509128436007002),(862,53330676531217),(867,30240126844950),(869,69826371108926),(870,990912328236245124),(885,14351864145614343290884),(886,14352044320389790793794),(887,14499438098204019703812),(888,14647012050793696116740),(889,9408740302525538148403),(890,14794586003383372529668),(891,14794766178158820032578),(892,14610172612439680614406),(893,15089733908562725355524),(894,15089787958356128956422),(897,3579082729849251962905),(898,1148518521636069520),(900,3219725),(902,14351918195407746891782),(903,14462598659850004201478),(904,1769983931044413530),(905,14794640053176776130566),(906,160630393045845194110829033518820856348681),(907,1315893708236805254329856215789287278739849222),(909,3219773),(912,3252503),(914,3350807),(916,572010484829167686),(917,17181155412),(919,292763115588993032),(921,3252519),(922,9076626847213192265872),(924,3350823),(925,3219755),(928,127008962658487),(929,3219805),(931,3350845),(934,311984466314865308045613858822),(935,123314529237294834260738094),(936,89070240825351),(938,3219821),(939,3252549),(941,3252551),(942,3285319),(943,2679079),(945,129208187396292),(946,633855828738069762216030404628),(947,14610298737421724516418),(948,262472305979671137239970709570),(949,15053020595190753755202),(950,1004350551364132889),(954,14499618272979467206722),(955,396363501956341780),(956,3252585),(962,89070240825423),(964,900808995714924616),(965,954846692409614360),(967,1144003375592931454),(971,8486529183691675041897),(974,89070912028804),(975,100617462030469),(976,89070240825430),(977,810737003167514676),(978,864780198695960640),(980,1106009),(982,954852191243370580),(991,6715430087282637553718),(993,116561655046169),(996,160630226750391142434515309491985634607108),(998,729666712316706840),(1000,423386199433338905),(1003,1876161),(1007,12953510058),(1017,1319071),(1020,486444290798067748),(1023,130306960523328),(1032,1148524018590261382),(1035,128657491853468),(1046,8117526748223073468548),(1049,89070643503128),(1058,135255635476684),(1059,1053962173800874068),(1062,218258830065735),(1065,15369412741),(1071,436897547668693017),(1074,1582208708279871308746537518120969),(1077,887299847174111366),(1082,1026913084486623269),(1092,1053968221718880453),(1093,17114259626),(1094,8634058128326315778182),(1095,15705284821),(1097,130306423800013),(1099,14647012061241271173124),(1100,8634067138275356352716),(1101,7416383839136856023180),(1103,13423018073),(1105,2576158204948905274243567503949862),(1107,1053963273581011148),(1109,125906363785385),(1112,123616244075262640916799494),(1117,12282405017),(1119,463904850170945558),(1120,1148553160413659326),(1121,15906726042),(1123,990849099404951620),(1125,8560230603689764896913),(1133,1067476271620522080),(1135,490928097538121760),(1137,101553347939365898644881424),(1139,1108011417650020556),(1140,990912328840290461),(1143,64877092315215),(1144,1067472972145688600),(1145,35738289143849),(1146,1143983580759367748),(1147,3468384250457521315862),(1148,3579064714899979952159),(1149,1153061707239194696),(1150,3579060208551909056537),(1151,4058752127206357917737),(1152,6420237143906712600708),(1153,69822255308815611099938950),(1154,7379512873936181411912),(1155,117112082825309),(1156,88521021980806),(1157,9445804950009054306449),(1158,2150158270771006118228631549427716),(1159,454903698901245960),(1160,32989040254996),(1161,125355601207443),(1162,486445941139456041),(1163,59380540940329),(1164,135255098613907),(1165,436884902144081945),(1166,120960910360640),(1167,1153061708849987767),(1168,463904850171019305),(1169,55529364168754),(1170,32988906012713),(1171,99517145055385),(1172,860281547810644108),(1173,1049448671051579432),(1174,4058752127205888016406),(1175,193140408490553001469529890820),(1176,1008922873286893592),(1177,125906229469337),(1178,120960776315027),(1179,3579091737048036941841),(1180,35667370430758769427669033),(1181,15839436957),(1182,5192881236357561651064624158359590),(1183,571992890830938160),(1184,17181614237),(1186,2150158270771006118235229424582662),(1187,833265447134036008),(1188,8412440461270913384512),(1189,117108324352147),(1191,396351403905458196),(1192,864784047455862836),(1193,123708548292761),(1194,257520848090868980952139612177),(1195,1031449123533430937),(1196,120960977666261),(1197,101167217844387),(1198,12148088985),(1199,19608181976366408559500213862661472272),(1200,7010591510957722460310),(1201,30240126828564),(1202,1148547663124029610),(1203,1144022615703912533),(1204,56631627382820),(1205,8560320698775009566884),(1207,17114652862),(1208,1053963819376902168),(1209,1153049063459692749),(1210,1058473469740974251),(1211,1062977070912282820),(1212,70126146975197199200444552),(1213,783714856385847430),(1214,819748051182075956),(1215,8560118009301034098824),(1217,140752119578678),(1219,828762948495548566),(1220,1148544911861538985),(1221,50583374045204),(1222,572024229395619902),(1223,130305013612608),(1224,1153027618821636249),(1225,3726679202636424093732),(1226,9408947467559648272406),(1227,130307833151644),(1228,8486529200185825656896),(1229,959367336481202323),(1230,140754535293054),(1232,8707908163813708046537),(1233,141301472034900),(1234,69825297104947),(1235,3837319124235667931153),(1236,55529699713044),(1237,499958389490360388),(1238,35738288791561),(1239,1144044610231967870),(1240,14124386227962115924295612256487645190),(1241,59380540940324),(1242,97318121750662),(1243,990912329042010308),(1244,1108014716520554694),(1245,1153052362263036112),(1246,17181745372),(1247,8560320698775009304709),(1249,1040457422299799716),(1250,14698586308),(1251,797232802361991302),(1252,8052408797329839927040204180217875),(1253,106115020128409),(1255,1153048513569521864),(1256,609134811496384074597167980690),(1257,1053963821725753408),(1258,468429893160902705),(1259,9445795925764081000593),(1260,8560320698774203957381),(1261,328785314464317460),(1262,17248010336),(1263,140200082071718),(1264,468400752277266437),(1265,9076653869361651851427),(1266,120410818715788),(1267,1153034217501991065),(1268,382835108740366361),(1269,95043462222458291947203576251559880482925205348466692),(1270,9408663729242950017171),(1271,15906586724),(1272,141574248110181199457729880137267545161732),(1273,8523472958),(1274,1031445275242758277),(1275,8634071639125398978600),(1276,752158315597078564),(1277,486445391383535689),(1278,17047142519),(1279,129757876101284),(1280,92919202783284),(1281,106115020169380),(1282,125907034874025),(1283,125909249663177),(1285,38085258972452033805811718),(1287,35738154770464),(1288,76773209737630265895862390),(1289,391847256133091353),(1290,8449437544858776797320),(1292,69823915650907828718575762),(1293,1582191373794443236556237485244420),(1295,292183169190877664491053064261),(1297,1026920232118403204),(1300,122060489269402),(1301,118761551708317),(1302,13221929093),(1303,1802349),(1304,1148545463832297638),(1305,38387748641263419956707350),(1306,1148544913740472486),(1307,5571448183400665071686),(1308,995403825450491986),(1309,70125113957525223174881433),(1310,4353868500592994476102),(1311,77076437420313189220139142),(1312,117108525482048),(1313,92919000907828),(1314,16040419490),(1315,4353827965997123420182),(1316,71335072983983906331467939),(1317,688330328327437770552456183826),(1318,129208187396260),(1319,129207985578148),(1320,1148522920622030982),(1321,32989040255012),(1322,32989040255017),(1323,1053963823134998552),(1324,125355600289829),(1325,8707894651363880632489),(1326,572010484829167638),(1327,6789226065828122878088),(1328,1153027619761160345),(1330,50583374045252),(1331,454896551404675113),(1332,1153027620231053345),(1336,119),(1337,14832853182),(1338,869290396399935622),(1339,463904850171043881),(1344,193137990638882247014325813254),(1345,454903697760395272),(1346,15504023748),(1347,15906726078),(1352,8412471985915394564120),(1354,8560320691625230835845),(1355,4685909894469522038815),(1361,31435797948646749693878342),(1363,3837386668332527419400),(1364,1112518865702125732),(1366,468404600568045576),(1368,74357461333478982599090322),(1371,1053962173263904832),(1372,1053962173263806516),(1375,3579064689608527872017),(1376,2576128492272046993798200480104454),(1377,120957017759757),(1380,4353895527687310065702),(1386,463926292661215268),(1389,1053962173263822902),(1391,990849099404951593),(1392,1067479020399394868),(1393,262470492148165809933201719312),(1395,119688341966159519812812806),(1397,40878466961410817424006821977403351122),(1399,15772459228),(1400,40878588658345829868817308748528033828),(1402,1053962173263708200),(1403,71335072983981706570145956),(1404,69827176611919),(1405,572024230804463647),(1411,427891998285537300),(1412,17248010304),(1413,17247764559),(1414,797194311400996900),(1416,269896318663066720822047588356),(1417,53332220174368),(1420,17248010319),(1422,12953510069),(1423,48380659310599),(1424,4353900032386247475235),(1426,468400752277372933),(1431,106115154485412),(1432,486445941138989091),(1433,3984965149811403989012),(1434,118479416146543790589607942),(1435,436884902009765913),(1436,15906078820),(1437,51682885672982),(1438,130304208306228),(1439,130306759196736),(1440,468396903650959368),(1442,81000243739664874125524996),(1445,468404601037856803),(1446,8052374124127189899089050991738886),(1447,564532698138107373520033136656),(1448,100063477383175),(1449,50583441154115),(1450,53332488683599),(1451,31435318297265438485454873),(1454,3246847647099859902472),(1455,130301792723076),(1456,1071984270166646947),(1457,1071983718397567139),(1460,2109588495269298967992738181750792),(1461,47152018080079915230937104),(1464,499956736397221924),(1465,436899747295649815),(1466,4501537032622733451283),(1467,58830852235305),(1468,4501537039771236974642),(1469,32644834507276465109377092),(1470,572024230268117079),(1471,5192928282308154978802777253994566),(1472,572024229194113079),(1474,463926291318890537),(1475,9777152703221035737092),(1476,14499438109751106387972),(1480,1031445275578122294),(1482,15704875175),(1483,12751970451),(1485,212947450041573385342862540804),(1486,572010483352567839),(1487,436884902009823263),(1488,959382182841319577),(1491,2097381),(1492,436884902143983641),(1493,35667370430758769427931209),(1495,7342335617775384059926),(1496,4353854988144777519126),(1498,572022031244836955),(1500,135255702692050),(1501,33249297426088779860983830),(1502,35666780062882019517390879),(1503,2576170576490284032236265043787782),(1506,4353854988144777797702),(1507,193141617416327572405648146436),(1508,128657692786772),(1509,1482789),(1510,1908956),(1511,1040435979809480854),(1513,807172572689319261029171650632),(1515,572022030372372547),(1516,14698152093),(1517,21103644591356310488466182758950109190),(1519,35738288988192),(1520,3984965149811873849380),(1521,106179065827373837923690248959914928029700),(1524,2150175607069896720337866078683142),(1526,436884902009708561),(1529,4685936901221664596009),(1531,35667112104275346490728470),(1532,1582191373794627758048966672064521),(1533,1582191373794258791636246970105860),(1534,100617462030489),(1536,35667112131297494145056841),(1538,436900846807162889),(1539,140754603008159),(1540,720662262378004612),(1541,7099155351487940967603626408411166),(1542,1108014716520554662),(1543,1802445),(1544,1679517),(1545,3837377668281373466660),(1547,237708063994631483796039598086),(1549,15053110669932885622814),(1550,207996898847158477818741964804),(1554,12953493657),(1556,257520848090868980952139595793),(1560,2210990642487842662560749511032836),(1561,1153061708849725615),(1562,1153027619828457648),(1563,3837377678728411848740),(1570,9371761233896812986494),(1572,8449514110450958409861),(1573,572024229798092847),(1574,8449545644995675234437),(1575,292185285143085369019565654038),(1576,3579064702802667421704),(1577,1148519072331587753),(1580,7785341243557791547526),(1582,1107986675685179551),(1583,4685909892270431715390),(1584,31435650374687562141933576),(1586,3579082729848782200849),(1588,1107991623554752678),(1589,140753327726749),(1590,1107986675685253289),(1591,17181794533),(1592,1040457421293019305),(1595,1144042962843959422),(1599,1062978719843868847),(1600,1802433),(1602,4161200135),(1603,999920078253891741),(1606,119988322805682997972582406),(1608,9371972910221762240575),(1609,2097387),(1611,414379549934166035),(1612,17181663389),(1613,3246771085906261729288),(1614,14698397853),(1617,572024230804963375),(1621,15369412771),(1624,9445881513402414268592),(1626,990904078744895620),(1627,391847256133115929),(1628,12953493673),(1631,1026937274548166740),(1635,8634071638575643074644),(1636,531454995149824019),(1639,59380540940341),(1640,121510262734932),(1641,7084410011900531949695),(1643,90716957892709),(1644,100617462030500),(1646,127008962683081),(1647,12282405033),(1649,123160135114848),(1651,17114636508),(1652,1152974837229748256),(1653,121510330630208),(1654,17114505373),(1656,35737685008416),(1658,128657692795013),(1660,9445804952208547651729),(1661,17181712597),(1662,140754535751806),(1667,70730204146705235390537890),(1668,125357748199465),(1671,128657491853398),(1672,1031443076219551877),(1673,1144042963045359742),(1674,57430765657765662059315344),(1677,2089180),(1678,6789163013784072274065),(1680,990909030104375495),(1686,1148545463832068262),(1689,905319193217540233),(1694,1153052362330144913),(1696,1053967671761666148),(1698,1053962173263577112),(1699,869290396399902854),(1700,35737685082153),(1701,35737685082148),(1704,2089189),(1706,1876188),(1707,1053931933741064346),(1711,2576168112700570624422408457125954),(1730,98966516015165),(1731,35738289086505),(1733,125909249630372),(1738,1067481769178464308),(1752,815244452360765526),(1755,531476438982516743),(1756,900805694293991495),(1759,1153051811768410208),(1760,9371999953267922804862),(1766,1338772745269375909803418336673796),(1767,6789226070776596390038),(1769,4353827965996116385811)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2481176 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfb43cb83c90969 0x145c04980750426 0x46401080a90ada 0x12e40be8183022a) (w 0xc0c1a381170a92 0x120c33f848d1426 0x5ac3c783e501f6 0x4c00480110036)) (q (w 0x24e05786930f52 0xc0c16885b30f69 0x443cb85b70792 0x2bc34980130012) (w 0x19644b541158b6a 0x2fe408f86831552 0xa843da86d90dae 0xc0c49682d10c62))) (q (q (w 0x2bc34987c10f96 0x4c00480110f1e 0x83208bc3c9068e 0x1a1c25a862308ea) (w 0x60c054856d0a2e 0x8c2fe892f0816 0xa742dd82110f62 0x11c3e583c9022e)) (q (w 0x152429f83e5009a 0x24c47e81150982 0x24008801b02d6 0x3ec06a84fb09f2) (w 0x20cc05786930f52 0x195436c41178026 0x11c20584290daa 0xecc463411f809a)))) (q (q (q (w 0x15b428b85ff023e 0xa7449781830152 0x15f41a383e50f96 0x1c7426e411f8f62) (w 0x1bd41fb810502fb 0xb5c16c8b890542 0xc0c496867905a2 0x15f43d88023023e)) (q (w 0x45408b87dd0e2a 0x126c3e087cb007a 0x14fc47e816b0f1e 0x13e404984c10a92) (w 0x20cc07d80d509f6 0x6c05786930f52 0x41600980090022 0x4143f086a11181))) (q (q (w 0x14fc0b5878f068e 0x13ec27c80930982 0x1ea441980fb01aa 0x4400d80af0d26) (w 0xaa082c0130012 0xae05787c10f96 0x8543f085f71a59 0x12e057804d0096)) (q (w 0x1361ef875f0431 0xe8437a818302f9 0x12c02681150046 0xb5c16c802b0f62) (w 0x32dc17e86790cfa 0x1f0401e81051426 0x5ac3c7849b07ca 0x24c260854911fa))))) (q (q (q (q (w 0x3ec06a84fb09f2 0x2bc34987a91066 0x4c00480110036 0xae65c87b48047) (w 0xaa025c0af196e 0xc0a015c0af05a2 0x1a4c025802b01ba 0x60c2a480af01f6)) (q (w 0xd8a015c1850f7a 0xa543da830904ea 0x6143de802b0f62 0x130429f80230232) (w 0x2543e087cb0126 0x5ac3c784f901f6 0x6c41980d509f6 0x4405786930f52))) (q (q (w 0x2a9a011c0130012 0x8c3ea402b80b2 0x43458d1a8047 0x12e01180af0d26) (w 0x14e40aa8b5f1275 0x1e7404580090336 0x4c00480110096 0x189c57b404b8046)) (q (w 0xc2c21985a50b1a 0x1bdc3568452809b 0x1f2c01e85470a82 0x8f2049c0af0f82) (w 0x3fc5408bfb0562 0x24c59d85690182 0x1f745bb8c3713e2 0x2f6407480e1009a)))) (q (q (q (w 0x7f40a481db12c6 0x124093832f0f62 0x11c3e087cb007a 0xdfc3d681110036) (w 0x4c3ce80230336 0x35427b80090022 0x2bc3d482dd0096 0x8f4053823e809b)) (q (w 0x1ed419581268127 0x2560cd80470092 0x8c04a804d0fa9 0x2400880130f3a) (w 0x10cc3138464809b 0xc2c03e81550a52 0x4c004808b0402 0xcb42b187b48117))) (q (q (w 0x1e9400081cd0116 0x1a4c00980090022 0x11c0248127015e 0xd0c233408b8046) (w 0xf419687b505a2 0x12c3d687c10f96 0x24008801b0f4a 0x49c05786930026)) (q (w 0x25601180470092 0x22c04a82ef0661 0x8c0238049024e 0x1ec2023c0af05e6) (w 0xd0c15b87b512ba 0xb82024c38b071e 0xb441a1849d0522 0xd241a582eb0f6a)))))) (q (q (q (q (q (w 0x11c0bc81230092 0x3543e087cb007a 0x1e7402587ad0046 0x24008801b0f4a) (w 0x10ec057804d0026 0x460ab838a8013 0x1a9a009c6230cc5 0x17b403a401b8b6a)) (q (w 0xf62da83e28047 0x1d2023c58b00e9 0x190403a40498b22 0x1362e480748097) (w 0x1d2045c5cf00e9 0x174c03a40958b9a 0x2be2da8230814f 0x1d2060c5f300e9))) (q (q (w 0x1a9403a40d58bde 0x4162fb807481bb 0x1d208ac5f100e9 0x1a8403a41178bea) (w 0x48e1148074823f 0x1d20a4c59300e9 0x190c03a416b8c7a 0x60e115807482fb)) (q (w 0x1d2106c22300e9 0x270c03a4213844e 0x89e4b280748447 0x1d2114caf100e9) (w 0x2d8c03a422b96c2 0xa561e380748463 0x1d214ecaeb00e9 0x2a1403a42d7980e)))) (q (q (q (w 0xcc64b780748613 0x1d21b1c9ff00e9 0x2f3c03a43a1981a 0xf8e4bb8074878f) (w 0x1d21f6cab100e9 0x13a403a43f78d3a 0xff61fe8074880b 0x1d2205c74100e9)) (q (w 0x337403a44299206 0x10ee5dc80748867 0x1d21e9c3d300e9 0x273c03a43118622) (w 0x10862108074888b 0x1d2223cc7100e9 0x26e403a401f803e 0x119e4b9807488a7))) (q (q (w 0x1d223ac98900e9 0x28d403a44a19462 0x12e650c80748953 0x1d226ec5b51331) (w 0x179c03a42998532 0x1d60bd807489d3 0xaaa0bdc5b50391 0x16d405541c98b6a)) (q (w 0xaa62da82a88157 0x1b5a155c5b50c95 0xe7a284c64506d6 0x48c045439f8652) (w 0x1b2045c11701ba 0x20b2036c5ff08fa 0x1eb4004842f111e 0x153c44c451f81e6))))) (q (q (q (q (w 0x29229bc56109e2 0x10b4217853703ce 0x1a3435d80010846 0x241bf851f0f9a) (w 0x41e2ef810683cf 0x14de2a58afb0ad1 0x2c820c7c18f10b5 0x24480454b87ba)) (q (w 0x276004809c8b17 0x24221afc00906bd 0x2416245918012 0x164e0048810858b) (w 0x29421bbc00906ed 0x2421145a78012 0xebe00483ae8847 0x10b2217c009085d))) (q (q (w 0x241d8442d8012 0xeae00483aa8763 0x26d21b3c00906cd 0x2453a45b38012) (w 0xb1e00482c68b6b 0x271a2dbc00918b1 0x2421445bb8012 0x17260048d468853)) (q (w 0x1082061c0090185 0x2409c44218012 0x9e600482788273 0x21aa0d2c0090349) (w 0x2451f45cd8012 0x174e004897a8b9f 0x43a2f3c0091119 0x24508410f8012)))) (q (q (q (w 0x115600484548bdb 0x87a004c00908d5 0x4405d421f84de 0x19bc085809c8023) (w 0x7e193801e8177 0x234c538800513b9 0x143738880800b 0x11ae30d86b2800b)) (q (w 0x29841cc83650b91 0x1b4c69e837686cb 0x146df45ef8096 0x1600286b3103a) (w 0x1b6c19d81770ab9 0x153c4a0813f190e 0x207431688db0c4a 0x153c67186b68a9f))) (q (q (w 0x3743444005800a 0x19722f8c1490a9f 0x5ac30c45f389e6 0xb042dd45f58092) (w 0x30d41ae82050736 0x163c0d142058646 0xd7630d84648583 0xd8a2ddc04b0da1)) (q (w 0x145c67345f78c52 0x18f65e581068c27 0xb120e4c6a30391 0xd961b286418326) (w 0x1a22321c1770735 0x11c250464b808e 0xcbc51d46558046 0x196e138809c865f))))))) (q (q (q (q (q (q (w 0x11d4214806f07c1 0x13cc2104475864e 0x52410684a88843 0x12a62fc896a841b) (w 0x2d3412080550df1 0x1a1e06e8c688cbb 0xc02345c1090a25 0x29c452982e30022)) (q (w 0xc9c345401185a2 0x54c2c8814e8d3b 0x186c6678800829f 0x1f9c29c86b71aaa) (w 0x440282991262 0x4945f1415394e2 0x2c4c58f82a501c6 0x13ac1a183910576))) (q (q (w 0x1b0c2b44125830a 0xb6c5eb81248533 0x2e7448d8391052e 0x29c45898b1f0686) (w 0x140a984eb030a 0xd1c4d786b6854b 0x140c283430716 0x3cc15288d90a72)) (q (w 0x49416d415382a6 0xa5c5ce8b13163e 0x61427583911236 0x54c1528822824b) (w 0x1b3401b89e482a7 0x18b44068b3f138a 0x33ac0a985970d6e 0x16fa0a9c1530b2e)))) (q (q (q (w 0x3002152c45b08be 0x13b45ab42db89b2 0x29c42ef82a48b2f 0xc6601e83188d43) (w 0x27ca352c0f31172 0x254c40a46a7869a 0xcbe164832e8d5b 0xc9c1a18a5310c5)) (q (w 0x1bc1308265039a 0x22e426f88ee84c3 0x218a0bac25702ea 0x7e4529878513da) (w 0x5d413181cd03e2 0x21e413088150686 0x17ec538806f065e 0x95e275885e82eb))) (q (q (w 0x15ac0bc85931029 0x2334002845d08b2 0x1fdc275825710f2 0x5d6466800502ea) (w 0xc6445c84e511dd 0x29c40ba86ad0fee 0x21e4352815282eb 0x2130c7f70fae)) (q (w 0x1aec13086ad065e 0x177410388a902ea 0x116c53882a50b8e 0x1a8441885fb08be) (w 0x23142eb82a48003 0x1b12000ca710002 0x19d422e845f14e2 0x354446641758002))))) (q (q (q (q (w 0x42be88c502ea 0x12fc33d82a48003 0x9862f4859682eb 0x12ba152c4d91179) (w 0x13c429588bd043a 0x22f218cc45d08b6 0x29c457c8677097e 0x159a197c45d08b6)) (q (w 0x12fc2418459120e 0x117422fca71117a 0xc6400244af88b6 0xc6653883b3095e) (w 0x2312257c0010611 0xc6445c83b90612 0x1fdc15283f30766 0x116c22c85e904c2))) (q (q (w 0x178c55142618002 0x116425788c50633 0x117a257c4e708b6 0x117425788b908b6) (w 0x11641f9445f89ce 0x117c1d984e708b6 0x178c1fe88c487e7 0xfce466800107e6)) (q (w 0x2c4c373834714d1 0x1aec0a982c913e6 0x20c42b084e707e6 0xa9419743f384c2) (w 0x84c16b809c854b 0x1b8448583e1012a 0x45c15288cd0096 0x98441883e50002)))) (q (q (q (w 0xcc2109c3f3000a 0xb2422a426186e6 0x1e1216bc6e7054b 0xcbe00c8017001e) (w 0xa521f9c4df16a9 0x14e440a42958c5e 0x115631389a087fb 0x54a1fec3fd1901)) (q (w 0x20520a9c6db0dca 0x22e41fe81530e56 0x117e67d800487fb 0x12257c16b1375) (w 0x1ba400244ef89de 0x165e36e80048b27 0x122e3c6e50009 0x13c4002452b8a56))) (q (q (w 0x14ce299800489e3 0x120cec19d0009 0x11cc002452d8a5a 0x14be297800488e7) (w 0x122abc5570009 0x15bc00245598ab2 0x11e623c80048adf 0x1223dc47b0009)) (q (w 0x13d4002447f88fe 0x6a60d4800489eb 0x12291c5230009 0x6540024197832e) (w 0x6ae0d58004832b 0x120d3c1a70009 0x15cc00245798af2 0x15d62ba80048ae7)))))) (q (q (q (q (q (w 0x1572002c5770009 0x15842ad455d8ac2 0x12062b084808ab7 0x14f227dc56109f5) (w 0x15840d6453d8ac2 0x13e62b084f8835b 0x54a27bc56109ed 0x14ac66841538dce)) (q (w 0x15de04785ec8ac3 0x28ca284c6e30a11 0x1a6c60045ed8d2e 0xc9619283648d2f) (w 0x37321b2c4250c55 0x149c47444258086 0xae2f0802a8a4f 0xd822f0c69b05b5))) (q (q (w 0x1a7c4af43618426 0x93634a824c8c57 0xcba34ac69f0f91 0x14bc23c8523095e) (w 0x3041fe851707e6 0x13d40d4857887e7 0xb140be866a8d3f 0xfcc35a417d813a)) (q (w 0x30943fb43f38dce 0x133c298466b89d6 0x204335845f1172 0x105c2088087010a) (w 0x1b9c1f9884b0832 0x19ae3738c9287e7 0x1ad42288523065d 0x159a335c6e70cd6)))) (q (q (q (w 0xfcc37386b50a2e 0xfce22e866b08b2 0x13cc27782570fed 0x145c2b3852a8cd7) (w 0x116425f84830962 0x21e4335845d08b6 0x18942f346a187e6 0x165c29586b1096e)) (q (w 0x22f434886a109aa 0xfcc43c866b0a2a 0x116c22746a1919a 0x14c6298844f88ba) (w 0x104404380850102 0x22e4352c419082e 0x87425846a18d42 0x116c26d82570a56))) (q (q (w 0xc5a12bc68d08ba 0x3c443183470642 0x120c26386a713e6 0x131e346845d08b6) (w 0x2042638a2b16d5 0x105c2088087010a 0x19ac12b87f70832 0xfcc43c86a51172)) (q (w 0x218a12bc6a1117a 0x37446684c78d4e 0x95c1f98879023e 0x212c29883fc84af) (w 0x21c042808104ae 0x95e20c84170822 0xfce197844b0d6d 0x17d406e82530129))))) (q (q (q (q (w 0x8c1f9845302d6 0x212c31481a30612 0x11c12b88a90426 0xff606e84c687e7) (w 0xfca225c7d710f1 0x105c0428b4f07c2 0x106404080870822 0x17dc5a743f384ae)) (q (w 0x21c2088417010a 0x112a263c4190102 0x10b424b868907fa 0xfcc26381fb03e6) (w 0x2140408b4f008e 0x106420b8411010e 0x95c45482131096 0x171c2738b5487e7))) (q (q (w 0x186c35b86b30a2e 0x1a3457c86750b3a 0x22a41f981cd0bc6 0xbbc42543f384ae) (w 0x95c45483f30426 0x1494312832e8427 0x116c22c8318865f 0x11145a7431989c6)) (q (w 0x95c45488b90632 0x21c2088417010a 0x233436d84190102 0x84c58c42578426) (w 0x1acc19786b48427 0x84e12b821308a2 0x1a6c22e845b02e9 0x15bc321855e82eb)))) (q (q (q (w 0x113c45c42578a46 0xc6658588bd08be 0x22f426a81750425 0x18a42b841758632) (w 0x20c44548b4f0792 0x17542ef85dd0bae 0x20435288b902ea 0x105c2088087010a)) (q (w 0x84c000884b0832 0x206322809c8003 0x2982042c47b0811 0x646834087864a) (w 0x84e635881882eb 0x5c00c800f03cd 0x540fe4319956e 0xf6c39443258016))) (q (q (w 0x2be0e080ae865f 0xd6a1f9c001125d 0x450d435b8002 0x102600086f887fb) (w 0x1c32208c0010ecd 0x404444178002 0x1066000870e8113 0x1bf2225c0010e25)) (q (w 0x43b5444f8002 0x116e000877488b3 0x1bb222ec0010ded 0x43b4445f8002) (w 0x136e0008944898f 0x2b9a298c0011669 0x438b456f8002 0x190e000874c8ae3)))))))) (q (q (q (q (q (q (q (w 0x2fea322c001178d 0x45fc466b8002 0x1a960008a808d43 0x2efa353c0011161) (w 0x460b46ad8002 0x7b600081ec8d83 0x2192148c0010521 0x45ed46cd8002)) (q (w 0x1b86000890c8dbb 0x37a371c00113e1 0x457140df8002 0x1ba600089ea8dcb) (w 0x197209ac0010269 0x4008465d8002 0xadc5d485328003 0x1fec5cb8347106a))) (q (q (w 0x53405c86688023 0x16d41af83950726 0x7dc175801110fa 0x18545cb82a71186) (w 0x7cc3d6813d067e 0x46423885305de 0x3024046846506f9 0x4461288bb0ba6)) (q (w 0x2e5c19f88c3054e 0xbbc0f987ad027a 0x46427884710a6 0x104202fcb8700bd) (w 0x5a1c9c3c10eae 0x16ea1cacaef0616 0x5ac00945b5823e 0x16ee3ae87828027)))) (q (q (q (w 0x189463b85291045 0x2c2435a86b308a2 0x54c67e46ed81e6 0x31da37bc6ed11b2) (w 0x304449d86250a4e 0x216437688d905de 0x303c63b45278dee 0x29342d746ed9a26)) (q (w 0x6ac0cb817c8b5f 0x163c524417d8b26 0xc940e185cc832f 0x29343b186230c32) (w 0x20620d5c04702d6 0x1bde0a983258e56 0x1adc0a280110a79 0x213c00385cd0df3))) (q (q (w 0x18a46c583e30dee 0x17a44568a070baa 0x177c1198cbf008e 0x1bde291884687c7) (w 0x11e42e389bd095e 0x17a44568a0707c6 0x8cc65f85d5008e 0x14bc18c43e38bbe)) (q (w 0x4fc0a746fd8a46 0x1c362b086b4829f 0x199a387c7950c71 0xff2367c66d0d9e) (w 0x2ab40ee82b10572 0x84402c802b0546 0x1c5623c840e8e27 0x1caa386c5970e19))))) (q (q (q (q (w 0x355c13a47178db6 0x199a38ec33f054e 0x80405b80b904b6 0xbbc00880351812) (w 0x230c30a86b705d6 0x1c74213843104e6 0x461a1884f067e 0x4600880b50b21)) (q (w 0xdf418f8bdf1069 0xd1c1bf82eb0e2e 0x23c0bc884f011a 0x2d60088343029a) (w 0x1ad422886250ded 0x5421bec9a30d66 0x327400880b50b22 0x18b411a4011827e))) (q (q (w 0x26cc2bd854e816b 0x156436a42358b3a 0x151c126437b86f6 0x11ac4d9424d89b2) (w 0x211c05a821289b3 0x30d43f982c4816b 0x2eaa109c31d06ce 0x424188431d8bba)) (q (w 0xd2c350431187ee 0xe221b3c2fd0606 0x14ac35843f78692 0x7a41a18c128b23) (w 0xc401782e68c2b 0x1a8614f8a0a8ccf 0x1bde08b81230741 0x57c14f89ab1415)))) (q (q (q (w 0x291c31a85bf134e 0xf6c2be83b902d2 0x3cc65c88868e2f 0x208a38ec95d100a) (w 0x189438e88d91276 0xbbc62281450dda 0x3702376c71d11b2 0x13d42bc471d8a52)) (q (w 0x21620cec479033a 0x1c9e4ce81531796 0x1c9c3fc84571325 0x1b8222bc99d0b8e) (w 0x1a541ec85411ba6 0x5ac10388e1012a 0x2e1411e8b4b0182 0x128c1de83bf056e))) (q (q (w 0x179445287e3093e 0x137c42c86ed107e 0x238224fc603116e 0x145c38e849f1316) (w 0x22ec4fe88710d6e 0x21642e380f3100a 0x115c4ce8b0902a6 0x1b844e488e0893f)) (q (w 0xef41df84fd0822 0x2cc463b867b0afe 0x18944d9859d0b46 0x22943f1849f0c36) (w 0x22ec4fe88711822 0x171c26f80f3100a 0x2164376883f0bca 0x115c4ce8b0902a6)))))) (q (q (q (q (q (w 0x26740a988591796 0x24ec28a81d288af 0x149c40283c509e6 0xadc0ef89f883a7) (w 0x2c2432c864d012a 0x2164376883f0bca 0xf8409a86b702a6 0x201445d887111c2)) (q (w 0x74c45b84e70a4e 0x1f8c22b88d90a72 0x1bb441f85c7114a 0x74e4ce815310b2) (w 0xf941e9813511c1 0x21c418588a50fc6 0x20fc07988051176 0x171c26f8b090dda))) (q (q (w 0x23ac314893b11b2 0x26740a9885903a6 0x17e44b38762878b 0x1c7446c83c5116e) (w 0x18a435b893b0a2e 0x152a0e9c1d311d6 0x3dc20483fd0eb6 0x38c4b143c581f6)) (q (w 0x48c34340e383c2 0x54c5d341e18646 0xf4e2a386008647 0x107a22bc54712aa) (w 0x1c3a20fc3fb087a 0x1aa425f83df0eb6 0x13544c686cb0cee 0x2b42b3449f8a8e)))) (q (q (q (w 0x284051856a8a4f 0x127c602841e8147 0x18c41ec80950baa 0x16f40968567040e) (w 0xbfc14f8677097e 0x1aa447b80ff134a 0x1aac6428bd70d96 0x151c34984d5131a)) (q (w 0x16c0018218883f 0x1cdc21e83fb0d9a 0x22431586ad0dfe 0x17542b3841f082e) (w 0xf642de8095025a 0xbfc25f8207053e 0x19dc35586a90c62 0x1b2c4d280ff01fa))) (q (q (w 0x32145eb88f7131a 0x71c2a384d50d26 0x1bc27981308007 0x71e3eb883a80b7) (w 0x251c3f743fb9052 0x210a20fc2eb0652 0x107c3f5849f85ae 0x1fa46128828883f)) (q (w 0xbba20fc41f104a 0x1a2406c854b8b6e 0x36619d833902f6 0x5ee3f5849f1049) (w 0x107e001834d083d 0x54c43e89411019 0x1ad43128a56893f 0x1fec37385b78d66))))) (q (q (q (q (w 0x127e24f82d70c03 0x1ad4228862513ed 0x20d441486e70d66 0xc1a6841f093e) (w 0x19d42dc8b7c883f 0x54c5d38882893f 0xb5c5d388008b73 0x16e40e386878dce)) (q (w 0x24cc50287ee838f 0x71c0bd83fb01b2 0xbec24f88a30bae 0x1a4c59d872905ee) (w 0xc1a683470a8e 0x121435d82f30036 0x118c451401b883e 0x19ec24f84be81b3))) (q (q (w 0x364181417b8a8e 0x19fc17b84c081b3 0x177c0bd80d9038f 0x1354349801b0422) (w 0x2df200dc0030a8e 0x131418186770b7a 0x6c07d81c70982 0xc2a384d50d26)) (q (w 0x8c08b883a8037 0x175431c86050b3a 0x1cdc33d82190366 0x36dc0e280890f32) (w 0x18c404a835306aa 0x6c260867716fa 0xc0e38303040e 0x1a4c26a84c507b2)))) (q (q (q (w 0xa3a06cc54701f6 0x18e41a2860d0c0a 0x276c071802d004e 0x1c6c3cc80d90cd6) (w 0x14c4323808916fa 0x7141818677091a 0x36dc0e384c1098a 0x135434980fb17ae)) (q (w 0xd4c1aa834d0a8e 0x15a2013c01b0006 0x38e35280d98a42 0x90c1e985310e86) (w 0xd342a384d50d9a 0x716001835306aa 0x151c26a83d31851 0x18e420a81c48433))) (q (q (w 0x12342458b7d0c8e 0x2cec26084c50cee 0x2f5c013801b05f6 0x36dc10c80890f32) (w 0xd5426a85470d26 0x15aa0e2c00306a6 0x36dc147c3eb0d4a 0x183431c42f78a8e)) (q (w 0x19dc33d8b7d037e 0x14c37782f7097e 0x36dc044879917ae 0x105407140538a8e) (w 0x19dc071cb7d0c72 0x18ac0dfcbc5147a 0x8fc07e80530c8e 0x1d0c3cc81c50606))))))) (q (q (q (q (q (q (w 0xd3410c85310112 0x9c00d835306aa 0x151c00181c71b6e 0x1bba029c69309aa) (w 0x71611c81dd155a 0x17b424682fb0ce6 0x14c42a386470c56 0xd541a984170dfe)) (q (w 0x121424580e28433 0x1e643a185470cee 0xa3c12040e38112 0x12fc07e82fb038a) (w 0x14c410c80e30982 0x2f5c1a98355069a 0x159a071c5471b6e 0x2b406c41c58a42))) (q (q (w 0x1e5431c8415038a 0xc463083df0eb6 0x86660287430dde 0x10543a780310df5) (w 0xf7c31c84d318c2 0x2df410c87590f26 0x131433b848d0916 0xbec1048b3b0982)) (q (w 0xd4c0718457180a 0x2f5c013801b0006 0x13542a386931b6e 0x1a9421b403180a6) (w 0x32341a2828c80a7 0xf7c2f682fb0476 0x1dec3bf875b0e8e 0xd342b581c50142)))) (q (q (q (w 0x36dc5eb801b0006 0x30141e985e90d26 0x1234242854709aa 0x2cf44e586008143) (w 0x7340ed86b7131e 0x2ebc04a40e38bca 0x38a10cc20705f6 0x2b42b482398a2e)) (q (w 0x357c30686050142 0x8ec35f8bd7069a 0x6c2ea86310432 0x30141e986930006) (w 0x286242854709aa 0x28423682390acd 0x86411d834d090a 0xc00d85d50c62))) (q (q (w 0x135460283d30d26 0x16243ac40a18a8e 0x1a041ef81b50c12 0x122c05041b5897e) (w 0x1afc10c823b036a 0x71c013801b0c62 0x17a42f285d50006 0x151c60283d30062)) (q (w 0x38a050c69309aa 0x11b42b385170a36 0xf7c11d875908b6 0x1aa426084bf05f6) (w 0x2845be86770d56 0xd342a383d3180a 0x2f5c013801b0006 0xc42f4869309aa))))) (q (q (q (q (w 0x1d0c3cc81be8143 0x14c404486470c56 0x36dc01885e90142 0xd342a384d50d26) (w 0x6c001835306aa 0xf4c1454031804e 0x28626a874f089e 0xf4c20b873f057d)) (q (w 0x113c3a740e389aa 0x2841a983550146 0x183400d8605082a 0x71c3048681090a) (w 0x13542a38db70d7e 0xc1aa83530d26 0x159c05686a48143 0xd541a680a10ad2))) (q (q (w 0x151c6db802706a6 0x286001869309aa 0x2f4a056c5270ad1 0x1e543ad812d08de) (w 0x1682096c79b089e 0x71433d8441087a 0xf7c5e284bf147a 0x7120dac0ad0bd6)) (q (w 0x2f1451e83f5087a 0x18820dfc0ad180a 0x16240de828b0882 0x178c0df84bb0d02) (w 0x28c056812d036a 0x1de43aa8743089e 0x1e543c9879b0eb6 0x36dc5eb80e30c72)))) (q (q (q (w 0xc0c05084d50a8e 0xd3431886bf0432 0xc400d835306aa 0x151c00181c70baa) (w 0x1ab2050c69309aa 0x4fc4f7405380a6 0x9a435b833d1672 0x145c22080e38516)) (q (w 0x1e3431080e2825b 0x28c2f1812d08be 0x38e26a80ad0a2e 0x10f422085a10259) (w 0x38c1ef875908b6 0x14c1e980a3015a 0x19dc35586a9097e 0x36dc0508b7d0cea))) (q (q (w 0x151c26a869317ae 0xd4c1aa834d068e 0x14e013801b0006 0x251c3f783290fd1) (w 0x7a434340a185d2 0x28e3f787eb0fd2 0x38e441898f06c5 0x2094096c7d714b1)) (q (w 0x28405182d71052 0x14c0138031039a 0x38a051c003069a 0x6c051884303d2) (w 0xd3402981cd0142 0x14e00180270062 0xb241ce817919d1 0x2863f787e90dce)))))) (q (q (q (q (q (w 0x12142518a1f0c55 0xb5c05040a3815a 0xd1c1a680270062 0x38e26a85470006) (w 0x3a407086e30145 0x258c406894110fa 0x36dc0a985b903d2 0x38c4a884d50d26)) (q (w 0xc402980a106a6 0xd1c1a6801b004e 0x6e26a85470006 0x66c5ec8c9315e9) (w 0x20a4373880713ce 0x9c01880a10036 0xd341a3854709aa 0xf9c2b340038006))) (q (q (w 0xf7c3ad84108037 0x87469040278c12 0x5ec013403187b2 0x116a013c6bf0d02) (w 0xf7c5be87590d52 0x54c3584027804e 0x28629580539672 0x28e16e8d851019)) (q (w 0x28c29585930d69 0x282051c81f14ce 0xc40c80a30b32 0x148c64988168143) (w 0x164c35a80030a5e 0x28e001834d101a 0x207c1dc83bd0dd1 0x3a41d986030612)))) (q (q (q (w 0x148c4c584a3102e 0xc34985170a5e 0x121426787ab101e 0x38c0a986b481c7) (w 0x16041048a770142 0x361436040a18146 0xd3434c80ff0f56 0x28e16e8003101a)) (q (w 0x54c05181a91321 0x28440381110006 0x164c004880c8143 0xc19581a906fe) (w 0x24d2004c0a11012 0x1aca051c4f10a56 0x5142cc89ef0b8e 0x12da071c1e70402))) (q (q (w 0xe405284f10a56 0x1452074c11103f6 0x7cc0a380a509e2 0x3a407180150386) (w 0x444001823305de 0x2440680a11012 0x4cc05180a481c7 0xcb44ad82f103ee)) (q (w 0x2440680e3100e 0xc08880a11012 0x15842e386b48013 0x1f9c00180f30143) (w 0x148c1e140e38012 0x164c22886b30d6a 0x38e00180e3101a 0x15e2019c5f90065))))) (q (q (q (q (w 0xeba074c4ef08f2 0x102207fc4950796 0x1ac2099c2bb0566 0x12541d7414788c2) (w 0x69c0ca809c82f7 0x6f627e86e0836b 0x21520dfc50b0ab5 0x1a845dd41c58bf6)) (q (w 0x1b9c0434201989e 0x42c1b883128413 0xc9c11082f90b66 0x5bc34280da8433) (w 0xc9c2d9824f18ba 0x3d445642398212 0x93e112809c8477 0xc9c11c816f04be))) (q (q (w 0x50c2d7423980d2 0x8e41288d150d06 0x42403483271296 0x22dc10488770476) (w 0x18c10c87890e0a 0xdbc04e414380d2 0xc4c11d894b02de 0x1c1445b81430492)) (q (w 0x18c03487890212 0x8641048877064e 0x27434e85768287 0x5942d98265044a) (w 0x1a3c193894b024e 0x22cc08485d50286 0x22da0a1c5dd0bae 0x21dc0a1823b0d16)))) (q (q (q (w 0x50e2ee83270412 0xb0c085866f1025 0x5963c4842b0b66 0x175c45982190286) (w 0x50e19385d50bba 0x596193821902c9 0x144c60e830f116d 0x199c16980cd087e)) (q (w 0xd0c30a82e11366 0x8e63e281e91352 0x59445983270216 0x8ee10488770286) (w 0x1a14090806b0149 0x1c146368987116e 0x274112825f04ca 0x4440b2823b0b66))) (q (q (w 0x1ae1048877064e 0x26cc30d81531279 0x81c0fc88b30afa 0x25fc13281cd0f12) (w 0x1a3c03482cb04ce 0x1ae193814300d6 0x48611081ef04c5 0xc9c090879f0f11)) (q (w 0x18c4ad87888243 0xc9c03588490242 0x241419382ec80d7 0xc5437982e08243) (w 0x2ec20b2c3270d46 0x1644170854709aa 0x3c430d88af02a6 0x44405282391366))))))))) (q (q (q (q (q (q (q (q (w 0x7340a1868f064e 0x7be10488770686 0xd0c0f78165116d 0x8cc49581cd0496) (w 0x484424806b0bf6 0x352a0b2c20910ee 0x14fc47d41ef83d2 0x185211cc1531676)) (q (w 0xd0c5f0861f183a 0x22bc078823903d2 0xb4c16a86f3062e 0x1f140a1832703de) (w 0x1a8c00e820910ee 0x26cc0668c3083df 0x7a44d489230c2a 0x29424d8343019b))) (q (q (w 0x44400e81ef116e 0x24ac2fd87c50286 0x484424823300d6 0x3320f7c20910ee) (w 0x26a44b4849b005e 0x1c12066c1e9014a 0x33211cc4a70596 0x1e2411c88b70686)) (q (w 0x484424816503de 0x8cc035892b0bf6 0x82443b81430222 0x261c04e406b8f8a) (w 0x15dc09340cd8282 0x1a408483270d3a 0x1a1418b41218d1e 0x33404e80db06e2)))) (q (q (q (w 0x42419380cd930e 0x1a438240db8242 0x50607a88d08243 0x19bc04e8dcf0f41) (w 0xc9c4c3899b1a3a 0x54c4a041659036 0x16640528bfd10a2 0x82443f88e10222)) (q (w 0x17ec54a41ef9036 0x2742fd80bc8473 0x8840f8858f043e 0x59408582390f42) (w 0x7bc46e81411336 0x21fc19388e11036 0x31462641658412 0xb2c50a40c59892))) (q (q (w 0x7be0fc8063064e 0x59205dc3270175 0x1e820f7c1ef0e0a 0xf8422381ef01b6) (w 0x7c4090807283df 0x1a8c19381ef0442 0x16a4367407382ca 0x234165831704f2)) (q (w 0x1e843828c530212 0x17f44bc83cd0806 0xc4401e80c3064e 0x30e0b286a300de) (w 0xf4061806d0e09 0x594039806f0622 0x1b401e812280e7 0x59419387050b9e))))) (q (q (q (q (w 0x1c1404684748187 0x2b5416741ef82ca 0x1f4c08889a905c2 0x22bc104887f112a) (w 0x214410fc07311ba 0x16cc13381cd1b62 0x1a40468327003a 0xc9c165897e8473)) (q (w 0x8ee0b2870500d2 0x594193868b0f41 0x92400582388493 0x7bc0b287050476) (w 0x1dc05d40c38186 0x36c3d0881b0076 0x89411082550496 0x36e0f4821e8177))) (q (q (w 0x2ec19389df02c9 0x59205dc0c3022e 0xc9c09c40c38d3a 0x23405d80c30b9a) (w 0x237209cc1650e0a 0x2142039c07301b6 0xc9c09c807305e2 0xeac00e85cd0246)) (q (w 0x1b4a039c0bb0186 0xb2c32986610b4e 0x1734131825d0d46 0xc9c039809b0242) (w 0x1ce05d81650d46 0xc9c039822113bd 0xbac428407382ca 0xc9c43f80730686)))) (q (q (q (w 0x347440440738412 0xc9c1b8809d0177 0x1bc27b40c386de 0x43206dc12b024e) (w 0x19bc04e87a3092a 0x43619388090176 0x4342e9832701b5 0x258418982251012)) (q (w 0x2162061c3270186 0xc9c08880a518a6 0x1a8c52e885881b7 0x2fdc223410d909e) (w 0x48634883e11092 0x7e4062824f04c5 0xc444bc803d0f46 0xc9c090806f0bfa))) (q (q (w 0x42c08480f100e6 0x42c06d809c818b 0x213c03984cb018a 0x176438b40db8186) (w 0xc9c2e7847500d6 0x1a4408581090f66 0x1cc26580c510aa 0x9e2035c8590186)) (q (w 0x1c5c424806d0072 0xc9c23a803d0bae 0x2154348810b0f66 0x132c06280a510b2) (w 0x444061884f00e6 0x278c3d180db011e 0x3c40868109064e 0x1aa06dc0c300e6)))))) (q (q (q (q (q (w 0x31405280db061a 0x213c26580c30222 0x169c36c406b80e6 0x181466b40c58d46) (w 0x27c034820104ba 0x18c429f8549018a 0xf6c1038bbb098a 0x212423a85b30c6a)) (q (w 0x42c07887b3064e 0x175435d88550186 0x17fc03984d50d22 0x1e8c11088ca818b) (w 0xc9c2798065081e 0xb2c132406580d2 0x1944248635040e 0x30c0848327007a))) (q (q (w 0x1a442a807300d6 0x30c085847500cb 0x992035c705018a 0x31611283270b66) (w 0x21243d1824d0809 0x314037806307c2 0x212206dc073064e 0x7e00f824d0bfe)) (q (w 0x42419380db06de 0x1ac42c80c30216 0xd1c00f40db80e6 0xc9c26086770d92) (w 0x135434880c301e2 0x1cc03588590a8e 0x7c0328428803f 0xc9c06d809d00d2)))) (q (q (q (w 0x1e8a00fc0c30216 0xc9c2d982190856 0x42c00f85fb00cb 0x2ea00fc0c30212) (w 0x13d438a406b864e 0x3343d140bb80de 0x166419381c50432 0x714032406b80d6)) (q (w 0x166403581090216 0x42c0ca812680d7 0x7c19381c500ca 0x1ac031800b0b32) (w 0x2c1c22d855280cb 0x14ac5e6406b8eee 0x4c40d3809d018a 0x7c278832702ce))) (q (q (w 0xf5422686b68187 0x1bc278852b096e 0x30c032801f00c6 0x216400f859680c7) (w 0x1940888063014a 0x1b542ac80808187 0x1a8c00f85a70da6 0x44403180a510b2)) (q (w 0x49a040c0c300ca 0x212426683db146e 0x1a6c06383d700da 0x11d42d9847f007a) (w 0x1cc4278485064e 0x44403180a510b2 0x69c034808d00ca 0x37200fc01f0102))))) (q (q (q (q (w 0xba41898317015e 0x42c04b832106e2 0x1962bb81ac80c7 0x28c29585cd096d) (w 0xf84053406989e2 0x18bc31380168103 0x28e2ff80ba812f 0x1aca057c525136d)) (q (w 0x176c36540bb82a6 0x18dc107834f1896 0x171c23c85728187 0x14fc2a3852b09de) (w 0x12c407f84b6818b 0x2c42063c52b09de 0x2f8416982d50cce 0x2f2066c2e11826))) (q (q (w 0x48c04d873507da 0x26e19380dd022a 0x16fc2e1829f042d 0x36e0a9872a817b) (w 0x1ac2078c2dd1b0a 0x24e207fc5970a66 0x8fa084c6930bbe 0x292a016c021005a)) (q (w 0x54c4de410d8e42 0x48e51683d48243 0x48a095c58f0d11 0x179a091c4b51126) (w 0x3cc05241398742 0x16e196805a82cb 0xf0401780250235 0x2dcc1a58300804b)))) (q (q (q (w 0x69e3058b78805f 0x152a0b8c1710ab5 0x24420d6c4b5092a 0x25020e2c96304fa) (w 0x641d741ef8dce 0x2bbc4e284b5072a 0xbba100c53913ea 0x24ec18582010b52)) (q (w 0x82600188508403 0x31bc66342199082 0xed210fc9bd0616 0x219a110c87d0dce) (w 0x54c42142258006 0x21fc0018a408473 0x8ac2e689c48477 0x244c5e6864d167e))) (q (q (w 0x216c66f82ef09ba 0x80449d861b0476 0x80637382210a72 0x171c10086e70471) (w 0x202100c2211282 0x5240c180dd0462 0x88667c84808103 0x1b5a118c11f0bdd)) (q (w 0x151422d42398ab6 0x2b0431d8a0b0f26 0x185c56485bf053e 0x24ec448423b8afa) (w 0x139c30d8b53101e 0x237a122c61b048a 0x166c2cf8249850a 0x792125c57d0bc6))))))) (q (q (q (q (q (q (w 0x33b43f341e58542 0x1faa126c7fb100a 0x7941c4424f99b2 0x5fc34786170832) (w 0x1cc1274251830e 0x1fb449f824c849f 0x93641b824f1486 0x28f2127c5190945)) (q (w 0x123c127824d07b6 0x614128845b0dde 0x187430f82450496 0x7ac0eb827f050a) (w 0x166c0e681df03d2 0x1a3c27386170b3e 0x1b72122c57d0bc6 0x14841c6824b98ca))) (q (q (w 0x1e4c3be86a70c76 0x93e22d845d08b2 0x23e41c881870c89 0x69c06884c284a3) (w 0x75c1288425091a 0x187430689b3051a 0xee41d18617049e 0x28f412283bb076e)) (q (w 0x15f41ed85bf053e 0x1a3c2f184e70c6a 0x130c0af82da84a3 0x109439b848d0112) (w 0x16fc14f8617017a 0x69a12ac68f07b6 0x1bbc5c4825d891a 0x95447c81ed0832)))) (q (q (q (w 0x16fc14f8a3d0c2e 0x7b634784e707b6 0x2fa43be86a701b1 0x26cc30e845d08b2) (w 0x94415d81ed0366 0xedc1dc83a30c2e 0xa7c51e82450776 0x18d42be83db0b7e)) (q (w 0x36634785e309ce 0x6ce140827d1365 0x18ec290829918bd 0x11643c9877d0d4e) (w 0x10620f6c45b08ba 0x109447c82fb0d7a 0x1a5c262848d0dde 0x9461ed84e70d1e))) (q (q (w 0x1dec17a825d0de1 0x31940c38521071e 0x139c3988419042e 0xb6412a425d853e) (w 0x14842468c65034e 0x152412e87430dde 0xeec06c81b304a2 0x7b430e89b303ae)) (q (w 0x16fc51e8635053e 0xe8c1dc83b707b6 0x139c2be8617048a 0x7b45bb868f0bc6) (w 0xedc1dc83a30c2e 0x16fc14f8a3d048a 0x139c31a857d07b6 0x136a06cc68f0bc6))))) (q (q (q (q (w 0xaec31d8521152e 0x117412787930efa 0x5841c541ed88b6 0x2f41f3856b049f) (w 0x1a3c273817f173e 0x11bc60280b084a3 0x155449b841884ab 0x185c398878104a2)) (q (w 0x69a128c68f09ce 0x2f45c4849901a6 0x159c1c281a787ce 0x1e1c39985550ad2) (w 0x1bbc319844f0812 0x97663286170746 0x9740bf824f0ad1 0x1d0c2908c650052))) (q (q (w 0x26cc0eb82510e12 0x183431980d90776 0xe8c1dc83b703da 0x178c2be8617048a) (w 0x7b430e84e70d1e 0xedc1dc857d0c2e 0x178c27382450746 0x113c60d41ed8d1e)) (q (w 0x93e2b4838f02c2 0x1ccc2aa81a70acd 0x5fc35384090f0e 0x1484632824f0706) (w 0xe8c30b87430dde 0x61c20c41a78c66 0xf9c05e424f82fe 0x9460b0834b0ad6)))) (q (q (q (w 0x94420c855504a9 0x1cc43c0824f071e 0x26cc0eb8283034e 0x15f430b861d0c66) (w 0xedc0f681b30776 0x36434785e309ce 0x92a0d3c2450772 0x1df431d838f0a42)) (q (w 0x116c22e8793049e 0x185c0f681b3034e 0xe8c1db83b90afa 0x1a3c2f184e7048a) (w 0x7b627f856a834f 0x18ea125cc6508de 0x2b2212ac7950ade 0x14041f386810372))) (q (q (w 0x9442b4856b0a06 0x178c273857d0a8a 0x6e405e425d8d1e 0x14041f386811592) (w 0x1afc1a685690ad6 0x1ccc12e8a0b0d86 0x10742be861704aa 0x139c34785e30496)) (q (w 0xe3c0d9838a8497 0x6a125c2450496 0x6dc3408ac90a02 0x15f430382870376) (w 0x7340f4824c8037 0x1b241c183850036 0x191439d85430d56 0x61c0c2824f1416)))))) (q (q (q (q (q (w 0x69c20e824b02fe 0xeec1dc857d0c2e 0x139c12283b701b2 0x181a00dc68f0bc6) (w 0x1cec35586c90706 0x93c50584db0c8a 0xfbc11d856b02fe 0x2a0c2de820b00ae)) (q (w 0x77c5bb82b7047a 0x1a3c27386170036 0xedc1d1857d0bc6 0x2ed200dc2450776) (w 0x140c2b341a78a86 0x2e2410b41b78a0e 0x14042b341bb8372 0x1a9c60d423b8a0a))) (q (q (w 0x14842b6856702fe 0x1d0c0db845b0d52 0x73459b824c836f 0xb944d9827b04ee) (w 0x8ec22d861d0c1e 0x17041dd81bb0d02 0xf9c0db83e9121e 0xedc06c801b0b7e)) (q (w 0x185c12283a30772 0x139c34785e30afa 0x734628824c8377 0x92e4d9827b04ee) (w 0x34c30e860f1352 0x8ec248845b019e 0x92c30740cf8afa 0x15b2069c57d0c3a)))) (q (q (q (w 0x61c20441ed83da 0x34c22c81ed02fe 0x6e437782d501a2 0x1ccc39c80cf0d02) (w 0x185c0db81bb0e6e 0xeec1db83b90746 0x243c1f385c101b2 0x15f400d85bf07d2)) (q (w 0x1a3c2f184e7048a 0x2e7c15d8418819f 0x1062069c24f0722 0xa0c1c780b104a2) (w 0x75c10b80d30366 0x1df422e861d1366 0x93c2b681ed0a42 0xfa448780cf0e62))) (q (q (w 0x6c2df85c107ce 0x178c34784e70c2e 0xedc1dc83a30afa 0x25f43f6401b848a) (w 0x1f9c29c81ac8163 0xe1a067c7fb0fd6 0xbf417f80d11712 0x33c03980b1042a)) (q (w 0x185c41b83890686 0x61404183bb0746 0xacc2be81e5071e 0xecc1dc80d90036) (w 0x20e34785e3048a 0x20c0ef820f0479 0x6e2f1801b0566 0x220c46a81ef103d))))) (q (q (q (q (w 0x2c637382048107 0x221a067c1d31045 0x34642d887f0006 0x50206cc8f511b1) (w 0x36606c80f5044a 0x7620a0c84d0811 0x3652056c0ad1946 0x2dfc0b441ad8c4a)) (q (w 0x12fa0b4c69b07b6 0x1b2c33c8677004e 0x9e2a38b7d034e 0x21220d3c1df12d1) (w 0x15ca0dbc8550bc6 0x2ef20dcc4790b2e 0x14cc40b41bb8a92 0x3cc46841d38a5e))) (q (q (w 0x5241d841e58ffa 0x7be32a88dc83db 0x6400780170759 0x5ac1f08094840b) (w 0x4c23c826a842f 0x1a7a112c047084e 0x1f5c46e423b88f2 0x222422242458bca)) (q (w 0xf8a125c9bd0612 0x21fc45780f30866 0x9460a9824a849b 0x93212ac5251aa9) (w 0x9142f288dd0bd2 0x179446e42458422 0x3554294881a849b 0x9c40b9812884bb)))) (q (q (q (w 0x14f40bc813d0676 0x35541c783ff0802 0x5ac2fa842f012a 0x214418c834d03e6) (w 0x54c2e3825d10fe 0x10cc1e68ba70dce 0x17dc1848629052a 0x91412687fd115e)) (q (w 0x81c17981ef11c2 0x17a411b85d50422 0xc06741298bca 0x175425081290b8e) (w 0x5ce1088047040e 0xc11287d70df9 0xc241e489bd0c52 0x12840948173019e))) (q (q (w 0x84402382070baa 0xc2e3824a82e7 0x128404a88b702d6 0x1754103817307c2) (w 0x84402381290bd2 0x27bc28586b482e7 0x84436d82310b6a 0x32fa0f7c5e50baa)) (q (w 0x1a1409c422582ca 0x81c4ac84b1096e 0x89427785d50422 0x23ac0018d090466) (w 0x4a42f2817303de 0xc29680e28273 0x23ac11982250272 0x4a42f2817303de)))))))) (q (q (q (q (q (q (w 0x20043b68cbe8273 0x11e411d80e90aea 0x3502103c0030b26 0x81c29784af0a46) (w 0x4e4441859302fa 0x7bc475800308f2 0x179409481731a12 0x4a610882330baa)) (q (w 0x16da09cc5c70b21 0x18b418c417382a6 0x70404a417d8c4a 0x7341ff85cd1366) (w 0xbbc45389c50246 0xc640a284930c36 0x1abc32686591002 0x1e2c31286290c5a))) (q (q (w 0x24ec3f341c186fe 0x7042db41ef8f16 0x1faa0e0c78b03de 0x5ce3c581c102e6) (w 0x1b6c0e0cc9312e1 0x3544ec41ef9a36 0xd0c06640d583f6 0x3362eb801b03d2)) (q (w 0x5cc40281ef0fcd 0x7bc10087e683df 0x1f5c3f742078936 0x1f9a118c1ef044b) (w 0x7bc3f786e7058e 0x2a4459787ea846f 0x7043f34245839a 0x1fbc37386b90dce)))) (q (q (q (w 0x15fc07081bc8383 0x2ccc6a283bf077a 0x18b42d1859d1662 0x1fc40e0861b0c4a) (w 0x1fa42f287fb0f4e 0x6f410987ea837b 0x8dc12287ef0dce 0x7bc3f782311002)) (q (w 0xdcc05541bd840e 0x7060b987ee8157 0x5c628881710db1 0x1b9c22888f10d65) (w 0x320429487e683df 0x113c3b941ef83de 0xccc16e815a840f 0x56e11982f303de))) (q (q (w 0x35242e582251001 0x56e0ad87eb05a2 0x84e1518b251735 0xa5c38982b90281) (w 0x1f6c07d80f70426 0x23fc49685c50b0a 0x33240c081090b96 0x56c10885df0d26)) (q (w 0x113c0168abe8283 0x8963ac87610dde 0x8c62e385611379 0x19b4327868311cd) (w 0x11e4331852f0a46 0x171c31489bd0bf2 0x9162ef8712846f 0x113c028802d16b9))))) (q (q (q (q (w 0xf743ac87610dde 0x84c14b80f7048a 0xb62ef82110082 0x1f0c23c85f9081d) (w 0xcc44f42458992 0x7404f8071048a 0x1d643b086ef089e 0xb426484ed07ba)) (q (w 0x16141ec8213052e 0x171447f804101ee 0x332449681810212 0x8442ef82330d26) (w 0x24b2016c15b0282 0xce10885df01f6 0xa5c112871307b9 0x10407b85850426))) (q (q (w 0x60408485c511fe 0x177c3498cc9125a 0xcc01684eb0422 0x2a1c6a0402d82b6) (w 0x1ad422886b314e6 0x23fc1a385cb0db6 0x309444140338bbe 0xb417980331922)) (q (w 0xce2ef88ff0b96 0x4b60968b0d0739 0x220c40f819b02a6 0xb411982f31922) (w 0x177c47f83470422 0x5062e5803310aa 0x64c28481bf1a35 0x76c11e415b8b92)))) (q (q (q (w 0x177c0ad839d055e 0xd1c01686df0422 0xcc42a85df11fe 0x220a0a0c1410b96) (w 0xcc42a81411a92 0xce084867d0b96 0x43420441418fae 0x2c24049800306a6)) (q (w 0x8b406482ef039a 0x44410885df0d26 0x504421898f0d66 0x57402085cb005a) (w 0x177c47f8211125a 0x249401981090cfa 0x210a019c1090cfa 0x73417781db0282))) (q (q (w 0x5740208642821b 0x8f414b8093125a 0x177c47f8211021a 0x32c0e283448283) (w 0x1d140a080031496 0x24c14b844b0e46 0x444019810d047a 0x5740208693005a)) (q (w 0x177c47f8211125a 0x15aa019c1090cfa 0x1884014410d9816 0x159c22084428053) (w 0xe0c01484130aaa 0x9b402e83eb021a 0x1cf43c886ff0e0e 0x112c04484170f06)))))) (q (q (q (q (w 0x4342dd83dc8053 0xa40c380a900ae 0x44415b8b250482 0x1a4c2e285cb005a) (w 0x844496815d0082 0xd3408485830b0a 0x177c47f80330692 0x1bc460284088053)) (q (w 0x2fa02bcb250482 0x15c15e8385082e 0xa409a80fd097a 0x5742c280330692) (w 0x4242e288ff0082 0x177c349892d0302 0x12a445740298422 0x172c2bd88dd11a2))) (q (q (w 0x8f40e684df0212 0x139c26a82110bbe 0xd2422782bd0052 0xf743b0834b008a) (w 0x171401484e709aa 0x23fc10885df0d26 0x43c25940338bbe 0x12a2022c32b05da)) (q (w 0x1144288963039a 0x21fc46888af0792 0xcc26f84c911ba 0x32c064857b0b96) (w 0xf743b087251496 0xb408884e70b8a 0x1354084867d0d26 0x8442ef892d0052)))) (q (q (q (w 0x21dc4c783f88053 0x245c46e40338b32 0x206a022c61b0c52 0x15e014804501fe) (w 0x207a044c5331035 0x67440f40bf8a66 0xf6c45985c7017e 0x8442ef86930b8a)) (q (w 0x171205fc029005a 0x177c34982371b72 0x1712065c0290422 0x3fc06540fd87b6) (w 0x2fe01485cb017e 0x13d429185570371 0x3f448b88b313de 0xb410885df0d26))) (q (q (w 0x2fc314861b0052 0x8dc475405780ae 0x1a4c07e88b70b96 0x238401482110bbe) (w 0x6542af405780ae 0x14ac07485730a2a 0x2fe23c84f50b8e 0x15e4002832b04ad)) (q (w 0x2fc05289491106 0x3f445984f508f2 0x171c08888dd10aa 0x177c3498ba70d76) (w 0xa42e3802d0422 0x2c0570b96 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,19949674379627129561587718),(1,69825498636343),(2,495452587550998569),(3,1062977070777671843),(4,702645663032860727),(7,128657491853445),(8,8080628753723086610493),(9,9445791439210440949862),(11,128657491853459),(12,128657491853475),(13,463926293466521665),(15,6752319071829623316532),(17,15638241382),(18,802211744924353257518410235929),(19,21103888029796410209706511280082845762),(20,495452590369595433),(21,3800358072196287201305),(22,684607623412506665),(23,292183169117072661701265342495),(24,544758000001949198793749233751),(25,8449626716385634222144),(30,1630311),(34,130299040809001),(35,15369789542),(36,15772442726),(37,17114718310),(38,9076870068534930620518),(41,120956748857397),(43,567514033100873769),(45,7859218298442515480729),(46,9740205143287027277828),(47,207996898847158481117142654980),(49,824258248886706329),(50,628931574336877928096916750433),(51,328789163828871193),(52,959357441212096608),(53,20937491106743614853318567857196613652),(54,905332389907341457),(56,756688309946753156),(57,100616656592982),(58,855785096552431718),(64,130854165962854),(65,125351037141056),(66,65289410742128094764662880),(67,140750441865369),(68,14831845462),(69,1017922379719188582),(72,128657692844189),(73,468396903785332753),(74,1071984267951915110),(75,130307497607315),(76,35737685008404),(77,1031424931324436582),(78,11678236816),(80,786516),(81,905332388095271008),(82,1026937271796375576),(83,9076870065234516426854),(85,1148519072331636839),(86,11602029752402043706506979018667421191080977350662),(87,120411020501188),(88,12953510057),(90,1153050162098765908),(93,1933365),(94,5963320608758734235036160794886178),(96,15638012006),(97,4685941425712683933737),(98,959377230072111191),(99,117111478567008),(102,31133566534274938283925510),(103,2080894),(104,1144019870682980416),(105,118478309283350923593498630),(106,8449626709787826757734),(107,10403119255),(108,76774611784724670113677377),(109,10536779829),(110,16577388646),(111,2048763556935944383391690479837190),(113,85770430505015),(114,257522056795314166892698214405),(118,207993875130454222513822023684),(120,46183850942517),(121,5704785945),(122,116556756066369),(126,35667370430758768689618982),(128,10256632915856673923090),(129,10256777031044749778962),(130,128106594902118),(131,463906499438387236),(138,128108473950310),(139,15637749862),(142,32988906012707),(143,17114783846),(144,15369732149),(145,71637267518373420261245109),(146,38386973738388089511256089),(148,57728051781671),(149,135255299866787),(150,5192774760820167043653378140086310),(151,35737819324436),(153,1783461189855199238),(154,2089328376143321511229624991162374),(155,414379549934518323),(156,15839436896),(161,7379521881134630510695),(162,1794195),(163,9445723865966187421732),(164,15235047526),(167,14765744285),(168,120407261945996),(169,2105397),(172,396351403905458184),(177,46733271146501),(178,1026937271796539457),(179,972878685253345416),(180,5192928282307638465462364241829961),(181,16040943718),(182,119988322805680797674160132),(184,9408947493954840125537),(185,83571407069208),(186,8634058123377103929509),(189,117112149655684),(190,130306759196799),(193,100616522457190),(196,1876061),(199,12214337590),(200,423386749323616326),(203,8707894648615839637667),(208,1026926279431553061),(209,125909249466537),(210,1153027619828400281),(211,56631627382825),(212,106113677860960),(213,8671014675663201566822),(214,130306759098420),(215,3984965150914137309189),(217,56631627325489),(218,95668317397088),(219,1026930678283706420),(220,9408839397669923790944),(221,35666890743346461774700575),(222,12282167320),(224,105563317854232),(227,35666780062882018242256947),(228,77075773324007489383063655),(233,128657693294688),(236,1416241615949024695872086655212401595296907270),(240,106115154387046),(241,100615582302260),(242,116558433796161),(243,729663412842258497),(246,124804368728166),(247,12953255960),(255,125356406538405),(256,10536779840),(257,2285845),(258,128657491853511),(259,1517738365204692998),(260,810717758425063476),(262,140199075274854),(267,1058473469204021350),(268,819754096751550516),(269,1108009764556865682),(270,7785057475544413298758),(271,1153047412916592724),(272,633897239908289924001361887329),(273,1031441426146426982),(275,1148547663123529830),(276,40878588658308655252281199112474664996),(277,1071984266945257574),(279,819750800968704162),(280,15368716372),(282,7748456729070428528676),(283,8449514066465123541030),(284,77380661366790429886103649),(285,9445723868171183792224),(292,59927746093088),(293,1153050162836865126),(295,14462684238689358585862),(296,1053968220308684853),(297,100067035119783),(298,15369724117),(300,3837386664484639416328),(304,17114259558),(309,71335183677961896250147016),(328,1967557159286397832114633198157830),(330,125907840344166),(334,40878466949001495932560044426695204946),(337,3800358068347996520473),(338,140750441750681),(340,1144045712696500327),(341,1144045712696664167),(352,125906229469347),(354,12953460894),(382,34088551759894),(386,87421711753356),(387,207993875130454222513822081030),(388,15369535590),(389,15369609373),(391,8523522113),(396,1053962173263904895),(398,4353927053985891147849),(401,1876021),(402,17181605972),(407,4685936918815998386249),(408,17114316902),(427,12148088995),(429,38083487850833777065590790),(430,2089069),(431,12953575568),(432,30528955996465790372315142),(434,8634121187518869840077),(435,19607451737810179669983394804158087177),(443,17114325136),(445,9445881518896482345056),(446,14227865684),(457,262470492258837264976979705860),(458,1031445275577917587),(459,9445804950007443751057),(463,9445602259984987791520),(464,1108014716520022118),(469,108312768168068),(470,109412279795844),(472,124805442584708),(480,11953868503918762827780),(481,130306759295132),(482,10779734354274032176319467837779868041422905065476),(483,855784545454309478),(494,179226167279687),(496,1638599),(497,116555279663145),(504,62870636594534725597626501),(505,21762362033678585266511876),(507,292766964819296303),(510,163424709612943488351884935172),(516,1783450743219552262),(517,125908175741030),(524,1765436344710070278),(528,8449568162992671105126),(529,112710814679172),(534,120407396073604),(535,129203489095812),(537,125908377215078),(539,436900846807654432),(541,135255702519910),(546,1153047412916944998),(552,2097357),(553,1108014716520284262),(554,8671014675666288943305),(558,1806001730732261442),(559,1751958535203815490),(562,2089196),(563,1153049063325278310),(565,2097261),(568,1513254010118275088),(569,114912724066400),(573,114912455172192),(579,1053962173263970376),(590,46733271146515),(594,1031445275578105908),(604,69218862391245859177250918),(611,32040076413534074370097218),(619,4685909894469454659609),(620,140744401395748),(621,262470491963644309505084358662),(628,1153061708849668198),(634,119310501748832),(635,119311240331361),(636,119311239938145),(637,119310434631777),(646,17181597867),(650,14698610901),(655,729663412841750553),(657,14832853088),(665,14832345184),(667,38387896309796549945917471),(670,8154442781860312612961),(679,124258908299366),(680,116558433886297),(683,140202699612256),(686,139652943298657),(688,14831845460),(689,35737819324452),(695,14610393299268996825094),(696,160631556181250641397687499302824799502342),(700,9445723876418527690848),(704,34088551882790),(707,427876053152079903),(709,783720354480799876),(712,140753327792224),(715,17249067104),(722,129207985799332),(723,140200551833744),(726,1157551013483913380),(727,8560320698775345209508),(728,71335072983983906331328644),(729,11879653534),(730,140754602934374),(739,2105440),(741,495452590638030889),(742,108312969625746),(744,140202900865207),(745,95668317429913),(749,4686026994657910317094),(752,463922444504809545),(755,1053962173867958469),(760,115461003173990),(761,69219342060636069860417682),(762,129758144053350),(763,15369273446),(776,396363500479750149),(777,17114636381),(779,531481937547378695),(798,815208161765417001),(800,106114751668377),(804,9445881518899972260015),(805,135255299866726),(813,129204093173904),(814,141568431885727010705488292658911910182918),(821,163424709428498568361369796612),(824,54429986775078),(862,53330676531217),(867,30240126844950),(880,262470491963644302907209203716),(881,17282012708762353449240757578055598084),(882,32039854998554296940249104),(885,14351864145614343290884),(887,14499438098204019703812),(888,14647012050793696116740),(890,14794586003383372529668),(891,1108014713231712358),(892,584376917368210729670086918196),(897,3579082729849251962905),(902,17113546836),(904,1769983931044413530),(905,257522660704736076456588943383),(917,17181155412),(919,292763115588993032),(921,3252519),(936,89070240825351),(939,3252549),(945,129208187396292),(946,633855828738069762216030404628),(974,89070912028804),(976,89070240825430),(977,810737003167514676),(978,864780198695960640),(991,6715430087282637553718),(998,729666712316706840),(1000,423386199433338905),(1003,1876161),(1007,12953510058),(1023,130306960523328),(1035,128657491853468),(1058,135255635476684),(1065,15369412741),(1082,1026913084486623269),(1093,17114259626),(1095,15705284821),(1099,14647012061241271173124),(1101,7416383839136856023180),(1109,125906363785385),(1117,12282405017),(1119,463904850170945558),(1137,101553347939365898644881424),(1145,35738289143849),(1162,486445941139456041),(1163,59380540940329),(1164,135255098613907),(1165,436884902144081945),(1166,120960910360640),(1167,1153061708849987767),(1168,463904850171019305),(1169,55529364168754),(1171,99517145055385),(1172,860281547810644108),(1177,125906229469337),(1181,15839436957),(1191,396351403905458196),(1195,1031449123533430937),(1198,12148088985),(1204,56631627382820),(1210,1058473469740974251),(1217,140752119578678),(1225,3726679202636424093732),(1226,9408947467559648272406),(1227,130307833151644),(1232,8707908163813708046537),(1236,55529699713044),(1238,35738288791561),(1240,14124386227962115924295612256487645190),(1241,59380540940324),(1247,8560320698775009304709),(1250,14698586308),(1256,609134811496384074597167980690),(1257,1053963821725753408),(1258,468429893160902705),(1259,9445795925764081000593),(1264,468400752277266437),(1268,382835108740366361),(1271,15906586724),(1277,486445391383535689),(1280,92919202783284),(1281,106115020169380),(1283,125909249663177),(1285,38085258972452033805811718),(1287,35738154770464),(1297,1026920232118403204),(1300,122060489269402),(1303,1802349),(1308,995403825450491986),(1314,16040419490),(1315,4353827965997123420182),(1318,129208187396260),(1319,129207985578148),(1321,32989040255012),(1322,32989040255017),(1324,125355600289829),(1325,8707894651363880632489),(1326,572010484829167638),(1327,6789226065828122878088),(1330,50583374045252),(1336,119),(1339,463904850171043881),(1355,4685909894469522038815),(1366,468404600568045576),(1371,1053962173263904832),(1372,1053962173263806516),(1377,120957017759757),(1386,463926292661215268),(1389,1053962173263822902),(1391,990849099404951593),(1392,1067479020399394868),(1402,1053962173263708200),(1412,17248010304),(1422,12953510069),(1426,468400752277372933),(1435,436884902009765913),(1436,15906078820),(1437,51682885672982),(1439,130306759196736),(1440,468396903650959368),(1442,81000243739664874125524996),(1448,100063477383175),(1449,50583441154115),(1460,2109588495269298967992738181750792),(1464,499956736397221924),(1466,4501537032622733451283),(1469,32644834507276465109377092),(1472,572024229194113079),(1474,463926291318890537),(1476,14499438109751106387972),(1480,1031445275578122294),(1482,15704875175),(1483,12751970451),(1486,572010483352567839),(1487,436884902009823263),(1488,959382182841319577),(1491,2097381),(1492,436884902143983641),(1508,128657692786772),(1509,1482789),(1515,572022030372372547),(1526,436884902009708561),(1529,4685936901221664596009),(1543,1802445),(1544,1679517),(1554,12953493657),(1561,1153061708849725615),(1589,140753327726749),(1599,1062978719843868847),(1609,2097387),(1611,414379549934166035),(1612,17181663389),(1613,3246771085906261729288),(1614,14698397853),(1621,15369412771),(1624,9445881513402414268592),(1626,990904078744895620),(1628,12953493673),(1636,531454995149824019),(1639,59380540940341),(1641,7084410011900531949695),(1644,100617462030500),(1647,12282405033),(1651,17114636508),(1656,35737685008416),(1658,128657692795013),(1671,128657491853398),(1672,1031443076219551877),(1677,2089180),(1680,990909030104375495),(1689,905319193217540233),(1696,1053967671761666148),(1700,35737685082153),(1706,1876188),(1730,98966516015165),(1731,35738289086505),(1755,531476438982516743),(1756,900805694293991495)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2481176 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x171c11d85330011 0x220a004c029005a 0x2410882370b96 0x8ea004c0290bbe) (w 0x171c004887f0112 0x4b2004c029005a 0x8cc07e88770352 0x1aca044c5c70bbe)) (q (w 0x29dc1a38089008a 0x15c0028bf30012 0xb410886930b8e 0x3ec40d40058052) (w 0x5842c340098fce 0x1bc40ac84088053 0x77445f82b90562 0xac38982a3155a))) (q (q (w 0xd62015c21100b2 0xf743e886c302c2 0x1d64079867d0b86 0x1972016c2a10e92) (w 0xc0c07b83fd0572 0x77437782a1005a 0x1160e782111992 0xbf42e180fb07b9)) (q (w 0x1bbc3ac80450ce2 0x84466481dd039e 0xc0c5c4802c808b 0x2dc402883c5117e) (w 0xac022823f0126 0x177c664800509ca 0x2d02015c6930422 0x14a40a7402d80aa)))) (q (q (q (w 0x13442a6829c808b 0x3c28f87cc80a3 0xefc0724057802e 0x15e00c80568113) (w 0x24e3fa80f31159 0x2fe1cd86410349 0x2fc0d282cd06bd 0x32644f786b2817f)) (q (w 0xdfc168818e8197 0x3a61e2836681cb 0x201a07bc9d31019 0x186c1758329122e) (w 0x3ee373881f0d66 0x207c43a86e709b1 0x27a207ec0fb1012 0x2c43f380e503d2))) (q (q (w 0x3ec40480fd054a 0x2c63eb881f0dce 0x202a072c4f50371 0x22ec3f340fb9176) (w 0x26c403540fd81e6 0x291c0af85850b06 0x36e40a185e102d2 0x1a3c40787ab1026)) (q (w 0x133c41185970d46 0x1f9c4058073090a 0x28c058880d01e6 0x3d407987e7007a) (w 0x1ae058880d0936 0x30ca051c6a306f5 0x3fe35181b506f2 0x74c40b84730af1))))) (q (q (q (q (w 0xde432486d50aae 0x15e2084c5970d46 0x34cc23d80851472 0x121407f8109013a) (w 0x13d440d803d099e 0x165c05180f30fce 0x203424d80f51046 0x26c417140858162)) (q (w 0x57c051c67d0b0a 0x36e42f08169148e 0x204c271881b090a 0x1ac40385df010a) (w 0x1a3c40787ab0b2e 0x208c40586a301e6 0x2c4406849b01ea 0x291c2a480a280d7))) (q (q (w 0x12146dc85e102d2 0x3cc347880f0f56 0x3d4411880b0d46 0x137c058880d0936) (w 0x21640985dd00d6 0x28e0e882d305c1 0x2160a980851035 0x238a07fc2b504b1)) (q (w 0x93c20c838b02c2 0x1dc437f805d01fe 0x28c37886eb0dde 0x137c07985df17da) (w 0xa5c0dd841881ff 0x4263d583910716 0x49c085806d0139 0x2cec2b28a650766)))) (q (q (q (w 0x5fc12781010526 0x1a3c38f810902f2 0xf4242806f064e 0xf9407f880700e6) (w 0x1ac26f8611010a 0x202c3d5880f093a 0x2c440680f30fce 0x1b6169811c807b)) (q (w 0x27c08085a71329 0x1bbc391803d00fe 0x201c039806d0dea 0x184404283e501fe) (w 0x1eac24e806b09be 0x1a8c07987e7101e 0x126c07a88231016 0x2aa01ec0b1101a))) (q (q (w 0x202407987e70642 0x126c07a8823007a 0xf640580b1101a 0x1aca035c32114bd) (w 0x126c07a88230b2e 0x204a036c0b1101a 0x27ec291855701ca 0x18943168b39102e)) (q (w 0x3d441180f30fce 0x186c058880d0936 0x4500406d80da 0x3cc3f3880f0f56) (w 0x6058880d007a 0x202424e829114a5 0x203c3d5834912ba 0x1b45cf80f30fce)))))) (q (q (q (q (q (w 0x4058880d007a 0x12140e386808003 0x206c29f860b0c12 0xd1c1a486d71416) (w 0x145f6863111e6 0x2e7c36d8001100e 0x208c01e806d09be 0x1a3c24d87ab01ea)) (q (w 0x207a000c0b1101a 0x8f436d8ba703be 0x41a683811046 0x2c440682110bbe) (w 0x40c26f8134807b 0x26b40ab818b00ba 0xb6445f80f3071e 0x2e24396871f0e02))) (q (q (w 0x177c59282411242 0x1eac01e82b70422 0x2c44068807101e 0x1f9c45d8d84807b) (w 0x2034079803d1016 0x361201ec0010162 0x203407987e712ba 0x601e80010162)) (q (w 0x1acc228850b0785 0xf636d85b51a36 0x38c40d405d8002 0x17602e806d9046) (w 0x202a042c11f00d9 0x203204fc05d01fa 0x174405809f163a 0xc3c1308822813f)))) (q (q (q (w 0x2ae02e880b0002 0x39c40f88750ec9 0x14343f3864b09ca 0x1f7c40386e7010e) (w 0x2024055880d03c2 0x17440580dd013e 0x21440540018002 0x223c68d806c80bb)) (q (w 0x91c1d080011032 0x202c042811705de 0x6143f34085863e 0x186c40581390642) (w 0x23cc5078289069a 0x208c15b80011032 0xc4229409f807a 0x135c18d8517172a))) (q (q (w 0x13ac40d80d7018a 0x19c40980c1018e 0x202c06e83210fce 0x440c8383069a) (w 0xf4411868d056e 0xc604288070676 0x19c0c280c71025 0x206a055c0011032)) (q (w 0x1a6034880b0006 0xe3c05587e71176 0xce4134809f0062 0x73401e8823056e) (w 0x2064042880705de 0xc8403440318002 0xd1c1c780ab0fce 0xbbc41181cd0062))))) (q (q (q (q (w 0xadc0008819007a 0x20341758085100e 0x193444786b68063 0x20410d850d02d6) (w 0x38c40580dd0a9e 0x206401e88231036 0xc40a480150002 0xf6106806c8063)) (q (w 0x440c80c50d89 0x248c447805280d3 0x206407880690cf2 0xf844068a710002) (w 0x1bdc11586311036 0xf440580dd0116 0x202408b820d1046 0xc1a01ec1490062))) (q (q (w 0x9a419a82870222 0x202c0c181cb00ea 0x23cc52a82d5068e 0x76c04c8d49056e) (w 0x440787ab01e2 0xf440381490362 0x14e40680311012 0x202c1e380dd13a1)) (q (w 0x3c44798a55068e 0x52400a80011032 0xc4404803d100e 0x5602981c3101a) (w 0x8416a811301d9 0x2646a48cf10486 0x37402e403d83b6 0x5ec1e8830880a7)))) (q (q (q (w 0x14c00088190c96 0x205c1d989c480bb 0x186c31686250b42 0x1a640f80011032) (w 0x10ec076801d02f5 0x1ac42c88bc9024a 0x54c274882300d2 0xb4c16a880b00ba)) (q (w 0xb8452982e70cfa 0x440c880f0f56 0x14e4048d8500a6 0x1e740e681450b5d) (w 0x76c4038115137e 0x207c02380011032 0x203400a805303d2 0xf200ac0311012))) (q (q (w 0x158409040318146 0x223c090403d8002 0x177440983c90ec6 0x440c80150baa) (w 0xd0c15b803080a7 0x206c2a385e08063 0x19fc40585d11046 0x12b440982e114a6)) (q (w 0x293c3b18455039a 0x440c80150b1a 0xc4403405d8bf6 0x14c090888f00ba) (w 0x206440787ab007a 0xc640683430002 0x19201ec0010461 0x14e0e4806b00c6))))))) (q (q (q (q (q (q (w 0x102438c80ef129d 0x2ea44f086f10dd6 0x14c3f384eb005a 0x83c105804f0192) (w 0x7ec11e82430f3a 0x203c3d581cd03e6 0x202401e868f0002 0xadc00a85df0062)) (q (w 0x22ac177880d100e 0xbba027c0311012 0xa84074405383ee 0x27845b4805900aa) (w 0xadc00282111752 0x13ac02988070bbe 0x1a3c40787ab030a 0xc4404803d002a))) (q (q (w 0x16027880b101a 0xc4404863d0029 0xf6027880b101a 0x1f9c01e8933100d) (w 0x160188809000a 0x1b6c3588625132d 0xf627e85170063 0xf043ab877b0a41)) (q (w 0x166c0f5804f887a 0x2034000801b0b3a 0x207c00a857d0bae 0x12345ba4059800a) (w 0x1ccc37880bd0c16 0x206c3bd8db9063a 0x13c263851d07ca 0x166c0d781d7087a)))) (q (q (q (w 0x203c3d589170b3a 0x15f42eb868f0002 0x164002881f002a 0xf628b803d145e) (w 0xc2027c0010e19 0xecc0008819015e 0x542be85d70b36 0x17a018c005103e)) (q (w 0x4642b684350152 0x13cc3f38009030a 0xf400088190062 0x16740f5859b122e) (w 0x6c409857d0bae 0x2034002881f002a 0x26027881b09aa 0x201c0048cd91015))) (q (q (w 0x175c2ce81cd122e 0x5466788090afa 0xe4a004c005103e 0x15b42b484350a82) (w 0x61402d87e68063 0x166000881902f2 0x1f9c27580311035 0x223c3018059124e)) (q (w 0x201c0e681eb0012 0x245c2ce859b1012 0x15f42eb880f199e 0x13c00a801b1026) (w 0x2034002881f007a 0x261ae80011032 0x16c037816700c9 0x3ea018c4f3065a))))) (q (q (q (q (w 0x1a3c0188807170a 0x33440488190012 0x1eac000801b1026 0x1440f8015101a) (w 0x943ab856e8063 0x69c5d4802d0c3e 0x175c0ef8915056e 0x614275801b0afa)) (q (w 0x13e66f880a807b 0x117c35585431702 0x334404880f0ea6 0xc43f3803d100e) (w 0x203400a80091046 0x187430f87ab0002 0x25a202cc005103e 0x187c02c80250492))) (q (q (w 0x207c00a801b0002 0x1f9c0c284eb000a 0x13a012c80d0062 0x334404838f069a) (w 0x1f9c01e8807030a 0x207c00488230062 0x44068015000a 0x326c08d404f8f56)) (q (w 0x2e7420c83f30dde 0x13c0d982b30576 0x942ce81af03ae 0x1f9c2758185007a) (w 0x203c3d5801b0062 0x542be85d70002 0x244118005103e 0x1600080a1101a)))) (q (q (q (w 0x223a004c5ff072d 0x5635986b50c4a 0x1437380011032 0x2e82002c2010003) (w 0x961e485f3092a 0x12c2002c3430009 0xc41b403182f6 0x13e64c8000807b)) (q (w 0x21fa02cc5330001 0x24c43b405b83ca 0x171c02c86b480bb 0x17e19580be80b3) (w 0x1672031cc6b0001 0x20ea032c57f0c3a 0x2352034c5d70bbe 0x22ba035c88302ca))) (q (q (w 0x5ec2a788610006 0x11c1e4884903e6 0xd3417f40398072 0x54c0f1406d8252) (w 0x22bc21981e5174e 0x177c2f288dd0bd2 0x145c09b806c80df 0xc246aa84df0766)) (q (w 0x237421983e300b2 0x17942ef85e9115e 0x1bc434806d8d1a 0xc02c406f819e) (w 0x33c2f2886d00eb 0x1d4067408180de 0x624532407580de 0xc241d983c907c6)))))) (q (q (q (q (q (w 0x1d42f488610bbe 0xf8a03ac06f0102 0x114c128408181ea 0x175421983e11092) (w 0x2042ef80dd0bd2 0x17da042c0cf00ea 0x17a402c83090072 0x20404282dd0bbe)) (q (w 0x124c2a74039819e 0xc6429a86b68103 0x2161bf817d00d6 0x114c21d83d90439) (w 0x1ac062868d010a 0x21602c84d506fe 0x17c44e283cb1445 0x37411980850926))) (q (q (w 0x33c042c37f00d6 0x54c39580008127 0x126c04988550133 0x1d401c806b1166) (w 0x17a42ef85e500de 0xe606785d506fe 0x32a035c5290001 0xe444180010dce)) (q (w 0x1d63eb806f8bca 0x1e9424b854f01a1 0x2adc02c8629000e 0x24e0238a0701aa) (w 0x299428b813d1969 0x1c1d987a50002 0x24c311876310fe 0x21f402380d5140e)))) (q (q (q (w 0x24c19188428127 0xe42ea807510ee 0x1d603785df0bd2 0x2682019c0470065) (w 0x4a049c0470c52 0x92c1e7816b0442 0x16437383090c52 0x1bc03a80330126)) (q (w 0xe42ea85e90bbe 0xce10384708027 0x27ba01cc2210cc5 0x1be46a893b008a) (w 0x33c02289ef08c9 0x4037849b02ca 0x418586f880df 0x35540cb885303ce))) (q (q (w 0x1d616e80590c52 0x1d4049c099109d 0x10d421c85a280eb 0x90c02a80328133) (w 0x2342019cbcb00ce 0x26202ac56b0a8e 0xd4402a803303be 0x6142758ba9069e)) (q (w 0x1d405288d50f9e 0xadc04986bb0026 0x14427401386fa 0xe3c1a6886719be) (w 0x16640528185166e 0x19e1be8013106a 0x145c0b985510e05 0x54c42786b712ba))))) (q (q (q (q (w 0x19c46a86290d66 0x19e009883506fa 0x4c41a8053109d 0xaa4155834080a7) (w 0xecc06c40758bee 0xd0415583090136 0x143c03a81f1148a 0x145c224853d0862)) (q (w 0x484336866502e6 0x17ec0a980db024a 0x14c1a180590c52 0x4c41a86bb1122) (w 0x13ac02a4053855e 0x14c0528059030a 0x337c433405380ce 0x1560098835069a))) (q (q (w 0xb0431486f903cd 0xb74009883510a6 0x25d2033c0011822 0xc640d985f5022e) (w 0x246c157801102fa 0x61403388d5071e 0x1544ae81731822 0x11a4009883506fe)) (q (w 0x492008c00100a6 0x54c10f80a50686 0x22440008011109e 0x1b6c192401180b2) (w 0x33a008c011019e 0x1b6c06740138096 0x14e0b681328097 0x7fc0838ae1044d)))) (q (q (q (w 0x1560e68841104a 0x1b6c0d685b313ad 0x7e442a89931092 0x15600881cd00aa) (w 0xc0407582030205 0x128c33f8489005e 0xec1d984ab14ca 0x1840a6833700aa)) (q (w 0x741a383770332 0x1fac18284df008a 0x33d428b801101e6 0x8e200ec84114e2) (w 0xbe19c8a450db6 0xc14022800d003a 0x7600880f30fd6 0x222c19d8a4502e1))) (q (q (w 0x3400e86a306e6 0x6641bb802e803b 0x114006801d02aa 0x4407987eb060a) (w 0x16b433083f0803b 0xfc2017c58d149a 0x17342d586610cbe 0x2c2e9809d005e)) (q (w 0xce2005c58d001a 0x16340058c7f04e2 0x18a418586b31572 0xc1400e80cf02ca) (w 0x4407987eb008a 0xce409d865a8017 0x29406783770676 0x1dc01b8ab90b4a)))))))) (q (q (q (q (q (q (q (w 0x114005807b006a 0x32c2005c01101e6 0x3621886db035a 0x186409e85950761) (w 0x2dc006401d867e 0x294067809d0172 0x2ae2006c01101e6 0x27403c800d008a)) (q (w 0x9cc0488d54801b 0x96c27b8130805f 0x16942d581fd14b6 0x214428b8a650766) (w 0x11404b83950b1a 0x2c01787a304ea 0x4407987eb0ba6 0x4fc0a584a4805f))) (q (q (w 0x2cc006802f067e 0xc2c03e400d813a 0x2e5c13787a2805f 0x33c1bb80358672) (w 0x3cc047802f014a 0xddc06740378022 0x4ec017833b014a 0x3cc01b800d011a)) (q (w 0x2ae2006c00b0022 0x1e8c1398091181e 0x5440058339172e 0x3cc3f5800d0ba6) (w 0x18fc00e402f8022 0x4407980a5019e 0x304455c89290c4a 0x342e981510016)))) (q (q (q (w 0x44079802f0fd6 0xbc1ba8034805f 0x4407980a5019e 0x9c455c402f8016) (w 0x2ae201ac339193a 0x35542948629003a 0xc2c01a82a7055a 0x27444d826a806b)) (q (w 0x740b786510cae 0x16342e98929067e 0xce45cb858a803b 0x1acc18585b1003a) (w 0x2ae42528ae10b1a 0xd418585d302a2 0x1fac005800d005e 0x2e000801101e6))) (q (q (w 0x1c42006c30f019d 0x38414880d30836 0x4bc00686bb05be 0x29c401486810a0e) (w 0x1224148401d85a2 0x1274148402f874e 0xbc00e83a90686 0xa410a801d8ac6)) (q (w 0x3429f81530b6a 0x7a4436402f8086 0x260a01ac153174e 0xde0a98001008a) (w 0x2d442c083490039 0xdc01482d1005e 0x76005801114e2 0x743518153123d))))) (q (q (q (q (w 0x2c29f8011001a 0xa4402983f6803b 0xa61a18b9f14a6 0x61c127829b1689) (w 0x1c2c09983910712 0xb8416988970dde 0x1cc41b402f8686 0x1bbc38f81011676)) (q (w 0xbcc01781d503b6 0x12740b180f3037a 0x2b0c14340378686 0x2fb41ad81790536) (w 0x361c67882b703b6 0x64428b80731056 0x137c01b83a516a6 0x6f417986bb0002))) (q (q (w 0xde1a180f3001a 0x36dc039872f0f5d 0xee538803f0086 0x1a452c86e31351) (w 0xcc459d80731076 0x145c1a3815d19ce 0x5fc67885690716 0x58c24e803b006e)) (q (w 0x340de84df0686 0x2c00e801101e6 0x2e441b0886c806f 0x10dc2b5851708e2) (w 0x1dbc03f817f0ad2 0x1edc02286ef005e 0xb8452982d310ba 0x137c1a18163093a)))) (q (q (q (w 0x44005801d0002 0x1b1c3db401d806e 0xd2017c0410086 0xd0c24e81630052) (w 0x2272014c011005e 0x7a40148b530c26 0x2c0068037003a 0xd92005c01109be)) (q (w 0x2c02c400d884e 0x407980da803b 0xbe29c80008053 0x21f2012c9570049) (w 0x59400840358022 0xee31285f4806f 0x2201fc58d08a9 0x8c0d540098596))) (q (q (w 0x10e27080de8083 0x142022c6170ae1 0x47c06740518d56 0x15636f80ce80a7) (w 0x33a030c369019d 0xdb4067406786d6 0x1d61ba80ce80e7 0x33a03bc6d3019d)) (q (w 0x1aec2ae40798da2 0x1fe09e800080f7 0x2047c13f0001 0x66400040918a76) (w 0x25e0cf80008127 0x204cc18d0001 0xdc403d4001829a 0x16412a800a80f7)))))) (q (q (q (q (q (w 0x27e10480588137 0x61448d89d5071d 0x7c56f88248143 0x6c2a7857b09f6) (w 0x6dc258884100b2 0x212404d8855013e 0x18a00dc5250926 0x7e55c81ad0dce)) (q (w 0xd8204dc6e708a1 0x5c007875103d2 0x27e02c809b0032 0x27c4f780631a81) (w 0x7c05a86e7088a 0x1144243401f8dce 0x2bd200fc6e7003e 0x168c0e681df1406))) (q (q (w 0xee42f186b30c36 0xc9404d8d41090e 0x324c3738445003e 0x1b9c027401f8dce) (w 0x5200fc01f00c7 0x51c4e2409b8dce 0x5ac01c409f8a4a 0x92c314802308ce)) (q (w 0x26c00f403980b2 0x103423e8070803f 0x21c04584f9080e 0x1b9c687800315b6) (w 0x26c00f80c100b2 0x7b41d683ab0846 0x1144007401f885e 0x7e373801f1926)))) (q (q (q (w 0x1b9c64984510031 0x324c228801680e3 0x18c038801f0dce 0x18b423b8668803f) (w 0x29c08b822e80c7 0x5c00c81ed009a 0x142c312800f040a 0x27403186b50d66)) (q (w 0x1cc0338061058a 0x3e009807700f2 0x5e373801f00a6 0x27200cc057156d) (w 0x4202bc07300ce 0x1ada008c17301e6 0xdfc0be8061805e 0xdc2798515006e))) (q (q (w 0xc042886c80c7 0xca033c0c111ba 0x10dc15b8ba906a2 0x1f6c01b80c50ad6) (w 0x1a406184eb030a 0x18c0b9805900ce 0xbc01840339076 0xce01988dc8063)) (q (w 0xbac24982350665 0x1adc30d817d03be 0xdfc41b85e5005e 0x19e0318033006e) (w 0xecc22e857f0b41 0xbbc25a877d039a 0x5f427e84930a42 0x10dc28b86b70c36))))) (q (q (q (q (w 0x19c2a384d717ae 0x1a341bf84eb030a 0x18c0b980370936 0xbba019c0590066) (w 0x193404a406783ea 0xbc69086b50d6e 0xd5c0bd82ef048e 0xdc175810500ce)) (q (w 0x21b400188dc80cf 0x1efc177406980b2 0xd1c1a6833b00fe 0xbac19681730142) (w 0x164034857d0bae 0xcc66f803300ce 0x48c249817c8067 0xdc017837f0d6e))) (q (q (w 0x1ec19d40338066 0x1adc0be808f1452 0x135c00185171082 0xa40c2837f10a2) (w 0xdc019806302e6 0x54c00a406380b2 0x6c0be4015806e 0xdfc031801500c2)) (q (w 0x1ad200ac033006e 0x1da00dc02f0096 0x14dc05640338026 0x18e31280ba806f) (w 0x19e0378b1d1105 0x1f6c015805f1001 0x220c3738017113a 0x32e441d402b80de)))) (q (q (q (w 0x20c033886d0056 0x27ba015c06f1106 0x21540a986b3009e 0x1ffc359402b8056) (w 0x2a027cb090d6a 0xca02fc0590036 0x4c114403380a6 0x26cc24380530182)) (q (w 0x1ac30d86251326 0x1ad422886b30a2e 0x6c2f280350096 0x77c02782b700b2) (w 0x1ac57a401b8056 0x1acc35a84510c4a 0x2dea00dc01b0096 0x26404e404f877a))) (q (q (w 0x3dc51740678126 0x1fb4014884080d3 0x13cc28a85e68053 0x6c4ae805e80df) (w 0x12c0f484d880bf 0x5dc03a809c80e3 0x4c019800900f2 0xd8443b807100a6)) (q (w 0x16402581e90f76 0xac02f88430036 0x178c04f4009806a 0x18944e2806f10ee) (w 0x7a402586b1167e 0x2401788430056 0x2600d895d00be 0x1acc03586250031))))))) (q (q (q (q (q (q (w 0x6602586b508a2 0x2f2c4d940098012 0x7a402a84d88037 0x1acc03581ac8067) (w 0xcc02a805f8d6a 0x15a019c0090056 0xb241cf8399012e 0x1ad40358af50652)) (q (w 0x154359862508a2 0x154359861b122e 0xce01980090056 0x14c0048055001d) (w 0x54c23540098066 0xac0f4802b1366 0x54c07b86b4801f 0x7c004801500c6))) (q (q (w 0x17a007c00f0012 0x2400a88430dce 0x146c30f804e8067 0x3e0078032809f) (w 0x1b842b3820b0bb5 0x112019c6ab0dca 0xdc0ec85470c6e 0x21fa019c0330a6e)) (q (w 0x22ec0c780378006 0x2400a800f0382 0x7bc0078c25008b 0x28bc00d4045808a) (w 0xdc004401b8056 0x73466c81a0806f 0x145c64b803280ab 0x337c414802d0d6e)))) (q (q (q (w 0x187c30e808915aa 0x15f42eb89b30c36 0x13ac004868d0056 0x3c02a87bb10e6) (w 0x124034859c8067 0x2dc426d40498af6 0x2974028802701f2 0x124344848310fe)) (q (w 0xb403288770182 0x20a42f2804f0086 0xac01980dd19be 0x1eec43984eb0d1a) (w 0x11401b818f00aa 0x9e0078009002a 0x6c02480811239 0xbc66f88290bca))) (q (q (w 0x63c02a8027006a 0x54015800f006e 0x136401540158012 0x3c00a86e71796) (w 0x16400a8009003e 0xf8424a84b88013 0x8c009804d0d12 0x3e0048053008e)) (q (w 0x2200ac4210011 0x18a4004401b8792 0x9e2c68008803f 0x22015c62f0011) (w 0x7cc004402d8bf2 0xce0fd8008805f 0x2201bc6270011 0xc240044043974e))))) (q (q (q (q (w 0x1260d18008808b 0x22027cd110011 0x1c00440518866 0x8e0118008800f) (w 0x2202ac2230011 0x17dc0044047808e 0x17e14a800880af 0x22031c8530011)) (q (w 0xfc00440658ec6 0x1060208008807f 0x22034c5af0011 0x1f5c004406f9aaa) (w 0x1ce095800880e3 0x22012c0250011 0x3400440759956 0x1de2058008801b))) (q (q (w 0x294a004c0390011 0x73424d8851000a 0xa40c740058006 0xc2002c057000a) (w 0x144019802f09f6 0x1602c8057000a 0xa6028804b0011 0x17c01f89c502e9)) (q (w 0x6e00d80c100aa 0x1a2002c0050051 0x2112014c04102ea 0x18401580370102) (w 0x14015c0dd008e 0x8c0068028800b 0x13c2164029808e 0xbe249891900e6)))) (q (q (q (w 0x134002802507c1 0x13cc1f04031808e 0x1340188029005e 0x1402380130046) (w 0x54c004401380a6 0xa601e88268013 0x86400280250011 0x9400d8008804b)) (q (w 0x94c10b40098432 0x1adc29283190076 0x11c00f8023001a 0x24002895d002a) (w 0x4c002c059002e 0x160158005001e 0x210c004c1530085 0x2e00280170016))) (q (q (w 0x19aa006c0470091 0x19fc17f82430042 0x1af403682b70192 0x128c2558a97069a) (w 0x2f5c43f80290f42 0x1c0e680330a2e 0x8c02b806f0766 0x3426f8045003e)) (q (w 0x5c01a80030016 0x21a2003c68d000a 0xecc35b851714ca 0xd40038045003e) (w 0x10a003c005002e 0x1e02c80070096 0x26004801d1085 0x1ba005c005002e)))))) (q (q (q (w 0x1dc24180451472 0x2c58e803509be 0x1602c8005000e 0x1ba003c01f00c1) (w 0x16a005c07101ee 0xb403283b314ca 0x12006c071006a 0x3402e805b065e)) (q (w 0xd4005806f0a2e 0x16403880070022 0x22002c0710032 0x21fa003c00700e2) (w 0x1c418c400980e2 0x360388cd28017 0x12007c0670009 0xc00440059176))) (q (q (w 0x1acc0258005031e 0xe02c801f000e 0x34000808d00f9 0x1fc19d8c7f001e) (w 0x1403a806303ce 0x12c048800b004e 0x1c35b806b0d66 0x3003e)) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h14 h22 h28 h56 h58 h60 h62 h64 h74 h89 h93 h94 h107 h120 h122 h126 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u86 := (R u22 Z1076 22)
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u125 := (R u126 (R u121 (R u93 Z3138 93) 121) 126)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2481176 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3954,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z913 u86 86),Z1848,(R Z2697 u124 124)⟩,⟨⟨(R u7 Z306 7),Z4072,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u22 Z1091 22),Z2059,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨Z514,(R (R Z1364 u28 28) u155 155),(R u37 Z2281 37),Z3352⟩,⟨Z775,Z1608,(R u57 Z2497 57),Z3752⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3975 u14 14),(R u1 Z37 1),(R u1 Z37 1)⟩,Z945,(R u101 Z1889 101),(R (R Z2774 u56 56) u62 62)⟩,⟨⟨(R u7 Z336 7),Z4093,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u7 Z1149 7),Z2135,(R u121 Z3036 121)⟩,⟨Z581,Z1423,(R (R Z2354 u14 14) u62 62),Z3425⟩,⟨Z799,Z1659,(R (R Z2566 u58 58) u178 178),Z3867⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4017,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R Z995 u28 28) u148 148),(R u37 Z1913 37),(R u120 Z2837 120)⟩,⟨⟨(R u71 Z368 71),Z4118,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1213,(R Z2193 u171 171),Z3227⟩,⟨(R u93 Z637 93),(R (R u93 (R Z1499 u89 89) 93) u125 125),Z2383,Z3560⟩,⟨(R u65 Z840 65),Z1734,(R Z2616 u179 179),Z3913⟩⟩,⟨⟨⟨Z178,Z4038,Z178,Z178⟩,Z1019,(R u101 (R u71 Z1988 71) 101),(R u120 Z2903 120)⟩,⟨⟨Z450,(R Z4146 u107 107),Z450,Z450⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2236,(R u120 Z3298 120)⟩,⟨(R u7 Z725 7),(R u93 Z1582 93),Z2435,Z3651⟩,⟨Z878,(R Z1813 u107 107),Z2657,Z3930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3962 u14 14),(R u65 Z19 65),(R u65 Z19 65)⟩,Z919,Z1866,(R u37 Z2712 37)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4079,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R (R u22 Z1098 22) u150 150),(R u57 Z2074 57),(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u125 125)⟩,⟨Z522,Z1374,(R Z2299 u173 173),Z3373⟩,⟨(R Z779 u14 14),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2511,Z3767⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3984,(R u1 Z41 1),(R u1 Z41 1)⟩,Z952,(R u101 Z1895 101),(R u126 (R u120 Z2790 120) 126)⟩,⟨⟨(R u7 Z341 7),Z4103,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u71 Z1171 71),(R (R Z2142 u58 58) u170 170),(R u57 Z3116 57)⟩,⟨(R Z594 u74 74),Z1431,(R u126 Z2365 126),Z3449⟩,⟨Z803,(R u37 (R u1 Z1678 1) 37),Z2586,Z3896⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4022,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z999,(R u101 Z1933 101),Z2847⟩,⟨⟨Z387,Z4122,Z387,Z387⟩,(R u120 Z1226 120),Z2223,(R (R Z3234 u64 64) u191 191)⟩,⟨Z682,Z1558,Z2389,Z3608⟩,⟨(R u65 Z856 65),Z1752,Z2641,Z3918⟩⟩,⟨⟨⟨Z184,(R Z4042 u107 107),Z184,Z184⟩,Z1023,Z2011,(R u120 Z2909 120)⟩,⟨⟨Z460,Z4153,Z460,Z460⟩,(R (R (R Z1336 u89 89) u94 94) u122 122),Z2241,(R u126 Z3306 126)⟩,⟨(R u71 Z739 71),Z1586,(R (R Z2458 u64 64) u176 176),Z3666⟩,⟨(R u22 Z882 22),Z1822,(R u60 Z2667 60),Z3940⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3967 u14 14),(R u65 Z25 65),(R u65 Z25 65)⟩,Z926,(R u37 Z1873 37),(R u101 Z2729 101)⟩,⟨⟨(R u71 Z322 71),Z4085,(R u71 Z322 71),(R u71 Z322 71)⟩,(R (R u22 Z1102 22) u150 150),Z2086,(R u60 (R u57 Z3002 57) 60)⟩,⟨Z546,Z1387,(R u101 Z2317 101),Z3385⟩,⟨Z788,(R (R (R Z1632 u28 28) u64 64) u160 160),(R u121 Z2525 121),Z3816⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3988,(R u1 Z45 1),(R u1 Z45 1)⟩,Z966,(R u101 Z1901 101),Z2806⟩,⟨⟨(R Z360 u136 136),Z4107,(R Z360 u136 136),(R Z360 u136 136)⟩,(R u22 Z1183 22),(R (R Z2166 u74 74) u122 122),(R u126 (R (R Z3205 u122 122) u125 125) 126)⟩,⟨(R Z598 u74 74),(R Z1442 u124 124),Z2370,Z3500⟩,⟨Z811,(R u101 (R u65 Z1704 65) 101),(R Z2592 u122 122),Z3900⟩⟩,⟨⟨⟨Z155,(R Z4026 u107 107),Z155,Z155⟩,Z1004,(R u101 Z1939 101),(R u120 Z2890 120)⟩,⟨⟨(R u1 Z401 1),(R Z4132 u107 107),(R u1 Z401 1),(R u1 Z401 1)⟩,(R u57 Z1239 57),Z2227,(R Z3258 u125 125)⟩,⟨(R Z702 u94 94),Z1563,Z2404,Z3613⟩,⟨Z866,Z1758,Z2645,Z3922⟩⟩,⟨⟨⟨Z188,Z4049,Z188,Z188⟩,(R u93 Z1064 93),(R Z2034 u56 56),(R u57 Z2920 57)⟩,⟨Z493,(R (R (R Z1340 u74 74) u94 94) u122 122),Z2262,Z3321⟩,⟨(R u71 Z746 71),(R u93 Z1591 93),Z2480,Z3691⟩,⟨Z894,Z1837,Z2677,Z3946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3971 u14 14),(R u65 Z33 65),(R u65 Z33 65)⟩,Z940,(R u37 Z1880 37),(R Z2748 u125 125)⟩,⟨⟨(R u71 Z331 71),Z4089,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u7 Z1139 7),(R Z2112 u107 107),(R u57 Z3012 57)⟩,⟨(R (R Z571 u28 28) u140 140),(R Z1391 u89 89),Z2330,Z3412⟩,⟨Z795,(R Z1654 u94 94),Z2541,Z3824⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3992,(R u65 Z71 65),(R u65 Z71 65)⟩,Z982,(R u37 Z1908 37),(R Z2829 u56 56)⟩,⟨⟨(R u71 Z364 71),Z4114,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u22 Z1194 22),Z2181,(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩,⟨Z626,(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R u126 Z2374 126),Z3506⟩,⟨(R u1 Z825 1),Z1726,Z2606,Z3906⟩⟩,⟨⟨⟨Z161,Z4033,Z161,Z161⟩,Z1008,(R u37 (R u7 Z1962 7) 37),(R u120 Z2896 120)⟩,⟨⟨(R u65 Z431 65),Z4139,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u57 Z1251 57),(R u60 Z2231 60),(R Z3263 u125 125)⟩,⟨(R u7 Z713 7),(R Z1577 u29 29),Z2418,Z3644⟩,⟨Z873,Z1765,Z2650,Z3926⟩⟩,⟨⟨⟨Z288,Z4068,Z288,Z288⟩,(R u22 Z1078 22),(R u120 Z2054 120),(R u57 Z2925 57)⟩,⟨Z500,Z1355,(R (R Z2272 u107 107) u124 124),Z3325⟩,⟨Z758,Z1597,Z2487,Z3743⟩,⟨Z906,(R Z1843 u164 164),(R u120 Z2685 120),Z3950⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3955,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z915 u86 86),Z1855,Z2700⟩,⟨⟨(R u7 Z314 7),Z4073,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u22 Z1093 22),Z2064,(R u121 Z2936 121)⟩,⟨Z515,(R (R Z1365 u28 28) u155 155),(R u37 Z2284 37),Z3353⟩,⟨Z776,Z1609,(R u57 Z2499 57),Z3754⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3979 u14 14),(R u1 Z38 1),(R u1 Z38 1)⟩,Z947,(R u101 Z1890 101),(R u120 Z2780 120)⟩,⟨⟨(R u7 Z338 7),Z4094,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u71 Z1158 71),(R (R Z2138 u58 58) u170 170),(R u121 Z3038 121)⟩,⟨Z591,Z1425,(R u126 Z2358 126),Z3427⟩,⟨Z800,(R u37 (R u1 Z1666 1) 37),(R (R Z2567 u58 58) u178 178),Z3868⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4019,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R Z996 u28 28) u148 148),(R u37 Z1914 37),(R u120 Z2839 120)⟩,⟨⟨(R u71 Z369 71),Z4119,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u120 Z1215 120),(R Z2194 u171 171),Z3231⟩,⟨Z638,(R u22 Z1511 22),Z2385,Z3599⟩,⟨(R u65 Z843 65),Z1735,(R Z2618 u179 179),Z3914⟩⟩,⟨⟨⟨Z181,Z4039,Z181,Z181⟩,Z1020,(R u101 (R u71 Z1997 71) 101),(R u120 Z2906 120)⟩,⟨⟨Z454,Z4147,Z454,Z454⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u60 Z2237 60),(R u120 Z3299 120)⟩,⟨(R Z728 u143 143),(R u93 Z1583 93),Z2437,Z3661⟩,⟨Z879,(R Z1817 u107 107),(R u60 Z2661 60),Z3937⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3963 u14 14),(R u65 Z21 65),(R u65 Z21 65)⟩,Z921,Z1867,(R u37 Z2714 37)⟩,⟨⟨(R u71 Z319 71),Z4080,(R u71 Z319 71),(R u71 Z319 71)⟩,(R (R u22 Z1099 22) u150 150),(R u57 Z2076 57),Z2999⟩,⟨Z525,Z1377,(R u101 Z2304 101),Z3375⟩,⟨(R Z780 u14 14),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u121 Z2516 121),Z3795⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3985,(R u1 Z42 1),(R u1 Z42 1)⟩,Z958,(R u101 Z1896 101),(R u120 Z2791 120)⟩,⟨⟨(R u7 Z342 7),Z4104,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u71 Z1172 71),(R (R Z2143 u58 58) u170 170),(R u57 Z3117 57)⟩,⟨(R Z595 u74 74),Z1432,(R u126 Z2367 126),Z3469⟩,⟨Z804,(R u101 (R u65 Z1692 65) 101),(R Z2588 u122 122),(R Z3897 u14 14)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4023,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1000,(R u101 Z1936 101),Z2858⟩,⟨⟨(R u1 Z389 1),Z4123,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u120 Z1227 120),Z2224,(R (R Z3235 u64 64) u191 191)⟩,⟨Z687,Z1559,Z2392,Z3609⟩,⟨(R Z859 u89 89),Z1753,Z2642,Z3919⟩⟩,⟨⟨⟨Z185,Z4043,Z185,Z185⟩,(R u22 Z1030 22),Z2022,(R u120 Z2910 120)⟩,⟨⟨(R Z461 u14 14),Z4157,(R Z461 u14 14),(R Z461 u14 14)⟩,(R (R (R (R Z1337 u74 74) u89 89) u94 94) u122 122),(R u60 Z2242 60),Z3317⟩,⟨(R u71 Z740 71),Z1588,(R (R Z2460 u64 64) u176 176),Z3670⟩,⟨(R u22 Z883 22),Z1825,(R Z2670 u56 56),Z3942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3968 u14 14),(R u65 Z26 65),(R u65 Z26 65)⟩,Z932,(R u37 Z1875 37),(R u101 Z2736 101)⟩,⟨⟨(R u71 Z327 71),Z4086,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1129,(R u121 Z2096 121),(R u60 (R u57 Z3003 57) 60)⟩,⟨Z557,(R Z1388 u89 89),(R u101 Z2320 101),Z3386⟩,⟨Z790,Z1637,(R u121 Z2529 121),Z3820⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3989,(R u65 Z64 65),(R u65 Z64 65)⟩,Z970,(R u101 (R Z1904 u69 69) 101),Z2817⟩,⟨⟨(R u71 Z361 71),Z4108,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u22 Z1184 22),(R (R Z2167 u74 74) u122 122),(R u126 (R (R (R Z3206 u94 94) u122 122) u125 125) 126)⟩,⟨Z599,(R Z1445 u124 124),(R u126 Z2371 126),Z3501⟩,⟨(R u1 Z814 1),Z1712,(R Z2593 u122 122),Z3903⟩⟩,⟨⟨⟨Z157,Z4027,Z157,Z157⟩,Z1005,(R u101 Z1940 101),(R u120 Z2892 120)⟩,⟨⟨(R u1 Z402 1),Z4133,(R u1 Z402 1),(R u1 Z402 1)⟩,(R u57 Z1244 57),Z2228,(R Z3259 u125 125)⟩,⟨(R (R Z703 u74 74) u94 94),Z1571,Z2406,Z3632⟩,⟨Z868,Z1760,Z2646,(R Z3923 u107 107)⟩⟩,⟨⟨⟨Z247,Z4065,Z247,Z247⟩,(R u93 Z1067 93),Z2048,(R u57 Z2922 57)⟩,⟨Z494,Z1341,Z2264,Z3322⟩,⟨(R u71 Z748 71),(R u93 Z1592 93),Z2482,Z3696⟩,⟨Z899,(R Z1839 u164 164),(R u120 Z2679 120),Z3947⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z3972 u14 14) u107 107),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z942,(R u37 Z1883 37),Z2753⟩,⟨⟨(R u71 Z332 71),Z4090,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u7 Z1143 7),Z2117,(R u57 Z3013 57)⟩,⟨(R (R Z572 u28 28) u140 140),(R Z1393 u89 89),Z2340,Z3413⟩,⟨Z796,(R Z1655 u94 94),(R (R Z2562 u58 58) u178 178),Z3825⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3993,(R Z87 u74 74),(R Z87 u74 74)⟩,(R (R Z991 u28 28) u148 148),(R u37 Z1909 37),(R Z2830 u56 56)⟩,⟨⟨(R u71 Z365 71),Z4115,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u22 Z1196 22),Z2185,Z3211⟩,⟨(R u93 Z628 93),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R u126 Z2375 126),Z3519⟩,⟨(R u1 Z828 1),Z1728,Z2610,Z3909⟩⟩,⟨⟨⟨Z162,Z4035,Z162,Z162⟩,Z1011,(R u37 (R u7 Z1971 7) 37),(R u120 Z2899 120)⟩,⟨⟨(R (R Z436 u74 74) u89 89),(R Z4140 u107 107),(R (R Z436 u74 74) u89 89),(R (R Z436 u74 74) u89 89)⟩,(R Z1256 u29 29),(R u60 Z2233 60),(R u126 (R u120 Z3292 120) 126)⟩,⟨(R u7 Z714 7),(R Z1579 u29 29),(R Z2430 u107 107),Z3645⟩,⟨(R u22 Z875 22),Z1773,Z2651,Z3927⟩⟩,⟨⟨⟨Z291,Z4069,Z291,Z291⟩,(R u22 Z1081 22),Z2055,(R u57 Z2926 57)⟩,⟨Z503,Z1358,(R (R Z2274 u107 107) u124 124),Z3327⟩,⟨Z764,Z1598,Z2488,Z3745⟩,⟨Z910,(R Z1844 u164 164),(R u120 Z2686 120),Z3951⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3959,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z916 u86 86),Z1858,(R u37 Z2703 37)⟩,⟨⟨(R u7 Z315 7),Z4074,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u22 Z1094 22),(R u57 Z2067 57),(R u121 Z2937 121)⟩,⟨Z519,(R (R Z1366 u28 28) u155 155),(R u37 Z2287 37),Z3359⟩,⟨Z777,Z1614,(R u57 Z2503 57),Z3756⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3981,(R u1 Z39 1),(R u1 Z39 1)⟩,Z948,(R u101 Z1891 101),(R u126 (R u120 Z2781 120) 126)⟩,⟨⟨(R u7 Z339 7),Z4101,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u71 Z1167 71),(R (R Z2140 u58 58) u170 170),(R u121 Z3040 121)⟩,⟨Z592,Z1426,(R u126 Z2361 126),Z3430⟩,⟨Z801,(R u37 (R u1 Z1672 1) 37),Z2579,Z3870⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4020,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z997,(R u37 Z1915 37),(R u120 Z2841 120)⟩,⟨⟨(R u71 Z370 71),Z4120,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u120 Z1217 120),(R Z2195 u171 171),(R (R Z3232 u64 64) u191 191)⟩,⟨(R u93 Z644 93),(R (R (R Z1523 u14 14) u29 29) u62 62),Z2386,Z3602⟩,⟨(R u65 Z847 65),Z1749,(R Z2619 u179 179),Z3915⟩⟩,⟨⟨⟨Z182,Z4040,Z182,Z182⟩,Z1021,(R u101 (R u71 Z1999 71) 101),(R u120 Z2907 120)⟩,⟨⟨Z455,Z4148,Z455,Z455⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u60 Z2239 60),(R u126 (R u120 Z3304 120) 126)⟩,⟨(R u71 Z733 71),Z1584,Z2439,Z3663⟩,⟨Z880,Z1818,(R u60 Z2662 60),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3965 u14 14),(R u65 Z22 65),(R u65 Z22 65)⟩,Z922,Z1868,(R u37 Z2716 37)⟩,⟨⟨(R u71 Z320 71),Z4082,(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R u22 Z1100 22) u150 150),(R u57 Z2080 57),(R u60 (R u57 Z3000 57) 60)⟩,⟨Z531,Z1384,(R u101 Z2307 101),Z3382⟩,⟨Z785,(R (R Z1630 u64 64) u160 160),(R u121 Z2519 121),Z3810⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3986,(R u1 Z43 1),(R u1 Z43 1)⟩,Z961,(R u101 Z1898 101),(R u126 (R u120 Z2793 120) 126)⟩,⟨⟨(R u7 Z343 7),Z4105,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u71 Z1175 71),Z2148,(R (R Z3129 u29 29) u62 62)⟩,⟨(R Z596 u74 74),Z1434,Z2368,Z3470⟩,⟨Z808,(R u101 (R u65 Z1698 65) 101),(R Z2589 u122 122),(R Z3898 u14 14)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4024,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1001,(R u101 Z1937 101),(R u120 Z2887 120)⟩,⟨⟨(R u1 Z395 1),Z4130,(R u1 Z395 1),(R u1 Z395 1)⟩,(R u120 Z1228 120),Z2225,(R (R Z3236 u64 64) u191 191)⟩,⟨(R (R Z699 u74 74) u94 94),Z1560,Z2394,Z3610⟩,⟨Z864,Z1754,Z2643,Z3920⟩⟩,⟨⟨⟨Z186,Z4044,Z186,Z186⟩,(R (R Z1049 u5 5) u29 29),Z2026,(R u120 Z2911 120)⟩,⟨⟨(R Z462 u14 14),Z4161,(R Z462 u14 14),(R Z462 u14 14)⟩,(R (R (R Z1338 u74 74) u89 89) u122 122),(R u60 Z2243 60),Z3318⟩,⟨(R u71 Z742 71),Z1589,(R (R Z2461 u64 64) u176 176),Z3689⟩,⟨Z884,Z1830,(R u120 Z2674 120),Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3969 u14 14),(R u65 Z31 65),(R u65 Z31 65)⟩,Z935,(R u37 Z1876 37),(R u101 Z2742 101)⟩,⟨⟨(R u71 Z328 71),(R Z4087 u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,(R u7 Z1135 7),(R u121 Z2100 121),(R u57 Z3010 57)⟩,⟨(R (R Z569 u28 28) u140 140),(R Z1389 u89 89),(R Z2325 u125 125),Z3388⟩,⟨Z791,Z1639,(R u121 Z2532 121),Z3821⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3990,(R u65 Z67 65),(R u65 Z67 65)⟩,Z971,(R u37 Z1906 37),Z2821⟩,⟨⟨(R u71 Z362 71),Z4109,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1187,(R (R Z2168 u74 74) u122 122),(R u126 (R (R (R Z3207 u94 94) u122 122) u125 125) 126)⟩,⟨(R (R (R Z623 u5 5) u14 14) u29 29),(R Z1446 u124 124),(R u126 Z2372 126),Z3503⟩,⟨(R u1 Z821 1),Z1723,Z2594,Z3904⟩⟩,⟨⟨⟨Z158,Z4028,Z158,Z158⟩,Z1006,(R u101 Z1941 101),(R u120 Z2893 120)⟩,⟨⟨(R Z410 u137 137),Z4134,(R Z410 u137 137),(R Z410 u137 137)⟩,(R u57 Z1245 57),(R u60 Z2229 60),(R Z3260 u125 125)⟩,⟨(R (R Z704 u74 74) u94 94),Z1572,Z2408,Z3633⟩,⟨(R u22 Z869 22),Z1761,Z2647,(R Z3924 u107 107)⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u14 14),Z4066,(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,(R (R Z1072 u69 69) u86 86),(R u120 Z2049 120),(R u57 Z2923 57)⟩,⟨Z496,Z1352,Z2267,Z3323⟩,⟨(R u71 Z749 71),(R u93 Z1594 93),Z2485,Z3704⟩,⟨Z904,(R Z1840 u164 164),(R u120 Z2680 120),Z3948⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3973 u14 14),Z35,Z35⟩,Z943,(R u37 Z1885 37),(R u22 Z2760 22)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4091,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u7 Z1146 7),Z2124,(R u57 Z3014 57)⟩,⟨Z577,Z1421,(R Z2351 u14 14),Z3417⟩,⟨Z797,(R Z1656 u94 94),(R (R Z2563 u58 58) u178 178),Z3854⟩⟩,⟨⟨⟨Z88,Z3994,Z88,Z88⟩,(R (R Z992 u28 28) u148 148),(R u37 Z1910 37),(R u120 Z2833 120)⟩,⟨⟨(R u71 Z366 71),(R Z4116 u107 107),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1199,Z2188,Z3225⟩,⟨(R u93 Z631 93),(R (R (R u93 Z1497 93) u94 94) u125 125),Z2377,Z3524⟩,⟨(R u1 Z830 1),Z1729,Z2613,Z3910⟩⟩,⟨⟨⟨Z163,Z4036,Z163,Z163⟩,Z1017,(R u37 (R u7 Z1973 7) 37),(R u120 Z2900 120)⟩,⟨⟨Z443,(R Z4141 u107 107),Z443,Z443⟩,Z1288,Z2234,(R u126 Z3293 126)⟩,⟨(R u7 Z722 7),(R u93 Z1580 93),(R Z2433 u107 107),Z3647⟩,⟨(R u22 Z876 22),Z1787,(R u60 Z2655 60),Z3928⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u86 86),Z4070,(R (R Z296 u69 69) u86 86),(R (R Z296 u69 69) u86 86)⟩,(R u22 Z1087 22),(R u120 Z2056 120),(R u57 Z2927 57)⟩,⟨Z509,(R (R Z1362 u28 28) u155 155),Z2276,Z3328⟩,⟨Z765,Z1604,(R u57 Z2490 57),Z3746⟩,⟨(R Z911 u86 86),Z1845,Z2689,(R Z3952 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3960 u14 14),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z917,Z1865,(R u37 Z2710 37)⟩,⟨⟨(R u7 Z316 7),Z4078,(R u7 Z316 7),(R u7 Z316 7)⟩,(R (R u22 Z1097 22) u150 150),(R u57 Z2070 57),(R u121 Z2942 121)⟩,⟨Z520,Z1373,(R u37 Z2290 37),Z3372⟩,⟨Z778,Z1620,(R u57 Z2506 57),Z3757⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3982,(R u1 Z40 1),(R u1 Z40 1)⟩,Z950,(R u101 Z1892 101),(R u126 Z2784 126)⟩,⟨⟨(R u7 Z340 7),Z4102,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u71 Z1169 71),(R (R Z2141 u58 58) u170 170),(R (R Z3050 u107 107) u124 124)⟩,⟨(R Z593 u74 74),Z1428,Z2362,Z3443⟩,⟨Z802,(R u37 (R u1 Z1677 1) 37),Z2583,Z3895⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4021,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z998,(R u101 Z1932 101),Z2843⟩,⟨⟨Z386,Z4121,Z386,Z386⟩,Z1225,(R Z2196 u171 171),(R (R Z3233 u64 64) u191 191)⟩,⟨(R Z647 u69 69),Z1553,Z2388,Z3604⟩,⟨(R u65 Z849 65),Z1750,(R Z2620 u179 179),Z3916⟩⟩,⟨⟨⟨Z183,Z4041,Z183,Z183⟩,Z1022,(R u101 (R u71 Z2000 71) 101),(R u120 Z2908 120)⟩,⟨⟨Z456,Z4152,Z456,Z456⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u60 Z2240 60),(R u126 (R u120 Z3305 120) 126)⟩,⟨(R u71 Z736 71),Z1585,(R (R Z2456 u64 64) u176 176),Z3665⟩,⟨(R u22 Z881 22),Z1819,Z2663,(R Z3939 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3966 u14 14),(R u65 Z23 65),(R u65 Z23 65)⟩,Z924,Z1869,(R Z2722 u181 181)⟩,⟨⟨(R u71 Z321 71),Z4083,(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R u22 Z1101 22) u150 150),(R u57 Z2083 57),(R u60 (R u57 Z3001 57) 60)⟩,⟨(R Z541 u107 107),Z1386,(R u101 Z2311 101),Z3384⟩,⟨Z787,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u121 Z2523 121),Z3811⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3987,(R u1 Z44 1),(R u1 Z44 1)⟩,Z964,(R u101 Z1899 101),(R u126 Z2796 126)⟩,⟨⟨(R u7 Z344 7),(R Z4106 u107 107),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1182,(R Z2164 u122 122),(R u126 Z3198 126)⟩,⟨Z597,Z1437,(R u126 Z2369 126),Z3471⟩,⟨Z809,(R u101 (R u65 Z1703 65) 101),(R Z2591 u122 122),Z3899⟩⟩,⟨⟨⟨Z141,Z4025,Z141,Z141⟩,Z1002,(R u101 Z1938 101),(R u120 Z2889 120)⟩,⟨⟨(R u1 Z396 1),Z4131,(R u1 Z396 1),(R u1 Z396 1)⟩,(R Z1229 u86 86),(R u60 Z2226 60),Z3246⟩,⟨(R (R Z701 u74 74) u94 94),Z1562,Z2401,Z3612⟩,⟨(R u22 Z865 22),Z1755,Z2644,Z3921⟩⟩,⟨⟨⟨Z187,Z4045,Z187,Z187⟩,(R u93 Z1060 93),Z2029,(R u57 Z2919 57)⟩,⟨(R Z465 u14 14),(R (R (R (R Z1339 u74 74) u89 89) u94 94) u122 122),Z2260,Z3319⟩,⟨(R u71 Z745 71),(R u93 Z1590 93),Z2465,Z3690⟩,⟨Z892,Z1831,Z2676,Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3970 u14 14),(R u65 Z32 65),(R u65 Z32 65)⟩,Z938,(R u37 Z1879 37),(R u101 Z2745 101)⟩,⟨⟨(R u71 Z330 71),(R Z4088 u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,(R u7 Z1137 7),(R u121 Z2109 121),(R u57 Z3011 57)⟩,⟨(R (R Z570 u28 28) u140 140),(R Z1390 u89 89),Z2329,Z3390⟩,⟨Z794,Z1651,Z2537,Z3823⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3991 u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,Z977,(R u37 Z1907 37),Z2824⟩,⟨⟨(R u71 Z363 71),Z4113,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u22 Z1193 22),(R (R Z2169 u74 74) u122 122),(R u126 (R (R (R Z3209 u94 94) u122 122) u125 125) 126)⟩,⟨(R (R (R Z624 u5 5) u14 14) u29 29),(R u93 Z1487 93),Z2373,Z3505⟩,⟨(R u1 Z823 1),Z1724,Z2604,Z3905⟩⟩,⟨⟨⟨Z160,Z4029,Z160,Z160⟩,Z1007,Z1958,(R u120 Z2894 120)⟩,⟨⟨(R u65 Z424 65),Z4135,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u57 Z1250 57),Z2230,(R Z3261 u125 125)⟩,⟨(R u7 Z710 7),(R Z1574 u29 29),Z2411,Z3635⟩,⟨(R u22 Z871 22),Z1763,(R u60 Z2649 60),Z3925⟩⟩,⟨⟨⟨Z284,Z4067,Z284,Z284⟩,(R u22 Z1077 22),(R u120 Z2053 120),(R u57 Z2924 57)⟩,⟨Z499,Z1353,(R (R Z2270 u107 107) u124 124),Z3324⟩,⟨(R u71 Z751 71),(R u93 Z1595 93),Z2486,Z3742⟩,⟨Z905,(R Z1842 u164 164),Z2683,Z3949⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z3974 u14 14),(R u1 Z36 1),(R u1 Z36 1)⟩,Z944,(R u37 (R Z1888 u5 5) 37),(R u22 Z2772 22)⟩,⟨⟨Z334,Z4092,Z334,Z334⟩,(R u7 Z1148 7),Z2126,(R u57 Z3015 57)⟩,⟨Z579,Z1422,(R (R Z2353 u14 14) u62 62),Z3424⟩,⟨Z798,(R Z1658 u94 94),(R (R Z2565 u58 58) u178 178),Z3866⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3998,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R Z994 u28 28) u148 148),(R u37 Z1911 37),(R u120 Z2834 120)⟩,⟨⟨(R u71 Z367 71),(R Z4117 u107 107),(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1207 u56 56),(R Z2191 u171 171),Z3226⟩,⟨(R u93 Z635 93),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),Z2382,Z3545⟩,⟨(R Z833 u145 145),Z1732,(R Z2615 u179 179),Z3912⟩⟩,⟨⟨⟨Z164,Z4037,Z164,Z164⟩,Z1018,(R u37 (R u7 Z1974 7) 37),(R u120 Z2902 120)⟩,⟨⟨Z444,(R Z4142 u107 107),Z444,Z444⟩,Z1305,(R u60 Z2235 60),(R u126 Z3294 126)⟩,⟨(R u7 Z723 7),(R u93 Z1581 93),(R Z2434 u107 107),Z3649⟩,⟨(R u22 Z877 22),Z1788,(R u60 Z2656 60),Z3929⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z4071 u107 107),(R u7 Z304 7),(R u7 Z304 7)⟩,(R u22 Z1089 22),(R u120 Z2057 120),(R u57 Z2928 57)⟩,⟨Z512,(R (R Z1363 u28 28) u155 155),(R u37 Z2278 37),Z3351⟩,⟨Z768,Z1606,(R u57 Z2493 57),Z3749⟩,⟨(R Z912 u86 86),Z1846,(R u120 Z2692 120),Z3953⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
