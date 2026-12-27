import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s2478430 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 92369177608216) (lf 286725) (lf 286725)) (lf 1368103) (lf 64327672045589) (lf 17249018073)) (node (node (lf 918820095555379332) (lf 17047060606) (lf 918820095555379332) (lf 918820095555379332)) (lf 106114751783085) (lf 68725718605853) (lf 3178765)) (node (node (lf 7822122132367603810436) (lf 15301640271) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 11806208975238779502624) (lf 9445746397716005191840) (lf 3375425)) (node (lf 10805829787) (lf 876623) (lf 1941613) (lf 3309935))) (node (node (node (lf 872488965) (lf 139648178307096) (lf 872488965) (lf 872488965)) (lf 26940786647049) (lf 122610110881991) (lf 1711436585662906428)) (node (node (lf 1187857) (lf 13087801408) (lf 1187857) (lf 1187857)) (lf 1396180759832051750) (lf 139103053766869) (lf 3211543)) (node (node (lf 10330320810210796666888) (lf 139652204838996) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 811075) (lf 107598678058756990325784612) (lf 3490121)) (node (lf 53330676293661) (lf 6241787981) (lf 1067481769849749676) (lf 3391869))) (node (node (node (lf 13221666949) (lf 138548935098396) (lf 13221666949) (lf 13221666949)) (lf 1053944579064422562) (lf 123709622509769) (lf 1153061708313116862)) (node (node (lf 14027202705) (lf 14227767363) (lf 14027202705) (lf 14027202705)) (lf 104466155389082) (lf 9298154428528259072156) (lf 3522847)) (node (node (lf 10404369013426501156891) (lf 16644882534) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 117111478853765) (lf 130857454854310) (lf 3539285)) (node (lf 123708011454609) (lf 663631) (lf 7449976937) (lf 10470088732))) (node (node (node (lf 22541666230281) (lf 138549740404776) (lf 22541666230281) (lf 22541666230281)) (lf 11879702695) (lf 6241869851) (lf 3195139)) (node (node (lf 46730922074117) (lf 13422420040) (lf 46730922074117) (lf 46730922074117)) (lf 4228341791) (lf 53332690051105) (lf 3326251)) (node (lf 88521223348365) (lf 48933703852041) (lf 128108608659625) (lf 3514795)) (node (lf 1351717) (lf 101553310987325458780586000) (lf 958515) (lf 14228185172)))) (node (node (node (node (lf 9518817198302440767492) (lf 10201096216) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 6912548903) (lf 102762974708232082422267924) (lf 2072811)) (node (node (lf 385041) (lf 109963645616186) (lf 385041) (lf 385041)) (lf 483379) (lf 68725987057741) (lf 3211535)) (node (node (lf 10256524826167014998022) (lf 2031695) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 1441187619047604256) (lf 6913040483) (lf 3506497)) (node (lf 10671579287) (lf 1695949) (lf 8389501029) (lf 3457393))) (node (node (node (lf 4630618117) (lf 105563585773596) (lf 4630618117) (lf 4630618117)) (lf 10920940892388331929608) (lf 118761685827734) (lf 17249050861)) (node (node (lf 5435957257) (lf 116561118134336) (lf 5435957257) (lf 5435957257)) (lf 1581225) (lf 139103322218709) (lf 3408153)) (node (node (lf 10330573015638421438472) (lf 2031830) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 46734412161093) (lf 129757943210148) (lf 3244363)) (node (lf 53330676293649) (lf 7315497029) (lf 7449960495) (lf 3506557))) (node (node (node (lf 319495) (lf 105564391079976) (lf 319495) (lf 319495)) (lf 792728653582860428) (lf 136903762043033) (lf 141304358969537)) (node (node (lf 1812111379) (lf 15033172035) (lf 1812111379) (lf 1812111379)) (lf 68723839311901) (lf 69825364451359) (lf 3309861)) (node (node (lf 120407060603027) (lf 17047683198) (lf 120407060603027) (lf 120407060603027)) (lf 8412634141899923931268) (lf 1908841) (lf 3162463)) (node (lf 8265006124671490523280) (lf 1712335) (lf 7449747505) (lf 1409159))) (node (node (node (lf 79791760533807327459983364) (lf 1409091) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 12819226795) (lf 14967087323) (lf 3285391)) (node (node (lf 10537312403) (lf 123158724870216) (lf 10537312403) (lf 10537312403)) (lf 8523341871) (lf 12986944728738600517712) (lf 3473719)) (node (lf 990879889489084564) (lf 99135754527527676485877768) (lf 136904835899561) (lf 3424613)) (node (lf 95119098552483) (lf 1008921229322190992) (lf 811091) (lf 15033491552)))) (node (node (node (node (lf 1597573) (lf 13892780056) (lf 1597573) (lf 1597573)) (lf 127004935774371) (lf 121510599237781) (lf 2089179)) (node (node (lf 9961593105864873607174) (lf 14362820666) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3959840787) (lf 51132995575837) (lf 3326223)) (node (node (lf 1253401) (lf 17046683727) (lf 1253401) (lf 1253401)) (lf 12953460897) (lf 7181459491) (lf 3195205)) (node (lf 1318945) (lf 1794255) (lf 139104127639781) (lf 3359091))) (node (node (node (lf 78582687194285503361908741) (lf 10469629980) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 58827831861283) (lf 53332287332425) (lf 140754468831452)) (node (node (lf 10805715085) (lf 126456722931776) (lf 10805715085) (lf 10805715085)) (lf 2039977) (lf 139103322218653) (lf 3522841)) (node (node (lf 14563877013) (lf 126458870415456) (lf 14563877013) (lf 14563877013)) (lf 55530236715013) (lf 1892455) (lf 3178833)) (node (lf 106113677910173) (lf 15906513101) (lf 69826438324327) (lf 3408255))) (node (node (node (lf 1368199) (lf 11274936360) (lf 1368199) (lf 1368199)) (lf 1062944631225090188) (lf 136903762026649) (lf 141304224555201)) (node (node (lf 10403094675) (lf 15435874371) (lf 10403094675) (lf 10403094675)) (lf 4362592315) (lf 140202833862871) (lf 3375401)) (node (lf 33537319477269) (lf 12027628456416746422278) (lf 7047274537) (lf 3293535)) (node (lf 3422855203) (lf 1712209) (lf 1657385143260479536) (lf 12886007872))) (node (node (node (lf 1155085) (lf 1695916) (lf 1155085) (lf 1155085)) (lf 35737416622121) (lf 14967070875) (lf 3449251)) (node (node (lf 10537345173) (lf 138551887888456) (lf 10537345173) (lf 10537345173)) (lf 106115691405471) (lf 12986944728738332016672) (lf 3391803)) (node (lf 1302559) (lf 8560262142083443769540) (lf 1117020816129196200) (lf 3359079)) (node (lf 15369281699) (lf 1744981) (lf 8389566565) (lf 15436144742)))) (node (node (node (node (lf 1597587) (lf 125354526933016) (lf 1597587) (lf 1597587)) (lf 26940786663461) (lf 120960776315028) (lf 1144052859522465978)) (node (node (lf 1433759) (lf 16644522042) (lf 1433759) (lf 1433759)) (lf 3422871575) (lf 105181121531399715726917660) (lf 3358995)) (node (node (lf 48930482233367) (lf 125358553464916) (lf 48930482233367) (lf 48930482233367)) (lf 1597507) (lf 59930162274341) (lf 3375433)) (node (lf 53330676293663) (lf 1925339) (lf 139104127590573) (lf 3449251))) (node (node (node (lf 10000375941) (lf 123155772080156) (lf 10000375941) (lf 10000375941)) (lf 102815948431523) (lf 123709622509781) (lf 1720444884563640382)) (node (node (lf 11879456905) (lf 13422362691) (lf 11879456905) (lf 11879456905)) (lf 11584834534455804051498) (lf 139103053652125) (lf 3326235)) (node (node (lf 32437539397651) (lf 126459138850916) (lf 32437539397651) (lf 32437539397651)) (lf 97926681079912863791333380) (lf 108203214782563847118569510) (lf 3391829)) (node (lf 123705863938201) (lf 13758931085) (lf 140203773485287) (lf 3539327))) (node (node (node (lf 22541129293829) (lf 123156577386536) (lf 22541129293829) (lf 22541129293829)) (lf 3154468903) (lf 9150562459341049888920) (lf 1157564758855778496)) (node (node (lf 15944596496403) (lf 16912449603) (lf 15944596496403) (lf 15944596496403)) (lf 4362592287) (lf 9371954918371161129118) (lf 3506473)) (node (lf 85837127663781805736280084) (lf 8486430125394151096454) (lf 57731139051561) (lf 3408225)) (node (lf 11208532131) (lf 6510223433) (lf 1657384043480219696) (lf 13422878792))) (node (node (node (lf 1207006483456303108) (lf 15302230116) (lf 1207006483456303108) (lf 1207006483456303108)) (lf 4362477609) (lf 68725987057755) (lf 3547567)) (node (node (lf 10537312389) (lf 1753167) (lf 10537312389) (lf 10537312389)) (lf 1144019871287591070) (lf 123709890961617) (lf 3244349)) (node (lf 2080595991) (lf 8560262142083443753096) (lf 7449960491) (lf 3506535)) (node (lf 15369314469) (lf 46734814781461) (lf 1040503) (lf 16912539772))))) (node (node (node (node (node (lf 286739) (lf 11543969816) (lf 286739) (lf 286739)) (lf 2751782947) (lf 102762974726248130400632900) (lf 16712016089)) (node (node (lf 918828891648401540) (lf 105565599039546) (lf 918828891648401540) (lf 918828891648401540)) (lf 97318390276241) (lf 53332555767885) (lf 3195149)) (node (node (lf 1237015) (lf 15302516836) (lf 1237015) (lf 1237015)) (lf 1441187619047702576) (lf 9445746397716005126304) (lf 3408193)) (node (lf 10805829783) (lf 745539) (lf 7315742821) (lf 3375473))) (node (node (node (lf 2483101701) (lf 92369446043676) (lf 2483101701) (lf 2483101701)) (lf 10920688686960707141640) (lf 122060287959238) (lf 1711436585126035516)) (node (node (lf 1140957193) (lf 109964048269376) (lf 1140957193) (lf 1140957193)) (lf 1396180759832051734) (lf 121510733455517) (lf 3277079)) (node (node (lf 10330573015638421454868) (lf 15034138720) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 1614019) (lf 107598678076771388835266596) (lf 3539273)) (node (lf 35736342700049) (lf 7315529805) (lf 1957999) (lf 3416479))) (node (node (node (lf 13221798021) (lf 139648446742556) (lf 13221798021) (lf 13221798021)) (lf 97318390292621) (lf 136904298930391) (lf 141304359002361)) (node (node (lf 7674638256168252833928) (lf 14228676692) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 35738222026781) (lf 1826911) (lf 3178785)) (node (node (lf 87421711769747) (lf 138553901154406) (lf 87421711769747) (lf 87421711769747)) (lf 125908377247941) (lf 1071984270166769830) (lf 3490139)) (node (lf 7084274890716363292816) (lf 647239) (lf 7449976913) (lf 11274616839))) (node (node (node (lf 40133852274697) (lf 139649252048936) (lf 40133852274697) (lf 40133852274697)) (lf 12819243183) (lf 6376087635) (lf 3227907)) (node (node (lf 10182728842672787832836) (lf 13893173320) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 8523341883) (lf 53332690018385) (lf 3359031)) (node (lf 121506840682645) (lf 99135754527527676485877828) (lf 136904835915977) (lf 3539297)) (node (lf 55528088969251) (lf 123709085556937) (lf 974947) (lf 1753095)))) (node (node (node (node (lf 1106053) (lf 13087473688) (lf 1106053) (lf 1106053)) (lf 6912532515) (lf 102762974726246480931749908) (lf 2072795)) (node (node (lf 647185) (lf 12482895930) (lf 647185) (lf 647185)) (lf 417827) (lf 53332555702301) (lf 3244303)) (node (node (lf 118207768879251) (lf 2031823) (lf 118207768879251) (lf 118207768879251)) (lf 1441187618913386528) (lf 7181475939) (lf 3522881)) (node (lf 14966579355) (lf 1679555) (lf 7315693645) (lf 3482023))) (node (node (node (lf 2483200005) (lf 10469531676) (lf 2483200005) (lf 2483200005)) (lf 10920940892388331913224) (lf 999917878962077846) (lf 17249050845)) (node (node (lf 5436088337) (lf 14362869824) (lf 5436088337) (lf 5436088337)) (lf 1581209) (lf 123709890928797) (lf 3424537)) (node (node (lf 88520954929301) (lf 16913186940) (lf 88520954929301) (lf 88520954929301)) (lf 55530505183301) (lf 127558718357668) (lf 3260747)) (node (lf 87046200935750735069642768) (lf 7315628109) (lf 8523735143) (lf 3539325))) (node (node (node (lf 581639) (lf 11274838056) (lf 581639) (lf 581639)) (lf 1062946280693907620) (lf 123709622493385) (lf 141304358772929)) (node (node (lf 1812127763) (lf 15033983072) (lf 1812127763) (lf 1812127763)) (lf 1423205656064114716) (lf 12913153249393756454942) (lf 3211559)) (node (node (lf 120409073885339) (lf 139654889193596) (lf 120409073885339) (lf 120409073885339)) (lf 8412670170696942895236) (lf 7047274597) (lf 3211615)) (node (lf 1335331) (lf 1695943) (lf 7315726417) (lf 12482723847))) (node (node (node (lf 79791760605864921497911300) (lf 1597612) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 12819226791) (lf 1810651) (lf 3293443)) (node (node (lf 117108525670547) (lf 125357748158536) (lf 117108525670547) (lf 117108525670547)) (lf 8523341855) (lf 106389051217826615441096736) (lf 3506487)) (node (lf 990879889489084556) (lf 99135754527527676485861384) (lf 128108474212521) (lf 3457381)) (node (lf 11342749859) (lf 6107603027) (lf 811059) (lf 15301640199)))) (node (node (node (node (lf 1204359) (lf 116558433779736) (lf 1204359) (lf 1204359)) (lf 783718705347707014) (lf 119311307415701) (lf 2089147)) (node (node (lf 1302673) (lf 123157785346106) (lf 1302673) (lf 1302673)) (lf 1351829) (lf 68725718556701) (lf 3408145)) (node (node (lf 18143619768341) (lf 17047347326) (lf 18143619768341) (lf 18143619768341)) (lf 17248559281) (lf 1876069) (lf 3211591)) (node (lf 18144022470681) (lf 1925327) (lf 130307900350637) (lf 3391859))) (node (node (node (lf 9463472261) (lf 13892812828) (lf 9463472261) (lf 9463472261)) (lf 1342130966160039970) (lf 53332287332377) (lf 2089087)) (node (node (lf 11879456909) (lf 16644571200) (lf 11879456909) (lf 11879456909)) (lf 2039961) (lf 139103053717709) (lf 3195163)) (node (node (lf 14563942553) (lf 16644833376) (lf 14563942553) (lf 14563942553)) (lf 55531042086981) (lf 108203214782563847118798918) (lf 3342673)) (node (lf 123705863954589) (lf 14027432077) (lf 69826438324271) (lf 3441023))) (node (node (node (lf 1630343) (lf 13892911144) (lf 1630343) (lf 1630343)) (lf 1062946280693858444) (lf 136904298930377) (lf 141303956119745)) (node (node (lf 10403111059) (lf 15436636262) (lf 10403111059) (lf 10403111059)) (lf 35738356244511) (lf 123710025162911) (lf 3408169)) (node (lf 51129237020685) (lf 12027736546106338197510) (lf 57731273269289) (lf 3318163)) (node (lf 2886000675) (lf 53331750395977) (lf 13577299093589848621104) (lf 1105987))) (node (node (node (lf 42333143965709) (lf 14228488276) (lf 42333143965709) (lf 42333143965709)) (lf 3288719401) (lf 1794203) (lf 3482023)) (node (node (lf 117108525703317) (lf 139651399532616) (lf 117108525703317) (lf 117108525703317)) (lf 140200686117039) (lf 12986944727638820388896) (lf 3440955)) (node (lf 2214846487) (lf 7969930299079227113608) (lf 1117020815994978472) (lf 3408231)) (node (lf 11611218085) (lf 51133264076883) (lf 8389566549) (lf 2031623)))) (node (node (node (node (lf 1597603) (lf 126454038577176) (lf 1597603) (lf 1597603)) (lf 22542605918217) (lf 118761551593620) (lf 2072701)) (node (node (lf 1695903) (lf 138550948364346) (lf 1695903) (lf 1695903)) (lf 4228177943) (lf 123709890978005) (lf 3391763)) (node (node (lf 48929945346057) (lf 126458065109076) (lf 48929945346057) (lf 48929945346057)) (lf 565315) (lf 107598678076773038304280644) (lf 3408201)) (node (lf 18143888220177) (lf 1053962173398220994) (lf 130307497500845) (lf 3187075))) (node (node (node (lf 11074117765) (lf 125354795368476) (lf 11074117765) (lf 11074117765)) (lf 129204227498147) (lf 119311441764553) (lf 1720444884563509310)) (node (node (lf 14026940553) (lf 13423370312) (lf 14026940553) (lf 14026940553)) (lf 11584834534455804051482) (lf 9298167940976811344076) (lf 3391773)) (node (node (lf 50031738724379) (lf 16644866148) (lf 50031738724379) (lf 50031738724379)) (lf 117111747322053) (lf 131407277777095) (lf 3424597)) (node (lf 106113677893777) (lf 15906611405) (lf 140203773452463) (lf 10200743943))) (node (node (node (lf 22541666164741) (lf 125355600674856) (lf 22541666164741) (lf 22541666164741)) (lf 7449468971) (lf 9150593986187708924056) (lf 1157563659344150720)) (node (node (lf 46730922074131) (lf 16913031292) (lf 46730922074131) (lf 46730922074131)) (lf 8523358271) (lf 1843297) (lf 3522857)) (node (lf 85837127663781805736230924) (lf 8486466157489704943750) (lf 7047028777) (lf 3440993)) (node (lf 11476967587) (lf 53331750363153) (lf 974965) (lf 1695751))) (node (node (node (lf 95118293082253) (lf 15436447846) (lf 95118293082253) (lf 95118293082253)) (lf 3288670225) (lf 53332555816989) (lf 3383707)) (node (node (lf 117108525670533) (lf 1753295) (lf 117108525670533) (lf 117108525670533)) (lf 1581121) (lf 141302345375905) (lf 3277117)) (node (lf 6375596059) (lf 647245) (lf 13355938164705535475754) (lf 3539303)) (node (lf 11611185285) (lf 51133264076869) (lf 974951) (lf 17046683655))))) (node (node (node (node (node (lf 548883) (lf 102264782405656) (lf 548883) (lf 548883)) (lf 56627600613411) (lf 102762089264516544363790356) (lf 140754200363224)) (node (node (lf 139271) (lf 12482797626) (lf 139271) (lf 139271)) (lf 106114751766673) (lf 68725987057749) (lf 3326221)) (node (node (lf 1677910035) (lf 15435874383) (lf 1677910035) (lf 1677910035)) (lf 1441187619047702560) (lf 9445746397715736690848) (lf 3440961)) (node (lf 12819112095) (lf 876635) (lf 8389501035) (lf 3408241))) (node (node (node (lf 4630585349) (lf 11544002588) (lf 4630585349) (lf 4630585349)) (lf 10920940892388331929636) (lf 999917878962077846) (lf 14020088509751603462204)) (node (node (lf 5435957261) (lf 12885549120) (lf 5435957261) (lf 5435957261)) (lf 1396180759026647062) (lf 139103053766813) (lf 3326231)) (node (node (lf 10330573011789929414664) (lf 15302574180) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 1630403) (lf 107598678076773038304034852) (lf 3162443)) (node (lf 53328528744465) (lf 5436448781) (lf 7449960551) (lf 3441021))) (node (node (node (lf 73735) (lf 11544100904) (lf 73735) (lf 73735)) (lf 130303739125901) (lf 136903762043081) (lf 141304359002305)) (node (node (lf 1204243) (lf 1753155) (lf 1204243) (lf 1204243)) (lf 68723839311931) (lf 69825498701915) (lf 3244321)) (node (node (lf 102815008792731) (lf 139653412798566) (lf 102815008792731) (lf 102815008792731)) (lf 125908377182341) (lf 127558852591782) (lf 3195229)) (node (lf 8265006124671624773784) (lf 778319) (lf 7449976881) (lf 11275395112))) (node (node (node (lf 40134926016521) (lf 12483657786) (lf 40134926016521) (lf 40134926016521)) (lf 16040468655) (lf 6376087579) (lf 3252619)) (node (node (lf 86321931657363) (lf 116561655005256) (lf 86321931657363) (lf 86321931657363)) (lf 69823216705583) (lf 53332690018337) (lf 3408183)) (node (lf 121506572181645) (lf 99135754491495030974873608) (lf 136904835915945) (lf 3375461)) (node (lf 55528088969221) (lf 123709085524113) (lf 974931) (lf 1753223)))) (node (node (node (node (lf 1204357) (lf 109961363914776) (lf 1204357) (lf 1204357)) (lf 6912598055) (lf 102762974726248130400518164) (lf 2072763)) (node (node (lf 647199) (lf 13893058618) (lf 647199) (lf 647199)) (lf 417811) (lf 68725987057693) (lf 3260687)) (node (node (lf 711652314142883974) (lf 16912449615) (lf 711652314142883974) (lf 711652314142883974)) (lf 12953575601) (lf 6778806307) (lf 3547567)) (node (lf 12819095703) (lf 1794253) (lf 8389501005) (lf 3506545))) (node (node (node (lf 4630683653) (lf 13087506460) (lf 4630683653) (lf 4630683653)) (lf 15637815465) (lf 122060220711062) (lf 16980484317)) (node (node (lf 5436219409) (lf 123158187999296) (lf 5436219409) (lf 5436219409)) (lf 2040001) (lf 139103322218701) (lf 3473689)) (node (node (lf 10805780631) (lf 17047404670) (lf 10805780631) (lf 10805780631)) (lf 55531042054213) (lf 129757741613220) (lf 3293515)) (node (lf 87046201075363972919820304) (lf 14027432133) (lf 7449927727) (lf 3359103))) (node (node (node (lf 1122439) (lf 13087604776) (lf 1122439) (lf 1122439)) (lf 8707655931444491223180) (lf 136904298930389) (lf 141304224751841)) (node (node (lf 82814444134824463330082835) (lf 15301640259) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1423205656265465884) (lf 12913288357382577569822) (lf 3260711)) (node (lf 981886983952621714) (lf 8412670172895966150788) (lf 57731273498665) (lf 3244383)) (node (lf 2617548835) (lf 1827023) (lf 7315529777) (lf 12483354682))) (node (node (node (lf 6198790635083801870468) (lf 13423181896) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 16040452263) (lf 14832853147) (lf 3326211)) (node (node (lf 14295408787) (lf 126457259802696) (lf 14295408787) (lf 14295408787)) (lf 96114251527134608856825886) (lf 12986944728738600517664) (lf 3522871)) (node (lf 990878240020267148) (lf 128106595147973) (lf 136904835670185) (lf 3506533)) (node (lf 11611185315) (lf 5704933395) (lf 679987) (lf 15301927012)))) (node (node (node (node (lf 1335431) (lf 14362542104) (lf 1335431) (lf 1335431)) (lf 1035923583082487942) (lf 121510330671253) (lf 1925307)) (node (node (lf 1433745) (lf 125356808634426) (lf 1433745) (lf 1433745)) (lf 1343636) (lf 68725718491165) (lf 3457297)) (node (node (lf 13745439023113) (lf 14363033684) (lf 13745439023113) (lf 13745439023113)) (lf 17248559265) (lf 55531981545509) (lf 3227975)) (node (lf 35736342749209) (lf 1794243) (lf 139104127639725) (lf 3424627))) (node (node (node (lf 10000343173) (lf 116558702215196) (lf 10000343173) (lf 10000343173)) (lf 96218878664867) (lf 48933972287513) (lf 69826438225983)) (node (node (lf 14026940557) (lf 138551351017536) (lf 14026940557) (lf 14026940557)) (lf 136352328122520) (lf 121510330736797) (lf 3244315)) (node (node (lf 1269787) (lf 138553498501216) (lf 1269787) (lf 1269787)) (lf 55531042021381) (lf 108203214782563847118798886) (lf 3277139)) (node (lf 123708011454623) (lf 14832738501) (lf 69826438291503) (lf 3473791))) (node (node (node (lf 1122313) (lf 116559507521576) (lf 1122313) (lf 1122313)) (lf 1433647) (lf 123709622395033) (lf 1157564759124410592)) (node (node (lf 84672462880915) (lf 2031683) (lf 84672462880915) (lf 84672462880915)) (lf 69823350956091) (lf 140202699612375) (lf 3424553)) (node (lf 51131384569877) (lf 127008023060679) (lf 7047258185) (lf 3342687)) (node (lf 6644097059) (lf 5436448841) (lf 1657385143260282928) (lf 1597575))) (node (node (node (lf 1207006482650996740) (lf 1753260) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 4362477615) (lf 1810525) (lf 3490053)) (node (node (lf 10268876933) (lf 14227767375) (lf 10268876933) (lf 10268876933)) (lf 140200686117023) (lf 141302345490653) (lf 3522875)) (node (lf 4228128799) (lf 8560262138234951729288) (lf 7449976939) (lf 3424615)) (node (lf 125905692598437) (lf 51132995625029) (lf 7852564565) (lf 2031751)))) (node (node (node (node (lf 873787397950718084) (lf 16644243480) (lf 873787397950718084) (lf 873787397950718084)) (lf 57727112241189) (lf 120960574849172) (lf 1711436585663037532)) (node (node (lf 1695919) (lf 139650460008506) (lf 1695919) (lf 1695919)) (lf 7986470935) (lf 139103322218715) (lf 3490067)) (node (node (lf 18143619751945) (lf 16644735060) (lf 18143619751945) (lf 18143619751945)) (lf 581699) (lf 107598678076773038304280612) (lf 3424585)) (node (lf 35736342732825) (lf 1679437) (lf 139104127393965) (lf 3219847))) (node (node (node (lf 13221601413) (lf 126454307012636) (lf 13221601413) (lf 13221601413)) (lf 129205167038635) (lf 136903762043093) (lf 1720444884026638398)) (node (node (lf 11879587985) (lf 1695811) (lf 11879587985) (lf 11879587985)) (lf 11584825526706189451290) (lf 8265136760400524181660) (lf 3490077)) (node (node (lf 32437673615379) (lf 138553766936676) (lf 32437673615379) (lf 32437673615379)) (lf 125907840344261) (lf 128108608413863) (lf 3473749)) (node (lf 123705863938193) (lf 14832738445) (lf 1076488969238724782) (lf 10201653272))) (node (node (node (lf 40133852209157) (lf 126455112319016) (lf 40133852209157) (lf 40133852209157)) (lf 7449468967) (lf 1794139) (lf 3162371)) (node (node (lf 15944596496389) (lf 17046683715) (lf 15944596496389) (lf 15944596496389)) (lf 69823350956079) (lf 53332690051161) (lf 3195179)) (node (lf 88521223397525) (lf 1646665) (lf 136904835916005) (lf 3473761)) (node (lf 11476983971) (lf 5436416017) (lf 958563) (lf 1695879))) (node (node (node (lf 95118293049477) (lf 2031788) (lf 95118293049477) (lf 95118293049477)) (lf 4362477585) (lf 68725718605909) (lf 3178761)) (node (node (lf 14295474325) (lf 15033172047) (lf 14295474325) (lf 14295474325)) (lf 35738356260913) (lf 9445746397716005191888) (lf 3277119)) (node (lf 6375596055) (lf 745549) (lf 16040960235) (lf 3391851)) (node (lf 15369347237) (lf 51133264076821) (lf 141303956185305) (lf 17046757502))))) (node (node (node (node (node (lf 548899) (lf 105563317338136) (lf 548899) (lf 548899)) (lf 3154452519) (lf 102762974726248130400632852) (lf 2089213)) (node (node (lf 253969) (lf 13087752250) (lf 253969) (lf 253969)) (lf 864788446912512144) (lf 53332555767837) (lf 3162383)) (node (node (lf 2080579607) (lf 15436734566) (lf 2080579607) (lf 2080579607)) (lf 11806208975238779502624) (lf 9445746396616225063072) (lf 3473729)) (node (lf 14966595743) (lf 12175328519692063703106) (lf 68726792478821) (lf 3441009))) (node (node (node (lf 1409392645) (lf 102265050841116) (lf 1409392645) (lf 1409392645)) (lf 10920940888539839889416) (lf 122060287959190) (lf 14020088509751603462204)) (node (node (lf 3288473609) (lf 13893107776) (lf 3288473609) (lf 3288473609)) (lf 1396180759831953430) (lf 123709890928845) (lf 3375385)) (node (node (lf 10330573015638421454856) (lf 15436791910) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 1613893) (lf 129757943210180) (lf 3195211)) (node (lf 53330676293657) (lf 6241755205) (lf 8523735147) (lf 3473789))) (node (node (node (lf 188423) (lf 102265856147496) (lf 188423) (lf 188423)) (lf 130304007577765) (lf 119311441666201) (lf 141304358969569)) (node (node (lf 1543675923) (lf 1753283) (lf 1543675923) (lf 1543675923)) (lf 68723570860061) (lf 69825498701855) (lf 3277089)) (node (node (lf 102814874558611) (lf 16913465468) (lf 102814874558611) (lf 102814874558611)) (lf 7822338331541218279556) (lf 130857387475110) (lf 3277149)) (node (lf 8265006124671624741008) (lf 909391) (lf 7449944113) (lf 1409031))) (node (node (node (lf 40134926082057) (lf 12886310976) (lf 40134926082057) (lf 40134926082057)) (lf 11745452199) (lf 12765570287955625000986) (lf 3260675)) (node (node (lf 10268876947) (lf 14362935368) (lf 10268876947) (lf 10268876947)) (lf 69823216705567) (lf 53332555735073) (lf 3424567)) (node (lf 720662262378037388) (lf 99135754527523827993837576) (lf 136904835899593) (lf 3391845)) (node (lf 1315106069256880132) (lf 941365585509941392) (lf 974899) (lf 15033171975)))) (node (node (node (node (lf 1335429) (lf 10201194520) (lf 1335429) (lf 1335429)) (lf 88859811084653856798556166) (lf 121510599237829) (lf 2089195)) (node (node (lf 647215) (lf 116560715481146) (lf 647215) (lf 647215)) (lf 3959840803) (lf 68725718556749) (lf 3293455)) (node (node (lf 963857191877664902) (lf 16913129596) (lf 963857191877664902) (lf 963857191877664902)) (lf 12953575585) (lf 6913024035) (lf 3178821)) (node (lf 14966579351) (lf 1925325) (lf 68726792429645) (lf 3539313))) (node (node (node (lf 4630814725) (lf 109961632350236) (lf 4630814725) (lf 4630814725)) (lf 1400875) (lf 1777753) (lf 141304224653533)) (node (node (lf 82209907429036952849055752) (lf 125357211287616) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1384601) (lf 123709890863261) (lf 3490073)) (node (node (lf 14563877015) (lf 125359358771296) (lf 14563877015) (lf 14563877015)) (lf 46734143692805) (lf 1062977070777794724) (lf 3342667)) (node (lf 88521357631641) (lf 14832771277) (lf 8523735087) (lf 3383707))) (node (node (node (lf 1237127) (lf 109962437656616) (lf 1237127) (lf 1237127)) (lf 1062946280693907596) (lf 136903762026697) (lf 141304224751809)) (node (node (lf 10134659219) (lf 15302418532) (lf 10134659219) (lf 10134659219)) (lf 1564735) (lf 123710025195735) (lf 3309863)) (node (lf 1286173) (lf 1630279) (lf 7047274569) (lf 3277151)) (node (lf 2885984291) (lf 1958095) (lf 1657385143260479568) (lf 12885426183))) (node (node (node (lf 7379454317793297612932) (lf 1409103) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 1450033) (lf 1827035) (lf 3350935)) (node (node (lf 86321931657349) (lf 16644636744) (lf 86321931657349) (lf 86321931657349)) (lf 106115691405487) (lf 12986944728738600452128) (lf 3359035)) (node (lf 990879889489035404) (lf 128107132035271) (lf 1049465172316979368) (lf 3539301)) (node (lf 125905692565667) (lf 12470404363979179180050) (lf 13651122103079349665842) (lf 15435874311)))) (node (node (node (node (lf 1335443) (lf 123155503644696) (lf 1335443) (lf 1335443)) (lf 1384489) (lf 120960776315076) (lf 1794235)) (node (node (lf 1695889) (lf 126456320278586) (lf 1695889) (lf 1695889)) (lf 4228276263) (lf 105180088500219139439820828) (lf 3490065)) (node (node (lf 18143619768329) (lf 123159530176596) (lf 18143619768329) (lf 18143619768329)) (lf 1153027620231053472) (lf 64328745918501) (lf 3342663)) (node (lf 53328528793625) (lf 1925315) (lf 139104127590605) (lf 3252619))) (node (node (node (lf 13221568645) (lf 14362574876) (lf 13221568645) (lf 13221568645)) (lf 102816082665643) (lf 53332287234073) (lf 1720444884563640414)) (node (node (lf 10805715081) (lf 139650862661696) (lf 10805715081) (lf 10805715081)) (lf 1531963) (lf 139103053717661) (lf 3277083)) (node (node (lf 32437673631771) (lf 139653010145376) (lf 32437673631771) (lf 32437673631771)) (lf 97926090784102505085681668) (lf 108203214755541699262988326) (lf 3375445)) (node (lf 88521223381137) (lf 15906480325) (lf 110621361574202983892762670) (lf 3506559))) (node (node (node (lf 13745036271621) (lf 14362673192) (lf 13745036271621) (lf 13745036271621)) (lf 7449485359) (lf 136903761928345) (lf 1157564759124213952)) (node (node (lf 1220629) (lf 2031811) (lf 1220629) (lf 1220629)) (lf 4362592303) (lf 8265145767599913156766) (lf 3457321)) (node (lf 85837127537679366701088780) (lf 7896134315035445444742) (lf 7047258153) (lf 3375457)) (node (lf 6644129827) (lf 6510223437) (lf 1657385142991847472) (lf 13422362631))) (node (node (node (lf 1207006483456327693) (lf 15033794656) (lf 1207006483456327693) (lf 1207006483456327693)) (lf 35737416572945) (lf 53332555817045) (lf 3514795)) (node (node (lf 14295441557) (lf 14228774996) (lf 14295441557) (lf 14295441557)) (lf 864796144299262110) (lf 141302345490641) (lf 3195197)) (node (lf 6375612447) (lf 8560262142083443769480) (lf 7315742763) (lf 3457383)) (node (lf 11342749829) (lf 51132995624981) (lf 8523800679) (lf 16912449543)))) (node (node (node (node (lf 1089541) (lf 138548666662936) (lf 1089541) (lf 1089541)) (lf 26940786663433) (lf 990910679573102740) (lf 1711436585663037500)) (node (node (lf 927837191354318982) (lf 12885450816) (lf 927837191354318982) (lf 927837191354318982)) (lf 1396149972701069334) (lf 123709890977949) (lf 3277077)) (node (node (lf 48930482233353) (lf 138552693194836) (lf 48930482233353) (lf 48930482233353)) (lf 680003) (lf 107598382910851810972958756) (lf 3457353)) (node (lf 53328528777241) (lf 5436448837) (lf 1135037413930598604) (lf 3375485))) (node (node (node (lf 11074183301) (lf 16644276252) (lf 11074183301) (lf 11074183301)) (lf 1053944579064430763) (lf 119311441764505) (lf 17249067231)) (node (node (lf 14027071633) (lf 1695939) (lf 14027071633) (lf 14027071633)) (lf 11584834533905444192282) (lf 9298167940976811278492) (lf 3522845)) (node (node (lf 10404368998033204142098) (lf 139653278580836) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 125908377215173) (lf 130857454854342) (lf 3490133)) (node (lf 123708011454621) (lf 15906480269) (lf 1144045712696787118) (lf 10469212167))) (node (node (node (lf 40134925950981) (lf 16644374568) (lf 40134925950981) (lf 40134925950981)) (lf 11879702699) (lf 6376104027) (lf 3187075)) (node (node (lf 46731190542357) (lf 17047249022) (lf 46731190542357) (lf 46731190542357)) (lf 4228341807) (lf 53332690051153) (lf 3309867)) (node (lf 88521223397517) (lf 44535120437257) (lf 128108608659657) (lf 3490145)) (node (lf 93469629776035) (lf 6510223377) (lf 958547) (lf 14227767303))) (node (node (node (lf 112711552966797) (lf 16912842876) (lf 112711552966797) (lf 112711552966797)) (lf 97318524526761) (lf 51133398294557) (lf 3227913)) (node (node (lf 14295408773) (lf 15034081376) (lf 14295408773) (lf 14295408773)) (lf 35738356260897) (lf 8302034753247350751392) (lf 3350935)) (node (lf 86441664369572614550798358) (lf 745551) (lf 1941739) (lf 3285391)) (node (lf 15369281669) (lf 51132995510293) (lf 17249018089) (lf 85772107743256))))))
set_option maxRecDepth 524288 in
private def p2478430 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x237c4898a0b0c120acc158882110c629d452380df108625443184a4780ce10d448988df148e18c449b8475034e29ac4c9c1290e73264c39c4a758b3a2202539c7670da529c619685550a49062621981a70245034e069818894df121c5354a6d8a4217a42044a6b88620cb42024a63833e298a534c45314cf159c3024a65886a298e033812894c304d40c8816a94bf01fc0b74a2d8c0e237c4898a0b0c1228b252ec5970a51296e1a1852c94b3237c304891312a203c4318882114b222dc327894894b3237c304891312a218c40d389370c9a2522395c7470cd30e1c334872a94a7237c304891312a218c4306889d14162524156864d0c0222dc49b828905a210cc52987010e0a19ec33886e30d56290c0918a57928a295608189fa94a70c24137888114a301fc1294a4f840e0b7c1504a4d867610ec20b418983120532357c7610d5d292e4b586aa9493156c1ec8368948f18c4304895c948b0d542af8544948717ec10482a0948327244a282a10412218c2b4860494130b8c2fc8a090c3d28fe168861f12ee0c0a51ec04700920a9251dc54d041208924d0c5e7134128e61048553044d28de0d389a90c3d079e250841c83a307440f346fd8d1a1dfc37e4187830e02f404f4a35867e157c2954a33882e18243058343073528c62678422945f0b6c181499193221bba516c9630e4b0cec20b465f8cbe1c941c34a2b8f3a1982514c27d07be17620e4c5f905b616ac2a8840c838b071404981c8944f062c23884d8944b0d9c05483629447179c31d4a2185a218844bb8306943f1e9439dc7990e7528762fc82e30545286e19f8526943316ac2e7472786aa10b235ec727070d19de33b86bc942f08040ef4a1585c622da509c4b70831284616d889c941f1834309894a8cdf19bc39742f185de0bc213fc27f013d28361f1850694171824305839a941318ec503c9af0f3d276624284f28ee327643b84a058c861812501c239049528060f6829493ff07f42cc85288d771e8c35d49eb93d60dd41bb833d07d127f6168830093f70d5421449f593ea27a24fcc78b0f4d27de19f852a93eb0ddc1ba833b07d127ce191832506e927c6124824b077e0202178c2f1013d27be3b5878b0e7927b63c285d8830b098c0c2809e93d70f241e583768d7f19e435f47678f461d9a4f4c37706ea0eb41a649db93b618c24f3c4d1084d1ace3ce86b293cb13cc4dcc9b90e711b76350879d0db9278e19e852c9187230c00e47698f321da24f0c8870f9a00724efc2b3055e217a22bc457088e24a2366c77f0d9927562ed89a193420c0a4e4c55d0c0926ce4d78756932f040c4ea82a4932b267c4cb88e50bea23ac4ca88bb11c617cc47886090c160e6c14985970a5a268e1da8630932b265c47285f511d6265414a49979366265c4e489a293bb25b43684997932e26ce21e88e6932f22ec14988e3132e10544d988eb0be223c44edc60912c526ce4d9852c932f0acc40682ad114603f4417819d133e181447188bb082e265c47886310c12182c1db839a932f238c45d85f111d60d0c4aa88f305b6265a4d1c7d911760a5420c841b13460ed4021834893b31ebc3c149d785c618ea4eac12313a71b8c3d786a693a316b42d289cf81220e1c344879d0e4d272607689c9052927363808304939712ac20c49c981da267c47188bb132a23ac2f888f10c12182c4b1839b083a271e1db8630938b11344e1c4a9083126a64bb830a933f26a447885f111d626544cf49c189da26fe384875f8ec21d7a3d0c7a113731e8c3ac499f91de0ab4451899f11e626e41688613111126e64d488f111de0ab445182b3101a267c479864711d2069c2f988e513720ac4427827906161c0433d86e30c0217842ed82a30206239c31f8426933f26a447885f311ca23bc15688a313720ac442785ff05b6267c33d89bd8e0226ee13c830293730b2414a80fd105d26de4ba8784936b26bc3c149b3882e15fc1dd846b073526863d68638932f176c2ae856911da213c2d582790c720c243d6c9970f591c2e38589a10c751dd63cc87748ddb19e437649b1890e068427649af8f5e1eb24d6c7750f321eca4d4c9a911dd26ae2b085409353190c326864f0bfe0acc15888f311d2228c406884f05b6069c13c8309132e267a4d3c18901a604324d2c19d0615268e0f881ff0039268633c87b893371824305899a933f17842ed86e30f5a0a8431c82010412168c2a088ec933b1ecc373c7990dcd266e314839b0686149a4ccc1a70611265e3d78700932b07f443649938f461aa24c8c7af0f3d263e24986208f231e442f7498d812201ac343879b0cf9262e07e8294931317ec29a85eb0549261e23a861c930b1c5c348c0910cde1a424c1c48d09d926060fe852892ff069c182473f8cee1cfa0edc253049e076c120497d834e25e24bdc977060925e6182862112ef1c0c4bac7a30f4125ce3b289718f5e1dc24b7c70112db1ebc371496b8f321c124b4c009012219843ce86888ccb0024331c6650cc5259e3c5876a92cb19e43854963894212cc1cd496182060a8a4afc7a30e71257624e84ad0735256e049809505ed256606b829492af00241c386630f2e1ca24aac60f0c220e6a4a9c1bd0366027a1cbc3970039103610485350bd60a82202c4050bbe10324a8c4a509720e6a4a7c20d0b5a14d2245c3d7091613ca4a6c33f082d) (q (ReplayFast.packedGroup 6 0x213400e472d90d60072390c8bb00391bfe45f801c872b0e5400e4325864a007218cc31900390e2e1c5801c86470c8c00e466d8dfe19b235cc6ff0d711a9637f86a48d0b1bfc34243878ea60e1a048c753012100263a980088e3f1d4c3a846678efe199a38ac7970e291af63ce86bc8cc31e74330471d8f3a1d12388c79d0e211bde3ce86f68d071e7434146758f3619d2386c79b0e9105fe386817e8db71c3436d45ef8f3217ba378c7990e391a563d186948af71e8c2bd468f8f461a3a360c7a30de1119e3b084668d271d8434946878ec21a1a018c76100611a763b087208d171e2c345469b8f161e2234cc78b0eed1a5e3c5871e819b1ebc06645ef8f2a17ba34ac7930bdd15ee3be857a88cf1d0c23343ef8e6a0fba1c3c72d070d05fe360817e819b1a6406646938d3a0332347c69b019902be34980ae8d171a5405746878d2e02ba048c68f012119d634380908cd71a2c04840318cea00c2004c66b0011199e33380088cdb19b400449f393e627d2176c27905d929b62ad8a7a94c7011c5314a418bea29b2510c2c5144127a62188a40931b27cc4f445df808a26321fcc5df07f129c62fa8a70929f17ec4a74a1d888a27ea2dbc2891439083e024820e87df0c7c1f7433986360ce2266c3c70b6d132e1e284cc87c30f14265433786360cda035c04500d501a6022806886a7012c1a9435180960d421a3c3c107c104260238108830f0f340c3406d86460d1a026c04d00d90f9e1e483e687d30f241f4410d809e0432087c04f021d085602882148b7b0f3c2de421380a2084a26cc3cd09b10d26191834886970c8c1a545bf879e16fa26bc3cd09ad0d6e192835a86af0c941ab4359864a0d62037c04d00dd258e3038962944f0f3451349a7809e269a570c5ab15bf142429a4add885a23ea56dc4d10a012b661aa853e95af1a8c346c68d012128ae084800914561a8256ac13502d52b4e1aa88908cc319840044ad1865a0d9a3c8c23b04951bd638686f48ddf1ebc3774185817a0612370c7af0f211ad611d81de8cc704fc00486630d6919be11983870cde1b82001c13f000608ca567c3bb077a093a566ca470c412b2e1fc84028d871b0c0484ac98b46151a361c6870f361b0a563c3cd07921412562c2090b5614e237ec201054110ae1aa842a85db09cc13d82ed0dfa0242346c77f0d190d36191834c95870b3c18b44c1829e13021fcc5e907f21482560c10b084d2afe2348422957b13442114abb8bca101a4aac3d90bb1221e309888712a92ae60818ab78986109a55ac1e904720922559c23903bd2ac60a38168955f1e9430e465d8f3619740044aad820a049233fc7970cfd2aae2fd89449553110c2134aa78a6e25c43684aa5891a1882397c72f070d2a8e2f086209543049c525830a953f14242a68a3b14e6147254ec43b08312a6e3ad84f2953310244f7851a94eb17cc242840694c7041c0828968947f0b1451f4a5980ce0f641b54a578bda101a529c4c30859291e50f8406946726dc2ec4a2d850a0a0404f476b8ed6146a505c19f09e527e630e876b93f21daa4edc43714fd268e21b8a62933717c42c4861e92c7035c0a1892101fa03dc42188211292183444e895d0c9e22dc161864d126e067c0a18921056218044318a2d05a223cc18286b1886e292c53146ab8f321aaa2fec95d0c0e244c30488df028624844b1899b146617f44a446798cf21ac2344c68901212576303891311be282c53a860711be244c0a189db1241254628485328ce30c9c1b341438c0e237c4898a0b0c1219c4421895102862a720c5c18b0299050e3038143052a19c442189490566208406b8a9910c6268c479862914b2294c49646718c1a181c44e8a470ce222da371c7050dce290a36bc5630c0919ee03f825082870a4c33d860711be18244898951148e282c30687fd110216740f681fb00fe18c400e816d02de050c36b89490c9a071c04a80bd03b51b5e30382b3129119ee3038a47116e183444e88430ce32a6443189a311e62a6c4a4844512ba24dc159882101be0a241688a7d0e021c1433d86710dc61aac5218a57031119ce33986d692bb181c46f891314161824326895d153b29d4318473181221cc43cd86869537181c4964a998c0e2a3e1588948948f181c15689489347268c30388df1226282c523893f0b2e25245478a978bfe14a254ac96b04551b563cc86d4952707f414a4a91877214b2547c1fd1101268e30389a31291290606f8a629347181c523893f11be244c505860d113a29044d14a8b937e13ca542c28905a208245428a42948315744a2856910c6152415982ad0c06208445b828905a208242fd806704f22904542c9dd0451268e2cb89a30a4d291e3038a470ab229de5428948948f29dc30389491516291c21784310c0a2a3632689369517181c4a488df1226282c306889d0c12035c158886305660ab441088b705a2019c06f8a751086254431882950c9a078449b8279034e2a261158a87861225ae4b586d4948f181c4a48a47150b0ac44314a478c0e252419688df1226282c306889d1102167415982ad104222dc1688067148e193449b827915070f640d3836b06122a064b5871c94ff0f642794a7d858629f253bc60714ee2522394c729070d29f60ce830494ef17fc53b4a7b834e09e4033822b025229e636b878b0d5929de30382ad116e) (ReplayFast.packedGroup 6 0x202c06f88c70e021fc44b688c2810720b443288030f92020a587c1a7161929ce00c801b0e591f26168887310ea110c43b81a7088a29cc43687050e121aac069c6f10ebe2c32041c8030f92034c3268643010621923f4c2a30fd22242586c43300ce156c1ec8a6506d60ffc279408385120b4453987010e0a25b43558a4301062c34490892d126e25140d3843306aa2be406b8169134e289c2124b0d85a20a2452185b7020621d450e887a81070b44539870112da020c4404a7390ee1e2e0d3823f84f20c22041c5f905a20a242db82a10206080443a86090c16109c51384d902d205ac04c809301ae03a411f80830f160e2a506c0670ab609e45388a7304551e2e0ef81e110da1e2c43b40d38c62181c304860b12ba18140698b0d10c916860f0895881a7299c2b185a1076e0ec450683bf02de05ac07480d3029a289c213809306b601341b94b0d85b617e458686e70f6618ec26188750c62109c21189a706b205ac4e483bf0b412c362db810310ea18c4214842706b227242d083b1077e141c513816a9617193c21788db088a22aa46bc19f090e10cc46b89e895ff18c4304860b0b3a2b92578ca4313ba0892575c2e30bf20a242db89f505411b7617d86dd056a2bac40f860116112bae2178aeb15e2210444d80df0586067416883050e0a1aac532892b088a23c2578caf10c022c0a578c60115e12bee1688289033a29f438087030e0a1c244b6895f0d561d7c55d4af195fe0b44144819d14fa1c0438187050e1225b44af86ab0ebe037c532842f0c62181c304860b0b3a2aec00d801908a61c82575c88f118223d448f883505120b44161819d14fa2bac38087090c9a190c4b686ef135e1d7c48b8921091617e415c82a1057618e412d8579040604ec33746dd85f62bc415a8afb103e20143ff828905a20b0c5848643104217e413c8a2f0e0225b437789af0b6e0a8415d82b90c72081c1018139026e15e411986dd02112c2631886090c161674583c01b00321df257dcafb104e226c06f819d160619343218893113a10cc24382db04f20c2438087030e0a1c244b6897112be1aac3af81c9080a268c09484f3112e0c9c444805507a22244582c35506e52c0e31886090c161674580c01b0032278257dc28905a22bec4208aff0c9a190c41c8843034e10cc2fc827906121c04382896d135e1bc452185b70c7620dc41e810309862874212882f069e019c5244aff8c621824305859d15fb006c00c874895f70b4414480df033a29f4380870512da1aac5218a6515ea1fb4495894311e222fe57c8433117e24d257cca5502451fb606f819d05a229f438286ab14ca0a24380896d14861c243af870312be19343218af9157610cc49189310fda24da55dc0df0252048c02d806115f6121c279840507820c6c4fa8abb05412bee46488fd126e27d43f24af9833a037c47388e90866121c0c48af7957213b257ac60515e6250c2b188f095e718c4304860b12ba16742db801b0032040c3a9832508512bc64478813123e247441a828905a229f4380870512da26bc3788a43122a246c575864d0c86245c49085f90b6e18ec08184c3143a1094472834f15db019c21b8a4895d718c4304860b0b3a1e6e00d879a905b21cc4168aeb108e208c42f8aed15df0ab44244aed9002037c21782d1033a29f438187050e12257c355875f0252215c2228443109e216424384f306be1012575c82d10e621f44018a7b10172094217884d1016111443a49f5840e27d2574c74f07c12b9e15688829577176c55d4acf88ca198a416c82d159d2b9600d80190eed2b8e327864d11592b3e43e8a7b855a219a4f9c9f3115529b639b8757080a13cc19383d106f127d61018a6293e70b8c14489eb0252040c353896d1486287445849eb824a274c2db48df865e101246dc0df0c9e193445188ad090e067c4d188d787b2234e3558a9a919f176436a878691970f0c4c28352905b21cc4168825108a231e43e887f10ca200c14482d114fa10d4219870110da21dc4b6864d1187290c302856310f522fe32387ed129521364268824905b20b441288451006037c0ce886505120b4453e87010e0a25b43558a43024621d452a887a905b20b441248bb8aba2286295852910d70edc036482d905a21361618864905b2114401880b81be06743f8c7f105a221923f8c3050e0a1aac094806710d91fb62db87e9820628723f2c5f9054116e62dc853e8fc3214442589688fb309d42c289ce8fab185400d47c588d612d43e0c61500311ef63d78acf049e0ee420e47af87760edc20e479d85020a143ce47a38b12216a3cec2f1013e0514160479b80321e223ccc23704721bfc04f4797807a02023cac0190ec11e4e4f589f28f1710dc536401d8fd200723bfc7f90efd1df63de877c8eef1fd43bb47618fa21d823c4c7e111851d4e3f287528ea31fc43a847498f821d223a2c7ed0e891d0e3fe87428e6b1f1439a472d8f921cb2390c7d90e410e6e3ee839a864b014c19243198fa60c621adc3cb06b50d5e1e5835686b30f2c1ac46ff8fba1bfa1a9c3c306a50d461e1835086a70c741a94351863a0d421cdc7d50735006e00d839a802300441cd401980320e6a00ec8cb00391dfe46d801c8efb202c00e477791ae00723b0c8a100391d4e463801c8ea3234c00e4749905a00723a2c8cf00391d0e46f801c8e6b))) (q (q (ReplayFast.packedGroup 6 0x1ecc15d82b90c7618e4232857900050b36144864f0c8622dc54185f915c610cc452889f0f9e1bdc56882cd11b7236c06f8b0b090e27cc02a805b00c22bac4b686e714da1ecc2b186390b5622c2568c289150617e421988a5113e1f3c37c86fb0e2a2adc52185b7054222ac1a988b1020604141018665143a016c07088a3158f04a40e78a48956f1bac373875f0f6618ec31c84c7098a169c346866907be120c27946f7833e065c0d282cd0dee1a22541c5f9040e16bc150899d0c71295e1568806807700ec1f4c2fb0569022607c80e90eed020e44683e8807700ec44d887f05a20a2440f891f0112020c420819d01be29f4380870512da1aac5218a65125628ae4a188f10fdb158c272c4450c09020e3f6891f05a20a2440f8083085e1394521892b1286111422188f1126a28ac51ec06704f2156c5414a2b864e0cb449e855d03fa14aa272c4e5117f24d43c9c443125513964b6870105a21e2c40f408381120b44144881f121e243446c87f70106290c4958af51286019c21a86051392152449e832d04f22a0c49a850109861394268894a89cb0b441448a430bf216dc150820709ca1386385830881070b4440f896d0e02020c4a5878b126a1404268892a81071b9c3d982d10bf2020c31d893509861402044c2d10512207c0448841033a037c53e87010e0a25b43558a4314ca24ac4a188f1088a22fa044c7ed0c020b44144881f121e0224521892b128613844a58647126a069c219827906121c1438486ab0de21d7c58688f10ac60d5457c80d702de01ec026879289c30b441448a43128624ac48688d90fee17e42db82a10206081c50e88f109c209e42ad84e506121c044d78ab70c75139621a8067020e17e41688a2a89c318cc17d837d89b6195a0e7c6970d590226168881f12da1c04044894b0c8e1e2c49a40898dce1ecc4b687010dd219cc372895f0d820b4440f890d0fee17e431c863b039e020e37387b30bf20b4431d84c30c7225b438086eb0d5e1b94360814f0512207c48687f7034e10cc26384c5061224ac13b827101221a3436f86b701920afc2bc82330396295c3bf403b8076020c044888d111e20141be83e98fe22c0a1bec64d0c86224c44e81a70bf20b6c13c83090e021c14384896d12e226bc35586f10ebe072458688971112158c31c88910b462b62044c08910261fb4408837d0c0209e432188210bf2193440b880f0f7620241688ac70dca25b4373895f0e021ecc18486390c7606a40cc85af0b4e130c26284e509c21a443978815147a17fc1ce816902d6035c03d8405009a0fa4193832906f22032563c2790c8620842fc864d102e203c3dd82d10512290c2db82a11036040c1038203158e1ee43da89650dea1a6c18481a90332024434686df0d46040c40a8109143a032c40682bf0ab60f6411985770bb12b1e32188210c76130c213881486fb1fc4584408986fa02223f6c07d0f9303e40b7437d8c02190c32687c905a21b94374896d0dce1b044af86730e021ecc3f6837d0f1624da1bec2d10bf218e431d878b06f9295e0748169147b269c21340c9827e0324082812286fb0f1c16887e7039f09e42d785a7061206540d1867501221a3438786df0e9e0f84144837d08be119415f82330002080c0e78223044a019c08f811d0aae0ce420247ed8f16245a3e4c6430f92050c49047c985a20a24521864d0bf216dc150810304021f243f6878b05120b442fc82a1040e16dc0838103147a290c46488fd124624c450e827911d20c2403384350ab628ae0d1811315d61a34465832f0e9e0d9c38c871b135e257c31d840508be0f823f6c7010e0a1c244d786ab0de21d7c31c863b0b46130c3f681a7084e249c58685410ac6239a463c3d7139d230e2ac8ad08fdb193421389228f93245c48a891b034e09e450e830911ca1c043828067086e26bc378863b14921b7626183c9869e1092044c6310c0e1824305895d0b0216742cc83c90fe2022436e43c985a20f341e483cb0a0609e447f81a706121c044b685b702062b72044c5f905a2006400d874504f2155c04483250bf20a242db8a430542040c3a987510402110c216854709b202642df46dd8c0a152436e83cd0796108c47d46dd8bf20b4400c801b04f22bcc044c6e912da1b9c34d87010f661764184863b07a2069c26185030039020e01d8083104e22344478805033a037c36e87f10c9a190c449889d090e10cc16d827906121c0438187050e1225b44af86ab0ebe2aec2f08a56810700ec14482d1010620243dd88110ffe1b74161801f0fe2190c41085f904f228bc380896d0dde26bc2db82a1057618ec0be80cb040628aa041c03b01061804321864d05a20a243e486dd003e02243f688391086069c13c83090e021c14384896d0d561bc43af8a430b6e2c3441b883d02062874417408985a20a243ef88c111ea20d449082c314fa17e4380896d0dde26bc2db8aeb05420ae431c81050112080c416c5791017002436f82328f9323dc3f68832810700ec3e4842f10160bec1e783cd0792026c04e88f71066140c17b80828f9300ec3e4880b8dba1fc631886090c16167400847c985f60f3c1e6809b013a23dc4198ac711fe0bdc21980838c822bea01dc0830f9203e40b7803b05291f2643287c91006190c326882510e62bec40588c68f93200c1688289109a2094439819d14fa) (ReplayFast.packedGroup 6 0x20ac4e74ba1853608a25cfc6bd16c62b944e74b9d84e20b741814b9b8e521c541a84b998ece257c19a81e514812e5e1448a42972b0b8c31c4b9387d6100a5c8c7fb11ba273a5c7c7e71192273a5c6c27703460c2a5c5c197020e049a395c5a70c71125e3958496971305e415d4b87907203a407c801c83af1b840eb82be970b123c5c1c58d0c392e0613d80ab0bb12dfe18f831b08052df65a6833896c314345b04b7b8abe14a25bccb1f1696273a5bbc86f0f8e21a44e740a58c1602925bac28905c60a841008a4512552dce15089f505452dc602d81e50455073611581cd04512dbe5ad854096db0b841514ac9965a2b242c586bc8b07162c2c185190e5e19b41f680db08111cc6398834696d7243c00d801100321dfa3cdc8f70f352da63058b078c1220440088b0696cf182430582cc833701840cd8128815f02bc4334b6584f2219a5b1c2eb05d21a225b0c1e30a392d7e07480f913c12d7603081a302512c1e40886090c162c1a5adc20103c2089257fc5d915fe0f7c3444b3d85860684182474783da294400d43a7967a101c1d3874696b30894011822896af03a407c877c8b53198433286890b521ca259fc289167d2d5623b84ec96a7143c29b4b51808e01140934b4f87820f1c2eb43a187420e7c2024b4d80b600bc11543a7880e0e9c20447478cd21d1c24c4b4b863e0c6c2044b498abe2c42169c19505a60c125a3c6610e960f825a2c17502ee048a5a1c27703460c2259ec3eb08be101a331c1a516790b9e232866282ef05f4173417582ea05dc31d41ad8d8606b2331c0cb0cc52d061e383c50c6d2cfe18f83210dc12cf6030827b07be1a1a59dc4c705cd2cd60f1850d07f21b8257fc5d90ba20f5c57f42e585ca2b962d7863895932cb429283330d7900ce001884710aa218442f80330c62182430580a50b3a2112052c853166900ce400884b0f862144327864d0c86212442c8863014a208c30085ff108a2b2442d8ae50bea035c0194ae590a605a40b78a0100fe01f439a81490c120062019c8510f86212c40080a5104617e421982d10bde215c0818033109e0f6419685550852109c1a784c306c62b9431d4b398b461502019c5f9006617a421489fb069e21742a58b330b561ed434c8532959307f42cc8a968bdf16dc4e98188806717e41688289006621742848b330bde1eca019c5f906aa00cc19384090e6e25b44d782a10f9318e41008ac880670dd41b880bb009a00cc3e440a58bf2069c21982d105120b0c06f848714fa1c04381870912da1bbc4d786bb0ebe0a8415c863b0c72056c24584f304ba15e40528aba8d9b17e41688289060a1c044b686ef135e16dc15082b905762ccc31d8639020a041c12e81d308ca04fc10786cd0d6d2cde0fe8844966b004400d80190e692cce16a803a966316ac2fb8636965f13c42e4863c965b160c285851c96570fac23b84069653169c2c185d085cf0b9c31d4b278ebe1b62592c2250402150204cc09901260a1a591c9b50ba11e6e008879a96430b5453e42cd914e0b32579c43515e52bf60088afc963f011c022812493d3037c24389e90d52257c5354b1d834e067441c4b0f84f2069c58783088f1b1d7c27640d387b2175c3c787870f1a19e40694b1b8866037c2438406963315742944101802e003c0804b0f8e121d7c38286f10d562c3a58bc53f0a8a09b42df4b15844a2c4e100854496230d54522853f04da16fc109857d03b214a2585c47709061cba584c5810b461742581c2d506062c063d6803a87a70f6c1e98aba95ff169c35e4ae38d2e1a6c2ec85d70b02168c293853f064e0d3c1b1403b8bee16ac31c40038076000c5714af98bf608242a68af895f71bc43c34af98a1214da57ac44514cd2bce2ac832d14812b9637887b295c7251c4f9c2ad1169000e01d800315ce2262322c0111601000e01d8003116627cc17189490c8a2b724f9c9f315bb2b4443e4ad580222b92568c90b0fe22bfa563c0910d1a1b7c35b8233027e0afa4f9c91d13e6207255dc4c5098e273a55bc061034a04a2539c0670ab608aa4f9c8b30c8a25242fc8651126624243f988d5051221f43148ab7107e235c4778a73090e067c54184330bf21a9c39b875713e6122c27684f30dce13143d986390b4e131c1ef89ce956f182c304890b06262adc14981fb02de01fc5724ab792160a54528801b011129ce4b689af148616dc31d89291282040c261872694af04a4091806114c5000e01d800314ad292602d8226819b0fb408280cc93e710cc26d819f1575236e0088a728f2b0fb420346f78c9e190c45b4003855a000c43342cd8036006400887608193193c43340038192000c32786431429000e064864f000622a2064c2ad015f182c318859d0b2a229c3f8801b0f29000e3278ae30c86227c4528433116e17e4166800311b60a2454188a5113e1f3c41480c9148616dc45588b102062874451806707b21bdc13d89f314ca035c0b4816f026a01c415d86c1015d27ce35386ad0dde1a2c15d807115a91bde03385b7020e10cc57588cb01c22b1a064c5f908660a2437286eb0dce2adc36086af0f661adc15d863b02f61194064400385122a0c2fc88a50f9e067c0cb81a50d1a024434886b70dbe1c5c0018a430b6e22ac1a988b10206041408b8a1d1146292438c86ef135e0aec31d8465027d000e37286e70d82)) (q (ReplayFast.packedGroup 6 0x18144e2cc13108e190c50889c4983317cc219889b112622443268bdc982f304c423847f0bc2176c21a84371132223c449889117ba193432386531136227444185f104f2225407e81f1104e14a4164857f05b628bc30c8701099e25b44b08aa898270ac444c494f929e298a5f5c88d09422faa327c9ff10c911fe44c8bfd11320acc4028899055a220c23f82db182d11fe23f88970c9e223c44c82ad110609e46098893034e17842ed8b0f06122224380896d0fd1305e327888f0be6050c44d447f8c9e223c2f9889b11320ab44418c131126069c2ee847f01a6305c444496f948625bc184447f8aa209e42d5847e982f17d444a88990be6226c44e864315ea2242069c55104f2069c06985ab0285305615988989827193c44788990bea22542f9889b18231934607c88d0c1618246028645095a18c2606c55900ce302e1158a79024d2ff615888468c9f22643278c010835193e44c8bfd112a17c444d888d0c9e113c19d84190942301e304864498070acc40249c584f21784184870112da27145218896938b17842ed87e88c9f0c9c44c8bfd112a17c444d89c5112622246038c03083211d42aa8c0b0c9e190c441889d05620b6c1598847100a28f621b8a3c98170f643028565055a0acc4238883100a019c0d3843706d613cc3aec6970eb9302613c8a72980f22645fe87cd06b2224421e8423085210640c783b506920034159810c980b22342c885970c8925ae4b5822897fb2ff414a4c039132300621e889097ff25c429b4bfd83fa219254aca9506152fae259864497cf0b640cc830497731a6c3834a478be6037c2498a4717552bde21e842295e71c4c1a84a3b8bea0cb42ac8a6b13de1492518c6ab0251265e3af8778868f0d1c4c2c2b110c113ae2218abc892316ac55e894a868f17fc1a3447f8bee082416d83090a6a1a643834347868e24f42b388f109221b641a3893d0ace23c4033855d1286152415688b504f22f9a1a3c549121a23643fb83471286158c47884910eda11fc3a08679132d11fe19684350bea037c202840915e611fc2f481e515ed12463578996868f144c10b84eb0a9214c42b789f3041217ec229835d09220ccc19a83270a12136c06f890d11b21fdc0ce82791476078c28c8733068e24ac4c286d104520154030811b17d614dc29a834f0b560dcc518894b07c6183c5b5473384f208242fd86a70d5a25b44b88673129e08a40308a63054a0a9c5f782d90d110d1e52b819b0246253c2d6810512e219b43c18733068e174a51dc279041217ec2848a3b0da21b544b887050a6a2ee44954491892227cc4958509121a23643fb819d04f217ec10489850da21c041148b71023601845dc853517d71dec37682a5054e2fbc5f54bb98b4616ac4a5830909a22ee24c2c2090bf625b44b881c90a6e252c1a78abc8923243446c87f7055a22d40ce82790a12037c2fd8209130a1014248847f17fa14d429b85a517352ff62fa877b0ee61b6c3b38b99044a2bde28d81e30b05265e5ec89f28f1b1abc3af8af7024513ae49a84eb127a159c2b488f111ae2182275c0df126a067c24386030866152448687f70bea13ac43089e911e2158c4a185090bf608244c28b1b0bda24ac4cb82090bf614242148427069e130c29b878d0ef1261610485fb0e6e1d044b88679129e14dc091819b020e26141a844eb88661fe42b6856511e20d641ec8a6b0e821cec33c875b024613ac08184c3084a24aa5fdc5e916352fe60c1810c97ef1a643744bf5882e1064020834897e7106c1da841897e3016c06e812897df0a2c146866097db03dc14a4be99352189a469c80515ce234c5f4889297d70b6416b868897d309e42a485ff0c06140428383d117921b443c185d90b1222542b3855d1112225c0338be7841208a25e4c4c3135e2244268889d05b617e431d48d3911e10cc24281a710ca2f2444a856703fa22244ac83d911a629925f2c6ab0eb52f26447854917922f944448563112d2f962848589034e121421982790be6222c442861d0f3e1eac54f89710cf207840f281e3129e256452b4bbb92ce1e9c30f4a378be2162451b4b3583c2088a1fcc431090a17cc31087a50ed21cec3cf832d0ab229ac5ed8bbb0806163c2c385ed0bca0fb41fc872f166a07943364be38be6037c2498bbf17552f862a2853f17bf09b41094bdd8886181239cc4090e7204925edc32d0ab2146c2f484028aef0aec06582b9057615dc09f86b90e5d2f6606f819d14c92eee2f983eb08fa2eec3104bd78c8e110c56d486b8a8a14fc2dd8213001e076458c886b0a552ed641e80f917692f563238a6897a703a414a4bd18be610cc2428bbf0c392f3e1e083c3169e2bec1b44bcd8d2e1cf24d2c27913492f2e21983df034a276209bc137032605624e8c5d90ba20f7c1eb89d0979310cc2c4855700ce0cb42f9848507b22f1e30e836b0de21e925e2c43314e925f62f9848512f92f0e14482e314862f064ce803a85c30b8416f866a946f0b1413c8a36977f1e9439d8404977b0ee40b74bbb8f4a1cec2014bb9859e19025c7c8fd171d2ede474835512452ed641e80e90ea10456101811505492ece1f0863a97630d4c1b44baf82e605f42764bad81f203a43c4429185220fb434a4bab858e263a5d4c17302492e9e285851a949f0a245274b6d8512041c5b64ba58e5214343324ba38f7e) (ReplayFast.packedGroup 6 0x13444484141911622143e58c0300ce12043b1872305b622741b9814104521b643578bc914622d34093486b90d62242518cc03022622445868a309793300c5328b4d834e2244518c89310d7110c39cc6470c090a5e60180e1065e04941b38c1902060d3c51841418d66222c44287cb1806019c24087410e460b6c44e82d907e20d7410b80831136000c104820305360a5c44b841f024a1a9c35686731812050433081e5169a22541b3834f10d505061f680cd080e1184249814089030b6416b86790db6234c11481cd03460a6c3448125083f036c070866086e7300c041889b00061f2c442888b0a920dcc44b85630aba222444a80670b1209e420f82d705b212044138aa711261ce44478435065a2bec1ea83dd0d122f2433c86db045207345b8829b0cc2307e06d812497930cb43a0876f17b62e9c5d0c47d139d2bee2ec8afb06d52a9e13c8067086e069c1ec85d90f1e234e33c86db1742049a39cc44d1395120613c819d05922fa44d28481092a1c0c38389750d36305c2ec83dd139d107e1b9889704f2020c44d855d112a162460185631112019c2a48003110a222c553822916e2107c38187050e0e257c3b389750d561a6c2ec83d907ba224c4fa8739111e11344e588270592187a39cc0831136162460180670222000c1f8843517b6049c23a819111a5107e6018373112e158c44480670a9209e45538229040e157444a8b71039a020c44d80030f9622144458b4306060c244cc89f5059206544498603104e1a2420f86611396223c21a80db07da1ce24e5c0fd13952a9e1b9889704f2020c44d855d112a16242a48c030da21b543828787061226642ec819111260f442ff8603179214123e6cbef05490dce1b985310f9a0d6410b856f1122300c088860310ca07f4399c7e905290dce13c82090bf6152460180831136000c3e5888511160d742b388950b12142454f81e103ca078c3998c1f05ae0b641b986e90f4e2a9c1528bef0c3e1a2417f806118430a5406b8120954f08242fd810514c61984030871304520d445534c1f8106226c2b388950b1209e42a48c030006307444e83730e0e1e9c18489990c3a0644449847517ae22421b9c567112a1424041889b0b1209e410485fb0a92000c33989670d321a6c114851b0a6e176402a8327069e0f443018372983b00ec2d58b22983725d43694a198c42187c1d584790e5126de30e89b7143128ce13b81a90615034e16d80d30b5609e44d046279466189a60cc42f0106226c2028891090a110c4494c178b0a187a3ecc7d90c3d30562d785a7139d304e4d7863a979b067c4c14b15979a0daa57fc61d0f4213a24a8c54b0bee16ac4a84ae18a962b82423c61f05b625ea327c1e10529107e193832d111e113407e84ab083d18d652e806c838b0f642784083838a224c15688830106190c44e86010c9e0b6c15882b3108e20145878a3d086e223c193863501ae106a3f4c4290846063c067810c8c9f2ff43f48557112a020c2ff864e8fd3222404186010bfe190c44e82ad1106071444980030f962214445889105620acc423880504f2069c2fc82db06121c0438187050e0e25b44b889af12be1b5434d81c91826225c60a8b110fd2223c44a8a23051610cc58a8b710c72131c26285830b5e2bfa60ac42915ee063c26c810d0942033c20c4c1386aa00ec44b4c118b9218e2607c9bf09e127be58c89ef0a4d301e4dc840297d70b7413a830896bf2aec465832b06c52b8e2508418918f0f7c46345238bd2148a508c5ed0bca2dca4f7c04300d9020e0418bfc93c326fc184462d87b2156c2eb40838106284444744bd889e1b5a041c4bd10ca18b404144bd87e20ab44418279038a224c3e58885111618c44f084750c16050c41384bd05b617e40d0839d06121c04384896d12e226bc3af81c90c7218ec44b88910b4e16bc55d87ed07be222421884f28a671dc429949e1911a18c425284b9180d271628d89ef080507160e2864d010621920e2c1c5111a12b424e86450b2a219223fc6db14e50716326888d0c62182c30484ad0c89034e13c82db0dc628ba001c899138a223c2f985f5113622546088899055a2b8c4498beb138a223c2fa88950be611fc0698b5f104e278440288991826211c0e2800311ae12f444483b5180b159c2934beb938a223c2fa88950be6226c6028ae3938a223c2f9860b11352786069847f01ea039c4f049c581a611fc07680ff13c1034e44c89c50f9a034c44d85f1112a15742b383591112304c42385f3111e11fc07b880500ce03f441380d7055a220c164819d134a1c143558129024210bc0818a3188522242069c9c50bfe271460988471422223c2fa88950aba159c44b8889181e224c15982ad100a034c4414a1190ca2844041859517d52846318860917d527164e28c151009271644c8a111826211c23f80d7138a226c2f985f1111e225414980fd055a209c29588830592067419f89a511121c140338a30938b2844609884708fe035c44882ad11062b8c3268643112622740d38635138a222231ac1a704f2019c1ec855b02521ab4355869b0e0a1d6c2eb83090c6a13c2571cc13108e09e423f80d70c0a2f7421e84451126223c44481a70bea0f64069855b14ca225444b8ae30d59284644c8c19111e305c444842f08fe03f44138a11113617c444a81f113ed28461568883033a)))) (q (q (ReplayFast.packedGroup 6 0x261a4f2c19f090e279406f8a6e97ff08442a04bfd864e14aa1edc3db035213ca5ddc14702d92eae195833112ad2e96020806c962320ec07c8b108f4310dc1ec87a08a6714cc2e74b7d828e03525a9c41b08320ed41a44b4d858e20a23d0c19f091a13cc3d08622952316245dd8a90966b1dc42e842dd8bee0b742da8638853b162414e4b118e8a03a441d4acd8be62b3257ec3b706992b9e43f864311012b4e20c841701da0c8a548c5f10b122762536c5f916c61a24263863a93b314242a5851c92d316244b449938be62eaa4b4c61d0bee16ac3cf8971113314242a58534912b205448a88938866248a448c1a71109222e19685550bae1e144af8767148120ce4198afc911310e42548bf4910f242c2c8859715a92216033843702511f2e306861716d509ae134826b03bd1ce61df8a908e23161c30f470f881217a428d447b88f61314276450b8a162e9232ec5ab0a690cde32e870f066d13de44c800380062ff2231c43d08310dce0d3830a8673110c27587390aca15b41ac429d8a9630720e4c207040625a20a0cbe5024d04560c7810c8107040c1a7842880072b9c041889b06e6050444481c905b622745a18893022a223c227800308ea123441380fd0831000e0e482db113a0dcc601814111120454447844f04f22d0c44981a70106226c446800308360cec443400380060a4c07e8827112a0a5e1648be8822b300c1b981411112072416d889d1686224c0d382d905ae020c44d80030f96222c219848513261a243488711022a17942fd829d1122225c22283550672049c02a837706ea0f441938c0713b1045613c87cb1116072416c82d713261a4438b88850106226c60183730282222416d889d1686224c0d38689052e1c4427b84850866000c4488351088a0ce4569805500b604540c48a5714da040c14d897113f6225c2a88b52822b045420f43398eaa121421981a70d521aac4af89750eb62d3427984cb07ae118c595861d080603842c4833895a7111460187cb110a049c09481030536107c4fd88970aa2143c469877b0a6d264e6018373028222240e482db113a2d0c4498433034e020c44d827700c22f2c3b1867911a6049c2a88103112e287444845cb966a0a5227bcc0306e6050444481c905b622745a1889305b20b5c041889b00061f2c442888b0dd61d7c5e581a708661214375875f09e62d3437486730dca25d44af86890e2209e41eb861d0b1216142e586bd16fa118c2014297886617b41458bef083e016c4c98bc4839305044448373039222745a18893052e111444841c989ee05044448b1115a600ec4d681c8962313dc0a088890dce1ecc01d8ad2852f0a5c4478c03086609e414b888f09ee050444483731806020c44d8003110a222c0d3848513321c0438187050e1225b44af86d50ebe2f2c4ec83d116220384508840311220c9c1aa8379112e01541048551045122562c085890a522252588c297111e300c041889b034e10cc24289990e121e344484297828222241b98c030106226c001844f052e22745a18893034e09e4184870312ea2c4407e8827091a0b243104b118006106420d8475067e225431fc5890c390a5e44885f90c7e13dc0a08889089e0d5444b842702060a5a31fc4c309ee0504444863f15a72b4c44b463f89ee0dcc601814111120d3c2fd82090c7e22745a18893034e09e42a8896f133217ac5ff87008c7f17ec31d87b90f6a1bb434c81c889ef050444483731806044444884450c0a18fc44e8b1109ee2bdc5538bc98fd213d420c4b118bf21ec45e4863a89ef223c31f889d0bf2020c44d821711220dcc60181411112111430280030ece108c21484c3020618ec3dc87b70dda1d7c15382a3169a08242f58893112e13dc5888371112a0c9c2c485570a352d360d38b4c8c7f22441b98c0302822224222808311362d0c44981a704f20c24384875f0c7e223c5a68bc98986108a31fc4450c0a18fc57b4b4d886612142764b4388a61ce2591cbef0d110a5e10482970075050613c8140936718ec4d984ec954f10f457b84290fd2063c20c886b88d21362338c58703c6255a0a0c55b02810a5e4ce82a68283300c03383730106226c0a0842f086a10dc447889111262f74323889d0bf20b6c14b82010412225c33883030592272c413467185b617e41b98701135e2c8a0a0c141111e300433882db113a300c1b98083113618143238893154e16042c4889513022192338c141111e300c03383730ce217e4448886b113919c60a0888f1806019c1b98671112221ae21e86050c8e224c0d38a3d13320c9c382841b0d56035c094467185f60dcc60180670282223c44e82970412225c338820110d61ee4591cb390c7121ae03386790db604942d08c088ce3020c44e8103112210f421484270c0a0d3c26186570c7613d43db84170d3a19c214bcc030452120436886d5020626bc38288910c7626642618aa911250506601806706e622144458141161e224c435889d0bf22c8c11484810da21b4c36c86d512da26bc4af86af0d3a1c141508639052e2d0c14585af14c52c8e2fc8083113608041048897164616042c4889510ca07f458c4b2396722c36591863894631ec43b3851a890308a44ee82a68283300c033808311361f2c442888b059e0b5c16d82d9113a12043b1878f02821a241ee8bcb0bae224c2d186470c82) (q (ReplayFast.packedGroup 6 0x119e0b9817d09c1030644c8211074e314400786170472315462d8017119a1fac48c81ed049209440ef826f0b022bf4100826101320a1c05080b90182184c625893f0f261f5416085f9073a04d414a80f1021a0ad461982a1054e17b42334c338be61b944b686e712ea1c043d9861d061218e423e81751829119e40c85f912321fac4668107124a2c1462488eb18662c340338aa9182a08a4261847d08ce1b62579c4530ac60de244ccc55047200543cec79d0df10e9e11c8c55074e1be60f68248874f003c00a86170472315462d8c5105062bf462989470b021e7412383a710c209fc0a282c1030a1f2c248c3bb02d50e9e45a893d123e08e4007814f042e0a5406b80f1103e0e9c57984910df202e40264491916a0e9c10b889912861424104849095e70b6c507489983be098414380b918cd1be62fd892b128611141aa8563131912462fa88b5074e2bcc2ab826f0452018402a8c6503ca085c46c890d056e072c37c86e50dd21bac3b386990d5e146c1938c67128622644a785ab0312252c248893498cf077c13082870182319a37cc06100aa155c10b88b504de236448687f7063e0a84153828d14c6045c08d866504aa24ac37c828705960304180870112ca25c4204894f064e2c144a14af384de155c63281e506ba23643fb86d112da25c463489430a1208242fd8a430a6e2fbc5794c698da61d9c368896d0aae085c0ef820104c20a1c05c80c118c6146c1938c67960a24aa632c1df0402089436886d312da1d9c28e8c638bd6178c150428384723154141426584ca16fa619c81911d624644978b0f10b52c162228b04850707b41284211842230ca13fc015156a0a0c13f4c61849e09242c081e10a39317e49d8589128d31761048968853b216c431829d10b9316e0f78c4f04a1296e0f7859b14b5316613c885898af31242aa885a989f164c6274c558c2e01fc3ea4c538b3a165400d4c5183da262a627c59b0035313662685570aa224e2626c85b0a962172625c239002a09ac124879d05f131262ab855b11d5311e2c48524988b0cec25a841681f70d0407d841a9887079402f833104561b4c36c87670d3a14942e18364988321f43238880987f176c30f4c3d916e191c4564bb1878e1a24330827916b11f9617187e49733113c4a64ab181c22e623cac0db0f2913a626286370b8613a2543c48508092a160d28061024d27ce4ba86348ff3039c0dc8ab08f270b6c49f470b8e1625fa388c7110c3e18842c78479139d1b0e36181aa874f23c43c989350ab609e4033843507e224343fb88d90922252c16d85f90ff206540d1819d13e60e9c10386910d121c5c543832f041223c42ad806712862a1453986db0e460d4c1b34a8793ea2fbc09289d305452a160f0801f03ca22ec49e43a78bf208a436886d312da26bc4af82a10bc217b451186390b4e0e9a4f9c0db01c2044c54247f98ab609e4033843506122a1c3828209040e080c35586f10252049c070841f14c61c4c1ee8bb08f272c3c16d82d11872252a248c9f30c8e1fe424888f1125610d45ee833909a2110c2a4886100ce09e461d8c3d0aba24f41968abd069e0d9c39186130db6226c3c98a72987b250c1ac85fb0412109408184808923191c22984910c092a160e484808f271e4c15688b50562218413c82ad116a191c16882b3103e23c4158886100ce18142a481e1150a250c61f8841033a0d1c61e891f0e0a24ac35584d1084e040c090861101ae183c5f98b6a987f191c30282b317a624ac26884270846043429d818d0c8112462a4845317aa158c2b6893d12862184309889b05a208242fd85090512290c3748699092130f60ce82c30601124629a8537069e12444954c3b85a230e630984f6986f14242fc82090a9a14dc3bd87750dda1ecc61aca23148530ce0f48ab2973f049c4e982a6950f2a1c114400d88461fa40c78b53001a04325cdc2b3103d10262fa87410ede10242d085209673080459c4b158bf22e7a1d3cb4b074d1f6618e8b9a8c8b0c7458a40cd81b603322a1c6130c1e1844322405180a2014c2a1458384fa1f6228bc5170b052e7e5a08b9e93a32d3c4e843a7878a0e9a5cdc3c5173516a61e385a896eb17e45ba4ac98bea2b22591c04516452eae18d8baa87a70f141e9470f8bea1c3a31ac5f30c390d2e31a834a982b0f1c60a48c78782231a508c5f10c3d072602481c8863f0c7c508440d8bf610325edc5f517b52aee1e28aba962b0f1458a4a918be22a424b4c5f112d1279621a89e4866f0c6c19b4b9192222e425d1c83117452eb610b80328fc31f0c3f04b85858e2a92465c5f31709033614680cc8f23164c3c847118be21c42025c04b11952d5e07e8bac91b703c45ab488d90e2236a322c88d0c892b564858ad48f9718543e5479787721e5a1adc05306b50d6602983588f2307bc3c84c3182de05a403e81470e85301e4898011180d2c8e0308b22985f04945ae8b2380b62c8a3b8c7710a7130b63b28520839f073c0934c2b81760132614c33f0835309e5258122984b16043114c238936129c00d4c1985662082603c913003600643a14c038e0a0c22600c3ad07cd2d7e2ca8630962b13145cd4aff8aaa0f6421b85890c3a2bfc3d287a70f52131c378869b0ebe173c27985a70b5e06945af49ef8a7e2c5c1c7857d13dd0d5e029835694df2c54201498792ea) (ReplayFast.packedGroup 6 0x2b52079c475091a1064079883e8fe3126c3f846dd82061b7253cc4a509722b520fac5810a5207d443e4a598fd2106a516c60f136d092615f822f0491289e25989b883cf0cfc50d81e70b22165c50840b182d205b40c180b1038d285e21d8c448fe3129c21c87f10022006419284229423004400c801b0ea526e600c8011003600724dbc3450686258e1cd89538032006c191452f8686166c297491380960d9a487c5fb10b9150e24285429217013c0298428920f245c258883491ff23fc61e4903927e191c49748ff8ca6192449b48fb91f62a344a548fb8c86191c49a48f79242190c48f48e38c1e006245fca17045122f6193843714b1229e0d38c0f060900360068428822b0454211489989e6117c26548718286258c3158419124102e62ed8aa48013002405c4031801200c20a2c0090289030600480c090a7002462948118012313a3f8c00918450e9e00483a68e8f00243a340118012004200cc00900311f9600487f08f8b00243e247c180121f023eec0091459006e004801a85e30024178409f8012027a3edc00912a511b60b3816f08da05323eaca27084d1e760918ab903891e6620b804108311bfe25084b315a9150e2a18bc48df315942ae885a8d9315942b1884e8d8f10ec4a646c58c12182c56a4683807a1ce403645df8aae14722a7cad1095a127424ac60915a9124645f894688cf247441f84b7128d1126222842a879f247c42084b509462daa1e5c92b08c6247a1c9c49106110e4601285de8047008c2ef43898b0a2c5217cc3d90a9e12142f989b68013242c158800910a509ae2c686228013002448542118b1a125431141d183920a920aac2c9134905461048ae0812f05540a884ec801321c41e58009121e190c4898097120e02765e1809b8c1a13da04bc3cb0bfe09aa004c2ad114e09e410b88bd0fb6027417c851308ce241c10a85510412025c069891304220c0c380870512da1b54521822516b20a2c14681d100121b2204bc1fd0fba0e4404d809707260e2416482c5106613dc5e98a9301f21bfc3cc81de85f30ab445383cb0c3609e404b8217013a0a1c3ee839101360e4c1c489030b3e16242f88a3f09ee0f3c16488330bfe09ac4838a9f03c20a545e982f8879f17c42c481e912260844181870312ea28421e5c68311fe0f2c47d43cd83c22a521e5c2ad114e0f2c1e683cf15ee23dc36284450892238c4088b0f059e190416d89128d8b0f2c1e684228d070f2c1e688fb0886108a2f3c5f3065a16242018543943e1872109c1dd042513860c8803289232ee42eb44678aba09aa108c38904210d7e1688b3c85f3092c07c8798853b06a4348428384120a7a13fc2890fc909ae1e583cf0a7d0846168854283d328bc0d5c9770c3d05ce1468105054902e625c84a5003501de4dc8a6a80d3114c22183568063003c30b823918aa316c62883a706be0e740c28145042222640f480311092212c3e1885b10aa07b4124825103be0a54137858115fa0ec410089df01ae091c40080a10172184c43185f905b630cc63182a10bda215c582884f18ae0cb421a8a9880630d7c0a281e904d60a0c1d8800f0c2e08e462a8c5b18a22bf42c08211113207b412481df048e0a54137820101720acc06b80311152201c2ab81ab11462c14455403198aa0d7c0a281e904d60a0c1dd823903da09241088899048e02f40b58135052a035c15980b90142077c100826f0762003c30b8c5b18a22bf41ce83a70396053c2ab806905b60b5c16c8613104223743fd891112421a2434180770062298c3308173019a0fb44798737178a2bcc49b403183ca2d6419a805b00621b62135c1451132185c11c8c5518b6030445741e9828a2264108835f18aa08e40f6824904a2091c1dd80bd05f205ba0c2c5f30be224620a2c015047231543ce835f002a08e462a829d08ce061413581e904fe09440a2849084d709ac14e4467956a09aa14ec467074e185c11c8c5518b60b04309814504fe212443182db0df209bc14e4467842e08e462a81ed0492077c204c26104290e0e2c48a9e86c312144b4435f8c2e1f52135c1ed0472077c135821480d3184c03442f981e20ad2153c5570be2079419a8c46853f0a9c2f3829e80d322641088c55047201a40f682478492024e0ef8261050d01a600786170472315462d8c5115fa0e9c06088990422025404982f90faa0b041ce83bb076204d437c80a10396091c05e80b903be05bc10080688357019c21a832d04521b4c4af87670e1d05ce0338435045229e4092406981ae162413c85570be2053c1c186e50dd21bac4b686e712be1d9c4ba86730d361c043d9861d04522d645a785d90ba20c24273804500d205cc59485f90b5e18ec0ba84c308be2e3c27f8c15085e2d2c460417381ae237449080f108fa20840ca85a9051a0fb43494069808a045c0b981ab0d8a1b1c33f868d00d216bc1b0835f0e1e24821c1c58904f2155c2f885310706230449088f50bf22c3407882a70b5e0ad4409846714c624540258b05188623921c1cc6304f2155c1c185e50bf210221c1cc6301ae162413c85570be20a8415385ed008e1024586846709c20f1c2d7831b07061a3428d80f10e9e1d9440489af17a22eca204c0f110420ad44968b0511e60cb4033843508121b6c11444e1808e09e458683c70b5e119c60a868908fa2fbc30e8c1b16b1))) (q (q (ReplayFast.packedGroup 6 0x2a3451786a104ae031c34485ed17de29d401684028a471da439d85230805031e15080c7054528e62638c3c8d470c2460884f282132b5c08446a183520c2405684f280bf0abc02f40c7944e031c20386a30d41031e51380c702121a8e351868d04ba18e2513c3c7078a18f250dc5f104f216240f449ad85b626b202fc2b300be24ca25dc16702d201fc30b84ba93c32a8c52145dd88c6106c19f835915ee10a40c7886a8a3f147c2ee852480bf0acc02f88b28e231e7c31046ff8be21c4202fc2b300bd15de4b68a3915720a0a097c567143504b60d082c90609039607b8bed18a207ec3bb814701aa04b42bb405f9252217c37f805f025e03944a385f112e703dc635893a88af25b44d782a301e72ae431d40e5928e0b6c14e883f01e627844b9863b0986039427b82c50c421e7c4b684e281cb0b6c4f0893b01ee1fcc46a890902220394212898b0c4231a43cf87ab08561b6c4a0854d08ad0a760d0848d05391f264fd83550f91219643f82c510c91bfe02f812f01ee10642c8c6090dfd038e2ae81d9162e164458c4097886217cc242863b0f621edc4af80e30ebe025c5354a2596022cf2501c1e113b126c660a86388d4b09f418487050de22892350c3ed0211161e2188a7e87b717cc24282db08621a84372875907b6161c30e87a50e761da45ed4587898e13141e285870b1e2aec39782070d4a0a8414f828d021126b62d5855100762f044d6840c8d4310c42ac80e28b4330d413f44e38b6e040c21342dd8196202a11fc3570265017e159805f1165087e1048ade80e7082413f405f90be01cc629893b00be04bc16d891d0fe62354088892905ba10c4477823f0e0225b460984c3098e10ac10f894087f307b450142dd9252247424382db0fe6235411f87010e061c244b6895f0ebe26c426184c7043e250421588ef0ab22b2c2d08a6a847f0b6c11f407380be0b6c48e81a1047e1c044d7896d0e0e1fcc46a8909022224a41fc843111de2d244a08a3914860a0c26284c709c60a3431c82dd021216c435086a30d4a1cbc5f7868d00e609dc02c868a87f3017c16d891d090e06841838947047e1c0c4af887d03fa2a4c06b83f9080908fe0d0823e87f30c9c622405f907e017c494408383fa21f202fc85f01e20b6c0978111123a020c4a384850be6278449d89730c76130c02f8ac1084a17cc24287f311aa242431083f90f3e10ac4774425858a13dc43e8295006210924b9c9470f621f664ba8c5f0c39020e078812f13c2020c2618ac1052a21f4500842583f61dda02fc4c7098a130c629893b123a1fcc46a82db128208242a6850900be087c37286e90ece1a6429a85370b62193c28e852107521f6210fc5090a9a08245218283051a040c08484250d420d3c5f7853712e62f7a041cc5312760b6c48e87f311aa03c40888a271282020c4778c350c1a13dc52a85b681070b6c61a832d0ab210c416d87f311aa313c3dc87b10f6e2594071869d0c1a13dc13f85b70106087a627c2db0c75289e16d854d0a1228e461b8765144e0d443898bdf17de290c61ac6e70f6618ea5efc1e51869289e16d805f8c9e017a4f0c0f118d510ae4d7896d06aa10ac3e4c10309431f2414f410b815213ca072c0e5021511462508a26825f1144097443f887e24a24bcc27913c20712223c55f13fd04be09782b3116504be09782b310bd04be159812e860f17cc14ec2c912f106660cc829c825f24a4097883f123a0b6c2178447060e23ba37ec6fd0a812a360238049053d04be0978451887e11444944a5f8c12182c4db841c89cf00f41a441338aba04ca085c10b16f9087e1b38363043e139c184469f91963052071c32d12be2b2c535840303c607941f686670d3e038a097c2b3025e24ca0ecc5450a7e07645ef445792e225b416d8209148628e4141840d05160a340be85b502121a843518c6f0cc104be159812e82672f842a2800f03b222ea097c8b3025e217a098c1fb052904be09781330262115c48e88ef18d624ec546887d0fe62354484829503f607b43bb80d502920fe44a3860914f2297c00c4a8d90fa0a540fd81ed0eee2df406a84f702920b144a3860914f22a3261ac3350a4128e64b689af1869017e2a9890911aa1fcc48e893b18a60cb428485210eca1dbc4b68971135e1b6c521840d14720a2c1468a230b6a017c0328c4e98a7314c48e4c6f8d1a09dc5ac4c6d83fe07c43bb4c6b952621f2634cb530086106a633c9af16613196008806c98b7249c62ac27916052d5611781de83cf157c0f341b7898a2d520d7c1af036d314e2fa893a989f1984263868898970bfc2764c458b3214b2621c75303f621d2565c32d0ece257c5658a6a987b06642764bbd81ce03d43bb43079266121c45981a104f229fc3b18965060e0b241618b898136251a4f7c55d13dd2a6e4b283028aef185430b8ad5096a2ef420e4377971215da01bc5e50bb60c9c01b840306ee1cec1e88a9a942703f45094c33808214aa611c60f0c22006a60dc5930a59303e318859d16d12f162fc894a9773166c2c98ad497670b4427b4b8f867a14aa5a5c2d704ea0c0a0dbc1b7013d26a60d089a901712c56008801900361d12077c0ef01ca1dda57ec52d0b36164c56a849b082d1c36386868095c326fc1854ab584f218b2555c5f915552a962fc88b6953f17e44964a998bf22082546c16f00fe) (ReplayFast.packedGroup 6 0x8ac368896d135e1282200c7010e0a25b44d786d50942046c11543f790b221dc4d6893118b2232447e82490322068c0ca840108920c0c38087030e0a25b436a83f6889320e43f388fd0c3618e42d7868d0df60b2c15b8033094a12e430489b88803232447e87b90f621bb436d83f794e623a4223892f0aae2ac41d4c22504562dcc1038b22851f038406d811d0226072414f89dd044509264d689310fce232447e83090e021c0c382896d135e1d9c35586d514e623a4223892f0bea155c558822504562cb4103820300c2295c20f8b7301b61a242f58a230cca13242ef852107521ca20ebc0071265042e24380df05aa069c219810b14f907561ec89e48217042c054c7090ebe069c291406b944e0e44536405d8866069c18487090ebe2b5c0db87050d562d4438089af0a2228e42768587098601744258a7480bb26bc4d689b1118a22e402e88d0800f0b6c054806500d6001c042857a827f069c55b8277010f1aac6014085810e022c04281a7086609f418487010e0a26bc3558639166618ec2d384c3027e04a40918ab700c6040c158884f10ba112442b413f8dde11dc241848701c2036c1fb8401167e2c2c39486650d720a3c09f81d680bb1114215400780be0194054806b08ee120c243847503aa15ec002c1a70866017412487010e061c1437789af12be1aac5138b3b0c720b945a885a7182a2de4002800713d909260d3861b06122fac1378279056209222e4c82b01d203e418c4249856e00cc3e18823108a212c4288161051217bc083810501d203e453a868d0e6a1ee435b81ed0dea04fc1244231845e0afa02ec1a708660ac402e87010e0a1bbc4d786ab144e2cec31c82e516a226c42d38005000e0a24563405d834e10cc1848beb04f21f0c422884b10a20a242f78107020a280453a88570206273c346866b0f721adc33c86f5027e04a415f82310cca007c02e8735109e035422287d484eb208c422803101d203e439a41d580ca02a403584770906069c219840103aa0c243808705135e1aac5a8857b167e29d20eac2b108020fdc0708477090615ec13a827910a21f0c425828914ea1ee43d886ed0d2a16dc15081d514c515ee306800280d715ec035410b8e0a1c24355875f021604a22bdc433034e144613e83df15160c22035c1a7086626fc3068003034e29e418484331366131c26283c50af614443ab87630eb226bc33c895f0c7204a420282570cd619fc012c31b004a09e460a832900d5144615881a70c1a15ec0018a79034e10cc35185ef0f721ec4082867912be14440948025080915ee00181a714f22c8418484331366131c26283c501c2036c158857b0eae25b437789af0c72095c34682790d6e1f8409f828904fe074c15f457b8866069c06d80e1000629e4288c4f3061226cc26384c5078a09d413c8ad70b92173434887e110961a8c39785110f6208c42bd4a7988661c0438187050e121bbc4d7895f0d561d7c5a8852301be036c31c89b3098e13141e285af15ae169c53a800716fe27b62f08ac68a4710cc27981b70e021c0c38289af12be1aac29149bf808e01140248b9e9117069c350c4c713651966422882303f62df439a452388662d4420283a1063629d21c8cbef16e502a616d83a3107e121c03280df1212069c21980a90f721ec43db89650cf2257c3af830917d604a42028a390d42161c13c839081530e8c41f848700ca037c3f988d5034e10cc29187050e121aac3af8129036e28e42798ad70c7202a460a4523907e2c8404d43a38cb221f4568860914f10e7e1cf83a30a451a964df83048c570c2413e8ac0833318ac5d6406580be205c61a82b110020194217889508622ad4406406580be205c61a82db13da121c3ff87bb1012203c03280d711b603e45658819033220344d6881b0ac631bc3048b168333155c13c847709060f64196888b0b5e16ac2d38b0b0e52066438a897915760d4c3524acb842e07c44d6881b01c631bc45d406580be205c61a82db13da11dc2418475188a2064032880d052a26b4638881a80cb155c13c8217102e1eec404861b07b21834019819112f20c241c984c70e0a305436a8065045527b661a805f102e27b42178895086220341588ab5956a295652a8800956b0ac440089ad1036158c1aa81d9052928ee4d6881a93db30d402f8c6b13da035c61a805f102e1eec404834b103228ec4068815088a29564d6881b18de1fa251dca3b0b1629521a5c05f156a085c4d6881b0aba14ac020834b1692205255ac05f187927b661a805f102e312c6358295135a206c40c82170f7620244f6858b14aa2034637856303b129562ab82790bea2b2c38187590f0a1ec435083031472295460a8ab493db26b440d88190aae09e44f6880d18e331bc638856309ca2052638c2170bfe07624f6c5f507b22b2c4f64c6f86aa2052625cc3500be312c635c2b11001312e61a805f188b30f44d6881b163216644014c3d83fa200a61ac05f1039304e2c68c14982316741664a758c7229d431d4bdb90722c745e0c493060d16ce2d98728965f016c0944b0187d60fb409f4adf8666101256bc48307ae13ca560c3091362131c5974a75898e3052535c4c50c7529562628c4b0c7517b62b3852880bf0acc02f8948818f26bc01d402d890a17cc31087a90ebe28e43d2873b16fe0b6c3cf89af0c72289c3d5896512da)) (q (ReplayFast.packedGroup 6 0x1d441d1c34b073f2eec03f86170f810d2e24f84af0f810c1e16d88d1120a09e42f98a1b145e07a449c87010e0616344b686ef12ea21ec310847d0442008e0118002844320f40a28bb5152508760ce8bc084372f6452589a484330b244d281f792ee042a0f5c87d027f07ec0f68776821717cc164898e815311f43104097812e07cc0f581f70e59025e42281fb03da1cd2042c32d125d001e100827e800b00144998005000e0196158885880bb068c3444007800a001c499402f92da26bc13f8b390c71001e00381e1052a017406b8005005e24d443b863305f60fc400381e105b6017c40b8217000602140a78b8718b226b44988009175a064418487010e0a25b435585b714ca040c0328922810b0a2410b8839163a316453e896f0e021c14491893112da1aac2db8bd90206019650e88e880bb0014017860d126900be002863305f6001c0f082db00be205c5ed814f005e2e1c14a402f85f618cc02f8005102e0b6c5ed814f0be621dc46487e711fa00c400182c5005d008e1448064800f001431982fb07e2001c49a802300060b1402f881705b62f6c0a785f311921f9c47e802f851201743cf802f12da080c13f405d8c42187c247847d00ba01de380896d0dde01961bb85b680bb0b1410b8c59060500be14482c50f3e1eac4b686ef135e25942db8a4f16da0ae415d863b0c722e34065802d8af21194563402583e214a2011c63305f60fc4002805f102e0b6c003893517b6053c43b8031170e0a540fd801d0a4611d41f880050c660bec003805f102e0b6c49a8bdb10ee053c0188b87052a07ec00e814709760644002887705f618cc02f8005102e0b6c1f88007126a2f6c018814f170e2a4c49785f304f20c2438189750c7d0016011863305f600b40028947074620fa011c023005a00140858b8880470194002c05d03c20a5401782b100ee0094001810b0b9a214442587c3005a218416d805d05f618cc02f83f101ae0014011402580ee0b6c158802f00ba078414a80d704ea214442587c30866121c44580238866069c28880a917d619d433e83091366131401187570ec61d644d7867912be18e409480250809008e0d384330a2202a45f5858715ae18ac3dc8679004604a2017c05d03c20a5403b802f000610cc0d382db00ba035c3c587010e0a25b4355827f043604a2017c02f056e15ea017c07705b600b402e81e10fee23644868085000625640d384330cfe06dc09f802f09060f6c4cc8221043204a44e9827e810b00b403b82db11b21fdc02e81e105f618cc02f829501ae00bc23a8487073e2102017c433027e069c04b80a90252266435386a912da26bc4af85b3005e101203bc2fb0c66017c1588801005a0b6c02e81e100ee1ffc04282950006207c13c81e107e2236c10e83090322200c5d6800982ca129400488530476094210ec289150626b440d88090f761c04382896d135e1bc42db827f167618e431d81030402087410d88150b46169c2628a1d0a8e231c406834f08620da2042c2fb0c66017c01680770ffe01740f0829511b60e9c4014077856201740f0829501ae121c0d082fb0c66017c400802d103e0fc41a5881900ee203440a844514a9001623a808508ee120c002407780ee161a0ebc307108100f601e806c805b17cc02e81e1005a075c16d829d12fa0b1427b85ef814e0a5212ec089107d075e21984850be6078415882db053a25f41628003052a035c13a813f01521e2a016c63305f6017c40e861b05f618cc02f83f10562200416d802c814f21f41fb883e812f10cc09f822101522662032c2fb0c6630d202ec63305f60fc40eb805d05620b6c2f7405d85b618cc17d83f103ae0174158809680bb18cc17d83f103ae25f416284f7086612140d389b3098e17cc14e82b100ba09d44118845052a00c40fd86590e6a040c06280650eae1d8c4b689af12ca19e4151829f0c720c2409381890516097405380e10fc1019631982fb07e2075c1588433090a069c02e897d058a13dc42285f3053a09d4549885b109626fc032405d8c660bec1f881d70562121413c805c8bdf075c003809710c224ac2f78b0f135a28aa33fc1a708661d5c3b1896d135e259433c8999097216ca2f7c0070cad17365b6899d16750f6e21987010e0a0f6c35584b88b6709dc138806a873f21fc018839f00620a540fd877f0a47051c0588b7c8973038459743db935e25b45b9806b051a0a2c31c86650b65025e02f880105b6001c0eb802d80be207c32b802d112a10c41ed402d902a17cc14e87ff0f76202401682c51006000c01888db1526206404b83db901a1fb451d409787b6156404b43f7806202220ebc05f000e0b6c0eb439f81d20c1e07c877e849300c446d41d7903a10cc0d387f3128e12142f9897d060e0b1443e84f7107e00c40448a931276075c3ec875883af235424285f300cb13cc03289b3098a14442c48a75140e1872032c5f30b1e0e7c557400780be019400381d707ee0b6c1588248894304ec107844987c21c7c367424990ee216406f819d18b20c2438286ab14ca0924224889487ef075c16d82b1000e019402f83f6889323a438087050daa1124081811b0446082450e8930889326bc4b6828312622edc25044478da21b4c4b68ab107211006613830887ef216443b8c59135a24c41fb843511d22edc223892f0aae10041848119023e) (ReplayFast.packedGroup 6 0xacc62480050c9a1eec404880f101a206416d860d100a008c16187ff100612c46074145853e0a2c107411f8dda040c1414119977601fc3e04117907a051443d40c185662052048cc630a6d001e0488007060e001426d863307e20b6c060893d02321c04382896d135e1b5408f811700062dd431d823f09861244271411f90c2078460488f1169224aa08cc93d0222218413c8309032206744208119006621fc24f84af03fa2dac2c98b188233210449e8117052607fc0f8877f028e059c0b483bd0f95045e49e855d163214ac1db87ca8183001c002830710c2024416d827909b603041848701063225b44d780030b6e18ec08184c30922109c49540c1800e21842ab85f50182024416d811104f2243446c87f707e206440ce81950346046437286e90dd61b9c4af87670ce61ecc5b8811703c6075c001803305ca11d4344841f0cc20fb414885150815045e2ab827916e21abc0d181950bea0a3c1158225022e047c10381c9185e1a241f687950d26118456441198aae243446c87f70596000c52785b715d61a2408c844716e10b2e2ab890d11b21fdc15b81d707421b444d782cb0c721bec2d7868c87432dc41d441d79082078414a887f074e075a060c0070c660c1c430809105b609e41f883030e0a1b5437880c1127a15744958b4911e227bc21a855b00ce30241a781e117fa0d9a060c27906061c1436a8701135e1bbc4b688d90fee155c5b880c10632000c1448b6d04fe16dc15d863b04060414567431981822104383869b04f2155c59487050daa2dc438089af12da243446c87f70632162c43f83a703ae0a540f081fb044a08ac3bf820300c203145b981c90cca288c264872883af210407481d6863709e418187050daa155c5b886f10e0225b421a8067065a0dac2e183dd13422dca18cc8410e0a1b5413c855716e21c1c34d890d11b217442ec85a310fe0e9c10c88f10ac62c940f0829517a6075a10cc5570bea1c0c3b3870112da0cb41ee851b0bd62dca060c7050d5600145ec88f108a61c044d7896d0f9224aa048c0071735011658c8b090a81008e144827906061c04381870712da1bbc4d787670d362ca413f8a4f0b6e0ae415d86390c76080c0bb84650196008c2c5866e804729c42ec81e507ba0f542d44007860e19d4011800505b608744118007058a21140018275008e0e8c04b400785b608742f98531008a001c2c08b371631001e2ae861f0f3e25b44d788450c7207f42d180470a82001c0014045843a21443e185f30f46216c30f879f0f561e944b686ef135e25943b4863906060c142d785c704fa065404886cf008a011c001805184fe0a2415c81d3041d011e13a8294808b078404b851d0a4a031428683350fc1008e13c802307820f1c5a083db0f6a15242ab869b1202175443785811301008e33a821904f20c1c16d8023058a000c023855d008a16042938b19004a07840fe804305261cb44128617028e0144184819102ce05a41de86151119014610c870500a21b54604404587e218cc2ae8219008a03040fe8a93163214ac2cd8593008201b458b8b4900a60c62060c55b0c660302028c55d0c660fc438089af0c72168c02880c103fa2a4c58c852b0b36164c020806d16920c6641b8a1100622f4c1ca40c190da2d2443a40458a26086413c85f3000a136c58685a30b4e16bc29f854104020114184819503460c64465861d08fa2ddc5d180c103fa2a4c5e980f906490c663d587a50f4e1b6c39d869b04520e842ec4045961a16bc38087030e0a1c1c4b689af12ea1b5434d863b119608a42ec8045094a05f414f40478432001418c8589008d0c6641d887900622c4414a81fb07461d12023c21904f217cc2ab8b0d0b4e16bc35c86c31196187423a847d06360c240c8819503462e8c18c869f008e01140248480863300c42e4829502d207ec0a383188637155c2f987010e0625b43b3831b151a09e42ab85f3161a16bc361861d08fa232c2d386b70e511b0e2ab8279000a136c3d587a50f4e259436d873b0ed21a6c18485d9032a0e8411480490d460c6e18d83210a351ae62ab82790be621a43e386a31196187423e87290e5e1adc184819503461a4235bc5570be61c04381896d0ece0a9c5b08665020a0a3415146a38f3e1eac4b689650db60c245b8819503460e443444023843209e42f983030e021c0c382896d0dde26bc4ba86d50c72232c60b861f0c42168c2e085810b1211f431588cd10f21ca4011883b119a1fac0188b11052a07840fd822504561d14101805b018a1992034c06913dd0e86022811f023a0e84252467f8566203a33ac6750cfb0acc40046758be60c1c00282db056618fa32cc147069605a2055c61d04f22c342d7879f0f561e9c4d789650db61a6c18485d902ea02ac3618045009208a231fc63f058a0b2440187ff000600c446d829503f60e8c3be463f84f20c0c38087030e0a26bc4ba86d50c72187c2d185810b12170440c862b8aba2dbc58c4307860e173643089ad12850c1e183885d10a2212c3e185f30566200416d803b043a1ee43d889650ece25d442285b3058a000c13a8a93052a1e8c501885a8b67232c16d85f3145e2d2c1828621182e09f40ca8ba08af7094c1288237050d129603080670e610f6e5a089b5169d0c1e00282b3135a206c10c883d060e0b1443d8003028b05145da829503f6))))) (q (q (q (ReplayFast.packedGroup 6 0x1ffa1d0c7c50a4508c625187c0841b1ee43d8896512ea28cc5f38b9d0dfd052662880fd0be2205c30d863305f609e450d85570b1228ec32b82c5097a2014406829507b207ec2ec877d0f0a261c291413f8566052409f820b9526200a09fc2b30562200407e87ff05920b6c3198a9904f228bc09f8a3b0e0217844ea855d12da168c37e414985660ac440088190be204fe16d8633153218fc51d40a58be217dc05240ab81fe03b43be40898cb204fa03ec58f0a35014609a82308047052403e86330372217c2fc80050156008c41f887d0a9e18a40f9829500a21824305808904ca1d1a028c1f3052a18243058089092a2ffa011c0ab0a6217e400284db05b6008c0a483a109ee0a2453e82c30e0225b437789af16da0aec172863b0276112402840ab837217e416d80230292217c48488d50fe601f44a083a3107e0ea421a83d509ee2ccc3dc87b512ca1bb434c80ab10fa16dc5b6827f03e62f4c105820d14c61a4400f87170eee0d44250895112750ea603e814903720e8c41f85f9000a250426d82db0046217c48488d50fe6186c1f8845509ee0a2459987b90f622594376895f015621f42db8b6d04fe07cc5e9820b041a298c344801f01c21c743bb84a118a624ec2a58509066a1a541d4840507d6162c24c44a183e618242cc860b0a521256116874688ab06e41d1814910be0f561ea887c874706e44a082db00460e8427b8b330f5a29f21d0c60d00f9083e49481b98bf2001a0cac5f9000905262fc8023042e0e82077c29518662282059c589086a179c247820e80fb17e40ca40238bf2008c0ca8007000a207441f81b9096221f4078816f02d2280403f807d0292125203ec0ef00f9008e01180070745008e00384a109ee0b6c161827906061c0414486ef057208bc0ca80b30aae008a059c14f127621f40fe85990a5a094412580b30f2d008e16d84a109ee0b0c13c83030e0226bc31d84c3000e26b44a0890911aa1fcc40e8005004623bc22a842b125112964d78ae482f726bc4b6817b02f2288c15141d7944e13240be82a3053e0a2c31c803b0b4e075a250c60d03290e8e1d1885e892309e454d41a983521442228c5f908a1087e2fd821e874f181c1d3420f8bea083a240c5f115fd10ae2fc842a88c30ba4541445185c61682190c3210a15111e16489a8883f00c461844018bea2f7a10fc54d043d05462fb815087ef17c462340b9859202e21edc4a908a10e9e438895c84fb0d7462b42678772139a109c26704250656003802d805a251a055c1a304fa0c22016c3a705b608740558217000e23543f9890907b613dc16282890d9a06540d183f712da1bbc016827f03a60ae21fbc7010f3e16ca016c28912da1bbc4d785b705760ae431d863905ca041401643db85b6001c43e83a7043a02ac1eac1f30bdd0ea601d850914610e9e055800707470abc40e40ab800e251c05583a18222001c1f440ab800e217c13c80ab000e0b6c1d0831b858a0b2418d43a1800e242446a85f306061c04381896d0dde25d408588cb0c3e188418d847d05120ddc15140ab8be6001c00284db121224ec62f881d0aae286c16282c910fa13dc41f83f7037200c416d80ab08ea1fe403ec16f00fa1dda18ec1fd008d0c6e43e84f7014e2a4a18cc9ad10ad0b2e29488a10b36164c008423f833a037c200420f886a0cb42aa870f0a36036c070850a83af1af4365820e828b169c60a86bd020e1b2c0a282a280bb065402e40a58b56162430f879f135e0b6c31c40078562075c00280070c9a1834001823f0586208c42284b105222d7c052423f800a001c0eb860d00060b5411f84db07e20a241658a7d0e0225b437789af16da09fc15c82bb16660b9431d81d309410b2e088861b10461b3425884e0847f19f40ebc005000e19340eb8a69000e001432681d708a61b5c11f8c4d0c1a000c16a831905860b2c25886310c12182c2c08279183a21ec14887e510a600643a84319800a193422986d706320b5413c8c5506061fbc46887010e0a1c1c144896d0dde1b5434d8a8305720aec13f85b716e22ca40e982dc8633315449c423f800e001432681d708a61b5c11f43078566206a10cc2b31005075e0eb8005000e0864147c64d0c660fc41838069051e034c47643078c9a0c64306884d09621824318860b0b2e2232147c3f10c661934034860d00060a3c18384b10c1218c430585970032004400d827916061d4218cc59903fa0a4429686090c163192183cc551079086600280070c9a0864183860d00060b0c417886d09620a443f2863116be182c42980190e410c1e13c88eb0fae22e462481d7000a001c26d82db145e1c04382896d0dde26bc36a8b710c1a000c1448b6d04fe16dc31d82bb040604142328b46843331240eb8005000e193410c83070c1a000c161883b10f212c41488b5f0c162c52183c27905b6001451787010c1a25b44d780030b6e18ec08184c31552249210cc219065a17d416d8067086a044400280070c9a186c1f88279179e183400182c3059612c40198631032216041848a0d15f61c040f283dd12da2cfc57542cb909a0a44304860b10650a46256859d0c610a3e5ec8a4b1641086619682db00ce10d413c8303179e1c0c3828ab10de20dac1b3831d06360862034c0691391075e00280070c9a0fc40eb8225047f0acc51d4225847e110c4e441d7800e) (q (ReplayFast.packedGroup 6 0x187c31085750756117c32f87290d7a16bc0eb803b0b8a304c2e085c30d021c5402e80630d0e0d4c0128365005201e2285c05f12fe0c14499819d107e10e44e5442581ca24a210ec0ff01da1dda012c05f033a0014072894711de1fd414e861f0c4224cc2c084750872105c28e8419064e009406b85490242040c2148427069e130c1b285c30c79022621a8a650972036c336407788fa0fac566400581ca251c48488d500be24ec2f880891266069c12682db0bf20a74002887d107e24740f980fd07aa2f4c27b842500ee1314385408981ca017c04484f705aa008c48e85f9125210e4079821c80ef0a2416282d50be2211c182858f00ed08764e58701164220fa044c0e5049a017c4a3893b0be2087448e808907aa12861648c5f108d087616d805f128e08741ea424d81ca017c0a4c11107d1022643e8191033a20fc05380891315039615880e50292017c1268861126a23c40888633178a001c16d891f092b2a9c1a78510849b0394495414985620394011891f089a093402f863310c22f1416d892b135a250c4e48149139613dc42080f30929039615880e4882b03fc076801c81cb0394250824d00be044431982fb082a149427b850b154e14541ac45a192fe00bc380450b8c660bec42b85150a15149608886330a4a2a9c1ac855d0c2a185c4db841b0a9f0a4c29545258c660bec18c85158cae2722224c44911cd105607284a1049a017c21e8357082a13dc42b850b0aba076429584130529142e16282d5124625fc380896d172e249a20ac43d06ae142c2ae853f03b214a420a852a8a1710f418cc319124d10562be83a38c2e26da18ec44d15ee2f245ee41498c2a052427a87f081cb0ac4250824d00be0c7427b82d5089a039420a885d0aba00bc38083a2892b1c0453e441585aa00ec3dc896507472c8424a40e5858a03941d1402f8bf200ba022c2790aba019c2ad804518110e8e162844d0c660d64555841504f228bc380896d0b6e040c21483a2882b0b141ac820908a2142c62d4045845207841008044863b1284126805f0a2a0b2420a8117135a0c7220ac44d0aba10544e588248a2b113428a855d082a2114072c2790bf2039220ac1fd152614ac20a81488a2b18cc555851510ba16ac16d86390f722594182819d063b0c74422451584f226b4476887b00ce156c0fe8a93145e03fc07687050ea21b5411c88be8a17130c57b44a1849a142c27b82c5056206e425088548a170ac425884e383722152264ca9f000e2452258c1b909420b24439883500622d5c54944a184f217e406980e51235115e250841887530c9c20b433187820f0c264424d849a261402f811107520cc4126800d069e0b6c3198bc511e224f422b85111269125e2f082a288af23c42ac805f00ce0b6c21e89cb108209e40ce83090e021c1436a887f181208a40f0820101e613dc14a80ff01da2acc3bf40f3935e25b407985b6866309344954087810e049a126c24d06620ea449288eb00be04443198793001a0d3c22b8511125d115e2fc88eb00be019c21e89cb107631240ce82c9134a09e43808705152a115c35586d503c208a414c8c2086630ac442d424d8752017c24b82c509ee093408882c905f60ac44118275008e025c0a38c6901aa11343e280b0849b125c16284f705920ea402f84e3087a142c2588111001a0d3c21e890b105e2c7441c87bf1056209441880670ab210dc28a826f066211d423184170f321474149823904990cc60338559086e145413b82710bf20b6c44589b30d12130c2138103024e1a9c356896d0d2e0cc41c8451d8f322b4a28ac5f905b62664380870508ae1aac36a8127053208a2288c27915da2a044cc450b887a17c44e58c4905b617e43df882b104a20c42c48279161a16bc351861d08ea118c20b879901da099c1a48749076e07b411c825089c70b2408884e309cf0bec43a88370062262c07e83a11885138e164844d09c3272c41b44c989e21d741b444a1882e1e640758322892f0ea402f8a1b094210f424b82b10be2216416d829d104612c607e8c691315125e21e85f10562125a250ca1b08a9126622685f1092f1e8c423819d092b272c41144558562215a006c43d0019112621b892287530ac402f83a908910cc61988366889306e4472891f12322154224891707b209f42c48279119e30221d4c2b100be0ea40dc844983c2247c48c88550be2162413c8873143628fc164888f106a0a5421fc03116ad0ea626d85f9000e23d446088e5123e246442a827d0be2162460486d10da626bc3b38975165a0fdc30f861d06560b2424b845f189d083e1078914849b099c1a483b70499010e0218322874709e4072892683d3074c12c866e8293185430b813f936e105a072c2db0aba28bc380870512da26bc36a86390b46150410082a10bc207a42c085c10c55017e011813f123a20744ef843f12e618cc17d85f900be03dc07289c3128d039650d82c5059221f427b80e5107d04fe1598813056604fc40f814907462b8c20c84b3160d0e8e15983a282930acc0a48817027e207c158880101fa1ffc0d082db0c662a6413c83090e0225b44d783a305b6183440285b70c762ae440a4149856604fc40f844d0c9a12a43188b69076e105a09fc2b30562200409f81491032186c31982fb1476195c4e483a3887a20520a4c81705b617c414e88030292) (ReplayFast.packedGroup 6 0x1f22023c007000a114c32686d70092114c25486090c16009e3cc84170676258a003c05f004e2184002804d088a044431982fb008e2f1416d8007123e2a9c1a7835500c6250c069893c808f009c002804d00be0444011891f02921732013c0a5000a013431982fb004e018c02b82c5059213dc0718823008e09d450b80970462118a071c00500be04443198aa706aa0d3c22280e301fa285c07d898b08c6106c0f084a3064e0b6c08f811710f200c43e08744822f17c408b411f90f600c43e08750822f153428485771859038e41d883d05b6034e61b8af909861dec08f842680c7195c57a4057800a013402f81110c6611140528027154e0d5402b806310b2216c41182db0be20a7202bc633000a013422280a500be04440138aa706aa2aac07e846308ea015c05dc1a705b60c1438587010e06130c4b68975084e2a8c4b0406380be2c74031883d05b6038a031c633017624bc3c9893900c604b205dc05f163a17c416d8305053a1c042bb8930804f0bec3198005009a1114052805f0222009c164804901760d544fd84230fd2269c0c7886b016102ee0dc8834809318cc555800700922152013c05f000a013422280a50372215447a87df1182245c0d382db0bf20c1438587010e061c1438384c3098e25b44d789750d5610ac31c891b0b6a16c41418a43020a17841458aa31646286424484dd09be04a43328abb004e09dc34540a5800a0134222805f0222029416282c909ee02ec4e58823135a052408b40bb814a008c16284f710aa12c405d40a5800a013402f811101a602940a4c56306aa0c72052c005009a034c0528445027f159c614829313ed038e2bb89cc81a706e4002804d0c662154069891b169202ee2fc80e2809b001431982fb004a02ec0268657097901360028025089e02ec02f811106b624ac0a4804d027d052602f8111058a0b2427384f6827f24ac42b89250c662a7c16d85f1000a0d7402f88f9118a1f8c4918927041a069c385897f0c72211c38085b10b1e25c43228af881770014012844f017604fc51a8293185104fe09f8025125600142278148827f017c012813f10c2126442d413f9256286c49240bb80be04440028025089e0d6c0a9813f009b159c19f837506e202ec61480ff0099054e2e681498592138209fc5cd014b04fc42d80a510b904fe0698a1b1271038e0028453000e21544d6891b0dae09e416d88c10fbe23d402f8111030a24642c48a1b0aae21cc51f8b0d059213dc2d788350d4600c430e8b5708ea0a540fd87890cb22eec27d81bd00fe01341a68af280d306e402440638aee1c0202bc859125e24c42f882db0aee1c42015c2b110a90016034802b000a017c031814905b617e402b893b01c607e430684f716421c04079860b110e0a54209852c80af00ac0318149042e04fc49988ef12121fcc46a805f02a613dc43e81f300ae05164c5883e80af0a242fc82db086e069c1618b210e021c14384896d0dde26bc378875f0b6e09fc15c863b0c7211ec08281d304b215e45d583d3101628942458555028a015c1b541538c1a0012071c3f10c36038a0a4c02b027e065448e413f800a01a40158023123a12a421c8417027e182430589b6827f017c0158005004624740348439139620fc25484170fea1474319888904ce0e3c1db860d09ee0b5453e8701135e00ec4a0887d03da094412981dd04ca1504116857281c720fc23380fd14bd01a6015892880c7017c0158148805b1594302402b856200ac002802d0372215421e82db00be284c306882309ee075c53e402d805600b40028063087a017c16d81110c66284c034860d09ee2a9c1ac855d13fe21dc42685a080d310f425480e280c7017c002802d00d20b6c31980630372245c13c855b07b214440d38393069e16ac4f7891a80d318cc3268069051e01264d6891a805b00b402f800505b600ac02481b910aa183427b843d1426208c161884f10b210dc0d3827d07b229f445387050e12130c378875f084629fc1a7847507520d8a024c4430c9a04fc271402d80be00ac16d8005005a183427b8c4902a610f4509804911d220bc59e81d78e0203962fc80f2809310f450981110c66125413c8067163a0c2438286d50452012449788c910720b0c07241539892018c033802304f224643ef88c1122e26640d3843707b228f43838a8912f20e4c19585190d36131c2628a29182900b601582db000a017c30684f708861934016813f911212a44e38416805b06e432684db1892018c48c87df11820394161802c81cb0a24230827900ce28bc38087050e0e25b437786d50d3616dc15c82bb16e2073459482dc80c7008c472402b800a018c01540e38c12182c09f406386ae18cc071831880570b6c002805f11ce215c0318449041e019c624802b1316078413c8a89034e248a03cc601083100ae0338b1d04f22a2418480870e021c1438489af0d561b543af8a27025208a401588c513ea0f743438923106e054c27940638c9a21d4304860b05222842016c9070c621824305879b0b3a21ca014c9ad124d009631984c8800b039412684250bf20b6c4a38005063600b448e850b0e0225b44d786390b4600942f082a1040226ac01d8940804b039416d89470bf2001418d805f084a0934016891d0a161c044d786390c761c1437886ab0e0625d44b68709042e23bc48487f311aa))) (q (q (ReplayFast.packedGroup 6 0x47444d828912560526430864707e22f7426884eb0a920d3c0a4893d0416250c3f688f10c2210d4033832d0c1e2aa45b58103095e058c0c88bd6823b21fc01881170efe018e1a58062818f031c2f981e707e2047441b81cf03ba20e20e7c21709d60524309883b04f213dc2c48a3e823b031c0f3811d039e011610b85f300be077446488fd18b2088418185310e021c0c382870712da25d436a86f10d36305c04b80a50e521c541a98223086a0112111c8e9176e11142b180858852040c589829e808b019c2ad8045010a0d9a110c2170be6232447e87e718b224c4181855104121c04381870512da25d436a8a43182e025c0528b59051a0a2c4ab41cf83ba248a08ec0c7042e079c02f83f10c8e073c13c83030e021c0c4b68975023a0a244cd8a43124a249c5ea8224839f079c0638613039e13da105ca4317ee2be20e7c3f1042e191c275814900a62f742a484d1088617cc02f802304f20c0c38087030e0e25b44ba869b182e025c052862113362d3c23a88cd17ae13f4144838703221f6c1e88a430f020954266839282c7073c1b341498c8e2f541128358823b184c00140c7818e079c1588822818f079c063842f086610d422a80650c8e2f7426884eb0d920ac442e835917aa0dbc42d850509fa2a440b1864e818f079c22a80c703ba0192063c5f303ce017c32380c70c262f7427584f705621f0c4288289041625b4377811d0e0625d405280971336187c1bb86f9121e0a8a08ec28900be21443e1820b0dde0aec1a7854909a2110c32385f3060a0c0c1698b4b0322052402e8bd70a0a1e94359847507a20dbc3788b01159a213c08e8368841f25ec30f420d89221eaa105c5f300be1c043cf830305a605220f3c94700be25f44998c3900be0444144860f0c2217cc1f882fb107e2b54257887d022e01fc0f3861f0b02317c0fe819514a2228411682b483cf1e7c3d586ef12ca0aec530830483bb017c4be4149812e02942c1405f8046052402f81d78286252a0e9c56d09c906e60118142808f011c14a419583fa278a0aec7870ba50526168814882a70fac203414980be042a08fc48702b1042e3038613113503ee47c810a81772ee443e405f9766017c01186131221017e2f9802305f6044405d82fd05fe0b2407d84db0866184c30a86171102210c603803100fe045c3a180e9028e2f4c02f8a930a46059c0f0893f075e0ed40c181c7016e02a60818613022202a44a4810f181a23cc58283831289045e07c813081f702ec16482cf0046184c30a861701f61ff449b88811086301c3ed8031046e0b040ae8147052a07ec1c5410b918a1f8c4e740bb804602ec0c8819d034e03ee30986150c2e24dc4408843180e00c4257807f083e05ac06880f90e85031e3e988d510960ce446240bb818e02ec381830b05b2008c15b811705da008c3098a7681c721f4158884481a707dc18540bb92ea042a054c0a90175031e16b82d9004603ec08b80a90176034c2f980c7014e038c13c830b0e0625d40528c17012e2ddc4e78ba300621722071c023086610bc05480bb0be62e3403082770e061c144ba86ab0daa048414d8229044615240f086050aae154448180e3188221da071c2211632160430f40c7804602a405d80d30be6031c13c830b0e0625d40528c17012e038a063cb8d00c209dc38286ab0daa031c09040fb81a6008c05480bb01f617cc13c830b0e061c144af89750d56029460b809716f103ee5ae8a4b1719034e16c8023015202ec06983fd01f61eac4b28279061503ee2f9862081a7008c05480bb056e034c3d589650cf20c2c5a882ec81a7025c06980fa822f184c3fd40fb814a17cc0118c1701c7184c5c840d38be6008c05480bb171a1c0c4ba80d307fa1882069c02301ae02a405d8b8d0e0a1b5413b80611542031e14d85ca8177184c43140a985620f52052c5f30151025e247826a80d70c84290406980920c8429086710a35018e074839e80bf03a45be40578322299201ec3b90079013640f820b05920b143ff880304922012024c47d1725008e003802500461644003802500460014494843b0e4a1b12012c007000a017c4a38023004a24cc024831b0bf224a421d86c708ea02ea024c0071276001c4a385f100be0094499802302220bec16d829d10fa20fc4c5804783e60ad2012c023000e00142258025067e21f40fe8afc80530cfc2b581f90a5500960038947127617c400280230896017c4e5883f033a1282011c00700462472003c2b1000a017c0888633000e011c012844f00522a9c1aa804910b2217416d8a131046289404d4049800a00a402f8111008e00943198aa706aa113c003804915ea1b1c2ee82930c5e17b2024c05f008e001c0128005089e00a45098b1d022218cc553835500922aac16d8279009a266427b80f30e010136626863315560bec13c89990e021c14383870912da26bc06386d50d3623443f7893916e2129403580a100c2198c5148a8900e2160443d81e10af500a60028025000e017c3198a9f10ae00a416d804d00ae28d414981e680af09e44cc87070d361c1436a8701094a26bc4b68709124a1f8c4628279034e0bec2ab8b7100d60284030866314522a24038858110ea0784128825304be0a1a026c047124501264d68930804b011c0028025088a017c27181b900d2245c16d85f904f22664380896d135e) (ReplayFast.packedGroup 6 0x2e613c837280bb017413588b10046184c4a2405d92820acc13588b104fa008c4a28941017224c4493864700b902e643d826b1162206c4a08897051e250c162827d05a20a2448288d112fe1c04381896d0dde25d415c82bb124e10f44cd8939049a02e441e424d83fa09f413588b1049a31445e9827508350a3e13588b10046181c4a2427d9236250413588b1006e0c1a13ac3450ea109ae156894084cb11e430e419385d21292066c1390199048e0838193024509662438a0a8333186c0cc42558ed208b2126c0fd01e2246c01b881a84930aec4c8861e847f159c4fb4231902214b2116c5f10b12155428d40ad834a018427980ad0455062e238818a825704ac0678bf8844b0d0419d895284470e6c00d801100320c8c20b4221806e04440448921125a25240068862843709ec11440f385c603ca0fbc59b0b260b320fac4930c3a1ea406f873f080907a62ca8c1083a30a245b681d083cf038446f41dd856221220e6c829058e07320edc6150745075e3b5861c839f09ec13989ce839b124c0e288b3033e10cc3ac89830986124c35480df039a040c09141cd915610cc2798427088a0f6445141c58be625d431041a98566204a0c4c2890dea1bb415082b904022d520b1c023124200dc4104149887a22aa0a3c44f14cd0516318860b10a504b601f80ed0ec207b4433411f887a105a08ec97112da16ac2a88209131103ae07583a081c703b414a40c98046032443e40d585a22e5a058c86510cd029651a81f103fe0c9202ec43909a2272c02e860f0fe1017621c84d1084e017427e8183016102263038045814a215c06a8045087a0294430861309ee0b14168808910b6266c3d5896514fa0c1441181a713962162044c61309ee0294168828901aa011421e8861058a212c42880e310b2069c18287010e0602244b686ef12ea208c15c82bb017304ec05c40e38c8e13ac5ea89c906b102e624680b90c460a842c6858503d100b62c98528801b10f40e9802d0c0a0d642b4800c81ab00dc42a80a585620112031c5891231017621c8ada808b181c42f80e3128e00dc48e811100ba011449d8c5f0be203540ce8c3b041d01160888037123a01740f9811d033a01144998063005223ba031c48d033a10dc53f876312ca30ec0964045806e2474022806318760c14380870312da25d408f83590ac207d461f80a4823f15ac4fb411d81aa247208dc2d1170a25dc09640d583e6051205fc5890f4102de52981c4816302fc0e140a9886e1e72031c91d00c624a2052c497041d025e4ba861e811303f41588857087a118c20d84a31459018e21c8abc808b247408189290872279a01bc023006e0114031889d058a075a031c023006e011403188430592283a031c023028600dc0118949029e0fc417d8111129617cc158888110c600c408b874301d22f4c0a380630a462a4c0f08615126e12ec49f81a70866185c06a8c0703060ed41d781c7016e09e4054408783b601ec04f406b85920b14413405f890611dc1ff806a806f008c0a18089128e011430984f705860a2442082b11256218413c805f07e20bec0888149126a069c2198b0f061225bc47887010e0a250c222896d0d56158c4fd83550206269c0c48087053e0a8c06b8055040202c41ba8a4508ea00dc4c6409192ea1872044c045058a30e202ec2c509ee0b241ea83e8808b008c02281d7008a008c02e81dd126d01760228023125a136c022802312922374488805f011223ec2f982b110c626ec38087030e0a25b44b889750d561b5404b8c17014a1af4397871300ba23cc1a880911692266c49f4091928a2aac2a882090121017613c802311ba24443fd855b00ce073402e822881130114011894917ba15241588863011217cc0eb4089804601144a4808911e629a449f81d700be02144dd4089808a008c13c88dd12221fec02f80670286252c4dd87030e0a25d435586d5012e305c0528229039a1af4397805d840e017404440858e0625d44cd40658b122fa2022c163008a224c0f3808512460ac424380df033a017c01187e311f2231442b81a904f20c14112823f0e021c0c382817d12da1aec4af86ab023e12e4232831f09962c6c3a585db0721011608d81e7010a067402f80450866088403284450fda190c4fd81f7020609e411f4065890e10cc0ce805f00ca265442788e103520c1438087030e0a25b44af86ab163612e418f4065890e067402f811c808b046c0b181e7010a008c0e788fb008a01920e7c7ed0562086a08ec6a50b0d046e0b1811b0c0e088a08dc163010a067402f8221023a10cc42c8c590aa2082418081cf0e02046c4b68282823b08840b18023010a050c02f819d023a07dc48688d9126a154413c8209090e06a41b9823f039e25bc380805b0bd60a2c4b8894e843723a410d8858844b27041824223926207744a141638046050c0b142218562079a0b1c1e7010a067402f82b103ee08841a38b4304f2058c478422180be02140ce811c83ef047443041e7810a181c0ce805f023a251a0b1c30114962f6208ec1f70609031e2418ade810b008c0a180c7108223643fb81e700be047449a81a702c62c3c18288f10e021c144b689710daa08844a18563125611141aa8084844309e402f82090aa2290c141840d039e0a3414581070b5a01845d841cf92d60c020b1c0c7130a079a08ec05f0562)) (q (ReplayFast.packedGroup 6 0x3a407c876103da03c404b88b50b1222bc2968109076a01b42f688b2821307b42968109071a01b42f682b4821300c40f681450132032c0a68108828b1e443a3410980361ce433d809302d5032e35a823b04c2094403d8286812f212407480f90ec200c40f680f100120514304860b03322d9c3a3867b0127026405e8296811f023415888b2811b03c4045803700462084198808d01e200dc07c80e90efa00c440285f3011e2004162858103da090c04980970dc9024e16887bb03be080414f800505120b441628249147e05e4065827704e20422046c0f1006e02340494297846a027a049c29701f203a407880370efa07b4011882101260cc6303881e812700dc01888051002090c049825084870b1414482d101f708bc07d4093848601ec049429781e200dc07c80e90efa07b4011882114a2308a07dc2b90dde26f2047c037011b0ac440e408b900600dc4334005800a2422012c3e503820072002c00511ea0ab415984bc800b0014470890906d2009421b867e804b24241598909101e12fc00288e100ce156c00288e112120da41e28331034e0a5a002c9090cfe23e4002811112120ac44288025011a022c480408d92120cfc2b3854f03ad022e2a68342804b242422782b1002d0016484844f06d20014486838106fe0dec047808d01160ac442880fb09762294012891104f2111c41880fd08c6128c2fd830706a90da61b480051212110c20983c286d3001448683c707820dc44808909083e13242a485890b9e1e0c3c7878712e2259437882b3055a0ac440788a510a2087c0aa83731062238407e806706d11326302890887872294012891086e30dc4484405d860601721b8c371078e0f0c20f82b1067217ec42882090a7225c43c18b4f04f20a5a1b8c371120215542a5890906e623821b8c4c90aa20dc2264c54900ba23842ad83718992214202ec3e900ba0cfc1a58c2906ea0dc40fc81ff01ee30aa1a1c005121a0f1c1e183c10b120d0a08ac321022900162648851099a001448483c707860f0415688a504f217ec10487710bad13362a8800489930ac448444bf8562214225ec8a5006e203a002c0050c0e244214bc2ad1149001600284bb1149001614b800486ab0c841aa800b08350a5e25d88a51212008c183891105662814407844f052d12ee156890880d317c40344017860e005a0c9c5f9032505ee2fc817a897317e45ca44b18bf2275a1e9c3e907a512be26d865488b7136c22d41c789b6071a256c4db097d12ae26d865a8953136c26c44a789b6135a00ec5050039129627f801c8943140c00e449f8a02007224ec4fd0039126e283801c8383070400e41b3836600720dac1b500391266267801c892f127c00e4495893a0072248c49b003910e621c801c8883110400e448389f200721f2c3e5003911ee269801c88cf134400e445789ea007222ac4a70039114e257801c889b12b400e43e387c60072225c4ab003906f60de801c889312a400e44438ca60072215c64b00391096221801c883f113400e41bf837e007220ac64d0039104e323801c8817194400e43e9889600721e9c6090c160f4a174c32105d10da61e183c106d20d94217832708350f6e229801c868714242994297806e23d2017c2e3005d06261718188826303fc098422d8b020d6200bc32106c6005c02741ab865a102c2f4822c827f0c843f4401d92660fa400e8917006e0d0a00ec41f082604fc49782ad115a101c00e885881d70b242c485f10356269200ec87707b6162445685f104f228fc27b8111084a105414a81fb003a03ac1d18839163a11d414b4425804624dc1ed8c5110722c7461d82c9010b0214182413f827e107e21e8922827f04fc209c93700460d0e15688ac827f04fc184841308360d0c308860f1371104e149840d8a5610263088a2c80bb01740768c28827f0444491813f05b22bdc3f484d5145a106a203c21701110f6e49983db115a008c47d895d12690fa6159881687b70ab449943d588760d121e9c3db004d0ece1ee804a87570cf4602422593b61d74576400b801608920d7c00b035d010e0058042810f002c04343a98016115a1d1c00b0a390e5e00587dc8647002c191439580160e521c5c00b072d0bc6005838a830f002c0c342d580160bc204fc00b013d0b4e3d7859e853b0c2429541d7889e106a08ac43b084502961928111006e1e243bb875300a710f4027c1150851005624285f30aaa0cb42c482d50bd2075a009c28905a225ba005c0150026002c05287530fea014c027843d08510296009800b002a0b4c14e877c80bb029402e402f805e01721d0c6d700b907660ec805c873f27bc02e4133826601721cdc53108110e4e393805c872322ec02e438395b201721bbcb1700b90dce25e805c86c72f8402e435b96f601721accb1900b90d562dc805c869b1fb402e434b946a01721a3ca1d00b90d164fd805c8673272402e432b8a7a0172190c35500b90c762dd805c863714c42b743198a760172184c55d00b90c1e2b1805c8607157c02e42158a62085217fc5310b790bf62a3805c85db150402e42e98a8a017216ec53f00b90b66298835885af14c42b842d3802a004c0058789006e0b4a16ac431090a179a169c7d1055a1fd214ec2b30fe90a461d983e6851f07f460d427d81a2062a13ac3df04f61762135cae114fd093624285890c69) (ReplayFast.packedGroup 6 0x32425f82ad06f9111e2a88ac485bb0b741bb81d90afa0d621f3c18f09510f3655b8be51795051e43e8a7b019212fc10c8023006e0f6c4408873108a09e40a38067086e156c223887907ce156c0338279034e0bec4aa85810c1e184430989b701620f3429643e784320f6c42284bf034e0f9a223c21907b621142ad8279097e069c064887f0b12111c4aa414784320f6c422887d006e21cc0118881097e032443f886d028e133e43c84c9946e30e2064c61b01921324433802312b91326156887c897f21f415684bf099221fc2f888670046220410c83db108a2d942c484cd947e30e2264c87d10ce008c440841312b912fe43e88670046220420982190222022c439841f10f2051c19c82d9073e21d21c8c2090b12155c0a8896912e21dd423a87830f660e4210cc21910f9032643e887f01922b9a1edc023080e22021cac3db07410e2e154885e82bb0f440ae42f187160e5417884ad0445071624981c4897b002c16c44bb8a1a1b82151c0ed01fe0bc20bec63b0c720a8c2d3817d04862ba21e3c94b078e23ea240c41f074e252a1e3ca770dee0f1c23fc2b302c50f1e44083a907b21554159882100ce10dc1e387230ec60dac4ed832708ea047c49643c7886e019c13c83c6888f10dc03382790aaa0f9e3c783c792ca234c4cc43c585aa0c5a1e1c6f712b90f060f28a4887530f04159882102c60674421844b07510f060d38c188753107c62883a8877f0c24176421b80c2086a1d5cb8b0456089c139827b0406025c60f81c8873f119c212842280b309ec02c822a872316ac59885cf09860f4424e413381b20f6c0994387836a11ec00e4277893e0ebc00e406380c621ca0e7c13902760d0a031c063123906a60fe835a83470d6c341852c830b0b1414482d10351018e0c2858103462484303891f04ee223c03182ad11520b140fe835905120b44158885503531b8c4dd4185923a061449081a38046073a0c2c91d039e2474303891f0056247413b888f04f2068c0c28a3e834706a413b888f051207f446082ad11520b140d1827905a226ec51f87010bb625b41438a430542007c1848201122a0ba41c84381843e27442d2800486ff0c842b9437b871a0e642cf436786422afa13bc3670c2609da1b8c96d12e226221b4c1b50382027a1b3c8a9055a247213bc0231241068e01189210346184c44741a38046248448e840710aa09dc0d181fd05a2004c19c829d122a0c9c1a68425147a239206cc3db084a0d5a019c495089a00ca049c4911299023e22a8491180d023609c80d902b1001e15a80071091008601083a500e9020e38484c30ebe13ba021c02304f20224440403f811e07e404185fd000e2bbc04781f1008607f404185fd000e02340f0803f0c0e0da41b882b311462d942ad880700ce10d40498309073e149c1a7832706ce11fc3914093810617f4003808f03e2010c1b888a30ab607f45b2860d000607840494371855a020a1b4c0830bfa001c01f81cf855a22a2021c083011a023c30586090ace073c29380190085073e041808d0755001600281ce83a300140e8405f800a017a034c00500d10d0e002895681670014059432f800a120218fc00514d9072600281c885c3001418f4299800a145a14bc00505c106b600281ac850f00145b94271800a2d8a130c005139d09260028ac8848f00141c34243800a19a211dc0050d7907a6002872e837b001434841b3800a1a320ccc0050d1105e600289f482cb00143354161800a295a084c00515d5032e0028ac6812f0014531409385120b8c1048af08107020c047c5fd0046182c304808f055222cc166856914b9023e01f860b0c1a023c15682ab110e1b1442f852d076a18c418a8198811f183427b85fd0046182c30488b3059a21242cb8bc306b100fe2fe860b0c1226dc01f852d0b2e008c16682ad110d00fe304860b136e00fc04784b3083a07c407682f0811f182430581fd111900fe3058609007e0044259841c811b182c30485970b322232019c023059900c62f582990a6d0026078808b011a023c002884901d203e43b08031110607b40e5889f01e2201c3e780d707e2025c0198093001222d42f980cb086612140a289f317a218742f283ed0dca1aa419387a516da293c55b82310ed21a2445782a70cc1032e07480f90ec207b40498033116604240b281610476032c12541618062006c3a3807f02c10596018857f00360efc1d8816b0316128430084a482c302640a6816a8213059422982cd047615fc12840938066025c07480f90ec207b40788807021210cc0c880d7012607a40fb88b5115e17cc24280151166187445187a9115611143c6410981d203e43b081ed021100ce04b80e901f21d840f680f1115600cc0848399071a201c30584330322035c45a85f3090a22cc0498bd10c3a167c19387a90a56180c3c64033800a025c42480e901f21d84018888303da072c44f80f1100e1f3c06b83f102c210cc00488b50be6121445981450bca0fb45e8861d13e60c9c3d286e50d521da45b68a4f156e1a2433082a7065e22bc45185670a5500260188009006505860b088488067186c0194161915603a407c87610c2222dc24c8497071a00c444180f1116611cc212816b094a01ec5e1813f07cd04260b08108828b17cc2a14109836606f404f8235048d024e0b082530126094204bc3f10b02)))) (q (q (q (ReplayFast.packedGroup 6 0xee61c6861706cb0d2427b8307058e13ac4cd4223882e0e8c1118619076e0ee411c825085bb008c20f82b11092140c02e830903fa0a74451802d064e076c4db80670ab60b7427b846f08d61064017834f06ae1c641b2842707a21292071c41f0886008c158884901c615fc10682cd0b3e024c2378506841b0edc1dd841681c716ac07183250b120824106896904de11d41d18bc304d613da071c1fd152d010e071804287530ea4021443f887e010a08cc119008504c6098804283ef07dc0214047808e010a043c087008500b60168042832b06540214117822e010a165c2cb008511962978042889b2a4c02143f99022010a1e4cc5100850e966308042872f296c021437f872e010a1aac7bd00850c2e5008042850b27c4021407b80f6010a122c245008508d611a8042847b08f402142398472010a128c2510085093e127804280ff01fc021424b8496010a129c253008507b60f6804283e707cc0214283850a010a018ca430506040c1e4803085fb2a140e484e1053d0a3e06d8aac84d70fe40214257977e189211bc6e70b6d08c611b804283f322a4455843908ce109a0f4c2d114290776118804282ff2264278400589a600120acc1f9171d034e2c081fd0a59028e1478042810731ac246880703420b2413c80d31026020c217844f0145034e16481a101a5020e40382c9034209e4185870312ea010c24686230b021c243af87070d361c1436a80231042186c0418159101a07745cc415986ba0f642ad862d102a13bc2d184c308460b6426f40838c0a159c2b48339101a200416c83d904f220541858083084504a616485890be22fa413c8c6a814709ac4064021833e1abc33b875f0252056c0ac84ed09e6028c01083a508ca07a20bdc5d904ae173a0bac9af098e0bac5d7817b02ea05fa176c2fd06fe0bb2099c13306710c9649f8023115d0c8e24a844d15a906a60d4804283df07bc02143058036004400c832483fb07f402142f18b36010a140c1dd008509ce01b8510845b00dc40c41fb83f6010a10fc2090aae0f0410d85f10b122d8404b82730b5a1742106c557043d01361408042800731ac0118821103e11d400188190be2083461c40038046208440f804d08ea010c0fe8613045a000a106c2c505a20834310423f886e069c28040e3852a04c4071841105e208e430b84ad07760ef412841dd83ba0c1430980030646142c11f84d886970b14168835f09ba1c0c1ac8975184908fe0d3847504f208fc42082c3134a1c243af89db11e20d54009834a86ab069c23a884105862694384875f13b623c413c8111089e13fc0098354847f069c0888475058a02e4381870912ea1d7c31089db133e113c11f84ff030a0d56183813f06ce0d5226cc50b06460c140ee8613000611d426d82b3009a207c116c2d1030a08b426c44db80062e6c26d85118566206226dc2790b1217c426d850f85661ffa26dc2c509b5142e182898a88d323ac1c0c2d11479022604488008647077415880450cf90776156837d0c26000c0ee82ad06fa0acc40388b5060a0c8c457838108d2128c41482c70a1616043d0823f1145142e1ac823f0a0f0b6457b88aa87030ab40fb8359047e0acc16c88ab145a139a191c2ad116a162423a85f10c3a1e943788557060a0c8c235804e86470acc40380fd18a22f4c3b0860103fe106c45e88a2809f0acc40388b50b1211d42f8861d0f4e1a6c3d586bf0f3e25c42ab889f0f9e20a425682c7033e02fc1ce83b51146113c0eb80d701da056409b88ab02760e04190804e860b0ab423a81e103e607ec0f681fd05660a4c30085050946106c19383230f8a000c18288b5109222bc2ab83f787ee16242f889f8860b2d4c20d800b00460c14162860f12950c16011841b16a6002c28381a705120b44182870112da142c521804510c5142e30780171259141e30788208a0b106c1da846b0959140e15988068a0309e413544ff906e24ac27ec92509f717c408d44f989122e0a27ac28905c60ae2252c12b0949081628782050cb913ae017879e89cf10f452c44e586120b72271c4850c6913862fc82eb04e207243e64255865a16242f3861d0bd209543d244038ab210d4196895f0ece2ac4201412f80ce156421a832d14de0dac38d895f0ece2ac40974403825e100a26fc3bf16b60d620a0c19f02820d021d9c0670aaa10d446183b306d50a6e14d821b0782025a26ec7010e0625b44ba89e083d31a140f444db891a06845f444d9841a188a10fcb35043d0246242809086c308241b0839089af10e4211445f88be13ca269c4c50c6d117e22f84f089a3100c1f683eb0685133e21c80f2804f113c01344bf886e20721f3c3dd0bb10f6e0cb82eb020d0d062468a0a84332fc40b041ff868203fc20d414788721062049c3e90125041e083817b098e05fa097c5e907da01f603e80688193130c25240b18c6e18e417583e0811710ec190834507ce108a021c87d043212fc064887f028e1344324886707b6211426782190222051c43e84d10c92022c439812f104a03f443383db108a010c25f81a70192134c43684370ab6019c4c580fd03c207c40ff8c0b152a02940818b7d0161134e2278c28825f08640a3887d09a2192443383db108a04440458873097e069c064887f059212340aa87030e1225d43af862313b616042c4886d025e21e2268c87d028e) (ReplayFast.packedGroup 6 0x118c060805d80ba015c30d8045074610f409880a501da10741938c3900660e04473405d889e0e8a02bc3f10216015c1618607108203f41e5810b00ae0b0c30383f10c1e0f3a02bc2b30c0e207c20382b310c2008c02b843d00ba2574495405d8c8624aa02bc21707e200cc02b86430502207c0d380b90e0a1c2449583cb0d561d7c00b80d7015223c202bc373067202144c5802306e600cc02b80d712ba210440f88f10d620d7a02bc3730672021414a40338066104c319895d05660ac4019841300ae018c20f808f00ba0224308806b103e21040ce860f02162dac1618455041a2fcc15180eb082e0a4c1cb837304ce0eb412882530936127411a818681d70b4406a896d0e0209e41804085852631a2035c05d0066104c02b8063011e0ac4075810d09ee01ac0428121030a215a042c413083e181415982b10636104c20f8605010a0e7c233836f06da0074213812b03ad0436309803281d700cc30980330826015c031841f06720174302808f05660ab427b806b010a0e7c18c80ea810b205441b8925033a0b4404240eb88ce1844320860f084e063417b810d04d2098c076835500310176019841300ae018c20f8605011e0acc15688b500ba07e4455839f08ce0c64308860f0c820b34309895b031a11540e1849e80bb0ab402e88af024222aa02ec2ad05622124019805d0eca25c407588aa80bb142415685890be200cc209841f0c0a152428d8327083603fc0768761082e11546114057855a017401b88b511560ac415680371092015c44f82b30066048408c803a8267087c1524121884a00cc2098a6705b20e7a08cc551041217ec075877b0ee625c437686db0f0605cc3b3821b0782087c0e88c3881d72be41a7839e80af17cc1568037056221243e7889f07e20acc0198413072a04cc451803b086a019c2c488ab08ce109407588290926037c097840307a21aa402b801c81d70ac415688490066002414a81e114e21db41cf869d069e230a024c32d00ce10d42f986d30db2257c3b3840315621abc0248b61174e123c147834280bb0acc02e82b3103e0ac440082ad100e00cc20980eb10320ce40c28c3881d70acc40f80330be60acc1588801055a201c071c58904f2133202ec425102900ee11688ae806700ec15882b3055a00cc01183a902c6218c410841f011e1814421854900ba23cc0758339064a038c24040eb80460b6418d81fd0e6624b2071c2c900ce008c46e82790b12055454a87050e0e07840f286ab0daa1a6c4ac82290bb204841ee817880bb00cc011803b0566058c20f808f108620841588863055a299c19280eb07a6252a019c2ad04020ab401d88b7006622d4158884900ba299c1ca83910649017601d82ad116e00cc45a805d01b222a445582ad092620a400486050a92113419282ad11460cb42c484931052002418588b7022e0a543b081e10232147c27b876503d2039206cc2ad11520ac44248503116e0acc06c80e3064a0ce453382d90fd222aa100c4251155038e15688b70562212428180d9089a0c9206cc5f306c20e84451843504a900ce057860900650176156803b00ba22d422480ae80bb0ab40478829083e2a941588849116e00ec06c832500ba1e7c07184f7099e22aa071c2ad116e0ac4424808f105200ec20f80d9064a0e441b9861b0262038c1a4845506c9038e455811f0c2a124422a82cc81b30ab4158884905660ce45338bc305b213dc0ed84e71155017630d841f0076144c2c485f10722187423a836480771054221805d116e22d401d88a9011e038a01dc4150886017445a88b7007613dc15888490be617fc30080d9089a0a54327830b064a07ec2c48761023218743cf87a512e21da40a88a711146076419088aa823311d424988290c2e046206cc8b705620acc00482931052036419281f78a52185c0fb40d98926035c2f988490b121874455879f0f4a25c439d876902a206ac09f88a280bb01741f8847e80bb008c20a894b1242023c159805c8077105406c803b0046252c100892101ee023c02e4201888600ec20a802312962a3c4318279075203642f980091086124c510403b882a110c45a88b7056603642fc81e904020a841ab808f01da03fc096838f0ec2266c19281890f7200ec16e42a1932600244144201888607a414488b70bf2140c3cf87a512da26bc37885b716da0a8431c82e50076040c45582010b460d1c1df88a307720ac419288a9109205f619683b281b30ac422180d9051222dc1718415116a2a943e7889f10920a540f081fd03f607b419287610b1217c42ab80c50bfe0d644cd861d071e023c45488cb08fa05f43b28b2d16c20a9c1a1417d92da26bc0be4359978613aa06cc443082a008c1d4894b151e218c1628279030a27f4381897513360c940fe84e506b203642c082b30c46058c23a84188773133c45b438f858a2d321bbc3f90a510d5e0b188a8811f112c07e841f083101760718843151e23fc41089210592218c0aa841f0e021c0c4b68975133624fc02e8357082e028c047435791fe2a3c43181db030a227202ec1fd083e23fc02e8309053a0d64016837703b626dc2c08357113a11bc61f828905a2258421340e38886008c41488a9083e038c16e83250b1217c41b284750922115430e82cd0f3e185427b85ff005d0d9619280230832105c3cc812d0772088c1c7861506c9)) (q (ReplayFast.packedGroup 6 0x13dc1588829090e184c45b88ab002622bc0fe81f70c060362009c84900c6162400a89f311461dcc0a8834c800f00cc0028503000600440318001001220a4159803f115e257430684f703aa228c45581d3069a2f0c003400585660014001801100c600dc1988162800b000c00880630002002400280030022018c01b850e800b186c01980030022018c01b80010012004c13982b30009004e24280370566004a008c001000600cc15982ad006a190c00888130a06207c00484850ffe00140098818802300cc0018001055a0a4c2ff80350c8600ec48f82b110aa22a4008883516ae10fc27b8a37123218441bb40119152190c48f8011091a24641a58c38807700d432182ad000200cc01b8009116a00ac61c403580060acc15686010bfe0ac400080d70066058c55288b706ae21242818009086604044148487033e235c45188ab006a1d84067834508521e342d5855104120d3c3bc8538806b10cc020803506ea0de41a7832107a2111c4cb8258805700dc0e64011833e044445483570046101c04488f7091a0b240324001855a0acc0008003089a00ec48c4005903e020c3ff40018002000c002802b0046000c490806311ee00cc15984c9102500160008005006e0ac433e4005802217d40718004802706840944011806e0acc0dc881e800b000c23f4001800600cc1598503113e1f3c454830b0562212414a81e103fa07ec01d87610bea155c00888b500021cdc3a0873d12da25c44d786790db6259c5968607116e2a941ed81510086011428f8b710b1617140024001800622a415981fd007607ec01985030c0e03142ab88a90bea078421987cf113e22dc55280130eca1dbc4b68971135e064c1ed86790db60544022800100b6038402c8b2b018e049414d89b0808b031421987cf113e0bf41d5810300ce22ac1a388a28087031421987cf113e0cb419a88a305fa040c1a388aa8027155c45485f503c210cc3e7889f165a005c009875b0f66010c1968333008a080c5b0828b009e014c124847709d1014e45185570f9e227c3898271050e22ac1a886e9088a082c33983070642089c02a898c809f0a2c10185570bea10cc1ef81a5043613cc36883f5097501162198661068629ac0db81a504e1010e2fa8b2d0a3e2904290858b00be14342684017866a038452040138dce1b54355855703c222a4219889f07560184084809a802300cc00188a9052a0acc0fe803b03c20ac445585f5002a228c2c48445049a1e943b489d9002d000e00980030066004423a804501ae03f420882ad0a0604b4029882900860a04158819f09ee212401388a314ce22bc308804e808b0ab402280030292106a029c60700250116158801100060ab442482950006004c156832708ea07840fe88af0aae181c1fb88b480230ab40088463000622aa008c0130c0e0acc001803301ae03f402282ad0a0622d441482b1033e12344248027114622ac008813e804f009c4ed404581fa035c0018033085e113c1568503116a20a445183d90562067c1a08849004f2f944424013855a01140018053015e18041d1803300060ab4281804500a602bc0098829033e17fc1e182b30562001c18580d70c161824306802709ee228c5e1802f0d4e2212029c2ad008a000c2598b66808b0ab402281f303fa000c01988b7116a0c94424837d115604b421e846318d211d462e8372808b000c01980450562262c5f6829500860ab442488290a0622d40cf848d06fa05244558605082e1fa41a7836d00a501161568003006601144c5882880a7089445140458a06067c45a848d06fa13dc45b82b3154a0ac40038bc311560dcc21e88a301e61d5c4ed40038046000c022843d125901160018023151e218c019804512960bec029805703da0f24421848d0c2e13dc08d834b0be20c9202bc05308d60e8a029c003008a00cc02984f700ae262c02186150445015e098800300460acc4108033008a07b405283a301da1f1428240538046000c022894b058a2a3c43182b3104200cc17d81e9125a25fc380870512da1aac06a808b11e6224406b8295089a31a2022c00300460bec30d803f12ba0c941e388f3089e0e9a009c0fd00f100463088463087a047c3f4860f0979000e309860f00220acc308860705f600cc001844d06160a540fd806b00322fcc21e8057096a01fc0b7816d0302071c04a80bd010d000e07682b301fe01ac158808918460e5c0f680fd0c2613dc022803300ae014c16c8a4d077a000c12981a704de004a008c2b30c22181c019805d00220bc41db811f0f5e184c07e80568023183c6118019002201aa02ec6110776181c01984ad0792045c471806a80af13fc27b40458066015c30d805d050201140fe829d081e0ce2022c05d011e011441d84a3096a183c58a404580ae186c019805d0566000c2648044811f015c30d803300ba0a041598003008a069c1b984750592023c032c5f104f2019202ec05d1871023e11f88ea80d702943be405d8566023c02b803300ba01ac0fe83a3087a13f2047c05d00ae00cc0f682b300d702a403584fb103101ae30d804500d6023a054c3090819023e246814f0c360d2c27f406b8c360114231843d023e04fc1938409023617c4234405d8066015c30d805d07920acc3ff80450616184c27b8837087a047c09f8327081228dc234405d80ba01ac07b80aa80d7) (ReplayFast.packedGroup 6 0x26c047800d030a01e427b8077123a013c07b800b031a022c56a400b830a003404780c301360334000807909ee23543f9801100ee025448e804f042e04ac094809f01fa0054045800b052a129c2b980850842076204ac001123a013c14485570b121fcc46a85f10bf603ac16f807b0c3a099423a841d08320c9c217809480f708242fd879f0f561e943d3896d0db61da434d813280ef0a242ab85890be2121421984e301b21e9437287590e761da45e580518f2a0a9c5b08665052e0b8414381450bc6035c32785de8023000403c84f711aa0b3c080830d061e028403d8011123a013c03b818d00ba059a008c2890aae16242f8848509c603643cf87a50dca1bbc3b482a705c20a1c0a285e301ae0e94028801081d700042f8850914861b943b389750a36138c30e8327123a11d4027841c812b0a2428482090a361d943b7896d0dc219e436d8b6d02e60f040c383ee80ef0404187815480eb121421989f30eb22f342f882c7170a2f8c03b87ab066a1afc09b809509961c3403a40e182360b02047c001011e251a066c0c300830aa402040b78206044c05b400b811603dc56a800b02421072061c08f00ae003404d81ab042e000405cc4ab01710036047800c809308345fa404784fa01aa00fc5f101be124c21a832d04ad003600f82a90019007e04d8049008e007a037c2d902de24a2023c00d02220434023892880b304e40e78337174d011e21c804708aa12440b34049855a0032023c08702be016424f401f803e000442f8c53128e026c0c2807909ee317c163891d01be124c312879f0f4a25c4066873b0ed224a404387f311aa155c06a82a716c223bc33684410e2e0d4457c83210845007e006802b006a00340008929003e0076043802b021a110400e849f07c604b40b3401f8002217c0c28557128e162404d800d021a018c03c84f7051224a404387f311aa00ac47780670092011c00f8317002a09bc1bf804d011603dc2d182ff045205c456a8207025e05f425086f102b9007e006810d00f2018c0158185059e041c080837f00f6007c035815b01d20a4c0a6837b04a5007e05084350aae162408884750906038407580c30dca01bc00f8286808f007424f83d108ea03c2006c08f010606bc02b81ab030a05ac006881d128e17c402382c9033a317c107818917650036085800c808f013c02341af80ae022401bc0370137020c04d41ab810603ca03ec76712be17c42f483ed080201f206cc97501b1069e21983cc832f065c35041a18afa0e0a018c97112da10ec01881148307060420e4035809e060c01a841d07d206020c7c2c10c2a08c4109810f05d90636090807f00d5062e01580e90942062c0a1418985b601e20c3c1b3150a018408286670406078c1134185800224ea0c1c04f006a10620c0c26700d505d601b808881c3178c2f28063065a03820b7c08709ad05b600089468203041c080809e82d7000449441698116059e07b8ad4822f10ec08b414f87aa053c08a4163857e0b9c31d415f8872021c213415b80f6050a0acc4c302060e4a0aac07b00d5045e1ea8115027e063c5718116829f063c08b414b886a019c5d48a648293064c10c4147829e12b2040c14f010100460b38010828705ac008413b82d20042097c453002104b624b8010825706c4008407b80f6004207cc0f9002104a60dd8010824b12dc00840e981d2004203fc07f0021048625a8010823f052c008411b82be004208cc633095d045e31984a8821f18cc2df40158c820052086c42b0029042e2098014820f0bd400a410185e6005207fc4d5002903f618e801481f7192400a40f78c1e0052048c5f3012100c62fd803081eb17e40ba40f380020ad2078c5f5025d03ae2f8840281cf065c08340e58bf2133a071c5f9031102c62fc80b081c317d44e240d98be21872023c001008d03562f981aa819f17cc0fa40c78bea095204ac487012900260f78008818b17dc10240c183de0dda05ec5f7088d02e60118220816b10d40f340a78002029a041c001010502be05a8290815715ac0ac40a984b620b2052c00111dd026e000881c8133000446a409581be067c0ad408980022472043c4670029020e043891d01ee113449d82ab1166277c04184f7012a251c2f88088812b0aac029808f8c0e0052045c6110029022613c8088810f0aac02980150c260aac45984f707e2021c629805313be09e40a18089928e317c51f40878556014c00a80870c2202ea043c1fd07e2021c0d1808b011213da045c1fd052a094411c8bbc8113021c1f881fd03460aac45982af13be0adc04482c304a2094c008809904be03c40d78bd308d9022645982d1051207f407d8250810f113415588b313be020c27b80d50dca1b041688289055e03c407a80e700220b0c043822f0571021e0fe80650736085404a828481070aac02980798c260052035c16f0021019663681df0eed017e220849900390176251801080b70b8c072403b85720aec119813b007501660c1812b028e043a02bc001116501560008053804622ca027c0fd0021011621d8c2880870cfc04980048083000442f403b848e1b7a01ac44b002100ce22f8298805706fc008401580022522009c2c70c3d0046000883e8013076c2964007837a1d52002c1ef03b9000e118824a80030ab40198005000e22d428180030022018c00080090056))) (q (q (ReplayFast.packedGroup 6 0x444a389290016004c02a800101360e2c006819f0106045c477843700ce007c35387190eae268c0938aed069e02da00fc60d09ee000400580550716085c2b9802e8023002c04d800100aa0e2c009800d033e1fcc0c285f1091a24a400884f7058e2e143cf87ab12da1bbc4d780590cf21afc13f84f5097223bc4d1808d0406037405440118002026c3f9800b00260034494848d030a004419788ee8023004c0058617029d003600580550132003400f81250002013c56e8929083a0c5454e8180801b01040b6809b003e003400b8013030a025427b80230065003600f800b0bf2013c00087f30026026c00b81850b12155c006802309ee0b8c4948035083a004454e832711de019c19783d906d62bec23c84890e321c8c13d89af01ce26c201ac7f30026002c0c2847500ba0cbc0a788ee8047013c011861505a5003602780010fe6004c005818512520034477832f08ea060a019c04f031a0004038805d0101008e095812906fe0b5404f823101c2093a00fc089002f0004011809b030a004c03b89e911de002c0cf80df090e24a421987f311aa007c1448bc308c20164353801703c6086200fc01f171100c639b87410cf20522011c09b0222002c1f8802300ae007c4a387f311aa01dc30684f7006211d45d6831515b900c60c28557002610cc005803503ca078c01887b90f621edc3da86ed12be1d7c34d810904ea0f7c0d280328063061401a81e303ca002c144846105c617e4009872b14d601244b686ef0b6e00c4082880a809306140f181e50aae004c21985f500161cdc3c187950532198413a831e806b002c2fc801308660b8c0cb828908c206142ab801712da1bbc4d7827f0b6e1cac5358203020a231c0658061034a09ec2798b270455005e00585f9002610cc1718197051211840c285570bea1b4439b87570eca02b43ca80170332072412484c508a1007e00080130c36317c27180130f561e7c041881d0866002c3d4875f00ee121407a85f9030a17d43d2873b0f2a1e9c34d876912da1fcc46a861b18be155c0c982a704ea2d840e480970121004e009808901060004005801f0046015c01a802b00f900d627b8289006a186c0058c5f0fe6235440e81850bea02142ab804911de24a403986a70e6e1d943c1879f16c20a9c30e88cb08fa01a41fd83f307fa2e9c12183430e9e04142db86e50dce1a3c3d9813d07c212c2034c00b0046061401a82a70aae186c62f85f516c20a2423087f311aa207400f807f01b60ffc034407f8bf205845c08109035a1b9c3d98b448093002c1448461178617e40c28435018e11f402486e50e362db40be4049886a0cb42ab804880fb029c038812f025a0202038c06b027601fc08f80808093257c3b3807d0165007e0008077006a007c0248071103a037c10b800b0bf2124c30d802300ae06142fa861d12521e7c3d28971135e1cec3b4815101aa23bc22080c90c2a063c2cf82ef07760da40614071803e00d403b881d0092037c10b800b0bf2124c0118057030a17d405f861d12521e7c3d587a512e226bc35f873b0ed2054406a807111de110419080c9031e030c22b842281930614005897102a2269c1a240c3859e0b5431d83e5019102fe00f803500ee207402480df042e002c2fc84930c36004c0118057030a17d430e89290f3e1eac3d28971135e1afc39d876902a20354477844100e2023c1b384c1075e09dc1c384c306fe2b0c31d408f8882127c24d847b07ca0dfc1e240718016008c02b8191036a0da41bf82ef0462063c127813500e2055a00fc4f7006a0b1c2498077030a17d4000809b011e189400f89290f3e23bc039c96d001601cc02c408f800200d4024c61b18bd00d6005802300ae00044a3840b0c120c8c56e40318b6e0b8c0bb81628037066c58f819302460982009c00b00aa00d400d8185011e17c403b800b0aae1624000804909ee0b1c171801314121e7c261803112510126000808f00360fa430d804909221154040c61515a901260ff83a3082e07b411c833b009209ac12882830101012630a859e8037023c01a800b030a162400085f1003613dc009879f01ca24a200dc001026202fc5a98049043a124422a8615003502fe21c8928811f00044a3840b011d01261d181ed04720122050c27b07cd012620b804904ce0942048c2a5053e0a342704035805600d2047c44915b90216005804100a501de00580230082015a03ac38303420ba4136810e80b326bc4b684b102b216da008c91d085e1062006c14f00ee0452005c00d0136002c0478185000203340088075010a0144000891d033e155c2c487f311aa17c41638289170a02fc3cf87ab0f4a23bc37786790ed20244137816916c20e741aa833b045e106c15e842f17e20162048c5890aae17c45c287a50ed22d840cf82c7091a1eac35f808d0f4e1a6c36d879f0dde02fc3138b710ba20f5c0548059057902160cf848d022201ee06b802711de2474494843b027d01d60008185001a023c04d80cd0016235402885f1051201ec5c24011833e162406f8433034e02443ac848b00ea0142005c0cd01360004047800d030a002c008891c8017002c0618001009e0c540c6816880ef0174238813a80230044028c07909ed00462ab8589090a03643ac8bcb0dca000421987f311aa17c414484e30f4a1cec3b48050801700043f988d5019a) (ReplayFast.packedGroup 6 0xb64494816f05ae000c042808b00950016005800f001a018c2f984850082001421883d9000e154c10b80030002021404d82d700ce00d2006c007000a0f640088041042e000c000809b097e0b5c006400f800e010410b8009000603ec16b800f00060214024400f800e000c00480fb11de0f64020821705ae12fc40e8011001b001c00188ef1252002403382d90282040c21680ff010a00b403f8ad480130024005c03f02d900261558085000e010410b80090006000416b892900260124003800305b210e43f440098012123402080050136067c02e8026801300140208217000e186c0018001010a046416b802f0b020be40088062800b0294001c03f055a251c4948007001a000c002800b021a018c24985f30882021c0128079020213dc00a82c702d2168c213807d003e040c42f80730aa218943cf820906e1000e006891d000a124c2f9800b1252001c154885f001213dc2a885ab0882003c3c1879f0c3a160400b800304de0dfc2eb83d1070d000e00b80850006023c14a824b062e094c135823d05aa00e41de877707ca017c00c400386d20c440014017810a0c4c125823d0c2e013c56a400f800e25c408e8c670dba02f2006c00b00e2005c00784550019003e00583e900860e8a006c07715a9002e00080831252251c00582a9103a217c0038005123a08242fd88d50fe6003400388d50aa2014400380df086612341638993148e07143d485e90ee600842d28534801b001400380df086617cc10485fb033e069c2a885ab001a031429a803117f5003606f84330be612343bd87730eea19e44af897513e61ecc0918b2b09f20e22005c005002e00ec02280ed03d6008c1dd846b028d001600080050716019427b8009003a24a2004cbc3000d00161558009128e0e2c40e835d010a0a54003806509ee2f0c2a882890bf6082424285f311aa1fcc06b825d034e072c00287370e821cec4b689710db61e945278b6d054a18740b280970e2a2d641a885c50a7100162198a87064e022c002400980222472003c001007e001c4598009006e2472003c083001a001c004800b001e00ac00d803d09820eec1da80328037043400d403d801a001c015810d094205a41d883ad00670214011402b810e24a200dc1c106d2040407e8014801f001c045400b801a001c005800f025e05a2007c00d000e01e4015810d0012003c0438459093602bc0238142801f0034003802b021a12840578169028601ac1d883ad01a207ac011400b800e0aa40194007807e020c02c885f001224744a3881d009a23bc00380850102002c0118493064e016a005c053001a0134003800900c2021404080690046094c1418c01001604bc00d400b80260c4c0c54007809a23bc030805910be2074004891d128e014c46a87f3001a1174005800f0b02001a005c009123a016442f881d00c20134477843500ce13dc029800d0056003c036801301ae27ac0818929001a04b400980f9007a1264239842d02860cac122800a80db02140048048801f02140074061903a016442f8947001224742f988d50fe6003402688ef086a019424980df00b60c9c03980070c3a287c0a9405b8ab6037c21a8067080a1cdc3a0873d032619e434b814b0336244a00dc009052a2e9401140078ab610d406f84930be617e430e80cf13e61e7c19486a90f0a1ec40c980070035013602c804d125101661548052807b03a4009403380b200cc045807a806701840198059010a00b41b1808b0609001e1c285850b4e1cac05080b105d6001a006c03f001224740068037116500364a382a9007a217c004891d11aa1fcc04d843300b623bc03388d70ab60f6403284f700da1eac3d287a70f5219e4378869b0ebe2e2c576836b064e01cc0bd800c80db0f642ad8067086602142f984850012138c46585810b0a01cc034832704a60dac537837f0e321bc42f283eb02e225b43ad823b149e2f2c0cc4035806a00bc1938581178d016e030808b010100f6154885f128e002448e88d50106026c494803d11de116c02d88d700ca13da02dc3d90ab6019c219806d09c601cc193836b00b61c62036c4850f3e1e943d4896d0e761d7c2db827f016a2f2c0bc4065814e004a01ec03d00c1017606b8012809b017401ec05900e9003e004802307320e3401e806d04a60944007804d0481017602c832103b20172004c001001200fc4a3400991aa186c0008008801701940054045808a002a021c043001502160fe800a810302ec005407f88ca002a03ec0ab001501ee060800a80ef028c005407381a6002a01fc03f001501c6049800a80d3068c00540618352002a02ec35b00150166181800a800b0014005402d805a002a027c195001500a6014800a80970b2c005404981de002a01dc6c7001500d6295800a80670bc4005402f8a52002a011c52d0015007e19e800a802f0cfc00540098136251c004800b00aa005a004c38b0012002c00bc013043a0e5c0b440098022005c009800b043a07c40e585f9001213dc14482c705c6038c23087ab0f7224a410884b10e5610e4261803b084e1bcc08182368013002c004861707f1005e08883f1033e123403d8013889a002a008c00b009e1132006c35300961c540d2874d02fd002e04c80170112002c02a800107160044006809d128d0036005805500020034009848d030a31741c540118002)) (q (ReplayFast.packedGroup 1 0xc079800b000e026c000800902ea0014014806e8017000c00082170136002401f80b88013000c02b400580aa000e0418001000e001400482a90006) (ReplayFast.packedGroup 0 0x106))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478430 : (runProg 6 (evenMask 217) (s2478430,get4 s2478430 0) p2478430).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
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
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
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
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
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
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h22 h27 h43 h56 h60 h64 h90 h92 h94 h120 h122 h125
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u91 := (R u27 Z1341 27)
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478430 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3940,(R u1 Z6 1),(R u1 Z6 1)⟩,Z917,Z2136,(R u92 Z3097 92)⟩,⟨⟨(R Z295 u69 69),(R Z4016 u22 22),(R Z295 u69 69),(R Z295 u69 69)⟩,Z1210,Z2339,Z3372⟩,⟨⟨Z488,Z4120,Z488,Z488⟩,(R Z1627 u28 28),Z2484,Z3614⟩,⟨(R u71 Z733 71),(R u37 Z1880 37),Z2753,Z3824⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3959,(R u1 Z36 1),(R u1 Z36 1)⟩,Z982,Z2201,(R (R Z3181 u61 61) u64 64)⟩,⟨⟨Z334,Z4066,Z334,Z334⟩,(R (R u27 Z1363 27) u28 28),Z2361,Z3424⟩,⟨⟨(R Z567 u28 28),Z4139,(R Z567 u28 28),(R Z567 u28 28)⟩,(R u37 (R u1 Z1678 1) 37),Z2565,Z3658⟩,⟨Z774,(R u37 Z1907 37),(R Z2802 u120 120),Z3874⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3978,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1075 u69 69),Z2254,(R Z3262 u123 123)⟩,⟨⟨(R u71 Z370 71),Z4085,(R u71 Z370 71),(R u71 Z370 71)⟩,(R (R Z1494 u89 89) u94 94),Z2380,Z3467⟩,⟨⟨(R Z623 u5 5),(R Z4159 u60 60),(R Z623 u5 5),(R Z623 u5 5)⟩,Z1753,(R (R Z2642 u113 113) u123 123),Z3715⟩,⟨Z804,(R u37 (R u7 Z1962 7) 37),(R u56 Z2860 56),Z3898⟩⟩,⟨⟨⟨Z158,Z3997,Z158,Z158⟩,(R u71 Z1161 71),(R u37 Z2285 37),Z3319⟩,⟨⟨Z455,Z4103,Z455,Z455⟩,(R u27 Z1565 27),Z2439,Z3525⟩,⟨Z689,Z1836,Z2677,Z3763⟩,⟨Z864,Z2033,(R u57 Z2918 57),Z3922⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3946,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u27 Z926 27),Z2141,(R u125 (R u121 Z3136 121) 125)⟩,⟨⟨(R u7 Z305 7),Z4053,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u57 (R u27 Z1248 27) 57),Z2343,Z3384⟩,⟨⟨(R Z515 u43 43),(R Z4126 u60 60),(R Z515 u43 43),(R Z515 u43 43)⟩,(R (R Z1631 u28 28) u64 64),(R u57 Z2490 57),Z3618⟩,⟨(R u71 Z742 71),(R u101 Z1889 101),(R u56 Z2764 56),Z3829⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3965,(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z995 u28 28),(R (R Z2220 u105 105) u123 123),(R u125 Z3186 125)⟩,⟨⟨(R u7 Z341 7),Z4070,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u92 (R u90 Z1431 90) 92),Z2367,Z3433⟩,⟨⟨(R Z572 u28 28),(R (R Z4144 u43 43) u60 60),(R Z572 u28 28),(R Z572 u28 28)⟩,Z1723,(R (R Z2589 u113 113) u122 122),Z3665⟩,⟨Z778,(R u37 Z1911 37),(R u56 Z2810 56),Z3878⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3984,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1123 u94 94),Z2259,Z3297⟩,⟨⟨(R u1 Z392 1),Z4089,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1516,Z2398,Z3495⟩,⟨⟨Z632,(R Z4166 u60 60),Z632,Z632⟩,Z1761,Z2647,Z3750⟩,⟨Z810,(R u101 (R u71 Z1988 71) 101),(R u56 Z2869 56),(R Z3902 u22 22)⟩⟩,⟨⟨⟨Z163,(R Z4003 u22 22),Z163,Z163⟩,(R u71 Z1169 71),(R u101 Z2304 101),Z3324⟩,⟨⟨(R u90 Z472 90),Z4107,(R u90 Z472 90),(R u90 Z472 90)⟩,(R u27 Z1571 27),(R Z2456 u64 64),Z3577⟩,⟨(R Z701 u94 94),Z1843,Z2688,Z3778⟩,⟨Z891,(R Z2061 u120 120),(R u57 Z2926 57),Z3926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3950,(R u65 Z23 65),(R u65 Z23 65)⟩,Z947,Z2156,(R u125 (R u121 Z3143 121) 125)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4057 u43 43),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u57 Z1254 57),Z2347,Z3390⟩,⟨⟨Z546,Z4130,Z546,Z546⟩,(R u92 Z1649 92),(R u57 Z2506 57),Z3633⟩,⟨Z758,(R u101 Z1895 101),Z2784,Z3833⟩⟩,⟨⟨⟨Z61,Z3969,Z61,Z61⟩,Z1041,Z2234,(R (R Z3210 u94 94) u122 122)⟩,⟨⟨(R u71 Z362 71),Z4074,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u92 (R u90 Z1435 90) 92),Z2371,Z3439⟩,⟨⟨(R u92 Z588 92),Z4148,(R u92 Z588 92),(R u92 Z588 92)⟩,Z1728,Z2594,Z3689⟩,⟨Z787,(R u101 Z1934 101),Z2817,Z3882⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3988,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1127 u94 94),Z2265,Z3306⟩,⟨⟨(R u65 Z418 65),Z4093,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u27 Z1554 27),Z2414,Z3508⟩,⟨Z664,(R Z1787 u43 43),(R u56 Z2654 56),Z3755⟩,⟨(R u1 Z819 1),Z2011,(R (R u56 Z2881 56) u64 64),Z3910⟩⟩,⟨⟨⟨Z247,(R Z4007 u22 22),Z247,Z247⟩,Z1187,(R u101 Z2317 101),Z3333⟩,⟨⟨(R u90 Z478 90),Z4112,(R u90 Z478 90),(R u90 Z478 90)⟩,Z1582,(R Z2460 u64 64),Z3591⟩,⟨Z705,Z1865,(R Z2698 u120 120),Z3784⟩,⟨(R u90 Z899 90),Z2117,(R u57 Z2951 57),Z3930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3954,(R u65 Z32 65),(R u65 Z32 65)⟩,Z971,(R (R Z2166 u105 105) u122 122),(R u125 Z3155 125)⟩,⟨⟨(R u71 Z330 71),(R Z4062 u60 60),(R u71 Z330 71),(R u71 Z330 71)⟩,(R u27 Z1355 27),Z2353,Z3401⟩,⟨⟨Z553,Z4134,Z553,Z553⟩,Z1659,Z2560,Z3652⟩,⟨Z768,(R u101 Z1901 101),Z2797,Z3861⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3973,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1054,Z2250,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u71 Z366 71),Z4079,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1469 u61 61),Z2375,Z3449⟩,⟨⟨Z605,Z4153,Z605,Z605⟩,Z1735,Z2619,Z3708⟩,⟨Z797,(R u101 Z1938 101),Z2843,Z3886⟩⟩,⟨⟨⟨Z153,Z3992,Z153,Z153⟩,(R u7 Z1141 7),Z2273,(R Z3315 u120 120)⟩,⟨⟨Z441,Z4099,Z441,Z441⟩,(R u27 Z1559 27),Z2432,Z3514⟩,⟨Z675,Z1814,Z2663,Z3759⟩,⟨(R u65 Z840 65),(R u56 Z2028 56),(R (R u56 Z2885 56) u64 64),Z3916⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u22 22),(R Z4011 u22 22),(R (R Z272 u5 5) u22 22),(R (R Z272 u5 5) u22 22)⟩,(R u56 Z1200 56),Z2332,Z3339⟩,⟨⟨(R u90 Z483 90),(R Z4116 u43 43),(R u90 Z483 90),(R u90 Z483 90)⟩,(R Z1604 u91 91),Z2472,Z3601⟩,⟨(R u7 Z716 7),Z1870,(R u37 Z2716 37),Z3791⟩,⟨(R u90 Z905 90),Z2126,(R u57 (R u27 Z3012 27) 57),Z3936⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z3941 u22 22),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u27 Z919 27),Z2138,(R u92 Z3098 92)⟩,⟨⟨(R Z296 u69 69),Z4050,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1220,Z2340,Z3373⟩,⟨⟨Z493,Z4121,Z493,Z493⟩,(R (R Z1628 u28 28) u64 64),Z2485,Z3615⟩,⟨(R u71 Z736 71),(R u37 Z1882 37),(R u56 Z2754 56),Z3826⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3960,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z991 u28 28),(R (R Z2217 u105 105) u123 123),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R u7 Z335 7),Z4067,(R u7 Z335 7),(R u7 Z335 7)⟩,(R (R u27 Z1364 27) u28 28),Z2362,Z3427⟩,⟨⟨(R Z569 u28 28),(R Z4140 u43 43),(R Z569 u28 28),(R Z569 u28 28)⟩,(R u101 (R u65 Z1692 65) 101),Z2566,Z3660⟩,⟨Z775,(R u37 Z1908 37),Z2806,Z3875⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3979,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1105,Z2255,Z3291⟩,⟨⟨Z386,Z4086,Z386,Z386⟩,Z1503,Z2382,Z3469⟩,⟨⟨Z626,Z4160,Z626,Z626⟩,Z1755,(R Z2643 u113 113),Z3739⟩,⟨Z805,(R u37 (R u7 Z1971 7) 37),(R u56 Z2862 56),Z3899⟩⟩,⟨⟨⟨Z159,Z3998,Z159,Z159⟩,(R u71 Z1163 71),(R u37 Z2287 37),Z3321⟩,⟨⟨(R Z461 u26 26),Z4104,(R Z461 u26 26),(R Z461 u26 26)⟩,(R u27 Z1566 27),Z2440,Z3572⟩,⟨Z691,Z1839,Z2681,Z3764⟩,⟨Z868,Z2048,(R u57 Z2920 57),(R Z3923 u43 43)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3947,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u27 Z932 27),Z2142,(R u125 (R u121 Z3137 121) 125)⟩,⟨⟨(R u7 Z306 7),Z4054,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u57 (R u27 Z1250 27) 57),Z2344,Z3385⟩,⟨⟨Z523,(R Z4127 u60 60),Z523,Z523⟩,(R (R Z1632 u28 28) u64 64),(R u57 Z2493 57),Z3619⟩,⟨(R u71 Z746 71),(R u101 Z1890 101),(R u56 Z2765 56),Z3830⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3966,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z996 u28 28),(R Z2221 u123 123),(R u125 Z3187 125)⟩,⟨⟨(R u7 Z343 7),(R Z4071 u43 43),(R u7 Z343 7),(R u7 Z343 7)⟩,(R u92 (R u90 Z1432 90) 92),Z2368,Z3434⟩,⟨⟨Z573,(R Z4145 u43 43),Z573,Z573⟩,Z1724,(R (R Z2591 u113 113) u122 122),Z3666⟩,⟨Z780,(R u37 Z1913 37),(R u56 Z2811 56),Z3879⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3985,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1124 u94 94),Z2260,Z3300⟩,⟨⟨(R u1 Z398 1),Z4090,(R u1 Z398 1),(R u1 Z398 1)⟩,(R (R Z1525 u22 22) u26 26),(R Z2404 u43 43),Z3500⟩,⟨⟨Z635,Z4167,Z635,Z635⟩,Z1762,(R u56 Z2648 56),Z3752⟩,⟨Z811,(R u101 (R u71 Z1997 71) 101),(R u56 Z2871 56),Z3907⟩⟩,⟨⟨⟨Z164,(R Z4004 u22 22),Z164,Z164⟩,(R u71 Z1172 71),(R u125 (R u101 Z2310 101) 125),Z3325⟩,⟨⟨Z473,Z4108,Z473,Z473⟩,(R u27 Z1572 27),Z2457,Z3578⟩,⟨(R Z702 u94 94),Z1844,Z2689,Z3780⟩,⟨(R u90 Z892 90),(R u57 Z2070 57),(R u57 Z2927 57),Z3927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3951,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z964 u91 91),Z2158,(R u125 (R u121 Z3144 121) 125)⟩,⟨⟨(R u71 Z320 71),Z4058,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u92 (R u90 Z1328 90) 92),Z2348,Z3393⟩,⟨⟨Z547,Z4131,Z547,Z547⟩,(R u92 Z1650 92),Z2541,Z3644⟩,⟨Z759,(R u101 Z1896 101),Z2786,Z3835⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3970,(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R Z1046 u5 5) u22 22),Z2236,Z3211⟩,⟨⟨(R u71 Z363 71),(R Z4076 u60 60),(R u71 Z363 71),(R u71 Z363 71)⟩,(R u92 (R u90 Z1436 90) 92),Z2372,Z3443⟩,⟨⟨(R u92 Z591 92),(R Z4150 u60 60),(R u92 Z591 92),(R u92 Z591 92)⟩,Z1729,Z2615,Z3696⟩,⟨Z788,(R u101 Z1935 101),Z2821,Z3883⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3989,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1128 u94 94),Z2266,Z3309⟩,⟨⟨(R u65 Z424 65),Z4094,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1556,Z2415,Z3509⟩,⟨Z670,(R Z1791 u43 43),Z2657,Z3756⟩,⟨(R u1 Z823 1),Z2022,(R u56 Z2882 56),Z3913⟩⟩,⟨⟨⟨Z262,(R Z4008 u22 22),Z262,Z262⟩,(R u56 Z1189 56),(R u125 (R u101 Z2322 101) 125),Z3335⟩,⟨⟨Z479,Z4113,Z479,Z479⟩,Z1588,(R Z2461 u64 64),Z3593⟩,⟨(R u7 Z710 7),Z1866,(R Z2699 u120 120),Z3786⟩,⟨(R u90 Z901 90),Z2118,(R u57 Z2952 57),(R Z3933 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3955,(R u65 Z33 65),(R u65 Z33 65)⟩,Z973,(R (R Z2167 u105 105) u122 122),Z3158⟩,⟨⟨(R u71 Z331 71),Z4063,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u27 Z1358 27),Z2356,Z3403⟩,⟨⟨Z555,Z4135,Z555,Z555⟩,(R u37 (R u1 Z1666 1) 37),Z2562,Z3653⟩,⟨Z769,(R u101 (R Z1904 u69 69) 101),Z2798,Z3866⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3974,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1056,Z2251,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u71 Z367 71),Z4080,(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1470 u61 61),Z2376,Z3452⟩,⟨⟨Z609,(R Z4155 u60 60),Z609,Z609⟩,Z1749,Z2626,Z3710⟩,⟨Z798,(R u101 Z1939 101),Z2850,Z3895⟩⟩,⟨⟨⟨Z155,Z3993,Z155,Z155⟩,(R u7 Z1145 7),Z2275,(R Z3316 u120 120)⟩,⟨⟨Z444,Z4100,Z444,Z444⟩,(R u27 Z1560 27),Z2435,Z3515⟩,⟨Z678,Z1817,(R u56 Z2666 56),Z3760⟩,⟨(R u65 Z843 65),Z2029,(R u57 Z2914 57),Z3918⟩⟩,⟨⟨⟨Z287,(R Z4012 u22 22),Z287,Z287⟩,(R u56 Z1201 56),Z2333,Z3341⟩,⟨⟨Z484,(R Z4117 u43 43),Z484,Z484⟩,Z1606,Z2481,Z3602⟩,⟨(R u7 Z720 7),(R u37 Z1873 37),(R Z2722 u61 61),Z3792⟩,⟨(R u90 Z907 90),Z2128,(R u57 (R u27 Z3014 27) 57),Z3937⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3944,(R u1 Z16 1),(R u1 Z16 1)⟩,Z921,Z2139,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u7 Z303 7),Z4051,(R u7 Z303 7),(R u7 Z303 7)⟩,Z1222,Z2341,Z3380⟩,⟨⟨(R u27 Z496 27),Z4122,(R u27 Z496 27),(R u27 Z496 27)⟩,(R (R Z1629 u28 28) u64 64),Z2486,Z3616⟩,⟨(R u71 Z739 71),(R u37 Z1885 37),(R u56 Z2755 56),Z3827⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3961 u22 22),(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z992 u28 28),(R Z2218 u105 105),(R Z3183 u61 61)⟩,⟨⟨(R u7 Z338 7),Z4068,(R u7 Z338 7),(R u7 Z338 7)⟩,(R (R u27 Z1365 27) u28 28),Z2365,Z3430⟩,⟨⟨(R Z570 u28 28),(R Z4141 u43 43),(R Z570 u28 28),(R Z570 u28 28)⟩,(R u101 (R u65 Z1698 65) 101),Z2567,Z3661⟩,⟨Z776,(R u37 Z1909 37),(R u56 Z2807 56),Z3876⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3980 u22 22),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1112,Z2257,Z3294⟩,⟨⟨Z387,(R Z4087 u43 43),Z387,Z387⟩,Z1504,Z2385,Z3471⟩,⟨⟨Z628,Z4161,Z628,Z628⟩,Z1758,(R (R Z2644 u113 113) u123 123),Z3743⟩,⟨Z807,(R u37 (R u7 Z1973 7) 37),(R u56 Z2863 56),Z3900⟩⟩,⟨⟨⟨Z160,(R Z4001 u22 22),Z160,Z160⟩,(R u71 Z1165 71),(R u37 Z2291 37),Z3322⟩,⟨⟨Z467,Z4105,Z467,Z467⟩,Z1568,Z2442,Z3574⟩,⟨Z696,Z1841,Z2682,Z3775⟩,⟨Z880,Z2055,(R u57 Z2921 57),(R Z3924 u43 43)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3948,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u27 Z935 27),Z2143,(R u125 (R u121 Z3138 121) 125)⟩,⟨⟨(R u7 Z315 7),Z4055,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u57 (R u27 Z1251 27) 57),Z2345,Z3386⟩,⟨⟨(R Z540 u91 91),Z4128,(R Z540 u91 91),(R Z540 u91 91)⟩,(R u92 Z1637 92),(R u57 Z2497 57),Z3620⟩,⟨(R u71 Z748 71),(R u101 Z1891 101),(R u56 Z2767 56),Z3831⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3967,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u92 Z1014 92),(R (R Z2222 u105 105) u123 123),(R u125 Z3192 125)⟩,⟨⟨(R u7 Z344 7),Z4072,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u92 (R u90 Z1433 90) 92),Z2369,Z3436⟩,⟨⟨(R u92 Z578 92),(R Z4146 u43 43),(R u92 Z578 92),(R u92 Z578 92)⟩,Z1726,(R (R Z2592 u113 113) u122 122),Z3668⟩,⟨Z782,(R u101 Z1932 101),(R u56 Z2813 56),Z3880⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3986,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1125,Z2261,Z3302⟩,⟨⟨Z410,Z4091,Z410,Z410⟩,(R (R Z1526 u22 22) u26 26),(R Z2408 u43 43),Z3503⟩,⟨(R Z651 u69 69),Z1763,Z2651,Z3753⟩,⟨(R u1 Z814 1),(R u101 (R u71 Z1999 71) 101),(R u56 Z2875 56),Z3908⟩⟩,⟨⟨⟨Z188,(R Z4005 u22 22),Z188,Z188⟩,(R u71 Z1174 71),(R u101 Z2311 101),Z3327⟩,⟨⟨(R u90 Z476 90),Z4109,(R u90 Z476 90),(R u90 Z476 90)⟩,Z1577,(R Z2458 u64 64),Z3579⟩,⟨(R Z703 u94 94),Z1847,Z2693,Z3782⟩,⟨(R u90 Z895 90),(R u57 Z2074 57),(R u57 Z2928 57),Z3928⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3952 u43 43),(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z968 u91 91),Z2161,(R u125 (R u121 Z3149 121) 125)⟩,⟨⟨(R u71 Z321 71),Z4059,(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),Z2349,Z3395⟩,⟨⟨Z548,(R Z4132 u43 43),Z548,Z548⟩,(R u92 Z1651 92),Z2551,Z3645⟩,⟨Z764,(R u101 Z1898 101),Z2788,Z3837⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3971,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1050,Z2238,Z3231⟩,⟨⟨(R u71 Z364 71),Z4077,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u92 (R Z1445 u91 91) 92),Z2373,Z3445⟩,⟨⟨Z599,Z4151,Z599,Z599⟩,Z1732,Z2616,Z3703⟩,⟨Z794,(R u101 Z1936 101),Z2824,Z3884⟩⟩,⟨⟨⟨Z141,Z3990,Z141,Z141⟩,Z1129,Z2267,(R Z3311 u120 120)⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R Z4097 u60 60),(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,Z1557,Z2420,Z3510⟩,⟨Z671,Z1799,(R u56 Z2659 56),Z3757⟩,⟨(R u1 Z827 1),(R u56 Z2023 56),(R (R u56 Z2883 56) u64 64),Z3914⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u22 22),(R (R Z4009 u22 22) u43 43),(R (R Z270 u5 5) u22 22),(R (R Z270 u5 5) u22 22)⟩,(R u56 Z1191 56),Z2329,Z3336⟩,⟨⟨(R u90 Z480 90),Z4114,(R u90 Z480 90),(R u90 Z480 90)⟩,Z1589,Z2464,Z3596⟩,⟨(R u7 Z713 7),Z1868,(R u37 Z2703 37),Z3787⟩,⟨Z903,Z2122,(R u57 Z2954 57),(R Z3934 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3957 u60 60),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z974,(R (R Z2168 u105 105) u122 122),(R (R Z3179 u61 61) u64 64)⟩,⟨⟨(R u71 Z332 71),Z4064,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u27 Z1360 27),Z2358,Z3408⟩,⟨⟨Z557,(R Z4137 u60 60),Z557,Z557⟩,(R u37 (R u1 Z1672 1) 37),Z2563,Z3654⟩,⟨Z770,Z1905,Z2799,Z3868⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3975,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1058,Z2252,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u71 Z368 71),Z4082,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1472 u61 61),Z2377,Z3456⟩,⟨⟨Z611,Z4156,Z611,Z611⟩,Z1750,Z2630,Z3712⟩,⟨Z799,(R u101 Z1940 101),(R Z2855 u120 120),Z3896⟩⟩,⟨⟨⟨Z156,Z3994,Z156,Z156⟩,(R u7 Z1148 7),Z2276,Z3317⟩,⟨⟨Z451,Z4101,Z451,Z451⟩,Z1562,Z2436,Z3519⟩,⟨Z679,Z1818,Z2675,Z3761⟩,⟨(R u65 Z849 65),(R u56 Z2030 56),(R u57 Z2916 57),Z3920⟩⟩,⟨⟨⟨Z290,(R (R Z4014 u22 22) u60 60),Z290,Z290⟩,(R u56 Z1202 56),Z2335,Z3351⟩,⟨⟨(R u90 Z485 90),Z4118,(R u90 Z485 90),(R u90 Z485 90)⟩,Z1608,Z2482,Z3610⟩,⟨(R u7 Z723 7),(R u37 Z1875 37),(R u101 Z2729 101),Z3803⟩,⟨(R u90 Z908 90),Z2130,Z3095,Z3938⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3945,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u27 Z922 27),Z2140,(R u125 (R u121 Z3132 121) 125)⟩,⟨⟨(R u7 Z304 7),Z4052,(R u7 Z304 7),(R u7 Z304 7)⟩,(R Z1233 u120 120),Z2342,Z3382⟩,⟨⟨(R u27 Z499 27),Z4123,(R u27 Z499 27),(R u27 Z499 27)⟩,(R Z1630 u64 64),Z2487,Z3617⟩,⟨(R u71 Z740 71),(R u37 (R Z1888 u5 5) 37),Z2758,Z3828⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3964,(R u1 Z40 1),(R u1 Z40 1)⟩,(R Z994 u28 28),(R (R Z2219 u105 105) u123 123),(R Z3184 u64 64)⟩,⟨⟨(R u7 Z340 7),Z4069,(R u7 Z340 7),(R u7 Z340 7)⟩,(R (R u27 Z1366 27) u28 28),Z2366,Z3432⟩,⟨⟨(R Z571 u28 28),(R Z4142 u43 43),(R Z571 u28 28),(R Z571 u28 28)⟩,Z1712,(R (R Z2588 u113 113) u122 122),Z3663⟩,⟨Z777,(R u37 Z1910 37),(R u56 Z2808 56),Z3877⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3983,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1115,Z2258,Z3296⟩,⟨⟨(R u1 Z389 1),(R Z4088 u43 43),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1510,Z2392,Z3472⟩,⟨⟨Z631,(R Z4165 u60 60),Z631,Z631⟩,Z1760,(R (R Z2646 u113 113) u123 123),Z3746⟩,⟨Z809,(R u37 (R u7 Z1974 7) 37),(R u56 Z2866 56),(R Z3901 u22 22)⟩⟩,⟨⟨⟨Z161,(R Z4002 u22 22),Z161,Z161⟩,(R u71 Z1167 71),(R Z2299 u61 61),Z3323⟩,⟨⟨(R u90 Z469 90),(R Z4106 u43 43),(R u90 Z469 90),(R u90 Z469 90)⟩,Z1569,Z2450,Z3575⟩,⟨(R Z699 u94 94),Z1842,Z2687,Z3776⟩,⟨(R (R Z889 u22 22) u26 26),(R Z2060 u120 120),(R u57 Z2922 57),Z3925⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3949,(R u65 Z22 65),(R u65 Z22 65)⟩,Z940,Z2154,(R u125 (R u121 Z3142 121) 125)⟩,⟨⟨(R u7 Z316 7),Z4056,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u57 Z1253 57),Z2346,Z3388⟩,⟨⟨(R Z544 u91 91),Z4129,(R Z544 u91 91),(R Z544 u91 91)⟩,(R u92 Z1638 92),(R u57 Z2503 57),Z3632⟩,⟨(R u71 Z749 71),(R u101 Z1892 101),Z2770,Z3832⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3968,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1023,Z2223,Z3198⟩,⟨⟨Z360,Z4073,Z360,Z360⟩,(R u92 (R u90 Z1434 90) 92),Z2370,Z3437⟩,⟨⟨(R u92 Z582 92),Z4147,(R u92 Z582 92),(R u92 Z582 92)⟩,Z1727,(R Z2593 u122 122),Z3670⟩,⟨Z785,(R u101 Z1933 101),(R u56 Z2815 56),Z3881⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3987,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1126 u94 94),Z2263,Z3303⟩,⟨⟨(R u65 Z415 65),Z4092,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1553,Z2409,Z3505⟩,⟨Z652,Z1765,(R u56 Z2653 56),Z3754⟩,⟨(R u1 Z817 1),(R u101 (R u71 Z2000 71) 101),(R (R u56 Z2880 56) u64 64),Z3909⟩⟩,⟨⟨⟨Z191,(R Z4006 u22 22),Z191,Z191⟩,Z1182,(R u125 (R u101 Z2316 101) 125),Z3328⟩,⟨⟨Z477,(R Z4111 u60 60),Z477,Z477⟩,Z1581,(R Z2459 u64 64),Z3589⟩,⟨(R Z704 u94 94),Z1850,(R Z2696 u120 120),Z3783⟩,⟨Z897,(R Z2086 u43 43),(R (R u57 Z2929 57) u61 61),Z3929⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3953,(R u65 Z31 65),(R u65 Z31 65)⟩,Z970,(R (R Z2164 u105 105) u122 122),(R u125 (R u121 Z3150 121) 125)⟩,⟨⟨(R u71 Z322 71),Z4060,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u27 Z1352 27),Z2351,Z3397⟩,⟨⟨Z551,Z4133,Z551,Z551⟩,(R Z1656 u94 94),Z2559,Z3651⟩,⟨Z765,(R u101 Z1899 101),Z2796,Z3854⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3972 u43 43),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1051,Z2241,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u71 Z365 71),Z4078,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1447,Z2374,Z3446⟩,⟨⟨Z602,Z4152,Z602,Z602⟩,Z1734,Z2618,Z3707⟩,⟨Z795,(R u101 Z1937 101),Z2832,Z3885⟩⟩,⟨⟨⟨Z152,(R Z3991 u43 43),Z152,Z152⟩,(R u7 Z1139 7),Z2269,(R Z3314 u120 120)⟩,⟨⟨Z440,(R Z4098 u60 60),Z440,Z440⟩,(R u27 Z1558 27),Z2430,Z3512⟩,⟨Z674,Z1813,(R u56 Z2660 56),Z3758⟩,⟨(R u1 Z830 1),(R u56 Z2025 56),(R (R u56 Z2884 56) u64 64),Z3915⟩⟩,⟨⟨⟨(R (R Z271 u5 5) u22 22),(R Z4010 u22 22),(R (R Z271 u5 5) u22 22),(R (R Z271 u5 5) u22 22)⟩,Z1199,Z2330,Z3337⟩,⟨⟨(R u90 Z482 90),Z4115,(R u90 Z482 90),(R u90 Z482 90)⟩,(R Z1600 u91 91),Z2469,Z3599⟩,⟨(R u7 Z714 7),Z1869,(R u37 Z2710 37),Z3789⟩,⟨(R u90 Z904 90),Z2124,(R u57 Z3010 57),Z3935⟩⟩⟩,⟨⟨⟨⟨Z35,Z3958,Z35,Z35⟩,Z976,(R Z2169 u122 122),(R (R Z3180 u61 61) u64 64)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4065,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R (R u27 Z1362 27) u28 28),Z2359,Z3417⟩,⟨⟨Z564,Z4138,Z564,Z564⟩,(R u37 (R u1 Z1677 1) 37),Z2564,Z3656⟩,⟨Z771,(R u37 Z1906 37),(R Z2800 u120 120),Z3873⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3977 u60 60),(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1073 u69 69),Z2253,(R u125 Z3240 125)⟩,⟨⟨(R u71 Z369 71),Z4084,(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1473 u61 61),Z2379,Z3458⟩,⟨⟨(R Z621 u5 5),Z4157,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1752,(R (R Z2641 u113 113) u123 123),Z3713⟩,⟨Z800,(R u101 Z1941 101),(R Z2856 u120 120),Z3897⟩⟩,⟨⟨⟨Z157,(R Z3996 u60 60),Z157,Z157⟩,(R u71 Z1158 71),(R u37 Z2278 37),Z3318⟩,⟨⟨Z453,Z4102,Z453,Z453⟩,(R u27 Z1564 27),Z2437,Z3524⟩,⟨Z680,Z1831,Z2676,Z3762⟩,⟨(R (R Z859 u89 89) u113 113),(R u56 Z2031 56),(R u57 Z2917 57),Z3921⟩⟩,⟨⟨⟨Z293,(R Z4015 u22 22),Z293,Z293⟩,Z1209,Z2336,Z3353⟩,⟨⟨(R u90 Z486 90),Z4119,(R u90 Z486 90),(R u90 Z486 90)⟩,Z1609,Z2483,Z3613⟩,⟨Z728,(R u37 Z1879 37),(R u125 (R u101 Z2734 101) 125),Z3823⟩,⟨(R u90 Z910 90),Z2135,(R u92 Z3096 92),Z3939⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478430 ok2478430)
