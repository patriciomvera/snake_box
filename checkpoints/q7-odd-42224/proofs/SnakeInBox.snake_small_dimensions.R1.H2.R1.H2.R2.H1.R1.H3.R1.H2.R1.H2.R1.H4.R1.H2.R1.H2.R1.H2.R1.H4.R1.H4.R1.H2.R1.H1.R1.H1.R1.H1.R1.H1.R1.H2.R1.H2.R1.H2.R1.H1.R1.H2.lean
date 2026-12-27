import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s2478545 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3408255) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 2617548835) (lf 1026932878448541828) (lf 7449960551)) (node (node (lf 95118293049477) (lf 125354795368476) (lf 95118293049477) (lf 95118293049477)) (lf 58827831877675) (lf 5839167571) (lf 68727732019293)) (node (node (lf 86321931657363) (lf 15436636262) (lf 86321931657363) (lf 86321931657363)) (lf 35737416572945) (lf 68725718605853) (lf 3408153)) (node (lf 10477894764999764770828) (lf 1564735) (lf 1603336999258325028) (lf 3244363))) (node (node (node (lf 2483200005) (lf 12886007872) (lf 2483200005) (lf 2483200005)) (lf 55528088969251) (lf 1477229061658411016) (lf 7449976881)) (node (node (lf 1187857) (lf 138549740404776) (lf 1187857) (lf 1187857)) (lf 11068532859376786292748) (lf 12544200349672429731908) (lf 69827243663455)) (node (node (lf 47830836387863) (lf 16913129596) (lf 47830836387863) (lf 47830836387863)) (lf 2523156) (lf 139103322218701) (lf 3211559)) (node (lf 2214846491) (lf 96114251527134608856825886) (lf 13208400242012120989734) (lf 3539287))) (node (node (node (lf 188423) (lf 15436144742) (lf 188423) (lf 188423)) (lf 125905692598437) (lf 5167947789) (lf 2056403)) (node (node (lf 14027071633) (lf 12482797626) (lf 14027071633) (lf 14027071633)) (lf 8707709976289488437388) (lf 47834326425623) (lf 3227907)) (node (node (lf 10330320810210796666888) (lf 16913268860) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 1531963) (lf 140202833862871) (lf 3391797)) (node (lf 14966579351) (lf 1441187619047604256) (lf 15906726059) (lf 3408231))) (node (node (node (lf 84122371432581) (lf 15033630744) (lf 84122371432581) (lf 84122371432581)) (lf 1035923583082487942) (lf 663631) (lf 8389615675)) (node (node (lf 1220629) (lf 117660629778496) (lf 1220629) (lf 1220629)) (lf 16040452267) (lf 1794139) (lf 3195149)) (node (lf 50031738740763) (lf 9224227824150620029082) (lf 6913040483) (lf 3277119)) (node (lf 106113677910169) (lf 1859779) (lf 68726792429645) (lf 3424627)))) (node (node (node (node (lf 1597573) (lf 3539327) (lf 1597573) (lf 1597573)) (lf 11208532131) (lf 963883583311200390) (lf 7449927727)) (node (node (lf 918828891648401540) (lf 94569274638376) (lf 918828891648401540) (lf 918828891648401540)) (lf 96218878664867) (lf 5839151123) (lf 1711436586065690716)) (node (node (lf 117108525703317) (lf 17047249022) (lf 117108525703317) (lf 117108525703317)) (lf 97318524526761) (lf 68725718491165) (lf 3522841)) (node (lf 88521223397517) (lf 69823350956091) (lf 15369789637) (lf 3457357))) (node (node (node (lf 9463472261) (lf 1695751) (lf 9463472261) (lf 9463472261)) (lf 55528357437477) (lf 1925325) (lf 202317522370608)) (node (node (lf 2214731785) (lf 11543273516) (lf 2214731785) (lf 2214731785)) (lf 130304007577771) (lf 12544200349672429617172) (lf 14093884496544365527102)) (node (node (lf 84023517438318590189256710) (lf 15034122324) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 4228177943) (lf 121510330736797) (lf 3375401)) (node (lf 2080595991) (lf 140200686117039) (lf 15503777959) (lf 3211615))) (node (node (node (lf 1237127) (lf 17046757502) (lf 1237127) (lf 1237127)) (lf 1026913085091496068) (lf 14027432133) (lf 1728691)) (node (node (lf 1543675923) (lf 116560715481146) (lf 1543675923) (lf 1543675923)) (lf 3154468903) (lf 103367511405016791359471638) (lf 3293443)) (node (node (lf 10330573015638421438472) (lf 139653278580836) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 1414197357364863002) (lf 140202699579551) (lf 3522869)) (node (lf 18144022470681) (lf 12953575585) (lf 9224444023324234498218) (lf 3539303))) (node (node (node (lf 756688309946753158) (lf 139648178307096) (lf 756688309946753158) (lf 756688309946753158)) (lf 10920688686960707141640) (lf 1712335) (lf 8255266875)) (node (node (lf 1946329107) (lf 138551351017536) (lf 1946329107) (lf 1946329107)) (lf 8781505959783715651750) (lf 6107586587) (lf 3260687)) (node (lf 120407194837147) (lf 106115557187757) (lf 6913024035) (lf 3440961)) (node (lf 106113677893785) (lf 6778691653) (lf 139104127639781) (lf 3449251)))) (node (node (node (node (lf 1597587) (lf 10470088732) (lf 1597587) (lf 1597587)) (lf 12013854883) (lf 5436399625) (lf 140203773485287)) (node (node (lf 1302673) (lf 13087604776) (lf 1302673) (lf 1302673)) (lf 129205167038635) (lf 14295916691) (lf 139105067049149)) (node (node (lf 954848893111279762) (lf 14362992726) (lf 954848893111279762) (lf 954848893111279762)) (lf 864788446912544936) (lf 139103322218715) (lf 3326235)) (node (lf 103914654638229) (lf 69823350956079) (lf 15369543845) (lf 3424597))) (node (node (node (lf 11074117765) (lf 14228185172) (lf 11074117765) (lf 11074117765)) (lf 3020201989) (lf 1925315) (lf 1007735)) (node (node (lf 5436088337) (lf 116559775957036) (lf 5436088337) (lf 5436088337)) (lf 130304007577765) (lf 121510330671253) (lf 140203773386943)) (node (node (lf 963857191877664902) (lf 139652204838996) (lf 963857191877664902) (lf 963857191877664902)) (lf 170432221659174) (lf 1826911) (lf 3506473)) (node (lf 6375858207) (lf 864796144299262110) (lf 1876137) (lf 3514795))) (node (node (node (lf 1140924421) (lf 102264782405656) (lf 1140924421) (lf 1140924421)) (lf 3154452519) (lf 14832738501) (lf 1040503)) (node (node (lf 10109185061857406386195) (lf 126456320278586) (lf 10109185061857406386195) (lf 10109185061857406386195)) (lf 7449468967) (lf 122060220809366) (lf 3449251)) (node (lf 10805780629) (lf 103916399648923) (lf 123710025212065) (lf 3473719)) (node (lf 35736342732825) (lf 1597507) (lf 59930565189677) (lf 3375473))) (node (node (node (lf 24740957888517) (lf 105563585773596) (lf 24740957888517) (lf 24740957888517)) (lf 1333091880732491784) (lf 1712209) (lf 16980599003)) (node (node (lf 46731190542357) (lf 14228676692) (lf 46731190542357) (lf 46731190542357)) (lf 35737416622121) (lf 16846135515) (lf 3358995)) (node (lf 120409073868947) (lf 139100906021037) (lf 15504007331) (lf 3375433)) (node (lf 123708011454621) (lf 46734412128261) (lf 139104127590573) (lf 3391869)))) (node (node (node (node (lf 872488965) (lf 11543830572) (lf 872488965) (lf 872488965)) (lf 8338730055520019054755) (lf 1477229061658427460) (lf 1076488969238724782)) (node (node (lf 1433759) (lf 117659019165736) (lf 1433759) (lf 1433759)) (lf 1053944579064422562) (lf 8043744303020015894674) (lf 139104999932092)) (node (node (lf 17044108140563) (lf 15302516836) (lf 17044108140563) (lf 17044108140563)) (lf 12550824083) (lf 139103053766813) (lf 3244321)) (node (lf 8117414157133615939724) (lf 8523341883) (lf 61029808365607) (lf 3359063))) (node (node (node (lf 13221798021) (lf 1835143) (lf 13221798021) (lf 13221798021)) (lf 95119098552483) (lf 5436448837) (lf 1007699)) (node (node (lf 14026940557) (lf 126455380754476) (lf 14026940557) (lf 14026940557)) (lf 8707709976289488486564) (lf 990909030104334484) (lf 140203706269886)) (node (node (lf 13745439023113) (lf 138552827412566) (lf 13745439023113) (lf 13745439023113)) (lf 1581225) (lf 12913148743045081579550) (lf 3309867)) (node (lf 10671579287) (lf 1441187619047604256) (lf 7315742763) (lf 3457381))) (node (node (node (lf 22541666230281) (lf 10201194520) (lf 22541666230281) (lf 22541666230281)) (lf 6912598055) (lf 14832738445) (lf 2056315)) (node (node (lf 14161191059) (lf 13087801408) (lf 14161191059) (lf 14161191059)) (lf 12819243183) (lf 5973401685) (lf 3514795)) (node (lf 32437673631771) (lf 102816351084699) (lf 1013431976714698912) (lf 3391803)) (node (lf 10625612834976808796176) (lf 811075) (lf 7315693613) (lf 3482023))) (node (node (node (lf 9887797121270329483268) (lf 13892812828) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1384585) (lf 123159329751244) (lf 17114816699)) (node (node (lf 1946329093) (lf 1835203) (lf 1946329093) (lf 1946329093)) (lf 26941055115281) (lf 9224371956933029675162) (lf 3277077)) (node (lf 18143888236565) (lf 139101174472861) (lf 59930162520133) (lf 3490121)) (node (lf 123708011454609) (lf 117111747289221) (lf 1135037413930598572) (lf 3506557))))) (node (node (node (node (node (lf 1106053) (lf 3441023) (lf 1106053) (lf 1106053)) (lf 2885984291) (lf 1026937276495052932) (lf 8523735147)) (node (node (lf 112710479093893) (lf 126454307012636) (lf 112710479093893) (lf 112710479093893)) (lf 58827831894059) (lf 6107603027) (lf 1711436586065690716)) (node (node (lf 117108257235091) (lf 16912449603) (lf 117108257235091) (lf 117108257235091)) (lf 4362477609) (lf 68725718556749) (lf 3424537)) (node (lf 10478164982626875818004) (lf 4362592315) (lf 13134568224772871192612) (lf 3260747))) (node (node (node (lf 4630683653) (lf 1597447) (lf 4630683653) (lf 4630683653)) (lf 3020202019) (lf 12175328519692063703106) (lf 7449747505)) (node (node (lf 1140957193) (lf 139649252048936) (lf 1140957193) (lf 1140957193)) (lf 11068532859376786243596) (lf 12544200349672429731860) (lf 14093884496544902529118)) (node (node (lf 5838675991) (lf 17046683727) (lf 5838675991) (lf 5838675991)) (lf 20669825044) (lf 123709890863261) (lf 3227943)) (node (lf 2214846487) (lf 106115691405487) (lf 16040911075) (lf 3359067))) (node (node (node (lf 319495) (lf 16912449543) (lf 319495) (lf 319495)) (lf 125905692565637) (lf 7315628109) (lf 2056371)) (node (node (lf 14027202705) (lf 13087752250) (lf 14027202705) (lf 14027202705)) (lf 3288719399) (lf 52232641372183) (lf 3252619)) (node (node (lf 10330573015638421454868) (lf 17047486590) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 34638576050203) (lf 123710025162911) (lf 3424565)) (node (lf 14966841503) (lf 175926222913568) (lf 16040943843) (lf 3424615))) (node (node (node (lf 92918464454789) (lf 125354526933016) (lf 92918464454789) (lf 92918464454789)) (lf 1384489) (lf 647239) (lf 8523833451)) (node (node (lf 15944596496403) (lf 15033958464) (lf 15944596496403) (lf 15944596496403)) (lf 12819226791) (lf 6376104027) (lf 3162383)) (node (lf 10404368998033204142098) (lf 9224227824150619963546) (lf 7181475939) (lf 3350935)) (node (lf 123705863954585) (lf 1613893) (lf 68726792429613) (lf 3506547)))) (node (node (node (node (lf 1204359) (lf 10200743943) (lf 1204359) (lf 1204359)) (lf 12013838499) (lf 1035941177349128326) (lf 8523735087)) (node (node (lf 385055) (lf 102265856147496) (lf 385055) (lf 385055)) (lf 102816082665643) (lf 6107586579) (lf 208915598770268)) (node (node (lf 117108257235077) (lf 14227767375) (lf 117108257235077) (lf 117108257235077)) (lf 106114751783085) (lf 12839352759550854397980) (lf 3195163)) (node (lf 121506840682651) (lf 4362592303) (lf 15369789605) (lf 3539277))) (node (node (node (lf 11074084997) (lf 1105999) (lf 11074084997) (lf 11074084997)) (lf 2751766533) (lf 1794255) (lf 1657385143260282928)) (node (node (lf 3288473609) (lf 13087637548) (lf 3288473609) (lf 3288473609)) (lf 103915460059301) (lf 121510330785989) (lf 14093884494345342271550)) (node (node (lf 118207768879251) (lf 125358553464916) (lf 118207768879251) (lf 118207768879251)) (lf 7986470951) (lf 139103053717661) (lf 3408169)) (node (lf 4228112411) (lf 140200686117023) (lf 1071983720075411622) (lf 3277151))) (node (node (node (lf 1368199) (lf 85772107743256) (lf 1368199) (lf 1368199)) (lf 1026915284316102788) (lf 14832771277) (lf 137454121795762)) (node (node (lf 1812111379) (lf 117660227125306) (lf 1812111379) (lf 1812111379)) (lf 4228243499) (lf 103367511432038939215052822) (lf 3326211)) (node (node (lf 88520954929301) (lf 138553901154406) (lf 88520954929301) (lf 88520954929301)) (lf 1414197357163397146) (lf 8265145767599913156766) (lf 3359031)) (node (lf 35736342749213) (lf 12953559201) (lf 1941613) (lf 3211631))) (node (node (node (lf 1155085) (lf 92369446043676) (lf 1155085) (lf 1155085)) (lf 1333091880732508196) (lf 1695943) (lf 8255135803)) (node (node (lf 5704425491) (lf 139650862661696) (lf 5704425491) (lf 5704425491)) (lf 1450033) (lf 104576584825608357357961242) (lf 3293455)) (node (lf 102814874558611) (lf 106115557187741) (lf 15772459235) (lf 3473729)) (node (lf 123705863938201) (lf 5704818693) (lf 130307900350637) (lf 3187075)))) (node (node (node (node (lf 1597603) (lf 11274616839) (lf 1597603) (lf 1597603)) (lf 15235080355) (lf 5436383241) (lf 140203773485231)) (node (node (lf 1433745) (lf 11274936360) (lf 1433745) (lf 1433745)) (lf 129205167022243) (lf 14698602707) (lf 139104127525053)) (node (node (lf 954846693886673028) (lf 1835087) (lf 954846693886673028) (lf 954846693886673028)) (lf 864788446912512144) (lf 123709890977949) (lf 3440925)) (node (lf 6936696433977169445004) (lf 69823350956063) (lf 1062975421309026468) (lf 3473749))) (node (node (node (lf 13221601413) (lf 14362001415) (lf 13221601413) (lf 13221601413)) (lf 6778363941) (lf 1925339) (lf 974947)) (node (node (lf 5436219409) (lf 117659287601196) (lf 5436219409) (lf 5436219409)) (lf 130304812884133) (lf 120960574963908) (lf 140204511707358)) (node (node (lf 963857191810515078) (lf 15034138710) (lf 963857191810515078) (lf 963857191810515078)) (lf 170432221659158) (lf 69825364451415) (lf 3522857)) (node (lf 10805829783) (lf 1144019871287591070) (lf 15436906664) (lf 3375461))) (node (node (node (lf 22541666164741) (lf 105563317338136) (lf 22541666164741) (lf 22541666164741)) (lf 56628003282983) (lf 15906480325) (lf 7986798679)) (node (node (lf 10134659219) (lf 138550948364346) (lf 10134659219) (lf 10134659219)) (lf 7449600047) (lf 118211594469526) (lf 3457285)) (node (lf 10268876937) (lf 105015911276699) (lf 123709958095056) (lf 3506487)) (node (lf 35736342732817) (lf 565315) (lf 68726792478765) (lf 3408241))) (node (node (node (lf 42333143932933) (lf 10469531676) (lf 42333143932933) (lf 42333143932933)) (lf 1384615) (lf 663629) (lf 16980598971)) (node (node (lf 1677893637) (lf 14362001475) (lf 1677893637) (lf 1677893637)) (lf 3288719401) (lf 14832853147) (lf 3490067)) (node (lf 981871590655615122) (lf 139100906021021) (lf 15772442787) (lf 3408201)) (node (lf 106113677861009) (lf 55530505150469) (lf 130307497500845) (lf 3416479)))) (node (node (node (node (lf 1409359877) (lf 12482723847) (lf 1409359877) (lf 1409359877)) (lf 1351717) (lf 1477224662940811272) (lf 1144045712696787118)) (node (node (lf 1695903) (lf 15033761832) (lf 1695903) (lf 1695903)) (lf 1417261) (lf 1744981) (lf 1139548160517701820)) (node (node (lf 1677910035) (lf 15435874383) (lf 1677910035) (lf 1677910035)) (lf 102266595197074) (lf 123709890928845) (lf 3277089)) (node (lf 8117414155484147122316) (lf 69823216705583) (lf 13208400242012121219142) (lf 3408215))) (node (node (node (lf 7231862348606289805445) (lf 15301640199) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 125905424130211) (lf 6241787981) (lf 811091)) (node (node (lf 11879456905) (lf 138550008840236) (lf 11879456905) (lf 11879456905)) (lf 8707655931444491223180) (lf 120960574849172) (lf 3162371)) (node (node (lf 18143619768329) (lf 139652339056726) (lf 18143619768329) (lf 18143619768329)) (lf 1581209) (lf 12913288357382577569822) (lf 3440941)) (node (lf 12819095707) (lf 175926223028272) (lf 7449960491) (lf 3506533))) (node (node (node (lf 1677860873) (lf 13892780056) (lf 1677860873) (lf 1677860873)) (lf 88859811084653856798556166) (lf 15906480269) (lf 8523849851)) (node (node (lf 10403111059) (lf 12885549120) (lf 10403111059) (lf 10403111059)) (lf 16040468655) (lf 48934106603545) (lf 3547567)) (node (lf 32437539397651) (lf 138001260044443) (lf 123709957996704) (lf 3440955)) (node (lf 88521357631641) (lf 1614019) (lf 8389501005) (lf 3539313))) (node (node (node (lf 86321394720901) (lf 116558702215196) (lf 86321394720901) (lf 86321394720901)) (lf 1400875) (lf 114912791199888) (lf 16846250171)) (node (node (lf 5704491029) (lf 15301640259) (lf 5704491029) (lf 5704491029)) (lf 3288703017) (lf 1810525) (lf 3227927)) (node (lf 18143888236557) (lf 139100905906333) (lf 59930162274341) (lf 3539273)) (node (lf 7084274890716363292816) (lf 125907840311429) (lf 1067481769849749676) (lf 3539325))))) (node (node (node (node (node (lf 1204357) (lf 3473791) (lf 1204357) (lf 1204357)) (lf 6644080675) (lf 1630279) (lf 7449960495)) (node (node (lf 112711552835717) (lf 138548935098396) (lf 112711552835717) (lf 112711552835717)) (lf 10994736874783114616866) (lf 5704933395) (lf 208915598884972)) (node (node (lf 117108525670547) (lf 16913031292) (lf 117108525670547) (lf 117108525670547)) (lf 3288670225) (lf 51132995575837) (lf 3473689)) (node (lf 10478164982626875768844) (lf 35738356244527) (lf 1603340847750348836) (lf 3293515))) (node (node (node (lf 4630814725) (lf 1105987) (lf 4630814725) (lf 4630814725)) (lf 6778298403) (lf 1679555) (lf 7315529777)) (node (node (lf 2214731789) (lf 102266124582956) (lf 2214731789) (lf 2214731789)) (lf 97318390292645) (lf 12544182333624451366932) (lf 14093884496544902529086)) (node (node (lf 5838659603) (lf 17047347326) (lf 5838659603) (lf 5838659603)) (lf 20669825044) (lf 139103322218653) (lf 3260711)) (node (lf 4228128799) (lf 106115691405471) (lf 16040911047) (lf 3490139))) (node (node (node (lf 581639) (lf 16912539772) (lf 581639) (lf 581639)) (lf 774711505958748292) (lf 6241755149) (lf 1859795)) (node (node (lf 7674638256168252833928) (lf 12482895930) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 4228259887) (lf 103367511432038939215151174) (lf 3260675)) (node (node (lf 10330573011789929414664) (lf 126459138850916) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 1414164371814563866) (lf 140202833862815) (lf 3473717)) (node (lf 8191210140627843104918) (lf 12953575613) (lf 16040943787) (lf 3457383))) (node (node (node (lf 756683911430455428) (lf 126454038577176) (lf 756683911430455428) (lf 756683911430455428)) (lf 26940786663461) (lf 778319) (lf 8523833435)) (node (node (lf 1677893651) (lf 125357211287616) (lf 1677893651) (lf 1677893651)) (lf 16040452263) (lf 6241869851) (lf 3211535)) (node (lf 10404369013426501148690) (lf 9224218816401005428890) (lf 6778806307) (lf 3375425)) (node (lf 123708011454623) (lf 5704884293) (lf 59930162339885) (lf 3539315)))) (node (node (node (node (lf 1335431) (lf 10201653272) (lf 1335431) (lf 1335431)) (lf 15235063971) (lf 5436399685) (lf 69826438324327)) (node (node (lf 9961593105864873607174) (lf 105564391079976) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 102815948431523) (lf 14430150867) (lf 139105067180253)) (node (node (lf 117108525670533) (lf 14228774996) (lf 117108525670533) (lf 117108525670533)) (lf 97318390276241) (lf 12839492372788972978204) (lf 3244315)) (node (lf 121506572230805) (lf 4362592287) (lf 15906676933) (lf 3375445))) (node (node (node (lf 13221568645) (lf 1695879) (lf 13221568645) (lf 13221568645)) (lf 6778331173) (lf 1925327) (lf 202317522141232)) (node (node (lf 5435957257) (lf 11543371820) (lf 5435957257) (lf 5435957257)) (lf 130303739125925) (lf 121510330785941) (lf 115457101795695841518534718)) (node (node (lf 118208171548823) (lf 126458065109076) (lf 118208171548823) (lf 118208171548823)) (lf 7986274327) (lf 139103053652125) (lf 3424553)) (node (lf 4228112407) (lf 140200551866543) (lf 1892581) (lf 3318163))) (node (node (node (lf 1630343) (lf 92369177608216) (lf 1630343) (lf 1630343)) (lf 1368103) (lf 15906513101) (lf 8523800679)) (node (node (lf 5570207763) (lf 15033909306) (lf 5570207763) (lf 5570207763)) (lf 7449468971) (lf 122609976631495) (lf 3350935)) (node (node (lf 10268893333) (lf 139653412798566) (lf 10268893333) (lf 10268893333)) (lf 105016045559987) (lf 9371954918371161129118) (lf 3408183)) (node (lf 35736342749209) (lf 12953460897) (lf 7315742821) (lf 3285391))) (node (node (node (lf 24740957921293) (lf 94568469331996) (lf 24740957921293) (lf 24740957921293)) (lf 1333088032240467976) (lf 1827023) (lf 17114833147)) (node (node (lf 15944596496389) (lf 1695811) (lf 15944596496389) (lf 15944596496389)) (lf 26941189365801) (lf 14967087323) (lf 3326223)) (node (lf 120409073885339) (lf 139101174472891) (lf 15369789603) (lf 3522881)) (node (lf 106113677893777) (lf 6778560517) (lf 139104127639725) (lf 3219847)))) (node (node (node (node (lf 873787397950718084) (lf 11275395112) (lf 873787397950718084) (lf 873787397950718084)) (lf 12013887651) (lf 5973254153) (lf 140203773452463)) (node (node (lf 1302663) (lf 13892911144) (lf 1302663) (lf 1302663)) (lf 837765199746654370) (lf 14430134419) (lf 139105000063196)) (node (node (lf 954848893111279748) (lf 1835215) (lf 954848893111279748) (lf 954848893111279748)) (lf 864788446778294416) (lf 139103053766869) (lf 3490077)) (node (lf 8117288054694580748428) (lf 4228341807) (lf 1892455) (lf 3490133))) (node (node (node (lf 11074183301) (lf 14362402902) (lf 11074183301) (lf 11074183301)) (lf 6778298373) (lf 1053962173398220994) (lf 974931)) (node (node (lf 82209907429036952849055752) (lf 15033794604) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 130303739076749) (lf 120960574963860) (lf 140204511707326)) (node (node (lf 1253401) (lf 125358687682646) (lf 1253401) (lf 1253401)) (lf 170432221462550) (lf 52232909938719) (lf 3195179)) (node (lf 12819112095) (lf 1581121) (lf 1925227) (lf 3391845))) (node (node (node (lf 1677795333) (lf 10201096216) (lf 1677795333) (lf 1677795333)) (lf 6912548903) (lf 13758931085) (lf 974951)) (node (node (lf 10403094675) (lf 139650460008506) (lf 10403094675) (lf 10403094675)) (lf 11879702699) (lf 122060220711062) (lf 3482023)) (node (lf 720660063086346376) (lf 105015911211163) (lf 1013431976714698912) (lf 3522871)) (node (lf 35736342700049) (lf 581699) (lf 8389501029) (lf 3441009))) (node (node (node (lf 42334217805837) (lf 13087506460) (lf 42334217805837) (lf 42334217805837)) (lf 1384613) (lf 663569) (lf 17114816747)) (node (node (lf 46730922074117) (lf 14362894422) (lf 46730922074117) (lf 46730922074117)) (lf 4362477615) (lf 14967070931) (lf 3522835)) (node (lf 981886983952621714) (lf 106115557073053) (lf 8634112179769926238370) (lf 3424585)) (node (lf 123705863905425) (lf 55531042021381) (lf 139104127393965) (lf 3441021)))) (node (node (node (node (lf 2483101701) (lf 12483354682) (lf 2483101701) (lf 2483101701)) (lf 24741763391523) (lf 1477229060987322376) (lf 1144045712428351662)) (node (node (lf 1695919) (lf 125355600674856) (lf 1695919) (lf 1695919)) (lf 59926672416805) (lf 48933972369477) (lf 139104060407996)) (node (node (lf 47830433718291) (lf 15436734566) (lf 47830433718291) (lf 47830433718291)) (lf 20669825044) (lf 139103322218709) (lf 3178789)) (node (lf 8117414157133615890572) (lf 8523341871) (lf 13208400242012121219110) (lf 3473751))) (node (node (node (lf 1105927) (lf 15301927012) (lf 1105927) (lf 1105927)) (lf 125905692565667) (lf 7315529805) (lf 1666398940256026706)) (node (node (lf 14026940553) (lf 139649520484396) (lf 14026940553) (lf 14026940553)) (lf 8707709976289488486540) (lf 1761367) (lf 3187075)) (node (node (lf 18143619751945) (lf 15302656100) (lf 18143619751945) (lf 18143619751945)) (lf 1384601) (lf 123710025195735) (lf 3457325)) (node (lf 14966579355) (lf 175926223028256) (lf 16040960235) (lf 3539301))) (node (node (node (lf 2751602697) (lf 116558433779736) (lf 2751602697) (lf 2751602697)) (lf 127004935774371) (lf 8707854109071898083468) (lf 8389615723)) (node (node (lf 12013723795) (lf 13893107776) (lf 12013723795) (lf 12013723795)) (lf 11745452199) (lf 5973401625) (lf 3383707)) (node (lf 50029725442067) (lf 7010609527555859234970) (lf 123709823778976) (lf 3522875)) (node (lf 106113677910173) (lf 1630403) (lf 8389500973) (lf 3359091))) (node (node (node (lf 95117487743109) (lf 117658213859356) (lf 95117487743109) (lf 95117487743109)) (lf 32438747504683) (lf 123159329751184) (lf 16846119099)) (node (node (lf 5704425477) (lf 15302418532) (lf 5704425477) (lf 5704425477)) (lf 4362477613) (lf 68725718605909) (lf 3277079)) (node (lf 51129505521691) (lf 864795044787617948) (lf 1603340847750594628) (lf 3162443)) (node (lf 8265006124671624741008) (lf 125908377182341) (lf 1135037413527748780) (lf 3359103))))) (node (node (node (node (node (lf 1335429) (lf 3506559) (lf 1335429) (lf 1335429)) (lf 2886000675) (lf 6912925767) (lf 8523735143)) (node (node (lf 112711552966797) (lf 139648446742556) (lf 112711552966797) (lf 112711552966797)) (lf 10994736881380318601250) (lf 6107619411) (lf 208915598884956)) (node (node (lf 86321931657349) (lf 17046683715) (lf 86321931657349) (lf 86321931657349)) (lf 4362477585) (lf 68725718556701) (lf 3490073)) (node (lf 88521223397525) (lf 35738356244511) (lf 15906676963) (lf 3342667))) (node (node (node (lf 78582687194285503361908741) (lf 1597575) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 3020234789) (lf 1794253) (lf 202317522370640)) (node (node (lf 5435957261) (lf 105564659515436) (lf 5435957261) (lf 5435957261)) (lf 97318390292621) (lf 12544200348022960848916) (lf 14093884496544902398014)) (node (node (lf 5838725143) (lf 117661971955796) (lf 5838725143) (lf 5838725143)) (lf 20669825044) (lf 139103053717709) (lf 3309863)) (node (lf 6375612447) (lf 140200686117051) (lf 16040911015) (lf 3277149))) (node (node (node (lf 1122439) (lf 17046683655) (lf 1122439) (lf 1122439)) (lf 1026915284316102818) (lf 100344827939109294114897932) (lf 1859763)) (node (node (lf 1204243) (lf 13893058618) (lf 1204243) (lf 1204243)) (lf 7449485359) (lf 103367511432038939215151126) (lf 3285391)) (node (node (lf 10330573015638421454856) (lf 138553766936676) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 1414197357364863018) (lf 140202699612375) (lf 3506485)) (node (lf 1318945) (lf 12953575601) (lf 15772442795) (lf 3506535))) (node (node (node (lf 756688309476966532) (lf 138548666662936) (lf 756688309476966532) (lf 756688309476966532)) (lf 22542605918217) (lf 909391) (lf 8523833403)) (node (node (lf 46730922074131) (lf 126456722931776) (lf 46730922074131) (lf 46730922074131)) (lf 16040583343) (lf 6376087579) (lf 3244303)) (node (lf 102815008792731) (lf 9224227823600260169882) (lf 7181492323) (lf 3408193)) (node (lf 88521223381137) (lf 6778626117) (lf 68726792233005) (lf 3252619)))) (node (node (node (node (lf 1335443) (lf 10469212167) (lf 1335443) (lf 1335443)) (lf 11476983971) (lf 4765294601) (lf 110621361574202983892762670)) (node (node (lf 1187975) (lf 11274838056) (lf 1187975) (lf 1187975)) (lf 129204227498147) (lf 14698586323) (lf 139105067180221)) (node (node (lf 702645114753925252) (lf 14362001487) (lf 702645114753925252) (lf 702645114753925252)) (lf 106114751766673) (lf 123709890978005) (lf 3277083)) (node (lf 121506572230797) (lf 8523358271) (lf 15906676901) (lf 3391829))) (node (node (node (lf 10000375941) (lf 14227767303) (lf 10000375941) (lf 10000375941)) (lf 55528088969221) (lf 1794243) (lf 202317387923504)) (node (node (lf 3288604689) (lf 13892943916) (lf 3288604689) (lf 3288604689)) (lf 130303739125901) (lf 117112149942421) (lf 140204578693311)) (node (node (lf 711652314142883974) (lf 138552693194836) (lf 711652314142883974) (lf 711652314142883974)) (lf 170428463366166) (lf 9298167940976811344076) (lf 3457321)) (node (lf 6375596055) (lf 140200551866527) (lf 1892521) (lf 3342687))) (node (node (node (lf 1122313) (lf 94568200896536) (lf 1122313) (lf 1122313)) (lf 2751782947) (lf 14027432077) (lf 8523800663)) (node (node (lf 1812127763) (lf 125356808634426) (lf 1812127763) (lf 1812127763)) (lf 4228243495) (lf 122060220809414) (lf 3416479)) (node (node (lf 10805780631) (lf 139654889193596) (lf 10805780631) (lf 10805780631)) (lf 105016045559979) (lf 9371950412022486253726) (lf 3424567)) (node (lf 18143888220177) (lf 869299194305052832) (lf 8389501035) (lf 3342703))) (node (node (node (lf 42334217707533) (lf 102265050841116) (lf 42334217707533) (lf 42334217707533)) (lf 1333091880732508168) (lf 1958095) (lf 16980599019)) (node (node (lf 1946361877) (lf 14227767363) (lf 1946361877) (lf 1946361877)) (lf 35737416622125) (lf 14832853203) (lf 3440913)) (node (lf 102815008776339) (lf 103916399599773) (lf 15772475619) (lf 3547567)) (node (lf 123705863938193) (lf 55531042086981) (lf 139104127590605) (lf 3375485)))) (node (node (node (node (lf 1089541) (lf 11543085063) (lf 1089541) (lf 1089541)) (lf 15235113123) (lf 5973352457) (lf 1144045712696983758)) (node (node (lf 1433735) (lf 116559507521576) (lf 1433735) (lf 1433735)) (lf 1053937981860438178) (lf 14698569875) (lf 139105000063164)) (node (node (lf 1237015) (lf 15301640271) (lf 1237015) (lf 1237015)) (lf 12550824099) (lf 121510733455517) (lf 3178785)) (node (lf 8117414157133615939732) (lf 4228341791) (lf 61029808365639) (lf 3539285))) (node (node (node (lf 13221666949) (lf 1835015) (lf 13221666949) (lf 13221666949)) (lf 88255274378863047984037892) (lf 1679437) (lf 1007715)) (node (node (lf 10805715085) (lf 125355869110316) (lf 10805715085) (lf 10805715085)) (lf 6936768500368374268044) (lf 117112082825364) (lf 140204511576254)) (node (node (lf 18143619768341) (lf 126458199326806) (lf 18143619768341) (lf 18143619768341)) (lf 1396180759831953430) (lf 69825364418591) (lf 3244331)) (node (lf 14966595743) (lf 35738356162593) (lf 7449976939) (lf 3424613))) (node (node (node (lf 2751537157) (lf 13087473688) (lf 2751537157) (lf 2751537157)) (lf 6912532515) (lf 15906611405) (lf 974935)) (node (node (lf 12013707411) (lf 12885450816) (lf 12013707411) (lf 12013707411)) (lf 11879702695) (lf 999917328870719638) (lf 3490053)) (node (lf 1269787) (lf 138001528610971) (lf 123709958095008) (lf 3359035)) (node (lf 10625473221738958618640) (lf 680003) (lf 7315693645) (lf 3457393))) (node (node (node (lf 9887797112474236461060) (lf 10469629980) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 1450153) (lf 123709085556881) (lf 17114816731)) (node (node (lf 5704458261) (lf 1835075) (lf 5704458261) (lf 5704458261)) (lf 35737416605737) (lf 14967070875) (lf 3178773)) (node (lf 1286173) (lf 139101174472877) (lf 1876069) (lf 3457353)) (node (lf 123708011454617) (lf 125908377247941) (lf 1135037413930598604) (lf 3473789)))) (node (node (node (node (lf 4630585349) (lf 12885426183) (lf 4630585349) (lf 4630585349)) (lf 2751766563) (lf 1477229061658427400) (lf 7449976913)) (node (node (lf 927837191354318982) (lf 126455112319016) (lf 927837191354318982) (lf 927837191354318982)) (lf 11068532859376786292772) (lf 51132995624981) (lf 2089087)) (node (node (lf 2080579607) (lf 16912449615) (lf 2080579607) (lf 2080579607)) (lf 2523172) (lf 123709890928797) (lf 3227941)) (node (lf 1302559) (lf 8523341855) (lf 13208400238163494748198) (lf 3490135))) (node (node (node (lf 73735) (lf 15435874311) (lf 73735) (lf 73735)) (lf 95119098552453) (lf 6241755205) (lf 2056419)) (node (node (lf 11879587985) (lf 105565599039546) (lf 11879587985) (lf 11879587985)) (lf 8707709974640019669132) (lf 52232641470487) (lf 3195139)) (node (node (lf 48930482233365) (lf 15436873830) (lf 48930482233365) (lf 48930482233365)) (lf 12886278296) (lf 140202833862875) (lf 3375413)) (node (lf 12819095703) (lf 1441187619047604256) (lf 15906726115) (lf 3359079))) (node (node (node (lf 2751668233) (lf 117657945423896) (lf 2751668233) (lf 2751668233)) (lf 783718705347707014) (lf 1695823) (lf 8389615707)) (node (node (lf 7748434236364146507923) (lf 116561118134336) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12819226795) (lf 5973385241) (lf 3178765)) (node (lf 50031738724379) (lf 9224227824150620029098) (lf 1859683) (lf 3211583)) (node (lf 123705863954589) (lf 1728707) (lf 7315497005) (lf 3391859))) (node (node (node (lf 95118293082253) (lf 15033663516) (lf 95118293082253) (lf 95118293082253)) (lf 32438613270563) (lf 1728595) (lf 2072701)) (node (node (lf 83418980732527781374738436) (lf 15435874371) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 3288702993) (lf 51133398294557) (lf 3375385)) (node (lf 51129505521685) (lf 1135012671898615964) (lf 1603340847750594596) (lf 3195211)) (node (lf 1335331) (lf 954875284410613892) (lf 1957999) (lf 3383707))))))
set_option maxRecDepth 524288 in
private def p2478545 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xfdc4ff84b90b2604240818a6f06f92aae3208aaa955f19042594aad838e19b4492866f12120b54498896f146a19044a18aab8aba11242594aa9837a05d2553c7690e9e255a552c087057d1b5636a872e954718ec2bf4aa1889a112c34e472d8fd21cb254fc38304aa255c4f4826e92fb25f439647818f02108a54dca050e552a3e2b0857c85ab19b44848925146a0b542e585ef0bea2a3c4a488bd0e8a08cc54bc6d50f7225561f485848db3093413542d58cda19bc484892505aa252436c80fb110e255434e837b117a08cc54b831e8db319b43378909124a0b544a486d9110e255434e837b06422a5e3a286d50f722a6a4b5c3e90f2b160431d84a48db319b433988d5152e0b544a488eb06421d1c36c87950e8a1b543dc873f0dba1d5c32c83e912d60744434833d114608b41c18581069218ec0be84a692d70c843a086cf0ece25aa54ec30314352a5e3368909124a28d454b852112852a5e336866f1212249416a8949152e221c07d83210e8a1b543dc8a91153722f41f485d914f92a661f489fc952f25541bc869c92d70e0c1de42d58cda0b5418f87410d9e1cac49289090cde2a5c475894312d62a4445e85ad0b62253445182fb14ed2a5e33682d5063e1d04367872b0b5a16c44a688a315270c0c53b42d58cda24244928a350c7e086c2c985b108aa112422888a3044e22f454888eb06060b5419087410d9e1d9c54983c2952b137c02f81489527071c2ae894285ab038407d80f7110e21a41bd82bf0582067416a81e706252a461bb869c951f19b44848925146a17bc2fa8949132e22f2546c0f709492a2e2fa869c95130fdc2c947838f4e1b1e21186c70f052a1e128839506611c1e3d88706950b18fc2b5896b0d292a0e4be87028da31d0c3a286d10daa1fd43dc86890c6e15fa540c37105220afa4abc65512ad29fe17e85dd14f528c633083990ca228c43424a7d8afa16142b08233045a22e42d7888894f719841c18685130e0eea3f8c04100860cd23dac7b50fe229e62bf86370d0929de12a826a94eb09541364a738a3a12ea3ccc0f7064d092e3ff8798848f091c003824a94e3115c2e084348ec31ba43e687608def000407f86bb0fd61bda537c243047a0052536c3f7096529ae29e8493099d29a61c783ba934b26943ab4a67891e12ca3fec7fd0ffe1cfa3bec97f0fdd1af635e877d084529961998331024a096412b897894c7196c3424a61864a263c3424a5f8fd21fd252ec5bd0c360b9c170835e94b719441c78956815b107405684188d5703dc19046a98d5618c43544a598cce0d1a52bc63714ab1604529c973063d29460f481eb11c5293e3fa87918fd21e4250bc7430e8e1b4436c87f50f2a285a526c65107320cca3bfc77f0845292e1c183488e2b1b6438a4a49875a0ebc04f4a478a821ada522c39911d5290e1468364948314ac51fc48d096928f63398679129d0e961d183a494530d841b281b5145128ee184809e94730dcc34c4a378c8a12d251ac66f0ce210d2519c52b06f21a62518c6a7145f27143f749e587520eac04f47bf93ca1efa516c9a3094928ae18c8317002928a616f809e944f1ee436a8745064d28961e189f7064d288e3a086cf139d28862e584fb0d2907ee2a9855d036e07ea50fc45308a21a5250ec66d0d29286e1c183b8943319843434a17894e18e43434a09854628243424a158fb21fda509c32312e616021d2c3a5013d28463dc87d90f25283e3e9862e941b0b640da809e94171b543a24a098fee1cf63ec873c940f1f4c502c7f30f69280e1d383609403123c25a49ff8d2e1a74337896e93fb1204252470b8fda1c2a4fdc7430fd21cea4c4c9890f6927e62f8869693ef257c3b347358fda1cd2478c8f1002927d6418890d013d1ede3f487b693e7230c40e801493e324f44a489350a8227be33686b293db166435247258f9a1c924f5c5ef0b26114434e49e992fe1ca24f3c1bd02e527963ff87d093c70e6435349e18286277e3a587ff0dfd277604684230dca1fb43bf49db93020cca4ecc51f0969275e295869893ab19b434b49d38a3a12d24e8c9870785273e3b383c2939b123426949cb930a1f4a4e4c9c50fa1271e35289af935e1ff23e1c7e90f851d5636d8754938b1ffc3fe49c38f861fa440149c18372036c09749bf8c0e18a24dec1d1078526ee29886a29373200c3a7c7e90e9d26de247864a936b11c431549b38b961a5a4d8c2550b3926be3ff8764935b0c843a4c6db0e9126ae24684ce935305144d3c7410fe61c024d2c7ff0fdd268e4c687469343040c24884b48fbb1f7431e499f8caa0cd24cec4fb0d051bb603f82c08d9b023436686ec933701fc04f4999844e0c7a4cbc233063d2656116831e93271a244c8c321131f258c3fa498d8db21e524c5c987077926263f98766930f1d9c4c2c7f30fe1260e3ff87be93031d944bfc7ff0e9525f63f4876892f7056c0ac89798002023435f87ed0dc925de00086c38d861b024bac57f12e71d144b8c7d90f711db636d876c92df1454293843492db045c199478f8fe61e3a4b5c5110a4210d24b4c09101260ec24b3c00108461b043f3878092cb147434a49638da21d0a4b0c6610d09257e3f9874092bb0dbc1aa82bc92b719d433b843492b307bc0ef809e886310c400a495784aa0cc24aac5190a5a10d24a9c2590c1216724a8c2fd0775) (q (ReplayFast.packedGroup 6 0x224633e84f890eb15ac325485786320c5c21744b990ae116415e84550971215e22b8453097120c633c835e905b018c06248278cf2280a411c36906160c3c40848218ac61f7240cc5d5113920461d2809f02ce0d723ffc68b0d0a1404284865d0f0105c60b887f3862e0d923f6c641096d1fae435822d110105c633e842f02e20c641b2417182e210ba3f4c90d051a0a44004871d80221f7a2f0caeb12ee1c743c085e1046d1f9e46e82910012237414682910fcb00443e644f386de13ca3f1c66114c11f8632b8aaa802b20e400a47d9908a1f623ebc80d0fad1f3641087cc8fbf20c447847c5906a1f123d8c8410f611eb640887ac8f4b20f43d247a390921e8a3cfc8150f3d1dfe40c877e886b20b421a4763807a1d8a1eec04d07b90f4641283d0881311ac204440b88d6102a21ac8270869004e00984348013002421a4011802210d200ac8f900291f6648280148faf215c00a47cd91b200523e2c8f500291ec648080148f5b21d400a47a591fa00523d1c90900291e7e44880148eff22ac00a476390460052217c42f00290f761ee801487a30f4400a43df87be0052212c42500290f6e1ed801487c30f8400a46cb8ec61b2a388c7630e21108e3d68422811b1eb404640018f5a0002362c7cd0d891c8e3f387228e3f1f9c38f46fb8fce1bea3b7c7ed0efd1afe3f686be8dc31fb437046d78fd61b5a068c76f01a11cce3b787328de71fa437947758fd21dd2378c7f30de11d663f987588ddf1ec437746e38f621b8a364c7b10d911e2e3d8879e8ef31ec43bc46eb8fb21baa013c7d9004d1e263ec87d68f0b1f643e247778fb21dda275c7ff09d51b9e3ff86e68c7b1f8c31e46f58fca18f2379c7e10c791bc63ef863c89d71e8c27546ef8f4a13aa223c78b088d1bae3c4844688471e1421140d18dea0342373c6f101a11b8e37980d0816b1bbc05a408d8dd6023236bc6e301191b4e373808c804f1b4c01346c98dae009a000c6c900011b1636280008d971b2c0004a658ca62992279c42f09e51d86181876095cb194c5724ac180822b02564c3d9159129762378a5c9557136c59a4a858a362aaa540c3e11509254e32a89528c1f17b4540425b8086096a29dc4670c1d14e6232853887ff119429d4129808204a2032c3db07fd011e023806480d3011c034447b88d211ea23ec46908f911e6234847882670124099412f809204ba098c0490261098602582608c3311bc30c425f8096097a2a6c46d0a9912661ef849888030f6c200440387b6100a30bc46f0c2d186e237861a8c3b11bc30e457587c215d22a7c46d0a9d152e236854a88130f74204440b87ba102a033c04700cd2bd61708af4938301244e04b3b8c0e2ce62b0859c95872b0c3434b378a82155a59ac4810246131a1b1c36301192c662838b188d7f1afc0004b338eb21fcc4004b3192e21612597c7fb06921d763b7875c8eaf1ffc3ab4a0d817e283235dc001046e1aec3f5871c8fbb1ffc3ee4b2d851a0d7a595c67b06bd2ca614782188e1b03f4361c16300021b0c3864b278a62133a278c4f109da1ada22cc45708b20af2592c67b05220d7a591c84d045a218a590c67b0b7a1ad258fc3a70d712c7629b853313b91c5e04686e30fd61c5a58dc6110d692c6607d895a962f11b4234855a962b095430385a09627196c343476185e60c14374c3a10ec202321b1c7cd0dd10d761b1864306b92c4611688b69457115c29744f389e62c440c9808114552c4627884f306c12c3e03f8192961b0da41d383ce96170c8c397826a961304ac2684b078902128a3a1c65b0e852c1627784ed099d2c0e237846d112a247435c8b018702255a57fc6d1063d2bf6119822711392bee2a084cf0c821aca52fc4810991256e3a18320918719e4461895a8e871d0c52f868695f3045c57bc53109a12bd62e2829695e708e414682b695e30a3410c4aef8cb61a9a576c07f03ce0672575c7eb0d760002574c12302892b9e2b8864a95cb101c20c84c504961dc2538c64107be1a6434b84ef14e12b8e077814095c3048c0a04adf8caa253256ec65712752b6e4c187ee95b30c8456bc9a309452b563b683bc8f0f1e1c2114ad3891a12da0a0c321134e0502568c22d04e12a0e0a38a8307852b3e2b08a77153615fa3dac7f30f692b360a48acb934e0c82508c48109b20fa42528a110af92b262b3856912cd2b1e1c183b9158b260455d4ac38c72128a360c08d0dce1b8c3f387eb0d821c5c00080e303b12b0608f811b12f12afe1168322951f0fa45474a0b8f321cbe505872e957316c455c4abd8d0a272c3174abb8246195c1994ab98baa252255bc4070b3d2ace187830b013d28d62ea857c942b1a143dc857c93ff1a0c3dcca150f7125be2ea86848e071fa438146cf8cda250c16a89310c82274c3368909124a0b544988ab313fe250c367866f12de28d442486710c8212cc55583f908920644087855301a606dc2a784d308160f2c55ac5af067d2ace336866f1212249451a82d5126225bc320870988a612ca36dc6db0e111b96372808c9563289c2bf474b934e052236ec3830246195c199874b0dba2ab63b283bc8d9f19b43678a9d867623aa537c4070e8315842cd46cf8ce619b446a8aad076a0cf44518a6f129208b418f87410d9e1d9c54e4a6f8cda2494337890905aa24c44b78a35109219cc320863f0bde) (ReplayFast.packedGroup 6 0x19c45ad450d979e128c5ec850c97bf09ac00e826e97bb1184233862c87c30f7c1f0864a97b70bcc316862f05a215ec1354bd9894610fc252450d8d8e1e9c2864bd78d7e1c825eac48302be13fc5e784ea97a70f5c1e984a4870b0bc41c283ba97a317c434d4bcf8906138c2514bcd834a069c35341d98e2e07625e5c46708ca1a8a5e4c3d707b21f725e3c66707362f1630586a484d309a45e288a0977f22545df4bc59116225c4268bc501ee228c16a83210e7e25fc1258b4f11322cdc44d4bc58cce0e643288897109a03dc190873f138a1a9c298855711351c96333865107060ef43b2897f0eae2714526833114b20d245de86a70d4a046c08f82d1040e139c0b1825b0e4a1c3a5e1c0f7173d2f062eb8780977f002400980110f3d2ef61c48b78977703dc5d0c22d17412ee631487890e892ede303864d0d452ed606a8112976717342b1857e813302640488312976327243144baf844e2eb617d86e3063d2eae4fb831e8e3b002438e4ba986862dde5bb872a974f1d241914119844e1e643a2873d0e8e0be4151829f00ea01c408c46bd85460a7c03b82810d7a1b7a5d2c7990dc71d1436a8342823303dc13f827d05021e043c389770d9a12140ad81190dc52df646e8b7c974716ac48e4ba189be25aa5cfc32107122e4a5aac00916a92c461138b10973b1d1c4c68a8c9737010401f81449733176454bca970e891cbe3978270972f089c1a14b9594460c825c9c9f707792e463c28744971f0e441c986d2971b15842bf4b8b940a1dca5c4c2290afd2e1e2de8618970b074443f4b8384961bfa5c0ca070c512de633387aa96cf03ac07e896696af0fa42c04b438bfe18a24d7c66707120eec4d787aa967b14c423885588f57193430386a484d309a4497886711a603dc3d5894f12822cdc49c84db0d56048c3a3870716852bde3ba87d48f5703dc4a083990cce19442ab85310d4e20243aa874912ae0c8c4a5822d063b16b44a3426996c60c7445f88c910a2122c45280f7044e0c8c3a387450e0e1b543d5848b04d222924bdc00916ad09a617d826909be2d0a134c32900be09a23d5c48b114a089c07b83230e8a1d1c383873f138a25fc55d88cb0f56235459b88cc8f572aec465848b114a2314460865106660cc408b8251049e017c54a87ab0d320de443781cf158201c401347ab8c82196457b86a689170ddc5ac434380be09c218ecb63167a1eac1cc86cf0d321a542e5897b105e23bc48588df16a622c41bc822710f603bc18e873f0e8a1cf417c82fb072e0e5436686d305460a7c03a8071068609fc140878712ee2b0424586e692f70e6436786950d320e0407b86ab0e7e1d14125873d0f1225ec1bb837916f2089c5b3405380a609b25b3c24b0b960e541cb839907020bec151829f068609fc5c0806d00e22d9c242811b0dcd2e0644386b70a621f845c14b79917a1adc29887e115d722cc52388b492f723ac35b85310fc2238452388e28f570cfc3d586cf0d321a541bb83790b962e0441788ef121622c443d822701de2de418e874d0e7e1d5c57582fb01de0c743a2873d0e7e1d5c151829f00da01c413f8ac1066618c44bd834897031b3c34a869906f20ddc355873f12fe2e145c042f985f201b4151402787d6009a5c2c6ab0e7e25fc3ab8aeb044e2aec3a287890e7a1d1c38380f70b960bec151829f04fe2e0c0368071170a0d2431888d90236047c5b3cb6712112e160bd8a94970721fc4438b3710f92e0655d88bd11662cdc45a47ab8ca2199c3d58b531162089c5bc88010d4e14c42ab892896f324344af8759063a2de4077887a96a724341bb8b6916a51eae33386510d561cfc4e286a708ca25fc198824f149a047c35287f115761d1436a875716ba180c52c834909ce14e43d487ab0e6a0d8c14282f900b22dfe113827096cb00245b24b7d8026004400487cc8fcb1a64338869d0bea17b446e8b6900261f925aec65104a2182c19889b90d492cf64298b5d109e21744cc87450f122cf41c0839910d20b5434a86b50b9617fc17d8628967b2d7442789990e8a1e2439f897f12ae219443082fb16792dee02e897896f30de434e86990cb219bc338834902ae065c0cc802f08b600440894b5d90b60ddc5ae4b59918e2d625b0cb610ece2dde4af899896eb03bc1904b7392be2dc63b38b6f86060eea5b6c5d912a92d665b48b5896bb2da45ae4b6b8a62101426a45bb8b760006000873905092da634c869d0cde19c42fa800896cf172c2ae84710c5d2d9600880130efd2d8e1da833e96c30bdc1dd4b5f873219445268b4906612d7634c869d0cde19c42fa8b5b802600443eb4b598d321a7433786710bea2d5e009801113e52d5600980110f592d4e34c869d0cde19c42fa871d80261c725a4c25116912d463d58538969f2aec3f083810a621ada5a6c39515d52d2e13e89789693093c5604b47828a277c5264b4587d612a25a1c05f02890bb6560825105da09ba5a0c24f043a09b259fc5cb0afd2cf62ae85ad08e2218c2ec862e966b08a41384b258ca20cc2575c25104fa0cc431883468373224c447897881b706e406d813295570dbc03f82b694c3190425a4a03927a0894484c8f7122620dc4bc490585ea173c4ee490186de1bb247ec6110ade172247cc3fd007217dc16048f5851a2cac00948f186322c9400848d986660c84455c95f0e99))) (q (q (ReplayFast.packedGroup 6 0x1c01b87bd063628dc3a489b7063e25ec11985ed11492cc632a851d14e612cc070847f091a0c84465873f024613742038c048323147405f81fb0d32233c2e588c711160644428822d063e1d144b8858507c629cc2598109091e0df42fa85ed12f5064628e80bf03f6064434c41fb918e1904338866f0966114c4bd41919116233c116851d017e172c46381fb032217d42f6837b12f621bc24780ef09660c9c1f186d996621d120c8c8cf045a147405f85cb117e22941be82f7032217ec2e085bf173a29cc25980e1020a0434324832713e61d1410c86d50db12e761f182998b0a1ef4399834283231474229844d14e606442ae41fb8566091a05fc8c7173a324465488c90a3a1a5432086710cde2984259897b07f211542248a8502a206440fd810f06fa024c05f800f05320aec13a824899532e7446788bf1952232c64888c718e223442d7888b045a0c0c18f89630ed229a446a82d50a821a5435985210a2218444bd4c6f89be03dc6374c71903a1654638888b067a2144205865509be0fa457d86ab187a23543a388010c0e0e3c4c686a50c722a32638c30318e221bc62e837b114932a66548c9098e303ec12a8c70995b06dc2a74ca989020fa426c879910a20cf4445822d063e1d1c4b1898d0ed2128427d869519520b52655c7dd0e7d1e6626c83e909021e6443780f103a227f43cb86db0246050a3ccc37b114a08cc3cc4ca9860629a2648c8c70d2e1a74338866f0a4225ea5cecb9d119232a42d8888a98ff048c07b8c7e973b231c540851d0d2a1904648859109651e665ce8798995322fc18185ad11a2231c5408255194e235416a869509f6149443780fb16160c8410d873f0e8e164c4bf898d07c6255c254838109b2291c4654ca786060e3c5538a68994b131c5c1814299470954303833518ce1672650c9531581324646386710cde3244544897a993f19b43254c5b880e316a64ec78b0f8d326e4dc87aa9933231c64c86710cde32444bd85210d39326634c86970a22324264bc51d0d3132561818342992708f412184309923231c2f485ef12f5323e32484b4991b0d9c1af836b02e5322e37987f499130cd419886c5035a1bf40944c8793460c82642c7890ed5320e1de8c8193ee1aaa63ec2e305ca1ad200ec0f3003a0524380895f0f1e0c8c0128a8c98f708d4191401d803a007c5164b2d862e2cb261bc31902d60d8259ecabb186e1f82508c65101f631fa30fc135108a03c44a08b3d114216bc2d8894b0816251c26f83e90c3e24e45088afb129e193463d853118fa134c08b833911d231fe1c788d898fb11fc25283390f1a23a44e2838f0d5131ee26784d508fe045c25283390f1a23a44bf8c77871e0cca57dc541099e13543208495148e06fc0974a118bfe181c57d894e8c3f0fa42b084df0ca6101c50889fd0f1a1e4c4c187770b36187c20c4c3d92be1aaa60fcc3d0e061da44de4b3d9282211463b89470b5a252c2058c1f0e0e1de44c6878b00be137c078891f10862a540a281c7022e2cf449c84d509a6150423f865504aa046c4a78a8d09462f6430383eb09fe2b241908b910b392cf626f86530902101c583841f098a13ec59e4c1f98ee251c2d6894b0ea61cc402f891f1206210c63c830505e6195412a833514ea047c08d822b183d31e602f8c5098ef03c426f83e918df08b4637863b145b28b41914c758b2a16ca639c531038e155a638c22d16151b860c18185035601e437086e498df08b45094c6d836604ba635c25512ae31a62d08c678f0a1d42632c4b3096a318e01b84008fdb1fb42288a6098c3121c24489668a6b1324265848912ee14d262fc293043114d63c085350da50486090811d12f1317611482fb0bb22b3a62dc65518b618ec4ab8c370989316e32a82550b3e1f243aa895698b315044d54c578cbe1e1a4e8c9d10d15315630986b498a7298c4e5c9cb0c51314612a826e989f266411387450daa29d2626c375079d312e4b887f70d09312634289cb0c4d311e2ea822d188b1a14621c98f063d31063558c3f931e2862388c349019e058e1a383490b72058c3888786987b03c40e88a94985f120c27e8c2f0d0d30ee29884c49873177417d8abc986f1e2c3a94c35916a0dd443f49fd89b627f24dec30313792c1e26d8b0698670e644ab89b916f130c61cb83950da530be3fa87910941305e4898c168ddb0c3c3764c2d890a1292615c53115dd30a61c383bd03420d22613c1a3028930962b1857c97f3047c5fc460585e61812611c7810aca25da5e2c76f17c62f144ee42f185e20e441dd4c218e6a1b9260fc6e5183b087c35f4c1b87321a9260cc847120e277260bc83711ee277260ac301182707541e147838f06142a608c1a90691303e28185db0d05303623084670c4d08862b2822098172e6c5e989dc981319c45df4c0780b60522602c24b0991087610e824f04d5300e1988b4906653006128833097ff07543694bfd8ada164a5fdc271040209ba302c6050c512fe61cb833297ef1f2c29d4bf58bae17342bd87870d96121407384a497e72484009800900221f625f8c9c50aae2fbe29886a697db0e245b7471d921a1c725adc6710cde216c0048b5a97d719bc3388b7c97d301640e781488fcb1f944534be787021ad25f2c2fb0606229a5f1c39f073a1b925f0c3770f32089c4524221844215fa5adc85b0cde) (ReplayFast.packedGroup 6 0x347c4658637004a165c059878f0ac2233c2b4863b0abe195409a88c7060a0bcc16283350e9e200c16380e7119212344d58cc90a62070425b812f07ee037432588c313771a8c46a40e784aa03fc32a83350e9e200c2b4863700be345445f881b1182231426f8c9113be23540738be30f550b1e12a80ff0caa165440e840b1a3e232c31d8569118a206c02f8637004a165c059878f060a0bcc16283350e9e200c68a88bf1182273426a88c90a62137c64889df11aa039c5f186ac858b03fc46088c5022e2b044e688c909be03d41f584a48167095432a874d0e56200419a895704de045c08f876113761352012c0ff04aa347c465805f0b2a20742058655004a167c2d086370bfe02cc137872912fe0cd44ab81170702181c46a86b50c82134a059c2c701fe095468f88cb00be345405f88d31036231431183050c0e1884059874d0ea226143bb86830836107c27d83e309be32fc46440b384aa195419a8957023e1ba2012c0ff00be09543e4873304da09bc3e387790eaa347c4658595103a102c32a833512ae045c01284df139a2322012c2c501fe017c46088c5083a107c01280b319a9347e32a812309ba101c68dcd1b099218ec19a8d1d98ce167a68dc6550f421d5419a454d891a26ac4e68cc9038212d4276854c9a331954091840714bd2ec65d886a481cf039c07a86be9a2b0ed41318d149a2f13f44ee4d1581fe344e09a833e99bb150426a4cd18f56181c5d842658eda1d243aa826507752e2e08484ba96f708b4567471b938a1eaa07fc85101fe0cf444546fd8afa2e2c20c46f9817e234c2d88cdc8d8b197c34345798bb61a2a132c33104ca0c7a07fc851067622fc40d88c1118a15e446785ad11a2195412a8d130456087c18180ff0eca1d9c3b4897f12be1cb44ab8335064209bc1c5838d01922dea07fc851067622fc2bc88cf0b5a23441818d13043e08ac12a86551036230446283bb07860e2c1c680ff066a1d343a8895f0daa0c84137805d06c61b4c38d897701d2075a07fc851067622fc2bc88cf06060eec1c6838b0b5a234465388d51a26087c1158255103a102c40d88c1118a045c07f83210e8a1b54137805d0da625dc0928cd1119503fe08b8851067622fc2bc88cf06060f0c0e383bb071a0e2c2d688d11a26087c115881b1182231407080c902aa1b1435f804f0df21bf43728caf025211d40e98731080e03fc3bc84d9083d344e19d88bf1a1f0c7c3a286d515251a06181826a8af302fc469822d132a1cfc3a2896312e21fd468785790baa1b422bccd1107c602fc46984fb096611fc24688cb0cae15e42bf86810fb915e605f88d30c6e15e43424d11817e34344694d0f817e234c46483e91a1b17542c24d0b8f7a34263a489949a0f101c2644d0581c203bc4ec886e8e9703bc0e8874b064d340e07084fb0969340637286bf19ff03941904cfd8c5e18a423885ff0aba1ad428d88c299f708b45688cf98e5633de4af831e99eb17743454ad781ee264407b86870d5618e456b4cf38e8a25c42ea857e989708b42c28a57189533c6116826a99db173c6764cef85ea24144ee8ced8cba1a12675c65b0c0e1a8a674c60b0c0627721dfc989077d339e2ea8abc9417282c64a4ce58baa32c257bc05d08ea338457b862c99c717545378adb14c53386203841e8e831934303874099bf08b42c24a6f8c9e181c5374cdd8baa233a66dc3270e8a336636a8c9499a7196c4b74c9186720cec445885101ee230446284df00be334c657830505e6335c46885ad1921335e02f865504aa29d44ef822b19ab087c5604cd380be137c07b881d0e561cc44af8707157e05144678117024616b4465840b19a31354667c541119932be568826f119e09546574ccd94c60e3c4c54c538c0e314a665cc9d099527864f083329993134c26781c101a604ba663c7ab0c6e166a662c4070b4101de36b86df00ed32f63318cbc998712042624cc187220bd41e04bc18b9a2f0265fc48d096532f633289dc9977045c26a4cb98c76166a65bc56f0c9532d628a84b4996718ec2c14cb1845a2e32565cacb028532664ed83c097c314c43594bbb93ee0c825acc5d90c51229633885150d311efe5ac88a4817f02fc46641158f7e166a088c111000a04524efc33513be0512245c78b0e8d02fe24588c9017e0cec19c885111162f843a38745131a25c464c8377114a017c5dd8c4f119e32be2d688d0993302fc2458caf11912f8607b8be1157e32644674caf9932233c19d833910a231bc445448b817e147424588a50672222c113833b175a2142654c2fb068532464678c6f87d231ba638c2e70c31301607b88d883230bf41138ba4817f02fc45f81910be216b42d888a511a2222c4bdc2fd0f33089c4cc87450daa29da0c8c0bf0b9622fc4678191119225ec602837b10de03ec3cc888b045a2a5c1934799867a16bc42888d10f3231c44654c058322232446780bf0b9622946028b318f7a1d244cb497b9662064446488cf017e172c45f88c716b21a6445286710cde25ec226855d05fa071c1e18767140a30161f48a7c9663064446488cf017e172c46385210a4a1444437897b0bda22941f48b310f7a29f2598c7491662222c19e885101ee2e76119832696631d2411481fb81f60c9a0c8c8cf017e172c463851d03f6064419e85af10a223442b08b3107c6114c200857d000a)) (q (ReplayFast.packedGroup 6 0x34a62ee894696a72d4c458457b844a15ea693c3790a5a1a72692c2330bb22e32691ca3f18c612ca517ca2f16f134862b08ab69a3b0f9c1f689668c7b13243c5863c9a2b126432543378caa347419b4be18bfe2f82688c5d90466289c5c6461f8c3e24ba665c655080e048c665859a80f701ec0c94d058c621a1208ac1150c4d340e25b84b507c613ec2be87b90d1533f625b84b508a2100264ecc9d099133563be8682999f17745314caf8cb617546684c9191c20bf44594c2b91be0bf44584c2591ce0bf445c499d8baa26745fa4c2387322de25fac5d517192fbe237846d0d652f6e430892909b624ca141c78105061b4a5e2c53f0cee1ada2d4c5a908152b0e3a38963131a1fd45614b9397260c9a56bc4df15ad2ec644d8c6f12792d56002800f04912cf607d80ef10b91026026840890f321e45aa4ae58cb6193c2ea8bb10c06182c3428ce70fde11cc23a89c5163a1a9a571c47f0c722fbc27c4ae18ce619f45f942e385be0b8c10c413b886a004400983df07ba04ec3e2481d8026207224bc49701aa13e2541c0110012043a482c227109e22e4465c8b31193095468f481d8022002421a831b07c1206e11680e50645129625286f98c7615f22bdc57b17ea120c25246c58ac6308a302c5010d8904f625a80e1064504ee2a084ce8273089411a86bf01ff03a419040bf844a25da045c1ed03ba027a012c025111603fc04580bf0ca20ce445f838f01da301430240ed827204ec36040bf91aa02fc57188be817f022c012888b01fe04d405f88d3103a206c46088c5027a02ac4668705119616bc37c86570246234468f8257080e0bd426e805501da1a1431c84c90f421d243aa8d010fb70e3419940ed81fe206c46088c50fde1fec07687038e923402360cbbb0779174e32e85d30d0904f609e876b0f121d9c502808b004a222c2d785b10df2234446785610c5e104c2be413d8116009444580ff118e233436088c907860eec37c81c7027a0e0467e89ad0fb51b060458025111603fc09a881d0e0a232c32b812309b61204355873f0e8e092c4c68a5f081e2a32045c025111603fc09a881d01162b8c45f88cd0e06232c36088c90d56258c3b48a690e0a2352360c70311962334012888b01fe04d440e849b0d821c1657d85af08151c0e07f84dd01fe048c466802511162b8c45f808b1506071c0e8886f0e06051407089051192147c4ec84bb08fe0f8c2ab855d0b5e14c42388ae511a11c0e4668ae3117e022c07f87050e061e243b483bb07020e3c46a8ae1004a222c46386f919f92b8e012833911152b863d488c881170094445808b0b62233a045c08b01fe1aac3a28971004a222c2d786f9151e23424cec7b914c5241607f87a989b6048c07b89a90d55022e0458025111603fc09a881d1036230446288cd0d8216bc19c88d1081622fc32a8afb060e0bd446586e51a3e095c3d483b715c203cc07286be8f53048c55d88d90e9a03cc4af8d008d832354302c65111922334012888b01fe02fc46988c1118a0ce445f838f081a232c2468d0511b20c8408b873f09a22714615440d8ca2196c0918abb11b21d343a780ef130a200c531868715de1a9427184430b6e1e0a059c3070bb62412045c8cd0166232c07f8025111610340e6808a881b03fc08f80ff02822b8c07080f710de232428f8a3e8167195c07f811f01da1bfc0598abb0ea61e2c2068145028e03840e481a7119a21bc59e84c7119211fc4ec440d89ba03fa059c0250166222a076c0ff004a222c4bf8abb01670e34045c339117d009607f80b309ba017c09186571a2a206c46088c50d8211d401286db0eaa32440764025804a2344360847508e602fc46985ad119e175407f80b309ba048c32b881b118223143d087bd0fb61fec404822101161ea41f6840d133a13243028c608f53175432b857d184a18dc31d8683098e138c3b78bc507ff1ea41ff408b8f7a02fc469802511a216b446785d50116337c4cec02511a216b446780bf11a617543de82210ff61e84360847508e611c446680ff0166137409186571036230446283ed081a132c29a85310cba26742a946c1817e234c01288d10b5a233c2ea80ff0166137402f8bdb060a1b0464887bd045a15fc31b8c469923048c36d8755028e069455d4bdb817e234c01288d10b5a233c2ea80ff00be18bc3ed8733195d1b0668a80bf11a6009446885ad119e175407f80b309ba017c09186571036230446286c10daa1ddc4b88789084208841f68bdb0dca1afc07289bb93522afa360c7510e0a03b619a8145028e094412786c101da0762461c251049e25e22cbc1c1025d02ce465802511a203fc05f88d30b5a233c63785d51192123411680bf11a626543a286d112e213ec0598d10858f147c4ec81f109661574086844908010b164c280e78642340c34340b387c612ca012c0ff04aa347c465805f0b2a207420580b30e521e34137826d060a0bcc012811709a611fc10f82c4804b03fc12a80251a3e232c2ca881d0816195468a88bf1946235464888c9199e26aa059c02501fe095468f88cb0b2a207420586551a2a22fc4bf89830b3a181c46a8c911192273408b8334804b009407f82551a3e232c02f8595103a102c32a8d15117e18dc2cb80b304de1ca44bf89c5066a045c4e684d5119214c464889ba8167231440d80ff0b2a2074205805f04aa) (ReplayFast.packedGroup 6 0x11f4189844b03d60b6c16c819d0b562cb407084090c82196451e8651071e2afc39f8af992fe271462f845d95f21a9a201c36f19a20a34006800710ae2a240338403057a360c22e801311ea1fcc47e81bb0fd9360e6bc836f001a001c42b8d831b0223d26c1cd7906de334414682bf047200340038857057a208c16c831301221fb447e80131b03148c4a04d7b98de214a6bcc36f0ce61a5a6bbc93d113624a463788609ae729dc4f489569a9309ac2bf824d0abe0862672c95f130a2afc34180e109f606723dacb6f0f6a1d9a668c00d000e215c1b780871af223d212ec25d1a9128ee0068af3061a28ea657c2bd056e172c10d857e9887310c05d88ea993319cc4eb4c438cb61eac6688801060628145fa88e4959f227445088a3133a227a4cdc8e711ca266c6724a5d91d20c0c5674299957e25120c3c89d114632bc44f4067851a0dbc18b800d05321914320835f06ca35e40dd806704722bcc18682e3013d019e1b7800d000e215c146831700ce0a64320835f1af22a24322851f1aee29740c385b2951308f463b82be94bb147c1d68959033a04241d3833e830f0c5c146835f06ca06ec006854f030e283416c85550186027a0c3c28d062e0af415b820914b902ee5b787650ece27145028ce51292196c3d540679aee35cc18b828d001a001c42b836f00ce042414c86450c820d7c1b283811af206ec0c380bb057a0adc2e58c77043608245448a49074e2bb427d88e315cb35ec572830311412b96621868a959f22844a38acf12952a2652e85b2817706ec50682d9013e02ec06d8154830f35e4146836f001a2bcc1868a490fd9019e1b7800d000e215c03388f5165a18fc5448d77051a0d743208167030e19e46b988e319322b92544c23d0be62a22572c943071e2b9264cc06706de2cb4146835d0c820034003885711ea059c0c388e3010e0bac57984b98606226a0c3cab30972061c1e74067851a0034033882311c60dbc6bc828d19320afc10d806705d635f61c08d7b97560eea572c83711ee244c4a18941127a2b944994c99801a001c42b8c7700ce35e45068c9903760b6404f830d051a208c175838103f935de246829899330a34006800710ae0dbc0cc87f30a52004a63bc5eb18ed07f649e889b1ada238a033cd7907020c5c146800d000e215c1b78d7700ce0af415b858f041208342d98d7d002614a40fe844d012603140458d7b0c96123449981c71136218447181230cae0c0c64c4d7b8c820a620fec3a5149229741ab8199036a07f252ec64b14ba35ea6bfc4090b5535f633d85bd0c9635ee2d5848d081135e6146800d000e215c1b78317010e01fc00983a5149215cc3f9867b03760ecc17182e7056a17226bbc28d001a001c42b836f062e08e45798aab010e004c2b987f305c606ec04f4d7580be33ea6b9c00d000e215c1b786730a561a6c6b8c5f50bda004a63bc5f30025312e4a28a27994e23923f6c2d90fd9266e63b89568fdb208c1d94299851a0034003885706de0c5c14c87ed047a15b41718a2707ee004c2f587f3057e06ec4cd4a278ada08f425985930a5217ac00947ed85320a34006800710ae0dbc67e87ed096614a40c687f300251fb6146836f062e0034003840108a6114422a8aa5057a0834506819906ae192a14cc28d001a001c42b836f165a23d41ae86730fda14a4043816701c2042425983e308a60fdc55282bd043608e41758ab30532289c4508867192a1cac4af813c944f312c44e8a271a19312e66d8c4b10c50a6642988e911ca22342ea82989adf03bc0e88a249adb0eec4fb89949ad719b46b4c69708ae1a62044c197033602dc0444d6787322c9263dc95f0641290e023815490af0dbc0b6867d10ae290a2bdc0f718f615ec1914d6581ee128a418c3a710610e8e1d1835c9ac7181c5c04d618a4a0b5434c4d5f889212ea6aec40b09ad356e0b6819885a71a9c16986a29ab31ccc13847f38cf61fca6abc98f0d112cae14582b68b8317045954b09892a2c226aac38f1291354e115821f12ed3546190873f12fe236419881a304a21c5e38b81d69a9f232449c4a9b953625526a6c6430c921acc2d284ce9a970e041c186b70cf200926a4c3170ae208e45784d47891a26ac66481c119fa00140974d4586de0d8263bc7550f79317e3288c7697a705b40cd489182da224257bc6cf0a2a1a52286cbd30a19274e1828af691f30fe447c45fd891a274a2fcc57318bd0c562fc84290bf90c461888093062933be1838cee8a1b11942864d1b8cae346a47cc03311f134761e98d1c95c718d45714ccb89ba332a674c46719d1230e02188c299471944651412180820482635c65518d52c762328b1c97ab19ac5ea4cb98ca632e2630c3d718c130664918c1890230dac40841b9902606e247ac31711e9346626c8d18985f197c6174c5f862e317a376c3750dd923f633a88fc96cb22bc5b245a9809616a2570c67b15c1102e026840a9a870dbc0ce8197010205ac3d14d31924a00246984d4185220d9269fc38311b134f62f68696983b0c8418f80f9183934ee02e805712f134e64c7868a9a6f0fb411a85809a6b015c53a4d3389ba2b2a698c925002600443d14c4b8baa312a697c44908f50aae1bd85ed0d3900ae03e8005007200ac15582a5055a0d84062845d031605ca696c4071973092c4c18cb9099134ae33785e90d2d)))) (q (q (ReplayFast.packedGroup 6 0xdbc668828d001a001c42b85551512008c3f6c36f04360adc411822d11c9008e2aa836f001a001c42b88f50702024c1468cd11512008c04c899a8047003400388570026172c1b78cd1051a23d41c085b50126019c544831703fe208c41881e900460e9238dcbf50cb61c6c3d94023804625144a489570cb6326a011c1ed0142008c5c682998b0a0fa449640238f7a1d243d987b5129a0a6432d80228f6b25fc4ab4555801a001c42b801306de334414687f302ce28ec47a85731512024c2aa874181320b8e44e889f05c6086c5298bf485c70a3418b82e28aab0034003885700260dbc668828d0fe6059c51d88f50ae60c5c04c855505c7086417182608ddf08b44a242b1876a310c15845558aaa0dbc668828d001a001c42b80130fe6059c51d8a8901320c0c04983b50b9623d41c0867f00ce003c0bb821b0562310c52480a115ca13ec0ce80e1022604d43da89171076289432a8d508aab0dbc668828d001a001c42b8a8901320c0c04983b50b9623d41c081c7141a0adc10d82b118860f043b38a05075a2e344ac893c85631ed44a2425d845e0fd4686409983d215c4049836f001a001c42b828d19a22a2418b825d0132086c11682bf11ca172c3778554813309741b7800d000e215c1468cd115120ac404c831f12c61da45b786ef8702355433c8b2c8133024c12e80990b961b2e4ca82d18e8a258c4b887f514f10266668828d06de026415f42b184ba07a41b7800d000e215c1468cd11512239416882eb05620ada168c36f001a001c42b828d19a22a240f488e504ba024c2ea806711be15c418b82b10432093454d8cf0856308240f482b084bb07a412e806706de00340038857051a33445448093112e223412e8813111e224c2b8828d062e07fc006881905a2228c33c835f07022924050855504360c7c39f896312fe1da43fa83bb077a1a143458ced1a0a0bd432f85030666068c4ee4555856e0864175824d07761d943b3897f130a341419842d18cb60e3c3288ccd14c61fbc3fd897f138a1db43a48c5f06621a945e683bb06420c7c06482d1060e00840dc452f8cb6271c5b741e98aaa0c5c1468cd106de003400388571512019c049825d10460adc29781e904360af42e5800f0676044c0ce84fb1aae0c8a2aac317051a33441b7800d000e215c544806701260974411852f03d220c40ff80e1033a116400988f50b6a0e9405086cb0aaa225c07b833b10991b2e49580f70676218a2aac38106de008e2aa80e1033a13ec15b821b057a172c3418ce50fea1d343e988010f6e30346868caf07a6008c31987d518060ccc43480c90d4e06bc461455581c2064c0ab819d09f60adc10d82bd0b9605dc09a868319ca1fd43fc874d0fa61edc6068d0d195e0f4c01186330c761f543f8833301921bdc36588c307de06bc37787868a5f0dbc41886370cb625244518931195e1ef43a48abf01ee0cec434447988f203121dfc8010d4907a61b7800d000e215c146825d19a22a2403381f103d235da1d9c9a702850ac666880670126086c106836f001a001c42b828d01320ac42e5867f062e1d0433c835f14920ecc2aa83810436079c1df8b370f6a238a1dfc00f077d0ece22c852f002616f41d9474186de15541b7831311be23ac32d89550f7a1edc3a487f5157e1a0c07084fb14a206722aac3131af6237a189c7b507022cb432c8c46813308e41468cd106de0af4006882301320c4c201c28d19a20dbc15e800d000e215c00988f511fa1fb2189c28d001a33441b782bd1046019c10d8093062e07fc21b8313188d0efe24c8ae68627175432c86370cbe19741af857f07021ef43da874911be207c46d88d716ce2afa16dc4fb13fd06361c78d6c8127019c1b7800d000e215c1468cd115120b6c6b8892f128e0c4c57988a101260cec3a0409386de0c5c146840301260d7c006800710ae0b6c6b88cd106260adc10d8af31512019c49785cb038e0e0445088e90606251c1df895481270dbc18b828d08060d941af81bb001a001c42b82db1ae233441898af311420adc10682090436019c49785cb15121ff422c818d002614bc2de809314ba0ece35985ab0a821022049c8e9128e253c1d98555012603dc023886712aa1ecc0aa8b2792fe045c62f4a979ac632c23fec36f051a334418982b704362bcc006800710ae0b6c6b88a8900ce24bc2e5819d01c215564508947152e2afa201c00d000e215c16d8d7111d20a341b78cd106262a244a38af3114219645708a3d08b21134593819d01c2100c2aa8940880714c42018651157e1ff43534b2786de3344033800d000e215c16d8d71051a0c4c57988a11512251c497874103d62502189c00706de003442b828d19a22a2416d8d710b960c5c41182b10626228451d816706ba0d945068ae1137f115c0cc431391d20bac4a3836f06251f56319833086270a3418b822d08062c9c1358d49049a1edc10c87d50ae2252c18989bf129d2c9e11687290e5625fc502857f0abe18cc10c824d0661100e1c08b2d071e28f216dc36f001a0a346688317057e0af410d823905d6208c6bc88a111d20b6c4a583130806253a3a0cc6f10cd11f64c189c50e822edc2028b2688070e3c6b943138cf20d7c1c08d7285b735e41b78cd1051a0afc11c88a1001a0af441188e9000e215c544894700ce24bc106820918de219c20180c308f6) (q (ReplayFast.packedGroup 6 0x266e32b88e0930f17b46984459810e0adc22c8979806a0672492c65712710fe608683f9097524861f184ba923b043c67e491986e6326248ac4b3006e12d2488c4b3096a287c631490d85fa288c35548f58c6a137c6b248ed8b5e16b444e47438e860c7a46ec48d0c6628fc25980e107c6284a16dc6330c622384472822d118e1754070857f05b628fa463c633045a175455848af8a2622462498890912b249c637893490b718cc2ec8b8890af038407b82088fe70ed41318d128c4f33e41384555926e28fc496446d97560f0a234c631188d082649c8a3f125d063e1c483bc828f0fa4546409b8136082432687f28137063c490846908da245404d85551219026e0a3809b10b6215c46e8c7f0411026e19e809a828f026c19e814688d72a3c5038626828f2444235846d028d215e19c809a90530db434b4617880e13740918cb88413063c49089250cda08220c7c09b0c2e063a408c1231809026e04d88948ffb101c262474189ca02ca30bc617124a0e3c30b89250cb61d043fe87ab0fe71fcc48e47fd95aa20223f9c09b0b5e22523a0c1c7162e2452365c20112f1185e1da86ca88df176c284868a88bf013c137442d84060002215c5dd0d090a5e32d8c46842f326c4ab41f79aa61e020a3c45f099d02761f485d50942293c341409b8e82237404d885b03ee245204dc217028e0e6401286510fe60e043a088dd04c611ac23684cf1222048c464891d0b5a246411684dd00be31bc486809d052e185c04d800519fa03844dd4297866a27a4136409d88d602742378647062e097c2d5409b923a10ac04e809b085a192c6468571052e0da41b08173058e24523f9c135028e0e0410b874111ba098c235842b013a026c23786450c9219041cc802508be2444464891d0b56097c38d800f19191c6e107825e88bf11ac04d846d0e35051e3a088dd08d6026c236814706761c6c2674147922a24443a088dd03ee216c55d81230ea61c1c3a088dd03ee216c26e805f028e071c58b42178e8223744928217118e2fbc33689210cb211b423786b90702098c476882908be311c48c85ad16061d344af8759130a0c8418f83490d0a1a1c67680210196087c2ed84e512cd1fb6642862c8e830c0c1da8741071e329c48e85ad1ada24623a0c6cb12491c6e26a8495025d1b2e04e809b08da11bc35c8bef0cf20ec230ec227064d185e31f846b08de093412a8ba28b83354c13845558a3a154a0fbc1f7162d11e6116826c8807032419a42e3871e2c92158c2f7044e0a7a14cca69130e298a10bc46d08de2c7a0c3c11b0669054e1168a531961001e0a98007030d063e19c88dc830f0ce433983730532238a003c1530b5e061c34f867306e60a6418b818f0d3614b448a80070ae60a4c2e4821706bd063e3398373053224540c742998a4a1a6210bc2e70c39063e10b80070bd2008c0c7421786e619cc6b4418f927a24fc30388b501130bf404c400780460dcc3398317000e003c009816d0a320d940448217136e0cf4089418782a619cc1048023030e063c2d88948831f19cc1048373062e00346b586970d32149428c8013052617043f98a490316063c13b827908f10826237846d0d6624920c3c577076a054c1b986730b5e0c5c0c388b9184a25341198d6b0d2e17ec6be85c0830f15dc0a983730ce608246b586970bf615cc13981868413031445e418782a619cc18b864b06e603144578a7104ea086204cc5d90131054e0a985b1128d054e2d7894b1242008c45d80c59662349204ccb811a49008e04c8022817706b40a14093925603dc4314023804610a4049806706de00340038857051a334454483170176208c4188af3057a0adc22c85cb0436185c0628381074a07b40ce80e1030e054c4a283230f6a1cfa0a9cabf0e7e1d144bf897112ae0a62062c28d06de33440068823056e082401182bd089a11640338007001e0ba4408808b018a06740a98112830f228c44e8897113e196c3268561171a1ecc3de87b70fba1d243fa8683093e0c8a05dc02301260dbc006800710ae0a346688a890176061c1588a0d05c608e451d82bf02ce26fa171c00d030e0dbc668800710ae0a345448093004602ec1588a0d111a0dbc15882eb07020a34171820d057e115c0ce80e106272eec1dd42b1851a2bcc15b820d05c5061e05d80930cfe0dbc006800710ae0a346688a89165a0d7433c816714762234451838f030e0adc10d8ace830f0bac0c340bb86de00340038857051a3344544831701761fb4377822d1896252433c835f070207a65538b6e81770dbc006800710ae0a346688a89012602ec15e85cb03d20c4c687894483d32394473899b171a158412a865507021ecc59689830cf2167430388ea81770dbc006800710ae0a346688a8901260bac0f48b2d0cf202ec47288e711d6175454b40bb81260dbc0068cd1000e215c1468a8903d22cb433c80bb1aaa175436540bb81760ac42ea894483d30e042aa402381260dbc006800710ae0a346688a8911ea0e0401182bf057a086c41181e9080615564cd8bab16dd100e011828d06de0034003885700261fcc0b3840283d30a341b7800d000e215c00987f302ce334451d857311ea024c544874080470dbc668828d001a001c42b80130fe6059c51d88f50702024c54483170aaa008c44e888d104620c40f482b71146227c10d871a8047) (ReplayFast.packedGroup 6 0x21345918633153616946b183c513aa172c4ba8994829f026c0a7462781360cec6ab432b8cee151c359412d813604b4195833d0b4f1954432432b8b5e04b2189c0110fad0a0e1c582f50775053e32b885e825b2b7419f85a7025a26fc5d1840b06062e042a084cf09aa19040a786b70d66156c1c085ff08e21fb45b7412d95ba04b419f85a7111a0a0c47485ad08d22392141c633050616b4472822d132a2b7c3a283e307d225c446f857f091a237429384b70b962e345be810b020615bc47e8431042a327a096cadd025a169c3198313114216b444e881916ce1fec3fa87490f6e0c842be80e107c60fa4569889686272b7409685a7067e18c418185ad065608b449e89470a82352c5b783130ece03844c2868709f62cdc51f81eb12562c64440432b86060c7c3a286d504d60c7c4b1876906560eea2d1c0090022004c3d2412d8b4e0cfc141812d113615044f786110b4a2efc26a8521029e2cda141c66d0a8e124c6a686b30b46327a09dc3710d2d04b619f85a70b5a19b4319830302760094096822d15be249418f862707a6007c021873f0e8a1d5c4b8857f10b6172c2eb8a1d0d2e271c48988b50706093c1bd805d050621fa4e3c66d0a8227bc28885210c222072096c66d097a1a7c4f8893d0c2a16942a08a4709aa04b41d8413b8cda18cc09d822d15be0c7c3a289710afe216c2e5869706e222d41f48c8d116104ee25e869f13e224f430885a50a8229ac26a814f166e1484004813a865b21ac1968888933722d42f68c76924b08b41818d5e8b4f169c59f89c70812341449289c70d3e18cc33685ad15e608b456f831f07d21d1459289710afe172c4b28a1d15ee33322d3cb3f138e266c18185a7124b249423485ad15e5169e1268b3f138e18cc3368d710b5a31f42d389ef0a7e2bcc12f822d19e2003c1088ae70e5612645028ad49ae319b463e85a704be358c359821115ce070c27a854a9ac719b435a42838c620d241a3815b02be05644bb8282971714ac5c54d0b90ea312a5abc3e915bf18cc52a49cb93961a1256ec09b1aae0cf456e8adf1ac6194445185ad12922d5c234894e96af08b464689311a162d5a56fc65115bd358e32889429abf33e46784add8ca22b726abc65110d135462d7840a96af18cc5ab4d498cde19c46254d4781d6354a682c6110ade16aa5b5c11716d533ce2f4859299cb332425b4cd192e6160a666c52718ed32e60b68c76995f10fc20c4c9b84360c7a64ccd5f0ab9323628e88dc97df14845f74c858012004400987c498ff0bec08c4c7780220024009801498c700241224c4b87fa0fdc21a801100260f6a621c011002600243d84c0d8a4e2fbe2f78a1c87f314a41fc4baf85a20c7a5d1c655113d2e36024804d09a52e2663788b696cf18c44b74b258cae249a47ac94718de24ba476c6cf13ad231e494852510f518d634c85ed0a321c72196c51905b717b45df41c181c20f8c592409b8c6a026c0e086ab0e8e26342d885af028e0b6a0e0c09b038216bc58f409b838218d404d88970d5619543a3889f131a051c476409b826a0cfc5c481c101360cb432b889516ce03dc35588c70e8e24f4383898d152a23d40e384fb166d2d9e3188c4712550cb631a805f16ce03dc35584df18de1d1c3a28ad9128e1c1c36a84fb0cda051434c832d06ee2a241364b678c6624bc4958995045a1d14313897105f615fc5b388b09713026c09a85ad0816271c57d8b818caa24fa58fc6551259051e26f8146962f017c1374ab186f627e20e0c1351562070216dc6551289070616d85b3138e123404d81350816273426781c10a8e332409784b715cb03742c483f70c9619d40084acf8a4e2df24e3c65515c926ce5428bbe85b716b4567809b026a18c44d984bd091a271c58b8c4705b62a6c2d2893d0a821acc26886b90cea19dc0df83c9025e2a1400849c7936612342d6809b138e228433689110a3a226a4e3c9b3091a16b404d89c7045a2e024e3c9b3091a16b404d81350c660c7c3a286d512e20d0c17d833f170223742c0857f07c6172c25b8cc90b4a271c2a082c70a36143c58f86b2938f25044e388b49703251c49e866d16d314744884b678b96271e1bb89d4936716b404d81350c622cfc02f8af3188e08b459f8633063e189c3a282fb12e20cfc4928af3138e19b42bf837713652cfe32b8898964b13ec25d4b1f8cea297258bc63311da20646828d030ff603844d64b0389ba24da579c65712692b9632b893695ab2cfc4b24acf826a2acc558c6550cae2ac2559c3b51a252ac62d885af081624dc54dc48d1a8e134a54bc66d06f6275a544cafd16222222255c6450956164a541c4bb0b1a1a52540c3190029281e27d8a3e8b2f165c267409b8ca2281c451865101362ebc45e409b8ca2026c503c6550b5e253204dc6511146344c04d83770d9e281a04dc6510caa2534319894f0b5a25241168cf31329008e04d802294f3026c6b84a71813631da033c09b00cd297604d8a828277026c09d481d81362072045c09b0115002604d80088023026c0084a4f81362da2478c09b11e1292604d8ab29047026c41140138136004a51dc09b1491279604d89e49453026c5384a2581362a02506c09b14510e9604d83a4813f026c04f495981362562503c6330d2e27e42e58949045a27fe4ba831e938f195c45949bf8caa239a4d3c6551105))) (q (q (ReplayFast.packedGroup 6 0x317c18f8321022e038407d87eb0a4a0dec0f58aed149e290a46ec80b10aa21644318b2311ba00946ca87bd05e2365e6c9884a9b2b0fa466f8b6d0b9604ec4274d938a4a183a6c8c45d0e7d35662328d5e97ff0d540c9449f8faa167a0d3c1a70e2d0c760e68bfe85c7127c45082e3071e0c741818d6c893f0b8c24f8d590b5a20646c7ca631b1b1fec6c5c7490d5536261a38d5b840e096a6acc49f01ee0e3c5dd8b6e9a2f0f4c1ec857c939325640cc449f8cb6127c44983031391127e171849f10260e3c6418cc114c616b440c4cc18cb61fbc3fd89c50eda1a9457783bb077a182c0d383070e2d320e32d8b18893f0b8c1c7849e8c1b05ac6ab8196893f0c0c32d83bb0ece257c4c28c0f14c61a1c67685d509fa16b441d88fb19050b8e17188a10c1a252a171c3b51982227c6898893111e204c32d838f05c61eac40488010e922614190849f0d0d2f7632d8c0f071e29a414183bd0d0e33b418381cd1a2d27265e589c917b9355e28985231a8f355c33d8010985b068c6164cc18cb60c0c306883f123623fc1c7826516de14bc14c87fb0ece180c2ed868712be13f4641c31f0642351c3c0475d87121d725d3c303199e089c6ac87fa8df31be42534b5985fa2d623fec48109b21ff25bcc4fd0d0d2b8e2ee8c52947313a424281648d370ed434f849b02e101de296869a8033006403b47bf8d3219cc3df48918a3222424fec5f516f91a6e2f7869a82e305c447147af8a5a14645be460f8ce628e229cc72b068505c6494838f02e22cfc43080f71282196c190873f12c627143b487f50d4a0eec3108a6282e324a459f886102e214e41b8837b119a0e243074539916a14e40128373071e183a29cc6ab0712258c3b4895082e30e3c59f886101ee20dc47b89130c1e05c446686ab1906199c39f874703aa07343ab89c5131a0d245bc8bc70d4e139c49f86cd197a16b43d7893d0a720fbc4fe460f90fe2e14678417189be05dc30788b5187a1d9c3a6880102e1183e640895082e321fc3398d871072317c08d811f15c6071c0ea860f0a3205b46ad81710d35183e3398023107223dc4898c771aae183c218889b002e300a571c67301ee20dc47b891319820f0425c83070c1e138428c816d15c632f45e88bd9003a280c5d387968c1f19cc011883918ee355c307823f0861183e3398023107231dc6ab860f010210c2157c5ed05220ae20b8c081055e05c26adc5191ab5361e2968d858bea1a6a6c1c95f064535fe354850d8c72198c2864d7b887e110c2c24c2d80420ccc06486ca967f35ec4a14af381d6321c6164ac980ba230a365c3bb077a0cc405782c30d9512fe3b68749078603fc59f43bf8cb60e3c4bf89c513da0ccc25f8aee85c7196c58c838f077e27b439f87650fde0c7c1908af314c62c4c01080eb09fa140c2f08ac904021bd43aa82e293db0e3c4bf89c50fba27b41714af3871e0ef457981a3179a26e462f4d7d839604e2663c607130627146634d7b867a07f23aec667177a26bc404830705ea1db43a4875d077a0c846148d7a99e715ac6794d7b81f61c5a65ac48f196904e63728139063d35e6100825a9aef11fc31c845c9a9b03ac6a64c2d81d630b25b9c46708ca1aa2184c3091655296e5b980fe83fb238c44d838f194e24fc471889b060616b40fe460d871e183452d47b98baa1a0c3dc8cde9ae71f3418c864a88bb25fc4e2845d06650fe63f7868680cf019c1b786490c82123c24883df06be0fe4148800899d30d7c6b9836495f3114c2fd4047871e2be2016c02d008d2e363038b8c997b33a465e86a48253120424281289ae706ec0b9460d8c1a255a6b8c6671ace26e43534d5f871e09944048aee8c1b1d3c40187510f0a095430687aa97db1a94333838f16c22fb446e8b5d0c061d9410f822b12fe1d5c5e4832f149a0d241a380cf0001296e1c786070d5220243aa8a5a9aaf0c640b58d41002135362428ad89673095459c4d2184aa359a678c0fb0d81333628a8ccc996f09546904c8d81f60c82197c04100860cba019c033080102c60588716982317c409d4ba387d222da5c7ccfd007212da5c6c983138a167431b8bb69703261450c4b678bfe35fa044c60701112a0e5308a8280cb00240324b57814a1c5a4ffc63713fd2b3e63d880093ab145456749bf80c2027a178c76d0e920bc20edc16703b50bc617880ff81fe26fa178c2f1138e0ef44ea83c2967f0c043694b1b9756063a587c7d10c512bce1de83bb015e0bbc38b46a1820e040400a460d8c6e1a842ce43bf8ace183437883be95bf32ac18f413b8ce604ea42dc85b1779076e0ed819295bb02a438b4ad58a5a34c2569c00b02d62c3c04f4a2d85ee0f0a0bcc179069123b61bd88ec93e308fc3ef49d586022e3a4e3c1cb03a61b4a4dfcd53063d25d6020804514be20ca492c22d07d228b246ecbab17d9216e404876d17d91fb608081070fb11c4660887108c6719bc65b41b7837a06dc0c9446988d21ada313c5270625177e45d83751109169e1bb89f886270024009831280c3041c03081e702a9152633a8b1a88d3152404f41f38bbe01d415141e18cf230da0a7c3fd0486164a096c1f303c2027a04dc12d0676026c2d3833b029d10862ae84710841053e04d85ad10c60ce4426814f08d2219a0a7c09b0b5a0ce4591814f10c6189c3198b5710b918ce04d88630672) (ReplayFast.packedGroup 6 0x86c14e817f0b9619142488593111221ac05783fd00460f6a16dc6410cf619f414ccc4b096506361fc818d05320b4e19e889c853306341fc8b630d3e0ed459f8299128e355428e82d3128a0c0c5b787650ed625fc3c48829049a0b6c337867114c2168c0a88a8485b714744b289110b9619142468b670c510b4e513818d87f20cf41fc8b630532026c34f83b5167e0634450851d071e270c42d80250cce0b6c070810902a20c845cf886b0aae1cfc1978531138a0b4a16dc51d196a29cc5308a1f05b62592564c667071e026c18f8b1b0e7e071c5f849c391122a24490cbab12a1143602b8ac88533026c32d82990b5e248441d88fb122e25141c7850d0f5620243b687490eaa0ef418f8c2d1345248604d82990b5e09a44e1478f81c2248214ccb630f1e227448b88fb10761a7c24d83031aaa3284132804714d20a6429787fb126a1d9c2db85db162614cc4af878101fe1e0a513c3b5144d1e3e04d82971126204c447881914c61e3c3fd4bc38bfa05344e64b6387f2026c0768b630b5a24b419e8ca7112d27de4fb80fe96c7026c076892b031a284619e889687f32d8c42685b107f2219c5b1884d10c62f0c430809b01da21741c7851d1982282c42f808911ba213c333837110a1282e24685fd1aa233221fccb63109a282c2d88862808f196c2468a11008e13ec1fc4a118cb6026c2468a3f01c22842505c09b14152e9e131833e96c7098c5b14a098606196c2ee822718722e9c5048473003117e6082810d0fad0a4e14985f90b920b941304cc18d321a74320870916b532f6294851713d909a63268268996f2c74262411382d60d54089803515552cce04d80ec918323043338bc88df325fc55d432f92fe1d5c4e2832f16e6271c3918bbd07df199c6c48d66834f0fbc2eb86f8815f0eec1de8b6f060e0bd4449881311161c5c05786670d4e2ccc61440af877a0eec05781a68057109c0154ca18ca2357a297c09b0a5d193e328864e803300fc00c4b398caa2ce264cc66d14651036408840c88bb026c22e40478136011a015c091005529961978a6495bf026c56f4265813609925aec39d16b902c623080b0971b19345c64c5f8c9a331a327c3991ae100660518018877f193c1df46c587b21b12569c36f15a5194e3298d2c983f008c6a149e18136278246cc09b11b118361b7860c9813195c65b432d88ae0cb2602c51b1931204632b881097bb026c69f4b3b8136301256ec36f1aad2a661bd8d86855f0dc415747fd8ca61ff24f6c36f1a8d268e04d83329053026c198471b8a3a333222ac673105100ce22a803285bb0b7438d479589f6129a354c0eb0641198e183857b83a60f0a1e0c1d5060e0f020bec03f15b903b60be85b101d914361c7865b159e1eaa076c6630af62514331869f1aaa1434303867f0d52137c07b8c0510221aac07689350e7e1d1c5668d77138a27b44c681d11afd1aa633186a88d97136419089a31531198e331817d17ba1b2c6a88b3a8d97137c07b83e9187a1c045cd874d0ece0e3c602832110222bcc08f87470e8a243c479898d12e21e5411a86ca97bb05f419e8bc38b5e219234dc5af126d198e2ca850d07d2102c3318c3d0ece1d343e0879b1a321a6c59dcc3d0e9a03dc1908c5f0e8e045c4c6875d89a611fc0a3469b8ac2243c4798a691676295462f830704ae08d465046638d3605f419e880b10aa21643ae838f004a198c6cb4b279b2621f2508c38f1b220c82505c65b0baa298c3f789c517961fec40588550f1d270e32d85d514c61fbc4e28bcb0ff620fc47f878f871e2624660450d8a1a251c41d88fb122e1aa407b832112c61da43fa8bdc8d5305f4332c33d10c5143633289c30a1a252c2bdc5af02f914361c7891f1206210c3038a0b0a1a15ec354450d8c721654298850d1272102c0a384d5164e1e32286c0f709b6048c55d8a110e9a1e3c2864a0b923e240c42187ab0af70fa426f80f7101220043a4878f140a15ec25249c38cca17546c7466582fa0cf4433880b10b2196c2ea838f14c62c64660466381f626243cb88090f5618e433186650642258c3b483bb077a0c1c17a81cb13ba0fbc28284a693131db43a483bb077a0c1c17a8d7c85c70fa425342698c0e175432d8a630fde27141c786a483230a644a5417d82fa0644171867f0d36126c4c48135138600945e181c703a209a24e1c1910d360b8c0be89891b263044435888903a224324c4c893102616b444f838f0eba00946c98c1110d6222407d8bbb12a109a6134886a91bb1eac4e18a6e82fb064434d82e3071e2274449888f1026237401283e9131222240be886b0a4a0dec1558699151630220bec667071e33c407d81d303960c8439f874512c61d5c4e2876906922f1c3528a6902be05ec0be8cbd0c42188c375498995fa2db44c4895091bb364c43580fb0642258c3b4885b12a2222242dc67306e204ec54585ed0d3214445df419191ba1a6c171805f09be03dc09a867f0936282c2d68191004a2b340e381d110b609a629282688323364c6088c1f032221b2505c1350cfe126c5058c1f044e2a243f585250c1e0dec3df8269038e2f0a5f6c5ef16c9216e42d8882951714845454a4392ae22ac4ca48dd8d360b8c46e85ad071e329c1328b61101222e460880250cce2fb20c6c3030319237646e8303071e29a46b68b610eca1d9c45b897f12be)) (q (ReplayFast.packedGroup 6 0x25d6355873f049625fc5a745c587062332170c5c505c21862109c213001e3452469c483094522466c0888490b724e4523894090af151c44846e18cda19e44694579800e15e44838923108e0e2c1c686ab12c618c63fa86308dbf136c25e897517062e6a318c3630ed21fd442d40bb834a02ea2bcc3830af20e341c586ab122623dc41b89630ed21fd467684ff06c633bc6098c16803b1aac3a387070e7e260c07b809b02860ca408d859d0c7615a400e89088af3009433c85790c620e04003838b071a1aac39f874712c625fc1258707131a1da43fa87f109fe1b8426d86df0fc2291c48747e18cbe197442b46e18c621b842328a4711b91b8607b865f0cba1b8460545798af20092370c0f703aa0c1c5ca457987020e2c1c68679148e1adc2988d8d19da13fc1b186850af21f846c587a08af3001c2bc86df121e1b8405986ab03aa288a370c90f0dc125f607b86ab09b60ece09183b2912b225444c49218a8219046ae48dd88c6330c487485b99da13fc42bc9dd19de304a404c24b0ff91c3e27b89e68dc323cc41989dc8bcf140c2f346df91ee1b7c48345e78bce1a2a36fca4711e51b5e65984a68af3211c41b88330cf2291a27fc5030af10d8e32f8b7883032f2c32d891e82cb14145ec8a39030501e636b86df06c61c3c370807909fe060406781648e4b09fc52c46c18ce20042353c67b1a81182e65583208c07008c3d843c1871203f41188326871325dc111831e8603002c00187d685e30cc4199825904ae2b02155c2331241063e4d1897f0eca0f043a6895f077a236418f8283039a03940798a02811322e401189ed0f61001e00380af026a1a7c1788089031e282c6a8854c831f0bc42d882f1071e02bc0c78933127a048c2d7893f1346319c537418f81120bc4131838f000e02bc2d782ab004a147404d818f15760c020c7c66712fe1d3c3b288030d4e31cc0c74301921e23cc4198935126e0e245de89af15921c94404830705ea08d411281cd0e050aae3398d93192e2da41b8847f0b5e026c15584dd02460c0442b88808603137418088830c1622e2180c407193a29ba155c341126a180c305887c81130bc41c78007015e0ed4180865101da1b042d88d510b5e24ac535892d011209a4458887b118e0dec54582ab0e390c06178838f000e16c4180485783a203bc4f04301876a026c07686c1015e249c495826910f6364c012866711ba0c023bac93d18de24a214cc6410cde19c414c474b8bd21c72360c69f02e1188e43e88c91105161e28e89650bde17a42c38a83136e2972305c2fd046635ba301c8b312660dc428e87be89af135c4e084f88b6f19ec43a4537810e2722299c07f17fe2aaa297c933119224fa271c67d18950fe62b3859a800f001c2d882f0871307440778b9e85e30ed468980ae827b0c7c67f8d52808f0c0c4de897d0685001e0238941008e04f4450894705e202bc0038235044a0fe401283891206247c04d8269110a147c39281cd03aa138c39f897f138a268c5e38ac089c70e244218903123e0c846808857158a0a0a1fcc047128e0bc409e88a1000e08cc45d80af071e0fe2221c0ef11b10fe64228269110a147c011836f02fe124424687d9127204340408abb033a25fc0e38aac84d3074407786c0800f02bc00380250712199c18f873f12fe2aec49c848d08b9001e422838f04d2221418f873f12fe2aec49c848d000e110a134c38f0b6d04f6023894705e204f44a0417f87f212d209ec22d015e05fc49c848d060632546b7872b110a257c28f813c82ff02bc02f822d108a13743a5888502fe09a455d8cd90ea10e46086819c84d30e041c484e3004905fe11688bb05ee33e459a404785e2011c057869f02fe23ec48b8391126905fe0bf80af072608d4112838f0a5e2264134869a8a5f137432d809b0baa103453187ef0ff61fd44e2876d0e921dd43db8b730d4a1a9c1dd8d170c16188c29b8d01008a00fc20f440d860e11d467343938baa2eba1c8cd55081905fe1788297126a24f405784dd122e23ec41d865b0136126c1c8817f0a5e2dbc30187650ece27144c286a714c61a1c29985db0f050e46057805f107a098c1c0838907260e44012885b1512138c44081d101de2b3242dc05f107a245c3a5888109c6282445b44e380ce138a3d3c105021a00522dbc1d101de2e4a285c0330975138e01184438a3e27641fcc4b3122a04141ed43bf89ba24ca197c4e3090e1312178c09b01da24bc49582f1112e09a4180c5af12590bc604d80ed052e24aa14ec0330802114c15d410b87fa042a0c8c3010af5042e08584ba831b181c2cd417f8cb6026c17887fb1012298c34386050d4a110c2db8a5b0f0102be1fc833d031a2d8c1fc80af02fe16b444f417f876a1a7c59f817f0b5a246c47f840b071e0c0c5348bc30eca1da449b897f0e5a20a44d18125024e1434138821b044e22e42f88965144a35242c9417f82fe16b44a5417f893605fc2d6809b1ab2196c181883f11fe06441c78ca114d2173c2ed82650a661d9c3c086c70ff6257c3d3868701fe142a0bfc0470b5a24da057c3f916c6063434f83b5167e1654057840b1786329c44c838f080e317c3b283bd12a2071c44485f112ca19bc33889b2815f02bc65388a0815f2d8c0c6809b0cb6329c40a838f008e22641df873f0eca1fbc18f832114d20ef45318b1301ce) (ReplayFast.packedGroup 6 0x352c2a285b90cf200740e8887b06de008c61b87df000608fc040830913ea0c3455589010bee17cc3f445b9803a249c26e898a8657007409a83b5065624a2059c57901e6198404d875b0eae258c3b287ef063e0eec34282f50166340424382050de515e6330832107121cfc4b187570ed21fd41a483bb0e821a12065c661077a1d943b3875712be26141a3834906420c7c50c8685040616e406584e501e61782274c4e909ce131a28bc95f16e90e264c88a1881330ed409a833f0132145c0e88579071222ca2bcc7030af11dae07783b28e0707441c445798b6215e234dc4dd0765145e00e81350a5227b449440998132145a294c5b11aa22a6a28bc86d0b5e16c444180c511010ede08b88d88713048c0778d3285df14a428b8c768133007404c866d05de22c4444852b12321a5401285cb070616c445b83b71166048c55d8bdd0e9a038450288b514e60f8c53e42ef81320ed409a82ef0a5624640128389067e0e0c336852b076e026c2bc812315761d343a9895f0f16265c2d78911128a11fc26e8d068af324d4062869a876f123448843898cda1a5460685e9103a123c33686950b1a12ca177c099003a19b40bb83b5118e24a434a860f10b60094493838318562aec563874d038e257c4cb892b17de26bc29f8bc50ab20aae4b4847a8447080435d4099876a04d43b5833f038e0264012822313ce2502111c383003a088c45888bb0a3e198459b85b1116622dc150cabb0efa25ba111ca7f1379026604c89bd1175026600e81d5039a071c04c88b1116a205c45488ad0a3e026c59b85570aba16bc459853108e216c445c84dd0246347c45b84070ac2095c12c85d509961bf43d083ed0e05026633c83410132088c1c48951026e2eea111c837122623dc0ea81cd07160edc372873504461d144b1873d0ed21fd42e985dd0d161a143f0844505420a8c101828684470c7c111882c8133071c04c82ef0a3e2cdc2d8857905550bbe00e8135121620bc47782ef124e27b66a88afa85df048c55d88d90e9a25fc07280f312be0bba04cc381076e291c35a85ff0b5e16c42ee809913da26cc4a249ed8246177426e89ec813324d404c893693db194c587482d863e08c46804389905a2542177c76507120eec177831c937b16bc2d8894b018a251a3b5c3b5026a1dac01289bd067d279e53f88b4937b26f409a85b11aa22a6c1c183bd0eca25fc55d88b305570aac49a49bd803a22c453f892e8ed70ed409a833f0cf226f409a85af0b62354454d876b117222dc45989e18ac2048c4c089c98702352c35a89c38a6217fc665476b85fa0f0c3b2876b12fe1e244e185ff0d6a0e041558abb1269270e17e8b591a5218a24dec01d076a242c41788ef116224bc61585dd078627443b3876b12be26143c48321063e33b434280e501e6088c32f8967087618ba4d9c233175d262e49383b387660c824c0c3bd105b26044d140bf846a02fa364c3eb0d911d7653885928a67027c4ac830d0a6502de0cd80b7032d17de11f80810612256415b82c1052217dc2268523105a15642a2809e8a6f19e40b58add186e27b41d6853680c7018c11f803a82d317fc59c401d800e05a400e875d102224ea3aec169000e00741da81350d562cec3a38117131a0cfc2d88d510eba252227ac4f50a9d24365fd826f04a60482382c4fb15b109a62ea89d082d305a400e82688c6314644cd41698c6200741da813502d2204443e887f06571c140268afa82d305a428c852d09f626cc07b801d09be353463d874d0e022e6c47b891318ee1aac41485b515b21d1c241898d09520fa41f283eb127a259c2d68257127d05a600389b305aa00741da86ab0e8a25c40b48811126505a650e85cb0d320dec307898b0bde17a463b832b0926151c27c86b702d224324c5c8b5131624f24d9c00705aa00741da8d610a4a364c1bd8a1d0b96216c355874512e226cc5f789af0a7e2f144f7896905ce11ec1d881b50ab126ce40888b3131624d24d7cbef0bd220724c5c23312a9216e523854110b606d44f7890d85ce0ec242dca470a82216a26bc4930a8e135a42dc55912d2113423d4857836a0ec2318c6311282211400e83b5026a204438289388e17258c355460b8cc2182a318c631076a04d455a47058e0a0cfa318c01d0e1623dc489883716761aac61e811f12c61d9c318470b881604d457d801d19022cec35588110082047c4b1890f11e618c614186308af30bf456283ba80eb262c342401d800e00744a18007003a0e0c46a838d07160ed42bc894f026a364c44381d101e21aac3a387450e2a25c419f85af0b6225344a484df151e2b342e58d93110e0b5434a813b09f6148428888bd15b20614698848300ea028c2da8c18803b001c42d82d512ea00720b2c5210bea2872055c52506f9007600e83830049007642d800707020b5400e81d101562e14499885706e635ac34b8b2118ed02ae5238b26803b137c00e407984662db200ec0790d56258c3b483c301ee2b34055838d07160e0442d8d630bfe001c16a86b7126600742a3893f0a9231dc4868d6b06e22baa03cc6ab12c61da41e180f7159a02ac3a387070286026c39f897f0fe2263438a838d07160d041c0885b000e0b541da8a47178a364c487887d0dca1c2c0b2890d192201e41b88b2d1516005c47887c490b715e442d83830dc1216e2bc838110b6))))) (q (q (q (ReplayFast.packedGroup 6 0x2df2256c8a717ca10b6113826a884f101c68d440d8b12312c2c686750c261ad416f85c887f3095463585a10f921d54399833504d6049c3b043a3821a0ff425d439f8bda27f207ac0f516890e6e203825501360c7c39f874512fe260c36a8957066a167c53a839f073a04942b48d3a864f26a419343678d56122c68c434f8cf6138a186c51d15050c1e18282f313b90bd633c835f05c21ad2168c023109d06960d2817c85670c1c17a8716852b18a431786090161082e1058c71178909ce28a8626849318041fc42418c0a0eec1de81cb19dd08ee1488823057908361b7808b05160e8a105c53f13dd05c604d86cf0cda05c20fec6d5039b229c5f28b9681b30d3c16f829481af09d419f80d711d6073447280d9006a040c08487cd0ada08f4105858f05a20dfa06bc1cd11ca036401a80d703fa040c08487cd047a0dfa0fec0d711d2196c0e688e504ea223404d80e10436207c46d88d710a60c9c39f874512c6271436a87f5068608ec5318b1319da0c1417988710bb6188428089dd0d4a06c435140d7839a239413a888d006a038410d81fd064e1d1436a823b021e035c47185870a3a0a620fec1cd11ca09d40fe858f04e5073613a80d9006a038410d8577048e2d54159820d0d3e073459f82730481083606c82750aee091c15980350492083410588eb05a2038410d8241848223a2168c6cf193e12b434a42738a3a1a54337867102a22a145be42418baa07561688324839b0384087832706f6258c47487f519a506de1cd8347059a1a9206cc03501c2086c0e681d511d20c9c3a289630daa1fd40db888d0b22162c2d688e704821f3406c80d70966192c27d86590d0d090610d823d17ca29da11dc0350436042408288530f9a0d0c11e8be4836f038410d832712c61fd401a82410476229c3e685dd01b2035c3f18685117e19642db81b70c9507560e681d504e50c2634c86971ad214542f48b7c839b00d4070821b11ca09d444682470492082c2d98abf039a23a415784ad0a4e14543198b7c855f1a7434c867114f10a8606a80d70d4d09ce64b88e283ab19bc3388b7d0a4e17bc34e41cd8baa0b420cdc427086617ea0c7c6730d31061639f831e82eb25fc09fc255133d04de1c1895681cb12442478174819706bc4d14031848e00d40188375032502ce387836680d70f541eb84c8805f2acc017809901661a7c47681350a52032c035866d02ca25942f885ed16d2123c40e40cb8cda0dc409d86990bda1c6a059c01d0cda018c43d81d111de242c09a85af0b6209d413b8b1f125a24ac2b08b3d06421cfc3a2896312fe25c43b48d37016600941c18a1b060e0bc2059c66d06e20abc6b5869900fb1c74288892880c70dec54c86350d2d00be559809905360c34017802501960e0c4a0866100fa018c0e681d501e6039409b88f7122620dc49989a301661d344bf834712be26143b2831f19da0a0c21640cb805e0094186813f01320a6c2d8838300c6032c077888510fa220433082a08197147c03180e113b212ec248848f006602140e3807d0dba24e2042c1951552155a03ec38313020104091890f11e6032a031c38317ba0104091811f1272243c4798578805f063c186813f013200bc031806b90fe03bc03540638b6209dc13a82730b5e0c240018085147610340c2807d00c603bc3a683e3110a220c4408a050ac228d2042c0030cf22f140cd86b70d6a01f404285450012184c04f43098cf233f424884e90f5a074418444e98c921914578402f831e0c34070802f00d72e1449983bf076500be0c7830d027e026409a802f021e003c035402f827e09dc13a85af01c2063c1868099005e066c206c321115606120cdc0050cf22f1435b86b50e1e066c00482910b7a0aea0cdc4290a36186448a828b0c920d9a0c2c0170006026c1c08a3b1576028448788f305e224da035c5b104ee09d409a80e10cf2043c24883190c9606dc2df85c30b8e1ad414e82bb070212cc03584fb064223643a381230e2a21f40e88184831f04fc18680990b62066c0c7432b86de020401d88f905220ada184ccfd09221ec43e289e10f49063e1b78023128220e447b8913106e24cc3d3893d024617540c7838107160e340f08067002a12d400b84fb0d161fec5d78d030e92089431b840d1a01066e2d8836f004619e428f85af04ea09dc19584bb00660c24160819b056e2e1c1aa86b48657038408681050f621f143d285610246272446c430d827e04d429441b78b5e16c42ba413f8656038400e892f112e23bc417890b01320a6c09a8537124e2c940918b3d01e6039443d81b7004a19841c18abb0e9a1d4c4af87590f160c7c1a3834904060c340e6813f09d21b0a186c383019506de00e802306de06dc0e38929061a18341d683af0fbe000c11f8532836f00744938123036e2602186c679061a1ada0dbc36f004619e41c08d4b186e1f7c040830d09e206dc2a544f189e22f4a186c0230cf20dbc61b87df047e02041848bc50a8a0c344fa4537803a0cac497889711de20bc48580990536026c29b80250706032c0e3813712520ccc59b874d09f62e0229bc01d026a038459e887b0a6e24a2186c081047e0c3448080631556114c3f4453786de008c33c8afb0a82291c02688af075a0ebc299853713e10cae04c801d112e0cac493812317ba0094190873f12fe2aec1c08929178a) (q (ReplayFast.packedGroup 6 0x3400180490016273426a87df0a62137c07b8b8d0e522c5c29b82f319ad10366048d090f910fde026804919b90fc607d8ad887d71444290843487cb11d431643b783460ef21c7c44f08f5099602f8a7481ab0cec40640ab81aa099a042c0ab11ce0cec04240ab876e227c055894b071e2344330891b11fe20fc1c1892106060c34132876514f61fec4bf87570bb61a1c4d1834909ca1c421d1c5e310710e3e055894b076a0e3c45c8c250bba001c4a6867907461ad42ff83b7113e089c5dc831e876f0cf404243a3810a0e3c45c838116c20e8a1c7c38f127e02140f5836f0c06008c30687b1010206742918007129a144c00486dd03b621041db83811476018408b833d1346227c4bf876516dd0ede52385c7026626fa1d1c33d113d0e3e055894b1106246c47f883f071e0c3444f80070d862532186c26516de1fec3b3860519da11bc4af830c871f02ac4a5891b11fe20fc1c7894d07461d9c4af89850c0a33b4237878101fe1b0c44f43a3871e25341c5838d0156252c48d88ff107e15ec3fd87490d86227c07f81910da5082e33c86b50d6e082c57a835f06ba0c64387420b801e0c5c3878360815724fc055820b11720dc4003894d1ad605943c6813a8417082c49f8085015619cc003833d129a25942d9893f17de1d4a105c0ab0ce6021449f892d000e25346c9833d1106227c20580fb191a0bdc1138b0b0e8e1d14127898d0daa25c413880570746136449b8a470a82082c26a43a3927e253448d88ff107e25ac4a28bef02ca310c2da85e90d2a13ec6a688d309520f944b3420b87020eda0b2c433041502ae468816505360ed4042893f000e2534367833d01560e8c2d940ab943a02ac34b43a3927e17a410589ae82cb001c4a6893f117205942f685f50e81059649f8007129a19b44b2892d1172021409a809b123623fc41f833d143a059444f84fb0a2214941c183031886220c2da80fb191a2f7439f874712c625fc3ab898d0ed20cc454383b9049e072c0e989c70dca1bec39a8129050a129c1a383450cd6033c4ee83f111850c9e330842a861b03fc3c0408590ca021444f86db0672239a044c63b146902161d1808510ca017c18683210e8e1c1c04484bd0ef90c36432805f08160214186894b0136246c47f883f09be0c9c190894d159a1cfc3a3874512c6196c4e287070daa1fd46078363179a0514676811b060e17043c043a389f60c344a58085127e2e9c19089630fea1d1c383886500be02243ae868681130224432432790ca24fc57d87a9126d022649b8b0315d1021643280f7125a038449f80ef1106147c25a8491091e192451b8a6109762104193821b044e1bbc45c858d07ee0e8c62587b101120a3c59485c905ca25642ae808500fe11ea193c86501ee24b4070893f01de220c28f84b509760f8c2478a3f04c6210419388e7000e25341818343160616cc02f8731081a1de44ac8420864f219407b892d01c224fc07788830a3e12d423f8a3f0aaa026c0f885570a62048c581831f0916131a186c865127e0c9c473801d0db6001c4968263129a147450e83eb0b86038418685b28b87336c43243eb844e1bbc2f888b8864f24fc1f5892d0a3a219419c889f0efa12f40918b0300be170c4a68c99036e220c1bb80ef120a0c9a2e1c93f07d624b419c889f10ca017c28e877d097a2c0c091885b11a20e645a385c301c20c344a2477d925a24dc2aa848d11590fae49f886508160fac4a682d515f625d449b43eb90ca0ce444f805f09be102c07b8981126e0c84566873f0e8e25fc3838145022e134c23f898d18de251426f891b11fe359454684fb07d6216c3be88d11106073c5af49818f5221924b7caa3098d24861c18b6e92030ddc69e48af8da622bc4ee48f986ee2f42457c0bf1765180e08081070c0522b62058cc88efb0de43be869890b719cc1b686988f7f0a6c1a083710f7d20e6368899888d32794234482d81160834145818905791fa609980608d87098c19e86c28fc7199c4f1477d8d3a17bc3be47e18a82248435b4143823e07240a1475d8cb2196c3ae8a4712991e362f68c428efb19c43378c428ebb198432d88d1074e25323a9c5e90e83082c6214633891e12bc31944eb82be13aa393c349134a1a121c8c08107211c0e1b7820d03311b7633e867b188516e62598bfd19e6123c2dc46db800e00bc4a642ed96820bb2361c02f10c918d65388bfc8c671914248875d07bd179e47485dd11d6196c34287fb0e9226622e9c5d30bce0d8c3c045478926133c5358547167d099e27b8aa8811b048c07b809b0f1a1e5c4bf824b0e921b6c55d833514be0c8c0a2814301760b3c054808d080e1c9c1334627844e0bec19289fb054504ae24a812b09a517de333834914b205640ad8b4a8bcb255c3be8a18814f15fc5d9862b0aca029c2f0cc21050d06de3368698819306dc0108399149a359c52c86a5019208042dd457b99da181423789dd19de15ea0a5c14b01a631b22e3c67518a9170e5218995126e1be439f45bf849a20a22dcc5ef0b150e7e1cf88a68b1710d4009800900220f6c1ef84b28b0f179415184410b09099e1338d788af3008468045758c12094c2d0454b84aa026c2038127024a16846a987c90da61ccc29bc05d0a670c14137430991c6147414c8695061217bc2f4858d0d26299c5be44f18cce306a271c5f30bd6) (ReplayFast.packedGroup 6 0x30446b485e9116a31dc28c887f028203ec47b8913191a1d1c3a28707131a1b5419c84df113603d45f4803c809324a4471833b10c201241bb83790131012647181190092138433885190d2e27e443f85cb056222d2024c0490d2e35a42f48c768093238c07b81190c7e19bc346833918ee226c228805f0b26122c10d80488233238c41b88f71226216c01282af0d321a5447c83790b9617a42f788b510fe31dc27085b111360bec08c8140856320dc47b8913067231fc44d42af91c619c43378c77055e17bc6938099916a21fc471809902830cec430404f9282013c00388e305621c6c15788b5077e0cec4308339113610943388c770bde349c0a0887e884b017c1138a3310fe03bc17d872f0c390efe49e800711c606a400388e305621c6c15788b506760efc43042af86ee0abc5278a910d3200542fa86c0877f017c0bcc179132d0c6e0918a4c85ef0ce447142b1800e238c3378901116a28cc43f833b028221820bdc48b127905e63a286d505610506003809981de05e4471404f9282250c367804f10c202640bd88e3028200ba0bdc37712021c6c0db4141952e21fc0778b8502f624f4245805f060205045668117139a0efa0bdc263097235d204cc9431282013c43088b502f6238c04c822705ee2ea2158c2fb15a106a619c889a82f7218464c887f01de05e619c889b014f089c17d86e30c39013e4a1813506760cf4471889b009e22d40bd8341123221fc1138837122605e41c0838d0716358c2ff80a7127a122c12a8b770d01029e11382f7132e17643a2873d12e21e2415880a7054505e611382f7106e244c0bc848b127a265c2ec873f0e8a258c4bf86d50e7a25c43b488291346087415882f917660ee412881a30bc105ee11382f7013620dc48980250b8a05e4245893d132a33ec2ec873f0e8a258c02e89ff12fe1d5c39e876906922a1c4d182a3143606a40bd871682f309544ab89e90d01013e4a18a9710fe0cec471809b084a1714012829b067a226c41b88f712260c0c027848b127a26541168cfb0e7e1d144b1805700ba25fc3ab89710ed220a45438bb31436093c4e381cb12ee1b940ad8735050a0d12027c3030d9e026c63a8255153e255c2f8804f0e9a1d444bf8a1d15ee1d6436a87850eca1c6c3408a1b0ad6086c0e385930956342c2588155022e037418d828f0b9217fc2ce863702f22362212c29b0f7e149c28a899b02750c36186838d071610943fd8ced0c0a11bc2bd89f70f0110963a484bf01fe271a210c8e306722afc44d440d801e0a340118ce8862b0a6c18a4003800611a21fcc00310590fde001863287d7000c381423b800608ea106c003041905fe001817e80cf000c033412d800604b2045c00301150f860018c9287bf000c1f043db800629221d2c003085d0d6e001843086b3000c1ef42ed8006208a16bc003084909a60018a3a8317000c4f240d5800613ca04fc0031419025e00183a4812b000c04f404d85ae097a025c51d197d00f602f82ed028900ae001836f0896115c04081670316292422c82c112ba0a2c1ad83590056027a006c003003a1f7c09a83df084a0f6c2178431096e162c087851f0029002e2cb84d28007000c006800b007a0052024ca751b061caa01ec00d0006002c01e8263098e0ce401ec00d0016000c01e833b0fae1e7c026804b091623243e28afb0091023e17d8798809700340058003007a0cec3eb879f00be035404b8095011e01343d2840118de27d454d87c5024613744dd80e101de12ec28f87ac807b000c006800b0f3e003400580030f9a001c3d183f70f8a195c0258595080e095421081e9070200f435a83350bfe31a201ec421080e195c003800d0006002c3d18825105600f41c0838307161ad42ff854b07f1012e006800b00061f3418180d5011e11ec00387a307ee1f14026804b081a16cc21a853f0aa6156c27d83eb038e09a43ec4595891620f20b2c59502c917062ca87e085c3165417042f58b2a0bd2297c5950a5d15262ca86228527165414940858a9202122d9cd05010916be2ca89a68b5b23f404245ab95ce02122d2c615010915c630880848adf15c404245558b4a0212245c5ad0109113e2d7808484c31654130442b8b2a1862205c5ab01090fc62b780848603165420540d58856113c2268457001a000c00580d50f9a001c3d183f70aba154c41a853106021f7c24583f110290c0632b81c7089e114c22b800d097612cc070815108fe0c0409184dd19490fc6215800d0006002c00387a307ee20d4227801d09b2120440681eb0f5a0fc407d8507124a21142f7883c81ab035419c8814889f113c40a800d0006002c19c84c78f9a001c3d1833d005e0c02245c00d0016000c3ef801d067a2032227c44f0916211425e85ad107912f6116839289170034001800b01aa1f3400387a3085219b434a83eb0029113e006800b000603543e680850842025c2148619000e1e8c5f381e888430034001800b000e1e8c33c89f3058f0e0c553892081ab0354163800d0006002c00a805f012e0254047800d0006002c1fb88351192137409188410b5a20f463789f5137603840778c0503e21eb2163c429012e0254047804d00960034001800b0c36108442085ab0b5a191441e833b060210ac63789f5058e2472215c00d0006002c00a442181aa012646488351092095402688251056))) (q (q (ReplayFast.packedGroup 6 0x14bc23a848d0062039a01bc32101c221fc00a88e30352067c1ed803714a2218404fc0030316226c01e83970a5e281c2f2403783520a6c00a88e3186a21fc05b83ce80630c143f787fb0fee1f7439987890a6e16643164015831612e4001889b035200f448988f7106e0c3443f80150eca1d9c3b4897f12be1cb4190831f132a038410d893d000e250c0188679013e02041fe848b0076095422f40318316226c0fd848a802b244c47b88370316226c01e830d10fe12e400181a912422dbc1e1828314d223341c0838d038e250c011836f03c200541c8808109f60bbc2da803102fa33ec49e8243098d00c660a831d0d9a04f44b187f50d161a1c2ed8c568007062c44d81a9007a19fc48988f7106e24a415c88cd0226250c00188e3003a12e4430830d10fe008c1b786a100561d9c3958b6f07860a0c1c0838d038e05f438b81e115a2028400a893d0102090c0ed819d098e025406a8c77051628ac552402b92be2614354831f06c613fc67681f6800706a415c88cd0226250c33c8369074e2cb40018015009e209c0b783db02ae20c4145803d125200ac43f850701f62c340e3812d030621843858712800700ac15c88cd0226250c1d381a906d219e4002800306ba1c3c35b400380060ae446681a90516044c4a18b0d038e04b4430802b10fe24a407d818b1136137c02f8acc80070ae446681a905160c3c15c88cd0226250c33c8003125224cc240803d005621fc19d8bdb059500ae15c88cd0226250c33c81a906d20e9c59689290316078400a8081005600c4045828b03121bb404a8167104e064c32386a1006e164c0e24189857223340d48113128619e41b483a7165a078400a80810056022c01882a91619022e1b482ed056d00c61b481dd01160f6c595402b8572233408989430cf206a41b483a7165a078400a83b50316226c121802b031229443ba8860805706a41218035041a02041b4818b07f20674018802b0375083615282ec838b2ec4430418983520ae44668023007a19fc15682b506ba05ac0b68015145625e2089c9291666238c19d8861007a196c58c887f057223340c5889b0352044c175843509f606243a289630daa1fd434185d5127a31e42454189822606a44948b3311c600f432d8b1910fe0ae446683db02ce067c1e382eb03120cec43080f70316226c5ae891311ee20dc2108323127a08ac10f848b04aa083402c826f0e5205d45c681170a620712106cb3303b22b040ba86ff1529044e0c489291666238c19d886101ee00f432d8b1910fe026c15c88cd03520da40c5889b122623dc1e78381012e044c05084fb041a0c8c10d822b0dda300c2e58cd4841b24a459988e30572233404b80a107020cec430809b0316226c01e891311ee1cfc3a2897f12e2300c12e83eb127906260d482b9119a00f432d892916662c6443f802311c60cec430818b06d20f34045820d051605ac0c48015056e090c5d842b983160ae4430845909720ae4430803d0cc2062c44d8929163220dc22c842505ee176c27f850313a21fbc3fd87570eda30a41c280b11579109601e89290572218422c818b11360d8c3fd876d12410bde01e89290cc22c6415c886108b2062c44d891311ee026c490838313b6198449083830eca1d5c3888a7a857300f4494818b1136026c48988f7106e310435580f70a0613f439f87470e8a258c4bf87070daa1fd46768781150e2fe460b830700b2137c1a181450236354a11dc561045a0fa452a41bb8352064c11d8cb8832f1e4c31b8971146902261f48089094d062e21282f681930fa464384a8816f00f4330838103520dd414d88f7106e02dc03f818b1286032427d819702ae06ec3938349012a172c3ad82df12c6326c15c40c98cc2026c50c83890e861fbc4bf8757138a032205bc661033a064c27d8157165e286204fc1a906de008c027801502d632f405b809f032d01d63308a7b0e4e01d40d082b2884b109419e8860898f0a442f582be897f17fc205446982ce0252165c0fb0a0e2b620d4c8b503522184234831f0e8a1b541658ca9113511a6430822711360b2e21282f6835304d401e88b50bba06a448988f7106e0cf444d822713320bec3a289630e7a1da414f82a3059611641c6830d16ae28b222cc33b11c507b6062844e835322d40f689630ed2254447182f7116a06a422c893d03da1d1444d82330daa0bec19d834310c1116619c889b07d7255c24541ed932e266449e85b1113506a64bf8765116a06a44a888e2835322d43a6895f133206a2089c87f012e01fc01181ed06d606741f586a10f4e044a21ac2ed07b60a9c0b383ea8863141c345442f8da20c92216c56f136e1032212c00712860efe131802e856308a45b6425b9ace293412d811b17ad0abe16f83b0837f04bc0df81b3079d05c604b8360823317a450e40f585f610b2027c317150101261c085be807b013c4948941013600f41da80ed003a05c44a18861009222d407a887f01f60cf444d8119127a304424583210e7e25fc0fdc5c512ad046607d809b01da250c11681fb0e8e1d144c6897107d216142c085cb0c761e5450e40f5916a0dec54c81b70c621a5a024c04f125200f4024893d0133265c1198b98809324a400e886109160cf44bd889a807b250402788e3125200f419d886111c60ce45d8403d91c624a408c84fb00920094339845506da) (ReplayFast.packedGroup 6 0x118e025853482c7012c0b1446180961ba2090c04b0241117e0258c3083b3012c0ec44598096300a228c04b17c510d602589dc885f012c3c1442580961af2211c04b0845108602586c6883f012c3b743fb80961e1a1fcc04b0d990fbe02586e4879b012c5a443cb80961e021d1c04b0da50e7602587fe872f012c3b0438580962b02122c04b14c90016002800f04890d8e03286710cde17bc008800900261b3c14c871d16661f342f883390489019636786710cde001c2d8836300ca17bc2f88b7d177e2d9411382fb174a0b5e19d8b5a80cb0a6416b86710cde18fc2c9869d08a201921b1c2d7053219c4337863f13d61c7216bc5b10d9e001c14c82d704e709cc46f42d78c7e1a3c2c986910b621b3c00386710cde0b5c5df888d063b1124186c3cb03c50b5e31f868f0b26122c33980250d9e001c338866f0cb2190432182f7061a0cec5be887105ae0fec1bd80e1114e037c39f8998861b0c344298871187a0dec39581cc861b0de41bb884b10da30f411382fb0a710bde07d82d7864208664558d2081bf1d5c4bf8a4d0732359c08b8349068e09340ab827b0432037c16b42f190f61aac42542ef800e2df2087c177021d0a66066829884e709cc09a86710cde1c7444b85ef1a4e21ec59e80a7116204f4548427384e60cec42e42738cde0cec139829885db004c63142c5909e007445342b982de133a15ac48d1a4503060f580c103c90ab609e869c855305bc35942a5819a1a6201ec6510079097632a82f0841b0e641f741fb844e0e8a0fcc09b0c150636326818c83ef194427841f58ca21f8a0f8c0cd118d000e2ad800283df156400141eb8aae000a0f2c5530005078e2ae800283c307d400141df83f2000a0eec1df0005076e0f18002838b079400141bb8a7a000a0d4c5130005067e28880028317143c001418988ee000a0c2c551000506062a1800282fb1514001417b8a7e000a0b7c5410005059628d80028283148c001413d8a42000a096c51f000504560f58002822707bc00140ed8a4a000a066c51d0005027e0f880028097027c066889301da2164025890b18de0452025c113121e03b442c80cd1126017c04f846308c212342458917045a04b420d800307c6012c65f84b7123e13ec07085d5085d04b60668893013e044c487848b122e08b424680ed10b21dec3b98749140a2afc07080ef096e21dc1f18a411a1a247a089c0ed10b20334449805f08ca118c230809b09ba048c265879d0eee107a076c09f01da247c08981158916245a089c0cd097a224a076c33b11b60334449809f0916245c11680ed0226242c00180cd11260c0c00389230cda119c2308965063e172c3a287890c55044e0668893000e248c04f848b122e08b4336846308c2026c1f4841909b2000c4878a470a8206141c089ef12fe0ccc2aa8cba81db34243bd40cd889e027e04f811508ce118c230809b019a236c12a85a113061f44181862c819b0cec04f40b7932a2e4459c409f8006216405b867f08ce118c04d809f019a0ce444982550b421f0c4018180819b119c23189230672224c12a8c6b0b420e043e48755066a045c09185c1121d027e42c809b11b60074003890b124600bc066890f09ba027a066c30118b102de48f80b70602033442c84df09ba000c485890f091a33242fe40cd822a000c05b891f019a242c26c890f067603b2066c4630136119c12a85a10f921d2419d88db000e248c4ca80cd122d02de48f80b71216044c449812d10b2007419c88da825b247c05b890b0226045619e88928227119423384630136044c46e879d0f0a09542d0411388c61184076833b10b2017c20f8d8b0ef503b623384630136236c076892305aa31ac1c080e7948e000a06ac0dd1a15027e232846308c2017c20f87710496260c262863b013d02de48f846708c6118404d80030a3a02dc4918a1d0b96033448b85610229033628e8c0d023205942c540b78a3a119400388db10b6231432782550672224a04fc46308ce166a045c44f0916228c25e894880cf008c033817e809f1874446403d8d4a1a8c1ce8b1c806308b404d881b06861afc1828be31805000e0c5889b007a000c25e817a802b08b45d740038316226c00a88e3035200c44668369007a000c4a18679074e0bd435a86b7009e0c6417084bd06ba24f438782430102022a001c0cd10c202dc0c5889b007a026c34f865b0c0e035449e80030b421f243e087c70e6626143bc878b19da1a1c34284fb013d000e0018405080e153449940d5845a2672066c01508b102de0c58255113500c601e801511c6062c44d8661188e24f4018873f0e8e1d144b1824b0ef21b543fa8ced0d0e1a1427d8141013f122c180818b113600f42ed809b122623dc41b813500be027c115821f016e13742038c61006e13243128475121902de0018933091a332451f409f8316226c132848a806f137467040318316226c01e8661188e24f42458321002a238c01880ef028100c60c5889b01360054471803105e6094c01b8729162e050201bc18b113625fc543403186420384001818b11360c7c10f8021093623dc41b8031019a1bdc04f803d0642000c0c5889b0cc20c7c10f802111ee20dc24d8031019a1bdc02f847f12120c1412a826f058a1caa018c03d0642000c0c5889b0cc20c7c10f809b002a238c48988f7106e00dc19d88610af2)) (q (ReplayFast.packedGroup 6 0x14840ec45158216083c19c8889072608ec459848b060204d415c89ab139a123445e81bb199212dc0058c4b01ba30cc2db802487272a241c988b6899b11240f142c5916622dc0858135153631bc458423b9192122a107c23b058a229c085820f111212f445d42c5847615dc4538007021604d416288b1041e222436782a50242019224cc65d0c02272a11dc10b114e001c45e8135058a22c445b848b06020ae4085820f11962222085c84f0932042c458833d1112133445e82d50a2a22dc544823b0a7a172c0908955036e1ef40768749191a21b229ec6970d2a03640cf813d16c9145608588b1109e126445e833b114e0b5419e8889091614f43d0851512ae1d344af8c8d10da03b450e81190c1e17bc40e817b022a07aa28ac3810a2a352a29ec10b1162213c24c833b114e0cf444487490eaa323409b886d004a03b430744cd909e001c2664499909e14f445b8499117514f642784cd109e122c45d810b11620cf444488a9102e001c45e82c7005607a4012879b0702352c33c851581ce14c43fe88b2884b1454338848f1221042e427842511760cec45380070d9e042a289c5e90b1a2d94230c51514cd042e19e8889019a118403282a50242042c2c6858f0b721dfa212c84f084a133619d88a6884b213c19e88891152205c0038303117a026c25e88b70916095416381e9004a0e041c5838d0cf21ad42ff80e71166101c2d087c90f821db43998985078614442124499867a12f444442c3819a244210ac339067a229c427820f800e0efc45e4121916e1a4c2e588a916221264107873f0e8e1d1412587070daa25c410a833b109e03bc26683e304422e8c02f83ed11620d0c1368cbf05860c144598121028b13740a244cd8e8a25c466f4215962222dc04d85cb042a337c2bf83e3174618ec4588cbf097622cc0a88be515a2103c20a8c3b03d5126658888b70b9621b41bc89950e8a1b544b8821519be0f8c5d18b8b116108564538c95109d083e4ca88b681b31a4c3378433010a15c42d686b301b2085400785ab041e16cc26680cd093101c608a812d03d501b6038806d0a25063620386070d5a201c402878b0f0a131431d818c864f28bc19344a58e8e1d144c68971094914e62f785e9002114d6124853397b22f3c1ffc41f07fd14be0af81590869149631b83488a3b15842ea86611429121e33584870c79144e39285128573123415c41db83c2076c04a43c189220d621cec985078214720ffc0e70d6603040ff81ea86fb0a6c1be41ff84d20b9c42b41e78d160e7427d897703fe12d44d0810b06b1040633c836f020230dc13483ad075e079c56941b5836a0252291c97709e1118606689a085a3214442582d10bf110862108b508287253c36780cd0aee050c23089110d2a113445e848f130d13d62f189b288c3253c2bb86cf08c203340a1869512221134246847b012213d406044618bb208a44988b3112a9050e066891103c60794247848d195902a619482cf01de0c843a387070286051456580a908c103ce11580f3064508be368899480a708bc029433581360cd2290c0590a65135e28c8ad4895303a425444ad825a221a1e0c6a90781128e08381010f4510960d2826e87d704dc455831e873719dc58284d6870f05bc26a436382260252192c19f027a1c7217bc1c50302000a176c13d0d290b5e0ad815f0a1d0a660cf869882c307140ef809480fb19b434c8d6900f9028e3308992803f08b44ff89950e7e1d143ab86d50e7a25c4568829f0546337c2c3801f04fa00640518387084a05841a4427f83e21a62053c0ef014d019606686948097012c18488de8097012c2f888a700ca09fc429833d0916223412a8be5044e2c2a13fc04b0be2229c03280a704e716c4446406f81360c8439f897f17f22aec4be87a9072a02a40ec4065809617bc2f48b7d09c217c445385cb11ae207c07580fb01fa03dc43888530f5e183c19e8025111a26645f282270e7e1d144bf873d053e0a8c13f828112ee143c037845f07d5012e00285b1111a0c2446f86970916012c07d887106f6229c4cc82550e8a1b54256404b8612122c002869509f6237c2d8888d06421d1c3a2898d0daa0c0402588e1160a04f45be8065094e128c1f1841519e6086c53a406588fe18ec26984cf022e05bc65188ea8097120426c84a2800b16c43678007053209cc3678007000a012c44686cf000e19cc01283630916019434e837b05ee21c2032c66f0ce204f4177404b800a0d8c338866f1522012c09e8bbe809700141b18a9100ca086c367848b0096086609e82d6809719cc01280f704320c8a002c66f0ce2019417680050d9e001c192804b11190c9624583010d9e19cc012836300ca086c3208d27064a0cec0058521101621541cd885e8a4303dc191873f12fe1482192c48b060221ac19d80fb064a1cfc4bf884d00160e6455d88988a433484245404b8d9e19cc01280650436122c10c831e8063012c018402b809600aa03ac04b00e9147e02588ae8737012c1cd408d80960232159c04b0565147602585d28a37012c5e0430780960c1a289c04b0bed069602581a48a23012c2bd424180960902287c04b12cd0976025825c8a1b012c4c444ff8096143209cc04b02710066025801889e7012c36244f18096271a25cc04b0e2d12a60258d1c88ef012c461446780961c42232c04b18c1) (ReplayFast.packedGroup 6 0xb2a006c013001918062b9828f0b9117ae24d80770bd500462f7813d143900360088009001917f66a788668bef1524425400d801a1f5a16cc2df05b202f2255c66f0bed115e6198024856f114c22b84b282170adc085437786ee042a1d8c4ab02150c761d8810a85370a6c18e419b8536066a03bc29b00ed036614d80d886c70d8c08541018202042a2fdcd850215053e0a7810a898f131c085442d885a042a206c40d021517e614d8c2a87ef0fdc08545f79202042a2fac7bf02150e461c8810a84170a6c10545f39a8a042a150c2a10215138e271810a839b0a6c0e644038806042a195c32b021513a6274810a80c7018c08545f18d4e042a14ec29d021517b6608810a8bd723b408540238046042a2f0cc1f0215174e596810a86230a6c18843e187c2042a2e2c29b17c9169e3f3810a8aa723c408543db87b6042a2a8caed02151516548810a80ff01fc08542898512042a153c2a702150c2e185810a85230a44085428f851e042a2a1c5ed021514fe2f5810a89930a6c2fd40818102042a146c28d02150dee1bd810a857f0afc08542bb8576042a15ec2bd0215021e043810a893b17cc08544858bea042a160c2c10215120e2f8810a86e30dc4085423f847e042a11cc2390215090e121810a861f0c3c085437586ea042a1b7c36f02150dfe14d837e83cf26140f3444b85ce10aa201c5731651038e0b781ea81a3056c071848901a21e8426440eb81d61c32059c00303d6112c23d400f849a0b7463e882904be0e041c18d4b001e02cc01242b7800a169a145c28b0215032e0d880ca817b0adc085406780ce042a016c12d0212078c25d8155017a00b21bbc3db18990b8e1c18a44848f255c09b83810dc2039a107c30109a90446088821f063d019e096806682230c7c190822b0221077e0be853f096906d631a810a82932614107401b8036100c37b411188063222064c1bb03d501a60348853000e21a436781df0216032434a85ed0bea0c4c0bd86b70d6607ac06082e70369032608888631016215427d80ed019a1714425885d0b6a2cf419087470e8a26344b881a701920b8c31d849d090a120c0a48a1283bf01a442980070d9e21a40ef885d019a01941238c0d023216342308312848f01a443180c5089e0cfa10cc4d9080e316c5f08c6a83bf044404c8862822301a406fc5b1067d01a61bb854310c615142278b2300d203b406685c50432212c42e89010aa22cf44aa810b12e62e72034c54506ee150c227886310b606dc34e869910a221a431f86430c8219645ad8aa108b6114c2fa81e30966042c123809f03be265c08880690e7e00ec06f454586ee150c43185450d3a1a645ad85f50aa515161bb854310c603b406685c50432212c480810b167a34422a1c2151a5617121bbc37702160ce4426822705f6023c24588630bb2265c3a286d512e21e2407a8ad100f215fc2a1824d082621742af83e30c56033465f85448b8b067c09e8312848b028412245c3928e16c445041ff82de07fa2e0c66f0b7a1a5a2dfc19f0b4516e64a485ad800e23922d5c5dd188908f611e810a8b3b004c004801107b9166e61f831e8b33217c00e89268b2f0bec5714595805e2132255c48f09c612aa2c7c58f027a22422c7cbf301da21e22bdc39914b115e633383991a4226e4356456f8e5209ba2b6c6b70d66352c17385ff03b6000c238862d0f6a1f422aec65512fe260c2d0859f0bfe2f9c3ea439b873612344e6800b15362b940904451954211ea20dc3e308a211d420d438585d60bec1e7836986d2042a029c3290a42014c1c244a190061fd4328839915de1a0c298819789f607aa04ec4d909020fa4250819701390ec62f685710b5a1acc16f817d0761156e2e585d9027704ec0854515850614543b24559875a0d7a2abc3770aa7031408545518b96176434b854d86ee042a2a0c977024e0e8a177c0650cde19c417786ce86c7001455841dd83ba0d8a0fec24b140a25ba03bc1fd0216150444b88df06f20cec03b885d15122eb22a2c409097d150619c88de80ef001410a80770d2e14643a541fd821615041bc81fd0a8a214a2a5c5d90a8507f6085854106f20c2447280c5132e113c3a281fd111915165c5830907c6239411985d90db2265a2a1c2330b0915064eb852b000a0c72249c6730c92124c24a8a2919d114fe248848d026514564c1897f12a609641c587d482731d243b6850d0cc60a0c1c681388a271c8c1d143cb8ada0c5c32543939382134218ec2a50d3a19043378af909650b1632e865f0795006e00d802104d908560028698841f11bc30280ff19da0f2a0a4c0bf079504862468ce48217083c0a488bb058a0854444810b091622dc0908c6f1162033415284250c8219bc384858a841f083c0a488bb042a222408583930c8200143378671116e2d9409e82ad18de22c418e84b28727052445d82c5042a222408580651162122c5c442c5841e052445d865502160ce44448255058a22dc00283011a3e017c45983931162137c07b89df022e135426981bb08fe144c38286948a2717a45f64393800a01942f78512858b083c19c888904aa042c2bb83011a3e0b12165c08d028d0526107809b067222241da810b102e017c1c9848b04760c0412a88b30a2a22c407b84df13be045c08f84d509a614c40b7847f117a0b2c32d8b8d16ba1bfc39481490a7b)))) (q (q (q (ReplayFast.packedGroup 6 0x50e00783c102fd027e2c6846081172dd4007406789e20f0a02bc7690fea0a0c2378511071a090201cc12d00460dbc033817f0782043404083910976077401c82d8801b015c498800d0cfe026c423808b11460cf419c85b11572113c13c852904ee09d443488eb129224ec27a8baf024608d411281ff11aa027c007812d004605fc1e0810d0655027e07781d11a65022e02b8931001a241c423809f067623ac045851512f60b1c0f488d507020e34033800f02921d9c0c8851107461fec3a480fe813f098c02b8931001a21a404f825510d21864180893b091a134c6648117147e0cd4096874d0a2e003a04fc9070916252402f85d5045a26543688cfb0e8e1d1427d83050e0e1b544b884791a1a0f8c1f684ad197e0f340a2893a801b253c36782a5001a23ac2f5833b067215340078869014e228a006c94f0d9e019400685b10916120c4bd88a2801b253c36780651292050c451833d089e109406284850a86003202bc09f10d2083c4a7833b067a23ac451826d00ae2522136c33d11460cec475848b12f60d8c2f6800f11aa3234455813680af0c0c16a8907108e0fa4116899514aa295c39f87450aca158c3ab86d512e22b444aa82b100ae175c2ad826d11aa003c16b8a4a841f027c434820f15390b8e1ba800e841f027c4348907108e0bc43b382e30506083c0e5838d19e10bc6483884700560bc2171c8690ece1d3417982e3071a068c4d142f387860c0c178c33d11450b8e3b382830fa621a40078115076a211c15980b1077618bc1c082e30baa177446a894900460dbc25185e1028206a42a98d3107c21e8c04084c6841f32344c7851082231fbc3fd897f0e92044204fc01d11d60ce4355874512e21b543a3898d0e7e0bc4007801d11d603dc451809f1742252204fc8a312fe027c24587b504aa04fc1c080f5022e048c1bb893b0302083a178c01d11d603dc179894905e2228c18e85070d56137c561431d929e029c08542f1803a0bc2179c0f706421d1c3a28971131a007407b8ba111460bc619c88ea8193067c0644295871a0a5213fc077001d09b61bd86990d2e150c26b4219825a003a0ffc4070ac217544b086610a3a1fbc1f389830fba092423240ab815607ba0f9c6610b55075607d81d48293257c0a441e185f6089c0f941c186c6003a06cc09f001d035609e85fa81330f6c1e7401b8642095400d4085865e10bc21d8cae806319a4410400f80620cec4388007110e026c09a862310d621cc407800f110a0354440848b04aa343c0f482c7043e0e046a5886f02de19e443e86b5080e17fc2d0855d0f921f04394873f0eaa00ac00d8320801f00c419d8871000e221c311886b0cfe19b404c800f0d2a07c40cf858f01b20dc401281c107060214073821910f9070604c862310d600c419d8871000e221c336800f0d2a067c33f858f03e203641b8838103820aa443e8219063903664bd80d8838300c419d8871000e221c336800f0d2a067c33f858f0c4621ac2b886130d62343c4bd81db04361fac2f6800319e625a4697400f813200c419d8871000e221c3368693001e05ec35b86b303d605e617381da801f0264018833b001e0df40e0400f80620cec4388007110e19b404c869303fe172c311886b0606003c43c85ef089a22040f18b7b03c2076c13485a50d69003e34985cb00620cec4388007110e19b4311886b060604642de88811ac626545bd834d0e7e25fc204800f0b650266018833b10e2001c443866d0cfe06dc13f8697033e163c69585430132220203cc97100f10356311886b097a2212018c62310960354178887b04da00c419f8623013621ac02f888110e605e444285d5132a1cfc3a2897f0daa25c423c8ad119be0c141f6863108b205940c58381010a21e2178c62310d609b44408c6f109509b624580d58062188c19f83b50c4621ac12a85af1096203c13685f7060226ac02f80d510f60bcc18280f709be277c566811f03b109b6311886b02de17da06ac62310d609544258549162e0c04395839b12be0bc2018c84b0c4621ac443800710e2026c018860704aa17dc180805f04da035407b84df13be045c26984d50c92190424a85310e1e15e4437845706c2124c1c0888512ae196c1a74457989e0da21a7c74f10062eda06ac62310d621ec06a845684db212c311886b11022a6c637887a81ab123409089ab139a002c66484b5069e13b406a4031909600c443d862310d631bc24588808063221c00388711096188c435805f091622043f58031110a05e6440862310d6033421281790a8a07062a1848510f100c6311886b00be21cc407865b0baa07043a6872b068609b4182824f0c4a13ec3188cdf0f7a1d2407980308c63017c43983e307da32fc25d83cd10fa038426e89ba8c4b175432d87b90d060fb43fd8749006107064af8a05130a0c8c66f81c10d05188e19e8339109621c41df8007110d06d611e81b4895b038407784ad09751876077812300be26ea30cc8c9114517f62fe88a08c2b178c1f480f7046618540a3863b19a22e7230ac7970e922e72037c0f700dd184609387da8c1b0954447460b82a2078a122c97f04961ff429880cb0d6e352c12282688a6701a443341af89b21204203809b15be0c7c1ec85690ace1cfc3a38757049626343fe8a5f035e14cc07d8a4b09ce03aa301c9351192218a165c4dd0902) (ReplayFast.packedGroup 6 0x11c2e1888f102629fc02b89630e9e0c8418f8331004203a412b86ba808f011c012402d822a01c4084812d03be00b206fc025005e026c00d80df1086240c450830312f60fac1c18137153e08ac10f874d0ea225fc02e895f0eb21e143b286a9191a286c6a9871903ae06842928345023226c206fc025005e02bc04d866101be223c4098a7f07062c6428a8075001e176c2e7811501c605ec1a3875b0eae1d3c3b282b3076e0cca071c8130cc200340d7859b113213ec071417b84060a1439b87390e3e108c11b84fd01fa0e2208cc2cd0b75037e1638024813f0ed406f4011805e01a401780af001a027c245833d0382223c180801b0136004400780fb191a1cfc3a3897f0496260c4c68119113205bc1c38d4b12d904663fe84d9080e184424085348023004433680ed022a046430781eb02f620720e0c1c10e7e25fc245897b0bda04dc01241c1813e006c190899901f6070204fc02f015e00343368065013e09d21d2c29106b90e761e0864a8737003c09684ba805f001c00687f3005d0e4e0bd800c872319142578592803f01a4003801f001900e60148007007228f4134806308d217ca1bbc38b18010dd607c80e90a1d0106020804306690cc61c1833083e303a4291407d86de003a00dc007001a006c42e801f876a0efc19f401b803e0cf4245889700fa009400d897b0bd9006e003800d00fa009433c801f067a225c2458255060604d404d88ef105e24bc0f48d0f0ada0e0410f816f0d6a249c2ff84070b4215743e487c10e521cfc3aa8149003501f600f833d112e011e163848a803f011c00f80c51255007e023892b0bb20ed42fc8007001a23bc03e837510ba00bc053800f003e07c4307802486eb24ac03e8007001a011c2ec83751ac60e041bb407d925624bc25e844f112d018e1458558808f011c42e8007001a018c03e892f0cda0dd42e5869505e20cf463a857086eb17fc4958007001a0cf444b8c75060626542d285710e8a076c1788789136a078a03ec04710ba01f4495406380c6011c42e892b06ea0dde04d8007001a23bc33682a9067a249c44b8303132a1cfc3a2897f0daa268c308882915a2049427f4063808e2174495806306eb24bc03ec4bd1421018e1c08007001a358c1c1802506e2170403e40479256001c0068135077e165411684bd125e19b40318047001d0d8e21c843d0b090d6e645868486a705bc00642b38eca0ef415983ba84ff03bc07b827e836f06dc2dc4351891e062c25a434b8a4a0d2c1ca8000833b0674007434f81361984379434d9ace22ac646414f8a7e053a197c2270b550b7616e85c886571464007427580ca17bc2f48274864b06ec1c984f8863b0594536431b81c203bc10c8a3e85b3122c42e81d510c506ce1c1896100ea14343fd415f868e0d24142815f05b1052e467831b126904c60d9814b147e04c217cc5630ba215fa179c0f117a90bc6066832485df0d1c1a4827d0a5d022e1bc808a84eb03342c5417f911a007444b415592be0e72099c0f709b6120456c40e789f633d43fd876d12a213ec33c8cf50fee1e241c086b50bfe177417e862880f701ec19d87cc80f700a4003800d0cf20f7a014c319062e00a4324807b0fbe1d8c1e88177026a00e419d87cd067a1e7c18180e7005612f43b3872b0f4a0a0c5b783c30916069462840e786b60e940bb87d90b1e0dcc0db408396fe228203dc12d02fd00a60838115007201ec18c864304ea020c01c86b7020e039c0bd817d026602540aa85c7005200240a08194810709d401c8107022a01ec1a8816702da02542e38009010605040ce42758c8600e4083811500f60c64048827480f709a41a6835300f509d601c80e70fd1077641d88fb128e24ac181802b139d00f6003888c8073077413a800d007200f4136c007089e0cec328888d11ae08b41f482b104da0094333839905aa0dec18f800f0e7e1d1407d897f0eae25c45098a870af60d244aa8bb30aca0a140af85d705b3108c39c42d58fca04f40cf8beb073e1a5a158c22d14a60ac213ac03d001a0cec3038007067a02dc446426d8bea04ec0cf833b073d0776006800703ba003401e8007067a0cec0e8420f87d21ee20ffc115001d01de2a684ab01aa16fc34c403d807a0cec24585b8807b003403b803d000e078619d88e4807b0c0433f8039001a001c01e84d90676238419e888d0bce223432d81e0807b0c0419d833d001a196c33f8039000e22342f3803d11c2078658c8c33001e078445f403d800e223440f88d70c0e101c4e984810c0e193432d8b150f821f0c4c286f11006303c2b3803c83c3008c1b781150a8e04ac27187cd020e090c04082bf033a05042d34077867601dc0068007009616e203bc00d000e077201cc039001a001c03b81dd867623a203bc1dd041e08b42bb809b03fe0034003833b11ae207c06684250482172c1cf80770b8a266414d800f0e7e1d14347824b0daa1cf44b882c301ea2cd40f082f90a962ecc23f848d04a2103c20a8cb711c10906066806505de298455784490c15083e0ff80390676003400388e9061216e20ffc00d000e0cec46f41dd801a001c19d833d111900e600680070676237c00680070136207c46b865b0cfe0cf444685e7097a16e42458c33117e00e400781490e9a1f04400813f162a2edc20284c30a6226ac47041d1897a22320a2c109001d)) (q (ReplayFast.packedGroup 6 0x1ae05b88e90096010c25d84b301c211fc27481f9117d00ee19e804b0086043400b8301016e23a42ea85610aee026c40f885315360314470823f0102101c09184dd1a3e095c12c827900760f8c51a86fd0f6611cc23a824b13060924035416d80fa0a34038816d06c9080602580430f9a0f040828cfc828f137457440b78096010c10e830911ca02dc446833d10a6158406682010c0e354454d88e114de332c3e485310e920794060814708a10876227848b0096010c10e848d019a0ad419f82b7048108760258043089e223424588e508120334212833f0482172c1cf89990b8a041c3a2868f0daa25c43c482c301ea2cd42a58645049a104c25f862a8403012c021820106122392100c6cf0096010c152804b008609a444680b70aee09b442984250d9e26543a28971040208741b8839f0d2a27541f88193001a06bc2e481c3055d087611689950e8a25c45d987890e7a1b542ec854b0b8a08740bb80f504e20a7c1a0825108260a1c315873517ed080602580430402051410184bb07c6152a136c2691a25051e5ba814684d3012c021833d10a614a447086cf0612109422788e50ac209a41c086f90f6634941cf806484d307044e181ae816f02dc11bc95f1329051e4cb8202816f1d3405b85ff0c0e1b3c58081ae816f1f0459c404b816e23940258147111a23a411b88d7103e00aa11bc237028e223412a830101361d343e0879b1002255c09f8381022e094c47084070ffa027c2d081a18a6217fc0d0425389aa14c46758352848f137c02f8c271529039e58b80e70c5a094c23a8434848b05ac2f84237816e122c4724223897a23a205bc147111a02dc47482158baa084e1168a5312a908461f88193001a102c1a98408816f08444298147111a08b405b826d0d9e0fa415882d50406265407d87470e8a284c4c689710c76255451084a6816f08b462e825505aa080c05b815301f618845854211828e31bc44641478b6223941f4833d10a603dc26f8211103e235c0a385d511d2156c16a844f117e080c2b086ab15e6284c39f8747017e2634179851a828f207c2d888e5067a214c16588e104261ecc3dd898d028e11fc31c844f1aa211f40cc42138b622394547844e8423176411984a50645082e1cc8326840b003422581c083330d4c267417782ee0df20b9c17702e5003e0cc800e832b0654007420386f6003a089c113001d03b6076800e8283050400741a98352003a03fc07f001d0206040800e821b043400742018a56003a0f8c373001d07a61b5800e83cf0de40074105820a003a043c087001d077e296800e82db05b4007416782ce003a0b5c16b001d075e34f861a839b1a7c2a7400d8d6600320e0c6b7001906be35a800c83431ae4006417d82fa00320c9c571001906361d6800c82f70ebc006416f875600320aac3a90019053e2d2800c825b0e9c006411d8d5e003208cc6770019045633a800c822319e4006406b80d6118a084c661094101be00e806e81d703ec0754107842a0a6a080c64d0319039e2e7849881c715cc14940df8c9a15e206dc4dd0c39034608e80d0819f0c5c216408d89b6023205cc02f039902be1088212814b19544d8409f8c9a2c5203dcb53008501c618b840c80c715ac0a740618592356a023c54d0bbd011605c838e8087006c46f403f8d2a04ec09e881c805300bc04d83830cc200a43b282b3077a30a40d1875b0e9e0cca014c6610706026c4bf875700520ccc0678a4a80730c7c4b1876905061d1439e802f05fa2544151846d071a029425c402d863e258c3fa873f0eae25fc04d83830cc2166c5258961066613942ed846680530cc453f82228047141c07d8c8d12c6285c1e980568043026c0884011804200bc057800d008e19e404f848b06020044181803f0052240c12a8023005a0ae449c84070aba1ca439f87650a6e2a4c5ef821f0606026c19080ff00721d443c28575074607c41c683b880730ddc30883a2805b240c01780af001a19e400d8d0f191a08ac39f897f048a091c49c40238022027c2458047004200a4007897b1a1e0dbc011821b00721fb42a8807f0352131c2c74029805e02bc0068679060600fc19e897b00860184007836f005a00a400d82f500560e045b840438606026c1ea83d707b218342cf81e90ada15743e383810a6205bc39487d10f161ad4479826f0bfe131420b862c807f011401f80430aba15ba030c303005e02bc006809b02921d9c3e0872b0fa62dbc1c086b50bfe18b412a85a1082209ba010c047005e02bc006809f09160cf40088577076a170c447881300420bf42ee80610462018c007837f00ae082c4b18381191a0c841dd801b01c203a40f3876680c7177417e802f015e003419e811501ce00b40f1801b08e2055450740618bba0bf4017831f08da1d144b187890ed2015c14a89508043027c01780af001a0cf42bb80110b86204c44780470cf2122c010831f0e7e258c02b800f06de008c0168029020201ec00d8063002e02041218245098e226421582a88043027c01780af001a0cf42bb80110b86011c33c848b0602086c010800f022a0dbc0118029020201ec17a8063020e020413484c70326018421582a901b50086409888f0136015c4b187c3191a0c8400d802101d20ae435d88990402081455b4047805e02bc006809f09160cf400885770136009406f802d001e) (ReplayFast.packedGroup 6 0x323439f896312fe1da40fb88cf066204dc50d824d038e0844100869503d612141c985a28403067c09e85a2836f014447280070d9e06dc6b485be83ef014447280070d9e0dc409d85f51ad2150c2df41e580a223940178863000e1b3c06680650a8612142d18351072605460a881ea8363080c02888e5000e1b3c0d8416d862e05b20efc14f02c1014619c8050811b04b40d7407781ee0232028c89d00a20bec19d886315fa01dc08380a703cd01de44e8863174a24aa028c0510a8612142d1867100ed074606983ce839b04b40e0408d811a2c1a05cc0ed0171014619d80510cde1a5c0f381d1095501460e685a30176014449585270d3a153419d81d190c6029c19c889c80a307342d180510d9e0bb2028c2ad0a9a115446783990cce02ec07d843711f620ec646873f0e8e1d5c52c834900da1c9414082d705de08c402886c8839b19c40cf8694837b099c0074107819a041a0dac11102f605c2095c111031a04aa0d8c6970d3235a42a1832b0b4505c603e816706c105ae1a981c0829b064c08a82dd081504ae145835e808f011c03f8081012e174c3ec831902d605c208cc50b0339040e0de81cc81cf258c18f40e38b3a0662006c353001903761198afe81af1d343e0849e81a705bc0aa8094818f167420484ef09a1030e08c81150b4502ee0f381df0d3902e60f3869c816f12341a984d0815b216c05b406b80fe003a031c00f054e0d72027c145043212d201bc22d14a6337a010c03711ca0084227888d016e088a025c18d04bd00ee116822e806f122c010c0b711d2012c021804f006e008433d8a61022a22fc27d860716261fbc4e281f6806f013c0258043006e12ec25b848f02ca2df201bc04f00762394025804306a2312a010c02110a608044468301006e23244704037804200ec472804b008612342698875001703740054021867a223410d888d04aa04d401d88e50b6a10cc02780b711d2026c025804311ae207c271806300d6192464784fb006e1f3430081e50bfe1a1c3f780211306331201bc04b0086013c64784fb0602223409a8037016e23a446b881f018e0c6409588bf11c2198461985e50b360e2450c83810456087c3f781c10a1e119437b853109d501ae031856b00d608f41ce406b80c601ac1e0887480d7100c30082e504c1013e100888d0602013c2708037013602dc474804b0086235c40f806b028a053412a814903a21d343e0872b080e255c09f8537049215d40d6843480d70804446804f09c210cc0708037016e23a446b881f10a60c8439f874512c6271436a87890fea33b4035811907260812035c65b0c0e2edc3d581b1060e039a027c04b0086013c08681050f9a0514429803b11ca01ac2d881b5111a2ddc05c406b8096010c0278105028a03841f184af0602214c40f800b0642238439f8747080e137468f87070ef20ecc37c80ad017609640ec404f80762394035856b0852012c02180d701c60f8c1fe84b1009e138c06981030f9a0a3c0a881e3008a11ec06182ba81a700ec47285b1111a0c040708853021e017c06981d1080e137420e89ad0ef507460258043139a2382027c03b11ca0744027885283a30cf410e40e3807623942c985b1043a138a035c04b0086035c01d88e516fa08e427183910639013e0538272806f080444684730136235c40f823f0ef2013c3f787fb12fe260c3a48733006e04d412a83351052008418f8537035a04942038d530aea0e8a01bc88d0096010c429805f064200dc18d88e0809f02dc47485db009e11143448661117e18dc02580430cb200ec472888d00d610dc0e883510b120ff42c8858d16fa038c1e08d72847f013c22280b711d2176c3fc868a809f11cc02780b711d2176c11f86eb0fee1a2a11fc23908e601ac05b88e90bb610dc01d88e50096010c27d8509097612d45308a01191e0ff41e08b7d09c605b430088bf0bfe1984624406b80d608e6100821d911a086e2e2879880d703844c8820100762394180888d0096010c06b80b711d2176c345846f00d604341fb4201807616c4472406b88e6038405b88e90bb6012c0218509028a214c02f83210e8e258c3bc87f5006e298c0cc88e0809f02dc47485db00762394025804307c610fc220804f0abe18dc03580e101ae16c42c9888d0c4e138c247818b096501ae05b88e90bb610dc0258043097612dc2478b7d00d61a243fd8749063e089c139406b892201aa0f2c0b711d2196433083cb117d074612a803b11ca026c0258043097612dc24688e1080e167c3e487c10e9233dc4cc821b076102960a2839a809f013c42980b711d2176c21f833d111a10e4052868b04aa02dc474809b0096010c40f87ef0fea1fdc4bf89830f1204fc4ab859f0c5e045c0d68405072e27341a784c111c1029632d86070d062b6c052404f816e23a402781d10ff611ba0e8c0ef1359013e21f80b711d2176c69c83e30076239402580430432012c02184bb0966038406b810d0b62013c1fb406b87c20ec201dc0b711d2074418080b711d217542b085770136012c02188d7103e0cf44298a9b11c2101c09184dd1a3e0964671803b08862dd4077876b01521d1405181c9039e034424389710a12147a01dc04b00860cf4429857706022a6c4708d1f049a158405b88e900760804062823919c609dc10c806b0802112414e81e503c60a240be81130129))) (q (q (ReplayFast.packedGroup 6 0x175422781b30ac2101c0128baf044a007402b813912c61edc3e187fb064228d412486050951007603e821905a212ec6478033007e044c0ce40038042002400d80390092010c00e85330baa202c42a83530366008c0128111003e003408980c10bfe000c0d4814108e20c4c235819280930cf40044039867a1664021801d1016215429985d500722eba01fc07d036a04ac04a401f86a60444006804b0381002600d8075111a00fc05288a10d9e00240668065005e21340d884c9018a265c2de873f035e01444bf8048801300fc00d8075014a2284004817f109a010c2ec80fb003d029600d84f5007d02760cf8bbe807f01d44468009005e213401f8043013a228436780cd00ca150c2428bbf0726054465a409d8036204c447805701ce04e44b182250ff60c842378ced0c0a0dd201fc075111a00bc426801b0136204c447800901f6027445086cf06421cfc3a387450e9225fc4c1898d12e202940128bdd0662093405881c703a6072c01f856112a613c437d81290dea00c433584350a0a069a01fc6cf0d96007c02888990b96032401f40b18d9e0294012838319e1007e190874512e21d1c4c683e90d9615f444c863b0f2a007a052c3710bea04ec06a819f0143150c5df409d8036204c4478819086204e43fd40758042006c0048303045a026c68789951ada1cfc3a2896307160e344bf86d512e21e243b4804104d609c45d9819107f20ca43e7853b0c5218b42eb841314ae16045e4863b086a13fc0ae80e90dcd013e25e801a803f1b3c1a9800d03d605e40e040098012007c446802f1099007e0048021003e008400d802f097a219a026c0e10339002600481ff009a013c45086cf01da078c34c869503e2113426485bd055606ba026c009009e2284367804c809f0084027801a80a30454108404f845a04d44ca83030e8a258c36a876904e209ac5b783c3059e0692026c0ed04061a62004c009005b13d400d4009804200b40048042805b07fc10c8145014a07ac530804f02fa02c4072802c80970b9c0bd8094801307fc09a801b097a175444788130366222c5d7811102da00e444c8353001a2c240e081eb000617fc3cf804b03520504238846b0422002201cc23507d2175404d848109b202745798c2f0a0613cc05f82c506b5006e01c889d009a16b402889470cb6006c47d883b1632052419d892b0e021dcc43180ef16ea017c39f8963028e1fd449a8b1308de33b4302848d153613ec20f845d080a106c65f404d809a00e601c802f0cc90136026889d003601444a388fb107605243e9807515fa177417d832f03e619644678b43011901d602889470036013419d886316ea258c3fa8ced0c0a23ec237841f0f960fec44e883b02921f4c3a6809b18ea019c4678a8717f214ec18383e507f1019e0888369011a077c07a40638a0e2b5a026c8e5113a006c028894711f620ec18180570292258c3b380ff0506019a01cc33911c9006e01c8863005e239400d8339113a26643a286d515fa32a201cc1e100a2251c00d883b0bba00e419e8afc805b00cc0ca402b82ce0e92014c16700c5006e01588cf009a2394017886303fe006c10c8145014a26840f5803304ce065200dc051128e23ec41d801b070600bc33080a1005a01d401485db01fa0c845ee83890e7e13f43ab8466809b233c17180d9009a0cec10c886303d614c406183cf07b605f40c081f51372052a061c8cf009a036410c81eb0a62078c1718051128e070c1ed809301a6025451882df0b96011415e4093843201ac0c480e518c9013617180d9107624ac049804d0c8224ac02889470cc220ec1c080c30676218c03786ab126a117439f40c381b2030c069811d028206240f7404d92560b8c06c883b009a024e1e7833b061e0f6c431806f026e24d2026c92b01b201444a3866111f60e04026833b10c6024c3558b3b07121cfc4b1811b023e13f4281875702c60422026c38101b220ec19d833910c62274355806f16761cfc49a811712fe00341a9895703d613540c98141018d00ae026802f000e218c088802b016307fc03e8219028a0d4425a819d00e202041e0402b809a0444017886300a2251c47d883b0036033c0d785ff05a60c0c0ee802b01421f4c1c6838b016218b2067c02f10c601444a388fb10760e0416980a196de00ac3b3404d91ca03cc028894700fa036407a80a10432078c32d8339113a01340228381033a085c082810d019e1e92079c0d900fa19f433d85a3010e0504007835702ce0262050c07d11ca036419c889d00a2251c07a865b16ba239419d80931256218c19c889d11f620ec0268381012e0284079824703b22a52079c09b0dfe1c044bf895f01e61162026c07d01b203d419d8339113a0f3c2e9830f07b60c2c026817102ce191c1ae81370522102430181d7081504de06c818105ee07ac0a0847a81eb04b402ec1c1079e05f41ed405180a2239409b82fd000e1b3c0178863013620ec19e889d15fa266468780f50e7e1d144b188cf12fe1d5c36a876907062d3419889a304e2286c126805d034612e41088177036d03d602888e5000e00bc4318137067a2bf4188889d05fa1b3c4cc8d0f0e8a1b5439e80f5049a084410086950b96132414f844d04f6078c0ed818d029e0ba20d8c453089a182c25d413780a2239400381b10d9e00bc431809b067a227418181e50036) (ReplayFast.packedGroup 6 0x6c04d8003157e1cfc3a2874912fe1d5c4b88041005a00944608000805b006c29980ef0032003455f87450daa08b424d8369007600b41a880db0686082449c82eb02ca123454d859d096e2e3c14880330179000600d822d1766000c333809b001a0e645268d670af62a1c08d824f0002057c2eb83f31af60d8c0398446805b14cc0778019003608b404d800d06d200ec481805301b62afc49c873f0e8a123454d897f0daa15542d4834305d60c14016803d079e062c0b2838117e6116403082a1002e0f72016c161079200b2030c67b00e1011e0928540807b12cc2668c648033000c033803d0676019c426800d00c22284001804704320b8c06c81e303d6011400c800f09ee040a030c54d019a229400e869c809b001c01040478036000c5ba898f19a500ee066818e806f2b84023402d85160ba200ac4ab002a19c400e80bb177d006665f8449056900360168003000e008401b82fb003608a401d833b0a660034053834301b2086400c872b03c600944af804503d2013455f403b806e006c00682b1125d003601b8003000e008400680a7007500de00d84f50006001c0108061067614cc01b8003000e008402dc339114100de00180070042006c119809b0bb2041c066800d06da155c04580e713fe009419c873f0eb62f241cc830d102600dc0368471039e0bfc02d80b480cf000c00383390041018600d8003000e0084119831f06721d1403c8896801b000c003802101b203b40f380b910b61a6433784c91542116c00640598676015e19c884c80a7098c63a40518222023200cc2fb0bb2098c119809b10ce265c073873f0e8a1cec4bf86d512e20a8c14f8587010609f45fc8018806f08cc18f89ff01ce1cfc3ad897f006e20a201fc3190489007624280a0802b080c34b832d0d310036076819d0156003a001c00306720032009c06b176a0672006c0130d9e00340e0839300a2004c00186cf001a007403481af007e000c009836d0036079c36781af072605f40298015029e207404a813d03120c32029c0ef1a2100fe34c813d007e1a5c2de881c80a3004c00186cf001a153434c81c102fa061404c403f8b8211546b484c8801b006c0018013007e1b3c1e282a502aa1a5c6b4819b099216f400680c500a202bc12f403f878a04b43678299095635a440e4037868e0d2413e806102b2144a018c0d903d20f3a017c35d063205ca009c0130672000a00fc0d905c60f3a00ac115032606ba009c01300060cec00a88a10a66029c00f8003002a026c00d88a100260cec29980ef157e1cfc4bf8983006200945fc802f0bae08b43a2897117661b54481884318ea036c02f8343127211e4183848d007e0934270816500a2038a018c11100ce05a4046402f845a0cec29980ef157e1d144b88bb30daa1cfc3ab897f1206210c04d857f1962337c11086370c76019c012805f07ce0d0c1f68bf9150e11e418282d702be014c3738476802b006c001801f002600bc077801510322dd43a389630e2a1fd401880dd006d00c600d8003003e004c017801516ea1d144b887470e0e1cfc409888f06760ed427d85010a1200fc44c897f02460cd455d80ef09ba00c4054403f86a602dc09881ea8063026c4bf8bf91576051c1ca805b086a147c2448030806f028c34480250cb204b41b4800900ce02340e382e10306055c1ae4015803600dc2f18014806f000c017803f003500be001801b06760ed442a880b109a2c8c4ca85d515fe00dc39f874509f6140428483e312fe25c42bf8cbf09762ecc1f6863b09e6217c070841f024a1b9c3af88d9066a056c0d582510741007e02b802f0026006c2f18233003e029c02c401f8036178c119801f00b3075444b401f8036178c119800302a6007a017c013005e015e49788a1003631bc00e8866809708b42ea81d4805f000c01788971032141c07d833b109a04cc0518899004a0d4c024c1110399010e3fa87910f6e0222017c003003600bc01fc9950e7e25fc020874512e208b404d85d517ea2bfc68b8bb31af6019c2808025083e2a1c5fc83ef060e016467d402f803626543a28971045a000c2ea8bf5003f0cec16c401380060364017821903d60d4c298801f062a0cec00d8233013600fc00988a11032226418f81230e7e1d14125897109ba25ba009c0d9043207ac1a985310466026c00989390bb20bec091834309ba1ca40fe872a8027036410c81eb07260d4c0be81e30bc600dc0a983e3097612cc204810d0c8a19041e0814d002606240698095029e06ba01fc2330136126c426886710aa217c2ec82fb133207ec67d80370e7e1d1c3a28415081e092c3bc897105f2021201ccc6f003500be0178039005e007c00d8233132e1d1436a86151952225a017c01f000600bc01dc33b0a6500be00d85e300060cec426821310b9007e00f800301b20b8c10c800903d6078c0be83db0126074200fc01f005e00e647a88a0805f000c06c82e30012009400d85d5005e0d4c00d8039112e065c01d403981ee065c051402f800603641718009004a006c44a802f07020f3c17580391aea225a01cc09b01ee1b7c037402f957620443a68237112d008e2ea84bd12c2363444b401f803600744268867042a217200ec33b0005002608880f48007000c00481ed0035000e0248003001214a402480030042002400d809b005e14cc42a880b10be)) (q (ReplayFast.packedGroup 6 0x1a6c1b3802504b2095c0e381c9039e225c06881b9019a019400b804d003600e4087400d8066001c19c833b0016002404d800d001e101c0088855101601f412a8013004a005439f874512be25fc4c186d501ae04fc2cf8537024a15a422f89771aa634d200ac033080e01cc12a809b06420c7c07f80f901d2087c60e80150a6e0524395401580660fbc22f804702b2035c19b87590a49004e0198009000e04b4025836900a2012402981c505c20e4c017812a802300cc004833b0016001c19c800d1192003e019809b10be23cc4198b7504aa1cfc3a2897f0daa255c09f818704ca2c5c29081ad1aa6117c1cb400d8066026c44c884d080e13745ba812300f5002e019833b000e0c041a9819909aa190424a816b02de04ba004c33900120364005833b00fa00cc04d884d1132101c09184dd06ce225c10c81e303d611c429884cb0f421e743a4877706421e3c20c400b80660364003830106760d4c0cc80b309aa1254048812e801300cc19c803d06760b8c06c800b0bfa00cc007800706760b8c06c800b0012009419c83b500b2003442a880b10be217412a84d90902019c2138ad903f20c8409384fd0a06159c39f83ff10110036019805f013600dc12a89271066137c07b86ab13be2b3439f8745023e25fc36a8a870a79002e019800706020d4c0cc80b309aa125418781be800f0cec003800b0a6601e402b400b80660034003800b0022017405383b504fe0ce444b8813111e137c646873f0e8e1d144bf87570e0e01d4001802507320974036823100aa009a001c00306da216c01a809c801b00cc003800b002201740538003000a0334032803b06720034012858b0cce0e641a8848f0042245444c810f09ba01a4080401180b60044113872b12be00cc13185fd064603dc18d892e801700cc003865b0bba333c62987ef0ff60bac4e287490f560e045ba80330062082c01240078016001c59e80130a66217432d850712b5004e003800b007a187c005800700c623bc03b400780660b8c19c80070a66213432d821718660e04012801f003a0f6c0a081a902ce0e94189400780660b8c19c800b007a181c04d8301002624bc2fe88a104aa137c07b805f13be045c26a84d30a6206040dd80df07b6001c012802d009e010c16040138066006400a865b05c6002c01b8071042e00941c08013003e05040d483db0056321200cc01501b200cc32d825500e2085c037802507021ca41c28b16802b0b8c19c800b112e03dc0358025002605040d48bbf002a018401f82910f3e010404082be801700cc04d83010672003c005853310aa202c42681490e9a1f04400813f013e045c203825310bd002e019800f067200f43038301004617f445089ab091a04840dd85310016006406f80290049008e01980ef0c0e008c022803711e601da022c65b013626ac2988acf0d45008e4478076801f0364171821903d6078c022819d001e041408682670286008c0b6407d811e00ca033c033080e01cc12a84d9084e0494093866101fa019c394873f0a6e0c7c10f804680cf00cc07e848101361d5c12589830fba330c124856900ce0d2a03dc4430e7e0e0412586530342132a03cc597006501de019860716ea01dc30b873e80d72b3c03540778066196c5ba873f12c625fc4e287f5176e032c03b403b86da00ea03bc60519da11bc2104075839e301a039c033072a1824635406f806609544c18175171a2dac04f405991320164409889700ee13ec009806f004901c6619803280d7308c01940698a62125a001c00500060bb2033c4e701d5017600280ed03ce1a62029c1610095013e320849502da0d62005c00b09a5001e003801517e501361c9818b03d5012e088812d06d20172010c48f0649000600080208023089c654400180220002021c243000101061f08000807b042c00040398a72000201bc23b000100d66958000800b0014000403389160002014c5b70001008e16d800080372a0c00040199896000200ac53f000100362f48000800f127400040038bde000600680030002001c0108015003224bc03d84ab05e1006600a80010006001c010804f0672225a00ac003000e008419d80030002001c00a8021001a006419c8023002613ec014801b0006196c10740298006196c00d8819109a03dc021868280270364171801d078e025c03f806b002606741aa80350179007606c801d003d008e0018001000e008419c80150036009414b801b0046213200ec2e300520f6a00ac533001a000c00380210032006c19c8c6f002a228200cc0031906006c299801918de000c0038021001a00cc19c88a1003a067c05640338006001c010833908aa228200cc01b004a00640258025003200e429940198036006428380fb0baa028a00cc0030cce006c00380210a6603c404d86ab0e7e1d1c3a2897f0eae2f244c6897100b600dc27d834d0af61fc41648207003200cc12d823507ea1b5a00cc01b0bae17340018667001a0e641a6857b0592006201bc00d0006001c010854d0d561d144b8809b0cce006c39f8bc90eae25fc34e85cb069a15ec3f880330592081c106825b0e4208d41fa87350b06158c1424033951e006a016c087006d0006001804d0676000200cc20702bd000600d8019097a0034000821905c6036408c803d03c607ac08681050c820d64022816d0379000629980ef0032) (ReplayFast.packedGroup 1 0x4019833b00120ce4005800d0a6617f401e80a700660024003833900160cec00685fd000a14cc077809b1132000c20384dd1a3e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478545 : (runProg 6 (evenMask 217) (s2478545,get4 s2478545 0) p2478545).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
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
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h27 h28 h30 h36 h48 h56 h58 h64 h90 h100 h108 h122 h123 h124 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u116 := (R (R u124 (R (R (R Z3099 u108 108) u122 122) u123 123) 124) u128 128)
  have u92 := (R (R u124 (R (R (R Z3101 u108 108) u122 122) u123 123) 124) u128 128)
  have u5 := Z3893
  have u69 := Z3894
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have u52 := (R u116 Z2647 116)
  have good : Claims4 f s2478545 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3882,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u1 Z814 1),(R Z1761 u100 100),(R u56 Z2807 56)⟩,⟨⟨Z290,Z3974,Z290,Z290⟩,Z1032,(R u57 Z2067 57),Z3166⟩,⟨⟨Z467,Z4094,Z467,Z467⟩,Z1199,Z2339,Z3433⟩,⟨(R Z673 u30 30),Z1553,(R (R Z2565 u52 52) u58 58),Z3665⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3910,(R u1 Z43 1),(R u1 Z43 1)⟩,Z868,(R (R u36 Z1844 36) u52 52),(R u56 Z2863 56)⟩,⟨⟨Z334,Z3997,Z334,Z334⟩,(R Z1100 u30 30),(R Z2138 u58 58),Z3225⟩,⟨⟨Z500,Z4129,Z500,Z500⟩,(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),Z2369,Z3500⟩,⟨(R u7 Z707 7),Z1577,(R Z2619 u52 52),Z3724⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3930,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z903,(R u37 Z1912 37),(R u121 Z2940 121)⟩,⟨⟨(R u71 Z369 71),Z4051,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1128,Z2185,Z3321⟩,⟨⟨(R Z567 u28 28),(R Z4151 u48 48),(R Z567 u28 28),(R Z567 u28 28)⟩,Z1447,Z2414,Z3564⟩,⟨(R u71 Z749 71),(R (R Z1631 u28 28) u64 64),(R u101 Z2736 101),Z3786⟩⟩,⟨⟨⟨Z178,(R Z3953 u48 48),Z178,Z178⟩,(R Z968 u91 91),(R u37 (R u7 Z1962 7) 37),(R u57 Z3112 57)⟩,⟨⟨Z440,Z4071,Z440,Z440⟩,(R u71 Z1171 71),Z2276,Z3373⟩,⟨Z615,Z1496,(R u57 Z2490 57),Z3610⟩,⟨Z790,(R u101 (R u65 Z1704 65) 101),Z2770,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3886,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u65 Z840 65),(R Z1813 u100 100),(R u56 Z2813 56)⟩,⟨⟨(R Z296 u69 69),Z3980,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1050,(R u57 Z2080 57),(R (R Z3183 u30 30) u58 58)⟩,⟨⟨Z479,Z4102,Z479,Z479⟩,Z1209,Z2349,Z3439⟩,⟨Z680,Z1557,(R u116 Z2570 116),Z3675⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3918,(R u65 Z62 65),(R u65 Z62 65)⟩,Z877,(R u101 Z1892 101),(R (R u56 (R Z2881 u52 52) 56) u64 64)⟩,⟨⟨(R u7 Z339 7),Z4003,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1106,(R Z2143 u58 58),(R Z3235 u64 64)⟩,⟨⟨Z515,(R Z4133 u48 48),Z515,Z515⟩,(R u27 Z1358 27),Z2373,Z3508⟩,⟨(R u7 Z716 7),Z1588,(R u116 Z2630 116),Z3752⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3938,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z914 u90 90),(R u101 Z1932 101),(R u121 Z2944 121)⟩,⟨⟨(R u1 Z389 1),Z4056,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u7 Z1141 7),Z2194,Z3325⟩,⟨⟨(R Z572 u28 28),Z4157,(R Z572 u28 28),(R Z572 u28 28)⟩,(R (R Z1470 u25 25) u30 30),Z2427,Z3570⟩,⟨Z759,(R u92 Z1638 92),Z2748,Z3792⟩⟩,⟨⟨⟨(R Z192 u100 100),Z3959,(R Z192 u100 100),(R Z192 u100 100)⟩,(R Z991 u28 28),(R u101 (R u71 Z1988 71) 101),(R u57 Z3123 57)⟩,⟨⟨(R u26 Z446 26),Z4077,(R u26 Z446 26),(R u26 Z446 26)⟩,Z1177,(R u37 Z2294 37),Z3386⟩,⟨Z629,Z1528,(R u57 Z2503 57),Z3616⟩,⟨Z796,(R u36 Z1726 36),Z2784,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3898,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u65 Z851 65),(R u36 Z1825 36),Z2843⟩,⟨⟨(R u71 Z320 71),Z3986,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1058,(R u121 Z2100 121),Z3194⟩,⟨⟨(R Z489 u90 90),Z4117,(R Z489 u90 90),(R Z489 u90 90)⟩,(R Z1230 u120 120),Z2358,Z3449⟩,⟨Z690,Z1562,(R u116 Z2583 116),Z3710⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3922,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u26 Z881 26),(R u101 Z1899 101),(R u57 Z2919 57)⟩,⟨⟨(R u7 Z343 7),Z4008,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1115,Z2161,Z3257⟩,⟨⟨(R Z544 u91 91),Z4139,(R Z544 u91 91),(R Z544 u91 91)⟩,(R (R u27 (R Z1363 u25 25) 27) u28 28),Z2382,Z3514⟩,⟨(R u7 Z725 7),(R Z1600 u91 91),(R u124 (R u116 Z2688 116) 124),Z3763⟩⟩,⟨⟨⟨(R u36 Z154 36),Z3944,(R u36 Z154 36),(R u36 Z154 36)⟩,(R u27 Z922 27),(R u101 Z1936 101),(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R Z410 u25 25),Z4060,(R Z410 u25 25),(R Z410 u25 25)⟩,(R u7 Z1148 7),(R (R Z2219 u108 108) u123 123),Z3333⟩,⟨(R u92 Z584 92),Z1479,Z2465,Z3577⟩,⟨Z770,Z1659,Z2760,Z3826⟩⟩,⟨⟨⟨Z264,Z3965,Z264,Z264⟩,(R (R Z996 u28 28) u52 52),Z2011,(R u121 Z3137 121)⟩,⟨⟨Z453,Z4086,Z453,Z453⟩,Z1187,(R u101 Z2310 101),Z3401⟩,⟨Z644,Z1535,(R u121 Z2529 121),Z3652⟩,⟨Z800,Z1730,Z2797,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3902,(R u1 Z36 1),(R u1 Z36 1)⟩,Z859,(R (R u36 Z1839 36) u52 52),(R Z2855 u120 120)⟩,⟨⟨(R u71 Z330 71),Z3991,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1075 u69 69),Z2112,(R (R Z3207 u122 122) u128 128)⟩,⟨⟨Z494,Z4121,Z494,Z494⟩,(R u121 Z1280 121),Z2365,Z3471⟩,⟨Z702,(R u27 Z1566 27),Z2607,Z3716⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3926 u48 48),(R u65 Z71 65),(R u65 Z71 65)⟩,Z891,(R u37 Z1906 37),(R u57 Z2924 57)⟩,⟨⟨(R u71 Z364 71),Z4012,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1124,(R Z2168 u122 122),(R (R Z3262 u123 123) u128 128)⟩,⟨⟨Z548,Z4145,Z548,Z548⟩,(R u124 (R u92 Z1438 92) 124),(R Z2404 u48 48),Z3524⟩,⟨(R u71 Z742 71),(R (R Z1627 u28 28) u30 30),(R u37 Z2710 37),Z3780⟩⟩,⟨⟨⟨Z158,Z3949,Z158,Z158⟩,(R u27 Z935 27),(R u101 Z1940 101),Z3105⟩,⟨⟨(R u65 Z422 65),Z4066,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u71 Z1163 71),(R u36 Z2225 36),Z3337⟩,⟨Z602,Z1490,(R Z2485 u128 128),Z3591⟩,⟨(R Z782 u48 48),(R u37 (R u1 Z1678 1) 37),(R u56 Z2766 56),Z3830⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3970,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u116 (R u92 Z1016 92) 116),(R (R Z2058 u100 100) u120 120),(R u121 Z3144 121)⟩,⟨⟨(R u26 Z457 26),(R Z4090 u48 48),(R u26 Z457 26),(R u26 Z457 26)⟩,Z1194,Z2325,Z3417⟩,⟨Z653,Z1542,Z2547,Z3658⟩,⟨Z804,Z1756,(R Z2801 u120 120),Z3878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3883,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u1 Z817 1),(R Z1762 u100 100),(R u56 Z2808 56)⟩,⟨⟨Z291,Z3975,Z291,Z291⟩,Z1038,(R u57 Z2070 57),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z470,Z4099,Z470,Z470⟩,(R u56 Z1200 56),Z2346,Z3434⟩,⟨(R Z675 u30 30),(R u27 Z1554 27),(R Z2566 u58 58),Z3666⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3912,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u26 Z869 26),(R u37 (R Z1888 u5 5) 37),(R u56 Z2869 56)⟩,⟨⟨(R u7 Z335 7),Z3998,(R u7 Z335 7),(R u7 Z335 7)⟩,(R Z1102 u30 30),(R Z2140 u58 58),(R Z3232 u64 64)⟩,⟨⟨(R u27 Z503 27),Z4130,(R u27 Z503 27),(R u27 Z503 27)⟩,(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),Z2370,Z3501⟩,⟨(R u7 Z710 7),Z1581,(R u116 Z2621 116),Z3733⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3935,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z909,(R u37 Z1913 37),(R u121 Z2941 121)⟩,⟨⟨(R u71 Z370 71),Z4052,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u7 Z1135 7),Z2188,Z3322⟩,⟨⟨(R Z569 u28 28),(R Z4152 u48 48),(R Z569 u28 28),(R Z569 u28 28)⟩,Z1461,Z2415,Z3566⟩,⟨(R u71 Z751 71),(R (R (R Z1632 u28 28) u30 30) u64 64),(R u101 Z2738 101),Z3787⟩⟩,⟨⟨⟨Z179,Z3954,Z179,Z179⟩,Z970,(R u37 (R u7 Z1971 7) 37),(R u57 Z3116 57)⟩,⟨⟨Z441,(R Z4072 u48 48),Z441,Z441⟩,(R u71 Z1172 71),(R u37 Z2278 37),Z3382⟩,⟨(R Z621 u5 5),Z1497,(R u57 Z2493 57),Z3613⟩,⟨Z791,Z1712,Z2771,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3895,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u65 Z845 65),(R Z1814 u100 100),(R u56 Z2815 56)⟩,⟨⟨(R u7 Z314 7),Z3983,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1051,(R u57 Z2083 57),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨Z481,Z4114,Z481,Z481⟩,Z1210,(R Z2351 u48 48),Z3443⟩,⟨Z682,(R u27 Z1558 27),(R u116 Z2571 116),Z3679⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3919,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u26 Z878 26),(R u101 Z1895 101),(R u56 (R Z2882 u52 52) 56)⟩,⟨⟨(R u7 Z340 7),Z4004,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1107,Z2148,(R Z3236 u64 64)⟩,⟨⟨Z523,Z4134,Z523,Z523⟩,(R u27 Z1359 27),Z2374,Z3509⟩,⟨(R u7 Z719 7),Z1589,(R Z2646 u123 123),Z3754⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3939,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z916 u90 90),(R u101 Z1933 101),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R u1 Z392 1),Z4057,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u7 Z1143 7),Z2195,Z3327⟩,⟨⟨Z573,Z4160,Z573,Z573⟩,(R (R Z1472 u25 25) u30 30),Z2430,Z3572⟩,⟨Z761,(R u92 Z1644 92),Z2753,Z3820⟩⟩,⟨⟨⟨Z247,Z3960,Z247,Z247⟩,(R (R Z992 u28 28) u52 52),(R u101 (R u71 Z1997 71) 101),(R u57 Z3124 57)⟩,⟨⟨(R u26 Z450 26),Z4078,(R u26 Z450 26),(R u26 Z450 26)⟩,Z1182,Z2299,Z3388⟩,⟨Z631,Z1529,(R u121 Z2519 121),Z3617⟩,⟨Z797,(R u36 Z1727 36),Z2786,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3899,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u65 Z853 65),(R u36 Z1831 36),Z2847⟩,⟨⟨(R u71 Z321 71),Z3988,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1067,(R u121 Z2102 121),Z3204⟩,⟨⟨(R Z490 u90 90),(R Z4118 u48 48),(R Z490 u90 90),(R Z490 u90 90)⟩,(R Z1233 u120 120),Z2359,Z3454⟩,⟨Z699,Z1563,(R Z2592 u122 122),Z3712⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3923,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u26 Z882 26),(R u101 Z1901 101),(R u57 Z2920 57)⟩,⟨⟨(R u7 Z344 7),Z4009,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1120,(R (R Z2164 u108 108) u122 122),(R (R Z3258 u123 123) u128 128)⟩,⟨⟨(R Z545 u91 91),(R Z4140 u48 48),(R Z545 u91 91),(R Z545 u91 91)⟩,(R (R u27 (R Z1364 u25 25) 27) u28 28),Z2394,Z3515⟩,⟨(R u71 Z736 71),(R Z1604 u91 91),(R (R u116 (R Z2696 u100 100) 116) u120 120),Z3775⟩⟩,⟨⟨⟨Z155,Z3945,Z155,Z155⟩,Z924,(R u101 Z1937 101),(R u57 Z3013 57)⟩,⟨⟨(R u65 Z415 65),Z4063,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u7 Z1149 7),(R (R Z2220 u108 108) u123 123),Z3334⟩,⟨(R u92 Z586 92),Z1485,(R (R Z2482 u108 108) u128 128),Z3578⟩,⟨Z772,(R u37 (R u1 Z1666 1) 37),Z2762,Z3827⟩⟩,⟨⟨⟨Z265,Z3966,Z265,Z265⟩,(R u116 (R u92 Z1005 92) 116),(R u56 (R u36 Z2023 36) 56),(R u121 Z3138 121)⟩,⟨⟨(R u26 Z454 26),Z4087,(R u26 Z454 26),(R u26 Z454 26)⟩,(R u56 Z1189 56),(R u101 Z2311 101),Z3408⟩,⟨(R Z647 u69 69),Z1536,(R u121 Z2532 121),Z3653⟩,⟨Z801,Z1731,Z2798,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3907,(R u1 Z37 1),(R u1 Z37 1)⟩,Z864,(R (R u36 Z1841 36) u52 52),(R Z2856 u120 120)⟩,⟨⟨(R u71 Z331 71),(R Z3992 u48 48),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1076,Z2117,(R Z3209 u122 122)⟩,⟨⟨(R u27 Z496 27),Z4122,(R u27 Z496 27),(R u27 Z496 27)⟩,(R (R Z1282 u90 90) u91 91),Z2366,Z3472⟩,⟨Z703,Z1568,(R Z2615 u52 52),Z3718⟩⟩,⟨⟨⟨Z87,Z3927,Z87,Z87⟩,Z894,(R u37 Z1907 37),(R u57 Z2926 57)⟩,⟨⟨(R u71 Z366 71),Z4015,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1125,(R (R Z2169 u108 108) u122 122),Z3317⟩,⟨⟨Z551,Z4146,Z551,Z551⟩,(R u124 (R u92 Z1439 92) 124),(R Z2406 u48 48),Z3530⟩,⟨(R u71 Z745 71),(R (R (R Z1628 u28 28) u30 30) u64 64),(R u37 Z2716 37),Z3782⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3950,(R u36 Z159 36),(R u36 Z159 36)⟩,Z940,(R u101 Z1941 101),(R u57 Z3106 57)⟩,⟨⟨(R u65 Z424 65),Z4068,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u71 Z1165 71),Z2227,Z3339⟩,⟨Z605,Z1493,(R (R Z2486 u108 108) u128 128),Z3593⟩,⟨Z785,(R u101 (R u65 Z1692 65) 101),(R u56 Z2767 56),Z3832⟩⟩,⟨⟨⟨Z284,Z3971,Z284,Z284⟩,Z1023,(R (R Z2060 u100 100) u120 120),(R u121 Z3149 121)⟩,⟨⟨(R u26 Z459 26),Z4091,(R u26 Z459 26),(R u26 Z459 26)⟩,(R u56 Z1195 56),Z2329,Z3425⟩,⟨Z654,Z1546,Z2560,Z3660⟩,⟨Z805,Z1757,(R Z2802 u120 120),Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3884,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u1 Z821 1),Z1765,(R u56 Z2810 56)⟩,⟨⟨Z292,Z3978,Z292,Z292⟩,(R Z1046 u5 5),(R u57 Z2074 57),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨Z473,Z4100,Z473,Z473⟩,(R u56 Z1201 56),Z2347,Z3436⟩,⟨(R Z678 u30 30),Z1555,(R (R Z2567 u52 52) u58 58),Z3668⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3913,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u26 Z873 26),(R u101 Z1890 101),(R u56 Z2875 56)⟩,⟨⟨(R u7 Z336 7),Z4001,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1103,(R Z2141 u58 58),(R Z3233 u64 64)⟩,⟨⟨(R u27 Z509 27),Z4131,(R u27 Z509 27),(R u27 Z509 27)⟩,(R (R (R u26 (R Z1313 u25 25) 26) u30 30) u58 58),Z2371,Z3503⟩,⟨(R u7 Z713 7),Z1582,(R u116 Z2626 116),Z3739⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3936,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z911 u90 90),(R u37 Z1914 37),(R u121 Z2942 121)⟩,⟨⟨Z386,Z4054,Z386,Z386⟩,(R u7 Z1137 7),Z2191,Z3323⟩,⟨⟨(R Z570 u28 28),Z4153,(R Z570 u28 28),(R Z570 u28 28)⟩,(R (R Z1468 u25 25) u30 30),Z2418,Z3568⟩,⟨Z754,(R u92 Z1633 92),(R u101 Z2742 101),Z3789⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3955,(R Z190 u100 100),(R Z190 u100 100)⟩,Z971,(R u37 (R u7 Z1973 7) 37),(R u57 Z3117 57)⟩,⟨⟨(R u26 Z443 26),Z4073,(R u26 Z443 26),(R u26 Z443 26)⟩,(R u71 Z1174 71),(R u37 Z2285 37),Z3384⟩,⟨(R Z625 u5 5),Z1498,(R u57 Z2497 57),Z3614⟩,⟨Z794,(R u36 Z1723 36),Z2772,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3896,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u65 Z847 65),(R u36 Z1819 36),Z2817⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3984,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1054,(R u121 Z2093 121),Z3192⟩,⟨⟨Z484,Z4115,Z484,Z484⟩,Z1220,(R Z2353 u48 48),Z3445⟩,⟨Z685,(R u27 Z1559 27),(R u116 Z2579 116),Z3707⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3920,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u26 Z879 26),(R u101 Z1896 101),(R (R u56 (R Z2884 u52 52) 56) u64 64)⟩,⟨⟨(R u7 Z341 7),Z4006,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1109,Z2150,Z3237⟩,⟨⟨Z526,Z4135,Z526,Z526⟩,(R u27 Z1361 27),Z2375,Z3510⟩,⟨(R u7 Z722 7),Z1594,(R u124 (R u116 Z2675 116) 124),Z3756⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3940,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z917,(R u101 Z1934 101),(R u57 Z3010 57)⟩,⟨⟨(R u1 Z396 1),(R Z4058 u48 48),(R u1 Z396 1),(R u1 Z396 1)⟩,(R u7 Z1145 7),Z2207,Z3328⟩,⟨⟨(R u92 Z575 92),Z4161,(R u92 Z575 92),(R u92 Z575 92)⟩,Z1474,Z2432,Z3574⟩,⟨Z764,(R u92 Z1649 92),(R u56 Z2754 56),Z3823⟩⟩,⟨⟨⟨Z261,Z3961,Z261,Z261⟩,(R (R Z994 u28 28) u52 52),(R u101 (R u71 Z1999 71) 101),(R u121 Z3132 121)⟩,⟨⟨Z451,Z4082,Z451,Z451⟩,Z1183,(R u101 Z2304 101),Z3390⟩,⟨Z635,Z1530,(R u121 Z2523 121),Z3619⟩,⟨Z798,(R u36 Z1728 36),Z2788,Z3868⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3900,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u65 Z854 65),(R u36 Z1833 36),Z2850⟩,⟨⟨(R u71 Z327 71),Z3989,(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z1070 u69 69),(R u121 Z2106 121),(R (R Z3205 u122 122) u128 128)⟩,⟨⟨(R Z492 u90 90),(R Z4119 u48 48),(R Z492 u90 90),(R Z492 u90 90)⟩,(R Z1234 u120 120),Z2361,Z3456⟩,⟨Z700,(R u27 Z1564 27),Z2594,Z3713⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3924,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u26 Z884 26),(R u101 (R Z1904 u69 69) 101),(R u57 Z2921 57)⟩,⟨⟨Z360,(R Z4010 u48 48),Z360,Z360⟩,Z1121,(R (R Z2166 u108 108) u122 122),(R (R Z3259 u123 123) u128 128)⟩,⟨⟨Z546,Z4141,Z546,Z546⟩,(R (R u27 (R Z1365 u25 25) 27) u28 28),Z2395,Z3519⟩,⟨(R u71 Z739 71),Z1606,Z2700,Z3776⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3946,(R u36 Z156 36),(R u36 Z156 36)⟩,(R u27 Z926 27),(R u101 Z1938 101),(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u65 Z418 65),Z4064,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u71 Z1158 71),(R (R Z2221 u108 108) u123 123),Z3335⟩,⟨(R Z594 u108 108),Z1487,(R Z2483 u108 108),Z3579⟩,⟨Z775,(R u37 (R u1 Z1672 1) 37),(R u56 Z2764 56),Z3828⟩⟩,⟨⟨⟨Z267,Z3967,Z267,Z267⟩,(R u116 (R u92 Z1011 92) 116),(R u56 (R u36 Z2030 36) 56),(R u121 Z3142 121)⟩,⟨⟨Z455,Z4088,Z455,Z455⟩,(R u56 Z1191 56),(R u101 Z2313 101),Z3410⟩,⟨(R Z651 u69 69),Z1540,Z2537,Z3654⟩,⟨Z802,Z1732,Z2799,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3908,(R u1 Z38 1),(R u1 Z38 1)⟩,Z865,(R (R u36 Z1842 36) u52 52),(R Z2857 u120 120)⟩,⟨⟨(R u71 Z332 71),Z3993,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1089,Z2119,(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z497,Z4123,Z497,Z497⟩,(R (R (R u26 (R Z1309 u25 25) 26) u28 28) u30 30),Z2367,Z3488⟩,⟨Z704,(R u27 Z1571 27),(R Z2616 u52 52),Z3721⟩⟩,⟨⟨⟨Z88,Z3928,Z88,Z88⟩,Z897,(R u37 Z1908 37),(R (R u57 (R Z2929 u25 25) 57) u58 58)⟩,⟨⟨(R u71 Z367 71),Z4016,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1126,Z2170,Z3318⟩,⟨⟨Z557,(R Z4147 u48 48),Z557,Z557⟩,(R u124 (R u92 Z1440 92) 124),Z2409,Z3531⟩,⟨(R u71 Z746 71),(R (R (R Z1629 u28 28) u30 30) u64 64),(R u101 Z2729 101),Z3783⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3951,(R u36 Z160 36),(R u36 Z160 36)⟩,Z947,Z1957,(R u57 Z3110 57)⟩,⟨⟨(R u65 Z427 65),Z4069,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u71 Z1167 71),(R u36 Z2232 36),Z3341⟩,⟨Z606,Z1494,(R (R Z2487 u108 108) u128 128),Z3596⟩,⟨Z787,(R u101 (R u65 Z1698 65) 101),(R u56 Z2768 56),Z3833⟩⟩,⟨⟨⟨Z285,Z3972,Z285,Z285⟩,Z1025,(R (R Z2062 u100 100) u120 120),(R u121 Z3150 121)⟩,⟨⟨(R u26 Z460 26),Z4092,(R u26 Z460 26),(R u26 Z460 26)⟩,(R u56 Z1197 56),Z2335,Z3427⟩,⟨Z656,(R Z1547 u90 90),(R (R Z2562 u52 52) u58 58),Z3661⟩,⟨Z809,Z1758,(R Z2805 u120 120),Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3885,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u1 Z823 1),(R u36 Z1773 36),(R u56 Z2811 56)⟩,⟨⟨Z293,Z3979,Z293,Z293⟩,(R Z1049 u5 5),(R u57 Z2076 57),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨Z477,Z4101,Z477,Z477⟩,(R u56 Z1202 56),Z2348,Z3437⟩,⟨Z679,Z1556,(R u116 Z2568 116),Z3670⟩⟩,⟨⟨⟨Z61,Z3914,Z61,Z61⟩,(R u26 Z875 26),(R u101 Z1891 101),(R (R u56 (R Z2880 u52 52) 56) u64 64)⟩,⟨⟨(R u7 Z338 7),Z4002,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1105,(R Z2142 u58 58),(R Z3234 u64 64)⟩,⟨⟨(R u27 Z512 27),Z4132,(R u27 Z512 27),(R u27 Z512 27)⟩,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z2372,Z3505⟩,⟨(R u7 Z714 7),Z1583,(R u116 Z2627 116),Z3746⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3937,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z912 u90 90),Z1931,(R u121 Z2943 121)⟩,⟨⟨Z387,Z4055,Z387,Z387⟩,(R u7 Z1139 7),Z2193,Z3324⟩,⟨⟨(R Z571 u28 28),Z4156,(R Z571 u28 28),(R Z571 u28 28)⟩,(R (R Z1469 u25 25) u30 30),Z2420,Z3569⟩,⟨Z758,(R u92 Z1637 92),(R u101 Z2745 101),Z3791⟩⟩,⟨⟨⟨(R Z191 u100 100),Z3958,(R Z191 u100 100),(R Z191 u100 100)⟩,Z973,(R u37 (R u7 Z1974 7) 37),(R u57 Z3118 57)⟩,⟨⟨Z444,Z4074,Z444,Z444⟩,(R u71 Z1175 71),(R u37 Z2291 37),Z3385⟩,⟨Z628,Z1499,(R u57 Z2499 57),Z3615⟩,⟨Z795,(R u36 Z1724 36),Z2773,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3897,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u65 Z849 65),(R u36 Z1822 36),Z2832⟩,⟨⟨(R u71 Z319 71),Z3985,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1056,(R u121 Z2096 121),Z3193⟩,⟨⟨(R Z487 u90 90),Z4116,(R Z487 u90 90),(R Z487 u90 90)⟩,Z1222,Z2356,Z3446⟩,⟨Z687,(R u27 Z1560 27),(R u116 Z2580 116),Z3708⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3921,(R u65 Z66 65),(R u65 Z66 65)⟩,Z880,(R u101 Z1898 101),(R (R u56 (R Z2885 u52 52) 56) u64 64)⟩,⟨⟨(R u7 Z342 7),Z4007,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1112,Z2152,Z3253⟩,⟨⟨(R Z540 u91 91),Z4138,(R Z540 u91 91),(R Z540 u91 91)⟩,(R (R u27 (R Z1362 u25 25) 27) u28 28),Z2376,Z3512⟩,⟨(R u7 Z723 7),Z1595,(R u124 (R u116 Z2682 116) 124),Z3757⟩⟩,⟨⟨⟨Z141,Z3941,Z141,Z141⟩,(R u27 Z919 27),(R u101 Z1935 101),(R u57 Z3011 57)⟩,⟨⟨(R u1 Z398 1),Z4059,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u7 Z1146 7),(R (R Z2217 u108 108) u123 123),Z3331⟩,⟨⟨(R u92 Z578 92),Z4167,(R u92 Z578 92),(R u92 Z578 92)⟩,Z1475,Z2434,Z3575⟩,⟨Z769,(R Z1656 u128 128),(R u56 Z2755 56),Z3825⟩⟩,⟨⟨⟨Z263,Z3964,Z263,Z263⟩,(R (R Z995 u28 28) u52 52),(R u101 (R u71 Z2000 71) 101),(R u121 Z3136 121)⟩,⟨⟨(R u26 Z452 26),Z4085,(R u26 Z452 26),(R u26 Z452 26)⟩,Z1184,(R u101 Z2307 101),Z3394⟩,⟨Z637,Z1534,(R u121 Z2525 121),Z3620⟩,⟨Z799,Z1729,Z2796,Z3873⟩⟩⟩,⟨⟨⟨⟨Z35,Z3901,Z35,Z35⟩,(R u65 Z856 65),(R u36 Z1836 36),(R Z2853 u120 120)⟩,⟨⟨(R u71 Z328 71),Z3990,(R u71 Z328 71),(R u71 Z328 71)⟩,(R Z1072 u69 69),(R u121 Z2109 121),(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z493,Z4120,Z493,Z493⟩,(R u121 Z1279 121),Z2362,Z3469⟩,⟨Z701,(R u27 Z1565 27),Z2606,Z3715⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3925 u48 48),(R u65 Z70 65),(R u65 Z70 65)⟩,Z887,Z1905,(R u57 Z2923 57)⟩,⟨⟨(R u71 Z362 71),Z4011,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1123,(R (R Z2167 u108 108) u122 122),(R (R Z3260 u123 123) u128 128)⟩,⟨⟨Z547,Z4142,Z547,Z547⟩,(R u27 (R Z1367 u25 25) 27),Z2401,Z3521⟩,⟨(R u71 Z740 71),Z1614,(R u37 Z2703 37),Z3778⟩⟩,⟨⟨⟨(R u36 Z157 36),Z3947,(R u36 Z157 36),(R u36 Z157 36)⟩,(R u27 Z932 27),(R u101 Z1939 101),(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R u65 Z421 65),Z4065,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u71 Z1161 71),(R Z2222 u123 123),Z3336⟩,⟨Z599,Z1489,(R (R Z2484 u108 108) u128 128),Z3589⟩,⟨(R Z780 u48 48),(R u37 (R u1 Z1677 1) 37),(R u56 Z2765 56),Z3829⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3969,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u116 (R u92 Z1014 92) 116),Z2052,(R u121 Z3143 121)⟩,⟨⟨(R u26 Z456 26),(R Z4089 u48 48),(R u26 Z456 26),(R u26 Z456 26)⟩,Z1193,(R u101 Z2317 101),Z3412⟩,⟨Z652,Z1541,Z2541,Z3656⟩,⟨Z803,Z1755,(R Z2800 u120 120),Z3877⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3909,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u26 Z866 26),(R (R u36 Z1843 36) u52 52),(R u56 Z2862 56)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3994,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z1098 u30 30),Z2124,Z3211⟩,⟨⟨(R u27 Z499 27),Z4128,(R u27 Z499 27),(R u27 Z499 27)⟩,(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),Z2368,Z3491⟩,⟨Z705,(R u27 Z1572 27),(R Z2618 u52 52),Z3722⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3929,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z902,(R u37 Z1910 37),(R u121 Z2939 121)⟩,⟨⟨(R u71 Z368 71),Z4050,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1127,Z2183,Z3319⟩,⟨⟨Z559,(R Z4148 u48 48),Z559,Z559⟩,(R u92 (R (R Z1441 u90 90) u91 91) 92),Z2411,Z3563⟩,⟨(R u71 Z748 71),(R (R Z1630 u30 30) u64 64),(R u101 Z2732 101),Z3784⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3952,(R u36 Z161 36),(R u36 Z161 36)⟩,(R Z964 u91 91),Z1958,(R u57 Z3111 57)⟩,⟨⟨Z436,Z4070,Z436,Z436⟩,(R u71 Z1169 71),(R u36 Z2238 36),Z3372⟩,⟨Z609,Z1495,Z2488,Z3608⟩,⟨Z788,(R u101 (R u65 Z1703 65) 101),(R u56 Z2769 56),Z3835⟩⟩,⟨⟨⟨Z287,(R Z3973 u48 48),Z287,Z287⟩,Z1028,Z2064,Z3158⟩,⟨⟨Z462,Z4093,Z462,Z462⟩,(R u56 Z1198 56),Z2336,Z3432⟩,⟨Z665,(R Z1552 u90 90),(R (R Z2563 u52 52) u58 58),Z3663⟩,⟨Z811,(R Z1760 u100 100),Z2806,Z3881⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478545 ok2478545)
