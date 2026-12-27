import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1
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
private def s2296094 : Store4 := (node (node (node (node (node (lf 286725) (lf 58827831877675) (lf 14698586323) (lf 3309867)) (node (lf 927837191354318982) (lf 106114751766673) (lf 811043) (lf 3375485)) (node (lf 50031738740763) (lf 102816351084699) (lf 1076488969238724782) (lf 126454307012636)) (node (lf 12013838499) (lf 106115691421881) (lf 139104127525053) (lf 17046683715))) (node (node (lf 4630585349) (lf 103915728511147) (lf 118211594469526) (lf 3440955)) (node (lf 82814444134824463330082835) (lf 12282388643) (lf 1071984270166999238) (lf 11274616839)) (node (lf 121506840682651) (lf 139101174472861) (lf 679987) (lf 100067101294636)) (node (lf 335909) (lf 1614019) (lf 141304358887647) (lf 16913186940))) (node (node (lf 581639) (lf 7449468967) (lf 8389369947) (lf 3318163)) (node (lf 117108525670533) (lf 11437512784544503480342) (lf 1941613) (lf 15435874311)) (node (lf 4228112407) (lf 34638576148511) (lf 2097336) (lf 14228570166)) (node (lf 100616656707747) (lf 630851) (lf 3252619) (lf 100616656707747))) (node (node (lf 42334217805837) (lf 4362477615) (lf 1826911) (lf 3285391)) (node (lf 7896026205551422750854) (lf 12416639129) (lf 139104127393965) (lf 1736856)) (node (lf 4362346525) (lf 140200551866543) (lf 17114816731) (lf 13087801408)) (node (lf 92919941079177) (lf 14832738501) (lf 3326223) (lf 92919941079177)))) (node (node (node (lf 1106053) (lf 102815948431523) (lf 8043744303020015894674) (lf 3375413)) (node (lf 9731940489) (lf 864788446778294416) (lf 195720318304324) (lf 3473789)) (node (lf 102814874558611) (lf 9224227824150620029082) (lf 202317522370608) (lf 100066832859176)) (node (lf 15235080355) (lf 141300197744817) (lf 1139548160517701820) (lf 1753167))) (node (node (lf 9463472261) (lf 130304007577765) (lf 6241869851) (lf 3408193)) (node (lf 12013723795) (lf 837769598262853778) (lf 15638257833) (lf 12214255623)) (node (lf 6936696433977169445004) (lf 1135011022429847708) (lf 2056371) (lf 13892943916)) (node (lf 95119098552453) (lf 1613893) (lf 1153061709118554302) (lf 139654889193596))) (node (node (lf 1630343) (lf 16040468655) (lf 8389369885) (lf 3539297)) (node (lf 30238650327059) (lf 100617327796375) (lf 68726792478765) (lf 17046683655)) (node (lf 12819112095) (lf 96114251522628260181950494) (lf 8523849851) (lf 139650191573046)) (node (lf 127005338427555) (lf 1925325) (lf 3416479) (lf 127005338427555))) (node (node (lf 95117487743109) (lf 35737416605713) (lf 140202699612375) (lf 3408241)) (node (lf 101715631349911) (lf 12416524441) (lf 138554371571884) (lf 17046896766)) (node (lf 106113677910169) (lf 7084410014100092207262) (lf 9372081034554964132026) (lf 14362869824)) (node (lf 128104447402121) (lf 14832738445) (lf 3211543) (lf 128104447402121)))) (node (node (node (lf 1204359) (lf 837765199746654370) (lf 120960574963860) (lf 3522869)) (node (lf 11879587985) (lf 417827) (lf 1892455) (lf 3383707)) (node (lf 981871590655615122) (lf 106115557187757) (lf 1007735) (lf 13087604776)) (node (lf 1351717) (lf 9445602264933595545776) (lf 69826975227967) (lf 16913129596))) (node (node (lf 13221601413) (lf 8707655931444491223180) (lf 14967087323) (lf 3522881)) (node (lf 1946329093) (lf 169328146415636) (lf 7449960547) (lf 12885426183)) (node (lf 8117414155484147122316) (lf 35738356244527) (lf 137454121795762) (lf 138550008840236)) (node (lf 1368103) (lf 116561924366530) (lf 141304359002305) (lf 1368103))) (node (node (lf 92918464454789) (lf 12819226791) (lf 139103053717709) (lf 3457381)) (node (lf 118207768879251) (lf 828762948696850582) (lf 8389501005) (lf 11543969836)) (node (lf 14966579355) (lf 140200686117051) (lf 8523833451) (lf 12482895930)) (node (lf 8486285992611741450374) (lf 1053962173398220994) (lf 3383707) (lf 8486285992611741450374))) (node (node (lf 112710479093893) (lf 4362477609) (lf 1004422578034032798) (lf 3539313)) (node (lf 720660063086346376) (lf 11585104751532957909018) (lf 8523735143) (lf 102265050841116)) (node (lf 106113677861009) (lf 9371810785588483047582) (lf 208915598884956) (lf 1736771)) (node (lf 8560118009301034123428) (lf 909391) (lf 3211559) (lf 8560118009301034123428)))) (node (node (node (lf 1597603) (lf 11068262641749675245580) (lf 122609976631495) (lf 3473719)) (node (lf 1543675923) (lf 3691405331) (lf 13208400242012120989734) (lf 1245191)) (node (lf 10478164982626875818004) (lf 139100906021037) (lf 1007699) (lf 14362673192)) (node (lf 303139) (lf 9445602263833815416992) (lf 14093884496544902398014) (lf 15436775526))) (node (node (lf 7231862348606289805445) (lf 1433647) (lf 14967070931) (lf 3195211)) (node (lf 117108525670547) (lf 11437260579116744491030) (lf 15906726115) (lf 1736711)) (node (lf 4228128799) (lf 35738356211743) (lf 1684415537855905846) (lf 12214362166)) (node (lf 56628540203047) (lf 1035941177349128326) (lf 3162371) (lf 56628540203047))) (node (node (lf 756683911430455428) (lf 1450033) (lf 1135028616763703500) (lf 3424615)) (node (lf 118209782145171) (lf 106115288719513) (lf 8389500973) (lf 1245251)) (node (lf 1318945) (lf 140200686117023) (lf 16980599019) (lf 126456320278586)) (node (lf 26940786663461) (lf 7315496973) (lf 3211535) (lf 26940786663461))) (node (node (lf 1433745) (lf 106114751783085) (lf 193520355475488) (lf 3252619)) (node (lf 828750302635262088) (lf 103916399648923) (lf 140203773485287) (lf 10469629980)) (node (lf 2617548835) (lf 175926223028272) (lf 141304224768221) (lf 15435874371)) (node (lf 8560118009301034107016) (lf 1958095) (lf 3424553) (lf 8560118009301034107016))))) (node (node (node (node (lf 548869) (lf 10994736874783114616866) (lf 14295916691) (lf 3440941)) (node (lf 1140957193) (lf 106114751733905) (lf 15772475619) (lf 3391869)) (node (lf 10404368998033204142098) (lf 138001260044443) (lf 1144045712696787118) (lf 138548935098396)) (node (lf 15235063971) (lf 106115691421873) (lf 1153060609606910172) (lf 17047249022))) (node (node (lf 1409392645) (lf 97318390292621) (lf 122060220711062) (lf 3277119)) (node (lf 10134659219) (lf 12282388627) (lf 1071984270166999206) (lf 11275395112)) (node (lf 121506572230805) (lf 139100905906333) (lf 13651140118577370775602) (lf 102266124582956)) (node (lf 368677) (lf 1630403) (lf 141304358887615) (lf 17047404670))) (node (node (lf 1122439) (lf 7449600047) (lf 6241869853) (lf 3342687)) (node (lf 702645114753925252) (lf 105015777091735) (lf 893035) (lf 15436144742)) (node (lf 6375858207) (lf 69823216705591) (lf 1900728) (lf 14362787894)) (node (lf 127004935774371) (lf 12175328519692063703106) (lf 3293443) (lf 127004935774371))) (node (node (lf 9887797112474236461060) (lf 35737416605737) (lf 8523604059) (lf 3309935)) (node (lf 84122774184073) (lf 106115288604825) (lf 138554371817676) (lf 1753240)) (node (lf 4362346513) (lf 140200551866527) (lf 17114816699) (lf 12885549120)) (node (lf 128104447402149) (lf 15906480325) (lf 3490065) (lf 128104447402149)))) (node (node (node (lf 1204357) (lf 129205167038635) (lf 121510330785989) (lf 3391797)) (node (lf 10805715085) (lf 1466419) (lf 195720318304292) (lf 3506557)) (node (lf 120409073885339) (lf 9224227824150619963546) (lf 202317522370608) (lf 102265856147496)) (node (lf 12013887651) (lf 141300197744801) (lf 1153060608667254972) (lf 1753295))) (node (node (lf 10000343173) (lf 130303739076749) (lf 6376087579) (lf 3440961)) (node (lf 7748434236364146507923) (lf 20669939748) (lf 15638249640) (lf 12214919222)) (node (lf 8117288054694580748428) (lf 1135012671898615964) (lf 1859795) (lf 14228488236)) (node (lf 94569275629730) (lf 630853) (lf 1153061709118423230) (lf 94569275629730))) (node (node (lf 1122313) (lf 11745452199) (lf 139103053766869) (lf 3375461)) (node (lf 1252017190627065862) (lf 105015642742935) (lf 1024109) (lf 17046757502)) (node (lf 14966595743) (lf 106115691405495) (lf 8389615723) (lf 105565599039546)) (node (lf 127005875298467) (lf 1794243) (lf 3449251) (lf 127005875298467))) (node (node (lf 95118293082253) (lf 4362477613) (lf 140202699612319) (lf 3441009)) (node (lf 88520954912905) (lf 864792845495894168) (lf 1957999) (lf 92369446043676)) (node (lf 88521223381137) (lf 9371810785588751548590) (lf 2072701) (lf 126456722931776)) (node (lf 128104447385737) (lf 8707854109071898083468) (lf 3195163) (lf 128104447385737)))) (node (node (node (lf 1335431) (lf 1053937981860438178) (lf 117112082825364) (lf 3359031)) (node (lf 14027071633) (lf 417811) (lf 13208400242012121219142) (lf 3408255)) (node (lf 981886983952621714) (lf 106115557187741) (lf 974947) (lf 11274936360)) (node (lf 24741763391523) (lf 9445602264933595545760) (lf 69826438225983) (lf 17046683727))) (node (node (lf 11074183301) (lf 8707709976289488486540) (lf 14832853203) (lf 3547567)) (node (lf 1243008891726479364) (lf 20669825044) (lf 8255299691) (lf 12886007872)) (node (lf 8117414157133615890572) (lf 35738356244511) (lf 8523800679) (lf 139649520484396)) (node (lf 30239321546787) (lf 112163408068740) (lf 17249067201) (lf 30239321546787))) (node (node (lf 92919001325701) (lf 16040452263) (lf 121510330736797) (lf 3539301)) (node (lf 100615985504407) (lf 855785096552431766) (lf 8389500973) (lf 12215058486)) (node (lf 12819095703) (lf 106115691372719) (lf 8523833435) (lf 13893058618)) (node (lf 8486322024707362447494) (lf 1679437) (lf 3178765) (lf 8486322024707362447494))) (node (node (lf 112711552966797) (lf 3288670225) (lf 1144036915530023070) (lf 3359091)) (node (lf 828750302635278484) (lf 11585104749883086422042) (lf 7449927727) (lf 105563585773596)) (node (lf 864779649745649808) (lf 1581121) (lf 1711436586065690716) (lf 1736899)) (node (lf 8560081976655523119240) (lf 1712335) (lf 3227943) (lf 8560081976655523119240)))) (node (node (node (lf 873787397950718084) (lf 11068532859376786292772) (lf 122609976533143) (lf 3522871)) (node (lf 1812111379) (lf 3959840803) (lf 131407277777123) (lf 1245319)) (node (lf 10478164982626875768844) (lf 139100906021021) (lf 1007667) (lf 126455112319016)) (node (lf 3020234789) (lf 565315) (lf 14093884496544365527102) (lf 16913170556))) (node (node (lf 73735) (lf 7449485359) (lf 14967070875) (lf 3244363)) (node (lf 86321931657349) (lf 11437512784544503578662) (lf 15906726059) (lf 1736839)) (node (lf 2080595991) (lf 69823350956087) (lf 17248886969) (lf 13087719478)) (node (lf 88859811084653856798556166) (lf 4765294601) (lf 3187075) (lf 88859811084653856798556166))) (node (node (lf 756688309476966532) (lf 35737416622125) (lf 1135028616763703452) (lf 3457383)) (node (lf 118209782210711) (lf 12953526455) (lf 7315497005) (lf 1597592)) (node (lf 35736342749213) (lf 105015911309487) (lf 16980599003) (lf 138550948364346)) (node (lf 1333091880732508196) (lf 14027432133) (lf 3244303) (lf 1333091880732508196))) (node (node (lf 1302663) (lf 106114751783081) (lf 1859683) (lf 3449251)) (node (lf 32437673631771) (lf 105015911276699) (lf 140203773485231) (lf 13892812828)) (node (lf 2885984291) (lf 175926223028256) (lf 141304224768189) (lf 15436636262)) (node (lf 1400875) (lf 14027440332) (lf 3457321) (lf 1400875))))) (node (node (node (node (lf 548899) (lf 10994736881380318601250) (lf 14698602707) (lf 3457325)) (node (lf 2214731785) (lf 864788446912544936) (lf 15504007331) (lf 3416479)) (node (lf 102815008792731) (lf 7010609527555859234970) (lf 1144045712428351662) (lf 139648446742556)) (node (lf 11476983971) (lf 141300197744829) (lf 1153060609606910140) (lf 1736783))) (node (node (lf 2483200005) (lf 103915460059301) (lf 1794139) (lf 3350935)) (node (lf 12013707411) (lf 12550824099) (lf 1044962122311188646) (lf 11543085063)) (node (lf 121508719763613) (lf 864795044787617948) (lf 2056419) (lf 105564659515436)) (node (lf 303109) (lf 1728707) (lf 141304358756543) (lf 138553901154406))) (node (node (lf 1237127) (lf 11879702695) (lf 68725718605853) (lf 3490145)) (node (lf 954846693886673028) (lf 105015642841255) (lf 8389501035) (lf 16912449543)) (node (lf 10805829787) (lf 69823216705583) (lf 17181769912) (lf 126456051843126)) (node (lf 100617059377319) (lf 1679555) (lf 3326211) (lf 100617059377319))) (node (node (lf 9887797121270329483268) (lf 26941055115281) (lf 8523603999) (lf 3342703)) (node (lf 101715094462613) (lf 12953526441) (lf 138554371817644) (lf 15436284006)) (node (lf 88521357631641) (lf 140200551833775) (lf 16846250171) (lf 13893107776)) (node (lf 97318121824393) (lf 13758931085) (lf 3358995) (lf 97318121824393)))) (node (node (node (lf 1335429) (lf 102816082649251) (lf 121510330671253) (lf 3424565)) (node (lf 10805715081) (lf 450611) (lf 195719646969892) (lf 3539325)) (node (lf 102815008776339) (lf 9224218816401005428890) (lf 24696963120) (lf 105564391079976)) (node (lf 15235113123) (lf 141300197728433) (lf 2089087) (lf 15435874383))) (node (node (lf 11074084997) (lf 6936768500368374268044) (lf 6107586587) (lf 3473729)) (node (lf 1220629) (lf 20669939732) (lf 1925227) (lf 12482723847)) (node (lf 8117414157133615939732) (lf 1564735) (lf 1859763) (lf 14362705964)) (node (lf 92370051022980) (lf 565253) (lf 1148555359906676926) (lf 92370051022980))) (node (node (lf 2751602697) (lf 12819226795) (lf 121510733455517) (lf 3391845)) (node (lf 87421443301523) (lf 855785096552530086) (lf 893005) (lf 10470227996)) (node (lf 10671579287) (lf 106115691405487) (lf 8389615707) (lf 12482797626)) (node (lf 127005875364007) (lf 1925315) (lf 3482023) (lf 127005875364007))) (node (node (lf 112711552868493) (lf 3288702993) (lf 140202699579551) (lf 3457393)) (node (lf 101715094446217) (lf 1531963) (lf 7449960551) (lf 94568469331996)) (node (lf 106113677893785) (lf 9371810785588751548574) (lf 1711436586065690716) (lf 138551351017536)) (node (lf 128104984289417) (lf 647239) (lf 3326235) (lf 128104984289417)))) (node (node (node (lf 1335443) (lf 1053944579064422562) (lf 990909030104334484) (lf 3408183)) (node (lf 7674638256168252833928) (lf 3959873587) (lf 13208400242012121219110) (lf 3441023)) (node (lf 1286173) (lf 139101174472891) (lf 974899) (lf 13892911144)) (node (lf 2751766563) (lf 9445602264933595480224) (lf 14093884496544902529118) (lf 17047347326))) (node (node (lf 13221666949) (lf 8707709974640019669132) (lf 16846135515) (lf 3408201)) (node (lf 86321931657363) (lf 1499191) (lf 7449960491) (lf 1597575)) (node (lf 1302559) (lf 69823350956091) (lf 8523800631) (lf 102266795671606)) (node (lf 30239724216359) (lf 1630279) (lf 17249050817) (lf 30239724216359))) (node (node (lf 92919001391241) (lf 16040583343) (lf 139103053717661) (lf 3359079)) (node (lf 118208171548823) (lf 855784546461073558) (lf 7315497005) (lf 12483493946)) (node (lf 14966579351) (lf 106115691372703) (lf 8523833403) (lf 14228602938)) (node (lf 8486322024707295297670) (lf 5167947789) (lf 3195149) (lf 8486322024707295297670))) (node (node (lf 9961593105864873607174) (lf 4362477585) (lf 1144036915261587614) (lf 3424627)) (node (lf 828746454143238280) (lf 105016045559987) (lf 8523735087) (lf 10469531676)) (node (lf 864779649745617040) (lf 35738356162593) (lf 208915598770268) (lf 1753155)) (node (lf 8560118005452542083208) (lf 1695943) (lf 3309863) (lf 8560118005452542083208)))) (node (node (node (lf 872488965) (lf 11068532859376786243596) (lf 122060220809414) (lf 3359035)) (node (lf 5570207763) (lf 3959840787) (lf 131407277777095) (lf 10469212167)) (node (lf 88521223397525) (lf 106115557073053) (lf 811091) (lf 138549740404776)) (node (lf 3020234789) (lf 680003) (lf 14093884494345342271550) (lf 17047388286))) (node (node (lf 188423) (lf 7449468971) (lf 9224371956933029675162) (lf 3342667)) (node (lf 117108525703317) (lf 11437512784544503578646) (lf 16040943787) (lf 1753095)) (node (lf 4228112411) (lf 69823350956079) (lf 2097384) (lf 12214460470)) (node (lf 88859811120685952352403462) (lf 565257) (lf 3195139) (lf 88859811120685952352403462))) (node (node (lf 24740957921293) (lf 35737416622121) (lf 1135028616763637916) (lf 3539303)) (node (lf 6715326495144419672198) (lf 101717107875993) (lf 68726792233005) (lf 1245263)) (node (lf 4362346527) (lf 105015911309471) (lf 16980598971) (lf 139650460008506)) (node (lf 1333088032240467976) (lf 14832771277) (lf 3260687) (lf 1333088032240467976))) (node (node (lf 1433735) (lf 106114751766697) (lf 843875) (lf 3187075)) (node (lf 32437539397651) (lf 105015911211163) (lf 140203773452463) (lf 14228357148)) (node (lf 11208532131) (lf 1441187619047604256) (lf 141304224653533) (lf 16912449603)) (node (lf 32438747504683) (lf 1728595) (lf 3522857) (lf 32438747504683))))) (node (node (node (node (lf 9518817198302440767492) (lf 102816082665643) (lf 14430134419) (lf 3522861)) (node (lf 10035244966473436856328) (lf 864788446912512144) (lf 15772442787) (lf 3441021)) (node (lf 120407194837147) (lf 9224227824150620029098) (lf 24696963180) (lf 94569274638376)) (node (lf 12013854883) (lf 106115691389089) (lf 1153060609606779068) (lf 1736911))) (node (node (lf 4630683653) (lf 130303739125925) (lf 6241869907) (lf 3375425)) (node (lf 10403111059) (lf 12550824083) (lf 1071983720075411622) (lf 11543830572)) (node (lf 121508719730829) (lf 1135012671898730652) (lf 2056403) (lf 13087637548)) (node (lf 95119098552483) (lf 1859779) (lf 1153061709118554334) (lf 139653412798566))) (node (node (lf 1368199) (lf 12819243183) (lf 8389369933) (lf 3514795)) (node (lf 1237015) (lf 105015642841239) (lf 7315742765) (lf 16912539772)) (node (lf 10805829783) (lf 69823216705567) (lf 2056315) (lf 138550679928886)) (node (lf 127005875314855) (lf 1794253) (lf 3350935) (lf 127005875314855))) (node (node (lf 86321394720901) (lf 3288703017) (lf 12913288357382577569822) (lf 3375473)) (node (lf 88520954929289) (lf 12953526425) (lf 130307833036972) (lf 16912679036)) (node (lf 106113677910173) (lf 140200551833759) (lf 16846119099) (lf 14228652096)) (node (lf 128104984289447) (lf 15906611405) (lf 3178773) (lf 128104984289447)))) (node (node (node (lf 1597573) (lf 129205167055019) (lf 120960574963908) (lf 3473717)) (node (lf 11879456905) (lf 483379) (lf 195720318058532) (lf 3359103)) (node (lf 120409073868947) (lf 9224227823600260169882) (lf 24696946736) (lf 11274838056)) (node (lf 8338730055520019054755) (lf 7121298999747529801888) (lf 69827243663455) (lf 16912449615))) (node (node (lf 13221568645) (lf 8707709976289488486564) (lf 104576584825608357357961242) (lf 3506497)) (node (lf 1946329107) (lf 169328146415636) (lf 7315742763) (lf 12483354682)) (node (lf 8117414157133615939724) (lf 35738356244535) (lf 1728691) (lf 126455380754476)) (node (lf 94569275629700) (lf 117111747289221) (lf 17249067261) (lf 94569275629700))) (node (node (lf 84122371432581) (lf 16040452267) (lf 139103053766813) (lf 3424613)) (node (lf 100615582834835) (lf 855785096552530070) (lf 892973) (lf 11275534376)) (node (lf 12819095707) (lf 106115691405471) (lf 8389615675) (lf 13087752250)) (node (lf 6715398561535624495238) (lf 1925339) (lf 3547567) (lf 6715398561535624495238))) (node (node (lf 95118293049477) (lf 35737416572945) (lf 1144036915530088654) (lf 3482023)) (node (lf 6789122479188201341064) (lf 11585104751532957909034) (lf 8523735147) (lf 100066027552796)) (node (lf 106113677893777) (lf 9371810785588751483038) (lf 208915598884972) (lf 139650862661696)) (node (lf 6789194545579406164104) (lf 778319) (lf 3522845) (lf 6789194545579406164104)))) (node (node (node (lf 1597587) (lf 1417261) (lf 120960574849172) (lf 3424567)) (node (lf 1204243) (lf 3691405347) (lf 13208400238163494748198) (lf 3539327)) (node (lf 51129237069845) (lf 103916399599773) (lf 1007715) (lf 14228455464)) (node (lf 2751766563) (lf 9445602264933327044768) (lf 14093884496544902529086) (lf 1753300))) (node (node (lf 13221798021) (lf 8707709976289488437388) (lf 14832853147) (lf 3162443)) (node (lf 117108257235091) (lf 65425170161703) (lf 16040960235) (lf 1695879)) (node (lf 2214846491) (lf 35738356211759) (lf 7986798647) (lf 105565330604086)) (node (lf 56628540153895) (lf 963883583311200390) (lf 141304291885248) (lf 56628540153895))) (node (node (lf 684626317392527492) (lf 8781505959783715651750) (lf 139103053652125) (lf 3408231)) (node (lf 118209782161559) (lf 106115288719529) (lf 8389501005) (lf 12886147136)) (node (lf 14966841503) (lf 140200686117039) (lf 17114833147) (lf 14362820666)) (node (lf 1384489) (lf 7315628109) (lf 3162383) (lf 1384489))) (node (node (lf 1302673) (lf 97318524526761) (lf 6376103969) (lf 3228023)) (node (lf 828750302635278472) (lf 105016045559979) (lf 110621361574202983892762670) (lf 13087506460)) (node (lf 1335331) (lf 1441187619047604256) (lf 141304224768237) (lf 1753283)) (node (lf 8560118009301034123400) (lf 1827023) (lf 3408169) (lf 8560118009301034123400)))) (node (node (node (lf 1409359877) (lf 97318390292645) (lf 122060220809366) (lf 3391803)) (node (lf 1812127763) (lf 12550856883) (lf 128108608413863) (lf 10470088732)) (node (lf 88521223397517) (lf 139101174472877) (lf 811059) (lf 139649252048936)) (node (lf 2751766533) (lf 811075) (lf 141304358985951) (lf 15436791910))) (node (node (lf 319495) (lf 4228243495) (lf 1810525) (lf 3359067)) (node (lf 117108257235077) (lf 11437512780695877238806) (lf 9224444023324234498218) (lf 1753223)) (node (lf 6375596059) (lf 69823350956063) (lf 17181769912) (lf 13893025846)) (node (lf 96218610196643) (lf 180324605132808) (lf 3227907) (lf 96218610196643))) (node (node (lf 24740957888517) (lf 3288719401) (lf 1135028616360984732) (lf 3211631)) (node (lf 7895918115861830975622) (lf 12416639145) (lf 139104127639725) (lf 1695896)) (node (lf 35736342732817) (lf 140200551866551) (lf 17114816747) (lf 12885450816)) (node (lf 1333091880732491784) (lf 15906513101) (lf 3293455) (lf 1333091880732491784))) (node (node (lf 1433759) (lf 97318390276241) (lf 876643) (lf 3219847)) (node (lf 50031738724379) (lf 138001528610971) (lf 1144045712696983758) (lf 14362574876)) (node (lf 11476967587) (lf 175926222913568) (lf 141304224653501) (lf 16913031292)) (node (lf 32438613270563) (lf 14430150867) (lf 3195179) (lf 32438613270563))))))
set_option maxRecDepth 524288 in
private def p2296094 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x824183436d8aca0c1a1b5c36d00fe0daa47ac2fd045923ce230841c81b7036c1674435886a10c42d548f187ce0fa411948ef835207ba476c0d7084523ae14f856504160c1a474c1a10d9d239e2b284b70b51061e0c481870a612396088830891c713e42d448e189d61432185c5490ae10c1618585290609237e1f3845891bb0a3444448db886a10dc18448d980d604a246bc0d1083d20e616782cd01a620e246ac1c5059918362a4860c91a705b422d434f86260d3a219c43308621072468c35506a60202467c28d0fb9205e141881686cf0d941b38080919b02b4156445f80aa025222dc45f078e116a437c0c7083d1836306886f0ae1232e0638461083d084e25e82129193069c104822c918f08240c748c58a921662461c06b02d604ca460c4850a61207616b881c917f1084211840508e51fae3ce87eb0f4522f63d385370e9122ee13e83909173153c31ec4490ae10f0e31e83c2916f0ffc20948b58b6e1502451c1a103bd220e23e88831146122a326c6850c9922ce14682be91631154208481985a20b3c1288818913f146c28f85730b92122a2fdc28d05550abe0d0828d055d17be2f785fa908315bc413c7f30a1d037e0e080de869f0d3c08283048ca30a0413c80808c1715bc2e484888ba315b42e4c8270ca115ee265856e8aef155c3ce87830f2a21042ae875d051e02b41bb857b0aee16d43b786e90f4602f43828161055a182430585d10b921874314837f06f6227c19780d70e9117662ec8074915f22ac24543778aae0ddc37446138c261744313837a86ef155c1bb88970edd1ee623e849286ef15742ab875d0f7222b438f81a110f6182c2a082e10b921d24314827106ed22b6174854091571efc15847b98a82155c37487b90e0a0584173876e8f73155c3c187950f3a15643dc8527017a1042454c62b0c2e2222453c073046917362e685fa8f87071c16645f983be1f0c2fc48a581b20b4231dc63b0785228e40885f69143035c210489f8a8e0964138826b0e3e1ccc44f82ef06f607ec0b0823300e61c1244fc529065a0cbc3a482df059d223e053888e913b0ba42a1489b84e20dfa44cc0d7059d225e1738540912b05841bf4893863e16d42c540e781ce07ba448c1c10599085612581850429223e0a681128b97183430785cb0b9a1a1c32885730a2e122a446c319041608d2445c0d705a1222629b81b70575221e2a7832f0ade1f3c1bc4683807a00fc15f464d8c9a1a0c442c48b0a2e15ba441c1b703b51a3e28d85150d1d19863e383788c470c1c1828567029a04420eec1b703b9179e2258882835f0a7c1a58308835706ac00681ae8bbb05c414182e3072d0d2603a83490bba198431145b981220202059c007016616e433e85e69107100420a488181a6020243fc15906f521f619d83788fbf1f7c30e46378122092404045bb8b7618dc1e1487b851e0aaa43cc47d091521de13a850e90eb15242b74873851e0ac4438c7d50add21be33d868690db12dc2818255049e0c1a2cec151087611ca2cdc59d0a22166a435c55505dd21a628a851b0b31219e28b851b10cb1234431c7bf0555218629a83430579217e28d857090b32164040810506ba0c2242cc20710b1217627885068ff716c43fd480b8212202a31cc6390785216e14a832f05e121661ad830690af16bc2c3485586c20d8c040485384120c32428c0bd109f1154426c3ff0821212e2ae85630f51207e1a6881e909309dc04048478636161a422c35f059d086610c821d095e0812421c52b082121062ac855b07a120fe22a83210b0d20f61ab8359010120162da853e8cab201432a483b86960b3a41cc1c5010120de2d7853c906b1234419c6510b9a183c159483186fe203415947f78c1617243fb482f87c60f842c1482d8aae160a1bbc32f06ed20ae2a484d989b215ba414c54f0ae1209e337868883e7069c13b81bf03e520960e082a105a1208e2da854090430abc3df848c903f0d3c040481d838a0d4c169481b848e20660a480808bdf173430745cf8b9e17ba302c66f0c09205e13d8080902b143c24788138cd22046342864c901f100420845eb8bd219fc2f5480d8f6218a22ffc67f0bfd1dce3b9801a9017100c055464f8cf6193a3a7c74f0d5e006a347c68f06f120262438530900f054408848058d22199a401c0750786176433f863890030f3c22e40df859a0b440a980de8fff0ea420947fd88aa161a3fdc5570b091fe63e7837e8c8b191c32247f78c520dfa3fac3ff08411fce3e686688fc71fc4333468f8b2e1f8c34746598cf6196230dc5cf0c351fc6348868e8fdf196433d86948fdb157429847eb87fe107a3f4c4550b111f9e34a86178cf6185a3f2c4010a611f8e34886268c23173c30847e187fe10723efc6910d0119ce05b84030821178633985228b8f01d42e385e08fbb066c15547db83460aaa3ecc18503a91f5e0d082aa8fab1ed434347d3851e0ab20bfc237046605fc10a47d186f61f3e31487cd8d0a1a0a3e5c2e10a811f2634886548f8f189c3e2c6910c251f0e33d862a8b83001c03a85bd0cfe17622dfc0070b8216fa3e0c48b0f7f183c3dec66f0ca11eee14682ac8c63173c31847b9889611441e847b7800e0f0c2df86790c751ed62e5860c8f67153c2b747b18d0a182a3d7c31705fa08ca1e6c3cd00351eb60db84950a3e0aea3d5c26b06f1) (ReplayFast.packedGroup 6 0x22a443e4989930e242426f8906930f16142c58559120f1d4c2258906930b155c29849838b5e16a24c0c5af0a8117e62fc837e92ff14bc208490788a2241a4bec5230d0d25ee4bc87c70d3525e619c815d06f525de0ac80f892eb143c2ef862c91ef0a9447b483b854e042418445d585b6150209ec28d06760af208dc29f1075046624884aa80cb046408d813d00ca17542ec495d8bb61862440c035076502a605480e08d671acc1f087d8839b0b6446882cd059e073444044c7898e25724b9c0d70fe925c615082a307410a5e14b82990b791fe63fc85748b2b16543f1850692df13ec2d4496d90ea25ae3f9850892d3132c2ba49678f7a1a242b749658ade258e3f985068bdb132c0d0856f0faa0aaa257c7d51051094e25284a104a6073a081c2f1013e0bbc17884af020617b41e149618fc61432258c4b10bc1257e2d9853e92bb11fc4964137866604dc1bd495b848208ec0ed4137826e0bc24acc47f0911255e34e86f51005097612e833d06f125562ff85d88d0704ec17844818d061aa20cbc481032d064e0c981b303b5197e32f84f68f231e4400c800f002e006a4a9c33512311a163c3868492170c8c36646df8ab6156436f800f121519f633e872492a3099c1388724832f065c245490b8dbe15642ad890a929f05841bd494d866a24324a0c3f10a190e9e1d283a70a610e761ce839f0bc11c562aa84651281189638a800f0032005c312494b866a249a4a4c61103460ac248ec31f1239251e2ef850c928b177c307494389e214cc2ca44c3898611fc2454941868e166249fc07f00ee0a1a49ec7e30a1124ee40682aa8d0b003c3424939865a13ac2d449378c521ec449ac1a110f524ce07e82f28b77087410d8063040216ec2e9491d87320e4c1aa86508ecb1d9448e4905801e2412498c5db0c1d24be19e833f0b8524b60ce848a8e7f1cfc00c800f002e196a495c8130a1124a6239841c924f1554491492584ce133c40a49238a6613c42cb492188fa125a483c00f120d2456231846510050996132805d0439240e3c3831f122a240a489c00f1225247e2da85af0edd247600c8017001e191a33ec5870ab6162c27084df0eca245400c867c8fcf14d40da84f505761f9c2cb49098ea6242248dc90d0c521ec43ee491984e20de2484c915121112d625a8917800e180410149158b0e162c2ac855b09c2003a489c0170032187a488c09f0bd7040c2f580ca921f09c41be490d84c60de2485c019002e19b2484c5870b1615642ad84e1120f006400b874e920b006400b86389207161c2c585590ab61384342c0190d0917060fe85c091ff099c28748db84d6143a439c535057521b627c84a0829b1c4c38785c0814f053405380e090b30c5c035822c8fb3149c208478384c21314401477f89f2120c25f477b853e069c0e082d1059a034c1ad808100aa09fc0f7477786960c4416c838f0ca2034c47f477384fa0b8c1c7476184120db400c473b854e236c2298109002e15941844727854e0a941e5471185220a4c2df46f787ce0f8c20a46db820a0d7418246c7853e0d7c35dc563060d0436188827905021ada066c2a70806033408680aa8d6f207c04081050609043e21b8567021e1ad6152830c8d67149c20946a78a5e1052351c1a10dd51a7e14682bc8d370a3415d410f8ace0f2c08782a70619043e08783ca8d231e1c104820b001e1a1600b86768cff1d94105800f0eca0824105867d802e191a33dc31710b119e62a7887280371b1c00d466d8d3619b232dc6ab0cb5191e35986468cef1aec3b946418d7e190231fc6c30c7d18e634f86388c671b2c31946258d46189230fc6a70c3d0f4635b83d0874701241d1467584aa21b2337c0470fb10ede1fa83b687730fd41dc43d18d6a0f4200cc01907a1003e00783d0802f005c1e8401b8efe006a336c6db0035196e39d801a8c8f1d8400d46418eee006a31fc77b003518e637b801a8c671e0c00d46258e22006a30fc72700350f2e1e5801a87470e8c00d43a5874a006a1e2c3c500350e861d0801a874f0e9c00d45c58c4a17122f6c6250bd901d63208074800f190400345398cf214e22f9c6790be5181e33f86388b7b19fc2de45d58cfe17522ebc67d0bad17f631985fc8bcb18cc30345238cf6148a2f1c6850c3d021e32380868bbf19bc33645db8cde196a217c691085d028634880a08a7319dc29c45238cea148a217c63f085d02862f280a0810f178c04340758bbe01d22ebc5d700e9170e2ed8074800f170c00345c58b8a001a436c5a3096e140a41cc2dd1071216614f885887f30fe443648ff853e0b3a446c4df1119218614a8860837b00fc0de41bb807e06ea27bc3f109ed119e1f78466819700f4065463786be23fa1fdc3f90c6d0166021805880af010c02b43f387e60fea070c04501c1037602280dc8fb3092c3ec41d3808e074a0e8c04703a114061fc8500839f011c0e741d5808e0752239c3f708e510261d2840887630e841d843b387420eca27fc3f909fd140e1fc85028a0b0fe4282447187ee11c223ac3f708e911be1fb846e876f0e8c1db43b987460ee202dc04300b5084e12782128b3b0fdc2ce490188fa125247fc5630b5916f62de800680a301440f748fd81da025247dc4eb04ad206e3de848e8c3b1a4430e42d58122206a074c2cd01d20b5247cc51f0915178634885e091ef)) (q (ReplayFast.packedGroup 6 0x17be2f782aa94570dfc0258976945317843254a27828e03823ffc0ad0ffd2896105830c9447137c2c246138c261a6a510c07700aa038407b43eb875a069424642258f2a006400b8632843f01a40058037005a089410f8227061202541f581210221287e0ab843908e528761a5829f059901460d480509207240c3954813899e2864409885c81b7234406d808094370a7c0e2835b059928660d184cf10f122ee18f88ba942f2134440840e81bf005406f42bb934e0aea50ac2d102a60b32509c02f03dd24b6275892c9157133c0d188ab10f12846022804705a5283e0338128941b14442b744938926141a505c453089a003a504c41308220ea421f84890b9215d2503c41308220f841d94a05808a011c1684365838a0d941664a038996259c4f64a0183e200b40fb40df8542037a448c2a1112127fe0b086cc8d5b152426586ac93fb132c4b649fb84d61cb24fcc7310b5e1cca4fbc76b04d61cba4fac4cb115227b24f9c38f04ae10f24f8c7670b6a1e6a4f7c5af0a7d27b6265887893d7132c2a4856d0a6613c434087c9120127a615081cb05a1279e02c80f693cb02f442649e381e600ac07b49e1893e0ee2427c2d30a5e213a482c2a1074506b6005801503590ede02483b68c7b152431e48a58546229237dc7b10f9a0aac28d85728b731bec4824145828a16e24efc55d0ace1e424eec24d04a2063a4ecc01913b1276e390819b0e11276600b800f07a20aa41d349d785c60a0c13d88d10102272606982d2888b18ec22289c8828f03e40a380f4906b104420780ad075220d24eac5f30b85274e0cc81a50e2216f44e8c0af0559273e155851f091926fe0cc85be887b05bc0b38080820f041c21e493d8c2a1f143e6862706f61e0e19c87830882111c4d449078a9613242b747838ae215d42a687829153172443a478389a21e0a3a8c441088e181a3a6c3ff0fc21fd4051815508221abe21884728d5b248c278893c83b30a3431886110c3607641bc45d7817a105a2e5c1a111050df636a85cb0e160ba42eb873506fa1d6c35786ad0e9a1d444df88ad0b661d2c3aa85430952241c3ac83b9138614dc3ab88a90fea1f842ba80c708c21a0434587c50c8a1a7c1ba8478937f0ba42a1875d06fa1d6c254875909961d5c45489be939b12a42a149cb82da02f407949c98a9a15c21ebc44709a215d215dc5710ade0f5c220863a83b30aec0ec82aa88ef14d42a4828d13920aec0ec82ab0c121ed43f8868708ed27262a486150c2e1f3434a84778ae211dc46249c78c521ec44c449c38a1e209c42086710882111c2a586311379172e2eb873506fa1d6c0d089890c1e1ef43aa89c30996172a4e2c537036e07741dd84969387270c1d4843f081e0ffc3ab49c386fa1d6c4e0c4cb091d26ee2a489ba937f15242b687f38fe621724dec37906fe25e419b8163100522a63aa83ff115126ee14685ec9373194c308898890fb09bc0b1837e8d1f0cec43e84f104e21a3a4dbc5b30a8126d613388269367204445fc8f90555175e45f85d70a8126c6265850e904f209c2ba49af89a615d24d6c2df0f8d26ae265848a934f13144d349a984c21e0c40189a78a9615ba4d2c4f509de200a4cec5a304aa0dba4c8c4cb1081263e314881112c3132c4c642cf81ae2284211852f0b4a0b3a483c37d09961d6a454c43f0892104405e86f08f7314cc27887b88e9f068424745d786fa175c1b986d5117e16dc3aa875701ae0ffc20f89950b4a0b3c15182a10e9d213e2d2841e8baf1d2c2d986d5117e1d543ab83ff01ae175c20f899506aa11cc1e384310766103a3a9c4610fc119562a4857a8baf0df417080d70a86263c3ac85b709221d5c16d87530d5e17542d983b90ba50df632a85af0eba22a43a589070e6a0cec29a89910eae1b54174870b04e2175c06380e506fa0584378884f0ea9175e32a89910daa0ba438588a90e9609c44838735051a16bc3ae833b0a6a14ec3ab86af0eaa0ffc3fa841f077211842eb896109d6128c0d882bb0c3217344d140a3884210740aa80a301b9241e4c888bf85c21b522ebc99105d21c2c454874b0906241c4ce88428ba7108c21088bf0a5e055c06d40638bae174c031496192c2166a4cdc5511335268e0d081da93430ffc207499b8aa6200a4cbc0bd01f1264e05682ae932322a43a586550b5e1d742a18757132e264c39a899b0eb213c44c887550caa16bc3ae85350fea1f8406384610b361a5c30d869e9337195445485430e9612a438582710daa1d541ff899d0822266c2bc890700160034154899f890614c24cec0ad017a1bc40d081611061266e209841108a20eca4cac0bf082600bc07a49938caa16bc2a18757132a263c4c986d50eaa127c06b83ff05a2107c15182a102ae0e8c23980bf1333112c20849978eba0cb419d8735131e265635783b913271b544b9875493231abc1dc498f8daa1d5406b8973093e0b4a4c6c1a110f1261e0b084788cab195438588ad0da91f1e254853e86fb0df43e3869e925b11842d34723899e142232ac98711521d2c32a873504e21c8c19186f10fef26240b087f68e471c8c267892c93130a343eb498791521d2c3aa8989130e1304496498b8ab6112c2c3492d8e4609c428786710cd21844408892d0a3e1f72484c9090e4519563e586d48927195424948a98b6a225c36a481b9036183a43ec2710676) (q (ReplayFast.packedGroup 6 0x298c18b8013001a214c104810d038608ac02d82a50d7610242b5801514a604cc05680c50eee072428b85490e3e1d2415787bf10b10726531801300b6003400a8209062e08ac086822d10a610242b58a53026603143bb812f054a1aec0e1834f08e6064411984c1039212142fb83df072a28fc196881f0cea0bfc04a83bf0a620ff43ce8741098611fc146853514510e561ca839911fa207a2fbca630026016c006801504120c5c115810d045a214c204856b14a604cc0628777054a1aec0e1834f08e6064411984c10392121400c8761095a12dc196881f077e0fcc04a43bf8096038c25383b50e2e299434986350bee0efc3f5839b0d721d041d5853504be16622fbc5f703bd299638b898f0e81298e02d816d0dc128fe0068015026628fc1c74a6189820c5c50e876714bf08244b0832d11ee151c2b785ed0d0e147c327885894bb016c18b8013041208ac2048233021a0644265876712c20cb447b85470ade17b4343851f0c9e122a52dc32d149920ce104822b062e08cc009800d10a600643b0877f1065296621f85d094af0cec526440980b6004c0068853081229443cd4a1d85b62872529c8f108b1293e495898c92870f9c097440980b610243cd48f38f921fc43dc8943076a23ca505c7c50fe204f42d1c8cb0b31102618b855d0b120c5c1048013045608cc086855d046a0a941838247061a053c0c1817d00b60034429801508ae006425f85850b460dc429884090dc227f6170888a931f1ec43e682af0ada02b421f813292c32464326862891c3114c099422b80260034429831700e608ac3b041c38386282a453c25909e227f2424c013119209fc4244859846608b42608191091507ce35981f30edd1bee2ae87fc8d6715244918a4f0d25135e38e871f13ea1c6a1fcc76b070f1cdc453896085870abc3a242558e3e1ab438d41f3931e24620bac5491245016e1c38a53054a0824009800d10a60c5c02d80bd0d6614ac2938307061a0cb4115814f02ea07cc119822d098206440be82c304aa21541a888c3087e114c00c88590ed20fe426b82710e39135e2ba868d0c22227c15543f987f20de437d862887f31c743a388830f49095612a84ab0a7a150c17385b685871f2c363834b0b6d07ce0a782d5048e020404780f101f20b0c05341758456082418b80131192139413f88551065016e18b805b07f223da02dc2090026016c08686d7062e08ac10481f3046a060c0c8805b00260b540ba814f048e020413f82ff04b20cb4529800d10a6135c1af83790c521ec4155828d0da5135e196837909ae18b405685df0266114c00c88e1097d07ce00984c100b608240868259065a0e1c0f98768870f0ffc35941f392ea0de20bac209002600344298317025e1ad4229801880b708ac152820900260034429831703e60e1c02d8233045a05f40c184ab10b2006422983e302ea0f7c04a83f9061a047420b43f98a4e1aca0bac81f10aa095417f812f029205d212ac53107f2095252ac3b7094d21662b284b70a62095625383ff076d08ae1048013001a214c18b82a500e601ac00c881f10aa121c35a8565029e19ec1b889dd04aa08ac25f43878412004c0068853062e0a940d388c910b201cc00c84870d6a277452a41f38412004c0068853062e0e1c0d388c910b201cc02b801903e61ad452ac14f01010e1e5298209062e0e1c363834b0b6e14f2527c81113d90e1e006805b0412004c18b854305d60e1c5274a538026003442983170aba11542c48a5189c2137c00c4a4f903e01ac04a823307be0fca492c5650a6120ce1238832914f0a344928888906704341b84123881e048c20946b38d660824009800d10a60c5c5038833081e114c09186b5003120ce1048317054a004c00683b307c60f841f288a70466060c16a812f05fe14c2359c20900260034429831711ee1d842ae86b308a602b405e840f07520f8c45381910dce20cc4e044d78dce0acc41887b502ba058c31586870db21a6436e86e90d9e097426b41c982fa06140e488590d6d29364e38378949716bc2ab8a498b0a0f9c2c34a47868621ca400c3c910011cfe22584510e7d2916058871090a70c5c08585670e4e214a12fc27304be245235dc3510d75290e1a68304925713c44954a418f6a1a1c4154a3f85ce031235ac5650d6928f6229844d0e7d28ee103822c8977042c184436d89760db251cc16f00ce04ca46bc40711ad28de223857489af15244d388750ae2135c2208802946b2854166818f049a0dba2b4c3a7079a0f2c2b44a33833e06542df4a318a5214bc2d3849d083928be434888894170a9424281a7118d03762088a0b140d028e1ff87e101460554503800b01b927160d0847d051a14dc0db82bf0c2a186440885cd0bb627142464931862e0c22492c61b0ca504f629a813c892f11f429b81b7055e24c424b477b86ee112c2c144e9833a2492272c0130ef50a2627283c909d10a161428079051126a613a89a8934b0fc44d247ad8a6e1eb248ac3ef1229255e37c89568ef70b743bd46b786261ada0a6c6a102991d8615287609033281440c40df8026037a028c27f00a126de16f89cc92270b9c4db477f8abe1dfa436c48310d91ca63948912819b02dc06649e1808e27824efc56513bd0ee602483b88f2b0c5c099812d00de042431942258f2a003c11241d1830a0742516c27103b6) (ReplayFast.packedGroup 6 0x14dc3a3493b8e8214dc3cc49398a6e1c22495c4510ec923de47b879e923b1aec38c48fd8c1e1ed42ef862b0a1a24e41bc48f78a6e1d0a478c53d09520ee43cf80a387fe028c21048d18aae0c8c3fe489b8346068438346438b06118421f84788af30ab40568a0888cf190c23345778f6a18ac44d434f8aee15e43ec879c810b0d3c0424027869e009a06ec34f01b9205e1a78816915f0d3c5284409869e102202dc34f00b5229e1a789d691030d3c4ec40db869e036a2e9c34f0ba510f61a7843c839b0d3c0e6487f869e2472007c34f001d005e1a780168e770d3c39d4651869e1942272c34f09c904361a7810c80330d3c00c4777869e1dda439c34f11a10b561a782d486cf0d3c1b34855869e215241ec34f107920e61a7883890330d3c40c467b869e19ea40fc34f103d02061a7808090b31f041554113825204cc21b811290a706844d5484980e608b447880330265048e1ff8122906703041d784168df70c6c37d482f881e00d42084821881e104441788808fd70294152865a8d6f0c6435b460d8c1a0aaa3dfc3ff0a261454426840f015a0ea4410478b8a2614440d0878b099602b42458a5910991e2e28985150342132c45745ef8a2a17bc0ef47878f3e21343cc47618e8e1d0422a86ee8db7145449d837e8d77144428a85ec8d6f15742c446b58f361c0c229844d0f2116e622a844b08a216e2359c7a1109a1e6a356c33506f51a4e14f82d08ceb12a444e463585be150a2fec319046d17de18a8a1d069620140f383908a4b058c13a837e8a1305b43b9450589961524278896489af0cb443f4481899628321fcc06f02610fde16c816d071d0fd652282b2872b27540de438784e2295a1a7c3f507ee1e2c3f087868587033c16842c183360aca143c32f129d09a60b185c684ab06dc15c4247852a291a11fc099057d08ae146833b10e507ce303825b04d217620c7c2630336086a0c1c2df03e105de3df887a82eb0684431898c81d309ac074413989e227ec074872c81db28640d1886281d3133c2848669018b204450c4085942a286c0404027869e102418b820902ea1b1c11580270db60f2427f80ed030609640bb832d11ee151c1828849056a016c15282ed03e60314074843f07ce08d40be82cd05c2063c09c85710d1a1a242fe85df03be076c4a0803b010a08fc1a489f50dc903161048317001a08ac0ba86c70db62124013818300b60f2427f80ed02ee0cb447b8525054a00540c88235050e0f9c048813303a603120f9c71f114e1c6a0e9c2e1028b12ac2a140e98ad6135c12c832d0026074c0748133015a0acc3da86870af503a60a2824501d1074e0068015018a063c0ac8132831f063c0e941c9925621e20c7c37f0c521f342bd4183862e0824115802702ea1b6c1e486c709fe03b442484090ad6016c116819109ae1d9c104822d032208cc2608a5e82ef0c5c115820902ea1b6c42486c7004e0f2420484ff01da15ac18b818f09ae060c260823304b205dc3b586ad0edd063e18b8191045a068412341838ad6135c4b0818281db0d2c076418383e61daa0bac0270792102402d83170026082411582a50306043435d88c9045a23c40c884ff01da0cb440f816f026602b40ba8717055e18243e288dd0f3103b610483170456004c086822d02fa009c11983df11e2016c006801513e6095c35b843d012a04cc07680c48307009c20483170026082411581c904aa0b0416a8183034e212411a81051285060e0098255062e08ac204802703920b0416a87090e1a0c5c1608259065a08240c78183046a0f9c09980ad06f220343dd42c1841223241168183031d09560e484090ad60c5c104822b11ee0c142b1810510921c34384871f0676091c116819109ad091e12c8254839306840e44229836e0a3451641d38ed61dbc2658a4e8393102402d84cb090105de2658960804f102418b8013001a214c104822b00321d842438565065a009c11984bf04b2043412384eb02ee072428286c707f2246431685df099614220e4c02704120c5c009800d10a6006435a8105045220ca0bbc209062e004c006885300321ad4082822b1092121c3b081d30811009e18b822b0412004c006885300321ad408288490ec20cb420482a50582009c386810d0d760724116871f0e360644359402783420b0418b8013001a214c3b0832d08120824013834f0ed607cc3638386804f004c006885309820c5c11582090ec20cb4204805b054a05dc08686bb03920d2c013881e82eb1d143598748804f05bc01388790f31009e32986110c9605d43a287a70586152401341758fe21f1446e81750e910b06009800d10a6006418b822b04121ad408288490ec2121c20482c103a70d3c0c7c71b031e06444f686530c22280c28d82aa831f0cb410482a5045a063c4ee825903a61b1c12a42c18812004c006885309820c5c3b0832d0342258215cc2c10a2a0ae2143c22d031e0914143434f869e068402d840904520d3c1ca84c109030efc4c48740877f183c3da87bd0d0e22121cac22b04120c5c52e8234869f070c02d8716845308241a782a5090a072c0c7822900b6070c52e8716869f08ac02d840903860c5c10482a5090a072c0c781910466298438b4027851a02b4099843f045a064411984c1022a15b44c786870c2a193c4e088590736009c2898481057a0bfe04c80b28393)))) (q (q (ReplayFast.packedGroup 6 0x2ec33b46db8336098c12e837906fe0cfc0b185c30e22290415546bb853e033c4054683833621ec406894c82071a0c08141458ab2267a06cc0d9028a229231ac1090155171622885608af3138411b4561801e00642e2454592a2143a1cac03f0729144e05d804f02d603c226ac2dd038e0b4a240c1c7114d119e2b08a448703157c471406189aa018410e41f7838e229c0fb42eb82e205a40404117822e120444b82eb0baa1512175c8970a820b9416d86cf0da60bac23386e685d71b8c17588370dc20b9436782db0da623a428980a3093a213c1c087fb09821f044c44515899614464b3848a85d70bac2a04481822e16cc1758481148e293c52888bc8903045c28a85b305d616d42a184a90af2120431a84810a2214d44c746358b66035c2e989e113fa0b4c482838b13c5120637484810d9d1746209802f140d144628889e50e12132c2e888528bdf035c08d45798f521b9c29a874713b21e6a28ac5b30b6a1e8452e89b70f461c64240c853099622a2175c2e705b627fa0bac15706d104c6197837c822f05d4098811705d61514174854111ee144c28a85af1286132c240868d0c2215e449d45458da614dc37242eb822e12a40ba813105d617bc17485448bdf0bac24888f10dc1171600b866c85d70bac25485af113a1e2a255c0f301f2035402a808089370cdc130837885d712a444e86e282f705ac040411782ea04c408b893902f61aec4a1417b895620da08bc13102ea045c17586350e1a1cdc0bd876d08cf26e4429417b8a26126c0d0898910ca183c1d487bd0ece122c1ff87bf08a2104c26089dd0eca02fc05b84830efe0f340c58984822f04c40ba81170c6a144c28a817b0e3a132c240868d0d0e184432782ad091202b41d488b70e2d0fae2ef8a6282f704c4248858d034205ea15bc20b0efd05ee1388515055617bc36d860f0f6a00ec026815d0b9a177c31581db0a1a25041bc895b056e258208bc6350936230c38486a10e1e155c2d7858d0a26144428a891d06fa0cbc47e898306461bac0b0894f0c4e18a4317861d0f62204432282f105de0ab415583eb013603fc07d811702f6171423384789307155c2d78a4b0b0a137c44048fd8a2a226c38382ab04d623f248ec5570b5e247444d8319149626ac2c2449b906e155c2d78469080a28c42d3849b130924762ab85130a2a0aac30788fd0f7a09ac24587070982242e18c8584919b1bac4ea87068c6b1c6431a8769118706842ab85af0a2a29b231ac6bb0f410bae1758634909f155c4c14635930229822ebc4550bad14e62b18317118505d6098817505be150429c884f0c6a0b3a427c5af0a721e2e28985150dce1204265868d0dc218442bcc3ff0af114e6371853911591d865028367107114e62d787a10dc60b7c28985110a2a1204265868d0d0e184432785430912122c1d4819113221e5c12c88cd082614bc2018a0506ca14e416681ef00aa0d9a29cc1c103d20e940a380f90072022c0404175826214e43b08175109e1b5a0bac76102ea213c3c542cf85c20b3c2a0478b8d9e1b9c3c586e0909f0b842a083b9059d05d628a85af0aae29bc36786e511d205d4260858504e2133c52f890b0da11d8648e86e305c216bc29f4539932e14e436b82e113b21d9a29cc997026214e43b08a6105c2150406b82e1059e127c42789fc8ec316bc3e587608a730ad4098858d092214e441b8a650a22145436e86d90dce23a415587d50575265e09889970e1a29c435d876c94e31b5c537c5af0f95265e5378a6105c2265a537c1310b5e29bc38c48658a2614544324a6f8aae14540d08a6d855609c447e4a6b817629a602780f894cf05ac07c4a6585c2150a4b5c96b0add298e138850c94c31b3c35d86e68ec31b3c2ab851504e223f447482aa826304c445e89ff0cea1d8453048bd917a14cc29a874494c31dbc29a87368ec329744ff87610e3e068413886bb14be1ea438288510f391d8629a87090a6a29740d086bb04e2297c3a087610f7d297e0b086da93cb10fc224874113ca1bba52ec7a30a6a1d0a4ffc6e90a6a1b4a098c9ff0261294e02989e301ea0b5401981ee93ff0b7c4ff8a5314b3035c2e986358c6a295e25483b894a726dc52349ff936e293a4ecc0d714a6150a2c8c6311231051624f85d2826304c42a082e10b2104c62db89ff028a15ac4ff859114ae035c2a185d3093e27f416986930a5e24141be841f132a16740ab836f08e601e421889e302e627c44c68515017603cc07a815900521ab4098862906461ec44ec4a5793fe16444cbc7970e321da413881a10db617bc0ac81610096265c37f45918a2a1b3c37486d711d209c4155860f0f6a177c315850d0b222462529c3ff12e6265424f890513f9230e461867a94a3035c1dc85d2949f1e8c299879e948f1ba429986e493ff16dc17086d70dc20b8436782710dc623a43df86db08aa27fa522c4690b55280627c8483094d129629681c7094a28044824a3f83f608b235ac5b90d6928b618d8308920b0a8c4824a29801e005c00c864093f7005c00c800f0c7d214e28988529067114c4194845853e21124f9c3bf055524e649c871a93bb01140248420923b24743d049d991360aaa3fec3770ff9275e2c384df089e1a1229fc4ab0a7d275622789ab89be18924c7c6bb0e3d26363ce85af0f35258629c85c282fb05f40e749438f4a) (ReplayFast.packedGroup 6 0x1ec415c813d045606cc0ca828d05561eec0cf82fe832b1df42a4839c829f1e84048c37908ee0dea03dc5db017a04540268047109a10fc03d832d06760cd419f833d010a1d1c51e85490ae2159434686310c22024418b820b060e0a2c3eb40918e7a1ce4354872113b61f740118091056501ee2ed80bd109a113422983ff009a011c0a7819500f60df42aa84ef0c4e254a03dc0bd07fe104c4ee807b062e016c1d0806f001e00dc266820b046a08b425c8259127e14c423986610d75065614681950c4e18a427787b10a921f743984195921a0de41bd84770e61053e21f874706161644346404d808e013438485db0e3221442dc86ea809b01342ed80470d1e053c1be8555067606520a7c6970676053c37f4111860e044418646978aba175c22a831b0752162426086970cb7175c2ae831b08aa16241f1807d0802196c26f83d08d2f09c444d88148d1f013402387428cb701f43ec805b10de10041d284e109be003a12ac5550b4621820e9c7c503a6232c12a44ef8676282a026c0470bb60134146833b12361a3c2dc84ef0d2d16e619d83ff02c20dec31386290f8a1ec409e87bb018e02b420f884d082610c42398077029603c4017805889df21441ff86ed0e02021c27780b7017e18e2277c3ff010e213420988f70b720a9c31c83d9806200dc4464087890a1eb2026c8510dde058439e87390d520ffc12e8653009a02140d080870e8a09c41bf88310c5202b43d8884d05561cfc1458144810f06842ae847d091a20d41d4873f082602dc05f87eb1012196a026c6a90e7a2144377873904ba19c40b0837b0c5218bc3d888a904e21f9c23184650a1a13bc27a850f0c76170c1ec804d010d1f9e0d088688f5b0a943f645fd82c211242fe4495892a206231ac609055d176e2ed87668c3326944cd85968bb7176c38b414f938e18d2088c14f0221125624a86190a36222230cc4f1124612543f787ac8bb70e1c3a844958c2e1a5430c85db036e1254491469786fa15540cac1d90d2e165c2aa833b051a246c4a9880b0fce13bc3138195033e1f1430e839d0572218417882ef013e245a437c55d063602d4153810910760c34105820706e204a40968073089e005a42cc2a70212289400b481991ba13c430b86950b351d4602387408e6b06dc48046bb851614bc43782bc87f302ec1fc407b816a01ea31ac161121d09a60ae82688bfb1f4418542b9807a00fc15c45d380620eca03dc2a701a201ea1b8c14906e10b4608588e2848309040dd40ab821220ec29380aa83a71f143f88a2e810b0cec19a873480f7101c31a4047808e02144db807b0f4505ce5038037082503663a885d8810b011c04282e103a627643d1409185220a4c05940858f3a011e06c8047136e1aea023c0d9136e036416e8047010a014c02a83b90ba625342a181e903d6024406780d301c602045038a1b0a5614bc51a83a48123209442c82d0810b021406c82dd008e20643e5807b0b6e230c06780d305ba1e7c09c88ef09e211f405f81a901f205cc048808b00a200e40d883a91202195c32c88110d2a12244a584c10bfa0df240cc8190f2d23be32081c1126d230e16e80f5104a22c605b80bf0c81206616e8a588ff7295c2a1408581b201ec3fd879700aa014c16e80470a8602f440c8a0703d207ac067852b0a5e0e940428a3490b30a8c32047fb81b201ec16e80470ff61e5c05e814701f205ac04081c50f3e04e449b827711de190240cc0bd05ba03d4079858f00a62064297897108251a4e05f864681d313c4074407d817a22c203dc2dd14a1011e022804700f601f4508869306dd1fee06780b501e91af628d851710b1036606c86bd12761da235ec0d90ecd1aee1708a510ed103663e580d90b6d1336293856501b9036606c893b0e321fec06c893b05c20a7c50287890d7a1dd40d082710d761bfc49c81610ca619c41bf85f9098614342878629009a13d426687b1122a0fd449788688d7715742b580bd0bae1aec1d488c309d21cb2434c37b0c4e18a43f887b110d20aaa3ecc0bd0fb124ee17089d91275250e138899081b30b844a685430f2e0b8406b80d90ba6250c4f089e305a60b44349832d0a5e0df420f855508c2166434b863109ad25363cb83b90ba70b8406b85d29273184431889390dfd24ae0a284111057112c49547fd8c7a1a3412ec6310c220972011c19b04c61ff40b185d90bfe008c346882a8047000430885e500460aca4a1c0d70ba627a41d149398f121af43ba825c91ef051449c841091870a7c4a0867b1286299a45ec10511ed097612e88a991520a4c4e8425d84ba22f41bd88c306fd250e33d8409009e19024a0c0d701ea03cc04688188fb3115419187d90b1124ee06b893a8047008c10c493b87721fd249cc5b90df909be13785c2920b14bc48288a0926f069c0f7827704fe020248ec1c503dd163e02a816b01dd05ee0b2817a892b145c2c7849492171574485424b853e0c1c16681d18496074247ec4f114c523de0b2812891e305843fe48d98022042446c808091c7113c09647fd84c60dfa179c3230ff9080e30e85e105e20bcc23f833112aa080a461c26f125d22f60ad815f0b8522a651983f587ea0aaa452c06f0ced1e2e05e878a90cb115c038813290a720444e7480b92a6203443d47fb86fa24dc4a947c1816a02ec00d47bf816a02ec320478b816a)) (q (ReplayFast.packedGroup 6 0x1b4a074c1d70dc223a4074880b0daa0a7c0e48451089615840a283ff0dc507260eb88e910161b542ae827103921b3418d85890982143c33886690c2226ca0e4c2710dba1b6434c816104ba0dfc33885a30a1e178c36840e98dc21b7436c86990dca03a422a86cd04ba19c447e40e983ae23a413880e91016072436886d50bc7130435b45db8172030433645d38a92250a2e4c8af0b1116e60298a068b47133c4ba45918f42035c37343a7801e00641d34579907618fa28dc51b057914de18d83190dd9087e1e3821e83b300ec0ec44ef8a6e1cd226cc2e113b10d3e2ab834e866b0cd430c4091822e024226bc11709dd087e03b821e83ef0b5c0fb44cd822e184a0ecc08303b112ee18b88d88973002452944ab804e1e5219ec31706791256009893681570a9c055448785ba1d8223bc3e7119904e6191813887630c5c1d8442b85b217ba211c1170d3d102608b869a869f0d3c1bb43e587ca174a1fac05503dd057e13a815f06fd0a5e14b82bc87df0ba4372439f86760e7c3dd407d8c6218441bc837b04ea098403e439f812218221cdc39b073e12221ecc9df09761e421d8c8590aca005a1b8c05501f10cfe135872283e70f3c2b288e483b3007403141b38b0e1574484419589c21d920c7c457089e1d920c1c55d108d04f625481c7030504e622b805b89c21622023c55308c61662011c04700461d243b7818f036604f438f87930f021b2414681f30d1a18c430881d912f21eec3ed832d066e0cbc05687330eba016c38281610271016e365819500b60c5c209841107c2113439d82250c66082c01783050242262407c82e90e3d07ce0c780230f52011c3a4876f03e625a4224833f0e0907ce14687930f021b244838969088e11040f9836b8c521ec43ed41f392f207ca19fc0230e66063c3d480470e921dbc14681b30f261e0408a80bd067e10fc22384410ce610441b586270c521f1430e87b10bf606441b8875d065e153c34f81030add0dc6365805b062e06543ca863306e20b540378a3a86d702f4208836b0eba153c2bd436b8d96016c0ca84d70f290cfe4b487a883e707cc4de418f808e008c0d9818f05d2032c3d1418f8e3e1d243b78271031e0cfc3fb8704867f1ccc3a4876f0cb61d74137c32f1499063e38f818f0e9106ce011879c831f0a343ee87b50c56183c3de86050b9a098c3c986c9134614943d584cf12f2126c0d98075065e131c0c7860104090906120826104ea06ec4bd85d884830de4313862d0f8a177c34d82410a19074e3d586290f6206e60d185fa827318c4308837f115209ba03ec15b03f5008e0e9807d00461da2021c4011331008e021802305d2032a03ec023115a16dc0218023008e0ba433a80cb0e860cec03e81610c260cec4a786270fe20cd431685df0c521ec401f87750f3e06e4278859b0a1a119413a81fa80fb19d43cf86ff00fa100409c87d909c2137c51440cb8ff60ffc3f087f502aa11cc1e3844b142d013606383ff0bf61eec0bc80ad015e02c420885bd089617a40658135009907ee2ec85c313a60fd2021c04303a7008c09ec2e91169010e01182e9139a1e6427887fb0ea21d9c19d813d00861e5a09ec94f0c4e1f143f8813d0b36031c23084230f2d010e37e802305d227343cc87670ea2011c2a188130e56074c146833b05d2010a0f4c4cf11b5027e02980f480870dac1be8555013e182431387d30d5a0de4056815904b203e4079804303d2031c255869f0c2a185c2f1869505de165c0fd88fa83a70ba42a18a57067e035402282ff0ad610240e983a5079624a20e9c1a903a50cfe2ae8421084614bc2ce8a1f14590cf6085844f07f1027e2aa828d06761f1430e87f1027a0bc438a8599013e10ac2f5433587e20fbc2cd42d186360b4217fc2e9080e03442a18a570841074e19182e900a602ec037814701f200e40b5808104ee15e41d8408584ee28ea011c0230e1a02140e9422b899615b42e4874e83a7011c39b89bb0ed906363ea87ba829f21341dc87e10842055435740cd816e1a4a042c0230ed2176c011870d008e1cdc1ff8085065a0d0c3a5855d019a02b405b80bf0c8e0a943d68087031a1dac18784970b3a0ed43f040cd87fe1c344268413089611443b2814f03a6191c066847311ad074e1d48037006222342748724810b008c38680470bb60ffc39b8085015a02dc05f864704560ffc043876b03a618d2042c0230e1a011c2ed83ff0e6e0214115c74b0aaa02440cfc609131102463e287f10b461a7a042c84d089611443b2804707fe1cdc0428609029e0a343ee80910e49053e24387ac8123104c24a876b12560a9c1ec8646810b0ffc20980470e6e1f140e9869f0ed6031c4958087083e0a9c2398647029600bc078404d88e6107a011c04700461c2419d804d0e3a02142fe86ea810b008c02685db0e3202f438e8549008e1c241ff884d087e13bc03dc6810ae1008e0268047004601ec19d8047009a008c03d89c7129e0244381407b8d521ce439e87470ffa1bba011c04d0bb6011c03d814f065a0cec19a833f067a02143a38549033e1c8401186290f9a13620cfc6ab017a0c5c02d81950822104c51e873b04160e84182802f014e0484078419580b60c5c29785270802100c1d283071066082c00740238e7a1ce4354872100461b6a0a7c07b022a01340238743051a053c31386290f8a) (q (ReplayFast.packedGroup 6 0x8c1a6c2e913010c3e3ed81a3099e23e2117c6e505c6043c3d28227822e07ce1068540835f103407c410f8f320634372843f021e1d642d180ad10520ee4174868b0c8a06bc20585b901f2056423c84610c4506be20983ff0f3d043e08781af031a10fc39784d30aea1a242ef86e50f3207cc0f4876a83e7063422682e9122607cc4e5815508e506be0c6843f0e5e134c2ba868d0c6215ac372870108b606bc48981f3077210c423981550fea11ba0f9c3b90c4506be3b589f71129043e08783ef035d043e08b86e5021e008c2b1876b031a10fc3c687790d861b041a6805300aa1d1442a84cb0aea209c34681f304ea098431886110e0225e40fd41f3862e009c2bc41af821e07cc08b86e500461dac0c6843f099615d4340868d0d121f1431886110bbe14942f681a5104e141c12c826109d607bc0d881af055a02b407a879f018e035c15f8744835f158c3c687790d820a3438887450b860d7c1878637026a10c419b410f8ad61b9408781af03e706442f641af84fa0c44171818d0d8608dc0f9822f07d211741038565086e0bac0d787730cde0fd440f410f86221b942b5818d07ce043c0f9880109c507ce13e831102da14240f984e5073d043e0c683e70d86089c0d481a709c6043c31f83b110011a5617380f88c471f843cf4511863e288a27fc4d303460eea272c0270d861a521a5c4cb09c907461738a1d02360d2c14f877706220744067816d0c450d3602a834d0546121a0c6c18d0f0d139638d845f83420eea1edc3230fd10366199833101b220a21d1c27111290d3616e86c300a6015431f8367112106360c68798823b047421e428187320e4c140881e83e702d405d83a2837f134c4da418d8dca07cc0c68759015a045c05e8701037e08362da85af004507ce372879f07fe15041dc8510837f1e9422485a2831b1b94272872f015a02f405b80bf0e0207cc3a2818d0f4a06fc38d819b05661ed4315820d11e21daa106c55d062a16d42c341bf85d206fa0c6c18d09b506fe3a2828d0c7e045c361898100460c541a681be83e702fc05b863f017a1c04056820d0e360b740f9420d84ce066c15987b50c561a1c26d87a50f9616d444a876a83e70a9408b81c10aa2287401141bf8e5e1c0436181bf102e05a41c985b50f4a136c4a4868c837f0a941c782eb02d206fc10681f309fe095a1a6c34d103e0bac1418a2113420ecc1ed83e508bd139634f8701022e1ab435580c303661e94224863f015a132c2ba868d0c220acc3dd81a109c906ce10b82ed063215c40d946ad817e1b92355c0b70dc91a7e06080b907451a6e17184b48d2f0c4c1a583f68d2b01ac0378073103e18fc2b2883a8d271534220856c8d1f0e641c98355102d19b616e82a103820fd4243458f85ba033c151858f090d198617887df0add17b626583ba8b830c5c21e812e8acb159c2b289fa89cb1c6c27287448ae316d40bc8022878715c41e1856e8b2f132c2444469822e101420e8469004514460728420880f101c068842089b711244d744b587320e440b8881e848f1554178886b01f603f42e041ad93c6279a0bcc55710ad009611e802506862184123886b0b2e02640bc84b4830306b40c081c887a3157c4b74195832a1c9200bc3d10032003c00b83a1074a103a1eac4db043a0f5424744978a4e156c2ac84150dee003c1d943bb93e61af428f851084ab0d0c12a430f85c2035c42242af851e17b20cac4df032908861848221061d0776157860f0f7a17340d0847d092e07741dd848c8cbb25f42b94599804e1b421a3c5c50b0d04fe1a382f1027e16622e2c44b0b89196e14787da86db207c1b6423384160434119443d862e10f41038a4285ef01343ce421185ee09341084345818e196a11ec34505de08f42cb465b8fea1da22f6c54f0bd919662ab80228c6b159408841db84ce076a313c1c10929186602685b50e49185e51380f48c27002c1d9460186be0d2c3d4804d0ed90cde23885ac84b70cdc12d83788bfb0c8c09c89d70b0917be0a184788bd714bc29588c68bd31eec37745e3865e22e43e7894e8ba70acc30787bd13d9168e41487d50fa5166e22485748b1320dc52b80a28a370dec31386290f8a1f34506851b0add05de0d181771431154e0d1887888d706944df410788d6041a26ec31b06be0a7c26e455186be0b32282c7d10add1406197874689bb16a42c384351492161425b83a6849f12f41278500874f0f4400b83a683b706740ed44d7896e12f4118443b8876201a14dc29b03fe21aa264c56514490e8e013863e810f021c3f682a707450f0e22083b589ba13241e1439f91ea04a2048c3ff01210e1e2018a0686770e74304425d84ea264212ac7f10f8a0952120c3e507660f8c11841c9806e0e82074c80d0bf5032e05f8a68809b0dcc2c6804d00f7045c011404d80f61b9c07486cf0dc2032c0e486e30b1a1b4c19d86dd0db21a6412084550d9a05844a784cd0c4e18a43e287b1009a108a120c3ff0676045c42689a1105e02b41d483b3073e219c1e985510aa6066431d86070be609020e4c6e101961b4c19d86e301961b4c2c683ff0e9a0ed427887b90cba196430d86950846232c2cd40cb8b1a0b7c06586e280f703a437081c90da61b8c2a483ff04ba135c21f807a84bb152408b83ff109a02b41cf41c98d9e26dc28286e481d3174c37380e9070e) (ReplayFast.packedGroup 6 0xac1e483cf076218cc105806f021a0c4411981c900660db43ce402b862214d411184ab023a00ac1128567021615e4035806f0a121942015c02700e604bc08481050c6600cc424802b046e081c1ef8095010112ae29a84ab02da1ba229ac79d08a6113411244c5822e22ca06dc4e511aa036a1dac66f05420a8c3194303886a1a1217ec3b5146d088642e87e3124d0766121834882a303f407f86608203158c26240838b460d8c2d68151044100860d086bd126a0a3c304860f0c3a173430287bd1146086c10e874f07aa00840fe81d901060ccc29a810105e104b6224860c81271e2c096408d8606081c34882fd0102024c046821f00720f8c11b412d804e04b4099810911491b2e06a84728d3701dc34d46c3909a19cc30b43c38c8a11e2011c0230785036601180d8872b008c1ca42478046091a1dac0230769198601187b680fb008c03e41fb804607ea0ecc02303b109a601182688407008c10142bb80460aea31dc0231351181e01189c28bb3008c49e40638046018a2e3c0231379170e01187828207008c0814065804601922ddc023100514d601185ba8933008c30344938046171a21cc0230bb101d6011807487e3008c31d43ed8046170a1a4c02306910d563e5854105ce1cda061c11501850b8e1c9839906aa13f216bc4310872103a15fc3ff142d08be29a822e848b153c330423d8aaa08f209fc555027d039e17180e683e70b8c122400985ae0022011c6dd022e0afc01181f30f1d0afe15f878f0047008c22f8712857f0b9c3b1804d0f26008c38983f10b5e09c43c28a630ce218c43088895126a1be437d837c8047008c17486dc80471294011811707e20fb4265849280471b74022878f07e20fb408b80230f0a1e242a087cb07fe1084174873d018e1c4c14681b70932257415f449388fa124a011c5b50b5e008a360c75b126a1c7215bc4df056d1afe20083c7142d1ade085893080471adc026811700461ba235dc45f0f511ade08b80230dad0a06188828088bf132c22f46af85c203e2086c311021a08b22d1c27f04ee0202073c2eb038a039c40e4025851e153c08b88290b46183434087c50c3a1fc401246ad819e2112355c21504610b0e15182c286e31f14211424582e20dc20bec24502f91a9e0b881cc8d3f083c0404223821a13f411181050af11a6e06981ac8d1f0e7c3f281108bef0b5c2fb467b8392284a33ac05501ed19be27284d486d301144b9415b8666056c1bd424d849a0da2328c4a9061116e618a85b8872f13941cb438985c60e244e485688c7f0b74253462381a602022f6c2e7100917060bb837c88b70b9422d40c5818a195a25ac54314ae1fd2140c281096a05a427e4111802a082401381108513085c144436d8d4e28e41b6400980121a3a0dfc009037d0476004811c8503002414045b980121a6a2bcc0090b8108ce004823286db00241b6443d801210f20c0c009030105ee004817a839300240e444b5801212d2240c009090114e6004853885d7002417541f7801207da2b4c009102d159600485688a7f002445340db8012036a0e6c00903991436004887e8a13002439344fd801219421d0c00907410f2e00483ca879b00241e643a580120e92086c00902190f1600483c489f300243bb44e5801221ca16ac00905a90d9e004836689c7002442a44d9801220f226ac00910710fee00483fa898b002433d44a98012207a040c0090101124648280d705b2278a127c009062e0f741f3806f020a04843288849046e1ebc10383030602087c040410f8922093a043c087021d129e3e1810e894b2734087413d827a043a0a2c145021d1206240810e856f0adc08744a3894a043a250c4d5021d0e061c0810e893f280408741f783ee043a24eca55021d121626c810e890719d408741c38386043a237c9b7021d116e3e3810e888b26b4087425384a6043a0e6c1cd021d10363bf810e881721b408743f59182043a1f7c49f021d072e0e5810e877f13f408743b989f2043a1cfc485021d071e0e3810e86971274087430b8952043a158c4910cdd075624881d48497129c087420d8946043a0e8c4a1021d0126241810e808b12441dc401382420c12008c5b50ba9002635f80130012004433b8049008a1fd20dfc2e3062a12d41c98283103d063600a82a508760c220a7c89f077e0ac2087c18d087e045c3c687790d861b04372810f0e360e7c0a7874505c208343d281bf0e5e07443b5802304e2158c1af882704960c2c18b8700841b043c08b86e5041a053c3a282e10a7d053e3cc810f029e0d2c3d2430b898a13441d186290f621f344548444829f1b941cf8117029e008c2b1810f0e361dac138818d087e083422a870107460584316862f0bbe1914286892d08f1053e14686e5022e0b9c0f986e5031a10fc3d2814f0f6a1a1c18589130f4d053e087871b0dca1f7415582ad0e5e064405683ef12261e7c1ff814e87df0e7c18886e5031a1b0c22d88d309ca04a445e84370ca2237c11b439f821e1c6c372818d087e045c3bc86c10eb20a3c1cf87a51052153c2d186810d1a1f1430e87f10c6218443ee82ab07de00943d383f512261daa1fac32f12310fbe37287450f320ee44b9879e873f1b9408b820d0eb20e7c44b876a873f043c38d8271073e09bc3a2439f822e1b9410687ca845f1554012410f821e1e943728117045e))))) (q (q (q (ReplayFast.packedGroup 6 0x1fc430885df0a0e21ec15684f1045e11bc377408b89961ecc34485df0d1a184434087f10c3a1f142a7828f0dea1a7427f887b055a005c0c8808b0e0a08bc28386ef09e211ba045c27d05ca16cc0e28391065a1364177808b147d07161c9839906b215a20e0c5b50bed06fe38c86cf12e61c5a0b1c15d02c610e200cc1bf00321d9c17386e0837f00644118766836f133c47f40b9801a19ea00cc017017200620c6c4cf031902e6190831b0e961b5c2eb83a90346133c40d865a803306dc00c85b508aa162c24b883e803306dc22a85b50b1620fc2ac80b908aa16d441f85270b1615642ad801907c6103a05cc0b901820f1427341b7836e02f436b41b788aa062c208418d8346123a0c5c3ff0ed104be09781be830b100c1ff80e082bf12cc258407d8c2218c403e815f09360ce40fd417f85a202ec2844149877216b209ec48912b211f427b40fb8a9615341f840f7853208fa075c33103f503160248924813f06dc2624017802e1caa032c44b0ab6100441040178da201943e58721002e1c1c0758731112e1c944a8804d0e66226c04f84c1018a220c52584e714b60e0204fc3770e661614416877b08a21ca4114809e81d703ac36840658da20194075c01708be1c1a032c7310c3227e200bc483113a295c07b8733115a03ac4fc85af0e4a1cac03285470a9e0df400b872b099611f407d8a08802f02dc05e80bf0656005c39687e10b4a0632032c72b099611f42bd896504ba1a3434384f30c62173c327859707520eb41d58065082603ee1ff872c80cb1a9405680bd0dda0584224806506f503de241889d14ae0ba4026872509e214cc39688230e62132c2a4872b0ea61652075c5b3115903162bf80c50c1e177c07588970da103ae2608544818b262439087cb0da1027e2c0855907020ee420685a702ae08440c583f5030a127c20c81e480bb017c02e8295018901ee03d82f1085210b432e407b8c4218742918681084e15ca036c4d70a0501a607f80fb0b750146004807a80670b7402880d7104a00cc03488a1080e0e92034c05105ba027c4458045038d00ce02882dd013e01b44a080eb00d20b5401981f901ee295c47640f780d201b4028814901ee228420282cf08e503de034806d05aa0b74028809f128203ac0198a5703f1027e034805101ae0b7416284b9120901b6034805101ae0b7407b89e300aa241444581c5038e02040ab804511d901a602880d705ba2264250852f008a2282028c1f705ba01a402882a1038215443ab806d0752039c4c087a080db014415081c103ee0b742a88a15112200241cf849d133a1112028c06903ee0b7403682c303c207240fa8051061501b60e3805180a20024123876880a301a40fb800905ba1cb402882a30d5a0b0c10a848706ca09fc30983c907c601b404f817f03c627bc193409f87920f8c03686aa80a31cb403481f705ba07840e483a1013e07bc02885a306ce272204fc72d03ee0784034803505ba07cc04f86ff02f603e204fc72d03ee071c23e80690752045404f813d06321e8426584890c9e1a1c2cd413d8ac60d7c14f8307061210ec09e409f838e01a41d4875701ce027c3d040e788fa132c2a7860a813f07dc16e898080d3039c0fb80090ed20b741858069090e0a8c15081e10c82091c39681a903e60204069809f0f2d01a6073830b00121da4034872d048f133c2a9864f0cd607a2034c05500ee0b743138247035201a401c88b10f2d091e320879711620e1a10ac1f70f7e163a0fbc0090ed201343d1409f8c8222c404f41e180a601540f0864083e709dc48e413d821e04f20f0c2a1090d04f62d686370abe085206dc2eb0716095a004c2dd0012035c06d40098012064409e85d50b6616d43d189f50f41005e1e683cb078a117400b40e785ba150a06dc81d05d603dc00482dd03c2015427282d280130b7406d800903ee03da062c29b048d002600481c5018a039a004c0c501b6002416e827b0ad20e0c4e440e781a60b2c2ee808081b704bc07340c5850606c40e081c503e6031417580db027a1efc2d985b50dfe1e8c3d0844913d5036e16e80d70cea036a0f9c2eb05ba07cc31180f285070b741c481ef03ef015427280c509a907ae37e879b0996166a0f2c43108e1031616e81e5018a07bc07382c901ed03be3cd80bf0035031616e853f03ce257c2b4816903ca0b7406980ef015a09f4145813d018a02fc0fb853303d507de455873283d714fc0d8827d027a13c448086571022286439540c58a7e06c4141827d05420a8c09e861f076a045c27880c5120107960f581e50a7d07ae07382a30542014c2488640827b120409e848105ba07dc02a81eb094607320fbc30b03ed09ee16e81ef01ce01541cb423788060e92119c217064902d62b18317016a20ec271836106c605ac25d4093804e024a111c6d50d9a16642ed412f84f60baa090c7a90b6a048438f812f044608cc3a487a306d21ba2119c045056a1e8c05187f50fc2089623486ca8447120c374412f85ee247a090c91f024204bc0f4873306320c8c3ae8705126a20341d1412f834219c433486310c2220441d1887b061e14dc3ae41218f3a247c0d0811704e21ba42b884550e0a058408ec3a30bf218a41de87b110a5043606383708057009c01583c9079e082c1d8863300de0434019802d023a048434a86e88243048421e411d804e) (ReplayFast.packedGroup 6 0x1a3434386110c9e1eec24480ad015e0eac504846b07fa03ec2f041c184d215820dcc219003d069e0378038823725e41f6405182361c7c3a480510dd104d6290851910e20ab2097c01f0d7608f408b82b308aa15c2096c26709a6143a08dc7490d7615ac37481210f950186133819b00c1039e49a837c81b309440ea408b85b2071c12b82eb06a609b41c8401f803e150404587030b6a16bc382804d0de5022e2b5808a803f1b3417386f3009a1c1400f85af0115007e36682e70de601343828117003e1bac13882e10dde022c2b580d901ce07d428786710c2206e437e81b3056e1ad2073c26f06f90366366801f0d461bac17386f305c208a437740b990220c3a045c01f0dd6117c381401f803e0ba4366401f8d9a120c04586f3009a1bf438286cd13021c0c265854308fa091c09680d901ce1224378864f0ac61a1c33586930aea269c1eb850f10ee141c00f8957087e096427581350ce6046c0d3800d017e014c05c812f101e03d436182cb066d069e12082090c7104b636681a7035218e411b80b7140d03661d482470e06132c23e80d9023615d43468611025a103c50480ad016e02fc13d866d0bd104b61ff86fe823710fc4d086fe81b3096417b81e703da209c4208147087e153c05b80bf081e1bc416986388117022c378811b0e0616d406c81c108b6011437f80a30df9046e08d870512261b3208dc6fd0996152436684830dfe07dc42e40d785ce0e3a069c4cb01a61a1c32780d682270a4c14f86a681a70ad41b983550b660b9c2b587b306fa0a7c50e811b039a072c06980cf02e203e4149804f0226136c31c40d785ce0ad41b983550b66132c004856b091611ec28b812d02da03cc07c869b019e035c1db871902260b1c164824b09d625ac12c826704320fda089c16d039a023c02780890d2e044c2b28385042904b6265848b0a3e0ad41b983550b66002422f86eb025a0c7215dc2bb07ae03ea131c10b016a081c01382c5079500060cd82630556183c3da85cd0c5600040ef431d8ede1ba4004871e863309a441542f38ab20bca07fc3e307ce103a00bc0ff002d01b603680168107020c00b402b8056005a049c093002d02360468016816b02d400b405b80b6005a080c101002d0ade15b801685030a0400b43178d1e005a088c111002d0c4635b801685fb0f6c00b42f78b46005a171c2e3002d070e0e1801685e7144400b41b38366005a127c24f002d0b76498801685af189c00b42d58b92005a042c085002d0b4e2f5801685a317f400b42cf8992005a120c241002d04e609c8016859b0cf400b42c587f2005a161c495002d0b0625d801685670bcc00b42a38a72005a142c849002d009e0138016843f087c00b4217842e0a12150c8bb002d0a6e10b8950853319fc00b429589fa005a149c4f9002d0a4646480168427085c109428391d6005a13ec88d002d09e6449801680d701ac00b426d84f2005a105c20b002d09a626f801684b7085c273406f80de005a104c209002d08f61918016847709f400b4235846a005a118c231002d01ce0398016845b138400b41ab842e06aa110c319002d06a60d48016834f069c00b4219863a005a103c317002d0306060807111c1056e1038016825f0ffc4d08673105e0e8206cc12f0b7100ee11680168033156437085c501b2005c26785570dd2006436680110da6157436a83430dbe0f4c4ff85470a4e1a6436c80eb02b61b3c0ce803b091e0ea4207401981b20dcc00c415b8442116a06cc6df09c2156444985c50dc1004600880d881ff0c7c288834681b31b5c37080eb009a0ddc37480d90d9e03fc09fc27102c20e8c316862f0bbe1914531850f09d6130432185a681ff09c402683770dd21b6436684dd11a21b5400b8021899e0082075c5af0b6a1ba402686d681b30b7c06c89810dd1036616f804d10461b5a031c2670e450176272839080770a5432586530c3a1fc42f282f1027e08f402e80ff066a09b410e402582b603aa011c2710996209a00fc50f0476141a00ec559096e1612002c01d10f600942208004803b0a3409640058f6a1a1c304861d0f8a0a342a4834310521ecc43084470205000e257887a800321f40cd8263000a0074000860510f61a0c3ea8002800b012c01d826306fe05641bc819b04b6090c4a386890c1e241c16082ab015a007c149829110be110422386610e721abc36c40018076098c1bf815d10fa0de444a819b003a10e41f686050bfe0004002871105561ed4343804d0005007643e826306fe057401d819b06f2183c2fd887b009a0d22001c37906fe057401d84390bfe00041348895120e000c1a480050046153417e85c6800b10e42ff80050782018c10c4003822e21ec2a7828f06760362000c03b0006000400f801d0566183c3da86050d0e086448380d884ff09541be427b878a0f2c22e42778ac6138c2d642578a1a005a11fc9a70b7508be1888016842b072c16642118892261a0b4c16908ea06b623983c708620afa0b4c07702d205540d641f78cce0ffc47941f58982133c0f9c90b002d078e22481610ff10786172847d09961ecc34386890c9e177c24483a910ba1e7402287a3096a1f840aa82d708e5071e18f80168117022c38181c58b6a071a045c2ed0ad6022c19481c50e0a16cc0e3c2e50a81071610b84cb051e1bd434e86550d021a3434487c50c3a)) (q (ReplayFast.packedGroup 6 0xe4155804b014f183c2e6829b03bd0226033802f0a5202ec009802d0b52041404083bf0a820ba408c853c80cf02ec0098023009e019c05382f90266225c04440a78176004c033804f004604a40958313011315041748217012a0f741f9402d89c60bd40164085805e004c05d8529063605fc43285af001e161447384e3005b0bec5074023805a008c069826903e616bc017402d8176022429781728047081c03780bb117a004c0948301010a0a7c152802d039e04cc21b82fb004611641278766804702040378085017604cc21f802309d61c5c036845f0e8d01b64c483eb0c1d008e026802b0a5214b42d48a6b0a2614ec063820d00461c5a016c089005a081c03780bb002604cc0948437060222f404282fb087e0a7c294852d00da034c00780c1050a093c0be8249005e16a407c80f10a76031c1068717011e008e4e280230e8d023e4e2873680db081c05d806f117a004c0998129054a0a9c04481c9005e0f2403c8301086e14a429684fb00da02f425f81e50afa048c22c4089840e01bc05d8013026604a421b8301117a021414f852f046a00ec26083e704b2003c13e808f00f21164017806d017a07942e880f901e214ec20d840b0112029c3a3408f817601bc10388bd0102013c01c83a9002604a41808085046a04cc21b83e7001e09f401d82590982023c38e81a11029023e05d806f040e004c0948301046a04cc01d82590982022621f8826810b0bdc0d4803a802705ec009808502da022405d852f015203743b340138112004c069808f0153056414580a881a714a41668139001d023e009831b02da02240c781170ae2060a009c16d019605ac0bd81590516023c27180a902b6004c131808f011202ec007807102f605940b584e305160564054815b0026081c29480d3066e213438b81a10aee0aaa069c249077e00ec0c882ab0c1e1ed43de862b06fe09c4068c9ed0e3902a6135836b06fd023e026802a811302a40bd820f0a5214b404484bf011e0a24042c20700de0212047c0a902f6083c04483cf02d6059405d802f09c609dc0098471109a023a065c0770ed9023e047879a817b138c1e840a9811205ac01784e3109d02160d48084814f172c38e408f88be1c5a044c17b09f600ba009c125002501b627d827680b30b9c140402f805e00ac02680890eda0b9c2a0802f011200ac02c806d03ae01343b682e702d2045c047837d0f420ffc20f85910e8e262412a8608811f00bc04487a1005e0224015805900da075c026876d05ce05a41ff8543083e1f8406a842b0232031c1a583ef0e8e02a41468117052a08bc04780d7065a12a415e80cb0c2a281c3d889928113045c02c806d03ae00ac02680d1104615042a186590232039405e80d3056a031406d81b30442029c228844b105615f4296852f054e0a9414c8647097e26541a587e10111034e02680d281cb013405480d38e6e12143b440d18056013417380d10ed102a605481b681a300ac026806d00b20b9c170873701a60a3408b83ff01a2107c04880db0fb625140db40db8b3a0164015804d03660884228844b053211cc0ab830481a30ffc17382e101ca03440b9884d140e104c415800d00620ea40a284e904fa0aa2069c045068a2712062c04d01231d2c0cf83430aaa02443b440bd88aa08f42b840a9928a233a053c1b304421144225882b0532031420186348113029c186830502a602a202cc02f0056013402c406d805e00ac026806d00b327c402c407f8476071c1cc406d80560134036870d05d21fec3b484b5044a0482036c2e7104600bc38e82e7005e1e8425a812101aa06b2017c02f00da00ac026812f112e01de22f870c80db00bc015804d00b3225c3b3402f8ad600ac2db802f05ce132c32a86890bbe2174252402f805615ac2db802f00b20df438b87710d720b9c26586550342045c34086870d121a2c3f8864f0bbe1914261874f025a26c41d5822f04b2097c462832d071e05640b6808908f101662b585b700b207842b585b700b20b9c2524059805e0abc38b402f8ad616dc097802f0056132c07d8059090a0edc0df81a100ee034a02cc56b0b6e04bc01584cb0a9200bc2b686870c9e0e6c34586450d12177c34686110d0201640ac89b112ca11e423284630b2601b202cc56b0b6e04bc01582e70a9200bc265856d0d12177c343864f0d1a18443408059022e132c1cd87f10a9226c44b28259071e0cb4462804708ca01b6036870901221c62036c9890e9e09cc35483ab134901662b585b7025e00ac1738549005e132c2b686890bbe1a1c3278681071a01b41ff8059017a03cc03bc0ad029d01b6265806d03421d3c3ff814e80db045c384871909fe08bc13f4059805603ec265852b07fe06141db807f00ee02f40a780ad01f20164006802d0052073c12584eb00da018c38c40bd83421c62047c2eb02b6036a017c43f01da00bc044c449003d00be17380bd02da272c07c8411101e00bc02c8077011e02240c2812b0d2e223a097c02b01f6120a090c7fb0fc103ee23e84cb0a92217433488110f9a165c2b683a901db10fc224841700a302f400f402b8dd21e74028802b0e3e117c3d480ed01f6271c1d140fb80a2262430785df036e04ba076c76f123e225a015c79d00a20a3408b87810d9222b4241847d024215ac26585b701da0eec0f0875d0056007c22485750d02) (q (ReplayFast.packedGroup 6 0x8da032c13300c90246209817307ca09f2032c737011e0c2c38681150dae089c072853b00ca06540f98090822b04e414681590e1a0d3c48f808f0ebe1ac409d81a1022a161c2c28149023620ac260829b0fb612b425b86bd0c12183c06e861d0b9a18143de85df065a064c0ed83d504ca086c285800f036a059c1024115923e023c0ac870d02761b5c03282b5069e262430787bd02ca045411081950b0620ac02480db01da037425f8157049904560d089890c1e1ef426185df0c0a1734267829b032604540ed821b05da06d4102850b02cf17fc32f4165811e046c028801f082e0ea40c64159828a1b5a0aac11b0b0d05261a7891f011e19f418c858481e7023c16f8769024212d40aa80f3078e112c15f414585d2089a09dc6d7011e11f40d0813b102212341d4812f0e6e0774056813f916e1da209dc615027613ac278891f069e037419688dd027104ee32b84ef02731cdc099c6d7025f0b84113412d8842055407940fb81f60b3a095c45f0ed9045608a82328253045422e401f847a007a093c167003d01ae035801e80df01bc00f40bb8176007a092c16f003d048e0b5801e823f05b400f411b88aa007a088c31b003d042e189801e82130c8400f407380e6007a083c453003d041622b801e8207042c00f4101820a007a07dc109003d03e62c6836e81e71634239402b8b5a00aa076c5a7005503862d5802a81bb16a401540db877200aa06cc3610055035e1b1802a81ab0d6401540d386ae00aa068c46d0055033e1df802a81970d4401540c78b4a00aa060c35f005502f62cf802a817316c401540b58b6600aa055c55f005502a62b1802a814f0ae414b409f854a0c5a04bc903011d02561528110812700744f8402f922600ba047c01d0ecd000e2fd87b50d0e182430e87c5051a045c197854f0006216c3d982bd08521344081408d8936046a01cc039089601340158179002208f411086d3003e1b5414386290f621eec05680428073023401c837d003e013401580110da60a1c31487b113121b3c2c486e2811b088402d856104d207cc02680858b5e00aa02dc45100b500e617e81390381009e01585af0b09000600f804d004e1f04042801b00de0004015884b02020a8c363835f009e0f641ee821f07c200e201ec03d007e13143544085840e033c055835b06ba05ec1604083856208c203dc207003d007600e807183d219c43348611017101a60d18055899e07a43268668803b1b84026802b003a1e6c4c68054803b0074275804d00561b842b5845f00d21c5a00ec071009a00ac370801d0f3601562ab82d1003e04fc1a68716803b01c4026802b0dc2132c22f8717010600cc2b5845f0e2e132c00e86e10ee21ae43a0828d0776181c0c881a50332098403d805506fa153c3d982450a0a1a340b186110b7a026c3dd4055809a00ac2b1802700aa16a203dc7710d7201ea038c01d009a2634265807080f7007c0f5807d0d190156174804d00561dc435c807b00a6015433b84e3012e0df42de854f02c6141203dc1f903de036418540718dc20134015898d08be1c5c041808d009a26343b886b90c0e098413a80710c2a17643e6815d0d260f5c11f4071809a26341dd8191051a1b8422f871705d2045c2118409018e06c40f881ef14ae0c2c029807106fa1e5c17f842105a619da038c47d0a9e09142f1807b0276244200ec6e1009a00ac00e879b0996117c38b807100d202142b1837d065e02360198740810b0134015801d0f36117c38b832d0106090c3b886b90b5a11840448441088e112400f808500020df42a78333065e09742dd874109da11ba042c01d0f36111c220824308be1c5c196804d00561dc435c808506fa153c199832f04ba16ec3a084ed0c7d02262ba88270d160dd41e14085887e112400f8311016a009c10382dd0f1619dc1838093020a047c046408384b2264441385470a9e11241be801f0002020a038c04d00561b8400e879b08be1c5c27580698f36132c28389650cd2145c2a788110f9a0df4442848903d602d40138191075219dc3c58053034d0076196804d005616bc00e837d065e1f2c3a0401d909e16bc08b822103660074525830280cf045c2a7828f073900c64be856e804309c4010402d87da16ec2df8201053a24ca014c133003d008e227801e8027113400f400f85de0bc40fe806880030a9c15280010a5e0e8433b878b08250006011801301760a9c14f802f010a003c2d98029005a00c40658031051614b4135871703361f74304860f0f8a1734000804b03bd000601785a101f214ec07880c702aa038420d81d1013e00043a3403180a60ba407c402d8a5202ec009802f005a16b427580850052008c00785b3051600c42a182e90196068c155860f0bbe0cfa018c02f0b6602ec29d80f90096014c38b81a3014e1f72014c085004600bc00785b30176004c016829f0a5e14a4145883307e625fc20982890ba2037401881af01e20ba4063821703460254155860f0f7a177c0148277029213ac068833f011d00a6294852d0b42055434f84be801f02ec009802f005a021401182a7054a0a7c2978529051616a4109806701120c1418988ad001e14f41448119081a0372007c8ad015202ec01785ab024e01c401480bd001e041c23380e101e102f601783d10102055407840a9805e02ec095843508b20f840d581a30e2e) (ReplayFast.packedGroup 6 0x26407b82bd036201bc0f7807900a6006a001c001001a132c001844902c2078c2ba826104ea1a34343868b0c6218443278645129e0e6c00386990bde07ea003c4cb089215d4343864f0736132c22485750d1a18c44a7868b0c8a184434087c503c609d413082110066050c01e81fa800700342658001011e075c00386d90d32012c1be82230006004c369400380f602a416f80c1013e0a7c00184a7074e0054083884c8027132c1dd8199022e0a34303826104ea008400f86810d1a1a243e286310c22177c4bc808d055a141c21c80750be611ac07b8663013a06ec09e815f08fa0eac018854d0931001e0068001011e132c1dd8199034a045c003837d0f661a043e480670076010401f89210905001e02884cb00f2120c003836900260052010c27504c2132c34983d70576269c2e184990c7611ac0b180c90a35007e329864f0c621a1c4bc869307ae18ea003c48305d211f40058a0907fe08dc029861680030084386807100421c34000834f010a007c0b086cf011e04bc384804f04420df419784cd0e1e1a84146853d050e18a43d882ad10f602b405780b10332010c00385f500ae160c2288625023206ec06d8081047205d40764057845a0282027c05b0b0a262c050401f803e161423b858680430084012c19d099e00d433581b680430004047800d004206840b08271023900861a7801f023602142c340038182040c18440018002003438e84cb000611242ba86890bbe21dc350870f0d1a01f4308863103c6253c13080250692050c044400380021c740068069011e0004367805100261c74265800d0d421c3c001802106fa012e1dd81a5033200ea010c07b004100ee08b828f0a9e1ecc340868d0c3a18c430881370a4a0ab4059809d0136080a010c05101820a7c14180a500e61892001c4cb0e12000c385807b0041000e08b86a10e1e153c197888700061ecc282826104ea06940cc86810d1a05740b187c50c22053405380990f750086028801309961a8438780210a5e25fc209810707ca0604312820b00760964303402180f202a402880a500ae01cc03586250052082c07d83cd087e0c1c0278575065a03c4086868080030034047845f00da0ad40d086e70efa1b141708271009600042678021006a18ac335887d12320dfc031815d03b1012e13881a10dce058441885f9015a012c2c880f4800309c417081a100a20004360860f0f6a17343158a2b03bd0006300807b05060002036c74713121ed4315860f0f7a0684362897910fa08a4261849b0926199427b806c814b048c02b40a38b0a292425b825a81072924440400f899e067401a86bd0c42180c17780610402003a040c0ab01b6037202ec2d900b9015e03d808300ae0202050c2690c49025605780a080f302a404a401580f602a414f80c1002a01e4238409f81820a0a024c0b50372047c17383990726035414a401d809a02141a780490039025615280948123032c06e4087852a0e62039c10700e600a202ec2e3024e049414a805c810702a406b807880af02a406c805680f301ec080830880df14043ad406580de02ec014405782b60c1a024c11b0222161a005c00b070d00d63da8034806f1a343438611006b193c45f402b81aa034c040400d806a023c006843f13421da2006c00d006e01943b684cb015a053c0d0802a806f00d409f808e805715d4386868d08de18440154035875201943b684cb006a10fc02b8574806b00dc0478049006a0ebc407876480930ea4006808f009201e41cf8843019a1b5a03cc00d00ca1db404780830e9601e438684ff038608dc29880570caa02a2041c0650eda132c02b87b280ef0684431874e809301943b684cb011e25fc05280ad0c8e0a943a5854f10e21f4a01bc00d00920f241d480650eda023c2658077087e0ecc15f83e5006e020c27580db097a12dc4b6865504b21a1c118864f0319020e1db800d03a20c2c386807980ca04aa03bc3a900ca1db44b4805780ca1db4265800d0d0e193c3a7870d09061b5a009c013101d00ae3dd8736802b0304015810f060d0036032876d00ee0034032876d099611f4047807901210036047800d0c8e08dc0438a06801b015c0068737051a0114032876d099611f408b808f002a027c051856f140600c434386890322068c1fe864f0bbe281c244850f01860ea412c82e9081e1da423487f50252038c07f83e9010607ba051c00d00ae027c02280650eda132c0478547089215d441386d70d0e0964174864f0ed227b41ff87f5032214c450380e3031207ba04fc737051a01943b684cb08fa045c047809f0062151c2a7874b09fe025603d8094813f0ff450380ad02690256104809502060c3202bc52f00ca1db4265847d011e2824052809f0a9e1d2c15280570c8d027e032876d08fa132c297808f141202b40068737051a045c09a8030801b023c032876d099611f4006809183162822006c08f008a01943b680ad0ba6068c03c800d010f02dc36b400d85be023c2a0800d0c8d01e60478057817e1b5a006c2df001a2094448815305ee0b5c07180c301be015c3f0807900d6031c07c807b052100ae05480c100550196032808f022a04ec38680f3028a1da402280a280cb01940ac870c80cb075c08a8065022e023c36b812f01ca1cdc062855d044206cc04f882b0092094c1db83ff010e02fc048413385aa)))) (q (q (ReplayFast.packedGroup 5 0x25c1798012800b0014003c007005e008e25286ce800b00140178698800b000c00f800100160684002802f0002152400186e10dc6088c010c3ff109a104c21f83a90455007e01786d2801b0134006401d88660056096841c801f003c3704013820a0052007c001009a00bc0064003804a13fc000804d001a00bc3738001009a003401785b51026007a000c00108be000a000c001000e02d42a0400785ce0b9436740038006001c000800b805e1b9a003c00f000202e41a78013002d000e3cd86e1000202e4007808b038e0d3c003800303421dc435c87410016016414684c104d2025c041837d01ce109421886090c1e038403b86bd0c3a1ef419683ab075a0bc4261819701fa1982001c00f0002071c1a780b905ce0074005800300ae161c21880ed01c2033c06a82eb010d007605c807f054205c4015401b8372017200ac0230d09001e00080b50f36003c00081b9069e0054005822d000d005600780490001002638b80090e81003e010800f0026133c0d180370039003e1a78001016a008400d81a3022e00542678267006a1af4301806104ca087410d805f005a0df4073828f03fe08040fe86090c1e0e742e687bd03b6122c01f851d004e003c0a88395037a05042f880950b7900b6000834f01720c540518090804f133c0d188cf0c1e1ef4245851d0b9a076c0da84c704ce064c304828d006a180c10e805f00c2099431086bd001e0544196834101c200b42308443085d008600d80210026117c3734021800202e41a781090b0e046c44b86e08037006c0d180210e3a133c1dd4021802a000405a845a8037005400080b90036007e22d86ce8037000405c8896802b000400a80b51432193c335817706fa02a404884eb00c5005600a80130d9d00560098001002a006c50c864f0d0e007626d86e6803702d417285c10152032c085809101c20e4c1c8814b07f500560e280008007000c0004013805e0002001c1190bd9000600680150006068c000826b0026004400d40138da603a444a40018006004c0004015801a007c001801500221b4c0e9801d0261005600a801f801a000c00081a30026006e02a86e68027091c2414003801a000c1a780130072023a00ac1450001004e0008003010a22b2005c34f004d001e2c3826900461582001c003001a1b9c000808f000e002c3be86c500fa1924174854314ae22b43d0801502420ffc20384b5017a034407780e3030e0b0a003c007001700cc3a3400785d2150c02880130016001c324801585d21e84359812107fe10fc23085d112ee11e2009c2f703da051a003c28d056a045c3be86c50c62184430d8525011a1eec2fd819108d6) (ReplayFast.packedGroup 3 0x18f4346861113120004003800c800b00040068005005e1b62004c2db094900160098005001e00bc37380010a92000c26587f30ada1ecc21f8223109a1b8a002c003000a00242b58011003600940494009800a002401786e705b6008c26580030342009c05686790445009e0008549004300843714009800a0ad400181b90dc2002408f82d902261d54000879b0a921ae408b81a1099621d428a896510821a04343847f09ea096413987f10c9e0e3c38a89c1065a10e41d58047093100160098004804b046c00181b9023e0144014806507ca179c20a85270265004e00181b9002600bc075801902a9004e2b580030126)) (q (ReplayFast.packedGroup 2 0x4006802f00121b3a001c00f000e0004006802f0006004c2da81c713160bcc2b08001001a000c116845104f1004e000800d000a002c31e84cb0fe5001e000800d003e00040068003000e00bc00985b5038e262c17980170032020a00bc003000200342da802f0aba005a009c00100160032003c001000a) (q (ReplayFast.packedGroup 1 0x2c26585490892053c0568020800f0004006800505b6001c2788013001218f4265896280270004411800c8013000402287a107fe007435f8014800f) (ReplayFast.packedGroup 0 0x1e000c000800d005e0044000800d000600bc00381a1000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2296094 : (runProg 6 (evenMask 217) (s2296094,get4 s2296094 0) p2296094).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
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
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h28 h30 h36 h44 h48 h50 h56 h58 h64 h90 h100 h122 h123 h124
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u56 (R u48 (R u36 Z2028 36) 48) 56)
  have u108 := (R u44 Z2223 44)
  have u43 := (R u48 (R u44 (R u36 Z2228 36) 44) 48)
  have u42 := (R u48 (R u44 (R u36 Z2234 36) 44) 48)
  have u60 := (R u48 (R u44 (R u36 Z2240 36) 44) 48)
  have u12 := (R u48 (R u44 (R u36 Z2241 36) 44) 48)
  have u112 := (R u48 Z2435 48)
  have u114 := (R u50 Z2541 50)
  have u52 := (R u56 (R u50 (R u36 Z2659 36) 50) 56)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2296094 := ⟨⟨⟨⟨⟨(R u1 Z6 1),Z1032,(R u121 Z2096 121),Z3524⟩,⟨(R u71 (R Z333 u69 69) 71),Z1222,(R u57 (R u50 Z2497 50) 57),Z3873⟩,⟨Z615,Z1490,(R Z2855 u120 120),Z3975⟩,⟨(R u65 Z845 65),Z1633,Z3204,Z4101⟩⟩,⟨⟨(R u1 Z39 1),Z1104,(R (R Z2220 u108 108) u123 123),Z3593⟩,⟨Z410,(R u121 Z1276 121),(R Z2641 u123 123),Z3899⟩,⟨Z682,Z1542,(R u57 Z2928 57),Z4000⟩,⟨(R u50 (R u26 Z879 26) 50),(R u101 (R u65 Z1692 65) 101),Z3245,(R Z4145 u43 43)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u7 Z1148 7),(R u48 Z2332 48),Z3756⟩,⟨Z484,(R Z1366 u28 28),Z2753,Z3929⟩,⟨(R u7 Z722 7),Z1565,(R u124 (R (R (R Z3101 u108 108) u122 122) u123 123) 124),(R Z4041 u42 42)⟩,⟨Z945,(R u37 Z1874 37),Z3322,Z945⟩⟩,⟨⟨Z267,(R u56 Z1191 56),Z2382,Z3823⟩,⟨Z545,(R u124 Z1430 124),Z2799,(R (R Z3951 u12 12) u42 42)⟩,⟨(R u48 Z774 48),Z1594,(R u121 Z3143 121),Z4066⟩,⟨Z999,(R u101 Z1936 101),Z3390,Z999⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1054,Z2112,Z3563⟩,⟨(R u71 Z361 71),(R Z1234 u120 120),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3877⟩,⟨Z631,Z1496,(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3982⟩,⟨(R u65 Z853 65),Z1641,(R Z3209 u122 122),(R Z4116 u43 43)⟩⟩,⟨⟨(R u65 Z62 65),Z1115,(R u37 Z2285 37),Z3615⟩,⟨(R u65 Z427 65),(R Z1282 u90 90),(R u124 Z2682 124),Z3905⟩,⟨Z699,(R Z1551 u90 90),(R u121 Z2941 121),Z4007⟩,⟨Z902,Z1712,(R Z3259 u123 123),Z4167⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u71 Z1165 71),(R u48 Z2345 48),Z3764⟩,⟨Z505,Z1381,Z2762,Z3937⟩,⟨(R u71 Z739 71),Z1579,(R u57 Z3106 57),Z4049⟩,⟨Z956,(R u101 Z1892 101),Z3331,Z956⟩⟩,⟨⟨Z285,Z1196,Z2420,Z3827⟩,⟨Z578,(R u124 Z1440 124),(R (R Z2805 u114 114) u120 120),(R Z3959 u12 12)⟩,⟨Z790,Z1600,Z3155,(R Z4071 u43 43)⟩,⟨Z1006,(R u101 Z1940 101),Z3424,Z1006⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1070 u69 69),(R (R Z2166 u108 108) u122 122),Z3570⟩,⟨(R u71 Z368 71),(R u57 (R u26 Z1244 26) 57),Z2594,Z3881⟩,⟨(R Z647 u69 69),Z1528,(R u57 Z2919 57),Z3986⟩,⟨Z864,Z1654,Z3229,Z4129⟩⟩,⟨⟨(R u65 Z68 65),Z1125,(R u101 Z2304 101),Z3619⟩,⟨(R u26 Z457 26),(R (R (R u26 Z1313 26) u30 30) u58 58),(R u37 Z2712 37),Z3909⟩,⟨Z703,Z1555,(R (R (R u121 Z2945 121) u122 122) u123 123),Z4015⟩,⟨Z917,(R (R Z1759 u100 100) u114 114),Z3294,Z917⟩⟩,⟨⟨Z179,(R u71 Z1172 71),Z2372,Z3780⟩,⟨Z523,(R Z1391 u123 123),(R u56 Z2767 56),(R Z3941 u12 12)⟩,⟨(R u71 Z746 71),Z1583,(R u57 Z3116 57),Z4054⟩,⟨Z966,(R u101 (R Z1904 u69 69) 101),Z3341,Z966⟩⟩,⟨⟨Z291,(R u56 Z1200 56),(R Z2430 u112 112),Z3832⟩,⟨(R Z594 u108 108),(R Z1470 u30 30),(R u56 Z2811 56),Z3964⟩,⟨Z801,Z1604,(R (R (R Z3181 u30 30) u58 58) u64 64),(R Z4085 u42 42)⟩,⟨Z1018,(R u37 (R u7 Z1974 7) 37),Z3500,Z1018⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z1097 u30 30),Z2207,Z3577⟩,⟨(R u1 Z389 1),(R u57 Z1251 57),(R Z2619 u52 52),(R Z3895 u12 12)⟩,⟨(R Z675 u30 30),Z1535,(R u57 Z2924 57),(R Z3991 u43 43)⟩,⟨(R u50 (R u26 Z873 26) 50),Z1658,(R Z3234 u64 64),(R Z4135 u42 42)⟩⟩,⟨⟨Z87,Z1129,(R u101 Z2313 101),Z3663⟩,⟨Z473,(R Z1362 u28 28),(R u101 Z2732 101),(R Z3921 u42 42)⟩,⟨(R u7 Z713 7),Z1559,(R (R Z3024 u43 43) u60 60),Z4036⟩,⟨Z935,(R Z1814 u100 100),Z3317,Z935⟩⟩,⟨⟨(R Z190 u100 100),Z1182,(R Z2376 u112 112),Z3787⟩,⟨Z535,Z1426,(R u50 Z2771 50),(R Z3946 u12 12)⟩,⟨Z758,Z1589,(R u121 Z3136 121),Z4060⟩,⟨Z971,(R u37 Z1915 37),Z3384,Z971⟩⟩,⟨⟨(R u71 Z321 71),Z1210,(R (R u48 (R Z2459 u40 40) 48) u64 64),Z3854⟩,⟨(R Z598 u108 108),Z1479,Z2843,Z3969⟩,⟨(R u1 Z814 1),(R (R (R Z1628 u28 28) u30 30) u64 64),Z3187,Z4093⟩,⟨Z1022,(R u101 (R u71 Z2000 71) 101),Z3510,Z1022⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z1046 u5 5),(R u121 Z2100 121),Z3530⟩,⟨(R u7 Z335 7),Z1225,(R u121 Z2525 121),Z3874⟩,⟨(R Z621 u5 5),Z1493,(R Z2856 u120 120),Z3978⟩,⟨(R u65 Z847 65),Z1634,(R Z3205 u122 122),Z4102⟩⟩,⟨⟨(R u1 Z40 1),Z1105,(R (R Z2221 u108 108) u123 123),Z3610⟩,⟨(R u65 Z415 65),(R u121 Z1277 121),(R Z2642 u123 123),Z3900⟩,⟨Z685,Z1546,(R (R u57 Z2929 57) u58 58),Z4001⟩,⟨(R u50 (R u26 Z882 26) 50),(R u101 (R u65 Z1698 65) 101),Z3246,(R Z4146 u43 43)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u7 Z1149 7),(R u48 Z2333 48),Z3757⟩,⟨(R Z487 u90 90),Z1373,(R u56 (R u50 Z2754 50) 56),Z3930⟩,⟨(R u7 Z725 7),Z1566,(R u124 (R (R (R Z3102 u108 108) u122 122) u123 123) 124),(R Z4042 u43 43)⟩,⟨Z947,(R u37 (R Z1888 u5 5) 37),Z3325,Z947⟩⟩,⟨⟨(R Z269 u5 5),Z1193,(R u48 Z2385 48),Z3824⟩,⟨Z574,Z1437,(R (R Z2800 u114 114) u120 120),(R (R Z3952 u12 12) u43 43)⟩,⟨(R u48 Z778 48),Z1595,(R u121 Z3144 121),Z4068⟩,⟨Z1000,(R u101 Z1937 101),Z3397,Z1000⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1058,Z2148,Z3564⟩,⟨(R u71 Z362 71),Z1235,(R (R (R u50 Z2563 50) u52 52) u58 58),Z3878⟩,⟨Z635,Z1497,(R u56 (R (R Z2882 u40 40) u52 52) 56),Z3983⟩,⟨(R u65 Z854 65),Z1642,(R Z3210 u122 122),(R Z4117 u43 43)⟩⟩,⟨⟨(R u65 Z63 65),Z1121,(R u37 Z2291 37),Z3616⟩,⟨Z436,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R Z2696 u100 100) u114 114) u120 120),Z3906⟩,⟨Z700,(R Z1552 u90 90),(R u121 Z2942 121),(R Z4008 u42 42)⟩,⟨(R (R Z912 u90 90) u114 114),(R u50 (R u36 Z1724 36) 50),(R Z3260 u123 123),(R (R Z912 u90 90) u114 114)⟩⟩,⟨⟨Z141,(R u71 Z1167 71),Z2361,Z3775⟩,⟨(R (R Z515 u12 12) u43 43),Z1384,(R u56 (R u50 Z2764 50) 56),Z3938⟩,⟨(R u71 Z740 71),Z1580,(R u57 Z3110 57),Z4050⟩,⟨Z958,(R u101 Z1898 101),Z3333,Z958⟩⟩,⟨⟨Z287,(R u56 Z1197 56),Z2424,Z3828⟩,⟨Z583,(R Z1441 u90 90),Z2806,Z3960⟩,⟨Z795,Z1601,Z3158,Z4074⟩,⟨Z1012,Z1957,Z3443,Z1012⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z1072 u69 69),(R (R Z2167 u108 108) u122 122),Z3572⟩,⟨(R u71 Z369 71),(R u57 (R u26 Z1245 26) 57),(R Z2615 u52 52),Z3882⟩,⟨(R Z651 u69 69),Z1529,(R u57 Z2920 57),Z3988⟩,⟨Z865,Z1655,Z3231,Z4130⟩⟩,⟨⟨(R u65 Z69 65),Z1126,(R u101 Z2307 101),Z3620⟩,⟨(R (R Z462 u12 12) u42 42),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R u37 Z2714 37),Z3910⟩,⟨Z704,Z1556,(R u57 Z3010 57),Z4016⟩,⟨Z919,(R (R Z1761 u100 100) u114 114),(R u124 Z3297 124),Z919⟩⟩,⟨⟨Z181,(R u71 Z1174 71),Z2373,Z3783⟩,⟨Z525,(R Z1392 u123 123),(R u56 Z2768 56),(R Z3943 u12 12)⟩,⟨(R u71 Z748 71),Z1584,(R u57 Z3117 57),Z4055⟩,⟨Z968,Z1905,Z3372,Z968⟩⟩,⟨⟨Z293,(R u56 Z1201 56),(R Z2432 u112 112),Z3833⟩,⟨(R Z595 u108 108),(R Z1472 u30 30),(R u56 Z2813 56),Z3965⟩,⟨(R Z808 u112 112),Z1606,(R (R Z3183 u30 30) u58 58),(R Z4086 u42 42)⟩,⟨Z1019,(R u101 (R u71 Z1988 71) 101),Z3501,Z1019⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z1098 u30 30),Z2214,Z3579⟩,⟨(R u1 Z392 1),(R u57 Z1253 57),Z2621,(R Z3896 u12 12)⟩,⟨(R Z678 u30 30),Z1536,(R u57 Z2925 57),Z3994⟩,⟨(R u26 Z875 26),(R u37 (R u1 Z1666 1) 37),(R Z3235 u64 64),(R Z4138 u42 42)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u7 Z1139 7),(R u101 Z2317 101),Z3665⟩,⟨Z477,(R Z1363 u28 28),(R u101 Z2736 101),(R Z3922 u42 42)⟩,⟨(R u7 Z716 7),Z1560,(R u124 Z3096 124),Z4037⟩,⟨Z940,(R u36 Z1822 36),Z3318,Z940⟩⟩,⟨⟨(R Z191 u100 100),Z1184,(R Z2378 u112 112),Z3789⟩,⟨Z538,(R u124 Z1427 124),(R u50 Z2772 50),(R Z3947 u12 12)⟩,⟨Z761,Z1590,(R u121 Z3137 121),Z4063⟩,⟨(R (R Z992 u28 28) u52 52),(R u101 Z1932 101),Z3385,(R (R Z992 u28 28) u52 52)⟩⟩,⟨⟨(R u71 Z327 71),Z1213,Z2488,Z3861⟩,⟨Z602,Z1485,Z2847,Z3970⟩,⟨(R u1 Z817 1),(R (R (R Z1629 u28 28) u30 30) u64 64),Z3188,Z4094⟩,⟨Z1023,(R (R (R Z2058 u100 100) u112 112) u120 120),Z3512,Z1023⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z1049 u5 5),(R u121 Z2102 121),Z3531⟩,⟨(R u7 Z339 7),(R Z1230 u120 120),(R u121 Z2529 121),Z3875⟩,⟨Z628,Z1494,(R Z2857 u120 120),Z3979⟩,⟨(R u65 Z849 65),Z1636,(R Z3206 u122 122),(R Z4114 u42 42)⟩⟩,⟨⟨(R u1 Z43 1),Z1107,Z2276,Z3613⟩,⟨(R u65 Z421 65),(R u121 Z1279 121),(R Z2644 u123 123),Z3901⟩,⟨Z694,(R Z1547 u90 90),(R u121 Z2939 121),Z4002⟩,⟨(R u50 (R u26 Z884 26) 50),(R u101 (R u65 Z1703 65) 101),Z3247,Z4160⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u71 Z1161 71),Z2339,Z3762⟩,⟨(R Z490 u90 90),Z1378,(R u56 Z2755 56),Z3935⟩,⟨(R u71 Z733 71),Z1568,(R u124 (R (R Z3103 u108 108) u123 123) 124),Z4045⟩,⟨Z948,(R u101 Z1890 101),Z3327,Z948⟩⟩,⟨⟨(R Z270 u5 5),Z1194,(R u48 Z2392 48),Z3825⟩,⟨Z575,(R u124 Z1438 124),(R (R Z2801 u114 114) u120 120),(R Z3955 u12 12)⟩,⟨Z785,Z1597,(R u121 Z3149 121),Z4069⟩,⟨Z1002,(R u101 Z1938 101),Z3401,Z1002⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1060,Z2161,Z3566⟩,⟨(R u71 Z365 71),(R u57 (R u26 Z1239 26) 57),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3879⟩,⟨Z637,Z1498,(R (R u56 (R (R Z2884 u40 40) u52 52) 56) u64 64),Z3984⟩,⟨(R u65 Z856 65),Z1647,Z3211,Z4122⟩⟩,⟨⟨(R u65 Z64 65),Z1123,(R u37 Z2294 37),Z3617⟩,⟨Z440,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z2700,Z3907⟩,⟨Z701,Z1553,(R u121 Z2943 121),(R Z4009 u43 43)⟩,⟨(R (R Z914 u90 90) u114 114),(R u50 (R u36 Z1728 36) 50),(R Z3263 u123 123),(R (R Z914 u90 90) u114 114)⟩⟩,⟨⟨(R u36 Z160 36),(R u71 Z1169 71),Z2362,Z3776⟩,⟨Z520,(R Z1389 u123 123),(R u56 (R u50 Z2765 50) 56),(R Z3939 u12 12)⟩,⟨(R u71 Z742 71),Z1581,(R u57 Z3111 57),Z4051⟩,⟨Z961,(R u101 Z1899 101),Z3335,Z961⟩⟩,⟨⟨Z289,(R u56 Z1198 56),Z2427,Z3829⟩,⟨Z586,Z1447,(R u56 Z2807 56),Z3961⟩,⟨Z796,Z1602,(R (R Z3179 u58 58) u64 64),Z4077⟩,⟨Z1015,(R u37 (R u7 Z1971 7) 37),Z3449,Z1015⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1075 u69 69),(R Z2168 u122 122),Z3574⟩,⟨Z386,(R u57 Z1248 57),(R Z2616 u52 52),Z3883⟩,⟨Z652,Z1530,(R u57 Z2922 57),Z3989⟩,⟨(R u26 Z866 26),Z1656,(R Z3232 u64 64),Z4131⟩⟩,⟨⟨(R u65 Z70 65),Z1127,(R u101 Z2310 101),Z3653⟩,⟨Z467,Z1341,(R u37 Z2716 37),Z3914⟩,⟨Z705,Z1557,(R u57 Z3012 57),Z4034⟩,⟨Z922,Z1765,(R u124 Z3303 124),Z922⟩⟩,⟨⟨Z184,(R u71 Z1175 71),Z2374,Z3784⟩,⟨Z526,(R Z1393 u123 123),(R u56 Z2769 56),(R Z3944 u12 12)⟩,⟨(R u71 Z749 71),Z1585,(R u57 Z3118 57),(R Z4056 u42 42)⟩,⟨Z969,(R u37 Z1912 37),Z3373,Z969⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u56 Z1202 56),(R Z2433 u112 112),Z3837⟩,⟨(R Z596 u108 108),Z1474,(R u56 Z2815 56),Z3966⟩,⟨(R Z809 u112 112),Z1614,(R (R (R Z3184 u30 30) u58 58) u64 64),(R Z4087 u43 43)⟩,⟨Z1020,(R u101 (R u71 Z1997 71) 101),Z3505,Z1020⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z1102 u30 30),(R (R Z2217 u108 108) u123 123),Z3589⟩,⟨(R u1 Z396 1),(R u57 Z1254 57),Z2626,Z3897⟩,⟨Z679,Z1540,(R u57 Z2926 57),Z3997⟩,⟨(R u50 Z877 50),(R u37 (R u1 Z1677 1) 37),(R Z3236 u64 64),(R Z4139 u42 42)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u7 Z1145 7),Z2325,Z3670⟩,⟨Z479,(R Z1364 u28 28),(R u101 Z2742 101),(R Z3923 u43 43)⟩,⟨(R u7 Z719 7),Z1562,(R u124 (R (R (R Z3099 u108 108) u122 122) u123 123) 124),Z4039⟩,⟨Z943,(R u44 (R u36 Z1833 36) 44),Z3319,Z943⟩⟩,⟨⟨Z261,Z1187,(R Z2379 u112 112),Z3792⟩,⟨Z540,Z1428,Z2773,(R Z3949 u12 12)⟩,⟨(R u48 Z768 48),Z1591,(R u121 Z3138 121),Z4064⟩,⟨(R (R Z994 u28 28) u52 52),(R u101 Z1933 101),Z3386,(R (R Z994 u28 28) u52 52)⟩⟩,⟨⟨(R u71 Z328 71),Z1219,(R u57 (R u50 Z2490 50) 57),Z3866⟩,⟨Z605,Z1487,Z2850,(R Z3971 u42 42)⟩,⟨(R u65 Z840 65),(R (R Z1631 u28 28) u64 64),Z3198,Z4099⟩,⟨Z1025,Z2064,Z3515,Z1025⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1051,(R u121 Z2106 121),Z3534⟩,⟨(R Z360 u40 40),(R Z1233 u120 120),(R u121 Z2532 121),Z3876⟩,⟨Z629,Z1495,(R (R u56 (R (R Z2880 u40 40) u52 52) 56) u64 64),Z3980⟩,⟨(R u65 Z851 65),Z1638,(R Z3207 u122 122),(R Z4115 u42 42)⟩⟩,⟨⟨(R u1 Z44 1),Z1109,(R u37 Z2281 37),Z3614⟩,⟨(R u65 Z424 65),(R u121 Z1280 121),(R Z2646 u123 123),Z3902⟩,⟨Z698,(R Z1549 u90 90),(R u121 Z2940 121),Z4004⟩,⟨Z891,(R u101 (R u65 Z1704 65) 101),(R Z3258 u123 123),Z4161⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u71 Z1163 71),(R u48 Z2343 48),Z3763⟩,⟨Z493,Z1379,(R u50 Z2760 50),Z3936⟩,⟨(R u71 Z736 71),Z1569,Z3105,Z4048⟩,⟨Z952,(R u101 Z1891 101),Z3328,Z952⟩⟩,⟨⟨Z284,(R u56 Z1195 56),(R Z2408 u43 43),Z3826⟩,⟨Z577,(R u124 Z1439 124),(R (R Z2802 u114 114) u120 120),(R Z3958 u12 12)⟩,⟨Z787,Z1598,(R u121 Z3150 121),(R Z4070 u42 42)⟩,⟨Z1003,(R u101 Z1939 101),Z3412,Z1003⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1064,(R (R Z2164 u108 108) u122 122),Z3568⟩,⟨(R u71 Z366 71),(R u57 (R u26 Z1242 26) 57),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3880⟩,⟨Z644,Z1499,(R (R u56 (R (R Z2885 u40 40) u52 52) 56) u64 64),Z3985⟩,⟨Z859,Z1653,Z3225,Z4128⟩⟩,⟨⟨(R u65 Z65 65),Z1124,Z2299,Z3618⟩,⟨(R u26 Z446 26),(R (R (R u26 Z1312 26) u28 28) u58 58),(R u37 Z2710 37),Z3908⟩,⟨Z702,Z1554,(R u121 Z2944 121),Z4012⟩,⟨(R (R Z916 u90 90) u114 114),Z1756,(R u124 Z3291 124),(R (R Z916 u90 90) u114 114)⟩⟩,⟨⟨Z178,(R u71 Z1171 71),Z2365,Z3778⟩,⟨Z522,(R Z1390 u123 123),(R u56 (R u50 Z2766 50) 56),(R Z3940 u12 12)⟩,⟨(R u71 Z745 71),Z1582,(R u57 Z3112 57),Z4052⟩,⟨Z964,(R u101 Z1901 101),Z3339,Z964⟩⟩,⟨⟨Z290,Z1199,(R Z2429 u112 112),Z3830⟩,⟨Z593,(R Z1469 u30 30),(R u56 Z2808 56),Z3963⟩,⟨Z798,Z1603,(R (R (R Z3180 u30 30) u58 58) u64 64),Z4078⟩,⟨Z1017,(R u37 (R u7 Z1973 7) 37),Z3458,Z1017⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1076,(R (R Z2169 u108 108) u122 122),Z3575⟩,⟨Z387,(R u57 Z1250 57),(R Z2618 u52 52),Z3886⟩,⟨Z659,Z1534,(R u57 Z2923 57),(R Z3990 u42 42)⟩,⟨(R u50 Z868 50),Z1657,(R Z3233 u64 64),(R (R Z4132 u42 42) u43 43)⟩⟩,⟨⟨(R u65 Z71 65),Z1128,(R u101 Z2311 101),Z3661⟩,⟨Z470,Z1359,(R u101 Z2729 101),Z3920⟩,⟨(R u7 Z707 7),Z1558,(R u57 Z3014 57),Z4035⟩,⟨Z926,(R Z1813 u100 100),(R (R Z3314 u112 112) u120 120),Z926⟩⟩,⟨⟨(R Z189 u100 100),Z1177,Z2375,Z3786⟩,⟨Z529,Z1425,(R u50 Z2770 50),(R Z3945 u12 12)⟩,⟨(R u71 Z751 71),Z1588,(R u121 Z3132 121),(R Z4057 u43 43)⟩,⟨Z970,(R u37 Z1913 37),Z3382,Z970⟩⟩,⟨⟨(R u71 Z320 71),Z1209,(R u48 Z2439 48),Z3853⟩,⟨(R Z597 u108 108),Z1475,Z2832,Z3967⟩,⟨Z811,(R (R Z1627 u28 28) u30 30),Z3186,(R Z4088 u43 43)⟩,⟨Z1021,(R u101 (R u71 Z1999 71) 101),Z3509,Z1021⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1103,(R (R Z2219 u108 108) u123 123),Z3591⟩,⟨(R u1 Z398 1),(R u121 Z1274 121),Z2630,Z3898⟩,⟨Z680,Z1541,(R u57 Z2927 57),Z3998⟩,⟨(R u26 Z878 26),(R u37 (R u1 Z1678 1) 37),Z3240,(R Z4142 u43 43)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u7 Z1146 7),Z2329,Z3733⟩,⟨Z481,(R Z1365 u28 28),Z2748,(R Z3924 u43 43)⟩,⟨(R u7 Z720 7),Z1563,(R u124 (R (R Z3100 u122 122) u123 123) 124),Z4040⟩,⟨Z944,(R (R (R u36 Z1841 36) u40 40) u52 52),Z3321,Z944⟩⟩,⟨⟨Z264,(R u56 Z1189 56),(R Z2381 u112 112),Z3820⟩,⟨Z541,(R u124 Z1429 124),Z2788,(R Z3950 u12 12)⟩,⟨Z772,Z1592,(R u121 Z3142 121),Z4065⟩,⟨(R (R Z996 u28 28) u52 52),(R u101 Z1934 101),Z3388,(R (R Z996 u28 28) u52 52)⟩⟩,⟨⟨(R u71 Z330 71),Z1220,(R u57 (R u50 Z2493 50) 57),Z3868⟩,⟨Z609,Z1489,(R Z2853 u120 120),(R Z3972 u43 43)⟩,⟨(R u65 Z843 65),(R (R (R Z1632 u28 28) u30 30) u64 64),Z3199,Z4100⟩,⟨Z1028,(R u121 Z2093 121),Z3519,Z1028⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2296094 ok2296094)
