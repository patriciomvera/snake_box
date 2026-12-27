import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2478501 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 12483354682) (lf 286725) (lf 286725)) (lf 96768366002312) (lf 1794243) (lf 4501501009324950700074)) (node (node (lf 1187857) (lf 138549740404776) (lf 1187857) (lf 1187857)) (lf 35737416572945) (lf 50583239802948) (lf 140203907735727)) (node (node (lf 88520954929301) (lf 1597519) (lf 88520954929301) (lf 88520954929301)) (lf 16711622825) (lf 53332555817045) (lf 17114833147)) (node (node (lf 4362346521) (lf 125359358771296) (lf 4362346521) (lf 4362346521)) (lf 35738356260897) (lf 123709890896033) (lf 3227927))) (node (node (node (lf 2483200005) (lf 15033491552) (lf 2483200005) (lf 2483200005)) (lf 1053944579064430763) (lf 14832771277) (lf 68727060930637)) (node (node (lf 1543675923) (lf 12483739706) (lf 1543675923) (lf 1543675923)) (lf 106114751766673) (lf 990909030104334484) (lf 132507057660081)) (node (node (lf 120409073868947) (lf 16912449603) (lf 120409073868947) (lf 120409073868947)) (lf 1126004372998078634) (lf 123709890978005) (lf 139105067180253)) (node (node (lf 864779649745617040) (lf 138554572243056) (lf 864779649745617040) (lf 864779649745617040)) (lf 565315) (lf 59930162274341) (lf 3244351))) (node (node (node (lf 40134925950981) (lf 102264782405656) (lf 40134925950981) (lf 40134925950981)) (lf 129753983303820) (lf 1827023) (lf 139104396091621)) (node (node (lf 5704425491) (lf 105565599039546) (lf 5704425491) (lf 5704425491)) (lf 12550856883) (lf 123709622509781) (lf 2023603)) (node (node (lf 270233571573268492) (lf 14228774996) (lf 270233571573268492) (lf 270233571573268492)) (lf 35738356244527) (lf 69825498701911) (lf 140204310388927)) (node (lf 24741763391493) (lf 97926681079912863791333380) (lf 135255904018630) (lf 3342667))) (node (node (node (lf 385041) (lf 94569274638376) (lf 385041) (lf 385041)) (lf 12819226791) (lf 1008921229322190992) (lf 62129856929895)) (node (node (lf 118207768879251) (lf 13087801408) (lf 118207768879251) (lf 118207768879251)) (lf 9076626847213796245654) (lf 6241869907) (lf 2039929)) (node (node (lf 12819112095) (lf 17047347326) (lf 12819112095) (lf 12819112095)) (lf 140200686117047) (lf 140202699579551) (lf 3326211)) (node (lf 127005875298467) (lf 57729259970569) (lf 62129454227529) (lf 3211631)))) (node (node (node (node (lf 1204359) (lf 1597447) (lf 1204359) (lf 1204359)) (lf 1400875) (lf 1679437) (lf 16040943787)) (node (node (lf 3288604689) (lf 105564659515436) (lf 3288604689) (lf 3288604689)) (lf 91880723694654925561987088) (lf 50583239688212) (lf 9372026984762365821102)) (node (node (lf 119309428007061) (lf 14362001475) (lf 119309428007061) (lf 119309428007061)) (lf 136902151184537) (lf 6241869909) (lf 17114816747)) (node (node (lf 6510092321) (lf 138553498501216) (lf 6510092321) (lf 6510092321)) (lf 292768064666468384) (lf 1013431976714698912) (lf 3277083))) (node (node (node (lf 1105927) (lf 15436144742) (lf 1105927) (lf 1105927)) (lf 24741897609229) (lf 15906480325) (lf 68726792429613)) (node (node (lf 1812127763) (lf 1491016) (lf 1812127763) (lf 1812127763)) (lf 132504104607913) (lf 52232641372183) (lf 1085498367919390896)) (node (node (lf 981886983952621714) (lf 647240) (lf 981886983952621714) (lf 981886983952621714)) (lf 9224227823600260169882) (lf 139103322218709) (lf 139105000063196)) (node (node (lf 1335331) (lf 139654889193596) (lf 1335331) (lf 1335331)) (lf 1614019) (lf 486445941139210276) (lf 3178821))) (node (node (node (lf 40134926082057) (lf 10201137176) (lf 40134926082057) (lf 40134926082057)) (lf 7449485359) (lf 62127843418185) (lf 139104396091565)) (node (node (lf 5704425477) (lf 12482895930) (lf 5704425477) (lf 5704425477)) (lf 12550824083) (lf 123709622509721) (lf 137455463973042)) (node (node (lf 414364152811913228) (lf 15034081376) (lf 414364152811913228) (lf 414364152811913228)) (lf 69823350956063) (lf 52232909938719) (lf 1148555360443678910)) (node (lf 1368103) (lf 125358017388738) (lf 1108016365720617126) (lf 3342673))) (node (node (node (lf 647215) (lf 11274838056) (lf 647215) (lf 647215)) (lf 26941189365801) (lf 5704933395) (lf 69826572574767)) (node (node (lf 118209782145171) (lf 116561118134336) (lf 118209782145171) (lf 118209782145171)) (lf 12416639145) (lf 4501428942933745877018) (lf 136905708208312)) (node (node (lf 14966579355) (lf 126458065109076) (lf 14966579355) (lf 14966579355)) (lf 105015911309471) (lf 1843297) (lf 3227913)) (node (lf 8486322024707295297670) (lf 468418346611146760) (lf 57731139051561) (lf 3342703)))) (node (node (node (node (lf 1597603) (lf 1105992) (lf 1597603) (lf 1597603)) (lf 96218878664867) (lf 5436448781) (lf 68727060930667)) (node (node (lf 14026940557) (lf 116559775957036) (lf 14026940557) (lf 14026940557)) (lf 106114751783085) (lf 117112149942421) (lf 62129856946225)) (node (node (lf 7969822190145161576584) (lf 15301640259) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 34638576115739) (lf 6510321749) (lf 16846119099)) (node (node (lf 53330676293649) (lf 136354743648356) (lf 53330676293649) (lf 53330676293649)) (lf 106115288670369) (lf 7181475939) (lf 3326247))) (node (node (node (lf 581639) (lf 16644104312) (lf 581639) (lf 581639)) (lf 59927477755949) (lf 15906480269) (lf 110016824881924623630434348)) (node (node (lf 10403094675) (lf 14362787926) (lf 10403094675) (lf 10403094675)) (lf 8855301943827497287824) (lf 51682885550102) (lf 1007699)) (node (node (lf 6241345549) (lf 15033172040) (lf 6241345549) (lf 6241345549)) (lf 4094124077) (lf 1008927827197329612) (lf 69827243663423)) (node (lf 3422871587) (lf 46734412161093) (lf 1876164) (lf 3211591))) (node (node (node (lf 92919001391241) (lf 117657945423896) (lf 92919001391241) (lf 92919001391241)) (lf 7449600047) (lf 62127843385361) (lf 130307497500845)) (node (node (lf 116558434312338) (lf 123157785346106) (lf 116558434312338) (lf 116558434312338)) (lf 1458324) (lf 136903762026649) (lf 16712130743)) (node (node (lf 4228128799) (lf 15436734566) (lf 4228128799) (lf 4228128799)) (lf 11732696719620923834398) (lf 105785658223678075989245982) (lf 9408965512754617893054)) (node (lf 10847144907794660253702) (lf 98531217785703672605851654) (lf 57731273498665) (lf 3318163))) (node (node (node (lf 1433745) (lf 13892911144) (lf 1433745) (lf 1433745)) (lf 62125695688745) (lf 14698586323) (lf 110620845065368920025317422)) (node (node (lf 7896026205551489900678) (lf 126456722931776) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 106115288719513) (lf 14832853147) (lf 8389615723)) (node (node (lf 1318945) (lf 139652204838996) (lf 1318945) (lf 1318945)) (lf 140200551833775) (lf 53332488618016) (lf 3326221)) (node (lf 26940786647049) (lf 876635) (lf 66527500509225) (lf 10200743943)))) (node (node (node (node (lf 2483101701) (lf 14228185172) (lf 2483101701) (lf 2483101701)) (lf 129205167038635) (lf 7315628109) (lf 68726792478765)) (node (node (lf 11879587985) (lf 131952938975276) (lf 11879587985) (lf 11879587985)) (lf 132504104607919) (lf 121510330671253) (lf 508967238012370992)) (node (node (lf 3959644179) (lf 16107044931) (lf 3959644179) (lf 3959644179)) (lf 4501284810151336165402) (lf 68725718556749) (lf 68727664902204)) (node (node (lf 106113677861009) (lf 136354877866086) (lf 106113677861009) (lf 106113677861009)) (lf 106115624206496) (lf 7181459491) (lf 3326257))) (node (node (node (lf 1630343) (lf 17046757502) (lf 1630343) (lf 1630343)) (lf 130304007577771) (lf 778319) (lf 132507057873069)) (node (node (lf 7748434236364146507923) (lf 16107618416) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1499315) (lf 9076798002144061571222) (lf 679987)) (node (node (lf 6241394701) (lf 16643981384) (lf 6241394701) (lf 6241394701)) (lf 68723839311917) (lf 1826911) (lf 69827176546366)) (node (lf 97867944738979) (lf 55530236715013) (lf 495453140528414790) (lf 3195211))) (node (node (node (lf 3020005381) (lf 131951596797976) (lf 3020005381) (lf 3020005381)) (lf 16040468655) (lf 101553901350691461298487312) (lf 9298240007368015970476)) (node (node (lf 47830836387863) (lf 136351925076026) (lf 47830836387863) (lf 47830836387863)) (lf 101717107859607) (lf 1117015867454570648) (lf 16577781975)) (node (node (lf 6375596055) (lf 16644694136) (lf 6375596055) (lf 6375596055)) (lf 106115691405471) (lf 140202833862871) (lf 3219847)) (node (lf 100617059377319) (lf 8486466157489704943750) (lf 66527500755017) (lf 3195245))) (node (node (node (lf 1433759) (lf 125355600674856) (lf 1433759) (lf 1433759)) (lf 62125695672361) (lf 14698569875) (lf 140203907735787)) (node (node (lf 17593863946260) (lf 139650862661696) (lf 17593863946260) (lf 17593863946260)) (lf 12953526441) (lf 14698569883) (lf 8523833435)) (node (node (lf 35736342749209) (lf 131955757547606) (lf 35736342749209) (lf 35736342749209)) (lf 9371810785588483047582) (lf 123710025179345) (lf 3260687)) (node (lf 468400752277356552) (lf 1794253) (lf 7315742763) (lf 11543830572))))) (node (node (node (node (node (lf 286739) (lf 12885426183) (lf 286739) (lf 286739)) (lf 101166412513416) (lf 1925315) (lf 16040960235)) (node (node (lf 1140957193) (lf 139649252048936) (lf 1140957193) (lf 1140957193)) (lf 62126769446953) (lf 50583239802900) (lf 140203773485287)) (node (node (lf 88520954929289) (lf 1695939) (lf 88520954929289) (lf 88520954929289)) (lf 16711622809) (lf 68725987057755) (lf 16980599019)) (node (node (lf 6509830169) (lf 126458870415456) (lf 6509830169) (lf 6509830169)) (lf 292768064666468384) (lf 1013431976714764496) (lf 3277079))) (node (node (node (lf 4630683653) (lf 15301640199) (lf 4630683653) (lf 4630683653)) (lf 1053944579064422562) (lf 15906513101) (lf 68727060930605)) (node (node (lf 1812111379) (lf 12886392896) (lf 1812111379) (lf 1812111379)) (lf 132504104607917) (lf 990910679573102740) (lf 132507124990160)) (node (node (lf 102265185853586) (lf 16913031292) (lf 102265185853586) (lf 102265185853586)) (lf 1126004372998078618) (lf 139103322218715) (lf 139105000063196)) (node (node (lf 1008894837821472912) (lf 139654083887216) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 581699) (lf 486445941139456068) (lf 3277119))) (node (node (node (lf 22541666230281) (lf 105563317338136) (lf 22541666230281) (lf 22541666230281)) (lf 129754184654988) (lf 1958095) (lf 132507057823949)) (node (node (lf 1677893637) (lf 12482797626) (lf 1677893637) (lf 1677893637)) (lf 12282388643) (lf 136903762043093) (lf 2056403)) (node (node (lf 414348759649124364) (lf 14362001487) (lf 414348759649124364) (lf 414348759649124364)) (lf 35738356244511) (lf 53332690001951) (lf 140204310257855)) (node (lf 55528357437477) (lf 97926681115943859833552900) (lf 135255904018598) (lf 3178833))) (node (node (node (lf 647185) (lf 12215189544) (lf 647185) (lf 647185)) (lf 16040452263) (lf 1728595) (lf 69826572574827)) (node (node (lf 100615985504407) (lf 12885491776) (lf 100615985504407) (lf 100615985504407)) (lf 9076653869361651826838) (lf 8255152219) (lf 16712122584)) (node (node (lf 14966595743) (lf 117661971955796) (lf 14966595743) (lf 14966595743)) (lf 140200686117039) (lf 8265145767599913156766) (lf 3350935)) (node (lf 127005875364007) (lf 468418346611163204) (lf 62129454227497) (lf 3244399)))) (node (node (node (node (lf 1335431) (lf 1105987) (lf 1335431) (lf 1335431)) (lf 32438613270563) (lf 5436448837) (lf 1126030764565946538)) (node (node (lf 5436088337) (lf 13087637548) (lf 5436088337) (lf 5436088337)) (lf 91882494582086001678942224) (lf 119311307530437) (lf 9372022478413690945710)) (node (node (lf 6789122479188201341064) (lf 14362894422) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 136901614182553) (lf 8389369947) (lf 17114816731)) (node (node (lf 35736342700049) (lf 139653010145376) (lf 35736342700049) (lf 35736342700049)) (lf 35738289045536) (lf 1013431976446263456) (lf 3211559))) (node (node (node (lf 73735) (lf 16107044871) (lf 73735) (lf 73735)) (lf 33538393350181) (lf 13758931085) (lf 59930162339885)) (node (node (lf 5570224147) (lf 1491023) (lf 5570224147) (lf 5570224147)) (lf 132503030800529) (lf 51682885648454) (lf 132507124760752)) (node (node (lf 2214813717) (lf 1695816) (lf 2214813717) (lf 2214813717)) (lf 35738222026797) (lf 139103322218701) (lf 16980476124)) (node (lf 2617548835) (lf 1630403) (lf 15839568068) (lf 3195205))) (node (node (node (lf 79790579942186610048679940) (lf 10201194520) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 7449468971) (lf 62128917192781) (lf 132507057627309)) (node (node (lf 10268876947) (lf 13893058618) (lf 10268876947) (lf 10268876947)) (lf 1507506) (lf 136903762043033) (lf 17114800375)) (node (node (lf 414364153214566412) (lf 15301640271) (lf 414364153214566412) (lf 414364153214566412)) (lf 69823216705583) (lf 69825364418591) (lf 1148555360443547838)) (node (lf 56627600613411) (lf 1630279) (lf 62129454243941) (lf 3211615))) (node (node (node (lf 9961593105864873607174) (lf 13087604776) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 35737416622125) (lf 6107619411) (lf 69826438324327)) (node (node (lf 118209782210711) (lf 117660629778496) (lf 118209782210711) (lf 118209782210711)) (lf 12416639129) (lf 14967087323) (lf 16711876792)) (node (node (lf 12819095703) (lf 131955623329876) (lf 12819095703) (lf 12819095703)) (lf 140200551866551) (lf 53332622934096) (lf 3326217)) (node (lf 1384489) (lf 647245) (lf 66528037642313) (lf 3252619)))) (node (node (node (node (lf 106663500726406) (lf 1105999) (lf 106663500726406) (lf 106663500726406)) (lf 102816082665643) (lf 6241755205) (lf 62129722712109)) (node (node (lf 10805715081) (lf 117659287601196) (lf 10805715081) (lf 10805715081)) (lf 132503030849709) (lf 121510599237829) (lf 62129856716849)) (node (node (lf 7969822190145161560200) (lf 15302418532) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 2287666513556575436826) (lf 68725987057741) (lf 2072701)) (node (node (lf 106113677910169) (lf 138553766936676) (lf 106113677910169) (lf 106113677910169)) (lf 869299194036617376) (lf 6778806307) (lf 3195179))) (node (node (node (lf 1122439) (lf 16912449543) (lf 1122439) (lf 1122439)) (lf 59927477723173) (lf 1695823) (lf 110016824868412175078228012)) (node (node (lf 10403111059) (lf 15033876576) (lf 10403111059) (lf 10403111059)) (lf 3959840803) (lf 122610110881991) (lf 1007667)) (node (node (lf 2214764557) (lf 15301640264) (lf 2214764557) (lf 2214764557)) (lf 68723570860077) (lf 1135030266232520916) (lf 69827243532351)) (node (lf 3615787041520735256611) (lf 55530505183301) (lf 15839568068) (lf 3227975))) (node (node (node (lf 83572548509830) (lf 123155503644696) (lf 83572548509830) (lf 83572548509830)) (lf 11879702699) (lf 62128917192721) (lf 139104127393965)) (node (node (lf 1237015) (lf 125356808634426) (lf 1237015) (lf 1237015)) (lf 1507476) (lf 136904298930329) (lf 17114783975)) (node (node (lf 6375612447) (lf 16107044943) (lf 6375612447) (lf 6375612447)) (lf 11732696719070832476190) (lf 123710025195735) (lf 3162371)) (node (lf 10847144907794593103878) (lf 98531217821735768159698950) (lf 66528037642343) (lf 3342687))) (node (node (node (lf 1695889) (lf 116559507521576) (lf 1695889) (lf 1695889)) (lf 62126769446959) (lf 14295916691) (lf 110621361578709332567638062)) (node (node (lf 7896026205551422750854) (lf 131954281152576) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 136902151184567) (lf 14967070931) (lf 8389615707)) (node (node (lf 2214846489) (lf 123159664394326) (lf 2214846489) (lf 2214846489)) (lf 140200551833759) (lf 123710025212121) (lf 3162383)) (node (lf 468400752277372964) (lf 12175328519692063703106) (lf 1925227) (lf 10201653272)))) (node (node (node (node (lf 4630585349) (lf 14362001415) (lf 4630585349) (lf 4630585349)) (lf 102816082649251) (lf 7315496973) (lf 68727060930661)) (node (node (lf 14027071633) (lf 136350985551916) (lf 14027071633) (lf 14027071633)) (lf 106114751766697) (lf 990910679573217476) (lf 508966138500743216)) (node (node (lf 6107389979) (lf 16107724912) (lf 6107389979) (lf 6107389979)) (lf 4501275802401721630746) (lf 6241820749) (lf 68727664771132)) (node (node (lf 123705863905425) (lf 138553901154406) (lf 123705863905425) (lf 123705863905425)) (lf 869299194036617376) (lf 106993846205060452603936802) (lf 3195187))) (node (node (node (lf 1122313) (lf 92369177608216) (lf 1122313) (lf 1122313)) (lf 96768634470540) (lf 909391) (lf 139104127639781)) (node (node (lf 1220629) (lf 16644489336) (lf 1220629) (lf 1220629)) (lf 1532083) (lf 9076770979996205891734) (lf 67076786634802)) (node (node (lf 6241624097) (lf 16912449608) (lf 6241624097) (lf 6241624097)) (lf 8389140541) (lf 53332690034775) (lf 69827176415294)) (node (lf 24741763391523) (lf 55531042086981) (lf 495453140528414758) (lf 3244363))) (node (node (node (lf 5167751181) (lf 136349643374616) (lf 5167751181) (lf 5167751181)) (lf 11745452199) (lf 132506252353741) (lf 9298226494919463764140)) (node (node (lf 10256524826167014998022) (lf 138550948364346) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 7010591510958326464662) (lf 1117015867454554264) (lf 16577781943)) (node (node (lf 6375858207) (lf 16912449615) (lf 6375858207) (lf 6375858207)) (lf 140200686117051) (lf 123710025162911) (lf 3227907)) (node (lf 127005338443943) (lf 44535120453701) (lf 66527500754985) (lf 3309933))) (node (node (node (lf 1695903) (lf 126455112319016) (lf 1695903) (lf 1695903)) (lf 35737416605713) (lf 8043744303020015894674) (lf 132507192090799)) (node (node (lf 13745371906056) (lf 589891) (lf 13745371906056) (lf 13745371906056)) (lf 12953526425) (lf 16846119067) (lf 8523833403)) (node (node (lf 53328528793625) (lf 136353804124246) (lf 53328528793625) (lf 53328528793625)) (lf 9371806279240076607646) (lf 123710025113761) (lf 3293455)) (node (lf 101716705222823) (lf 1925325) (lf 7449960547) (lf 1490951))))) (node (node (node (node (node (lf 548899) (lf 12886007872) (lf 548899) (lf 548899)) (lf 828759099802173576) (lf 1925339) (lf 16846266603)) (node (node (lf 3288473609) (lf 12215222316) (lf 3288473609) (lf 3288473609)) (lf 62125695639569) (lf 46734747664404) (lf 140203773452463)) (node (node (lf 101715631349911) (lf 14227767363) (lf 101715631349911) (lf 101715631349911)) (lf 106115288604825) (lf 6510321755) (lf 16980599003)) (node (node (lf 4362346513) (lf 131956428636256) (lf 4362346513) (lf 4362346513)) (lf 35738289143856) (lf 8302034753247350751392) (lf 3326231))) (node (node (node (lf 4630814725) (lf 15301927012) (lf 4630814725) (lf 4630814725)) (lf 1417261) (lf 14027432077) (lf 62129722466349)) (node (node (lf 3422724115) (lf 1491011) (lf 3422724115) (lf 3422724115)) (lf 132503030833297) (lf 1761367) (lf 132507124990128)) (node (node (lf 119857371898002) (lf 17046683715) (lf 119857371898002) (lf 119857371898002)) (lf 1126004372998013082) (lf 139103053766869) (lf 16980590828)) (node (node (lf 1008911880453079192) (lf 138555109113976) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 680003) (lf 486445941139456036) (lf 3309887))) (node (node (node (lf 40133852274697) (lf 10201096216) (lf 40133852274697) (lf 40133852274697)) (lf 3288719399) (lf 1712209) (lf 132507057823917)) (node (node (lf 5704458261) (lf 13087752250) (lf 5704458261) (lf 5704458261)) (lf 12282388627) (lf 119311441764505) (lf 2056371)) (node (node (lf 414364153214615572) (lf 14362992726) (lf 414364153214615572) (lf 414364153214615572)) (lf 69823350956091) (lf 69825498701855) (lf 140203773386943)) (node (lf 55528088969221) (lf 125908377247941) (lf 130857387475110) (lf 3211601))) (node (node (node (lf 253959) (lf 102265856147496) (lf 253959) (lf 253959)) (lf 16040583343) (lf 5839167571) (lf 69826572574823)) (node (node (lf 118208171548823) (lf 12885549120) (lf 118208171548823) (lf 118208171548823)) (lf 9076653868811560468630) (lf 6376087579) (lf 16712122552)) (node (node (lf 10671579287) (lf 123159530176596) (lf 10671579287) (lf 10671579287)) (lf 140200686117023) (lf 9371954918371161129118) (lf 3178761)) (node (lf 6715398561535624495238) (lf 468414498119122952) (lf 66527500738633) (lf 3285391)))) (node (node (node (node (lf 1335443) (lf 1597575) (lf 1335443) (lf 1335443)) (lf 58827831877675) (lf 6241787981) (lf 1941613)) (node (node (lf 5436219409) (lf 11543314476) (lf 5436219409) (lf 5436219409)) (lf 91882494649641645491191824) (lf 119311307530389) (lf 1974385)) (node (node (lf 7969822190145161576596) (lf 15033172035) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 9150449853405433495704) (lf 53332555767885) (lf 17114816699)) (node (node (lf 53328528744465) (lf 126459138850916) (lf 53328528744465) (lf 53328528744465)) (lf 35738154827808) (lf 1013430876934635680) (lf 3227943))) (node (node (node (lf 188423) (lf 16107233392) (lf 188423) (lf 188423)) (lf 26941055082509) (lf 15906611405) (lf 68726792233005)) (node (node (lf 3025491222364862709779) (lf 1695926) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 132504104607889) (lf 51682885648406) (lf 132506990543024)) (node (node (lf 6241394715) (lf 14227767368) (lf 6241394715) (lf 6241394715)) (lf 4362575931) (lf 139103053717709) (lf 2089087)) (node (lf 2885984291) (lf 1728707) (lf 1933541) (lf 3227973))) (node (node (node (lf 79791760533807327459983364) (lf 13892780056) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 4228243495) (lf 62128917192777) (lf 139104127590605)) (node (node (lf 14295408787) (lf 116560715481146) (lf 14295408787) (lf 14295408787)) (lf 12349489300) (lf 136904298930389) (lf 16712130791)) (node (node (lf 1302559) (lf 15302516836) (lf 1302559) (lf 1302559)) (lf 69823216705567) (lf 105784551419033653416149022) (lf 1148555359906676926)) (node (lf 56628003282983) (lf 56630687899719) (lf 66527500755045) (lf 3244383))) (node (node (node (lf 1187975) (lf 11274879016) (lf 1187975) (lf 1187975)) (lf 62125695688749) (lf 5839151123) (lf 69826438324271)) (node (node (lf 6715326495144419672198) (lf 123158187999296) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 16711622839) (lf 14832853203) (lf 2056315)) (node (node (lf 14966579351) (lf 136353669906516) (lf 14966579351) (lf 14966579351)) (lf 140200551866543) (lf 53332622934048) (lf 3178765)) (node (lf 26940786663461) (lf 745551) (lf 66528037642281) (lf 3187075)))) (node (node (node (node (lf 872488965) (lf 1695879) (lf 872488965) (lf 872488965)) (lf 102815948431523) (lf 7315497029) (lf 68726792478821)) (node (node (lf 11879456905) (lf 123156845821996) (lf 11879456905) (lf 11879456905)) (lf 106114751783081) (lf 121510599237781) (lf 508967238281003088)) (node (node (lf 1269787) (lf 15435874371) (lf 1269787) (lf 1269787)) (lf 4501284810151336230954) (lf 6510321741) (lf 68726792364093)) (node (node (lf 123705863954585) (lf 139653278580836) (lf 123705863954585) (lf 123705863954585)) (lf 106115624272048) (lf 7181492323) (lf 3178801))) (node (node (node (lf 1237127) (lf 16912539772) (lf 1237127) (lf 1237127)) (lf 3984766962290204688396) (lf 663631) (lf 132507057873125)) (node (node (lf 12013756563) (lf 15302312036) (lf 12013756563) (lf 12013756563)) (lf 3959840787) (lf 9076798002144061571270) (lf 811091)) (node (node (lf 4093911061) (lf 15435874376) (lf 4093911061) (lf 4093911061)) (lf 8389107771) (lf 1135028616763703500) (lf 69826438225983)) (node (lf 11476983971) (lf 55531042054213) (lf 1892455) (lf 3342663))) (node (node (node (lf 1155085) (lf 125354526933016) (lf 1155085) (lf 1155085)) (lf 11879702695) (lf 101553310987325458780586000) (lf 9298240007368016167084)) (node (node (lf 17044108140563) (lf 126456320278586) (lf 17044108140563) (lf 17044108140563)) (lf 105015777091751) (lf 1008925627905638552) (lf 17114783959)) (node (node (lf 4228112411) (lf 16107823216) (lf 4228112411) (lf 4228112411)) (lf 106115691405495) (lf 140202833862875) (lf 3187075)) (node (lf 100616656707747) (lf 963883583311200390) (lf 62129454243913) (lf 3195235))) (node (node (node (lf 1302663) (lf 117659019165736) (lf 1302663) (lf 1302663)) (lf 35737416605737) (lf 14698602707) (lf 110621361574202983892762670)) (node (node (lf 1253401) (lf 136352327729216) (lf 1253401) (lf 1253401)) (lf 101717107875993) (lf 16846151899) (lf 8389615675)) (node (node (lf 4362346527) (lf 125358687682646) (lf 4362346527) (lf 4362346527)) (lf 7084410014100092207262) (lf 123710025212113) (lf 3211535)) (node (lf 468396903785332744) (lf 1695949) (lf 7449976939) (lf 11274616839)))) (node (node (node (node (lf 1409392645) (lf 14362402902) (lf 1409392645) (lf 1409392645)) (lf 129205167022243) (lf 3984911095072614285324) (lf 62129722662989)) (node (node (lf 14027202705) (lf 138550008840236) (lf 14027202705) (lf 14027202705)) (lf 97318390276241) (lf 990910679573217428) (lf 132507192107217)) (node (node (lf 10404369013426501148690) (lf 16643981379) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 4501284809600976371738) (lf 8389369941) (lf 563017030879117372)) (node (node (lf 123708011454617) (lf 139653412798566) (lf 123708011454617) (lf 123708011454617)) (lf 106115221553312) (lf 1876069) (lf 3227955))) (node (node (node (lf 22541666164741) (lf 94568200896536) (lf 22541666164741) (lf 22541666164741)) (lf 129754184655018) (lf 1712335) (lf 130307900350637)) (node (node (lf 1677893651) (lf 16912924796) (lf 1677893651) (lf 1677893651)) (lf 1466531) (lf 9076798002144061472918) (lf 2056439)) (node (node (lf 6241296397) (lf 17046683720) (lf 6241296397) (lf 6241296397)) (lf 8389107757) (lf 69825498701915) (lf 69826371108926)) (node (lf 55528088969251) (lf 55531042021381) (lf 468430992672604198) (lf 3260747))) (node (node (node (lf 9887797121270329483268) (lf 138548666662936) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12819226795) (lf 132505178579089) (lf 9298240007367613317292)) (node (node (lf 10256777031044682629126) (lf 139650460008506) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 9076653869361651925158) (lf 1794139) (lf 16577650871)) (node (node (lf 10805829787) (lf 16913129596) (lf 10805829787) (lf 10805829787)) (lf 106115691372719) (lf 140202833862815) (lf 3252619)) (node (lf 127005875314855) (lf 40136939708425) (lf 57731273269289) (lf 3342701))) (node (node (node (lf 1695919) (lf 131952670539816) (lf 1695919) (lf 1695919)) (lf 62126769446957) (lf 1744981) (lf 140203907735783)) (node (node (lf 17593863946248) (lf 1597512) (lf 17593863946248) (lf 17593863946248)) (lf 16711688377) (lf 9224371956933029675162) (lf 8255266875)) (node (node (lf 53330676293663) (lf 138552827412566) (lf 53330676293663) (lf 53330676293663)) (lf 1581121) (lf 123709890961617) (lf 3326223)) (node (lf 828759099802173576) (lf 1794255) (lf 8255299691) (lf 1491079))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 548871) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 101166882300040) (lf 1053962173398220994) (lf 15906726059)) (node (node (lf 5435957257) (lf 102266124582956) (lf 5435957257) (lf 5435957257)) (lf 62126769446929) (lf 414377900465750036) (lf 8855513644349823500462)) (node (node (lf 88520954912905) (lf 14228676692) (lf 88520954912905) (lf 88520954912905)) (lf 136902151184553) (lf 68725718605909) (lf 16980598971)) (node (node (lf 6509830161) (lf 136354475212896) (lf 6509830161) (lf 6509830161)) (lf 35738289143840) (lf 1013431976714764448) (lf 3195163))) (node (node (node (lf 2508919334607006007301) (lf 15435874311) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 59926672416811) (lf 14832738501) (lf 68726792429645)) (node (node (lf 5570207763) (lf 1597622) (lf 5570207763) (lf 5570207763)) (lf 106114751733905) (lf 47834326425623) (lf 1085498367919390896)) (node (node (lf 119859250970779) (lf 17047249022) (lf 119859250970779) (lf 119859250970779)) (lf 1126002723126591642) (lf 123709890928845) (lf 16980590812)) (node (node (lf 1008911880453030032) (lf 139654620758136) (lf 1008911880453030032) (lf 1008911880453030032)) (lf 811075) (lf 468429893160960036) (lf 3350935))) (node (node (node (lf 40134926016521) (lf 13087473688) (lf 40134926016521) (lf 40134926016521)) (lf 4228259887) (lf 53331750395977) (lf 139104396091597)) (node (node (lf 46730922074117) (lf 12482838586) (lf 46730922074117) (lf 46730922074117)) (lf 12550824099) (lf 136904298930391) (lf 1728691)) (node (node (lf 414364153214615564) (lf 15033172047) (lf 414364153214615564) (lf 414364153214615564)) (lf 69823350956079) (lf 69825364451415) (lf 1148555360443678942)) (node (lf 55528357404677) (lf 116561924366530) (lf 135255433986214) (lf 3244369))) (node (node (node (lf 647199) (lf 105564391079976) (lf 647199) (lf 647199)) (lf 1450033) (lf 6107603027) (lf 62129856897071)) (node (node (lf 118209782161559) (lf 13893107776) (lf 118209782161559) (lf 118209782161559)) (lf 12953526455) (lf 6107586587) (lf 136905708208312)) (node (node (lf 12819095707) (lf 125358553464916) (lf 12819095707) (lf 12819095707)) (lf 105015911309487) (lf 9371950412022486253726) (lf 3211529)) (node (lf 8486285992611741450374) (lf 468418346611163144) (lf 66527500738601) (lf 3309935)))) (node (node (node (node (lf 1597587) (lf 589831) (lf 1597587) (lf 1597587)) (lf 10994736874783114616866) (lf 7315529805) (lf 62129722712165)) (node (node (lf 10805715085) (lf 13892943916) (lf 10805715085) (lf 10805715085)) (lf 97318524526761) (lf 121510330785941) (lf 62129856946257)) (node (node (lf 7969822186296669536392) (lf 15033983072) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1531963) (lf 68725987057749) (lf 16846250171)) (node (node (lf 53330676293657) (lf 131956697071716) (lf 53330676293657) (lf 53330676293657)) (lf 106115691389105) (lf 6913040483) (lf 3309863))) (node (node (node (lf 319495) (lf 16643981319) (lf 319495) (lf 319495)) (lf 59926672416805) (lf 14832738445) (lf 110016382146554406048989228)) (node (node (lf 10134659219) (lf 14228570196) (lf 10134659219) (lf 10134659219)) (lf 8855234388183685070992) (lf 47834259308566) (lf 1007715)) (node (node (lf 6241345557) (lf 14362001480) (lf 6241345557) (lf 6241345557)) (lf 68723839311931) (lf 9298167940976811344076) (lf 69827243663455)) (node (lf 3422855203) (lf 1613893) (lf 15839568068) (lf 3342661))) (node (node (node (lf 79791760605864921497911300) (lf 116558433779736) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 7449468967) (lf 53331750363153) (lf 139104127590573)) (node (node (lf 14295441557) (lf 117660227125306) (lf 14295441557) (lf 14295441557)) (lf 12349489300) (lf 123709622493337) (lf 16712130775)) (node (node (lf 2214846487) (lf 15435874383) (lf 2214846487) (lf 2214846487)) (lf 11732417495893935505438) (lf 105785658228184424664121374) (lf 1148553160883421374)) (node (lf 10846892702916925472774) (lf 98530627489893313900199942) (lf 57731273498697) (lf 3277151))) (node (node (node (lf 1302673) (lf 11274936360) (lf 1302673) (lf 1302673)) (lf 35737416622121) (lf 14430150867) (lf 69826438291503)) (node (node (lf 7895918115861830975622) (lf 125357211287616) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 106115288719529) (lf 16846135515) (lf 8523849851)) (node (node (lf 14966841503) (lf 138552693194836) (lf 14966841503) (lf 14966841503)) (lf 140200551866527) (lf 53332622835744) (lf 3195149)) (node (lf 26940786663433) (lf 876623) (lf 62129453998121) (lf 3219847)))) (node (node (node (node (lf 1409359877) (lf 14227767303) (lf 1409359877) (lf 1409359877)) (lf 129204227498147) (lf 5167947789) (lf 59930565189677)) (node (node (lf 14026940553) (lf 126455380754476) (lf 14026940553) (lf 14026940553)) (lf 132503030849705) (lf 119311307415701) (lf 508967238281003056)) (node (node (lf 2080595987) (lf 15436636262) (lf 2080595987) (lf 2080595987)) (lf 4501284810151336230938) (lf 8389402717) (lf 68727664902236)) (node (node (lf 123708011454623) (lf 131956831289446) (lf 123708011454623) (lf 123708011454623)) (lf 106115624272032) (lf 6913024035) (lf 3309873))) (node (node (node (lf 1368199) (lf 17046683655) (lf 1368199) (lf 1368199)) (lf 3984766962290204639244) (lf 647239) (lf 139104396091627)) (node (node (lf 14161240211) (lf 15436529766) (lf 14161240211) (lf 14161240211)) (lf 1378133375235407890) (lf 8191327264458147414166) (lf 811059)) (node (node (lf 6241394709) (lf 16107044936) (lf 6241394709) (lf 6241394709)) (lf 4362575917) (lf 1135030266232471756) (lf 69827176546398)) (node (lf 12013854883) (lf 46734143692805) (lf 61029808136231) (lf 3162443))) (node (node (node (lf 3020038157) (lf 126454038577176) (lf 3020038157) (lf 3020038157)) (lf 12819243183) (lf 101553901283135817486237712) (lf 8855504637150434525356)) (node (node (lf 47830433718291) (lf 131953878499386) (lf 47830433718291) (lf 47830433718291)) (lf 135802505339063) (lf 1117012018962530456) (lf 17114783927)) (node (node (lf 4228112407) (lf 16643981391) (lf 4228112407) (lf 4228112407)) (lf 106115691405487) (lf 123710025195679) (lf 3195139)) (node (lf 127004935774371) (lf 1035941177349128326) (lf 62129454243881) (lf 3178861))) (node (node (node (lf 1433735) (lf 123156577386536) (lf 1433735) (lf 1433735)) (lf 26941055115281) (lf 14430134419) (lf 132507192090855)) (node (node (lf 18143619768341) (lf 138551351017536) (lf 18143619768341) (lf 18143619768341)) (lf 136901614297257) (lf 14967070875) (lf 8523833451)) (node (node (lf 6509830175) (lf 126458199326806) (lf 6509830175) (lf 6509830175)) (lf 9371810785588751483038) (lf 123710025212065) (lf 3244303)) (node (lf 468400752277372936) (lf 1679555) (lf 7315742819) (lf 11275395112)))) (node (node (node (node (lf 4630618117) (lf 15033171975) (lf 4630618117) (lf 4630618117)) (lf 1053937981860438178) (lf 14027432133) (lf 62129722662957)) (node (node (lf 1204243) (lf 139649520484396) (lf 1204243) (lf 1204243)) (lf 132503030833321) (lf 972894631594852500) (lf 132507192107185)) (node (node (lf 120409073901723) (lf 16644595832) (lf 120409073901723) (lf 120409073901723)) (lf 855786745484361882) (lf 8389369933) (lf 68726725247036)) (node (node (lf 123708011454609) (lf 136355548954736) (lf 123708011454609) (lf 123708011454609)) (lf 1597507) (lf 55531981545509) (lf 3211583))) (node (node (node (lf 40133852209157) (lf 12215058456) (lf 40133852209157) (lf 40133852209157)) (lf 1062946280693907596) (lf 1695943) (lf 139104127639725)) (node (node (lf 46730922074131) (lf 17047142526) (lf 46730922074131) (lf 46730922074131)) (lf 1466515) (lf 9076798001593970114710) (lf 2023635)) (node (node (lf 6241624085) (lf 14227767375) (lf 6241624085) (lf 6241624085)) (lf 1564735) (lf 53332690034719) (lf 140204310388959)) (node (lf 55528357404707) (lf 97926090784102505085681668) (lf 495453140528185382) (lf 3293515))) (node (node (node (lf 13691388045) (lf 139648178307096) (lf 13691388045) (lf 13691388045)) (lf 16040452267) (lf 132506252353681) (lf 1957999)) (node (node (lf 100615582834835) (lf 12885450816) (lf 100615582834835) (lf 100615582834835)) (lf 9076653869361651925142) (lf 6376104027) (lf 9372063017957162926262)) (node (node (lf 10805829783) (lf 17046683727) (lf 10805829783) (lf 10805829783)) (lf 106115691372703) (lf 140202699612375) (lf 3285391)) (node (lf 100617059360931) (lf 44535120437257) (lf 66528037642341) (lf 3162479))) (node (node (node (lf 927837191354318982) (lf 136350717116456) (lf 927837191354318982) (lf 927837191354318982)) (lf 62125695672337) (lf 46734814781461) (lf 132507192058031)) (node (node (lf 17593863929864) (lf 1695811) (lf 17593863929864) (lf 17593863929864)) (lf 12416524441) (lf 1810525) (lf 8255135803)) (node (node (lf 2214797329) (lf 139652339056726) (lf 2214797329) (lf 2214797329)) (lf 35738356260913) (lf 123709890961569) (lf 3211543)) (node (lf 101166882300070) (lf 1925327) (lf 7449960491) (lf 12482723847))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xe124d5c6c10595 0x177c45c49ad84fa 0x174c45c49af916a 0x14ec2b649b1916e) (w 0x14542b849b38a0a 0xbfc16549b58896 0x26e61da8480936f 0x1e524ddc1dd0409)) (q (w 0xa2c3cac7730fda 0xcbc38c49bd80d6 0x22a24e0c6f5137f 0x27163a389c38dae) (w 0x1d8600387630ec1 0xe724e3c60d0b59 0x1fac3dd49c98332 0x272e00383f30eb6))) (q (q (w 0xdd24e6c0bb05a1 0x16b24e7c06f00e2 0x173449989d18c82 0x148c295840693a7) (w 0x19f44e9893493ab 0x14b420349d3938a 0xc0443649d78a4a 0x16b44ecc9330ba2)) (q (w 0x19044ec49db8dca 0x24e436586e513b6 0x271433e893513a6 0x1c3ae875a93a7) (w 0x1d5c3f787748eb7 0x1ab23aec00700d6 0x27661558207012e 0x163c4edc1c30b49)))) (q (q (q (w 0x277e18086e493bb 0xe1a4f0c2b90d91 0x279619f89e38312 0xe744f3c093040d) (w 0x1fc4ee886d05f2 0x24cc4f288e306ca 0x192434f8641111a 0x1a0440887250c1a)) (q (w 0x2754498867d126a 0x1a7e47e892b0cf2 0xcc4471835b118d 0x1c94324888d066e) (w 0x27143a587270d3e 0xbe41ca469f93a6 0x1a7e4e1869e93a7 0xbac4e1c0cf059d))) (q (q (w 0x16224f5c2b913d3 0x62449849ed88be 0x13fc1c3817113da 0xdcc03f833f0e36) (w 0xcbc37a892b1022 0xd84471836b118e 0x27be26886e693db 0x1d2a4f8c18f070d)) (q (w 0x271434086d713da 0xb3234fc69f1276 0x1b2c37249c58176 0x27ce32285ac93db) (w 0x22a24fac2fd0dc9 0xa8c1cc469f8d3e 0x27e628b856c93ef 0x1d8e03587630ef9))))) (q (q (q (q (w 0xbfc169477d8f6a 0x13fc38f49fb819e 0x1fb43b249fd8c1a 0x27fe035804f0ee6) (w 0x1194500c51d0905 0x281618186e49407 0x277a503c51d0e35 0x11bc25a4a098d96)) (q (w 0x90c04886ac9417 0x1b22506c645054a 0xf142d54a0f88e2 0x284e0ee85c69423) (w 0xafc50ac2bd0025 0x28660c0838c942f 0x1a5a50dc5410ad9 0x287e1418a1d8cca))) (q (q (w 0x28860b280b301d9 0x1b22511c0cf05a1 0xae416f4a258e0e 0x28a615c82ca944f) (w 0x1444515c1890ad9 0x28be36786e8945b 0xb32518c6c7059d 0xb2a519c2bf019a)) (q (w 0x11bc25d4a15942a 0x28de18189ee946b 0x1c9251cc6cd0dc9 0x18f42d64a3b8e02) (w 0x122e24585b0947b 0x3ba51fc6cd0dc5 0x290616e82e102d6 0x290e15c82ed059d)))) (q (q (q (w 0x1dd4522c7ef0f71 0xb2a523c06b07e6 0x23f450a4a49857a 0x130c3734a159022) (w 0x5a40924a4b8d9e 0x293e15e82d0949b 0x19342d984270e55 0x294e18086ea94a3)) (q (w 0xbb452ac6d10dcd 0x296636a874694af 0x296e17d82ff10cd 0xb2a52ec2a90d49) (w 0x20040094a5f8d8a 0x11cc05c48c5918a 0x20644a0807e94c3 0x241e483801294c7))) (q (q (w 0xbfc532c2bb0595 0x29a6362872894cf 0x7f23c9c7ef0f25 0xb32535c29b05f2) (w 0x29be15f8a6d8196 0x1e1a530c0cd14c1 0x144424447878fde 0x29ce36a84b894e3)) (q (w 0x275a53ac4650909 0x29de392872b0e06 0x236a53cc6490e49 0xc8a53dc33d0662) (w 0xa5403f4a7d86b6 0x204450b89b694ff 0x76410249b791fa 0xd7416d4a17852a)))))) (q (q (q (q (q (w 0x2a0e0b0807e9503 0xb0c16d4a8584ae 0x1b041714a8783aa 0x764540835d05c7) (w 0x2a261ac807e9503 0x2a2e1b086d70e91 0x2a362c785cd0b4d 0x2a3e0ea82c305c1)) (q (w 0xb7c548c6bd0645 0x1b3436783d89527 0x2a5637a871a87b3 0x2a5e37786290e31) (w 0x270a54cc70d0651 0xf643744a9b85fe 0x1ba6380872287b3 0x80a54ec4d30dd5))) (q (q (w 0x109c3914a9f83ba 0x19243564aa18852 0x193c2d64aa3853e 0xf6601c83d8954b) (w 0x8f2102c2970409 0x76403f4aa7842a 0xd8c1b2807e9553 0x2ab638284069557)) (q (w 0xcfc1c44aaf8e06 0x2ace1b582de9563 0x26a21abc3571511 0x1d2a544c7070e1a) (w 0x1fa55ac5590daa 0xb7a1b7c36d06de 0xcac46d4ab78dae 0x2aee1b383209573)))) (q (q (q (w 0xb7a55ec7b907e5 0x199434a4abf8dba 0x2aee1098aba9583 0xc52561c6b30e35) (w 0x21c1f143158df6 0x11942564ac587ca 0x17d42fd85a2958f 0x69403781a69593)) (q (w 0x18dc3238aac834b 0xc820d3c72b0e4e 0x180c344826504be 0x2b2e3778718955b) (w 0xa1c566c4530d35 0x2b463f78756959f 0xfca569c58f0b49 0x1fa3aac7550f6e))) (q (q (w 0x1fa3dbc09904b2 0x170a56ac2ad0532 0x18d42d54ad783ba 0xa5e14b807e95b3) (w 0x128256dc6770b81 0x186c38c4add88e2 0x1de43f287a295bf 0x2b8603583530f47)) (q (w 0x2c4571c4f10249 0xb041aa832295cb 0x2b762928adc95cf 0xc7c38881650249) (w 0x1abc38c4ae98642 0x1c0c4ea4aeb8b4a 0xb824eac72b0e4a 0x11341f34aed81ce))))) (q (q (q (q (w 0xae41704aef8bde 0x2bce10c824095e3 0x1c7457ac6af0b49 0x2be6024893c95ef) (w 0x88a57dc04901f5 0x3fa57ec25b036a 0x1d7c3de4af995f2 0xcac1c2475f87e6)) (q (w 0x7e257fc27d0f7b 0x75416e4b018382 0x40e08181fc9607 0x3fa582c4d30dcd) (w 0xebc2444b078092 0x2c2e0c18b069613 0x1222586c0e705bd 0xed453a4b0f876a))) (q (q (w 0x169c35a84849623 0x2c562888b0e9627 0x7ca58bc18f01f1 0x17842d44b198392) (w 0x39c25d4b1b876a 0x2c7e2178242963b 0x7e2590c58f0b45 0x2c961418b238092)) (q (w 0xfca593c181070d 0xcb459347bb8f76 0x297c17488be9653 0x3a41704b2b8e02) (w 0x2cbe36289cc965b 0x1dfc07f817901b9 0x217c3ac804915f6 0xb9c175875711f2)))) (q (q (q (w 0x71423482cb000e 0x2c4c2428a75037a 0x20dc36288bf165e 0x2cac44183b5124a) (w 0x11342b847598e02 0x2cc61da8b129657 0x220a599c44d07d1 0x17942f489a713be)) (q (w 0x1d6638086bd0eb2 0x249c4b08a51155d 0x1c043ac8995166b 0x2cde0628b0a8eb3) (w 0xb2a59cc42b0b65 0x2cf63628b3b85f2 0x1caa59fc4650905 0x1b925a0c4230842))) (q (q (w 0x1d6449e4b438d7a 0x6241c647598e02 0x2d1e0ee82dc968b 0x1ac3e187ed0ee5) (w 0x5bc15783989693 0x16242b3806f00f2 0x60c47c898b0982 0x126c0b889610302)) (q (w 0x2d040d386530852 0x2abc38286c314ee 0x249c3ac897113ae 0xabe38089610e06) (w 0x2d2e2c6841f0935 0x1b0c24d81090941 0x2d362148a768213 0x2abc157885f0212))))))) (q (q (q (q (q (q (w 0x249c3ac897113ae 0x7ac38089610e06 0x2d2e3618b4a855f 0x23e25a7cb4d0941) (w 0x217c17c8b518302 0x1d644b889d70212 0x220c4b08703124e 0x2abc5a68701055e)) (q (w 0x1d644b8892712c2 0x5bc2b341098e02 0x1c1421183970b12 0x5c45a584c10212) (w 0x1d644b8870313ae 0x1c044938961155e 0x25c40c1898b14ee 0x1c0449389610eb2))) (q (q (w 0x217a157c70116a2 0x1b1408482af1386 0x426380875912e2 0x2d3a157c2750719) (w 0x275c55786c3019e 0x1c0c493875912e2 0x16e25a5c70112c2 0x2d461e68b4f8b1e)) (q (w 0x2cd2508c64d1421 0x2d345574b358e02 0x1d644b8892712c2 0x9f45a24b4d8e02) (w 0x72417382e096a7 0x3e406981f3117e 0x70c13c86c50d7a 0x2d4c47c8b3d1106)))) (q (q (q (w 0x194c4d1889f0662 0x128405d8a77034e 0x1c1c46e86c3169a 0x1d644b889d7155e) (w 0x4244b08703124e 0x2cd44ca8b4b10be 0x179449e41a78e02 0x1c0459a8995034e)) (q (w 0x269c35e89de834f 0x265259ac701034e 0x2cd444185e91422 0x249c4b08aaf127a) (w 0x2846380875912e2 0x25c4493896114ed 0xb2a5a6c7010eb2 0x23e43628b5585fa))) (q (q (w 0x227c0e1893d164a 0x193432989a3132a 0x249c5578b4d0c8e 0x269c5a5885f12c2) (w 0x69e5088701034e 0x220a3bac77500d5 0x69e38081a7166a 0x220a508c27d0719)) (q (w 0x284447c8b3d160e 0x227c25080bb127a 0x1b0c53b86530852 0x1d644b889d7155e) (w 0x4244b08703124e 0x4263808b4b10be 0x4244d1864713a9 0x262c4b08927155e))))) (q (q (q (q (w 0x227a084c701034e 0x42453b86530662 0x25c4557870711ba 0x1c044b089270eb2) (w 0x69e32f86a88213 0x1aa4eac4970b61 0x1fa144c2890f2a 0x16f23cac2a10522)) (q (w 0x75452049d7879a 0x2abe29c84be94ef 0xebc592c60d0b65 0x2c861da8b20966b) (w 0x120a59ec6b10905 0x165c4e54b4b8a1e 0xed42424b4d8b2a 0xb3c363849e96af))) (q (q (w 0x2d6e36382d096b3 0xcbc38d4b5d893e 0x9845414b5f8dea 0x13f2541c2e105be) (w 0xbb45134b618a4a 0x2d8e15d82d0944f 0xb4a3e0c7c107e5 0x145c38d4b6585f2)) (q (w 0x13625b4c6f516cf 0x2dae25084a308de 0x14a5b6c42f00bd 0xb4a083c093020e) (w 0xbbc5404b6f8602 0x1b4c33e85c09503 0x1da63f5876896e3 0x12aa3d6c7eb0f59)))) (q (q (q (w 0x1d4c0034b738d6a 0x1bbc39d47538fda 0x11ac29d84aa96eb 0x2de610a81b896ef) (w 0x12e25bdc609043d 0x1fa5bec0d30a72 0x1bbc38d48019002 0x14dc1fc853296ff)) (q (w 0x1b4c33e85c28a67 0x2e06226869a8a6f 0x12025c1c465095d 0x2e1e38d8b858d62) (w 0x1d363a786bd0e99 0x1d3e1b8837300fd 0x24d253fc2a714fd 0x21ea5c4c86d0bb6))) (q (q (w 0x2e265c485f10bb2 0x2e2e1af835d00fd 0x2e3627684eb0969 0xb7c16e80e31551) (w 0x1ad423f85a69553 0x2e3e1d785ae88ff 0x1aa25c8c4650901 0x13c41914b938c96)) (q (w 0x1b1418f4b9589de 0x1f943bc431f864a 0x1de63d1806a864b 0x12de25b86bf0979) (w 0xdea25ec6830e91 0x1a923d1c07100de 0x19142d747e58cbe 0x2e662f2886c972f)))))) (q (q (q (q (q (w 0x291a5cdc47f0901 0xc8a2a5c54b0a8e 0x6dc3644b9d824a 0x108421686a8973f) (w 0x2e8637787168843 0xc825d1c6790e91 0xb045d2c70f0432 0x20064658800974f)) (q (w 0xb925d4c0e7096d 0xd401b88390dae 0x13bc275874a9757 0x2ebe362874a975b) (w 0x2ec636e80eb05bd 0x19c43dc87ef0fc1 0x85c0dc47b987e6 0x2ed638783209767))) (q (q (w 0x1fa5dbc2150641 0xb7a149c2a50526 0x2645424bb981d2 0x2eee2878716950b) (w 0x8f25dec5390ea1 0x21c0fc4bbf842e 0x179c2f6898e9783 0x2f161da83e49787)) (q (w 0x1f2a3abc757000d 0x1534522c3f3148a 0xd3e3bc834e978f 0x1cdc34b815b050a) (w 0x1de639c869704e2 0x2f2636b870d0ea1 0x1e0038ad10efd 0x161a192c32500d5)))) (q (q (q (w 0x2cf438d4ad18ab2 0x2f362c785ba9797 0xd45104bcf8cca 0x41e01981069443) (w 0xf5a5bdc25f16f5 0x110c34543d78756 0xf561d583d48d17 0x159a2b1c4410ac5)) (q (w 0x110c34445678882 0xf261d483c88d13 0x159223dc3ad08f5 0xdc0f445658882) (w 0x79601b81e483d3 0x79a343c4430d0d 0xd407841e7806e 0x3b601a80ec81e3))) (q (q (w 0x3ba079c03501e5 0x10f423040ef806a 0xce019805288c3 0x1eda029c3a9078d) (w 0x1b4451343c78886 0x289e1b58bc88f6f 0x116206ec02d01b9 0x10d422a4459886a)) (q (w 0xf3e01883ce88ab 0xf4a1e8c03107a1 0xac02543d38062 0x136015804c8097) (w 0xefa027c02b009d 0xe841e143bf8742 0x153e21c854e8787 0x15422a6c4390a99))))) (q (q (q (q (w 0x10ec33a45518872 0x19c621d86708ceb 0x115a1e0c3a10781 0x10ec3394457886a) (w 0x166e1d3859a8ce7 0x36a0e8c02f03a1 0xbc0e740db805a 0x74e01781d2839f)) (q (w 0x2aea50bc2ef142d 0x17345694abb8582 0x2bce31f8af295a7 0x2a4a5b0c47116c1) (w 0xeac1ec4a938582 0x27fe01589fe87b3 0x2ab24eec5d113b9 0xcdc5a94aad8886))) (q (q (w 0x2d361d38b4c96a7 0x2aa23dcc43b0f71 0x1ddc0354aa985ea 0x1dce3b9806a8eef) (w 0xada035c77b00d5 0x1e7415b477b8f36 0xfce3df83f2856f 0x1f7a2cdc7d50b35)) (q (w 0x1fb43b9479b8fda 0x1dbe3f7876e8ee7 0x1f623cec7ef0f55 0x1fbc3ab47ab8fde) (w 0x1efe3f78abc8eaf 0x1dea2cdc7ef0b35 0x1fac3d9477b8fde 0x1e063f587808f67)))) (q (q (q (w 0xada3c6c7eb0f19 0x1f4403542b78fd6 0xfce3e883f280d7 0x1dc23b5c7a70ed5) (w 0x1e9c3c247718f4e 0x1e463d387908f0b 0x4a3ccc7a70f31 0xfdc00943a98752)) (q (w 0xeb61d6801287ef 0x4a201c4030025 0xeac009439f873e 0x100620080128757) (w 0x4a3d3c8090025 0x240c00947d19202 0x1f6647e80128fab 0x4a3efc88b0025))) (q (q (w 0x249c00947eb90d6 0x1fbe48980128fdb 0x4a404c9170025 0x2384009486b9216) (w 0x229e45380129117 0x4a470c91f0025 0x248c0094847908e 0x2406487801291fb)) (q (w 0x101a009c91b0025 0x44203400f801e 0x101e40684068023 0xf421e7c3a3079d) (w 0xe8c1e943d18746 0xf3e21b83ce87a7 0xf4a1e8c43707a1 0x20543ea43d3886e)))))))) (q (q (q (q (q (q (q (w 0xf5e21f83d68fab 0xe7a1eac43f07a9 0xe41d5439f9016 0xa601487a68757) (w 0x101a3d3c8130fa1 0x1c145b04407902a 0x1f6640887d88fa3 0x1faa3efc7f90fbd)) (q (w 0x20e43f647eb8fee 0x1fbe41287ee8fdb 0x21aa404c8291011 0x2064483480b903a) (w 0x2046402888a901b 0x2382409c7fd114d 0x1fcc42348199062 0x209641a88fc903b))) (q (q (w 0x4a410c8211201 0x10fc1ec4013905a 0x211e36d8a1287b3 0x1fa435c00f1021) (w 0x222e10982150faa 0x2032453c3a90941 0x1b1c25048e1801e 0x2406361849e91fb)) (q (w 0x2a42481c5930d75 0x164435d49078d82 0x243e3868a7c9217 0xdac489c70d0641) (w 0x10a425049178582 0xdac54c491b885a 0x1b641eb491f8582 0x3a491c4b70972)))) (q (q (q (w 0x79a493c2c9174a 0x1af436d8321042a 0x284e16082db05be 0x29f614d83050725) (w 0xa443ca80e31425 0xd541788a7d0726 0xe4e3b187d28523 0x54c26f854d0112)) (q (w 0x2dd41c383850e36 0x18445234a7d8dde 0x1b0c24e4a9184e6 0x26042f388769533) (w 0x145c0c48144957b 0x2e960e181f896c3 0xbf45a1cb430e4d 0xcb419b88869793))) (q (q (w 0x2f4e214805297a3 0x1a6a5eac5b10b5a 0x1244544bd784fa 0x2f6e13a8a1897b3) (w 0x12225eec2790d35 0x3c40c4bdf876e 0x2c2c4714be18022 0x1d643934be3818a)) (q (w 0x1040e0802697cb 0x1060648059076e 0x23821dbcbc91145 0x1c1432988e18022) (w 0x2f9e393872b0e06 0xe2a577c04915dd 0x3c4624be98506 0x1c143298beb8022))))) (q (q (q (q (w 0x2fb6393872b0e06 0x2fbe008800f1039 0x1cac38187050ca6 0xafc1654bf18e4e) (w 0x2fd652488c517e7 0x1baa5fbcb071275 0x194c5f04bf985fa 0x1c9c39587030e0a)) (q (w 0x1ef613a87bc97f7 0x170a5fec2bd0d91 0x443ef4bff8cbe 0x63c1c54c01801e) (w 0x2f162f48bc49807 0x3fa602c44b148d 0xec44244c07818e 0x1ac3f386709813))) (q (q (w 0x1ce418e824b0bfe 0x187c58d424b8df6 0x2fb64658bec863b 0x301a605c0bb05a5) (w 0x444354c07807a 0x194c31f886b91ce 0x1c9c382872b181b 0x304636282d0981f)) (q (w 0x1c9a609c0bb0e4e 0x11a42414c158212 0x306600787ee982f 0x223c44c86471801) (w 0x30764a08be69837 0x15e13b8057046d 0x82e10585970365 0x307e02485ef03f1)))) (q (q (q (w 0x3086021818d01fd 0x308e29e8545148d 0x30964ac8bfb1135 0x1caa5fdc95917f5) (w 0x1c143934c278c92 0x18dc3238be11853 0x2cc2615c9590e56 0x163c2de4b318bd2)) (q (w 0x1ddc3d983d0985b 0x30be332873887a3 0x1efa618c2ed1451 0x11344244c338cc6) (w 0x30de618883e986b 0x2e0261cc3450709 0x1a225c0c2790c3e 0x30ee2e085c704c6))) (q (q (w 0x120a61ec6fb185d 0x12d261fc0c50a22 0x228a620c0eb0aca 0x113434c4c439862) (w 0x311e61888a0988b 0x22b4008800f1025 0x194c3de88849893 0x1c1408483451892)) (q (w 0x312e39587270e06 0x3ba626c3b507d1 0xb840b58c4f815e 0x180c3434c5185ba) (w 0x2ec06980fa98a7 0x7dc0e482cf05c2 0x30c46254c558572 0x30c41db4c4b988e)))))) (q (q (q (q (q (w 0x1d843e443b79896 0x1d543e14c4b88b2 0xd243bb4c5788ae 0x310425d4c59868e) (w 0xb401580fa9883 0x1b2c36888be98b7 0x3c008801298bb 0x1b4417986e498bf)) (q (w 0xb92630c8e31152 0x1e52631c1c901a6 0xbcc1ce839706be 0x31961a28b2885e7) (w 0x319e381863b0e51 0xac261ec3451879 0x2862634c07900de 0xb9c1654c6b865a))) (q (q (w 0x1ef2637c8f518db 0x226c6378c71868a 0x42445d82b917f6 0x1cea5fdc8d90e4e) (w 0x183c34b434d869a 0x14042414c6f8cc6 0x34c07c4c7388ce 0x183c2c885a498eb)) (q (w 0x15bc349873c98ef 0x31ee332873698f3 0xe321dbc3b717f5 0x30c445e4bfb831e) (w 0x31fe1af8ad498fb 0xedc45e8c311349 0x4400787ea876f 0x131c28888769903)))) (q (q (q (w 0x1214244846510ea 0x321615f82d09907 0x1b8a640c8711901 0x30c44314c878d9e) (w 0xedc645c87f1913 0x323628683c0876f 0x323e2348483090a 0x16a4648c3bb0f7d)) (q (w 0x167c2424c9398ee 0x7143ab84690d76 0x3244589459f837a 0x1d5a648c59f18ee) (w 0xad42428c95877a 0x324664886b90566 0x1bec1a586690e71 0x1a5c2258c32992f))) (q (q (w 0x15141a64c338d36 0x323c06e4c998df6 0xc943ce8c910f06 0x31cc610803d0eea) (w 0x1aea647c0f901fe 0x1cda64dc3a5074e 0x1cea64ec43b0872 0xf020a9c15102a6)) (q (w 0x11a424184850826 0x1dcc3ba87a90eae 0x1bec0ac834c993f 0x11a400380dc869b) (w 0x14f4274400788ca 0x3242650c4670a02 0x137c2414c9198e6 0x56407c4ca388ce))))) (q (q (q (q (w 0x3e2653c179194b 0x32a637d8153069a 0x1ca2655c7cb0a99 0xd041c24cad8c9e) (w 0xd0c1c34caf84de 0x99c0f94cb182f2 0x2cfc6468a749967 0x17b437d8c91191e)) (q (w 0x316c3b987a90eea 0x323607f803d160e 0x323e1d283a10909 0x31b2646c1831919) (w 0x328c2a64c918572 0x146c2cc87be996b 0x166664784830d76 0x46c2848ca309d1))) (q (q (w 0x4ec2414cb788ce 0x32ee64888b89973 0x74c2d0859b0f15 0x6ac23484850d76) (w 0x32f63c581d28b37 0x70424484190c65 0x1eac2cf8757004a 0x323c37d859b197a)) (q (w 0x1d5c3c5459b8356 0xad424281d3004a 0x19940d5859b0d72 0x7dc34c81f90bea) (w 0x323c62d85ed0d36 0x3fc045808900c2 0x104c24240898086 0x166e3df84138906)))) (q (q (q (w 0x1eae01e802503f1 0x1d6a65ec4150911 0x154435d80d70566 0x115c1e0856f0b22) (w 0x323c24284130f7e 0x11a406e4cbf98e6 0x1bf43df4cc188ca 0x1e0c6608413197e)) (q (w 0x1ddc3d487c30f9e 0x323c3b98775064a 0x15ba65fc18f18e6 0xe2a661c4350872) (w 0x240c1e04cc58682 0x1d543b087a90566 0xeb436449038f82 0x10342058488998f))) (q (q (w 0x10d421d86989993 0x33360c580fe9997 0xb4416982b90619 0x333a668c37d199f) (w 0x33561be8cd38dc2 0xb9c1664cd78176 0xac07e4cd98572 0x37407e4cdb805a)) (q (w 0x337e280856c99bb 0x2d12670c04903e9 0x640fb4ce3865a 0x2ec6674ce583e6) (w 0x33a6196838499cf 0x20fa4f1c32d13c5 0x114c3ba4ceb9922 0x210a619c69b1866))))))) (q (q (q (q (q (q (w 0x31b441f4ceb99d6 0x33be0c3857099db 0x2fba676c6c519d9 0x2fbe42687030e0a) (w 0x2fa2666c0431999 0x60407c4cf18302 0x33d60ab80f899e7 0x6f42d24cf782f6)) (q (w 0x9e4141888899f3 0x12b406982de99f7 0x33fe607888899fb 0x32740448c8f1919) (w 0x340664b8ca90df6 0x33243318cb70f7d 0x323c37d869b0d2e 0x33ea681cc5b0eea))) (q (q (w 0x11942cd4c0f981e 0x1ce4651854d0cc6 0x166e6478c9d0e76 0x340c1338399181d) (w 0xcfc1a2872b0c1a 0x1f4c3ba8d010b36 0x316c64b80890ec6 0x17b437d8c9d1952)) (q (w 0x3062607cbe51826 0x263c4a686470022 0x317e4aa8c5e9833 0x317a680c6410c9a) (w 0x92a681c6490ca6 0x240c3ba81190696 0x1adc35a85910f7e 0x169402b83bb077a)))) (q (q (q (w 0xcc45988b1315a6 0x32dc6818c1b0386 0x1c0c3828d011832 0x327439587270c1a) (w 0x323c62d8ca90df6 0x10c0bf80fe80af 0x21ac32388f28497 0x9de13b81f88663)) (q (w 0x306202bcc1300ad 0x1c0c382834b9a02 0x21aa481c72b0e4e 0x240a609c7030e0a) (w 0x303c5f280570bce 0x240e320872280af 0x9e40e18c1f118d 0x193444388d711a6))) (q (q (w 0x2fac3958bed0c8e 0x232c39387030e0a 0x1c9a02bc3b700ae 0x20f4638884319da) (w 0x21045f2884d17e2 0x2504470405780ae 0x23a464888ae91c3 0x303e17388ae97e3)) (q (w 0x238260ccc6511d1 0x31c44484ced8e0a 0x30545f8894117ce 0x209202bc057119a) (w 0x2f9e4ae8011001e 0x1d6a5a4cb4908a9 0x2fc2424bf1856a 0x16843e0876108d2))))) (q (q (q (q (w 0x31aa682c61d0c1e 0x342646d8d078506 0x342e05f80d501f1 0x1efa686ccd91179) (w 0x31de63b8c930c3a 0x7da649c2e71179 0x2fc42cf4d0f98c6 0x12449d459f837a)) (q (w 0x34460e981f697e3 0x23da662c18f1989 0x2fc407e4d0d9a1a 0x7e40d581f69a27) (w 0x345e2f8893a9a2b 0x1bf437f84130f81 0x341c4d04d198d62 0x331268dc85d11b6))) (q (q (w 0x3fc01e8cbf04de 0x33340c78b17160e 0x167c598893a997f 0x1d8c3bb87751a32) (w 0x167e4ad89211066 0x111449d80491899 0x34761378c6a998b 0x25f453a83bd0b3e)) (q (w 0x333466285890ab2 0x1a3465f89891352 0x167e419895b11b6 0x16ca635cc6b10b9) (w 0x33042cc4cbf80a6 0x27c07c83110eb6 0x6045948cb70282 0x90c02a80d1065a)))) (q (q (q (w 0x9d4668889d0c8a 0x264c3708c6b04ce 0xc943c187750eee 0x20cc66687631a32) (w 0x25bc490895b10ba 0x16660c080fe8623 0x347442e8311007a 0x217446d8d1b0b3e)) (q (w 0x31941db805712de 0xc4602b885d11b6 0x2fda2cfc3cf0b79 0x15c42e831102f2) (w 0x2fde68780fc8623 0xc42635c18b0eed 0xe5a188c3b719ae 0x324c1cb4cc185ce))) (q (q (w 0x22f41b08cc0998b 0x3232660c9a911ee 0x325c4ad80891242 0x166c19f8cc4991b) (w 0x1dd437d88f7191a 0x325c04483250f9e 0x3432044c95b1066 0x344a044c0890176)) (q (w 0x1bec044834d02a6 0x21744b789a11982 0x166e57d893a8113 0xe5a580c03d1601) (w 0x31fe173839d18fe 0x23dc41a895d117a 0x15c46d83110112 0xedc02b8d17076e)))))) (q (q (q (q (q (w 0x22633085b880af 0x3fa188cc9110c5 0x6045084c8d808a 0x194c57f88609983) (w 0x1c140848c81068a 0x331639587270e06 0x218a5f2cbe510e5 0xcfc1cb8cd785ce)) (q (w 0x326413f8c329a1b 0x162443b853d1846 0x1cec39c85390cc6 0x2d0432988611a1a) (w 0x1c143068c810812 0x21bc393872b0e06 0x325c37d88690fea 0x2204662886717ca))) (q (q (w 0x18dc3828c808813 0x2f9639587270c8e 0x22042048cc590fa 0x343613e88608813) (w 0x3202687c5eb10d9 0x344e63387050c9a 0x10244408d0f1989 0xede1db805710ca)) (q (w 0x252c4888823148d 0x316c6478a468813 0x345e58388e2998b 0x1c54584cb090b65) (w 0x164c67c4d198c1a 0x10d421d869499f3 0x1eae3d583c09a37 0x34761d283a10901)))) (q (q (q (w 0xb4468fc2bf1025 0x10d421c856a9a43 0x146431087169a47 0x1bd419a8a069a4b) (w 0x2ade1b08ab69a4f 0xf92694c6630e71 0x62c1c64d2b8092 0x291a697c2811a5b)) (q (w 0x291a698c81f121a 0x1ce2699c837124a 0x119c240466d8cda 0x34de1da88e29a6b) (w 0x208269ccc911165 0x293c6904d3b990a 0x1f6e1f987da9a43 0x1e5c146462f8c5e))) (q (q (w 0x3fc024892c851b 0xef40e28b129a7b 0xafc15e88c49a7f 0x1e4e3c987749a83) (w 0x350e13783470709 0x2fea6a2c2831431 0x143c5d04d4784ea 0x352e2878b7e9a93)) (q (w 0x353637a83350e31 0x353e3dd85930eb5 0x354633c87090e8d 0xafc6a9c2bd1025) (w 0x355e35a85bc9aab 0x356657d814f160d 0x1ee26adc5910b45 0xed44544d5d8492))))) (q (q (q (q (w 0x93c12481f29abf 0x1e163c287d29ac3 0x53e0a781590ad9 0xe5c1ce82a11555) (w 0x19ee33d86a89ac7 0x231a6b2c59113b5 0x143c38d4d678092 0x34c26b5c6f51ad3)) (q (w 0x17c44994d31928e 0x14745bf4d6d8bce 0x11e415f86c89adf 0x190c31a8bea88f3) (w 0x35ce30d8bba9ae3 0x1aea6bac50f16bd 0x188c38c45fb8bf6 0x35e6283871a9aef))) (q (q (w 0x3146bdc181160d 0x168c35a84809afb 0x36061da85e91aff 0x360e36784c70dc5) (w 0xe726c2c62913b5 0x1b3c26a4d878546 0x197c2dc44d58dca 0xf345c783e49b13)) (q (w 0xbf46b14b8f8bba 0x362e35785a29ac7 0x363630d8d73076a 0x1c3c1b586d71745) (w 0x363e2ac8a0a9747 0x2e4a6c8c0cf16c5 0x1d9a152c2a508ba 0x1d723cec3bf0f3a)))) (q (q (q (w 0x1dda3aec0d901ae 0xea25c9c7bb0a92 0x6e26c9c2c3058a 0x1d6c5c94d95843a) (w 0x365e25784b108da 0x3666235846d1395 0x366e15c82eb05c1 0x3fa6b2c6171ac9)) (q (w 0x2a6201ec03d0186 0x161a480c901084e 0x126a6cec5210aaa 0x57c0764d9f8792) (w 0x1df63be83ce9b43 0x2df607c8b7d0ad9 0x16ec2dc81cd0ef9 0xf3c3d987ba8efb))) (q (q (w 0x1743b787749b47 0x36960a2814b02aa 0x87a14bc2ab052d 0xb1c5db42ab836a) (w 0xaae12d82aa976f 0x1d226d3c7b1079d 0x29926d4c26104c6 0x130c5054dab8602)) (q (w 0xcbc5fa4dad8d9e 0x36c60be83869b5f 0x36ce45086f51179 0x2faa6dac5eb118d) (w 0x4244814db78a5a 0xafc15e83a89b73 0x1d1a5acc2cf16b2 0x2a841e44d899b12))))))))) (q (q (q (q (q (q (q (q (w 0x127421383c89543 0x2c8e2f48b229b77 0x2c126dec5290e4d 0x14946db4dbf8606) (w 0xba453b4db79196 0x63c5834dc1857a 0x1cac3818db69b87 0x18fc6db4dc58e4a)) (q (w 0x15c25f6cdc517da 0x36de288844d0312 0x1a1a6e2c0cd1189 0x173c5904dc784ca) (w 0x372e23e8bd49b93 0x1c926e6c3cd118d 0xa9c1ce4dcf8e06 0x37462a0856a854f))) (q (q (w 0x1c9a6e9c4530ae1 0x1a5a6eac7050a4a 0xf342dc4dd78c3e 0x376e30687249bb3) (w 0xf346eec4650955 0x1a8c12c868a9bbf 0x114c6024de18d5a 0x378e37c8736980b)) (q (w 0x308a6f2c6f9148d 0x1994617873d0dee 0x37a6237849a9bcf 0x37ae1a382730715) (w 0xe2a6f2c6f71bc9 0x7745784ded850e 0x301437b873895e3 0x1abc2dc46938d26)))) (q (q (q (w 0x2bc0764def985e 0x37c625d84b502da 0x14a6f9c44d0add 0x37d62d885ad0c9a) (w 0x37de369867d0b91 0xb0c36d81e105c9 0x37ee19c83849bf3 0x1c5a5d7cbaf05bd)) (q (w 0x19945a84dfd8d5e 0x2f3e2e58bce96a3 0x2d3e2e58665169d 0x17546ffc3cd07cd) (w 0x28605080da9c03 0x11e02384511c01 0x291a06dc18313f1 0x1c62701c6690cc6))) (q (q (w 0x2a445238e058de2 0x18447024a9184e6 0xd1c1a48a469c0b 0x38261e183e89c0f) (w 0x168a705c4cd14ad 0xbdc51c4e0d9bfa 0x57c0b18bae9c1f 0x362629c8d88975f)) (q (w 0x14ee2a1853b148d 0x27ba708c44d0ad5 0xa0c1c249ef8d96 0xa040c8838c9c27) (w 0x385e26586ea9c2b 0x1c6420c85030f75 0x1bcc38d4e198e36 0x2d9270ec5031c37))))) (q (q (q (q (w 0x2f43ad4e1f8176 0x2fc06387569c43 0x389605d80fe9c47 0x389e30a81bd1395) (w 0x5b424e84eb0ac9 0x1b3c6d68a351be2 0x3f2714c46f0986 0xcec38d4e2b81a6)) (q (w 0x143c2b64e2d8a2e 0xbf44f64e2f831e 0x38ce0b680ec9c63 0x38d628185130f7d) (w 0x291a2a7c7cb0a9d 0x1c40194e378cd6 0x221c31488d29c73 0x36be1808dae9c77))) (q (q (w 0x38f637886190e31 0x28be2618301145d 0x1a9271fc6cd13bd 0x232c6b84e41853e) (w 0x1d1c0b787489ae3 0x1d1a721c67d0da6 0x362c38c4e458ab2 0xe545d783c69b17)) (q (w 0x2ebe1b086d7072e 0x214723c0870d35 0x2fd617c8bf49c93 0x392e19c89f3110d) (w 0x2302726c42b00a5 0x235c4328e4b17ea 0x17942f585f111a6 0x2fd662388d9118e)))) (q (q (q (w 0x392e6238db511b1 0x23644e88db511ad 0x2fd65fa88db188e 0x2fd446985e5118d) (w 0x170a5facc4711b2 0x9142dd4db58cee 0x1b5425a4e4f8492 0x1e343bb4e518ab2)) (q (w 0x2340ad87769ca7 0x395612385710ada 0x2a7a72bc1c90401 0x1ea41df4a9f85ea) (w 0x2fb44434e598ea6 0x141429e856a97db 0x4d409f85709cb7 0x397e27f872a9cbb))) (q (q (w 0x28d270dc50b1c35 0x398607386dd098a 0x353a731c6650b75 0x14f42b64d4f8b22) (w 0x1adc2d245058a0a 0x399635a85a28d6f 0x185438c4e67890a 0x2cf438b4e698de2)) (q (w 0x2efe31c8bbe9cd7 0x29b615f82fb14d9 0x6e2218c4311671 0x237259cc25d04c2) (w 0x1c445f34e6d866a 0x34646b44e6f8e0e 0x143c5a58e6b0d62 0x191c31b8be09697)))))) (q (q (q (q (q (w 0x14a46cf4d6992b2 0x1cda738c46f0982 0xf342a085b90d5e 0xb6e17182da9ce7) (w 0x2cb2171c2bb0645 0x1bbc5b34b2d858a 0x7fc04a82029ceb 0x39e616183aa9cef)) (q (w 0x39ee16181e105c1 0x1d2a73ec6770b91 0x3ba73fc5550e16 0xafc40840ef82ca) (w 0x186c5d041b7836e 0x163c2e585a49d03 0x3a1634087489d07 0x472743c3550729))) (q (q (w 0x3341d44e8989ca 0x27fa745c49d0936 0x1e643e04e8d877a 0x3a3e19c8a968f33) (w 0x1c9a748cb7b123d 0x354c1654e9389fe 0x3a5638382e29aa7 0x2b2a500c0c51401)) (q (w 0x1bbc6174e978c36 0xd1c33787389d33 0x3be05980ee8cdf 0xb8274dc6231595) (w 0x355c2574e9d83ba 0x2c0e1618b029aaf 0xb7253bc2c314ed 0x15c274fc1d906e2)))) (q (q (q (w 0x2042750c1830a2e 0xb82751c2bf057a 0x127a752c035006e 0x5bc2b14dbb9b76) (w 0x1d1a753c7490e8e 0x11347504ea98966 0x3ab628e871c9d57 0x3abe330820d0c01)) (q (w 0x3ac6386836b0e91 0xb7204bc097040d 0x80a759c2e102d6 0xee44e54eb58066) (w 0x271c5654eb78766 0x173c2c789d69d73 0x3aee227856e93af 0x3af622781910ae1))) (q (q (w 0x3afe23b80e9097d 0x75473bce771d69 0x29da760c8091d6b 0x173c6164a77801a) (w 0x292468f82ca985b 0x3b0e0eb85c29a3f 0x2f4a762c0c51629 0x2dbc2d885ad092e)) (q (w 0x19947394b6f94a6 0xd9c16e4bd38baa 0x285a1b3c2c103b2 0xf5250bc0710066) (w 0x3a9452043d58072 0x3b1e31d87249483 0x344e3958d130e4d 0x368e2a0853d1b45))))) (q (q (q (q (w 0xb72764c6dd01dd 0x25ea765c3550582 0x1fb2766c96d08de 0x3b3e4b08011001e) (w 0x3b4629085270021 0x1c92769c0cf1b75 0x18d42d64ed58c7e 0x3b6610c83269daf)) (q (w 0x1af4392860d1641 0x175c14181f29643 0x1f041e780889db7 0x6d40f340898f6a) (w 0x11a43b080888f6b 0x311c46c408988ce 0xf5e01c83d691b3 0x39ba6a0c2bb1a81))) (q (q (w 0x25645f04e6f8e1e 0x2fae4658bea97c3 0x3402600c88f1801 0x18fc6814d018c76) (w 0x3b7632085aa9a07 0x2cb275fc6dd1d7d 0x340c60d4b2d8dba 0x328637c8ca09837)) (q (w 0x2c726cac2c71b29 0x1b547224b1d8dba 0x3a7e36b8e9e9c8b 0x82a5b0c33b16c1) (w 0x1bcc6bc420b8566 0x2d462e58b509af3 0x29da5b4c33516d1 0x3a945414a778016)))) (q (q (q (w 0x310636e8c409507 0x34ca02bc1eb00ad 0xb40034d3392be 0x36661d28d98800f) (w 0x39626e0c00d1b81 0x10e46d14e598742 0x308e21c8c229b47 0x152a37fc6ff196d)) (q (w 0x10e45c9454b8872 0x1d76016875c9727 0x301229dc4390a75 0x10ec7014c05886a) (w 0x380e1d08eb6996f 0x39525c0c5ef1701 0x323c64f4e559986 0x2a461438a90993f))) (q (q (w 0x19723bccc9d0ef1 0x171232ac65507f6 0x2faa32ec43f0886 0x3ade38687090e16) (w 0x3702003c3a5000d 0xe8c6d143a58016 0x36362f08d8c9b47 0x3552349c4350d25)) (q (w 0x14943914d558572 0x31743714dc18212 0x1c3c30383289dbf 0x18e433b860a9dc3) (w 0x18e45f34ee38432 0x36a41724ee58c96 0x24064808e6e9b53 0x37c62378df11b75))))))) (q (q (q (q (q (q (w 0x2de25d2c5e91749 0x2ec5b14b79858e 0x3b9e17882de9cdf 0x3ba6321863517cd) (w 0x3bae17686d11609 0x1c6c3138503148d 0x3bb63778e691596 0x3bbe31385130e3d)) (q (w 0x372778c5d11b09 0xb323c1c3250f06 0x18dc3924ef3857a 0x3bde31b8c489deb) (w 0x2ed277cc4ff1741 0x1c0c6244bb58c0e 0x3bf603587e69df7 0x3bfe39d82510e6d))) (q (q (w 0x22ea780c8fd05a1 0x143c2444f0385fa 0x3c1e1da8e669e0b 0xcfc5ba4f098bca) (w 0x108c3524f0b8a72 0x2345e044238d56 0x3c3620f84a29783 0x399a489c35b1225)) (q (w 0x28cc6a94f0f9abe 0x1cdc347856a9aa7 0x308a788c6f90a7a 0x305a789c28504e2) (w 0x31c69f4c17817e 0x14942968c489e2b 0x3c6615d82cc9e2f 0x1c9a534ca6905a1)))) (q (q (q (w 0x1c0478dc725085a 0xd1c3ae80f89e3b 0x17a449b4f1f8702 0x17bc4994f21931e) (w 0x21ea790cf210bc6 0x172e43c887d0b96 0x3c8e2e885e3132d 0x3c8c4c685d7131d)) (q (w 0x194400845cb8b96 0x194c31f80109e47 0x3c8e31e8f229e4b 0x3c9e43b82831309) (w 0x26444cf861b1349 0x2de60eb8b789e53 0x25b23a9c7530ec9 0x1d9643989670bce))) (q (q (w 0x21f2795c04903ed 0x3cb6441887b143a 0x2f0e43e8bc3133d 0x2922797c3011491) (w 0xcec38c4f3185f2 0xb4406687d49e67 0xcf456547d58576 0x3cde28b871e9e6b)) (q (w 0x385a79cc33f0709 0xba41654e178612 0x3cf61748a289e77 0x26ac3724f3f915a) (w 0x3d0e15d8bea9e83 0x22b27a2c27b148d 0x258437a8beb144e 0x110c19c8acb0e32))))) (q (q (q (q (w 0xff41ff844107ea 0x3cfe79f88709e8f 0x29927a4c2f914c9 0x1b745054f4b85d2) (w 0x2fac51389609e9b 0xfd422186f50dde 0x3d3e1fe83ff0882 0x3d027a8cc311159)) (q (w 0x1b045aa4f5385fa 0x22b27abc6e51eab 0xccc38c4f599922 0x3d3c4564f5b8dea) (w 0x254436d85c09ebb 0x3d647a388e69ebf 0x1914680888f12ba 0x3d1e306895507fa))) (q (q (w 0x2b4c4a88b190cb9 0x183444781c304ea 0x1976473894d0bce 0x18347b0c6ef1e65) (w 0x239c7ae8f329ec7 0xff432e8d031dca 0x3cfc7a3860d12aa 0x19767ac8f5112b2)) (q (w 0xb4a681c3b50b51 0xed45c34f3385d6 0x1d8a7a3c50f1e7f 0x222c1934f598322) (w 0x3d7640a807b00e6 0x10fc22084c11e99 0x2b9657282d09e9b 0x3d9615d807b0646)))) (q (q (q (w 0x223a586c6dd1619 0x3da64738f67866e 0x1a8a7b5c0b105a1 0x19744aa843d0886) (w 0x255617582ca8cbb 0xcf45bf4f6d8572 0x34c2584f6f8a2e 0x3dce2c981b29ee3)) (q (w 0x31ea7bac7070e51 0x4d459f4f778d62 0x1c1c7b287269ef3 0x3d964b0834517d6) (w 0x1c047bdc6d70ea1 0x3d947bec4410886 0xff41ff83f5067e 0x3d940c4838a9ecb))) (q (q (w 0x3d9632e82831292 0x1974674c28319d1 0x11045d44f7f9196 0x3de44a04f81887e) (w 0x16144a284ff0a52 0x5c421e84411f02 0x3de627f8f788b0b 0x3d7a65cc1351971)) (q (w 0x3de4656894d16a2 0x13244a089451256 0xe147b48585099e 0xa0c1be843f17d2) (w 0x25843838f650cba 0x16162218441144e 0x2f1a495ce5303a5 0x289e37b86f9081e)))))) (q (q (q (q (q (w 0x3dfc2c28cf11099 0x16164ae88ad0cba 0x2cc10f82eb1425 0x1f403d8125001a) (w 0xd145f5833f03d6 0x21341ff83fd07ea 0x1c1c16083210646 0x3df44b0834517d6)) (q (w 0xffc1fe83f5067e 0x19744568d45178f 0x25446fc87d49ca7 0x3bc30686970cca) (w 0x19742948f4d0e52 0xb041918f7d12c2 0x333478f47d58e0e 0xb4478a8cf90176))) (q (q (w 0x1ca4656860d129a 0x2fac38388ff0866 0xffc1fe83f5068a 0x3d444ac865d0bda) (w 0x23fe0628b3e8867 0x222a219c43309fe 0x110421989451d7e 0x205421f807b00e6)) (q (w 0x1c1c3ea89410642 0x2fac5e380f50582 0xfd47be8961068a 0x3d9419f83ff07fa) (w 0x3d444ac85ed0506 0x16147298f670cba 0xb6a219c95d115a 0x239a2c2c2dd1d92)))) (q (q (q (w 0x10ce21987d59922 0x251609f81350ad9 0xb2a4aec2fb1385 0x10cc4564bc785f6) (w 0x394e0c0838a8867 0x205403d80731115 0x222e19d8d44902b 0x10cc062851d1cd5)) (q (w 0x3c7e0588b629d93 0x3d361fe807b024a 0x1a5c3328c3b12a1 0x1a3421f83ff0c1a) (w 0x19742f689610d7a 0x3daa21fcf5112b2 0x1ec7a68129016a 0xbec169407b87fa))) (q (q (w 0x4a65b18bea816b 0x2546310851f0e3d 0x243c19f8e1311cd 0x25845f582c90646) (w 0x1c6456586ed0dea 0x1ec1fe83ff07ea 0x25224acc4330cba 0x1c6c27f85890312)) (q (w 0x110416483230dda 0xe340b8807b087a 0x19741418385067e 0x88c11e443d8866) (w 0xffc1be82b1087a 0x7ac346807d00e6 0x188c447860d001a 0x10f6219865d12b2))))) (q (q (q (q (w 0x1cc1fa805f0481 0x3403e83ff0446 0x2564311888f0c1a 0x2502111c4330cba) (w 0x2dfc16880cd0a3a 0x88c164890f12c2 0x10cc03d843d11ce 0x213476489408447)) (q (w 0xb4421ec0cb019a 0xafc11184330e2a 0x186c584894c8447 0x33421e89410c1a) (w 0x19741118c850176 0x3dec4b042238866 0xcfc17188cb068a 0x1ec2208443070a))) (q (q (w 0x197464888e70506 0x223c15d8f5c887b 0x10f4197833917d6 0xffc1fa8c9111ce) (w 0x88c03d843307fa 0x205421f823c80f7 0xce45f58eb7111e 0xff41ff83f5065e)) (q (w 0xa0c03d82230866 0x1a3403e837d0562 0x1ce03981eb0cba 0x183430d85ad1299) (w 0x1cc32e8f4f0e32 0x1ce45687d50866 0x12aa03dc6210e3d 0x3cec438407d879a)))) (q (q (q (w 0x1ce45682b900e6 0x16e2111c6dd13c1 0x3b425f42b187ba 0x72406982da87eb) (w 0xffe63a84b687fb 0x2842219c45319dd 0xbdc52a443d831e 0x10fe16082e085ef)) (q (w 0x15ba220c78101b9 0x3b8a206c56d081a 0x13d436444438e1e 0x1f56550849a8cbb) (w 0x2056292852d17c1 0x2e540078407198d 0x1cc03f484d80e6 0xd5e039835680ff))) (q (q (w 0x2a0a438c07315a9 0x1cc149488f80e6 0x22b60398aa88527 0xdba465c0731555) (w 0x1cc3a7436f80e6 0x239e0398a848e9f 0xa424a0c0731715 0x1cc008429180e6)) (q (w 0x1e5603987948023 0x3a493c073124d 0x1cc63f400f80e6 0xa5e03982969293) (w 0xbca4a6c0731ac5 0x1cc76842f380e6 0x25860398f2292b3 0x29fa4f0c0731e49)))))))) (q (q (q (q (q (q (q (w 0x38cc25a407380e6 0xb26164882094ab 0x24d253fc4930b5d 0x21ea541c5e90ba2) (w 0x2a0e541886d0b9e 0xb6a542c0ef0645 0x3e2550c1c9067e 0x55c07e4aa98176)) (q (w 0x2b5619f874a9557 0x2c264c08dc91305 0x2e2e01a803705b5 0x1fa545cbaf1515) (w 0xe425d4baf8d02 0x17b449b4039806a 0x18dc1984c3b8be2 0xb04364433191e6))) (q (q (w 0x33be00887d898ff 0xe3263fc70d18fd 0x7246594d638506 0x29060f08a409967) (w 0x2f82559c2c11565 0x38ce3938f1b0a4a 0x16ba75bc0bb01f5 0x1ba2764c3c50ca2)) (q (w 0x444044ed18c9a 0x441d44ee3801e 0x3c8e1e28407001e 0x2082792c4570ad5) (w 0x37a27a6c00f0022 0x13046c9c6c91b26 0x202a7a7c52908de 0x3b427a8c00f0022)))) (q (q (q (w 0x3c342c64ed18a56 0x3c1d58a0a9e1b 0x256629384c112b2 0x1b2273cc2c51cf1) (w 0x14947674f5d88ee 0x3c8c2d84f5f8a5a 0x77473c85c69ecb 0x17ac2ef89329ecf)) (q (w 0xdac16082e49ed3 0x263c2f289369ed7 0x14b47a64f799ed2 0x3df67b386c89ef7) (w 0x2f827bfc7090d91 0x14844ac4f818c7e 0x3e0e380874692b3 0x16aa7c2c1dd1ced))) (q (q (w 0x14ac4264f879e46 0x3e262fa8d5c909b 0x80a7c5c5630ea1 0x1d3c456420383aa) (w 0x1d3c5d848ad9d4a 0x7842e34f8d80fe 0x3e461ea8b709f1f 0x1a927c9c52717c1)) (q (w 0x3e56351809d813a 0x3d327cbc2971375 0x1fba7ccc8950c7e 0x20727cdc00f0022) (w 0xcfc1c34f9d801e 0x190c31a8be09f3f 0x192c31c8be09f43 0x11141f44fa39136))))) (q (q (q (q (w 0x6640c9807e9f4b 0x12f638484bc9f4f 0x16ca578c2f515e1 0xbc4954fa98c7a) (w 0x3eae27f856c9257 0x3eb6384870b0021 0x14b47cec0111f39 0x3ec60668cc69f5f)) (q (w 0x278a520c00d1481 0x1ee439b4fb3868a 0x1bbc71647b99dfe 0x3ede38387249f6b) (w 0x25b27dcc0cb1031 0x14c76e4fbb9386 0x3efe0be856c9f7b 0x3f061da8b9b161d))) (q (q (w 0xf2273dc6db1cf5 0x109c7de442b8856 0x3164137838a884f 0xcec5bf4fbd8eee) (w 0xc45c1881a9f87 0x10dc1e84fc5805a 0x3f1e2a08ddc87a3 0x16927e4c3491b61)) (q (w 0x3aea7e5c5910bea 0x1e4c1074187830e 0xc5c18d85910682 0x34c563420f8d76) (w 0x1e4e0658cc6862f 0x1f040ba81850ec5 0xcec70d8e3d055e 0x3f3606588109d77)))) (q (q (q (w 0x96c0f34fcf9e66 0xc827e8c2e50642 0x31627e9c2e5036a 0x9d45a24fd58f02) (w 0x3f4c7e84fd7866e 0x96e12d87b49fa7 0x1ed6160832105ba 0x20327ecc6f10c5d)) (q (w 0xb3406580cf1492 0x1abc39785ba9fb7 0x229e1d688a68e5f 0x233a7eec3cd07c9) (w 0x2a842de4fdf895a 0x12ac35886b50e76 0x2924065880a9543 0xb3a7f0c2f51e66))) (q (q (w 0x3f8e06782b905ea 0x3f963ab878b039d 0x2c727f3c7e10ce5 0x337a73cc6c71cf2) (w 0x11142b84cdf8a7a 0x3f4e1608fd29fd3 0x223a7f5c337055d 0x39c087810d0126)) (q (w 0x163c778410f8dba 0x3bc613a8886911f 0x11ea7f6ca491041 0x55c256447b89f2) (w 0x35be19d8d6e9fdf 0x2a827f8c2831871 0x10fc1bb4aa19ee2 0xdc03a80771716)))))) (q (q (q (q (q (w 0xf345504f71806a 0x3ddc2564aa18bb2 0xae417a82ca9eef 0x16ec3578c7a9fe7) (w 0x3fde52488089feb 0x38f438d8e350ee9 0x3fe65b188a09c6b 0x22827fdc3b51519)) (q (w 0xef42d34ffd868a 0x3a8e75182d09fff 0x1f62800c63f1109 0x401631f9003801e) (w 0x2892803c6371901 0x10642d450098576 0x37ea805c3bb1722 0x177449c500d84ea))) (q (q (w 0x3602807cb891332 0x3c8c2504d8189fe 0x3bb670a8eeca023 0xe127acc17d1eb1) (w 0x22ca809c275066e 0x6141c550159eda 0x70c18e50178502 0x1c1c3c982cca033)) (q (w 0x364446047938576 0x3dee2928f7aa037 0x1323edc7db0c61 0x7147ff4ce599ca) (w 0x64413d838a9fff 0x8f410a8812a03b 0x192415d82d10196 0x228444288b904ce)))) (q (q (q (w 0x278c8098be90716 0x407e0c48d6f117a 0xb44810c0cb1025 0x3fac4429023976e) (w 0xcfc7fe87070576 0x22bc6b788bd203e 0xa2a80fcf6d0312 0x23403586930f2e)) (q (w 0x3db480f88628f2f 0xb4a80fcf6d1146 0x18dc60d50258606 0x225c53c89969837) (w 0x40a631b88e0a04f 0x3ff2815c3030dcd 0x59c092502d94ca 0x30166028570a05f))) (q (q (w 0xe1a818c9e3188d 0x379439c50338676 0xed41f15035996e 0x3fd281cc5e1206f) (w 0x3db44514ff58cca 0x407c0678d20a077 0xcbc443501f9eda 0x6248194887913a)) (q (w 0x28961638a24a07b 0x195a81fc0cf2049 0x29e445c50418852 0xc848178326a087) (w 0x24843778c9aa08b 0x33c3fe8b589937 0x406e5b4901aa08f 0x2342708c5411c21))))) (q (q (q (q (w 0x407c459504994ca 0xcdc1c3501f9eda 0xb32826c1892097 0xbfc15d8a492042) (w 0x347e17f8d1ea043 0x22a2827cf6d203e 0x10e439e50518bca 0x3ee416950538876)) (q (w 0x29bc4084fb99492 0x29bc40650559492 0x15c282bc2ff1492 0x41660c8838b011a) (w 0xe2c2b882490f2d 0x3efe2a28fbe8f2f 0x415282dc5e51f81 0x11345eb505585fe))) (q (q (w 0x3ee282ec5e10c3e 0x59c1bc4fb985fe 0x8545db83271672 0x417e53788249673) (w 0xb4a830c3c91bd1 0x17a831c30b019e 0x864579823d053a 0x1794564429d8c7e)) (q (w 0x2924537882095e7 0x37be3328deea0cb 0x419e15f82bd1041 0x22fa834c5ad1301) (w 0x413e827906b9eda 0x41b65248a6f0fd9 0x1b0c388870f2021 0x1e5e3cb8738a023)))) (q (q (q (w 0x15c256bc6db15ad 0x1ca2349cfbf0d26 0x1644300506f8ca6 0x18066f28a47196e) (w 0x120a838c545196d 0x31e2839cfbf000e 0x37ac1c590350a8a 0x1434225857098f3)) (q (w 0x41de1dd8488a0eb 0x8f283ccb950a61 0x41e283dc63f0432 0x3b7283cc7271e36) (w 0xf02213c903084e 0x3742a08a75081a 0x3d12001cc9f0006 0x41c439d440d9c7a))) (q (q (w 0x1c1c3934c9f8e72 0x13c3b587c89e8b 0x21c66483df08ae 0x1dae244857101fe) (w 0x3c92838c24d0b75 0x1f263b18c230f92 0x20ec16982e9107d 0x3c940f58cce9e4b)) (q (w 0x302464f507d8176 0x31cc24184890d62 0x1fc4422905920fa 0x13c45da8f9c9813) (w 0x3a5439287271e36 0x20fc42082c10e0e 0x20f283ec33f068a 0x2fbc64f8653203a))))))) (q (q (q (q (q (q (w 0x1404393872b0dda 0x41f460484ff0a1a 0x413c42987f1108a 0x327e59588489813) (w 0x30268278c371811 0x40760f5904f199d 0x3b7283fc2b905a1 0x3b7605d8489075e)) (q (w 0x274442a8b311091 0x2ec8278c0910b2 0x1b74804501da03a 0x120c231846510a2) (w 0x413c79250818176 0x215482d8848a107 0x20fa842c5111dba 0x421484150879e7a))) (q (q (w 0x2164429885b203a 0x1caa80ed04f1812 0x17a47e050838c8e 0x14444e888551092) (w 0x15044284fc190a6 0x20ec4ef8a2d0d9e 0x302442c901d1f82 0x1daa604d04f10a6)) (q (w 0x3f0653880ff0036 0x31e61c5828718f1 0x3f407c801713fd 0x114c62c878101ba) (w 0x15c460b8b2b0a82 0xd240c78deb0ada 0x421613a8ba4a03b 0x1efc3b986f70cd9)))) (q (q (q (w 0x19b622b87c50f86 0x19b266ec78119b9 0x29c466480ff07be 0x3efc2b89059018a) (w 0x63c66f90531a3a 0x19b42258c788cdb 0x337c8298d1d0ae2 0x63c66d8511031e)) (q (w 0x3f5266fcc090cdb 0x3e407f80dd010e 0x15b42b88541018a 0xd240c78c171986) (w 0x63c66d8cdf1fab 0xc8266fc5111812 0xcdc1c650598576 0xae417482cca113))) (q (q (w 0x423679e887ea117 0x410c442508f9176 0x424e6328c46a123 0x153284ac1dd07ad) (w 0x1cec1378ca70726 0x110462c43938716 0x3e412583930692 0x3cf445943938302)) (q (w 0x119c1c988770883 0x305c2418b3d167e 0x207c4a3872709fe 0x31944688707018a) (w 0x302666f8c090727 0x1e5a66fcc311165 0x40f442e47979f7e 0x3fa67f486a8a12f))))) (q (q (q (q (w 0x425a84cc40f0ae1 0x19b68278c090cda 0x25da84bcd6f10b9 0x426e17286db0dba) (w 0x1c5a84ec6270e2d 0x336c7ea509f8c2a 0x7e27eac511031e 0x425a850c0490be2)) (q (w 0x413c604866d1faa 0x302617488bc8cdb 0x14f421c8d1d0f2d 0x302416547978e76) (w 0x2092604c8db0576 0xb7c7eacb0301d2 0x1cb41be866ca147 0x1e0e01687828cdb))) (q (q (w 0x300a852cc0b0911 0x342853c0ff03e2 0x3ff2854c0b108fa 0x20f2855ca651452) (w 0x4202856c8550386 0x20fc38382d11d26 0xaec1be904f10ba 0x6f42889072a103)) (q (w 0x31643d687810006 0xd1c5838b171842 0x330c0c78c070692 0xe16880bb031e) (w 0x42040c78cdb0576 0x2c5e396866d1ade 0x41ce45e82e91101 0x14440c7901d0ed5)))) (q (q (q (w 0x21bc00cc0ff0032 0x40760c78cdb0cda 0x407417488ab0031 0x336c58b82d10176) (w 0x42ac15d9081031e 0x66396866d1ade 0xae4174800310c9 0x644208ffd0ffe)) (q (w 0xdf482783452156 0x42b2001c66d0e5a 0x327a00cca7913a2 0x6241be872d209e) (w 0x1c1c00c88590a22 0x20ec6b7885d0cda 0x1cb48278f410602 0x66001903106fa))) (q (q (w 0x2c5e05d818f214d 0xc33682bb05a2 0x2ffc4cd4c9f8032 0x40c66b788bca03b) (w 0x424a840cf4105da 0x31e264fc019193e 0x1cec29e818f20ea 0x218453c887d167a)) (q (w 0x21a43fa904d0a22 0x1c1c16880bb10de 0x327c6b788810576 0x3d0400c80030602) (w 0x215200cc0192126 0x11a476e875b037a 0x3efc24188591f7a 0x144480b802517d2)))))) (q (q (q (q (q (w 0x21143f88a710312 0x7ac66780bb1096 0x35bc42e80030cda 0xdf4396904f0032) (w 0x3c9405d8b3c98f3 0x624288904d0f2e 0xdf4396904f0fe2 0x333a63cc00318f2)) (q (w 0x1cb482781eb162e 0xc00c8c7906fa 0x2cf43cb40198cda 0x3a523cbc18f0a22) (w 0x84c058806f06f2 0x8f4068842f00be 0xe2a58bcf3d0486 0x1e5c0c789f10456))) (q (q (w 0x640c78cdb018a 0xe336800318f2 0x262200cc7ad0f55 0xc4298d6f0726) (w 0xe1be872d209e 0x1dd21c9ca4f1a75 0x3d2c459466d8316 0x139c234811c8f2f)) (q (w 0x1eae36d8b4689cf 0x3a0a5a3c5e91271 0x2e7263cc1c30c3e 0x2e7615584050e1e) (w 0x17641e687350b7d 0xa5c0ff4aa19542 0x327e36e82b91d66 0x313c78c8e3906ed)))) (q (q (q (w 0xb747b88f97193e 0xae40ee8eb305c2 0xe9c2dc4c4f8db6 0xcec5034c9f8746) (w 0x38e619c8e9a9a77 0xe2274dc5cd1265 0xe2619b818504f6 0x3b7628d83bb0901)) (q (w 0x375a50aca6f1429 0x11242a54f2584fa 0x399673284869ee3 0x148c5f08d691b9d) (w 0x7fa7decc2b0a56 0xfc0134fbf83aa 0x20fa013c059038e 0xbc0fb403f9116))) (q (q (w 0x1245a440598056 0x7e40e68b498086 0x3b6e2eb82831db6 0x168a83ac7d30a99) (w 0x24ea849c3a1074e 0x345468850a79afa 0x31ae0bc8c6a9a23 0x42ae6188d7d1151)) (q (w 0x1dec0d781b103e9 0x42b66978d430eea 0x3e7480c863f1079 0x1c943938f1b0a46) (w 0x33a442050af8e0e 0x212442a907d215e 0x2a72674c00310b2 0xc8408ce90606))))) (q (q (q (q (w 0x148c19b8c00953b 0x1c943938f1b0c76 0x11f45ea8a9c9803 0x33a62958bee953b) (w 0x42be3248a790e56 0x18dc858c5231f39 0x1c1c39287271e36 0x42d630685a8a167)) (q (w 0x22d46df85dd1641 0x42de0018eeb1152 0x17a40e190b50e49 0x36fc35e9027076a) (w 0x1a3485b8935131a 0x420400184d3147e 0x2a748408c3713a2 0x13c43038c48953b))) (q (q (w 0xc8439387251e36 0x3ff438382bb1d2a 0xcdc8004c37867e 0x1c9478d85231892) (w 0x31226dfc7070e4e 0x194c39550018ca6 0x35f454e50278a56 0x42d661888a8953b)) (q (w 0x401644689e12009 0xb4254eca9d2169 0x148c31b800f01a2 0xaec39387251e36) (w 0x30c445a50b58e0e 0x42e60249084a16f 0x32fa677c00f19dd 0x300265fc64f204e)))) (q (q (q (w 0x300665f8bd10e0e 0x320285dc75d0959 0x409c31f87270a46 0x40aa85ec7071f6e) (w 0x21b454184d31642 0x134c43c8a3f10f6 0x2a7400190811076 0x2c8652b88629507)) (q (w 0x21e41da80c51905 0x2c8454e8a8310da 0x32fc4304a83953a 0x3202590cc3904fa) (w 0x1c9478d85230c76 0x2c8261cc7071a26 0x30e4623887d1802 0x2a74840800308fa))) (q (q (w 0x420454189d11506 0x19b60bc866c9507 0x168c05f80c71a9d 0x17861da85e11cce) (w 0x26ae18089ab13bd 0x30c445b4a839506 0x19247db4a9d9c7e 0x30065a8893a9643)) (q (w 0x25f4576c6dd15d9 0xbac5e781c91802 0x264c4d0885d0572 0x186c50e4c019ade) (w 0x30e41bf87389873 0x22e437786651d2e 0x22f42da85cb116a 0x3bc1714c019802)))))))))) (q (q (q (q (q (q (w 0x427261cc2b91fa2 0x137c2404c838a32 0x3b6c2d08d0508ce 0x103c6178c7b0692) (w 0x19b46858eda997f 0x1eec3df8d050eb6 0x72c2078cbf0df2 0x31bc34c8697039a)) (q (w 0xa0c3328f15179e 0x24844ad89931342 0xc2b488811066 0x30046b785b50b96) (w 0x21747b688bc9803 0xcbc7f84cbf9ade 0xe047128cce9a27 0x19bc1a48b491a8a))) (q (q (w 0x103c07a837d185e 0x175c14186970d32 0x8cc76d4b498cca 0xe341c586330692) (w 0x1d540e6866d0fae 0x1bdc37c85bb0f7e 0x1a5c2078b490d5e 0x175c14186650d32)) (q (w 0x20cc490895b1342 0x167465f8d6f1102 0x2a0c00185691802 0x19b619d8e968c67) (w 0x3f23aacf6d1169 0x2fc468847d798c6 0x20cc6978c590f1a 0x26942f6828312b6)))) (q (q (q (w 0x381a600c3471506 0x1c60b84130a12 0x7240f981bd0eb6 0x31407c80d305ca) (w 0x31bc62c8349067e 0xe045fb8043180e 0x318e14185ed067e 0x30041c08bf117ed)) (q (w 0x236c45e82bb0db6 0xa0c4cd833f068a 0x394c54189a50bda 0x22044d08283197e) (w 0x37b2319c6331ade 0x328c6624bf18316 0xff47bb4c01994e 0xcfc35787330b76))) (q (q (w 0x3fcc45e43fd8cca 0x1cce3198d6f10ba 0x165c3e78e231969 0x16ec7fa83250eea) (w 0xb7403f81c90102 0x25f436e8bb106ce 0x20d44ad89211066 0xd9e3d5899b0cca)) (q (w 0x12a400d8b4d0b71 0x3e407f841301ae 0x11940c080c514ea 0xff439b85471763) (w 0x266c33285d306ce 0x22f483982bb0f56 0xd141a3834911b6 0x7ac0018569067e))))) (q (q (q (q (w 0x2a0c4d2895b1066 0x60406280f886cf 0x1b7421f80d307fb 0x2ec44be443f85d2) (w 0x236c39781c9087e 0x30bc61e873d0df2 0x256c41986650ba6 0x1ccc1b38a83134a)) (q (w 0x10fe3198d6f1342 0x7f4169803b1d6d 0x289c34c472f84ce 0x17ac80e87390d2e) (w 0x256c49085691276 0x289c5ff873c944f 0xe2c0bc899b0006 0xb4a0bcca83134a))) (q (q (w 0x1cbc0bc84a518a2 0x77436d82e101a6 0xae4174843f1336 0x2684399836701ea) (w 0x37920bcc6331ade 0x5e445e42e18826 0x183434b41799ade 0x10fe160895486cf)) (q (w 0x522170c6b105c1 0x6141c64417882e 0x236421f88ba8c67 0x1cbe1a28a8310b6) (w 0x13a6233850909d1 0x32dc28d84170911 0xb8465a873709d2 0x273420bc3250f9e)))) (q (q (q (w 0x50c20d869a8e67 0x13a465b851b1992 0x1f3c1708cb50e6e 0x32dc1b3441b864a) (w 0x13a627f85090e52 0x255601a80eb00fd 0x132513c52b2161 0x2e445c18d1507ba)) (q (w 0x30409b80a10eb6 0x3db483e40a18192 0x1da40504bff82f2 0x7c02e40a18f02) (w 0x119453a84130282 0x31462f68d0e803f 0xa0c651c5ed03ed 0x32fe015802f0fea))) (q (q (w 0x28420984e90905 0xe3439985ed08ca 0xd241a380030ad2 0xaec74a81150506) (w 0x228438388a510c6 0x1fec62c833f068a 0xaec81140a19156 0x61405044e98e0e)) (q (w 0x13a444283371fd6 0x228441f833f10c6 0x20fc4509021068a 0x1cbc1a2817917fe) (w 0x137466490348143 0x1a5c34d8f9d0cd2 0x1ca430686530c7e 0x13a642588450fe2)))))) (q (q (q (q (q (w 0x13a4513863f1f6d 0xe2c41e813502ea 0xa0c80b9013070a 0x20ea274c7070006) (w 0x13a6274872f9e7a 0x3992399c6b5090d 0x13a25ffc51b0776 0x13a60bc80a11eda)) (q (w 0x343e42d85ed1075 0x2a0c2748f3d1eda 0x37b63208ee889d3 0x3e3a711c6491dc9) (w 0x1b4c25e4e3f8db6 0x2ace36b8ab2897b 0x3dea732c6d71ed5 0x7ac8074e978a52))) (q (q (w 0x31fe36b8c7e9d6f 0x1c9a76dc6c11ecd 0xc41e84ee58e02 0x3ba61758a6e87a3) (w 0x2902786c5271e19 0xbd44564a418586 0x3abe37e8eae915b 0x353a7b3c6db1ef9)) (q (w 0xfec14e43a7874e 0x9e1dc8026853b 0x10326a7d0532069 0x348c3e4440d8672) (w 0x290636d8a408f93 0x3aba456c6d71159 0x1b6c5784eaf8c26 0x340e2f28d0295e3)))) (q (q (q (w 0x9a7a7c6dd1e9d 0x9ac20640278186 0x2262328088881b 0x1cba274c68d09d1) (w 0xcb434680a11c26 0x13a67b684e91082 0x3dae43f8fb910b5 0x3e7426e8bff1a9d)) (q (w 0x215430686530bbe 0x2ec5138cad0e52 0x20f415d82d120f6 0x28400187f1108a) (w 0x1a340bc8f6b0e0e 0x2ce43f54bff9506 0x218415d8b630196 0x1c1c396837d1673))) (q (q (w 0x1a340bc827d0506 0x5d45ff8d4f94ce 0xa1c139828304fa 0x2841c2838704ce) (w 0x41127bbc4e90d1a 0x13a445d4f7b842a 0xc345324f7d9506 0x13a4541837d03d6)) (q (w 0xc8408f83789f1f 0x194c11c8f9d064e 0xa3c14e8a270e52 0x6147c7883b17fe) (w 0x1cb41be838b02ea 0x1c1c27480a10006 0xaec7bb8337107a 0x212208fc68d02f2))))) (q (q (q (w 0x215430685df1e0e 0x2ec5138cad0e52 0x47c1338b6320f6 0x20f47be87070006) (w 0x1a340bc8f77066e 0x18342ef8696823f 0x289c656872910aa 0x19a47c7883b053a)) (q (w 0xc41e811f04e6 0xcdc34681790e0e 0x1cea08fcf7d1eee 0xc2b48cb5167a) (w 0x1f4c59f868d0142 0x1a3405090530ec6 0x8e60f58cbf02ea 0x121c2a683a11489))) (q (q (w 0x1ac437b86f9081e 0x1cf439c86970d32 0x19a411c428fa0a6 0x15a42f68b3f051e) (w 0x5d434680a10006 0x1c1c5338b388473 0x4d409d82390e5a 0x2840bc837d0716)) (w 0x3ddc19b84e90d1a 0xe2c0c2811f1efa 0x1a34050811f1a9e 0x11f89d2))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,123153825833025),(3,3136320309993406652420),(7,128657491853459),(8,128657491853475),(9,131952268165232),(12,8052374134403834237166280541282329),(15,5435901201037370804061388436307984),(19,454903697558937605),(20,10872832007),(25,10201727113),(28,1108004270019068039),(30,22542136057861),(31,6715299458700697673769),(32,382846103521140741),(35,4169428079253632917521),(37,9740061028098951421956),(38,9740205143287027277828),(39,9740205152083120300036),(41,14228750533),(43,66498742336049359281422377),(44,57177826205703),(53,14942214005766452543494),(57,869292046204256390),(61,563012082002927676),(62,463922444504809545),(63,95668115996806),(68,10323015092612445390802234088533407480576980598788),(75,941353489002733713),(78,1085498367919399057),(80,72540235158825964208119832),(90,12953264276),(109,68725987065881),(110,1252047977422446610),(118,819742003801809042),(119,117658147291287),(120,963870386419859607),(121,963870386419851410),(129,55617081717386495095152791),(131,10805747849),(132,16980598910),(135,65289927187904619238072468),(143,6899654302848160112664),(148,1053962173263544378),(167,53332488216599),(169,69827175915551),(188,1135039056016220225),(195,53332622778385),(210,123158188531864),(211,1085497266528452719),(219,105565130121280),(231,1324083581899038754),(232,1324114368627277863),(233,1324114368627269666),(242,819750800968704162),(243,1035923583082487970),(244,1035927981531652258),(257,828762948092846216),(258,8892159402078050238600),(261,3800295016303744548899),(263,91300464917759903246775568175559845587993152691765254),(273,137453383598263),(293,22541666254865),(301,126455314186407),(315,3837125451857222836232),(324,1582186420220897410657437207363590),(326,122105640140007374858846224),(328,58337570702943275355152518),(329,1085464828586475654),(331,1085464828318040198),(338,1085498365838729361),(339,869295894494970001),(341,128654404575399),(343,292766964148150304),(344,33249297426094276479590409),(347,1787960941326123026),(356,1008909132882002016),(365,855785096552431766),(368,21103989379940171804984614402153119750),(369,137451705688218),(377,9187347844052364296326),(379,136903694672041),(392,12953387048),(394,4685752250888431747114),(395,83019436843093),(398,4169419070954866581540),(399,104466155389082),(402,14794640053176776130566),(408,9335119974268373172288),(421,9335119983066211024996),(422,69822948040727),(423,193137991266184144307630505990),(427,869299743993495686),(435,1067415241476603952),(439,1148522920890466438),(452,35738289020945),(457,15033598048),(463,10872832067),(466,9076761955202013356184),(467,250093812170447533423001124868),(468,108312768168070),(469,13355991186),(470,116009349562502),(475,66498742336053757865033852),(479,11953868503918762827780),(480,11953940561512800755716),(481,11953940565911115702276),(483,1076457628526428294),(484,15302492357),(487,179226167279687),(488,3763460089245669244944),(489,179227241136199),(490,1753287),(491,1884359),(492,136903694803128),(505,14942340130748496445506),(506,4990022472863264961743147561582738),(507,112710814679174),(510,46733606461462),(511,67103352950434535405985812),(512,120407396073606),(513,129203489095814),(515,128657491853447),(516,564532698138107373520033136656),(518,20771013044145257318815120054573842438),(521,46734747738132),(523,95043005391671121643456576301857273867022248727150598),(525,6378228128968148191288796535735924056515727929739047015153670),(528,1085498366912733360),(529,132507124736176),(531,1139548160853319892),(533,15302434957),(536,15369609357),(537,62128917282833),(542,4169401045560368406553),(543,12550856857),(544,15033770080),(545,1085496718316232877),(554,12396644407632368042000),(555,12396716465226405969936),(556,12396716473473078755344),(560,123159329734800),(572,137455464046739),(573,963886882651070610),(575,3837377677628765667349),(581,125908645748947),(603,999917878962077846),(606,140203505017022),(618,9187487474335127896216),(627,10404346509174138716187),(628,6752080350258483699736),(642,69825498669088),(665,138553499295956),(667,140203907670182),(669,2150175607069896720337866078683142),(677,2576128491667288936085706539925510),(678,12913153249393756520478),(679,14462814860124271362078),(680,12913288357382577635358),(689,1008928926708973726),(690,1144037465621479582),(691,1144036915530088606),(706,57430765657770610398552216),(716,35735805788168),(717,9297717482045074227220),(719,98531291685284252786163750),(741,1080990369708310633),(752,153825576474953506718171306422704174997510),(765,549500184615862322),(768,11601929385436524732351451853645749638099435126790),(791,2271899778577775274351287710793772),(793,35738154827793),(810,1135039063399366828),(814,1108008118578200754),(822,572025879736918081),(823,572024229798092847),(824,13503521126143666995246),(825,13503584177088541573166),(826,13503584176538450182190),(829,8892393622246639665327),(835,1080995317913796782),(836,1144046262788374702),(837,1144045712696983726),(841,1416251143855298487097801214021464431364669446),(847,1148555360108003400),(859,486445941139071012),(884,140204713017564),(895,50033483800596),(919,100615514816536),(921,445906946349367316),(934,140203706269886),(935,1148522920622030982),(937,9777071615334374490116),(938,15302074468),(939,14499438098204019703812),(940,139105066270805),(941,14647012050793696116740),(942,1764762774112797123438590556241924),(943,14794766178158820032578),(944,15089733908562725355524),(945,15089787958356128956422),(946,9150611997834485768276),(948,3252489),(949,2271870063785038429046003174899716),(951,3219725),(952,3350797),(953,14351918195407746891782),(954,14462598659850004201478),(955,14610172612439680614406),(956,21103969166864883309640132546888278022),(957,1769946542816641042),(958,149741523498488979248837703033949887004678),(960,3252503),(961,25994783020972103023345680),(962,2875671),(963,3219739),(966,3252519),(968,3350823),(969,76473634730983856660488326),(970,869292046472691846),(971,123157853053024),(972,11252991316006586122306),(973,3187055),(974,9777152703221035737092),(977,1144019321196298385),(979,10872832079),(981,8523251547150365376681),(982,3252549),(985,3252551),(986,619044377066954497796087406760),(987,136901949841558),(988,2576168110887181895000464695066690),(989,14610298737421724516418),(990,292768064599334953),(991,14499618272979467206722),(992,15053020595190753755202),(996,1416249784221313715604778705854924835998793734),(1000,1139532766214004890),(1002,76473782489603825892761810),(1003,609123930057148783290159931400),(1004,10872832072),(1005,2515296122368746757360160516620332),(1007,94568872820780),(1010,132506990280815),(1013,92369849565224),(1014,139648849559678),(1015,125355198398564),(1024,837765198806908986),(1028,126454710026342),(1029,117658617004118),(1030,116559105376340),(1032,105563989098560),(1033,12215140498),(1034,9335169522662314254456),(1036,136350314676344),(1038,89070643593240),(1040,123156175143008),(1042,138549337931900),(1059,127006882062505),(1062,42041906578236107189073669304379392162),(1077,1053962173263904832),(1080,1085473624947933318),(1091,9297996777242667491372),(1093,563012080190693401),(1095,563006585048506409),(1107,8117526748223207784582),(1110,9408663734191557648528),(1122,102265454215226),(1125,1148524020670529670),(1132,12483231802),(1136,1053962173800874068),(1139,105015240040582),(1150,990909029164671124),(1151,50583374045209),(1152,9261238419632245866620),(1153,1139548160853319900),(1155,135802438246554),(1157,549497985189953586),(1159,1148524020402372762),(1161,1148524020402372778),(1163,140200283398314),(1165,1067470223769706644),(1167,1148520721598988442),(1169,8191327264458147020934),(1171,8043699254927503499411),(1173,30830486299435568262791184),(1184,869299743725060230),(1186,53332622680085),(1188,1085473625350602886),(1190,9408960980013569802374),(1192,68727060668476),(1194,968374536876777616),(1196,74357571995958167096451285),(1198,117110941827225),(1200,1067479020399337635),(1237,2039977),(1238,508942496182009901),(1239,1080989267109290089),(1240,1080990366620917865),(1241,53332421566496),(1242,62128917159968),(1243,11342651464),(1244,454914145604223049),(1245,8523224525002375504008),(1246,2271823009066154195719340926566406),(1247,563017030878896187),(1248,68726725025851),(1249,117110337847449),(1250,12349489173),(1251,1876077),(1252,869295894964674705),(1253,2150158270771006118228631549427716),(1254,1458197),(1255,864796144299327633),(1256,16980517093),(1257,106115624206505),(1258,125908645748885),(1259,463926292795432998),(1260,1085497264917782673),(1261,3984965149814423920681),(1262,486445391383207977),(1263,16712122537),(1264,1139541012483776675),(1265,53330676531259),(1266,105009870544956),(1267,828759099802132625),(1268,117110270738585),(1269,14295687321),(1270,17114800312),(1271,1148554808472830105),(1272,436884902144081945),(1273,16175112365),(1274,16712122561),(1275,1085473625820471456),(1276,68725987065888),(1277,14295572633),(1278,130306959974460),(1279,193140408490553001469529890820),(1280,68725181661209),(1281,68725315903508),(1282,16712122521),(1283,68727664713788),(1284,17114800297),(1285,9076798002144061595846),(1286,132506520494225),(1287,1126035161471426738),(1288,508942496047669280),(1289,470473738999737561901631340694),(1290,12349284424),(1291,869295345141883032),(1292,35738154827801),(1293,572010485164728352),(1294,4685981960860727042096),(1295,38387564223371075928989737),(1296,100065961246871),(1297,14295646361),(1298,1139545959749345443),(1300,1507511),(1301,53332622934081),(1302,53332622876737),(1303,136903627808937),(1304,14161477780),(1305,14295695507),(1306,9076770979996407218326),(1307,136905708183705),(1308,16711999672),(1309,17114833132),(1310,15772459181),(1311,16711999704),(1312,8523359633541422145688),(1313,16711606420),(1315,2150158270771006118235229424582662),(1316,1507491),(1317,136903627808952),(1318,122610177499282),(1319,1335444),(1320,16980418765),(1321,16711876777),(1322,4990007617582793537179848369430674),(1323,16711876791),(1324,1148555359906676951),(1325,101715093749800),(1326,1085498367919268009),(1327,2056376),(1328,959364587500781715),(1329,954858789118541908),(1330,1532088),(1332,139104060407956),(1333,869289847181066376),(1334,12953264275),(1335,12349284499),(1336,53332018757652),(1337,9408839395470833500310),(1338,47834460618772),(1339,74356833941526190025367704),(1340,139105000104109),(1341,138550947848237),(1342,21104029971996478267050501359605760006),(1343,1062975420973654229),(1344,869295345141883030),(1345,136897721180225),(1346,75565759788164616591442071),(1347,7010591510957722460310),(1348,138001259675772),(1349,9408965483613935558790),(1350,544992186539212836),(1351,9076626847213192241302),(1352,170159960631519699615196763131395841441798),(1353,7010605022307299836054),(1354,68725651243067),(1355,572025878931275821),(1356,1130524467246309524),(1357,117109935120537),(1358,16711491686),(1359,1040432130579177608),(1360,3732416491514145155935816598937638),(1361,1139543210835943593),(1362,16980418733),(1363,1062952328209211555),(1364,81915763957782),(1365,283744370790965256),(1366,76776013998561125484421298),(1367,9076766473646993752159),(1368,860223266982592544),(1369,1148520721666203798),(1370,1148555359034204350),(1371,9408708773487305965718),(1372,9297996750854388424749),(1373,1126002723462176941),(1374,8412724196295184293984),(1375,7932955736791659724950),(1376,4685981960860727042128),(1377,68725651243059),(1378,468414498119122961),(1379,51682885672982),(1380,499958389490360388),(1381,69827377856572),(1382,4169450606599229276177),(1383,4169450606599229415441),(1384,9408852908468806017184),(1385,544994935452770340),(1386,1148555360443547711),(1387,130857387352233),(1388,132506923606212),(1389,1108018015256764614),(1390,1139531116543770772),(1391,563017031214735420),(1392,311984466277949301900057903110),(1393,121506639339666),(1394,121507981541531),(1395,1126006022265561242),(1396,7010605019007892512914),(1397,4612172464368527048740),(1398,7932928714643804045465),(1399,4169401049959085973529),(1400,1040432130579177622),(1401,4464612024227000295492),(1402,554002134774620196),(1403,37782916828106975730958372),(1404,9371513465539636961300),(1405,328785314464317460),(1406,128655344099495),(1407,508942496182001709),(1408,3837138964855463813125),(1409,9076653869361651851427),(1410,1121531562246471833),(1411,328785314934104084),(1412,69521647352004485703180361),(1413,436889298781020180),(1414,7932955736791659724953),(1415,454914145604149268),(1416,454911396825079828),(1417,3837377677627759034388),(1418,454916894383218708),(1419,2832539045185421941822098421772814459996405909),(1420,752158315597078564),(1421,4169450604949156732964),(1422,7969961829224420925593),(1423,1062971021853065389),(1424,139104395681965),(1425,3726571092053158297625),(1426,15369535597),(1427,35738289143833),(1428,35738289135641),(1429,508960090381426720),(1430,968375087236694163),(1431,2056213),(1432,3726625148992582090772),(1433,4169432588350818648072),(1434,15368822853),(1435,436895897998401561),(1437,12953469097),(1438,67626139820052),(1439,50583374045204),(1440,16980254925),(1441,139104932823224),(1442,53330676514864),(1443,1116958685332807721),(1444,2765521095472337307060643700161447110086172678),(1445,1031393040654835732),(1446,255045572327589054522597621764),(1447,572019281996062790),(1448,4685981958111746515017),(1449,62128917061677),(1450,16711688370),(1451,454910297112125460),(1452,972894629849628806),(1453,1728660),(1454,118761551593620),(1455,68725651284027),(1456,563003284097548308),(1457,1532052),(1458,12953395348),(1459,68727664812092),(1460,8389402683),(1461,74961665948361059875356820),(1462,14832238733),(1463,16711983273),(1464,140203907670214),(1465,54432134520902),(1466,69827377741886),(1467,53332421566534),(1468,1040434329870999715),(1469,131403183644834),(1470,4990007617582793082266799927664660),(1471,69827377725500),(1472,4169419077551936348201),(1473,47834460635158),(1474,67626139820100),(1475,563000536661000252),(1476,126455112474729),(1477,104465954168967),(1478,9076793500193768792262),(1479,71335072429967475556556808),(1480,50583374045252),(1481,8032096675049588280127517135863814),(1482,995415926924337330),(1483,132506520682669),(1484,756671264898981928),(1485,31435797966661147397750805),(1486,470473738778327091771545469074),(1487,1126035160867070115),(1488,69827377856604),(1489,1148550411902738615),(1490,3726571092053426774024),(1491,1058450378587562157),(1492,8191327264457341984921),(1493,855784546460819582),(1494,1148553159742546110),(1495,9408924976504311513222),(1496,149741523498481552817859910327394908708870),(1497,1058443780578132131),(1498,1067482317055287474),(1499,1126004372998037667),(1500,74356870862036485904154771),(1501,563017030879158357),(1502,9408965512754617630815),(1503,1085496714625130659),(1504,468418894219214865),(1505,9150666049826107293801),(1506,3726625148994528288776),(1507,12953469081),(1508,139104932823233),(1509,563000536660934676),(1510,495453140528439334),(1511,572019281996062758),(1512,102266124640317),(1513,4685981958111478079561),(1514,1876180),(1515,4169450606598088564781),(1516,100058309795849),(1517,292766964148150297),(1518,4169450606598088400937),(1519,414377899861377029),(1520,1117021365079736440),(1521,7083986620201862242329),(1522,1139543211641208872),(1523,1135035763589218428),(1524,508942496181854240),(1525,1053962173263855674),(1526,1139527816195817516),(1527,1139548708125474840),(1528,508942496181723153),(1529,1507475),(1530,102261628313658),(1531,40877614981350712323733611348555407368),(1532,16711876801),(1533,436884902009765913),(1534,137455463973027),(1536,17614197983535865760860709009420877840),(1537,436884902143983641),(1538,18777495616068100017757319070585438214),(1539,382828510462550021),(1540,138549807513658),(1541,1507349),(1542,9335119974268373672000),(1543,116561186070612),(1544,2056340),(1545,1139548708125802560),(1546,16980344958),(1547,50583239335955),(1548,7822284248205931012121),(1549,9335137999113987948588),(1550,1139531666232287316),(1551,4169292949822187536409),(1552,436871705521192977),(1553,2576128492272046993798200480104454),(1554,1139547059931512876),(1555,139104395952301),(1556,16980345051),(1557,1139547061341618296),(1558,463926291855884326),(1559,572024230469492798),(1560,2039991),(1561,1416251145683230387555718943855657895103545350),(1562,684609272277508120),(1563,1139510769806221375),(1564,41543364910558221952397592528558506136),(1565,131949516365865),(1566,572019281995767867),(1567,53332018872345),(1568,628941247846624910751009652919),(1569,16711680064),(1570,4169459613798484222000),(1571,16711630906),(1572,128657491853494),(1573,18611139252880031170941630281695674372),(1574,3837377677628564643848),(1575,628946386260865515406151196824),(1576,92367097831529),(1577,1080995318115123374),(1578,609122116668086099922378760200),(1579,2271892346101135253292025345753104),(1580,119688341966159519812812806),(1581,1677885447),(1582,16712130686),(1583,1080992568060772464),(1584,16710697024),(1585,12354458135183916812257543214399433183868190325413090529845254),(1586,69823350923289),(1587,139103993372892),(1588,1080969475564830879),(1589,119686534126683053747281926),(1590,12953510066),(1591,4685981960310971211824),(1592,571992890763747369),(1593,53332421550100),(1594,83015275585556),(1595,7971266780119782930207345771823140),(1596,508963389520060457),(1597,572024230469492830),(1598,16913473660),(1599,140201826934967),(1600,1053962173263708200),(1601,563017030409297997),(1602,1212563),(1603,16711876823),(1604,16711483432),(1605,11275272232),(1606,328780366661976081),(1607,5704802324),(1608,1581239),(1609,138551418626172),(1610,973051399391511442648450875398),(1611,69826572148783),(1612,69825498406943),(1613,138546988474418),(1614,8523825231),(1615,60480119693379),(1616,572010485097603098),(1617,4464620998986635198472),(1618,427859558866821140),(1619,427877700808679444),(1620,571989590349651988),(1621,14462679751585358856222),(1622,1139548160047939757),(1623,292766965087723561),(1624,292766965087592473),(1625,797228950245154852),(1626,105784551419031454325391380),(1627,2576145827663652890332513010057222),(1628,46734747607073),(1629,16107708528),(1630,490942942623146004),(1631,756671265435557895),(1632,508942496047669273),(1633,6510207008),(1634,17614096571487847502423012084151386128),(1635,9224480020230516654214),(1636,46734680629268),(1637,62129386938416),(1638,292756517445337105),(1639,1116998271979683988),(1640,1116985076766376001),(1641,864783497633628281),(1642,756688310215057473),(1643,106115288596520),(1644,12953510036),(1645,2147688455),(1646,119989060580864306060607496),(1647,16711942240),(1648,3837251552646923583513),(1649,53330676506672),(1650,5354813648654648176182131672875017),(1651,1116998271979683861),(1652,9335183028513393541144),(1653,10201071640),(1654,9335183033460592312404),(1655,128657491853384),(1656,508942496181854233),(1657,35735805804564),(1658,283744370790965268),(1659,436883800551792660),(1660,486445941138989091),(1661,864785694038827049),(1662,609123930094064865855935275090),(1663,1139531664889217068),(1664,1139541013222342768),(1665,4464598510128509558820),(1666,1260140483612286810789112826616193675690033156),(1667,508942495980527641),(1668,76169189383025538523013145),(1669,382823562593116179),(1670,6346436628220253446184),(1671,9150341748867803717656),(1672,88859885123836129285840904),(1673,4686036006802416951337),(1674,468400752277348360),(1675,7083837977222755590164),(1676,8449171795641484419092),(1677,62129655578703),(1678,6174711875),(1679,12215197849),(1680,1491092),(1681,6510313551),(1682,563017031214604365),(1683,8389304379),(1684,572024230469525566),(1685,3837251568591855493145),(1686,292766964349345809),(1687,292766963879583761),(1688,554629177676250378731163729936),(1689,628911625031406149845175746576),(1690,50583642480708),(1691,864746659497156672),(1692,15033966688),(1693,68727664713793),(1694,7821797812163685064724),(1695,3837377677625946963973),(1696,1466426),(1697,571992890830872617),(1698,508942496047636505),(1699,3578961117263801163801),(1700,572025879401341013),(1701,572025878663045180),(1702,8389492795),(1704,1148553161084854494),(1705,14295695542),(1706,179),(1707,3837386685926659637270),(1708,328785314866995220),(1709,486447590608248900),(1710,277332120402588647808542720049),(1711,100062336819269),(1712,499956736397221924),(1713,508942496047636512),(1714,481942341511651369),(1715,837701419279785993),(1716,9335169526511678734456),(1717,563003285440004155),(1718,125352446599209),(1719,69827377668161),(1720,8892398122548403322938),(1721,4612235519711112863829),(1722,563003285440045115),(1723,563017031214399533),(1724,68725584339004),(1725,328798509677617172),(1726,382846104863318041),(1727,3984965149814021595204),(1728,8153947324870419882025),(1729,16711950551),(1730,4612154448320548675625),(1731,1085473625417818272),(1732,631424986975536369779744694342),(1733,4612172464368527114300),(1734,4612194980717128228937),(1735,77078097811945552831226054),(1736,14295720089),(1737,5071211533911136053717542293135494),(1738,129205166981283),(1739,1182057926747326108451040083808557375556730884),(1740,262469585527588075253608267780),(1741,1107986124788408470),(1742,9408852907919050186912),(1743,8412706208291128754380),(1744,819743653069250706),(1745,38387305919409498479984711),(1746,1025940459859831897639683445871024984561860612),(1747,215510050996295),(1748,631424986975923723333533032598),(1749,16711639209),(1750,1121518367436087494),(1751,9187316311155169304637),(1752,436884902144081951),(1753,138550948839547),(1754,1108018015256764582),(1755,508960089911664705),(1756,1139543212245614718),(1757,1026939476592181396),(1758,139104999973077),(1759,9335065914029743022141),(1760,1139540462795399294),(1761,3578997148809330630676),(1762,959368986084155450),(1763,1080995317913796799),(1764,486445391383535689),(1765,1876053),(1766,837726161378795578),(1767,16980476139),(1768,572010485164728400),(1769,508960090381090833),(1770,16980336853),(1771,4169459613798752452653),(1772,4058752127208774099017),(1773,16980590701),(1774,51682885673030),(1775,463922444504834121),(1776,9372031486712725946576),(1777,69826371108955),(1778,2576170576490284032236265043787782),(1779,172882219830605574496700169146098136514566),(1780,990910679707459780),(1781,572019279445483552),(1782,1085497817693896828),(1783,4685981958661636407358),(1784,609135416070086959987015729304),(1785,508960090515644448),(1786,16980418772),(1787,1148550411634393254),(1788,1040435979809480854),(1789,562985691710357549),(1790,68726725304412),(1791,3837386685927331012616),(1792,4169428079254102941704),(1793,2150185509078721673959301611405318),(1794,68727060914236),(1795,21103644591356310488466182758950109190),(1796,6571758233337557480155957537341444),(1797,136904298897591),(1798,4612172464368527310916),(1799,136904701305001),(1800,4685981954812607651913),(1801,508942496182009897),(1802,436884902009708561),(1803,136903627645081),(1804,980486294547367123758996799548),(1805,8389353532),(1806,68725987041340),(1807,12953395221),(1808,119988322720105807885680644),(1809,1085497816955330684),(1810,81915763957768),(1811,1393944954803470532306562123364968728857985028),(1812,628948803854353926367921750168),(1813,83015275585544),(1814,68727664812097),(1815,4612122919273994133529),(1816,17114800321),(1817,9335178537559022805112),(1818,170161456154991821848579477339871432015878),(1819,172881887523589297107181947861687311925254),(1820,572025879736623149),(1821,8412553061708635938874),(1822,68726657876013),(1823,127006882062499),(1824,1085498367919104169),(1825,1148555360108077215),(1826,1148555359906701527),(1827,4169450606595940687881),(1828,508966138500227081),(1829,102262165545018),(1830,14228693133),(1831,468430992672432175),(1832,9408852906269715611846),(1833,35738289045529),(1834,119687235224564391571881990),(1835,96768365756455),(1836,207996898847158477818741964804),(1837,69825498669136),(1838,53331683155989),(1839,16980475997),(1840,968391031162069145),(1841,4685981958661636636710),(1842,1148520721598955670),(1843,3984965149813551693844),(1844,68726658211900),(1845,563009333223923732),(1846,1144016568390230077),(1847,1531925),(1848,9335079445721561866444),(1849,38387453524891685003911241),(1850,69827377766460),(1851,101166412513432),(1852,972895729294401689),(1853,1040432681274597526),(1854,9076883580983415718054),(1855,1148553160010981566),(1856,572025879736918108),(1857,508966138433806372),(1858,9408965512754818957487),(1859,869297544769233072),(1860,10404391531424638001170),(1861,8117540287063797284998),(1862,16783227644741282626526855608829870089),(1863,572025878931316781),(1864,77077839386373590229467290),(1865,16980590685),(1866,139100973129882),(1867,1139539363417989216),(1868,572025879736934462),(1869,1026887242541228104),(1870,74357461130824696754151574),(1871,9408668240540568248489),(1872,68725986951193),(1873,12886114368),(1874,1107986675685277831),(1875,77078245480485829914345686),(1876,77078245480485829444559047),(1877,563012082338439193),(1878,563017030879060028),(1879,4169446102449913290797),(1880,1148553160883134647),(1881,9076626847213796245663),(1882,828762948092846232),(1883,136354877743145),(1884,125902605230140),(1885,2535494342074613157971242221117446),(1886,436899746289295377),(1887,999917328065290387),(1888,69520023853911953403691110),(1889,1108016365720379555),(1890,454916894383218713),(1891,139105000055013),(1892,125908377247917),(1893,9076667381809868628134),(1894,1117008714118381652),(1895,1144042962843959422),(1896,1148557008570163405),(1897,1026939476592181401),(1898,139105000054957),(1899,16175161573),(1900,9224430485583491866778),(1901,127005875396777),(1902,55531042127949),(1903,16711876734),(1904,8744815141316914987162),(1905,1053968771273293926),(1906,17114833116),(1907,74356059205296692592320662),(1908,12282175635),(1909,136904298651801),(1910,1416267478073626072373962707948508976198696966),(1911,563005485268705340),(1912,6862963450293881544745),(1913,12349366420),(1914,139105000104171),(1915,9335137999113988702390),(1916,121504558719084),(1917,1139548709065425078),(1918,13540261456164526620678),(1919,69827176415279),(1920,120960574849172),(1921,106115288711288),(1922,563003285440069652),(1923,3984965149813551734804),(1924,4464598510128509558804),(1925,122608365330557),(1926,8302007727800557240468),(1927,6715101288771416137748),(1928,4685981961410013003867),(1929,21103786607843360405955800021114101766),(1930,3837377677625947004933),(1931,1139539363417989302),(1932,12550865044),(1933,16980590797),(1934,17114833101),(1935,12550627475),(1936,131956697014313),(1937,1053968221517553861),(1938,4169459613798752591917),(1939,8855446054062535483441),(1940,9298276037813899034733),(1941,3837251556495415623705),(1942,628946083992408995423637078056),(1943,16711491747),(1944,12953395363),(1945,12282175636),(1946,69827377856557),(1947,68726725287996),(1948,105007723020336),(1949,12282380457),(1950,1499305),(1951,4612140932572992053308),(1952,2039992),(1953,1053962173263798330),(1954,16980345019),(1955,4612140935321771122748),(1956,12953542825),(1957,12550856873),(1958,1053965472738410592),(1959,76473782476090278030008454),(1960,1053962173935091798),(1961,2040001),(1962,16712130753),(1963,16711688376),(1964,123616244075262640916799494),(1965,68726724976685),(1966,1126035161202704531),(1967,9372085528807870210174),(1968,69827377856577),(1969,130300651741249),(1970,128658230165717),(1971,1126026914529992873),(1972,125352446664809),(1973,136347495235608),(1974,1499289),(1975,69827377766445),(1976,172882219891447854267765631997889447329798),(1977,3726467505962992566307),(1978,139104060407995),(1980,131956697145449),(1981,75565907348601459247964306),(1983,1148553160681996466),(1984,76473708743158827383627896),(1985,1148557009711120606),(1986,1040432681274646680),(1987,1062978170289602773),(1988,277332120513269112250800029745),(1989,5172633493308538213648956292317342),(1990,631414406587574302241830600838),(1992,140203907670230),(1993,74962034905764931726647416),(1994,132507124990097),(1995,596756921190862108112477814918),(1996,76473302856242410617045036),(1997,1053967671761666148),(1998,1053962173263577112),(1999,105007723020320),(2000,9150670558377631498360),(2001,9150670558376892497964),(2002,941309501624582152),(2003,869290396399902854),(2004,129207985799341),(2005,121502545199136),(2006,140204578537635),(2007,76473192162267170082062360),(2008,75566940483363176556175494),(2009,69825498456123),(2010,69827377766465),(2011,16980476091),(2012,136350784495736),(2013,9150413820758177284180),(2014,1139547061341659256),(2015,828762948562657443),(2016,277327888645634573858154684436),(2017,69827377725505),(2018,14361993223),(2019,572010484829167686),(2020,572010483352567839),(2021,499958389490360356),(2022,864780199165861952),(2023,864791744641966144),(2025,619044377066954497796020174998),(2026,5111776351606322749727233556013180),(2027,53330676391977),(2028,20771682447852075387847992645631098924),(2029,101167016386644),(2030,3837386685926861209608),(2031,7896044184760928911382),(2032,963870936913879126),(2033,117110270664857),(2034,163421989308510949497330778116),(2035,14462814868921438257198),(2036,72846562344906769115611168),(2037,35737148137504),(2038,123157651538016),(2039,423386199232077855),(2041,12282306713),(2042,4685981958661636603942),(2043,126456186421350),(2044,12215025722),(2045,4464575992130372706340),(2046,837769594772398143),(2047,3837377684775725506565),(2048,9335119983066211598509),(2049,1053962173263659080),(2050,9335119974269178150956),(2051,76473450488741795449864232),(2052,139104731414715),(2053,3837377678728411848740),(2054,562985691710332969),(2056,9261296970277437530260),(2057,35738289020969),(2058,15033639008),(2059,35738288988177),(2060,4169419070954866581545),(2061,7859177750649753051200),(2063,1008911880922800255),(2064,102816552394905),(2066,16711360660),(2067,139103322087597),(2068,76473450488741795987030100),(2069,136905708208281),(2070,828762395517657151),(2071,119859586490514),(2072,1135007170179014721),(2073,68723839320096),(2075,3837377677628564643910),(2076,4169419070955336572998),(2077,12886155328),(2078,68725986828350),(2079,16711852185),(2080,8855504637150434468012),(2081,1139548156893438064),(2082,9224353924389826543762),(2083,972894629849907353),(2084,123157651128378),(2085,35738289020960),(2086,53330676531245),(2087,139653010686105),(2088,100063679160421),(2089,8523472958),(2090,105564458917952),(2091,116559575195732),(2092,137451705688234),(2093,4464566979983315640356),(2094,4169419077551936512045),(2095,1135008272040009852),(2096,8412706208291262996684),(2097,136903493230745),(2098,123157651595360),(2099,15033852000),(2100,129757405282400),(2101,17046904958),(2102,139650326012030),(2103,1139548159443837101),(2104,4058752127208773902383),(2105,138550881255464),(2106,15052975561944064507934),(2107,454914145604182036),(2108,76473782471585027591725234),(2111,1499284),(2113,139104395952333),(2114,3726571101399275610120),(2115,11342643224),(2116,35737349496864),(2117,12282306708),(2118,136351723749416),(2119,16643981352),(2120,1139548156892938284),(2121,59380608049219),(2122,109413689270439),(2123,9297843630117667479576),(2124,490945691871977504),(2125,57430728741757866698653782),(2127,563017030812082268),(2128,4464440855001540362265),(2129,5111776351606322749727234160140412),(2130,101161244467268),(2131,9297717506237014548505),(2132,85222352920661),(2133,1121443040821846041),(2134,11601828991243265179531853938050192905417196109830),(2135,9335137992513898610712),(2137,9335137992514838134808),(2138,9335137992516516143256),(2139,16711975012),(2140,3726571101399275610137),(2141,15620193723154022133408868727414456324),(2142,9335065914029139886120)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478501,get4 s2478501 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478501 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe141418d1f10c5 0x28441f88a1065a 0x28608f84e90d1a 0x1b9a08fcd410595) (w 0x1a340bc4135898e 0x26e428c85e082f3 0x35f405042398c36 0x37940628ccc851f)) (q (w 0x1a5c34c8b49081e 0x199402c8c9f1996 0x2a0c050828303d6 0xd1c1a480030ad2) (w 0x30041e884aa80b3 0x339c2328ccd0826 0x253c84d898d18de 0x1a341be85cb00b2))) (q (q (w 0xd1c1a48a830506 0x28407a8e9501de 0xae4383832104b6 0xa3c19f81eb02f2) (w 0xa76141836680b3 0x42245f08ba71135 0xa74394852b0a46 0x266433285d70302)) (q (w 0x5e438380a10506 0x37944e68ccc853b 0x1a5c34c8b49081e 0xae40f58665193e) (w 0xd2400185691506 0xa0c0508ccb068e 0x6462c43678bda 0x6666684850826)))) (q (q (q (w 0xd9c84d846519ce 0xa742f68fc51996 0x3bc14780590b3a 0x28414180f506fa) (w 0x96c74a80031506 0x5e415c87070642 0x28202cc1eb067e 0x1b747e980d307fa)) (q (w 0x1c1c0f5833f00b2 0x44663405982f2 0x1ffc1b388d4851f 0x1661a2805911b2) (w 0x1b2414ec0b708f5 0x16436d82b908fa 0xcfc0bc8e950e0e 0xde66be893886cf))) (q (q (w 0x318c00c80ab0f05 0x35f41fe824b191e 0xd1c1a480c51a8a 0x28466581eb197e) (w 0x31aa00cc5ed0506 0x2ae5fb8d110f1a 0xd9c252801906f1 0x1b6c54182b90142)) (q (w 0x359c055401980b2 0x23643ff88c90bda 0x1642da86db0032 0xa0c19f8347068a) (w 0x28200cc2b90142 0x2c1a00cc01919e2 0x2a0c45d405999ce 0x394a1b3c0190157))))) (q (q (q (q (w 0xd9c370830d205a 0xdf40f582830032 0x423400cc0a101ea 0xb82055c0ab1506) (w 0x183463d8f2d050e 0x13fc28487291762 0x21ec59f86650ba6 0x1a34396886f10ea)) (q (w 0x37ac0bc87070032 0x314647818119b6 0x22da1b3c0ab0142 0x183479e89b1143a) (w 0x86444943798d1a 0x14ac2918b3f1ea2 0xcdc1bc872909fe 0x3140c08003071a))) (q (q (w 0xcfc19080a10156 0xd9c0bc87070576 0x22ac3b943798692 0x146c02e876d1e7a) (w 0x9f40a08145002a 0xd9c1bc828706fe 0xcfc1a48e95022a 0x3fc66d8deb02f2)) (q (w 0xde60508181018a 0x6443a80d906cd 0x1cf21b3c0a107fa 0x22c46f786650952) (w 0x3cf434689b1116e 0x2ac1fe837906ce 0x329c17043678142 0x2fc4170cc2f0e7a)))) (q (q (q (w 0x1b743328fd3067e 0x64431886f10f6 0x336c6f581790e0e 0x34c0628c8f0302) (w 0xde61b380a107fa 0x105a1e8c2e9157d 0xc2b4828706fe 0x323c0c08cdb1bd6)) (q (w 0x105e1a480a1018a 0x105c34c80870835 0x22ac4d888b70cca 0xd2474a811507a2) (w 0x15a40bc868d067e 0x336c6f582bb0006 0x314647818101fe 0x28405583fd01a6))) (q (q (w 0xd9e1bc8367094a 0x3cf445b866505c1 0xde41b3905317e2 0x323c0c08cdb1bd6) (w 0x4022170c0a1018a 0x21b214ec47d053a 0x21e42ef8e67076a 0x21343948cad0c1a)) (q (w 0xe3419b8861174e 0x1b6c14e84a5082e 0x6443788631bf2 0x60406282e10006) (w 0x28405583fd01a6 0x3a5408a87070576 0x180214ec179067e 0x2a9445a89af1c8e)))))) (q (q (q (q (q (w 0x1a3450c8337110a 0x1dbc00f43679156 0xa1c1bf827d0eea 0x1424394860d06ce) (w 0x119459f841309fe 0x60407f8cdb1bd6 0x4541a480c5191e 0xaec19082091d2a)) (q (w 0xa7479e88ab0e0e 0x5e405080ab067e 0x106c02288a8803f 0xcdc4428aa5135e) (w 0x22ac00f8417071a 0x3a5408a829d1e7a 0x15a4346833f0692 0x336c6f581790006))) (q (q (w 0x314647818101fe 0x218200fc0a10156 0x1b6c74e429da17a 0x1834787436785d2) (w 0xde458b872886f3 0x2a9445a89af05a2 0x9f414e8367110a 0x34c00f838b04ce)) (q (w 0xdf40c080c507fa 0x3d4346872d08fa 0x2ac05080030032 0xb840bc87070576) (w 0x5e617487aa803f 0xa764328f3d1141 0x28400c82e198ca 0x34341c64019803e)))) (q (q (q (w 0x269200fc1811a8a 0x267c0018d6f1f7a 0x168a050ca830032 0x3ef44cf43798c4e) (w 0x1fa21bfc0030032 0x17fc18a44178f22 0x16f218ac7390ce2 0x3a6a20dc031005e)) (q (w 0x1b44372447b8bb2 0x121e066881c890b 0x121442d44e9859a 0xdf4775904e890b) (w 0x2c1480f45cb8e5a 0x12140f5837d0da2 0xae405084851f76 0x130c1d284e8890b))) (q (q (w 0x20ec52b86d10572 0x1214050884f10b6 0x21fa2e5c5cb0bc3 0x17842e5896d1fc6) (w 0x2152242c0a1090a 0x121441f45cb93e6 0x17fe82b88728bc3 0x18060508485115d)) (q (w 0x18042688485208d 0x1b1c6dd44858bc2 0x20c45ac46019536 0x1cb41be904f099e) (w 0x284242896d019e 0xc0c41f40a18bc2 0x271c38f448585da 0x19a64f087288bc3))))) (q (q (q (q (w 0x21623c8c64717dd 0x2d6c24e47e993a2 0x216c17588ba909b 0x3bda050c0a1090a) (w 0x1c4400848938c8e 0x26c6791849a935f 0x26e6361870f0e22 0x32b250ec2810c65)) (q (w 0x14847c94a278e0e 0x299e61888ae948b 0x381c5ba4a9b9506 0x147c2dc866b0a96) (w 0x9bc1408b7f0a16 0x17442c78181071a 0x189c7034abf879a 0x2c5e0c080fc960b))) (q (q (w 0x22943fd8abf1161 0x37c255fc0a11156 0x22a259cc4c30d9e 0xf5c6188b39157e) (w 0x28454d80f50b6a 0x2ce62668a3e957f 0x2ce45a4cfb51165 0x2afc54d8c31116e)) (q (w 0x2ce60668012957f 0x218a5d8c0cd1011 0x2a6c5a484cd14a6 0x90255fcc31157e) (w 0x2afa5a4c429042a 0x209255fd0b70676 0x2afc63e4bf19466 0x2fde3778c9c957f)))) (q (q (q (w 0x22125ffcbd5157d 0x382c5ff4c638672 0x1c3c3888c4898d7 0x3344098bb71d92) (w 0x384c442833f16c6 0x329e43188b91c72 0x218c5edcbdb1109 0x31ac19d8ca713e6)) (q (w 0x329e5ff8abf0142 0x22e25edc9f317b5 0x218c1978bdb1a26 0x28465388d918d6) (w 0x13345294bdb957e 0x40ca5edcbff17b6 0x16542dc4c6b8302 0x38da686c5f5194f))) (q (q (w 0x15bc7398447089e 0x15041e685dd16ee 0x353e3888f229a3f 0x122c2d886030d92) (w 0x22dc36685c10b5a 0x22cc15d818f1a3e 0x22a445287fb1162 0xf541a4834710c6)) (q (w 0x27c2245c4c317ee 0x122c6b3c8b30676 0x27c4459448b9862 0x37be1978deb868a) (w 0x122c6f8cc6511b1 0x2f6c5ff8abf0142 0x22dc0c78d1e8917 0x22943fd88b11166))))))) (q (q (q (q (q (q (w 0xd241a388631152 0x295c51f8d6717ee 0x1c3c3888f6497ef 0x11bc36782bb0d92) (w 0x13d46c94bf797ee 0xe46d68c4109d6 0x225227ac6d108de 0x1ef61a288770f7a)) (q (w 0x2fdc46c8a571bdd 0x2ffc55f80a10916 0x334410448b97b6 0x310632185aa97ef) (w 0xbde17b89d51485 0x37aa4eac9d5059d 0x36ac46c8daf05ee 0x2845ff8bdb0916))) (q (q (w 0x269217bcc7d157e 0x1f0c22c448b9ade 0x380c1f24abf8ee6 0x19ac255846b08da) (w 0x275c2dc81cb0e6a 0x255c1e6858f0bd2 0x25ec41780a10092 0x2ffe63580a097b7)) (q (w 0x24e44d2899117b6 0x2afc1f34bdb85ee 0xf9263ec3470692 0xa0c63e4d1f8766) (w 0x12468f8d2f071a 0x255c41781810bd2 0x31f619d80a10ad2 0x1aea6b3cd450141)))) (q (q (q (w 0x1d742538593215a 0xd1c1a486ef01ae 0x19c415b890a9b27 0x129c6c987370002) (w 0x1f9c58b80d70952 0x24746978c5900d6 0xc3c3778957105e 0xcec1a383490142)) (q (w 0xade0c080a08003 0x1242f4800118f9 0xcec6b380a112f6 0x26945ed8bff1322) (w 0xbdc43f82f71272 0x3a410a8ae88003 0x130452284bb1d16 0x2e9c6be896d1d9a))) (q (q (w 0x16d444783d71136 0x129449c88310142 0xbdc4d282c10dba 0x2ba66be80a0894f) (w 0x3a2c2158b490791 0x226c2218a451bd2 0x359c15b899f055e 0x2ba44b68ecd0982)) (q (w 0x20c419d84a71332 0x24e443f8991134a 0xcfc00084a505ee 0xbdc4d280a118d6) (w 0x2062000c2f71176 0xade16780cd1d6a 0x1834553829f1e51 0xcec0668acb1032))))) (q (q (q (q (w 0x226c245896d05a2 0x26944c882bb1d1e 0x2c9a000c2f70002 0xd144d280a1065e) (w 0x617b800111b2 0xcec1a383491dd9 0x21fc4ab882f123a 0x26440008987207a)) (q (w 0xf267a582f7134a 0xd1419789f10141 0x261c4d283c911b2 0xbdc45d82f70002) (w 0x2821e4cbd50003 0x2eda253c2751432 0x2e9c40c8ec9135e 0x129a4d7cb63019a))) (q (q (w 0x26bc44d89a50676 0xf2417b8001067e 0x1f02000c2f710fe 0x26921e4c62d0c32) (w 0x600082f717fe 0x23641a28b290141 0xf22000c001094f 0xae415b49af8a06)) (q (w 0x25b405080f505d2 0x617b80010916 0x3e2215bc0cd1031 0x2b2c5bf841909be) (w 0xbdc00088ba8917 0x46188c368003 0x20661eb8e2885ef 0x15046f98feb2121)))) (q (q (q (w 0x22a445888b3031e 0x1c1c6de8c3110c6 0x2a0c4b54a459536 0x2ba63818cec9537) (w 0x236258bca831259 0x2845228b499652 0x26c2522c2f70002 0x26c636187030e0a)) (q (w 0x25925edcd831489 0x2a6c00c82831806 0xb445128fb09537 0x11bc01c82bb0e0e) (w 0x40225ffc4c30d9e 0x300e3678a9b08de 0x236467889e31309 0xbdc0008bdb1806))) (q (q (w 0x2242601c0a1148a 0x2a0c0248967210a 0x259263ec70714f2 0x31f446c8a8313c6) (w 0xbdc00080a1162e 0x206258bcbdb1806 0x130c5258a3f05da 0x28407a872d162e)) (q (w 0x2d2240ccbdb148a 0x2914541887317fe 0x2064050800105ee 0x42ac17688ae9033) (w 0x2a6a09ac6cf026a 0x284522813505ee 0x4d640c800113a2 0x130c29489b10e4d)))))) (q (q (q (q (q (w 0xbb41ec84f49537 0x2f444f843d98986 0x2ffc46c8aa50f7a 0x4d405082f71536) (w 0x4d652288190002 0x360c39683d910c5 0x291409a8a8310e6 0x2846d58b48826b)) (q (w 0x25b209ac13505ee 0xbde09a800106fe 0x26642e281c903ed 0x2ab44cf828316a2) (w 0x25ec15d8fbd0e52 0x17a4050804907aa 0x14a44c8893910fe 0x1c1c396813505ee))) (q (q (w 0x370a17bc4a70002 0x24e407a837d19ce 0x261c050813510fe 0xbde09a82f706ff) (w 0x4d41eccf3d1175 0x60484442f785ee 0x289c44d84a784fa 0x267c055896d0a52)) (q (w 0x417b80a11f7a 0x3eac39344f5826a 0x261c0c785410f7b 0x25ec000870709ea) (w 0x334227ac1350142 0xd1457f481981ea 0x3ef44cf84f511b2 0x26c2513c1350002)))) (q (q (q (w 0x32b453485ab092e 0x14a4513889b0c9e 0x3ef44cf80ab12da 0x2ae00082f7026a) (w 0x4d40558fb3130d 0x37c2055c4f511b2 0x39c421487290e0e 0x3b3426085290936)) (q (w 0x644b680ab094a 0x4d40008fbd133e 0x288449142f78142 0x3c8c7a785530fa2) (w 0x126c17b8c671362 0x25b476685290982 0x3d47de899f0032 0x129409a88310142))) (q (q (w 0x4d41bf80010156 0x34c2000c13507b2 0x9f443e40a18c4e 0xae41758b0c8157) (w 0xbde7b69096826b 0xdfe17b8f6d109d 0xdfe1bf9031115d 0x32743df8cab0f71)) (q (w 0x413c001884e87b3 0x216227ac72d06fa 0xd1427a88412166 0x30dc7b6801906fe) (w 0x3db4457437f86fe 0xdfe1bf884f1363 0x313a513c0091039 0x8bc7fd4a4585d2))))) (q (q (q (q (w 0x215c4248a699b92 0xe14638883b148a 0x42bc420883d0656 0x4396837d2166) (w 0x13d442a801910b2 0xbde7b682f706fe 0xed458881371721 0x1c9c3c8872a8657)) (q (w 0x29162838d348f23 0x309c2918efb14f1 0x6445c8885204e 0x13d481890131507) (w 0x2ab653488a89537 0x2b2415a82b31929 0x1f9c5568671062a 0x9240ba806b0eea))) (q (q (w 0x41c48385070e 0x6445287fb1156 0x228437d8a83066e 0x41446b788bd2042) (w 0x228437d87390002 0x20fc27a88632042 0xc561bf82f71536 0xbde18a82f71169)) (q (w 0x386c3138175148d 0x1c6473483871a86 0xc5680b86ef0676 0x25ac53c902715d1) (w 0x3f6c17588ae8713 0xe1419688cd0576 0xc544b783890506 0xdfc27a90131122)))) (q (q (q (w 0x241440b893f109e 0x213c2ff82f712ce 0x217475c82f785ee 0xbdc00c87e8862b) (w 0xcec42e4315862a 0x1cac674872486ff 0x216418a837f0c82 0xc5600c82f709ea)) (q (w 0x1efa1c4cbd505ed 0xce455c44f5900e 0x1c3c76c45ff910e 0x169c71385a28ce3) (w 0x22e23f4ca45074e 0x3f2c60048879e7a 0xeec66687390e76 0x291600085e71626))) (q (q (w 0x1bdc37c87db0b49 0x2c4c1dd8a450d5e 0x641c581f104de 0xcec85388808fb7) (w 0xcec1968c08948b 0x3d48544a45948a 0x2a0e168833f1d2a 0x1f6a54dca450576)) (q (w 0x60407f83370676 0x2f0c54d80c5191e 0x42d44c7895310fa 0x1b8400c847d01ea) (w 0x29146e580010006 0x1c0c3828bea8fb7 0x2a6e46b8a79204e 0x221a556c32d17a2)))))))) (q (q (q (q (q (q (q (w 0x148c60d4ab994f2 0x2ae444c87270e4a 0x291455687070fb6 0x1f6e0018019066e) (w 0x3a5408a8e930289 0x6040628387067e 0x2a6a44cc7070fb6 0x3bc44324a4598ca)) (q (w 0x29140c08c65071a 0x1f6c00180191132 0xe1c79e8c369133 0x226644c87db0302) (w 0x29160428a691d19 0x14240a080a90239 0xc943c48da500ba 0x5123b6c7730eda))) (q (q (w 0x139e28d841309ce 0xff41578c070ed9 0x214192878909ce 0x256c1a3838d01fe) (w 0xd2466d88991ade 0x1f6c0c080c5070e 0x6c52283c08edb 0x25f40e48a751542)) (q (w 0x5e41e882db1336 0x1db44409073137a 0xc943d6878909ce 0xd1c04288bd18b2) (w 0x256c069833f0692 0xe1c1c68cdb01fe 0x6040628d6f07fa 0x22643ed80010032)))) (q (q (q (w 0x4370881889cf 0xc3c15d84e68edb 0x3274377895a89cf 0xd146b788da9033) (w 0x1e62273c89909ce 0xa2e4de828b100e 0x139e3ed84e7164d 0x272a03dc51900f5)) (q (w 0x1e666bc8ac30366 0x2144de807b1521 0x336c07f8c8f1af2 0x3e23edce6f071a) (w 0x1f6c6668ae1005a 0x33d4737830f09ce 0x189c38f47db9cde 0x2266123838c900f))) (q (q (w 0x1ac450047db8fb6 0x13d43cf4a019a76 0x242227ac35315c2 0x1e7e4868925156a) (w 0x39143a486d71161 0x21da3cbc797148b 0x22fa3cbc797148a 0x1e5c522c8831e96)) (q (w 0x1eec3ad81a916f6 0x89415d83210f3e 0x35e405f80c71c7a 0x1e5e07c85190a1e) (w 0x1e5a3cfc70d1489 0x1940ab815b158e 0xc3c19f851909ea 0x1e5e3cf8e3d1af2))))) (q (q (q (q (w 0x74433983e10561 0x1e3c3f387ad0782 0xfcc3dd80170f32 0xe8407e80f9182e) (w 0x13d45c3806502ae 0x18b4314822f044e 0x1e5c38d871f0d5e 0x9d41878d791c7a)) (q (w 0x1f6c273827d04f6 0x261a032c899071a 0x30c44d341d199be 0x273407f42b1917e) (w 0xf8630482aa8783 0x291a1f9cb7b0e91 0x19227ac9091036 0x34c55440658302))) (q (q (w 0x19619d80648f2f 0x5123ccc4f71499 0x60419d80c50a3a 0x257c38682e3022a) (w 0x196032833f09ce 0x291a3cfc0c51405 0x381454887db9a5a 0x22823f3c07b1af2)) (q (w 0x10343ed481b80ca 0x349c40d47db9c7a 0x1d242ae8bae9037 0x1ffc3f349098e96) (w 0x3723f3c8c31192 0x1c5407e8a03982e 0x197c34c8697010e 0x21e25285590ea2)))) (q (q (q (w 0x2b1c03f80d31b51 0x1b5c3a585390aba 0x1f9c5fa8087119e 0x1e0448488d7050e) (w 0xd4c040818b0f42 0xcfc2738bab15c2 0x1ffc40d86d70572 0x3e2040c0651192)) (q (w 0xae40a88157139a 0x373446a40879036 0x233c29c867d1bba 0x62e55a874b0e92) (w 0x115479d8f2b10c9 0x1ec34c87bf0f8a 0xae47258d791c0a 0x62c46b88c31192))) (q (q (w 0x91c19d85690dae 0x2040308251049a 0x206c19f8065010e 0x38bc29c874a80c3) (w 0x19419f806111a2 0x21f2030c81b0dae 0x349c030407b9876 0x20669388dc80c3)) (q (w 0x220a043c0851c49 0x139c040418b9e76 0xb92030c06500c2 0x1bb469d4065862e) (w 0xc5e2d98f9a8103 0x22a2030c08100c1 0x250c27a40819656 0x13d60a88cf486a7)))))) (q (q (q (q (q (w 0x1c560b484f70ac5 0x1e86380870d11b5 0x18dc3f3c5231ea1 0x25e478d87251dca) (w 0x206e3d08ab512fa 0x3c6c2af86791e99 0x1b544c4874b0e92 0x27362af85309213)) (q (w 0x2732522c50d20ed 0x27363a58ee51e36 0xcfc23e86d5117a 0x18440d87a100c2) (w 0x18dc7a84a4d867e 0x3b9478d8725172a 0x1e844be88cf0576 0xcfc0308a4d14eb))) (q (q (w 0x55c2cd4a4d9172 0x166c44c8ae08b37 0x256c419818f199a 0x220483990a28b37) (w 0xb0436b80610b36 0x24244e6833f09ce 0x1843d0833f08fa 0xb04168459b8dae)) (q (w 0x2faa2cdc59b0176 0x1d242af86791e36 0x166c3d088db0e96 0x1b5c030833f14ea) (w 0x226628881448b37 0x26140c78909818a 0x268446b8e95022a 0x18440d8a4d0b36)))) (q (q (q (w 0x181c3f3459b867e 0x3c6c39287270642 0x2ad43f3c2bb12fa 0x206e03087a1067e) (w 0x1d2c29c8df31275 0x63c19f89890daa 0x1843d080611312 0x226445949cd9036)) (q (w 0x3a5408a881b018a 0x22662cd89cd067e 0x206c44c818f1165 0x5e434348999162) (w 0x1d24440860904be 0xc8436b868d1ac6 0xcfc4c4818f0576 0x358c43b49cd80c2))) (q (q (w 0x3a5408a8909149b 0x273419f82bb1e76 0x206c0c080610f42 0x3cf46b188749037) (w 0x166c40d88989213 0x63c6b1829c9037 0x206c4678ab511a2 0x166c03087a1067e)) (q (w 0x25f455a89888b37 0xf441748fd48f43 0x1e8240dc2b90daa 0xeda3d0c33f00c2) (w 0x206c299c1a50a66 0xcfc23e837d01ea 0x15a403088bd12fa 0x1e862cd830f0f42))))) (q (q (q (q (w 0x1c245f3845b0d59 0x388c29989a10e16 0xe341338275113a 0x1c2c23e837d01ea) (w 0x60403088811342 0xc3c45e833f1036 0x2ec679453380c2 0xf4417480d3059e)) (q (w 0x3514440481b8572 0x22f43d085331036 0x166c030833f12fa 0x6ec0e5820a8a67) (w 0x1d2c29c87bc8377 0x178c0e181f28f43 0x22cc0c787a08f7b 0x139c3ac8ab50daa))) (q (q (w 0x2c0c0748cc68f43 0x1d6436a83d105d2 0x206e15c84e71756 0x14c244cc00f051d) (w 0x2ad436a8f1b175a 0xedc273875908fa 0x11f41be80f5034a 0x1d6455a830f00c2)) (q (w 0xcfc3d0881b09ce 0xede27f8080834b 0x166a3d0c4670905 0x1ba20d2c533034a) (w 0x39fc7a886470a56 0x166c51689728b37 0x1d2c3a485390cf2 0x166e27386d70eb2)))) (q (q (q (w 0x166c4bc81811211 0xcfc29981a51162 0x14ce03088bc834b 0x34c16f90a720e5) (w 0xff415c8061067e 0x30fa1fec5330dae 0x101c44c453388ca 0x3c6c77b87248b37)) (q (w 0x3147498b3e9037 0x1a1a44cc4e70eb2 0x166a304c60904be 0x242678d87250c06) (w 0x27363a48727175a 0x6960d2889907f9 0x24ea53acb811275 0x2a864408a9b966e))) (q (q (w 0x2ad43f3832d119d 0x2a0c1fe47e78eb2 0x3743c285509507 0x3e467b8c73182e) (w 0x23440628511145a 0x1843f383811506 0xcfc0d283fd09ce 0x22821c0c1a5065a)) (q (w 0xe0415d82b9065a 0x197c5de41a5834a 0x6921c0c6990ade 0x16ea0d2c3fd1132) (w 0x9d44ff43fd8ba6 0x2ed47674785810a 0x1c9c78d87250a46 0xaec83c47e78576))))))) (q (q (q (q (q (q (w 0x139c0d288be9133 0x26a43ac87249507 0x2aa60d284e700c2 0x3b3c6b186371345) (w 0x1c9c78d88830a46 0x2a0c55482b91e76 0x1f9c46e832d0302 0x1844d4833f0eb2)) (q (w 0x227a3f3c1a509ce 0x358c4d18649055e 0x2a0c15c8aa90316 0x262c03089a9031e) (w 0xcb427381a50fce 0xcfc3f3889911ba 0x1844d4875908fa 0x22fa030c4e7034a))) (q (q (w 0x2cdc49e418b89ce 0x1f9e1808882834b 0xe1a44ccc31117d 0xba43fb4a8380c2) (w 0x41a2554c2b91d4a 0x277a556c60d0c52 0xdac16e49df98ba 0x19f47548b709573)) (q (w 0x384c49b4a3f947e 0x2b1e0de87569587 0x2ba640483ab16e1 0x263a57fc16106e9) (w 0x2c36680834b0c6e 0x2c5e7a686371309 0x2a0a5a4cd5f1169 0x3afc0914a838302)))) (q (q (q (w 0x2eb62ec893a9757 0x2ebe4c98dc91275 0x24e25dac4ed0d91 0x194c8024bbd9b6e) (w 0x186c38f4bc3911a 0x1fc1b78e8497b7 0x2ffe50088bc97eb 0x16ca600cc631179)) (q (w 0x53c3c1496192c2 0x1d2433e8c389807 0xdac5db86d7156a 0x301c5508988980f) (w 0x3cf44408be91342 0x60419b889d17fe 0x2a0c03080f51402 0x2a8619688da913b))) (q (q (w 0x2276541889d0676 0x22743868a011541 0x36fc541489d9506 0xcdc4424a01913a) (w 0x139c3ac90431506 0x28044594aa1913a 0x2cfc60b8c029403 0x2804455851101f2)) (q (w 0x2d8c05d8273050e 0x604030838b1542 0xb0436b89cc9403 0x139c3ac8a0106d6) (w 0x2fa414e4a01913a 0x2a0c196806111ae 0x22743ac8a790302 0x2a0c5008bd109ce))))) (q (q (q (q (w 0x220c79e818b053b 0x18453c89a317d2 0xcdc44f8a890302 0xa74541833b1352) (w 0xcb446e406189ce 0x139c14e8a8300c2 0x62e2608d8e80c3 0x386214ec7011205)) (q (w 0x1b22273c7bb0de6 0x22ea44ec70d0576 0x3bd4719489f9412 0x2a0e3808dbc9403) (w 0x29fe3208a7f0539 0x218a544c4c31dbd 0x26c0d0489f913e 0x2f46846889e9543))) (q (q (w 0x3a42557caaf1be5 0x7746fb4bff81de 0x301e7918c409807 0x227e44f8c3117a1) (w 0x38ca5e8ceab1271 0x13045684c1b9daa 0x6b60d6875a95a3 0x259a61bc6531f01)) (q (w 0xb145dc4c398c36 0x310662e86e49773 0x22ba544c72d1511 0xd9c1eb4c4f80c2) (w 0x318e15c80e91d7e 0x156463180d105a5 0x87c48f4c6385d2 0x82c6cb4ba39746)))) (q (q (q (w 0x1e14316822f079a 0x233437a8cb10e32 0x3e407e80171746 0x34c07789690392) (w 0xcfc16f817905ba 0xe3413d826b070e 0x3a7c4828817127e 0x3d41d282b905d2)) (q (w 0xce44b18e3d0dae 0x318c0c080611122 0x82e030896f01ea 0x1d2416e83e10641) (w 0xae436b870d06d6 0x25ac30689d88f0b 0x233437a87190c46 0x2aa474f8f8d0f0a))) (q (q (w 0x224419c82b905d2 0x313c36b806112de 0x2aa632186ac8f0b 0x1b5c38683f3123d) (w 0x2e8e6588e3487e7 0x3bc1f988cd0dea 0xcfc123827b05be 0x24fc07a89f117f6)) (q (w 0x224419c8905102e 0x2332077c6d700c2 0x1bd416f874917fe 0x26b438c833f0dda) (w 0x2594105896b0c46 0xae417483a501de 0x1b5c448833901ea 0x1844b78785189e)))))) (q (q (q (q (q (w 0x82e36a889c81df 0x2b442c1815f1541 0x13042ac846f14e6 0x5ac132807e87e7) (w 0x1c2455a8747139e 0xe410583f312b2 0x15642378a730daa 0xe61be80f50982)) (q (w 0x89c6cc8e570365 0x1c6c38c851f045e 0xec35c86b10d6a 0x13d407e84ad002e) (w 0xe1c570815702b6 0xe34133827b04d6 0x1cb43fd88ab1162 0x3e1a00bc1811c7a))) (q (q (w 0xf2445a84dd1dae 0x1c643b1860d0c52 0xe3413d826b1962 0x1bd445287fb1156) (w 0x5e44280170302 0x22140c08a111171 0x3bc01c833b002e 0x56c4fc4017917a)) (q (w 0x1cb41878ae10073 0x2e8a0d9c8ab0ff6 0x22940d988a11b66 0x9ec0c788ab0ff6) (w 0x22cc4f88bfb04d6 0x22f400b88851802 0x10ec77e8672802f 0x1b541eb818a8367)))) (q (q (q (w 0x82e0a88aaa8317 0x89e15c82e705b9 0xfce1e685d90b79 0x38ea35cc70b09f9) (w 0x1e1638d871f0dea 0x23dc44483331181 0x70c85045ff8bfe 0x2ae13a80aa913b)) (q (w 0x70c4acc62915d5 0x22240e18866935b 0x2c1438c49f191de 0x1bbc19d8a1d1c36) (w 0x2a8605e80fe94e7 0x330c0ad808d15c1 0x336c5b480db0ae2 0x145c5bf8bfb048e))) (q (q (w 0x2d8a555c18f0676 0x17a46c24ab5819a 0x1cf41238de495a3 0x9e43de4b058e6e) (w 0xfe4202865a8f7b 0xfe420286569747 0x1c9c38289e097f7 0x8745bd4bff8e56)) (q (w 0x25c4030885e843b 0xc0c4f64c018002 0x318e2aa8f82989f 0x2a42633c1892111) (w 0x386c1c2838702ea 0x31f63308ca698e3 0x39fa64ac5251f5d 0x18ba631cc631b8e))))) (q (q (q (q (w 0x1c6438d84191a1a 0x2ae636b8ab8994f 0x1c9a18ac315109d 0x1a442454cab992a) (w 0x2dd439c83851596 0xd14197848b8dde 0x330e3d687c6995b 0x333628e80c51795)) (q (w 0x1c7a668c6f1213d 0x33a63118ce7867a 0x2e42676c3031385 0xbb44514cf1876a) (w 0x33d63878d4e99e7 0xc8a2f0c5170bc1 0xdbc5fa874b02d2 0x33de2ee8f2a97eb))) (q (q (w 0xf52063c0c717bd 0x29fc76f44b38966 0x7342df4a7f8e5a 0x1afc2cd46678cce) (w 0xea41d6849a97bf 0x101e2038011001e 0x3682606cc0d1111 0x18ca080c101015e)) (q (w 0x386c4a88a471522 0xc2437546339c0a 0xd5a680c4d112a3 0x6661ce83950332) (w 0x30ac50087031029 0x30ae28b8ce89403 0x38623b80e10975 0x1692686cc4311e9)))) (q (q (q (w 0x1b4c7bf4d2d9bfa 0x320c1da87e89a6b 0x8c411990a09a9f 0x101c33c86a49abf) (w 0x99c27f8f0d1b3a 0xe1c1c2871b02e2 0x1c64245860d133a 0x1bd419780cf122a)) (q (w 0x14a46134d67899e 0xd0c6b388569adf 0x1c643138a471962 0x245441386f5195e) (w 0x359e4c68e69129e 0x29cc18689171339 0x60410a83870596 0x33c06688571012))) (q (q (w 0x359c46a82bb16c6 0x209c50e8e691c36 0xdf4370894f122a 0x265c4c6833b03d6) (w 0x33c79988b6922f 0x260c1c38aab10ae 0x245e19d8d63122e 0x1745238155028d)) (q (w 0xe341c38fff048e 0x189c3e08771143a 0x147469d871f0d5e 0x2454413891712d2) (w 0x39a411285e7129e 0x209e19d898d1c36 0x60442b8f6d116d 0x26b444b4827904e))))))))) (q (q (q (q (q (q (q (q (w 0x26342f3833b104e 0x1c6c4d78718904f 0x11cc4b083ac922f 0x1c443878ee292c3) (w 0x1847b68856931b 0x2aae555903c935f 0x2ec0678b4b12d1 0x266415c8827059e)) (q (w 0x21ea5a5c2eb1862 0x23c44cd8b4b1fe6 0x2d2c55588569697 0x265a5a5c8f11336) (w 0xcfc7718be90c6e 0x1c9c78d89cd0a4a 0x1b5c15c887b0e4a 0x3cf40308969031e))) (q (q (w 0x3db4084899d10ae 0x3fda4e6c8f11696 0x25a4174908b019a 0x23c44e685690006) (w 0x14947bd88089697 0x225c46a87071e8a 0x63c15c8feb18ca 0xc4b4904f10ae)) (q (w 0x15a43968b4b10f6 0x41fa5a5c9cd11e2 0x25a45a58d3b819a 0x23c42b489cd0006) (w 0xc555899a8007 0x2734396904f10ae 0x265a001c8f10ad2 0x2edc6b7833f17d2)))) (q (q (q (w 0x3fac46a88970e0e 0x2674413899b18ca 0xb5419049cd8302 0x299410a898d0372) (w 0x3fac46a88971d92 0x23560c082b918ca 0x1246238849112c1 0x260c43d88d51399)) (q (w 0x215c404899d0006 0x30c44cc907f019e 0xba475a48d591e2 0x41fc067880911aa) (w 0xe2603083889013 0x2674478880912d2 0x202477488569013 0x25a469d880891ab))) (q (q (w 0x202647888d500c2 0x127424f85211e45 0x39fc77148d59efe 0xcfc76484911efe) (w 0x6047f58387112e 0xae441480cf10ae 0xcec36b80031306 0x20a6478887b1012)) (q (w 0x79c13184210941 0xb940d48f231dc6 0xcfc069875d1cfe 0x265c07e826704de) (w 0xf4024838d070e 0x24d44bb81811a8a 0x235426784c110ae 0x1b5c4a789151efe))))) (q (q (q (q (w 0x1d7643d833b143a 0x1d242d986791e45 0x265c44b833f0c8a 0x6046a28feb070e) (w 0x11c416782eb10ae 0x21ec414875d0d86 0x1b5c00189830572 0x1d7647888090676)) (q (w 0x62c7f98a771761 0x266c3ae82e92116 0x202436b80031306 0x18ec6318ee28317) (w 0x1c04768829d0e46 0xc4c1818b0a52 0x260a0c5c8090dae 0xe40480031506))) (q (q (w 0xb3c06780cd1d81 0x266c413887b05d2 0x266415c818b0006 0x25a2001c8f11862) (w 0xe4788003135e 0x62e19c86291b15 0xe741cb835f00e5 0xe6488002853b)) (q (w 0xc8479e825b0b09 0xae47b687071d2a 0x1d7628e8e8084b7 0x202628e833516fd) (w 0x13fc413c60d1741 0x215e1998d769053 0x2f7243dc2791601 0x140c38b48978c46)))) (q (q (q (w 0xc45b48d58de6 0x22de15f8a608007 0xd5a478c51d1795 0x24561cb839d055a) (w 0xe741cb82a106ad 0x32dc5828698926b 0x14542b7818702ee 0x113472d8e110a82)) (q (w 0x61e30d8e6a82ef 0x253e22982850d35 0x25861aa82c10641 0x1c1c1488abb1f4d) (w 0x25a6132868a8523 0x19d242bc6f510ad 0xbac3f94417882e 0x183412146759716))) (q (q (w 0x99c53c88351596 0x1f7c6a2838d105a 0x2400581811fd6 0x183450f882c8fe7) (w 0xcec41a872914f2 0x2b8c1fc805f0fe6 0x3fac3ef82e3024a 0x1b400580090302)) (q (w 0xba43fb85db00ea 0x20e400580091022 0x1af401a80371cca 0x19d45c586db0006) (w 0x2e2c17386d11062 0x1d403680771002 0xe2440646758ffa 0x1fde82587f88fe7)))))) (q (q (q (q (q (w 0x1fe60058b27144d 0x19d416bc2d714c9 0x1d403680771002 0xcec3fc46758ffa) (w 0xb941aa8811067e 0xdc00580090582 0xd401b8d9b006a 0xd401b8d9a8ff3)) (q (w 0x166c33887f6905b 0x3d1457185250a5a 0x289c0308a630302 0x1fe441a8707105a) (w 0xcfc03b807500da 0xb0417283551022 0xd401b800b0012 0x1d403688010cea))) (q (q (w 0x1ff2036c7fd00ee 0xcfc5944675905a 0x19d45138d5505ca 0x1ff401b800b006a) (w 0xb9c752403580da 0xd440287fd1aaa 0xde64887fc806b 0xd141758b29144d)) (q (w 0x20e400580091022 0x1d401b83771716 0x1b418780350dae 0x1a52004c7fd00ee) (w 0x942d1400b8c36 0x177c34c403595a6 0x1b606780b4806f 0x243a03ac5070f41)))) (q (q (q (w 0xbf416940778576 0x19d630f8dc8816b 0xa36fc5b50dbd 0x26ec00147f79472) (w 0xf5e2da83d68ff3 0xa345c5b50d15 0x1704001467d8cfa 0x171e2e380028b83)) (q (w 0xa2e1c5c30005 0x172400145c58b8a 0x7a62da81e88b93 0x79a343c5b50d0d) (w 0x1b6c00141e78b6a 0x1b3636680028db7 0xa36cc6d90005 0x77400146d38da6))) (q (q (w 0x19de33b800283bb 0xa341c6830005 0x19fc00146858d0a 0x7860f080028cff) (w 0xa0ebc1d70005 0x78c00141db83b6 0x1ff65b8800283c7 0xa400c5b51711)) (q (w 0x383c00148059c86 0x20c654f8002905b 0xa41acdb50005 0x16d46f048399bf2) (w 0x260e73e800292ef 0xa4c6cb790005 0x2bc400144438886 0x266671f8002932f))))) (q (q (q (q (w 0xa4cdcf910005 0x12f4001499d9ece 0x26be7cb8002897b 0x2c224ddcedb0005) (w 0x3e1400149cd8b6a 0x289e5208002943f 0x3f4a51cce7b0005 0x16d43da4a418b6a)) (q (w 0x29862da8eb68f6b 0xa423c8470005 0x5e400147ab8f56 0xd9e1b3800282f3) (w 0xa531cad70005 0x2b6c0014a839d86 0x28fe51f8002953f 0x314a55dcc030005))) (q (q (w 0x14dc0014ad78b6a 0xe69a80028a6f 0x96a304c5b50c11 0x16d44b4425b8b6a) (w 0x25a617e87f68b6b 0xe7256dcb3d0e39 0x3f0c4124ae385f2 0x100c74584ff1d2e)) (q (w 0x130472887ed0ad2 0x2bc600483ab075a 0x1a5a25dca550975 0x1b5c4094a5584f2) (w 0x2c246aa828e9613 0x1c041fb84010806 0x3a5c203428f8012 0x204a203c569099e)))) (q (q (q (w 0x10042018beb18fe 0x243f683ad07ee 0x1f6402489bc964f 0x36404287db0c66) (w 0x3e407f8387048e 0x2ec0c08a191c36 0x2b2c27f8419114e 0x1e9c014839f16fe)) (q (w 0xcec0048061101a 0x2bc455588208fb7 0x1f6c4058061101a 0x12541ff47db904a) (w 0x202c6a082d10176 0x15b450d8c650a72 0x100c1d58e97031e 0xffe0048061101a))) (q (q (w 0x100c6328f4517d5 0x2bc600483f70802 0x1f6c57884ff07fd 0xa3e14787ec87ff) (w 0x100409447db87fe 0x4a6004840307ee 0x229c09484ff16bd 0x4a60048061101a)) (q (w 0xb943ef8afd0479 0x1c64409860d0792 0x2c243b1830f0dea 0x2140698d55164e) (w 0x99c123833f09ea 0xe341c380ff01f2 0x2ec0c0833b1c36 0xa41cf84030252))))))) (q (q (q (q (q (q (w 0x241ff87ed0f4e 0x2143ed8824810b 0x100c20387f2810b 0x1cb482783f70802) (w 0x241be8085103a 0x15b2147c28f0253 0x25aa1ffc54502a6 0x70c68144079872)) (q (w 0x23cc1608c6c8fb7 0xaec5aa47ed9172 0x2bc612a81e48fe7 0xd5a03fc00900fd) (w 0x2443843578012 0xf1e00483c690e3 0x232a149c0090525 0x241b748cb8012))) (q (q (w 0x1d3e004874e86df 0x2502473c00911cd 0x2449149418012 0xfde00483f69247) (w 0x100a1d6c0090759 0x2420044038012 0xea600483a88803 0x25223cac0090f29)) (q (w 0x2466349498012 0x2c9e0048b589613 0x253214bc009052d 0x24179494d8012) (w 0x2cf60048e8a85e7 0x3ec2039c00900e5 0x245454b4b8012 0x26be00489ae9517)))) (q (q (q (w 0x1e4a5acc0091f4d 0x2445347938012 0x6660048198914f 0x12425afc00917e9) (w 0x2448a44918012 0x24d60048934922b 0xa72148c0090521 0x1fb446b40098012)) (q (w 0x14b42928c5e853b 0x11bc36c86c88fdb 0x2de665d88f296e3 0x3dea32ac2250ca9) (w 0x8ac0fb4b89801a 0x29b40094b8b83ea 0x6640c987948027 0x26403f4bb1926a))) (q (q (w 0x2661cb825502be 0x268a12ace2b0f6d 0xc1c4798001113e 0x3ea183c1eb0dc2) (w 0x84c03f4bdd81ae 0x300e17a87aa97eb 0xb6a164c2c70591 0x7242e44c3981c6)) (q (w 0xe74156894098a7 0x2d62631c2f1072e 0xd76631839506ba 0x3b40b5815f0731) (w 0x95c3a7837498ff 0x1a947ca816f06de 0xe1a12bc7490e8e 0x3ac21bac34302ea))))) (q (q (q (q (w 0xb0c3644cbb8dae 0x2082681c6db198f 0x149458b4d359466 0x262c77287251e36) (w 0x2fdc1684b179312 0x359e85c89309a77 0x3faa6b7c67d0e8d 0x40544294d778302)) (q (w 0x32e41c24d7d80c2 0x110466a4cb98716 0x2ec2cc4d83a02a 0x405442980491b06) (w 0x166622088771262 0x23b26c1c2e71165 0x166645985991922 0x3fb26c7cd3911d9))) (q (q (w 0x21c26c9c2fb14da 0xd761ae81938326 0x261c17e8b431311 0x12541694b438b32) (w 0x2d0c2cc898705fa 0x261c17e84d49687 0xbf43758b430b32 0x13566c98599130e)) (q (w 0x184429830320c9 0x1c947cc852512ca 0x262c1128ee51e3a 0x23b400089890212) (w 0x2d0e2cc898709aa 0x26145a190191129 0x273454e4d939262 0x25944988d9310ee)))) (q (q (q (w 0x225430f8599130e 0x27364c089851686 0x26026c9c1eb113d 0x21dc5a188951ace) (w 0x28dc429898b1b26 0x23b40008c5d139a 0x27362cc898709aa 0x1a340308b1712c9)) (q (w 0x44c48109139a 0x27362cc84d511da 0x262c4e68c4f10a5 0x261c26a88ed0002) (w 0x27bc6fa49cd8b32 0x26244e683031316 0x261c26a88ed0002 0x2ac412a4b178b32))) (q (q (w 0x12479381811166 0xcdc6c988771262 0x273453f8b43112a 0x214c03089651316) (w 0x16640008987162e 0x95626a88ed1312 0x2e2226ac0491749 0x2fda2ccc6cd141e)) (q (w 0x1fcc46c49899492 0xed42f485a88fe7 0x2ac61288672939b 0x281e0678a0712c9) (w 0x2adc4c586ef1e66 0xcf412a82eb0572 0x281a55bc89504aa 0xb3c44a8255067a)))))) (q (q (q (q (q (w 0x2582503c2b905d6 0x262c1aa8ab9173a 0x1bb437a86ef11a2 0x2adc06f80e3140e) (w 0x37e15c82eb04aa 0xaac1f084051f15 0x247c38a874a8557 0x2ae409a80e30556)) (q (w 0x234436b836b1566 0x95437686f5209e 0xaae06f82b905d6 0x95444a83390e31) (w 0x2ab406f88ed0556 0x37e459889504aa 0x4c409e80d50159 0x272c35986b11a62))) (q (q (w 0x386c38c8e05046a 0x6e4104833d19d2 0x72412784510892 0x7040fb88970d2e) (w 0x207c0248279183e 0x37c4298947121a 0x6a412a88950c46 0x337c4c385eb057a)) (q (w 0x129c79888ec815b 0x21dc44a80df10a6 0x2b64c28931015a 0x33a428e8d3b12c9) (w 0x225412a9067015a 0x330c22a40ad930a 0xb3a06ac40b077e 0x3a9a098c2bd05f2)))) (q (q (q (w 0x4f6361846f08e2 0x2b6a0e0c1d70a6d 0x2b2a104c33d0a3a 0x34e447682ab8672) (w 0xf8612a88950c52 0x35dc43b81d5002d 0x2594389889517ee 0x23b406f885300c2)) (q (w 0x5a224c2551a72 0x225229bc8772116 0x23b406f88531aee 0x112429b87159a72) (w 0x34e447682550e26 0x2602224c0df10a6 0x262c54b85379d72 0x225412a83390892))) (q (q (w 0x2252224cd3911da 0x34e447682550556 0x225e1748e768557 0x23b412a8713002e) (w 0x112406f88531a72 0x1a2c7ca491f83d6 0x25dc1e2846100e2 0x262c155860d0b5e)) (q (w 0x25940568ed7123e 0x214c69c88ed00c2 0xba455c42ab81be 0x1bd400b88d10572) (w 0x18a454b87191316 0xce40f582ab1302 0x23b406f8853112a 0x112412a87131a72))))) (q (q (q (q (w 0x247e6bb88768557 0x34e447688950556 0x14da155c0df10a6 0x225412a833907c2) (w 0xb721f0cd3911da 0x5c1b5853785d2 0x7ac1f0898b0da6 0xaac22482550e26)) (q (w 0x214c69c88ed0576 0x214c44a891f01be 0xf8669c88ed01be 0x9544868cad1315) (w 0x23441558d3911da 0xba469a43e187c2 0x21dc1f080170382 0x1844b282ab0e2a))) (q (q (w 0x214c0568d3911da 0x2b612a871301be 0x37e0af815d1525 0x274a0e0c42508c1) (w 0x40c54042ab8536 0x702081cb5903b2 0x3f6438d40918122 0xed41d8871f1af2)) (q (w 0x251c4868931170e 0x1a3412a80ad044a 0x7064b282550a3a 0x24c458780c91a9d) (w 0x243440f8821013e 0x2a9c4c08877128e 0x27cc55e87170c1a 0x337c4c386ef0882)))) (q (q (q (w 0xcd446889650a3a 0x70419d88ed0546 0x167a1d8c0ad04aa 0xe521f0c1cb0f62) (w 0xec44c5835b1b06 0xcec46888ed0546 0x95405681c1066a 0x95469389648383)) (q (w 0x23b2212d0490763 0x26144b280191b06 0x243a0e0c4250382 0x2edc16488211e3e) (w 0x262c38680ad06b6 0x7061d888d10382 0x25940e08d7d11d9 0x222c4f488528383))) (q (q (w 0x11040e0887704aa 0x2932164c8b30582 0x110480a88530302 0x95416488d1065e) (w 0x28438c42c99b1e 0x386c50e86f506ea 0x110443b833b1cd2 0x2cc41040a184aa)) (q (w 0x1c345208bb705c6 0x9bc19f80a111a2 0x60419d838d070e 0x21dc12a80ad0dae) (w 0x71485d40b38882 0x25cc54681af0a96 0x118c23783af0d76 0x189c27f849d0946)))))))) (q (q (q (q (q (q (q (w 0x2b2c7348d2f16fe 0x163c4a3890d103e 0x1bbc33781c110a6 0x6be220887704aa) (w 0xec6476833b04a9 0x10960e082e71311 0x262c468870d176d 0x9bc19f8a730142)) (q (w 0x6041c68e69070e 0x33c5fb88530676 0x2b44a3890d103e 0x110443b82550382) (w 0x109621288b28143 0x2604050844991da 0xd2455f83e88143 0x12945b58a7d075e))) (q (q (w 0x2dfc26c862709fe 0x1bbc33781af1596 0x23b40598d2f1316 0x1244598cd90762) (w 0xb244a3881f10a6 0x21dc4c085d104aa 0x110437080a11262 0x28479940b38382)) (q (w 0x2860e880b31166 0xb244c289f30159 0x111435640a18142 0xa8c50c88ec8167) (w 0xb244c280ad04ce 0x1aa40488242835f 0x1b247d6864b035e 0x261433e86d3027a)))) (q (q (q (w 0x419c06788530592 0xcd40568bf70142 0x1122048c2550382 0x954050890d195a) (w 0x4f4048898a827b 0x6e40f0830c8123 0x2fdc6a082151492 0x70422080ad019e)) (q (w 0x1b8404888d10142 0x2461c981d1084a 0x140c2898fc90819 0x2b6476740a196fe) (w 0x36e429685250926 0x14ea056cc5d0dc6 0x4f62b8856d011a 0x6be21b843b0b71))) (q (q (w 0x6ba0e0c061127d 0x95625581d18d6a 0x10dc21a85cf206d 0x17c402483e68593) (w 0xec62f58d1a8727 0x1e9a0e0c1c11095 0x24fa212c011001e 0x1cdc4af44418712)) (q (w 0x10e421d86ed0e02 0x124e14180368893 0x242251c4cd0121 0x134c04844c7898e) (w 0x134e2948090899b 0x242267c4cf0121 0x14ac04845038ae6 0x149e29380908a27))))) (q (q (q (q (w 0x24222dc45b0121 0x155404845298ab2 0x14ee2ab80908a57 0x2422aac55d0121) (w 0x15d404845578ab6 0x156e2bb80908ab3 0x2422aec57b0121 0x15f4048445f88be)) (q (w 0x15d62c080908ae7 0x2422bbc5790121 0x130404844c98992 0x6760ce80908983) (w 0x2422bcc57f0121 0x148c04845218a42 0x154e2a980908a47 0x2420cbc1970121))) (q (q (w 0x67c0484195832a 0x66e0cd8090833f 0x2422bdc58d0121 0x161c048457d8b06) (w 0x16062c480908aff 0x158a048c58b0121 0x15a42b245638ad2 0x11862b484608acb)) (q (w 0x14ba26cc56909b1 0x15a4298452f8ad2 0x68e2b481a28a63 0x2226dc56909b5) (w 0x58406f400985de 0x15a619c8d4681bf 0xdd22c1c5d70ccd 0xbc41ae4375865a)))) (q (q (q (w 0x40e182810286bb 0x301a056ca7f0159 0xbc7f2430587f2 0x16260f580168b0f) (w 0x1aaa2c5c33b18e1 0x163603f88710cfe 0x17b44648f4910dd 0x10ec39b8d1b0df6)) (q (w 0x13fc691459f8872 0x1b8e26987268ccf 0x3c6c38ac5230849 0x144c84147b18e4e) (w 0x1e9a40fc705084a 0x208652482cb057e 0x16b4214863b0849 0xfb403384090b62))) (q (q (w 0xfbc031806907d6 0x21de54e895690a7 0x447282fd1041 0x1c14392482192ae) (w 0x27444a983b10c1a 0x102441088531252 0x1a41f583ed00ce 0x1c92410c3ef00c6)) (q (w 0x167e2cf860d0892 0x436689f511c9 0x28945a5485392ae 0xd4c49f86d908de) (w 0x10d41f184ab076a 0x19c0318439086e 0xfbc1f683eb00d2 0x208449488530bca)))))) (q (q (q (q (q (w 0x327435886fb1192 0xae4455482185a2 0x214c224882090a7 0x214e31b89529043) (w 0x109c1d8c3b112a5 0x179481b48958c1a 0x1c92459c437086a 0x20844af8701112a)) (q (w 0x24a449f88b30812 0x1a41f583ed00ce 0xec244ac3ef00c6 0x183429284250c6e) (w 0x225478d87250e4e 0x20844af87011252 0x109457788528763 0x40fc26985251096))) (q (q (w 0x28fc4cd4853886e 0x40e244ac6d30e02 0x1022468c437086a 0x22544a988d11bea) (w 0x1c944378853127e 0x18c78e8ee5153a 0xfb41f5806900ce 0x257c380892907de)) (q (w 0x18442548219042 0xb9c545485391ca 0x20841d88956912b 0x10e40e8807c8763) (w 0x20864a181d18bb2 0x10dc12a48d18762 0x234449442558872 0x23b626686ea91a3)))) (q (q (q (w 0x173e4a585cf1251 0x257c46486fb1939 0xc0437dc9ed14ca 0x255c1d885d710de) (w 0x27444a948c991a2 0x173e1d885cf1192 0x6ba268c4d11da5 0x173c12a41af8b1e)) (q (w 0x1c9a2e7c3b11286 0x2962224c4490cce 0x28ec29487b10c06 0x11242e7895f0212) (w 0x112477a87b08ccf 0x1ec4381881e8f63 0x131c37347b18892 0x232636782fd103f))) (q (q (w 0x173c464859f12ad 0x11243d889530cce 0x292417488aa8b3f 0x2cf4665828310de) (w 0x24fc23784d30982 0x239422485cf0032 0x199e1d885d30b3e 0x1d1c1328ad70e49)) (q (w 0x1c0436a85290e96 0x173c346866712be 0x1c52333c3b10892 0x70238ac4490a26) (w 0x11242e784c90982 0x36e20e0c59f11ca 0x24fc16484090882 0xfac034806700c6))))) (q (q (q (q (w 0x167c47283ef07da 0x199c4a989290762 0x127406781a080c7 0x12dc0af806308de) (w 0x15fc2be809b07ae 0x7042cf85cf0762 0x10d41f140638892 0xebc49485d9086e)) (q (w 0x173c0e083b11bd2 0x18c294895f0882 0x11242cf88e50b9e 0x1b542948d5080c7) (w 0x134c38a844112be 0x173c333895300c6 0x18e2cf88e50892 0x255c033c0011dbd))) (q (q (w 0x167c47281c100c6 0x15fc04d857c80c7 0x26e031881880d3 0x1e9c21282bd0005) (w 0x126c06685270a42 0x10d40054003893e 0x18c4ad800b8876 0x17ac43b886e8383)) (q (w 0x294a164c9290bde 0x175c4ab886f0946 0x252a164c2c90ba6 0x7064a982c90382) (w 0x1a52001c3af0005 0xb2421d8435138e 0x7064a981c10593 0x18c3fe881912bd)))) (q (q (q (w 0x179412a41d183a2 0x24a41ea81d08763 0x128c26089571286 0xc4af43eb8382) (w 0x12ac40c83e308c6 0x18c21c8437086a 0x116c293857c8007 0x6be2e681ae87db)) (q (w 0xfbe06786bf1b75 0x1bac00082fd11c9 0x244a204c9571dbe 0x48c0d0807f0436) (w 0x3415e80cf02ba 0x2cf424e806909fa 0x1c2c23885210afe 0x1b4c36a88208247))) (q (q (w 0x257c09184251aa2 0xfac20483ed0136 0x16fa091c9290382 0x1e9c0e481d70bb2) (w 0x2c9c06780cd1cee 0x2e5a0e0c43b086e 0x257c29580171e46 0xbfc472884b1032)) (q (w 0x18c09182e905f2 0x250a00bced703d6 0x74626084b303a2 0x48c0e880170381) (w 0x10dc21a8392802f 0xf5412a87fc8383 0x26c4af85291286 0x48c00b886f0be2))))))) (q (q (w 0x255c2518408802f 0x5e494801703a3 0x5e00b82c912a5 0x256c00b800b1295) (w 0x6bc001400b80c6 0x250c00b894b1252 0x257c55d88aa8007 0xec40e0886f1032)) (w 0x133c259884b1252 0x252c03189430006 0x2c4a98123002e 0x7)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8523808833),(1,7896165796795751596111),(3,3136320309993406652420),(4,106115154387104),(7,128657491853459),(8,128657491853475),(9,1080970024313888880),(11,125908376354895),(12,69826572361793),(15,6346436628220253536281),(19,454903697558937605),(20,10872832007),(25,10201727113),(26,36573991008493446672171013),(27,4464621033075522535472),(28,563003283963379743),(30,22542136057861),(31,6715299458700697673769),(32,382846103521140741),(35,4169428079253632917521),(37,9740061028098951421956),(38,9740205143287027277828),(39,9740205152083120300036),(41,14228750533),(43,66498742336049359281422377),(44,614076294123680714595047309337),(48,5704785945),(49,2072655),(50,609123930057148853113309552725),(51,136903694155841),(52,999920078052008032),(53,14942214005766452543494),(54,14295769241),(57,106114751733918),(58,68725584338964),(59,140200686084250),(61,1080956277666742377),(62,463922444504809545),(63,11678236816),(64,819717261098713120),(66,89070240276505),(67,671063284660772881),(68,10323015092612445390802234088533407480576980598788),(72,999917878492004448),(75,941353489002733713),(76,7121298997548036710551),(77,1040463),(78,1085498367919399057),(80,21104029974469940051260173781775523846),(85,1080956273908129837),(86,9335174030110769193086),(89,132506990280785),(90,16711688340),(99,414377899861417989),(106,29017319088586640263872516),(109,68725987065881),(110,1252047977422446610),(111,842274297670279327),(112,9076770979995400216723),(118,819742003801809042),(119,631425590184373861138412404761),(120,963870386419859607),(121,963870386419851410),(128,100066363891861),(129,7121267467952061685913),(131,10805747849),(132,16980598910),(135,65289927187904619238072468),(143,1507386),(145,122060085657679),(148,1139499775965519937),(152,106114214813844),(154,118210252169369),(158,17614238565688953697295518918458474502),(167,53332488216599),(169,69827175915551),(187,2576145825548291009970139744976902),(188,855784546461098086),(195,4612194980716792684564),(197,4612154448318535573549),(201,1085473624947957913),(202,88521357598816),(203,106113677910112),(204,869297544769175705),(205,88520954880096),(206,106113677860960),(207,106113677795424),(209,725166411626971233),(210,9371513496329519439897),(211,1085497266528452719),(214,119988322760644801400455172),(217,311994743918519630106273644550),(219,105565130121280),(221,463903200232415267),(231,1324083581899038754),(232,117106042208335),(233,1324114368627269666),(237,96218610196582),(238,100616656707686),(240,100616522457190),(241,100617059360870),(242,819750800968704162),(243,783718705347706983),(244,819750800901554279),(257,828762948092846216),(258,8892159402078050238600),(260,563009332753834004),(261,34636696854536),(263,91300464917759903246775568175559845587993152691765254),(270,1076489516108578987),(273,137453383598263),(275,1107991623957405862),(284,170159960854655918536981435418630655516678),(293,22541666254865),(299,77078245480487480121458880),(301,9334908288042920239207),(315,3837125451857222836232),(324,1582186420220897410657437207363590),(325,152464114477134587713085217838070407348240),(326,122105640140007374858846224),(327,139099093745729),(328,9334921798841735159961),(329,132503030833310),(331,132503030800542),(334,131948912050234),(338,1085498365838729361),(339,869295894494970001),(341,106115624181929),(343,292766964148150304),(344,17046683768),(347,1117009816449097848),(363,135802505355447),(365,855785096552431766),(368,837739354041679897),(369,137451705688218),(377,1121502422369673376),(379,1026937271796375576),(386,1085496168426414285),(387,1121528261027111024),(392,12953387048),(394,954846692409614360),(395,8707917164964172300388),(398,4169419070954866581540),(399,104466155389082),(402,14794640053176776130566),(405,454911396825079841),(408,9335119974268373172288),(421,9335119983066211024996),(422,69822948040727),(423,193137991266184144307630505990),(425,529870376669163829950157144080),(427,106115691405456),(430,1085473625350611097),(435,824256599686299750),(439,140200551866512),(442,4362559519),(444,4612154448320548937796),(447,1134990673343651864),(448,42374213577169033840686215346713395232),(452,116556756066369),(457,4464472393944773500953),(463,10872832067),(466,9076761955202013356184),(467,250093812170447533423001124868),(468,13221773458),(469,13355991186),(470,14161297554),(475,995395580791103520),(479,11953868503918762827780),(480,97858682560520),(481,11953940565911115702276),(483,131403519107230),(484,123315045777652445849600045),(487,179226167279687),(488,7932955736241568293014),(489,179227241136199),(490,1753287),(491,1630311),(492,172883715394664809134922252139825038114846),(496,970576426671518795110937862179),(502,8892330561406831796320),(503,1112514466783338649),(505,4464575990481239482406),(506,4990022472863264961743147561582738),(507,13758644370),(510,4464621033075656900646),(511,572024229395660831),(512,14698168466),(513,15771910290),(515,8855464092652247294036),(518,20771013044145257318815120054573842438),(521,46734747738132),(523,10884146518071693852718),(525,57181517660167),(528,1085498366912733360),(529,132507124736176),(531,1139548160853319892),(533,15302434957),(536,15369609357),(537,62128917282833),(542,4169401045560368406553),(543,12550856857),(545,1085496715363328102),(554,12396644407632368042000),(555,12396716465226405969936),(556,12396716473473078755344),(557,132505178579040),(559,132505178087520),(560,114912656490593),(572,137455464046739),(573,125352446599271),(575,3837377677628765667349),(578,16711622680),(579,959355791273533464),(581,38388006918186353922916412),(584,1031441426817589397),(585,36574175502954680610725929),(593,136903762026592),(595,62126769414169),(603,999917878962077846),(605,609131789255712101706524459154),(606,140203504681062),(608,119311441764448),(611,136903762042976),(612,119311441272928),(614,136903761535072),(615,119311307055200),(616,1121521665836728473),(617,139103053717600),(618,3726571092053426774041),(620,1117012018962038881),(621,1117012018827821153),(627,980486293957030770558150131772),(628,7859141735599112912920),(634,34636696854548),(641,122610379333728),(642,69825498669088),(649,139103053652064),(656,121510733455456),(657,139103053766752),(659,121510330736736),(660,140202699579488),(661,140202699612256),(663,9298154428528259072097),(664,995415378645057633),(665,53332153114649),(667,9076653868811560493222),(669,122610244640864),(677,2576128491667288936085706539925510),(678,12913153249393756520478),(679,14462814860124271362078),(680,12913288357382577635358),(681,122610245099616),(682,140202699120736),(683,122609976205408),(684,122610379268192),(685,122610378874976),(686,122609573568608),(689,1004422578033639521),(690,1144036915529629793),(691,1144036915530088606),(692,4612122903328390979609),(697,121510599204960),(698,121510061940832),(699,122610110832736),(700,121510598811744),(701,990910679237263456),(702,999920078052524128),(703,999920078052130912),(704,999920077515260000),(705,508963387439702057),(706,57430765657770610398552216),(707,19948973304261590514810884),(708,77078318979195461024882713),(709,309519164853783567357583015942),(710,8892267498363973402726),(716,619045283134116394514420883558),(717,9224480051020600803506),(730,1144045712696664167),(736,135255903748198),(737,135255903486054),(738,130855172620390),(739,135253219131494),(740,1108016363505762406),(741,1085462628153458712),(752,125902470783036),(765,549500184615862322),(767,1135012671697289277),(768,8412688192240398573716),(772,131957435752551),(791,2271899778577775274351287710793772),(793,2535580998481826044405496395579398),(810,1135039063399366701),(814,1108008118578200754),(820,9335178522164785946787),(822,572025879736918081),(823,572024229798092847),(824,1058448728716058778),(825,13503584177088541573166),(826,4169428086951019880493),(827,132507192090726),(829,8892393622246639665327),(830,140203907735654),(831,132507191599206),(833,140203773485158),(834,140203772993638),(835,1080995317913337959),(836,1144046262788374702),(837,1144045712696524903),(841,1416251143855298487097801214021464431364669446),(847,1148555360108003400),(859,486445941139071012),(860,9408839397670125191322),(870,16712130662),(873,17114783846),(876,16577650790),(877,16577388646),(879,9372063017956088922215),(881,139104999874656),(884,140204713017564),(893,16711614543),(895,50033483800596),(919,100615514816536),(921,445906946349367316),(934,140203706269886),(935,140200551833744),(937,9777071615334374490116),(938,15302074468),(939,14499438098204019703812),(940,139105066270805),(941,14647012050793696116740),(942,572025879736918101),(943,14794766178158820032578),(944,15089733908562725355524),(945,15089787958356128956422),(946,9150611997834485768276),(948,3252489),(949,2271870063785038429046003174899716),(950,756686109782056985),(951,3219725),(952,3350797),(953,14351918195407746891782),(954,14462598659850004201478),(955,14610172612439680614406),(956,21103969166864883309640132546888278022),(957,1769946542816641042),(958,149741523498488979248837703033949887004678),(960,3252503),(961,25994783020972103023345680),(962,8412553061708635799612),(963,3219739),(966,3252519),(968,1139543211641077784),(969,9335160489622052815001),(970,106114751766686),(971,83023127379993),(972,14966546578),(973,3187055),(974,9777152703221035737092),(975,68725315903513),(976,50583642480660),(977,1144019321196298385),(981,7010591510958326489190),(982,3252549),(985,3252551),(986,619044375591201459451106492519),(987,136901949841558),(988,2576168110887181895000464695066690),(989,14610298737421724516418),(990,508962286250303526),(991,14499618272979467206722),(992,15053020595190753755202),(996,1416249784221313715604778705854924835998793734),(1000,1139532766214004890),(1002,76473782489603825892761810),(1003,609123930057148783290159931400),(1004,10872832072),(1005,36573990994972750305927209),(1007,94568872820780),(1010,132506990280815),(1011,1144051206965936168),(1012,1393938149156030701489274671420268841783050244),(1013,92369849565224),(1014,9335133493865295290480),(1015,125355198398564),(1017,136902150651962),(1019,16711614566),(1020,6789226074625289551974),(1022,140203907399782),(1024,92367097765991),(1026,1148555360107487334),(1027,563005484933161020),(1028,69827377668155),(1029,117658617004118),(1030,116559105376340),(1032,105563989098560),(1033,12215140498),(1034,9335169522662314254456),(1037,1139548160853229750),(1038,89070643593240),(1039,1121531561575383136),(1042,138549337931900),(1043,130300651741276),(1044,130306959990909),(1046,136901479964774),(1048,824251650810118246),(1050,1108018015256232038),(1052,855784545454309478),(1059,108863933456486),(1062,120960776315028),(1065,105563317510223),(1067,68727060521005),(1077,1053962173263904832),(1080,132504104607902),(1085,4169432559761368489989),(1091,16107511920),(1093,563012080190693401),(1095,563006585048506409),(1097,1139543212782469302),(1098,140204511338679),(1099,100616656699544),(1100,17047691390),(1102,36573732614434585961635865),(1103,17113743400),(1107,990909026882715794),(1110,9408663734191557648528),(1113,544991085953933385),(1115,117108324352147),(1122,102265454215226),(1124,136903627645024),(1125,140200686117008),(1130,68726725288027),(1132,12483231802),(1136,1053962173800874068),(1139,12819243169),(1142,136901546942560),(1144,68725181480980),(1150,990909029164671124),(1151,50583374045209),(1152,9261238419632245866620),(1153,1139548160853319900),(1155,135802438246554),(1156,9335178536459846762674),(1157,549497985189953586),(1162,1085473625619234976),(1163,1010196855490175707513763627053),(1165,1067470223769706644),(1169,999917878962176150),(1171,8043699254927503499411),(1173,30830486299435568262791184),(1178,869297544769151136),(1184,106115691372688),(1186,53332622680085),(1188,132504104657056),(1190,1148554807130562720),(1191,4169450606599229218833),(1192,136903694753945),(1194,968374536876777616),(1196,4612154448317998538788),(1198,117110941827225),(1204,16711688294),(1217,9076883580981200863334),(1222,842268249416818790),(1227,824251650810232934),(1228,108863933407334),(1230,1126015367845847142),(1237,2039977),(1238,4612154448317998538793),(1239,72844569857852184036704358),(1240,14228332628),(1241,53332421566496),(1242,62128917159968),(1243,11342651464),(1244,9261296970277639069883),(1245,100617327812710),(1246,2271823009066154195719340926566406),(1247,563017030878896187),(1248,68726725025851),(1249,117110337847449),(1250,12349489173),(1251,1876077),(1252,869295894964674705),(1253,2150158270771006118228631549427716),(1254,3984951630217771032612),(1255,864796144299327633),(1256,16980517093),(1258,1031443625975152818),(1259,463926292795432998),(1260,1085497264917782673),(1261,3984965149814423920681),(1262,486445391383207977),(1263,16711491710),(1264,1139541012483776675),(1265,53330676531259),(1266,105009870544956),(1267,828759099802132625),(1269,14295687321),(1270,17114800312),(1271,1148554808472830105),(1272,8412580083309285474341),(1273,16175112365),(1274,16712122561),(1275,1085473625820471456),(1276,68725987065888),(1277,14295572633),(1278,130306959974460),(1279,193140408490553001469529890820),(1280,1139547061341560952),(1281,84023739051482589411090455),(1282,16712122521),(1284,17114800297),(1285,9076798002144061595846),(1286,132506520494225),(1287,1126035161471426738),(1288,508942496047669280),(1289,470473738999737561901631340694),(1290,12349284424),(1291,869295345141883032),(1292,35738154827801),(1293,572010485164728352),(1294,35738154770449),(1295,828762948092756070),(1296,100065961246871),(1297,14295646361),(1299,7896035226495378194534),(1300,1507511),(1301,53332622934081),(1302,53332622876737),(1303,136903627808937),(1304,14161477780),(1305,14295695507),(1306,9076770979996407218326),(1307,136905708183705),(1308,828762947690086502),(1309,17114833132),(1310,15772459181),(1312,619044375591201458900343898215),(1313,16711606420),(1314,454916894383251476),(1315,2150158270771006118235229424582662),(1316,1507491),(1317,136903627808952),(1319,1335444),(1320,16980418765),(1322,4169459615997977010217),(1323,16711876791),(1325,101715093749800),(1326,1085498367919268009),(1327,2056376),(1328,136346489118761),(1329,130854166012006),(1330,1532088),(1331,16711843924),(1332,36573806527532013210443821),(1333,869289847181066376),(1334,12953264275),(1335,12349284499),(1336,53332018757652),(1337,21104029996759812524586166966089490438),(1338,76166901937214207715287081),(1339,74356833941526190025367704),(1340,139105000104109),(1341,138550947848237),(1345,1108016361559580774),(1346,75565759788164616591442071),(1347,7010591510957722460310),(1348,140204444410069),(1350,544992186539212836),(1351,9076626847213192241302),(1352,170159960631519699615196763131395841441798),(1354,68725651243067),(1355,572025878931275821),(1356,1130524467246309524),(1357,9297717512835426492441),(1358,16711491686),(1359,1108018015256494182),(1360,17593863921672),(1361,1139543210835943593),(1362,16980418733),(1363,1062952328209211555),(1364,1085493418237993136),(1365,68725986828313),(1367,4990005140191114753832524116992032),(1368,13503584177088541573183),(1369,1148520721666203798),(1370,14295720083),(1375,2271867584580155762065474714730502),(1376,4685981960860727042128),(1377,8854761450292044595241),(1378,468414498119122961),(1379,973051398690409051113929097220),(1380,499958389490360388),(1381,69827377856572),(1382,4169450606599229276177),(1383,4169450606599229415441),(1384,4612140935870721400873),(1385,544994935452770340),(1386,1148555360443547711),(1390,1139531116543770772),(1391,563017031214735420),(1392,311984466277949301900057903110),(1393,106114684625056),(1394,121507981541531),(1395,1126006022265561242),(1396,1148550407003455590),(1397,4612172464368527048740),(1398,7932928714643804045465),(1400,819752450236145826),(1401,4464612024227000295492),(1402,554002134774620196),(1403,37782916828106975730958372),(1404,9371513465539636961300),(1405,328785314464317460),(1406,128655344099495),(1407,7084410014100092207265),(1408,3837138964855463813125),(1409,9076653869361651851427),(1410,21103725730898245409430911948840632326),(1411,328785314934104084),(1412,1126035158719545490),(1413,436889298781020180),(1414,1139541012483276900),(1415,454914145604149268),(1416,454911396825079828),(1417,3837377677627759034388),(1418,454916894383218708),(1420,752158315597078564),(1421,4169450604949156732964),(1422,7969961829224420925593),(1423,1062971021853065389),(1424,139104395681965),(1425,3726571092053158297625),(1426,15369535597),(1427,118761551495316),(1428,35738289135641),(1429,508960090381426720),(1430,968375087236694163),(1431,2056213),(1432,3726625148992582090772),(1433,4169432588350818648072),(1434,15368822853),(1435,436895897998401561),(1436,1080981019430133872),(1437,12953469097),(1438,990910679573217442),(1439,50583374045204),(1440,16980254925),(1442,53330676514864),(1443,1116958685332807721),(1444,125356540076101),(1445,9224480039473044013205),(1446,255045572327589054522597621764),(1447,572019281996062790),(1448,4685981958111746515017),(1449,62128917061677),(1450,16711688370),(1451,454910297112125460),(1452,106114550341785),(1453,1728660),(1454,118761551593620),(1455,77078245480487476698431632),(1456,563003284097548308),(1457,1532052),(1458,12953395348),(1459,68727664812092),(1460,8389402683),(1462,14832238733),(1463,16711983273),(1464,1126018118638256230),(1465,54432134520902),(1466,69827377741886),(1467,53332421566534),(1468,16107044928),(1469,131403183644834),(1470,4990007617582793082266799927664660),(1471,69827377725500),(1472,4169419077551936348201),(1473,47834460635158),(1474,67626139820100),(1475,563000536661000252),(1476,9224353924389826568355),(1477,3837197511650619736072),(1478,9076793500193768792262),(1479,71335072429967475556556808),(1480,50583374045252),(1481,8032096675049588280127517135863814),(1482,995415926924337330),(1483,132506520682669),(1484,756671264898981928),(1485,31435797966661147397750805),(1487,1126035160867070115),(1488,69827377856604),(1489,1135037413527871660),(1490,3726571092053426774024),(1491,1058450378587562157),(1492,8191327264457341984921),(1493,67103315980378607386345627),(1494,1134975283939319911),(1495,9298185902041624010837),(1496,869297544769151129),(1497,1058443780578132131),(1498,1126035161605693618),(1499,1126004372998037667),(1500,9076766462650938220691),(1501,563017030879158357),(1502,9150125554644139286593),(1503,1085496714625130659),(1504,468418894219214865),(1505,1139541012482949164),(1506,3726625148994528288776),(1507,12953469081),(1508,139104932823233),(1509,563000536660934676),(1510,495453140528439334),(1511,572019281996062758),(1512,9150148076491640676377),(1513,4685981958111478079561),(1514,1876180),(1515,4169450606598088564781),(1516,100058309795849),(1517,563012082607030332),(1518,391826912818913288),(1519,9224425999028509573298),(1520,1117021365079736440),(1521,7083986620201862242329),(1522,1139543211641208872),(1523,1135035763589218428),(1524,508942496181854240),(1525,1053962173263855674),(1526,1139527816195817516),(1527,1139548708125474840),(1528,1135024216435081340),(1529,1507475),(1530,842268249550995600),(1532,16711876801),(1533,1080994217999425708),(1534,137455463973027),(1535,139102986281123),(1536,1144030863786180673),(1537,7010587004609315938406),(1538,18777495616068100017757319070585438214),(1540,138549807513658),(1541,1507349),(1542,9335119974268372779052),(1543,116561186070612),(1544,2056340),(1545,1139548708125802560),(1546,16980344958),(1547,50583239335955),(1548,7822284248205931012121),(1549,9335178537557613191288),(1550,1139531666232287316),(1551,4169292949822187536409),(1552,436871705521192977),(1553,2576128492272046993798200480104454),(1554,1139547059931512876),(1555,139104395952301),(1556,16980345051),(1557,68727060832301),(1558,463926291855884326),(1559,572024230469492798),(1560,2039991),(1561,1416251145683230387555718943855657895103545350),(1562,684609272277508120),(1563,9335169524311380041848),(1564,7010591510957521100953),(1565,131949516365865),(1566,572019281995767867),(1567,53332018872345),(1568,16711614590),(1569,16711680064),(1570,4169459613798484222000),(1571,16711630906),(1572,128657491853494),(1573,18611139252880031170941630281695674372),(1574,3837377677628564643848),(1575,17114800281),(1576,92367097831529),(1577,1108016363505238055),(1578,609122116668086099922378760200),(1579,2271892346101135253292025345753104),(1580,119688341966159519812812806),(1581,1677885447),(1582,16712130686),(1583,1080992568060772464),(1584,16710697024),(1585,1085473625350602905),(1586,69823350923289),(1587,53330676416557),(1588,1080969475564830879),(1589,68723839320089),(1590,12953510066),(1591,4685981960310971211824),(1593,53332421550100),(1594,83015275585556),(1595,7971266780119782930207345771823140),(1596,508963389520060457),(1597,572024230469492830),(1598,508965588745117766),(1599,7121262964351293382802),(1600,1053962173263708200),(1601,563017030409297997),(1602,1212563),(1603,16711876823),(1604,16711483432),(1605,11275272232),(1606,328780366661976081),(1607,5704802324),(1608,1581239),(1609,138551418626172),(1610,9335106465120168116248),(1611,69826572148783),(1612,69825498406943),(1613,138546988474418),(1615,60480119693379),(1616,572010485097603098),(1617,4464620998986635198472),(1618,427859558866821140),(1619,1393962651314522930949629072270293539647619116),(1620,571989590349651988),(1621,9335178529861031624728),(1622,4686036000755170156603),(1623,292766965087723561),(1624,292766965087592473),(1625,797228950245154852),(1626,105784551419031454325391380),(1627,2576145827663652890332513010057222),(1628,382851052665815088),(1629,140203705983159),(1630,490942942623146004),(1631,756671265435557895),(1632,508942496047669273),(1634,17614096571487847502423012084151386128),(1635,1126035160867201187),(1636,46734680629268),(1638,68725181480985),(1639,1116998271979683988),(1640,68726658211932),(1641,864783497633628281),(1642,756688310215057473),(1643,106115288596520),(1644,12953510036),(1645,2147688455),(1646,119989060580864306060607496),(1648,3837251552646923583513),(1649,53330676506672),(1650,5354813648654648176182131672875017),(1651,68726725247021),(1652,68727060791341),(1653,10201071640),(1654,136903493304473),(1655,128657491853384),(1656,454914145738465353),(1657,136902084075584),(1658,1130529414847176891),(1659,3800358068347996520473),(1660,486445941138989091),(1661,864785694038827049),(1662,609123930094064865855935275090),(1663,1139531664889217068),(1664,136903493427353),(1665,1126015367845797990),(1666,1260140483612286810789112826616193675690033156),(1667,508942495980527641),(1668,76169189383025538523013145),(1669,382823562593116179),(1670,12885884992),(1671,9150341748867803717656),(1672,88859885123836129285840904),(1673,4686036006802416951337),(1674,468400752277348360),(1675,7083837977222755590164),(1676,8449171795641484419092),(1678,6174711875),(1679,3837377673230048346120),(1680,1491092),(1682,563017031214604365),(1683,8389304379),(1684,572024230469525566),(1685,3837251568591855493145),(1686,4612172464368527310884),(1687,292766963879583761),(1689,628911625031406149845175746576),(1691,864746659497156672),(1694,7821797812163685064724),(1695,3837377677625946963973),(1696,1466426),(1697,571992890830872617),(1698,508942496047636505),(1700,572025879401341013),(1701,572025878663045180),(1702,8389492795),(1704,1148553161084854494),(1705,14295695542),(1706,179),(1707,3837386685926659637270),(1708,328785314866995220),(1709,486447590608248900),(1710,277332120402588647808542720049),(1711,36574027762346912140042265),(1712,499956736397221924),(1713,508942496047636512),(1714,481942341511651369),(1716,9335169526511678734456),(1717,563003285440004155),(1718,125352446599209),(1719,9408965512754819219558),(1720,8892398122548403322938),(1721,4612235519711112863829),(1722,563003285440045115),(1723,35737148137497),(1724,68725584339004),(1725,328798509677617172),(1727,3984965149814021595204),(1728,8153947324870419882025),(1730,4612154448320548675625),(1731,1085473625417818272),(1732,631424986975536369779744694342),(1733,4612172464368527114300),(1734,4612194980717128228937),(1736,14295720089),(1738,129205166981283),(1740,262469585527588075253608267780),(1741,1107986124788408470),(1743,8412706208291128754380),(1745,38387305919409498479984711),(1747,215510050996295),(1752,436884902144081951),(1753,138550948839547),(1755,508960089911664705),(1757,1026939476592181396),(1760,1139540462795399294),(1762,959368986084155450),(1764,486445391383535689),(1765,1876053),(1767,16980476139),(1768,572010485164728400),(1769,508960090381090833),(1770,16980336853),(1771,4169459613798752452653),(1772,4058752127208774099017),(1773,16980590701),(1775,463922444504834121),(1777,69826371108955),(1778,2576170576490284032236265043787782),(1779,172882219830605574496700169146098136514566),(1780,990910679707459780),(1782,1085497817693896828),(1785,508960090515644448),(1789,562985691710357549),(1790,68726725304412),(1791,3837386685927331012616),(1792,4169428079254102941704),(1793,2150185509078721673959301611405318),(1795,21103644591356310488466182758950109190),(1796,6571758233337557480155957537341444),(1798,4612172464368527310916),(1801,508942496182009897),(1802,436884902009708561),(1803,136903627645081),(1805,8389353532),(1806,68725987041340),(1807,12953395221),(1808,119988322720105807885680644),(1809,1085497816955330684),(1814,68727664812097),(1816,17114800321),(1820,572025879736623149),(1822,68726657876013),(1824,1085498367919104169),(1828,508966138500227081),(1830,14228693133),(1831,468430992672432175),(1834,119687235224564391571881990),(1836,207996898847158477818741964804),(1838,53331683155989),(1839,16980475997),(1840,968391031162069145),(1841,4685981958661636636710),(1843,3984965149813551693844),(1844,68726658211900),(1845,563009333223923732),(1846,1144016568390230077),(1847,1531925),(1850,69827377766460),(1852,972895729294401689),(1856,572025879736918108),(1857,508966138433806372),(1859,869297544769233072),(1860,10404391531424638001170),(1866,139100973129882),(1868,572025879736934462),(1872,68725986951193),(1873,12886114368),(1877,563012082338439193),(1878,563017030879060028),(1879,4169446102449913290797),(1881,9076626847213796245663),(1882,828762948092846232),(1884,125902605230140),(1885,2535494342074613157971242221117446),(1886,436899746289295377),(1887,999917328065290387),(1890,454916894383218713),(1891,139105000055013),(1892,125908377247917),(1893,9076667381809868628134),(1895,1144042962843959422),(1897,1026939476592181401),(1898,139105000054957),(1899,16175161573),(1902,55531042127949),(1903,16711876734),(1904,8744815141316914987162),(1906,17114833116),(1907,74356059205296692592320662),(1911,563005485268705340),(1913,12349366420),(1914,139105000104171),(1916,121504558719084),(1919,69827176415279),(1920,120960574849172),(1921,106115288711288),(1922,563003285440069652),(1923,3984965149813551734804),(1924,4464598510128509558804),(1925,122608365330557),(1928,4685981961410013003867),(1929,21103786607843360405955800021114101766),(1930,3837377677625947004933),(1931,1139539363417989302),(1932,12550865044),(1933,16980590797),(1934,17114833101),(1936,131956697014313),(1937,1053968221517553861),(1938,4169459613798752591917),(1940,9298276037813899034733),(1943,16711491747),(1944,12953395363),(1945,12282175636),(1946,69827377856557),(1947,68726725287996),(1948,105007723020336),(1950,1499305),(1951,4612140932572992053308),(1952,2039992),(1953,1053962173263798330),(1954,16980345019),(1955,4612140935321771122748),(1956,12953542825),(1957,12550856873),(1960,1053962173935091798),(1961,2040001),(1962,16712130753),(1963,16711688376),(1964,123616244075262640916799494),(1965,68726724976685),(1966,1126035161202704531),(1967,9372085528807870210174),(1968,69827377856577),(1969,130300651741249),(1970,128658230165717),(1972,125352446664809),(1973,136347495235608),(1974,1499289),(1975,69827377766445),(1976,172882219891447854267765631997889447329798),(1977,3726467505962992566307),(1978,139104060407995),(1980,131956697145449),(1997,1053967671761666148),(1998,1053962173263577112),(1999,105007723020320),(2000,9150670558377631498360),(2001,9150670558376892497964),(2002,941309501624582152),(2004,129207985799341),(2006,140204578537635),(2010,69827377766465),(2011,16980476091),(2012,136350784495736),(2015,828762948562657443),(2016,277327888645634573858154684436),(2017,69827377725505),(2019,572010484829167686),(2020,572010483352567839),(2022,864780199165861952),(2023,864791744641966144),(2027,53330676391977),(2030,3837386685926861209608),(2031,7896044184760928911382),(2032,963870936913879126),(2033,117110270664857),(2035,14462814868921438257198),(2036,72846562344906769115611168),(2037,35737148137504),(2039,423386199232077855),(2042,4685981958661636603942),(2044,12215025722),(2045,4464575992130372706340),(2046,837769594772398143),(2047,3837377684775725506565),(2048,9335119983066211598509),(2049,1053962173263659080),(2050,9335119974269178150956),(2051,76473450488741795449864232),(2053,3837377678728411848740),(2054,562985691710332969),(2056,9261296970277437530260),(2057,35738289020969),(2060,4169419070954866581545),(2061,7859177750649753051200),(2064,102816552394905),(2066,16711360660),(2068,76473450488741795987030100),(2069,136905708208281),(2071,119859586490514),(2076,4169419070955336572998),(2077,12886155328),(2078,68725986828350),(2079,16711852185),(2080,8855504637150434468012),(2082,9224353924389826543762),(2086,53330676531245),(2090,105564458917952),(2092,137451705688234),(2093,4464566979983315640356),(2094,4169419077551936512045),(2095,1135008272040009852),(2096,8412706208291262996684),(2097,136903493230745),(2101,17046904958),(2102,139650326012030),(2103,1139548159443837101),(2104,4058752127208773902383),(2105,138550881255464),(2106,15052975561944064507934),(2111,1499284),(2115,11342643224),(2117,12282306708),(2118,136351723749416),(2119,16643981352),(2121,59380608049219),(2122,109413689270439),(2124,490945691871977504),(2128,4464440855001540362265),(2130,101161244467268),(2140,3726571101399275610137)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478501 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc294809b12bd 0x179449440038246 0x74400b894b0006 0x10d428b856a8007) (w 0x18c4ad80030872 0xbf418188528007 0x2e37d8003127e 0x24fa00bc00317a9)) (q (w 0x2c4ab80031166 0xe49480171296 0x1ecc3df83cf18f9 0x2e00187cd0f96) (w 0x122200bcc0b1cd5 0x18e28e8209166a 0x26e41e80611111 0x228a091c061107d))) (q (q (w 0xba445141af9e7a 0x13e427d86c88383 0x75e279865c83a3 0x318a12ac4651971) (w 0x4409442c986ba 0x16c2094c86b001e 0x1c0c00780110752 0x15ea1aeca510e0a)) (q (w 0x9e460f43b182e2 0xfae0cf8940879f 0x27fa204c45b0af5 0xc57044258006) (w 0x10de0018b4c886b 0x1eea21cc0030eed 0xc3b9443b8006 0x1ae001806a8883)))) (q (q (q (w 0xc92224c0030ee9 0xc3b143258006 0x12ce00187c08957 0x1d7a279c0030f7d) (w 0xc66244f98006 0x167e0018c7689f7 0x291a2dfc0030c5d 0xc62c45cf8006)) (q (w 0x19760018c328c5f 0x1df2333c0031a09 0xc6cc46fb8006 0x1d7e0018de68e2b) (w 0x380a3b1c0031521 0xc14447738006 0x22600180888513 0x83a1a7c003069d))) (q (q (w 0xc7ac420f8006 0xe9e00183a68eeb 0x3aea3bbc0031bc9 0xc3c1477d8006) (w 0x1e9e00189bc8f07 0x8e2206c0030819 0xc70342398006 0x1eee0018abe8f63)) (q (w 0x272a145c0030515 0xc1e447bf8006 0x1f0600187e88793 0x162a3e5c00314e5) (w 0xc319458b8006 0x1fa60018c568c67 0x329a40cc0031609 0xc49548218006))))) (q (q (q (q (w 0x5de00181769097 0x282429c003122d 0xc27340a18006 0x139e2518ede8007) (w 0x172437c4cd2055 0x312200ac0150822 0x400243bc5270a42 0x94431948ab8c7e)) (q (w 0xe340a886230d2e 0x18fc11e48b38672 0x33c52748d1842e 0x13e3ce804e91cb) (w 0x1e761df87ad0875 0xc3443386e10001 0x243e3698d6e921b 0x244e0cf82ad0731))) (q (q (w 0x245e15c86db0d91 0x148a48fc6290e3d 0x3c6c31b8ecf034a 0x268c3ac87270e4a) (w 0x46405e8144834b 0x149c2908ece9253 0x24c676b8f649257 0x65c2c6493f8a42)) (q (w 0x13dc2b2458d833e 0x33c17d810c9287 0x1c3c38888e0821b 0x148c2898128928f) (w 0xcec73487ca9297 0x10642fa85be8f97 0xe540cf835692a7 0xa5c3554957926a)))) (q (q (q (w 0x8f40cb8bf492b7 0x14a43a549139226 0x97403f495f8daa 0xa9438588e084bb) (w 0x1b5c3a787471aa2 0x18e447049618e9a 0x1bd438e49658c96 0x2b4a4bbc33512e7)) (q (w 0x191c81449818c52 0x261e59482f6930b 0x26265b180b10f31 0x1c9478d863f11c1) (w 0x2624191498b92de 0x266e3a2870d0576 0x262e4b787071315 0x241443987cb16e9))) (q (q (w 0x25c24dec967102e 0x272e4c480771e16 0x25bc4c584eb1839 0x27a6607893493a7) (w 0x27fe0cb819f00fd 0x272c18f821313d2 0x213a18fc98913a6 0x58c49a82fb01b6)) (q (w 0xc8c388831f0aca 0xaec03b89d31396 0x1aa203bc9890a72 0x99c50c40db8526) (w 0x90c42781638676 0x26f432884311eda 0x251c4b888af1e7a 0xaec19f83230e1a)))))) (q (q (q (q (q (w 0x14e44c48b7511d2 0x1de4b8807713a6 0x1dc4cd8cbb115d 0xc7e1b588ae80ef) (w 0xc7c3a586d7115d 0x25ba03bc0770e1a 0xc7e30686491ec2 0x2edc5b180b11019)) (q (w 0xb5c35e82bb0646 0x437084a50dbe 0x22ba16bc07712e2 0xb5e16b89630dba) (w 0xb2c1758c6b109d 0x472218c8af0576 0x1540a0880d013e 0xc941218aa70f12))) (q (q (w 0xc7c1c68a1d04ce 0x213c19d81811c36 0x22bc5b18f6d0176 0x21cc33784310692) (w 0x156377830f102e 0x25c402a8f3d115d 0x2ec0a0405580ee 0x4763e58c6a813f)) (q (w 0x15602a8b2112dd 0x262c3828bb50e4d 0x18ca18fc2bb12de 0x3a64218c3470692) (w 0x1544b5831f0676 0x25c440b890505ae 0x10c4245405580ee 0x24144f9896b0676)))) (q (q (q (w 0x5e445742d7902e 0x31ac08e833f10e6 0x241416b896705ee 0x1dc4b882bb102e) (w 0x9cc349405580aa 0x25ac19f81890716 0x13745ca84ff0a46 0x262c38287271642)) (q (w 0x205c482805512de 0x15603b89710576 0x30742788ae7115d 0x23a44b7898b0e0a) (w 0xd54457411d80aa 0x3a1a16bc05511d2 0x534457879505ce 0xaac439824b196e))) (q (q (w 0x205c482873905ae 0x147c377805511d2 0x2b2c5d0813f0a16 0x53603b8971023a) (w 0x24d41ca80df0f29 0x53419f88af05ce 0x2ec20a6c05511d2 0x101c0a642d785f6)) (q (w 0x23a416b884f023a 0x5365ea896b00aa 0x1ce422f865f01b5 0xc7e19f835906ae) (w 0x1ce40c1865f1fd1 0x145c151833f063e 0x15c218fc6ef063e 0xe640b885170166))))) (q (q (q (q (w 0xb5c427860d063e 0xa8c03b8971023a 0x244c02a88e9029a 0x474306831f0732) (w 0xb5c427807712e2 0x154474814d0546 0x4ec09f8d3c863f 0x25c43778acb0e2e)) (q (w 0x255c28b8ba086b3 0xc7c1ac887305f2 0xb5c427814d0546 0x25c402a88e9023a) (w 0x41c1ce405580ee 0x233419a8aca80ef 0x14ac56a411d80aa 0x5363858aab18d6))) (q (q (w 0x1c2c44a89bf11d1 0x233437a811d12e2 0x476457896500aa 0x233416bc6f515bd) (w 0x154466833500aa 0x4764b3811d12d6 0x47218fca6d1019 0x341c474411d97aa)) (q (w 0x21cc7b6884f1922 0x15446688af1e7a 0x4744b7864912d6 0x19741338242823b) (w 0x60c64c8c970a0a 0x2c7c1518c1886b3 0x26c4427835912d6 0x1544668817120a)))) (q (q (q (w 0x1c144708513085e 0x1c94084872b0e06 0x2a8c4b54359823a 0x2d041ac87650bbe) (w 0x1c0c382896711c2 0x1b8408e872506ba 0x8f40b0825c86b3 0x47412ec243011e)) (q (w 0x2332217c395073a 0xd644b780551a9a 0x10c622f86ac86b3 0x47451d89c112dd) (w 0x23a22b2c055119a 0xd644b685651c62 0x25b417e842e8acb 0x15944b8800111d2))) (q (q (w 0x1edc457442f86b2 0x22ba32ec8e702be 0x10bc3ca865d05e6 0x15944b8800111d2) (w 0xe52179c35912da 0x65c0cf87951196 0x101e2d6840686b3 0x162a217c3351c35)) (q (w 0xcbc1ba86330682 0x7bc01e8e088acb 0x5c4264838d109e 0x25c429485810afa) (w 0xf344b1854d0e6e 0x17d42fb88210b76 0x173c3e787a91cd2 0x287419284410f76))))))) (q (q (q (q (q (q (w 0xdd440b8905195e 0x1c6c20c84ff085e 0x36c22c5c32f0dea 0x15944b5465d8686) (w 0x1c6c20c8817120a 0x1596466832f0dea 0x1cdc427814d12e1 0x258c2a682eb0dba)) (q (w 0x238441083cd0596 0x1f3c2f98e690bea 0x162c22d83250b9e 0x2da41ba8a1d085e) (w 0xae41128817120a 0x32bc45785650d1a 0x24b42ec871b0832 0xcbc533896d0dea))) (q (q (w 0x5361798055119a 0x22bc0a68f3d10e5 0x77414f81fe829b 0x32b44b8432585d2) (w 0x1d3c25e432f920a 0x36c22f845b11c2 0x2584716852b0aaa 0xbcc306832f0cfa)) (q (w 0x22bc02a88cd0dea 0xbcc3068407029a 0xcbe1ea85c0829b 0xae4636814d11d1) (w 0xd144c3414d915e 0x233458f82a311d2 0x1c14470835d00aa 0x1c94084872b0e06)))) (q (q (q (w 0x5344b782f30c1a 0x325c7888c04880f 0x26c442781831932 0x144c203896b0c1e) (w 0xd7408488e112ce 0x1c94381870509fe 0x18340a6896f0e56 0x241402a88cd05e6)) (q (w 0xf7c06a4055902e 0x16a434d8e490036 0x187c0e1827903f2 0xe5c0cb807281ab) (w 0x3520a6c2f9072a 0x46c3df40d58bbe 0x67c1ce411b8232 0x1ce1b288cb00e6))) (q (q (w 0xbce34b82510869 0x169a1efc5310339 0x213a203c1c70772 0x14a225ec8732172) (w 0x23a22a6c5391456 0xb9c17482eb097a 0x259c02a88911452 0x12f64968055915e)) (q (w 0x1596291851311c1 0x298a2c5c7e90ae1 0x2c644c146938cee 0x3be0f580ee8dbf) (w 0x109a388cbd50979 0x14ac487442786ba 0x1e261ab83208ecb 0x252474380df10e1))))) (q (q (q (q (w 0x22cc6fd40df85ce 0x1f2e2ec8dd88f6f 0x29ba44ac4d30e45 0x133c6dd48b385fe) (w 0x244e2798fe69197 0x11fc49ac1bf0f7d 0x122423384690192 0x146c25949478902)) (q (w 0x30424087610a12 0x356c35a85930042 0xed42d18f070b52 0x185c49a40218bca) (w 0x3acc4d745938c56 0x81249ac2b903ba 0x11a43df420583b6 0x2b2434781b292af))) (q (q (w 0x2b141f18159049e 0x2e0c4eb85b91b92 0xf342c783b51bbe 0x1e9c04382d08d1f) (w 0x1e9e79e88be810f 0x25862fb85f50f95 0x12ee36382bf0975 0x42476a8f5f0e4d)) (q (w 0xef43998ffe92cb 0x134c60a47338192 0x262615f8f5c930f 0x220a4c5c3cd2071) (w 0x13e43e7499b8f4e 0x1f3e06683f689f3 0x15aa4dec19d0735 0x274443c456b8116)))) (q (q (q (w 0x18dc64a49bf90fa 0x15ae2b5856c9397 0x296c42182f91075 0xa5614a8b5893a7) (w 0x10e23d9c7b30875 0x2bfa4f4c27b04d6 0x1d2c3a7836f04ca 0xd7417b436f8e8e)) (q (w 0x1d3e030847d0eb2 0x1fa503c4730759 0x170a0cac19b032a 0x9944aa4a258c06) (w 0x26ec3d583d500a2 0x211c4188a63132e 0x20c627585628f57 0x2600482950205))) (q (q (w 0x882081c35f1871 0x38c16d83691dae 0x3efc1298297053e 0xbd416181d50372) (w 0x94c45987d884a7 0xbd410187d884a7 0x24f44e182f68407 0x80c0288253115a)) (q (w 0x238c17a80f50572 0xb0c4e142538012 0x238c00c892d05ea 0x94c49b87d90012) (w 0x1f6416188ac84a7 0x94c49e820300a2 0x14403f42039166 0x250c559812684a7)))))) (q (q (q (q (q (w 0x2e475f816709ee 0x43c26480e708ee 0xf5c40880b985ea 0xae41b383d11f9a) (w 0x1b740738a8f0012 0x3f82004cfe105ea 0x66c0884127826a 0xf5c5d4411180a2)) (q (w 0x44403f816f02cf 0x39e457681d903ba 0x3f8407382f50992 0x39e47f04111824e) (w 0xa5484a8aec852b 0xeb214acfe105ea 0x2a3c14a8b1d01c2 0xbd47f086dd01ce))) (q (q (w 0x1b0c23b8b0881c3 0x1b740738a8f0d8e 0x1e9a14acfe105ea 0x1b7414a84bf0a9a) (w 0x384262838901ce 0x44428880091fc2 0xa5615c83668013 0xbd454780091019)) (q (w 0x39c36e80e1098a 0x32c05c40099fc2 0x3f840938009058a 0xf5c0ee8d9a8013) (w 0x3f8407386dd0012 0xc4c35983188013 0x38632f85c28173 0x1722093c4f30a9d)))) (q (q (q (w 0x148c2c042c587aa 0x314403d42db8a56 0xc4e0e884fc80f7 0x16d20b2c16509f9) (w 0x117c35586ad0c06 0x3b2c2c289068633 0x27fc1cd43678582 0x292415b8b6486d3)) (q (w 0x1f521e8c87f05f2 0x11c43ea447789a6 0x1a5a262c5250e0a 0x28cc3ef41ed83da) (w 0x153e6058f048a9b 0x16164428c311135 0x153204dcf6d0135 0x2d2a2a6c2e91492))) (q (q (w 0xba416780cf14ee 0x16d623786bf0572 0x2242359cfb5099d 0x2182363c09b13d6) (w 0x1614370854d00b2 0x26c4488181111a 0x166363883d1112 0x73a04dca310941)) (q (w 0x15362dc85bd049e 0x161612882490709 0x1a52363c4c11bd1 0x19945a785a307b6) (w 0x161433947df8b1e 0x7245e681dc8b0b 0x20f6260832e901b 0x105620a840f07d1))))) (q (q (q (q (w 0xda202ccc9100b1 0x21861738369942e 0xe52444c19710e1 0x22241ca40998132) (w 0x17c46704889872e 0x22461ae8726911b 0x221244dc5191979 0xde43e0405980b2)) (q (w 0x221635a846906f3 0x22b637886f30875 0x1b0c38190410935 0x2132483c6e30e56) (w 0x28844914943819e 0x1a54124828892ab 0xbde03082f68513 0xefc011801b01fd))) (q (q (w 0x265e6728ca28047 0x17ea4ddc1911ba5 0x130424e45fb8bfa 0x2343f445fd88de) (w 0x186c2ef8d8a9387 0x13dc0b48562942f 0x33c2678b2682d3 0x134c381872689ef)) (q (w 0x28ae63987be9453 0x1602510ca21097d 0x1c0c7634a3f8a72 0x18963128694948f) (w 0xb12526c27f1599 0x1182529c1e10db6 0xc1c372409d813a 0x1a944388256860f)))) (q (q (q (w 0x95e40286d30cfa 0x17941da8d1d128d 0xe32402c62b0c2e 0x168c2d38233045e) (w 0x41c2119c58f0bca 0x624119494784a2 0x12bc0ac807c8467 0x1e3c236806b14b3)) (q (w 0x93c20d854d0b0e 0x2b4a236c3cd0b72 0x1532115c2310456 0x644224423187b6) (w 0x8c42b7417d82fa 0x137c2b7419182b6 0x1e3e75e844f0463 0x18be3f1862f0ce5))) (q (q (w 0xf6c35d81b11859 0x15b42b784e309c2 0x17942c7853f0322 0x30b40d8854c8323) (w 0x15bc27083db0d76 0x6cc39a87310ada 0x106c317878d0322 0x17943c783f10b1e)) (q (w 0xe2c11583868323 0x6c6119905d0322 0x15c21c5c53d1bc5 0x6fc0e742318462) (w 0x16e21f8c61715a6 0x408445044e187b6 0x1542271c863107e 0xf6c0d8856f0e6a)))))))) (q (q (q (q (q (q (q (w 0x8cc61689d70b76 0x12ac3e981891fd6 0x106c633827b04d6 0x173a0d8c58f0bca) (w 0x3fac0d883b307e2 0x9ec21c878d0312 0x8cc1d08c6704d6 0x6c62c785e50836)) (q (w 0x163c118819109c1 0x17ec27941918bca 0x5043c580a5014e 0x6fc11681cf0b0e) (w 0x13cc3f08ab0814b 0x16e40528ad30c2e 0x5542b783db185a 0x6440d88fc902b6))) (q (q (w 0xecc1d0905d0b1e 0x17947f582330772 0x319c13583370312 0x179420340a5a09a) (w 0x185c31584f2814f 0x422c75a84868323 0x11bc06788ca8363 0x20ec73088728467)) (q (w 0x2c0c27443db90ea 0x214436e82e90572 0xcfc1ed8111109e 0x22fc1a284e28223) (w 0x12d4361895e87b7 0x22c426486d50a52 0x44441f833f07b6 0x1c1c3ea411187ae)))) (q (q (q (w 0xd14440886509a6 0x220c260846f152e 0x1aa21edc59d10e6 0x1e647708329043a) (w 0x1274293855917ce 0x34c07480f90176 0xb045058a350aa6 0x167423b88bd0dba)) (q (w 0x3a623784c1044a 0x1af448087971469 0x96a074c4c101d2 0x3a44d088b905d2) (w 0x1e5c2fe40e987ae 0x236c36e84d3146a 0xf5c26080e91142 0x167454b834500aa))) (q (q (w 0xf6c3d3833f014a 0x15613e8267014a 0x257a074c4c11415 0x3a443980ef0e02) (w 0x89402a86d50a52 0x15619f80a507ae 0x233c4be86291eb5 0x14da077c70d0e02)) (q (w 0x87611285890572 0x72410e86471129 0x197c33c8f510b76 0x163c3a587490a56) (w 0x1b5c3718588843b 0x179411280ef043a 0x1b8a077c33f014a 0xd144be88cf0e0e))))) (q (q (q (q (w 0x21d4077897f152e 0x44402a897912c6 0xabc1c6838704fa 0x29a41c64055814a) (w 0xe24347405580aa 0x3be2c7841b08fa 0x11b2088c59d0979 0x424c34d81bf08a2)) (q (w 0x179413e861f15a6 0x8762c780a713ae 0x18a457581bf08d9 0x284413d89a11232) (w 0x163c05389d7071a 0x96e02a82af0bca 0x2ce426982e90135 0x29412d88b910fa))) (q (q (w 0x8742f280ef0222 0x6a43f28055055e 0x18341d783a108da 0xf342dc8ad3151a) (w 0xabc4eb858f014e 0xe3413d826700aa 0x424c236409b8bca 0x9ec04d81bf045e)) (q (w 0xabc4eb85e5071a 0x1562c78055014e 0x152437c83490e75 0x1eec30b81910ce6) (w 0x179420d85b915a6 0xe8413583cd0b1e 0x11643e1879b0f8a 0x26e052827d0766)))) (q (q (q (w 0x4462c785e50b4d 0x6445c9846b00f9 0xecc1d087670ed2 0x3642e7421d8c2e) (w 0xf3403e84b108d6 0x1f842a4819081b3 0x3642a585850366 0xf9c30b821d0096)) (q (w 0x106c2dc8ad30456 0x9d41e6858f0bca 0xecc1d0826b04fa 0x12e088809b0772) (w 0x17944eb83a108d9 0x6fc11785a30b1e 0x179413a804b038e 0x29643dd404b8b1e))) (q (q (w 0xf8c579862b0e2a 0x179420d85b90b46 0x168a04dc3cd0b1e 0x6fc052809b0c3e) (w 0x17942c785b9049e 0x179456289d7079a 0x163c2f285a7079a 0x1b9a04dc58f014e)) (q (w 0xeec04440a78946 0xb2a06cc58f076a 0x87617d81119aaa 0x96e2b58eff0f91) (w 0x12ca194c60d1f6d 0xf8e02e83db8ee2 0x1621f8c2a300b1 0x39a42e74407972e)))))) (q (q (q (q (q (w 0xf346c48dde88a3 0x11b6442848088d7 0x12c602485e91899 0x17a41da8f1508d9) (w 0x12ce1e68fc688db 0x13862cb81cb1cc5 0x13a603a84f91969 0x37cc39e81511031)) (q (w 0x42843488f13050a 0x113402483e90b42 0x54630e860f0bda 0x3aba27cc5431fdd) (w 0x188c34b45378b2a 0x150e5ec88628a7f 0x2d722a4ceab11c5 0x63c595454b8752))) (q (q (w 0xf3e0e183ce8a9b 0x15ae428806112c5 0x21522c2c9f300b1 0x281c59e458780c2) (w 0x4400783aa8b13 0x21242f788588b2f 0x1b641ea85c48bdf 0x21c22fdc8350cee)) (q (w 0x163435685810a76 0x148c2898be08a77 0x18be3818ef48b1b 0x23ba348cb471321) (w 0x310a35dc9950002 0x4a37cc9a30002 0x2892398c2fb1492 0x368c2c1473b8db2)))) (q (q (q (w 0x151437d85951846 0x1134229844b0a82 0x369a2cac5d70cca 0x1ddc2dc84f309f2) (w 0x73435786b10dee 0x16547fa873d0e6e 0x1134229844b0716 0x1a52229c5d70cca)) (q (w 0x26b2124c69b0492 0x2c425044f9867a 0x13941ed40b7816e 0x15c404180150822) (w 0x3fc0a581450ada 0xcec5ed40158306 0xcec0c48d628107 0x28345af41459086))) (q (q (w 0x1c3415d8fd700b2 0x217c62e8b6911b2 0x51442c86e10002 0x282442f41459086) (w 0x51441d86e10002 0x191402c41459086 0xf52208c6ad07b7 0x13964ce884708de)) (q (w 0x1622cac6dd01d1 0x309c02c46459f52 0x1d9e37183148df7 0x1caa3b8d0871075) (w 0x1e5e18a878f89a6 0x21644838c2f1079 0x197c3cb86470ca6 0x2fbc42083450e72))))) (q (q (q (q (w 0x1af4376835d0e0e 0x1d9e18a84d30ece 0x6c2070c0e10e71 0x1df20d8c31505d2) (w 0x2b2c31688450fe2 0x1d9c42e83391a86 0x6c641f81b11076 0x173c42c86150b95)) (q (w 0x21140ba81850c66 0x10640d880590fe2 0x1bbc38d850b1596 0x121a20cc76710ba) (w 0x16418a8b63154e 0xd14420860d0362 0x10641c6838704ce 0x6c63b3885d1596))) (q (q (w 0x1bbc33783470915 0x217442281b10833 0x1d9c1bf41b18ece 0x1dd41c641b18362) (w 0x106437780a110a6 0x1bbc5b381b08143 0x2ad418a44198676 0x14945ff448b903a)) (q (w 0x1c1c15d848b1712 0x16420c885d062a 0x122c19688408917 0x18dc32381288917) (w 0x122e19b848a8b97 0x122c0c482af0ee1 0x3254837466f8362 0xa3c10c8121124e)))) (q (q (q (w 0x1c1c5db83210646 0x16420c885d0576 0x6c44f283150cde 0x278c0d843158916) (w 0xc5618a8841068a 0x10661dd8b851905 0x162245c2e9143d 0x144c7ce42a5854a)) (q (w 0x1c3453c466f8a46 0x19bc5f78ef48ecf 0x19ba3b8c7910a26 0x12023bac891148e) (w 0x131c428846509fe 0x128c4278849076a 0x2152263cbc917f2 0x20ea263c4c70eea))) (q (q (w 0x187c6e48a9d2032 0x2f543b8885910aa 0x213a3cbc84908fa 0x210c18a879709ce) (w 0x18fc3374797898e 0x1e6642f8a3b1dca 0x1642638843062a 0x6c467544c78f2e)) (q (w 0x21223cbc7990363 0x1cc0a647998fb6 0x1e6441d89d300e7 0x954428479986fa) (w 0x9523cdc6d504ab 0x9563cd87470a52 0x180c3a486d7107d 0x42439287270cde))))))) (q (q (q (q (q (q (w 0x9523cdc1b110be 0x210c13e879b067e 0x19bc42786030f32 0x1c9c37188550c1a) (w 0x1dc442c87750e4a 0x42442f84c710b6 0x6c63cb80590362 0x6c212ac5b50d91)) (q (w 0x192451d44c79fae 0xc5442f84c700b2 0x16d61268434898f 0x21041b58c350701) (w 0x343c18a885f0e02 0x131c42c82830dc2 0x6c40c48f3d1076 0x131c42c828319c6))) (q (q (w 0xe060d88f3d1076 0xe061c08c911085 0x1122263c2791bad 0xc54421466f8b3e) (w 0xe04618885a8ee3 0x1e5e76a8caa8eeb 0x309a3ccc775107d 0xa8e32982a3163e)) (q (w 0x2d923cdc9d30595 0x1f0e41d8f31090e 0x1e463c889cb0e49 0x1e621c0c6db0701) (w 0x295402c47c98d7a 0x1f5630689dc8fa7 0x120c209850909f5 0xa32209c0c50496)))) (q (q (q (w 0x193c3e9428d80d6 0x361c02c47d38c1a 0x1f960ce82fb0fc3 0x1c6c2fa851f1225) (w 0x1bd419a842f0e32 0x206653688248beb 0x15b237bc6f71a51 0x14f46508c730256)) (q (w 0x228c00488668257 0x8ee11d805890a7 0x162109c21300b1 0x2ce45b248cb954a) (w 0x24da480ca671e62 0x2c4449b49139d8a 0x31448988c912f2 0x2dbc4c748c99202))) (q (q (w 0x3cc400948c99192 0xc1a464c8c910b2 0x232437086f90d96 0x8f611e8058860f) (w 0x1a1a039c2f900e5 0x2a9c02c468784ca 0x232617c8f188df3 0x1c623e0c3b50f81)) (q (w 0x22340fb8b8b045e 0x1845bc49018092 0x10c13b491392d6 0x244c7b6885884ef) (w 0x1cc447949139172 0x249e5e388588e63 0x216449382bd0025 0x120c35a89da8027))))) (q (q (q (q (w 0x257e79988b8924f 0x5f4026826f03f1 0xef427987690ae2 0x35e400187e90b42) (w 0x3d1c38f8b871c2a 0xe2878cd10832 0x1362878b9b1e09 0x162150c2a100b1)) (q (w 0x193c02c429f853e 0x192632480588b43 0x162325c64b00b1 0x90c02c46398c72) (w 0x193e32980588487 0x162328c65100b1 0x90402c423f847e 0x88611282208483))) (q (q (w 0x16210fc225043d 0x85402c429b8536 0x194e1128656842b 0x16232bc2250cb5) (w 0x18fc02c463d8c7a 0x196611286588c7f 0x16210bc21700b1 0x84402c42198432)) (q (w 0x196e53580588423 0x1624b1cba700b1 0x8945bd42938526 0x2676509805892d7) (w 0x33ea3cac79500b1 0x253402c49cb844a 0x274e4fb8058929b 0x1624f2cbbf00b1)))) (q (q (q (w 0x2edc02c49f39d92 0x27864f0805893ef 0x162504ce2300b1 0x89400f4a0d94f2) (w 0x19c63388058803f 0x162509ca3d00b1 0x306c02c4a25986e 0x27c611289f0946b)) (q (w 0x1622ffc2250bfd 0x19a402c4a3d9766 0x1e1611287848cd3 0x16252cc2251745) (w 0x110c02c4a639c82 0xa4614880588887 0x162534ced500b1 0x124402c498d931a))) (q (q (w 0xaae15580588923 0x162535cb8900b1 0x97402c45998b32 0xc96192805884bb) (w 0x1624b2c96500b1 0x234402c411d823a 0x29ce837805891a3 0x16206dc0db00b1)) (q (w 0xd6402c48ab9156 0x29de58f805886b3 0x241a53cc22517f5 0x1d9c02c4225844a) (w 0x1e5e3cb80588ecf 0x244a02cc2a300b1 0x10b424d42a388fa 0xbf467944298852)))))) (q (q (q (q (q (w 0x42738c00920f 0x1b84181890714fb 0x1b9c2668c0094ff 0x1b840008c5d014e) (w 0x2a2e53f8f569503 0x310a534c70314d1 0x29fe5458a7f1502 0x29fc17e83591299)) (q (w 0x161e2c388ee86b3 0x121624289ed14fd 0x12141ac80611885 0x1216386859886b3) (w 0x1cb41ac84e70e21 0x163c235435994fe 0x19e370806688d7 0x1c9c392863f0fd9))) (q (q (w 0x32522ccc9a10212 0x13fc31f90050a9a 0x1c9c78d87250a4a 0x1ff42cc88bd0212) (w 0xd6403384c307aa 0x19e81f86e10002 0x3212261cb2b1275 0x33c2434599819a)) (q (w 0x121615e8484929b 0x19e0338b6906b1 0x1b2253fc0851039 0x1c342428a81940e) (w 0x317403388d90576 0x24ca033c6e10002 0x292c51344859656 0x33b452180cd14fe)))) (q (q (q (w 0x19e03382ed0572 0xf3468f8b7708a1 0x22d445485430ba2 0x1fec45288b1107e) (w 0x22f450e865d195e 0x166a32ec89f0ba3 0x3b9478e85250c7e 0x283a513c7011476)) (q (w 0x3c53f4a4b8e16 0x2a2419685d09517 0x3cbc61889f3113e 0xd640668a7f1f5a) (w 0x462e8a3700ce 0xb44370870d11b2 0x462e86c9144e 0x197446c45d18dc2))) (q (q (w 0x44ef465d8dc2 0x29ac5034a898dc2 0xcec45e4a8f8d86 0x1234167465d8cba) (w 0x22a2246c2ed14ae 0x16140a288b90a9a 0xd6445e865d0a2e 0x2a24547848d06fa)) (q (w 0x19c51b85d108de 0x462e8a4b144e 0x40fc53f40678dc2 0x19e03382bd057e) (w 0x516238848f0cd1 0x19c37080011131 0x12365aa8c4280cf 0x12322a6ca5f0e4d))))) (q (q (q (q (w 0x362033cd5500ce 0x290c41f40d9877a 0x1236751902500c2 0x123624680670e21) (w 0x12322c3c58712cd 0x145c04140b5816a 0x14440c484c2891b 0xcd46b544c386b2)) (q (w 0x1b84000906a8ba3 0x48e09188ae8cbb 0xcec47846699146 0x1c4405a80bb1133) (w 0x1dd43344a2780ce 0x19c388806110ba 0x289c370800118ba 0x3b9420085309487))) (q (q (w 0x19c1ac8a491e3a 0x41b405a80cb0606 0x289c52184c30606 0x1b8400080670e22) (w 0x130e62e8a0486b3 0x290e3708a278002 0x290c05d889910b9 0x19c3888061016a)) (q (w 0x2d40848a0c816b 0x1841ac8a4310b2 0x19c38886e10002 0x2d676288e280cf) (w 0x27d4033c0671885 0x120a033c0671eaa 0x1f021acc4690182 0xc9448947c18bce)))) (q (q (q (w 0x21aa44cc5cd0bbe 0x1c9c78d8a470a46 0x85e10b860a941b 0x21f2305c0111515) (w 0x1b8c388487d910e 0x19a439684e69487 0x1b2c4378e3105da 0x18449646cb93da)) (q (w 0x17746ec49ed9092 0x2174030896e8bbb 0x297e71886689497 0x22a441f90b91169) (w 0x310c3708067113e 0x1cb452f80ad1c62 0x15a40334a5f9862 0x20fc44f88bd0ad3))) (q (q (w 0x1b2c7188c430dc2 0x321a365cc3114be 0x203a265c97d0996 0xae018802b178a) (w 0x22ba018cc4f0d95 0x22a445884b309a2 0x1afc62e86d10d9e 0x197462144d1940a)) (q (w 0xe5c0c981988cbb 0x134418487f68d97 0x1972268c0310cba 0x134426689510062) (w 0x664156835689a3 0x352453341998d96 0x34042d6860d18ba 0xc2437584cd0dca))))))))) (q (q (q (q (q (q (q (q (w 0x12cc49d46cb89a2 0x133462e86cb0996 0x1fdc37586e513a2 0x13441848d0114ce) (w 0xc245138c428613 0x67c48a43098dc2 0x9741ca44b386ae 0x1b8453e44cb873a)) (q (w 0x3d0448383090062 0x134625583c8899b 0x2b435d84d51279 0x19c13a85691352) (w 0x1334184885f1802 0x1b847a98c430002 0x310c00087e70062 0x1b840188f411ea6))) (q (q (w 0x2b6109823c8063 0x2aa2184c2a910c1 0xce415744cd88b6 0x15a664888be89ab) (w 0x35c35dc0bd01f1 0x2ec66c8cce81af 0x1e9c44180f515f2 0x1542365c031117e)) (q (w 0x60c4c3455182b2 0x6944cd46cf8d96 0x69634686cf12e2 0x1162367ced71255) (w 0x1b6c62a408b8116 0x10e445f81cd05ce 0x220c68a875b03ee 0x7de41b89250f4e)))) (q (q (q (w 0x12407d82690f05 0x1e7c06281f70b0a 0x23e4365817302fe 0x6944d480c7182e) (w 0x1e9c44185f10092 0x25c449e8031134e 0x1b2c27f81810d9e 0x1b3e1d78fa488b3)) (q (w 0x15ee26086c70af6 0x34ca368c1810d95 0x4b428f80b9041a 0x159c26e83c90e3a) (w 0x250437a845f0b02 0x37c1cd88dd06be 0x12ac3d2835105ce 0x20dc133826900d6))) (q (q (w 0x23e445f8171124a 0x2f45ee406b867a 0x1ac58081f6825b 0x5cc45f82e70fc2) (w 0x15ec4bf812d02fe 0x116436888f90be2 0x6944d486cb02e2 0x372c4b8893d0092)) (q (w 0x287a0fbc031134e 0xbbc18489410632 0x23e40fb88830552 0x7de07a88bf0da2) (w 0x1474106c46d1279 0x220c4ca8925106e 0x6944d481f70f4e 0x1f840358ba485df))))) (q (q (q (q (w 0x23e40b888bf05ce 0x25c449e80490af6 0x5c40b9817f05de 0x220c0c089950bce) (w 0x6944d481f70f4e 0x1ae01889a70d96 0x39b40e1862915ed 0x179c17380df0fc2)) (q (w 0x2bda177c031134e 0xc260e18629067a 0x8f410c87a316d9 0x18e41cc892b0486) (w 0x24ac177830907e2 0x23e44ca85e702e2 0x7dc3d388830302 0x269c36581a51352))) (q (q (w 0xbbe03584ff0062 0x13fc177820d12e1 0x2654492883700d6 0x26a40fb87a71106) (w 0x1ae3658183034a 0x14e47a884951415 0x31242b68a1b19b2 0x3c1d5812909fe)) (q (w 0x134c0c1852d0022 0x7de59d8c80834b 0x4a44ae81a50f31 0x1af436286fb0a5a) (w 0x1c9438187050212 0x1640fb420d8c92 0x4a414f8a7683ef 0x1b1437d81f710ce)))) (q (q (q (w 0x1d3c38187050212 0x1c94465820d097a 0x2f8c4a541f78c92 0x1646488c4885df) (w 0x1c1408486fb05de 0x83425e874f0e06 0x7dc32487251196 0xbec1ef87e083ef)) (q (w 0x1af437d80590f32 0x83432487250e0a 0x3f34166405983ee 0xbac45142ef9492) (w 0x7dc02c884305de 0x1b1410684bd0e9e 0x16632487251196 0x223485082450519))) (q (q (w 0xce44d641f7889e 0x9161328194841b 0x18743af820b0b9d 0x2b0414281ef0c1e) (w 0x114c1c581cd006e 0xde2e68665179e 0x242a132c159024d 0x184001428d8dfa)) (q (w 0x116c06d40038bce 0x177c6058f068633 0xd7e287801686a3 0x121a1c5c27d0f6d) (w 0xf7e06780cd010a 0xb42227cb63131a 0x12ba22cc2bb07be 0x1b0c0a2426584ca)))))) (q (q (q (q (q (w 0x23440fd8a3c828b 0x121e2388a8e83f7 0x168c0e381bf1cb1 0xce448f44958b4a) (w 0x12f60678cd8895f 0x33d43c482a10479 0x8f62d98215058e 0x274a259c4b31111)) (q (w 0xcd454a456793fe 0x1b2e1be8a5a8c3b 0x359467c841703a5 0x187c0e187bd1ac2) (w 0x105e17e8c4083a7 0x29ca368c51d19d1 0xbec83646e58a26 0x2ec09d8b068dd7))) (q (q (w 0x12040e288848df7 0xf7a026c50f009a 0xb4418681c59492 0x1ac44589a28dfb) (w 0x23e43d388830e9f 0x217a3afc9a90ad2 0x3d123afc75f20d6 0x35ea194c3291b02)) (q (w 0x217c66787a38176 0x220c370837d20d6 0x1e9649e82b10f4e 0x268c1e789650ebd) (w 0x26543d3888300d6 0x1b442f43cf927a 0x1e9447c8971079e 0x1c9430687da879f)))) (q (q (q (w 0xf3c3ac893d0562 0x1e9c44189950ebe 0x3b3c59b85228563 0x217c53487271e36) (w 0xf3c3ac82b10dd6 0x24f43af87a511f2 0x24f2158c7a71106 0x3b3c29181831656)) (q (w 0x1c9c5288a4709fe 0x1ac4d182b106ba 0x217a035d06b10be 0x23e445f8f6d0e9e) (w 0x220c03589a90ad2 0x8440dc406b8f4e 0x11141d841df83be 0xbd617a87aa8563))) (q (q (w 0x173a100c2630401 0xa6c1ce43b1888e 0x15a610e865c879f 0x148c6098c0d0e49) (w 0x320232eccff0a26 0x1d9403546eb9e36 0x1d6605d8b148e9f 0x20ea3afc8050041)) (q (w 0x40308c5d10de 0x2ff41d447a590fe 0x1abc3ce85a28f4f 0x256438c851f038e) (w 0x386c71e8629095e 0x1ef65b488648f57 0x1aa3f3c3cd1aad 0xbb417e890d113e))))) (q (q (q (q (w 0x2aac41d42ed8dc2 0x20161998d6a8fef 0x22043fb8cd710cd 0x28619c80a08fef) (w 0x21fc41bc03110f9 0x218600088f490bf 0x228c45780191171 0x21cc6c6886c8033)) (q (w 0x21be43e888110f2 0x19fc36081db0b85 0x9d44e588f283b7 0x148c2898f509107) (w 0x227e2ac86a2910b 0x3bd245fc56b11d5 0xed404d48d18e02 0x23e64f688e291bb))) (q (q (w 0x242e291851310d5 0x2456468890d9dca 0xdbc47387410d55 0x16b21b7c7010b02) (w 0x3bc48fcf9b161a 0x144c4428be10bb2 0x132434f836f0a46 0x1a3448a80610362)) (q (w 0x1c0448788d10062 0x290a077c7011486 0x87c822436f8e02 0x4438082bb0ece) (w 0x11ac48f421f801e 0x176410f89cf0dae 0xb6c289888517c2 0x13240cd869f0b02)))) (q (q (q (w 0x1a341b780610362 0x1c0448788d10062 0x135a10fc0ef00e2 0x2eac35c436f8062) (w 0xcc41b7847507ae 0x1bc34689cf0dd2 0x1c0448788d11216 0xdac334436f88fa)) (q (w 0x23a21b7c47d06de 0x16040cd836f0dc6 0x2344077821f1216 0x15e477240ef8e02) (w 0xb6c2898c488337 0x1b5c468819b0b02 0x3be38080ef0e96 0x66e5f088dd1f35))) (q (q (w 0x3be07785731dc9 0x87e07785030dd1 0x33bc4c2819b0ff9 0x3d4430583ab099e) (w 0x19241988011001e 0x140c481821f0c8e 0x1a3407785290a56 0x3be46887010062)) (q (w 0x14ac008800f15d1 0x191c4688701121e 0x3e6c2918ee4843f 0xb6e323864111a2) (w 0x13143888dc90d3d 0xa3a1b7c7010a56 0x23441b78011001e 0x191c320860d01de))))))) (q (q (q (q (q (q (w 0x2344486821f05b6 0x87c29186e8843f 0xb6e10f86e8851f 0x33bc2ec846b062d) (w 0xeb407784b5110a 0x4400783ab0752 0x2f8410f889511c2 0x243c4688031051e)) (q (w 0x66a077c2db0e02 0x238401880590b5a 0x3bc36a888519de 0x2254435890f05b6) (w 0x23441478701043e 0x87c39f86a281df 0x3e6a0cdc0ef0ab2 0x2f842ec846b0b5a))) (q (q (w 0x23842948f510062 0x87c0cd8cef112a 0x234414780ef0e02 0x1ba4380821f04ae) (w 0x18443940ef843e 0x144c374419b90ce 0x33ba077c21f01de 0x15940398c810fb6)) (q (w 0x35a41a5852309a6 0x2344018868d0a46 0x1924323860d01de 0x1ce38087271476) (w 0x1c92077cc911125 0x87e07782cb0d8a 0xbec39280d11821 0x95e28984d3001e)))) (q (q (q (w 0x1caa147c0c50dfd 0x3be077821f04ae 0x87e2c886170b49 0x95e4ff85750cf5) (w 0x3ba16dc1c31ff5 0x179c5cc40ef8c5e 0xd2e0e38592862f 0x1caa1b7c6d907a9)) (q (w 0x1ac0778dcf1296 0x17f407843ab80e6 0xeaa078c15f0202 0x1cc03580ef0b96) (w 0x3be2918c2880e7 0x1c2c3b2407380e6 0xeae17d839682bf 0x202a235ca4b11ed))) (q (q (w 0x255427e4475819a 0x2bf411d44c58aa6 0x1efa2a9c65b0536 0x13fc7e145659aca) (w 0x1646039893a8af3 0x164e2388705122d 0x172e5868ded1341 0x196e79080310d21)) (q (w 0xb9c4a483eb1111 0x19ee64888ba87d7 0xe5433f82610b89 0xbec0cc42998532) (w 0x19fe67889388333 0x267a348cf6d1175 0x57c7d1469f8862 0x12720afc06b133e))))) (q (q (q (q (w 0x1ae623884cf0a42 0x23d204ec09d0d45 0xa6c11d46a3a172 0x1ba622283928477) (w 0x1aa095c5010255 0x3cf400c45018a52 0xf060f883c08a53 0x1bfe0ad894509e9)) (q (w 0xf8a380c06712d9 0x7470d8e691dde 0x1eaa00ecb61028e 0xbd424543e38672) (w 0x9d42f687b685eb 0xc161fd83048917 0xae4113809905bd 0x2dc41ea409985ce))) (q (q (w 0x1d962968a728e7f 0x1d9e42d803110b1 0x18f6328863d0c15 0x1b7407585570971) (w 0x14ae295806a81d7 0x1eea2abc75b13d1 0xd041c147ab8816 0xc449b438384de)) (q (w 0x1cc48947b79272 0xc2e18588ec8f77 0x36ea3fec7cf1235 0xc418348938d86) (w 0xe261c48710860f 0x196a17bc2f70e21 0x19c348465b9ada 0x5e615c81788d23)))) (q (q (q (w 0x15a2468c6dd1771 0xbc4081456993de 0x23760188fa08207 0x121a176c30105d9) (w 0x16742e543018576 0x172e0188fa2890f 0x1042474c0311401 0x239c12e4411853e)) (q (w 0x476306811c84bb 0x24d2163c2c714d5 0x1bbc39c48e785d2 0x12ee36084ba8e73) (w 0xd9a00dc01b009d 0x178c263404f86aa 0x131e1d0879c86cf 0x12a2f5c5eb1665))) (q (q (w 0x146420c404b84f6 0x14662f68a548833 0x7a3cec35d1419 0xcec79b401f866e) (w 0x89644882249217 0x1bf201ac58f0069 0x17b44cb46fd80ce 0x22635a80889123)) (q (w 0x13a2319c33b0c65 0x14940d244e9991e 0x1c36386806a834b 0x1aa36bc6d700d5) (w 0x1c2403546d58daa 0x1c2e385806a8e13 0x1aa369c6d300d5 0x1d14035436b86d6)))))) (q (q (q (q (q (w 0x1d063a0806a8e8b 0x1aa33ec67d00d5 0x1a0403546798cf2 0x1d0e3a1806a8d03) (w 0x1aa1b0c36100d5 0x1a14035435b86b6 0x15862b0806a8d0b 0x1aa2afc55f00d5)) (q (w 0xdc4035437386e6 0xd8e1b1806a86e3 0x1aa1b2c36500d5 0x1a0c035436d86da) (w 0x15562aa806a8d07 0x1aa3a6c74d00d5 0x1d2c03547498e92 0x1d1e3a3806a8e97))) (q (q (w 0x1a22035c75100d5 0x1cb434546898e5a 0xdee396837a8d17 0x1f2a1bbc72d06ed) (w 0x1cb632f867d0b1e 0x36a2bbc5770d59 0x317440f47518c72 0x1d1c343874a903f)) (q (w 0x243619e8ccc8d0f 0xf52487cb1b11c5 0x1a0c3a385c90a02 0x11bc2149060922b) (w 0x1c341b5806a9237 0x6de0db82ce923f 0xdac48f86090641 0x24961b58748923f)))) (q (q (q (w 0x1014338902f0641 0x32a433742198432 0x325c062828f0496 0x13042808922851f) (w 0x1cc47b466f88de 0x33c44b492391e6 0x2df449741d583aa 0x136c0628183167e)) (q (w 0xb2445444db8f32 0x1c4472f803109b6 0x1af4361864700e6 0x1b145e344db9e36) (w 0x31c3b548979e36 0x1e6459b80c50306 0x191c72f868d112e 0x1c440398f1b0d7a))) (q (q (w 0x2cbc58740c789b6 0x320226dc7251cbe 0x16a405d81c316ca 0x179426d860d1cce) (w 0x3e6c5f08cef076a 0xc402c8711018e 0x18dc04e40c7884e 0x1cc06383fb0cee)) (q (w 0x169476e83a6818f 0x183423f83590e66 0x1c9c39281c309fe 0x1c1426e865b00b2) (w 0xdea1fdc80f1266 0xe540ed84db82c2 0xbe44648ae3059a 0x21b40edc2a919b2))))) (q (q (q (q (w 0x31c21380bb07f6 0x8141bd43fb925a 0x41c0b08a650ff2 0xbe457181db072a) (w 0x183449342058552 0x164393872509fe 0xfec102886d0cb6 0x1c142138933125a)) (q (w 0x324445a43fb818e 0x416c0e180588cb7 0x144433d87110cb6 0x109c03980310e22) (w 0x844df465b87f6 0x1c940ed860d0fea 0x3147b58d1d0d1a 0x2ec03980310a22))) (q (q (w 0x196c1fd80c70e0a 0x81443c40c78e22 0x196c1fd8427162a 0x31e03980c70e22) (w 0x145402d83b30839 0x6943cc405b8c56 0x1b1435e870312ba 0x69606387250e56)) (q (w 0x281c39089171e2d 0x2b8c26d839483b7 0xaa417c88470532 0x25340c18b071902) (w 0x76c7a288a70176 0x33bc2cb800f0022 0x1cc0d286470c6e 0x31e0638dd5018e)))) (q (q (q (w 0x1aa20b2c16d02c9 0x17020d2c64708ba 0x13ac31b81db8b2e 0x1fc0d287270e4a) (w 0x1d1c1b2836310e2 0x1b4c084867d0e92 0x123c16841a5818e 0xf52102c2bd173e)) (q (w 0xd943a685c10ac2 0xa6633e86d310e2 0x1b4c385870903b5 0x794102852e87f7) (w 0x1d1c1b184eb0ab2 0x108435583fb0e92 0x694369867d0532 0x21fc2588766840b))) (q (q (w 0x14d214cc9911272 0xaf42e083d516e2 0x11842ba441d834a 0x1c413086ab0732) (w 0x118220ec41d03ca 0x10865cf81e500e2 0x1aaa213cb9f03c9 0x108620e84ed0842)) (q (w 0xdec0b584b9065d 0x15cc1cc835704c2 0x13b4210857508be 0x1aac102841d09d6) (w 0x183456588bc840b 0xcbe5d088bc84c3 0x1e24193806f15c9 0xc9e5d08be680df)))))))) (q (q (q (q (q (q (q (w 0x10765d08b3f12f9 0x108622f84d70121 0x2e8420e80c510b9 0xbec27f80730c1a) (w 0x2f5452c441d8e22 0x1cc0b087e108bb 0x179c18444b19112 0x136e36b86c889af)) (q (w 0x13ac0b6810d0a69 0x14d2086c19d0122 0x1a8408684cf0962 0x10b4039839d10e2) (w 0x1b5c3a3410d833a 0x1c2c3848f9a82db 0x14be305886a8963 0xca1b4c2a906d1))) (q (q (w 0x196e355820708be 0xfec3a786d303b5 0x1a864ff87e083b7 0x1d242ac816f12b5) (w 0x1fa382c6d30e8e 0x1082390c36506c6 0xd8c39086d513fe 0x1086018874d0e8e)) (q (w 0x14a3b5c2a90cb5 0x1e2632b85b109ee 0x23da3fcc4f717a9 0x22d2423c2f71742) (w 0x211c33e88a91b92 0x211e03984cf0e22 0x211c04884eb1891 0x180c216860d09fe)))) (q (q (q (w 0x6543f283db0d3a 0x23261978680912f 0x183427f8073112e 0x232603988c8912f) (w 0x1a343b3806111e9 0x1484334492b8062 0x13fc46486a10a5e 0x225c301842d0c1a)) (q (w 0x225e79f89ec8d43 0x292c464c33b0e3d 0xdac4bb88c0925b 0x23dc5d086d70e96) (w 0x13ac2778521125a 0x10b430684ff0a5e 0x1c42496c0730c06 0x23dc4358521002e))) (q (q (w 0x10b430684ff00e6 0x13fc00b49358c06 0x1c4417b867d175e 0x24d41ed80730c1a) (w 0xfac350892d13d6 0x1cc3c486a18d42 0x195a3c4c42d0c06 0x1cc21686a1127e)) (q (w 0x3bcc20046a18c06 0x1a8429a8bf301a2 0x1a86039842d0f12 0x23223c4cf9f0e95) (w 0x39aa496c60d09fe 0x11ac4968843018a 0x1cc29785210e22 0x180c216860d09fe))))) (q (q (q (q (w 0xb8c1228090925b 0xcec1ed88c1108e 0x1a74306833d066a 0x13ac27784f10e3e) (w 0x183427f80730a6a 0x24b435082eb085a 0x44007854a89e3 0x152e29084cf019e)) (q (w 0xbac2a584f11179 0x180c2168073125a 0x1cc45e44f18d42 0x1a8427882e70a97) (w 0x12241ed8b488d3b 0x13fc41f80c50412 0x13c417d82e70c1a 0x21dc388869d0d42))) (q (q (w 0x180c35084f105ce 0x1cc19381da89e3 0x1484278860d09fe 0x123c1674327885a) (w 0x181417382b9122e 0x2a7c193448f864e 0x81657882048d3b 0xf542378b9f0805)) (q (w 0x1814278869d0b86 0x29ec130469d864e 0x1814360807300de 0x123c19386070c72) (w 0x98634e806f8da6 0xafc239806f0d91 0x1be193860504c2 0x1f8432b87f90cb5)))) (q (q (q (w 0x1aac29a8575080a 0x10b403982f90552 0x14d2130c06f09e2 0x1cc2ba87e108ba) (w 0x2f52193c06f085a 0x1f6c49d445d80de 0x123e4d288811326 0x117444487211742)) (q (w 0xc9c35583f1055a 0x183427f80730062 0x984037871109e2 0xfc477c848e864f) (w 0x1834037871104c2 0x1d2222ec03100e6 0x181422e848f8da6 0x1cc1f8838f0cae))) (q (q (w 0xe3e19384f1085a 0x10b40398a590a69 0x1a3414c445d80de 0xf2c5c642998062) (w 0x220449d839317ce 0x1b645d0885d134a 0x18e41cc8721083a 0x15d422f857308ba)) (q (w 0xc41c786ab088a 0x10b430684ff00e6 0xbec130806f09e2 0x2e7c102438f864e) (w 0x170c2cb84ef09da 0x76c20e86d90b82 0xc9c173838f0c6a 0x98403784f1085a)))))) (q (q (q (q (q (w 0x24ec0628f0880df 0x81642e89a51326 0x21fc130c2f90ed5 0x2eb2193c4f10062) (w 0xc453083271742 0x1bc30684ff00e6 0x1b747278c54864f 0x3ec45e878305ce)) (q (w 0x22040248d590496 0x2cfc241897d0d6a 0x217449d8c17018a 0x98430684ff1742) (w 0x1bc2788073064e 0x264c4ee8a0884c3 0x18343468827090e 0x52411480b8864f))) (q (q (w 0x422c1b480bb067e 0xbe42598a7b09fe 0xecc08d832f00e6 0x6fc25988db0b46) (w 0x2b4c01385f305f2 0x2204504847b0b1e 0x121c4c9893b17ce 0x21744d288331242)) (q (w 0x10b430680310d1a 0x9843888521064e 0x2e8403984ff00de 0x432013c60d09fe) (w 0x2f52013c02705f6 0x1cc21686570a42 0x1a4449540b9880a 0x4343f28420821b)))) (q (q (q (w 0x13bc27587410172 0x1d1c018852112da 0x13bc27584f10e9a 0x43601388608173) (w 0x43205cc0310172 0xf4429a410d8062 0xc405c842d00e6 0x1bc49c858f15a2)) (q (w 0x26442e58073134a 0x46e01880b911ba 0x46c47a833912e5 0xc44d280b90b96) (w 0x236430684ff00e6 0x52636b89248237 0x180c086811b1176 0xc405c8be10c0a))) (q (q (w 0x1b5407440b9885a 0x1e340e7410d8a02 0x6ac12786730fc6 0x25f44eb87cb15a6) (w 0x1c141eb858f021a 0x1cc346893b1102 0x1f208dc0b90c1a 0x6ae1e683b304ca)) (q (w 0x46c0e7c33d13f9 0x195c2f986050c06 0x1d3208dc073085a 0x339c4c9422986b6) (w 0x1cc30684ff0236 0x2fac17c84b28237 0x98619d833510d6 0x168c0d5867d0e09))))) (q (q (q (q (w 0x1abc35886f10de6 0x1794130871d0dda 0x3204086839f1016 0x165c008800f19de) (w 0x46c31c8a091f36 0x2e4216860d09fe 0xfac624411b8a42 0x18e44fe833b10d6)) (q (w 0x6ae0e78521085a 0x98628086d50e8d 0x276c2d483dd16e5 0x1d1c0e4853903ea) (w 0x25f44ee86d3122a 0x181430181c304c2 0x24ec5f38a091326 0x148408d8d6d0356))) (q (q (w 0x2e4039842d0c1a 0x17941da8d7e8237 0x6ae49d899312de 0x183427f8d7f0e21) (w 0x7d41da871083eb 0x1c2467741f58236 0x5b445442658e16 0x9942788cef09d6)) (q (w 0x14d20fac1f5085a 0x46c21681f5080a 0x1c1443641f580e6 0x17946b6867d07f6) (w 0x2e421681f508f6 0x403403788ee83eb 0x21e47cd833f0c72 0x1b4c382874f0e92)))) (q (q (q (w 0x5b445a406f885a 0x25d40378ddf0a72 0x183405c81ab04c2 0x259c499807309fe) (w 0x10b40fa84b10236 0x73c1ed406f89e2 0x14844b7411b80de 0x1cc346811b090e)) (q (w 0x339c45e411b80de 0x1cc27584ef02da 0x1bc1ed860d09fe 0x8a46b841cf89e2) (w 0xce4199853910d6 0xf6c23289fd00fa 0x1cc5f3811b09e2 0x18d421681cf19de))) (q (q (w 0xd84076411b80de 0x13243a6816b0a5e 0x140436a84b5097e 0x76a076c00f0b2e) (w 0xeb40768f510236 0x13c40e78011001e 0x1be216806f0c6a 0x21e4433886907c5)) (q (w 0x184388411b9102 0x23da0e7c31502d7 0x1bc0398389004e 0x183427f8ba10a42) (w 0x20a403741db80de 0x7cc0a9884a83eb 0x9d46a182af143a 0x1abc01388f7066e))))))) (q (q (q (q (q (w 0x70c4ee8cf913b6 0x1794504806f1102 0x7d424389931276 0x183405c81db0d1a) (w 0xdbc41a415380e6 0x12ec0dc42298b8a 0x127c11180cf07be 0xe12132c4c108de)) (q (w 0x1c5403e87cb0e6a 0x25f2193c58f0096 0xebc1d9832704ca 0x2b4c01a85a3037e) (w 0x20cc11483d70b1e 0x1cc49d85e50be6 0x11bc11188bc806b 0x22f434989d712fa))) (q (q (w 0x23dc19b80350392 0x54c01380731276 0x1bc30684ff0356 0x121c4c980b91412) (w 0x181c30186050d1a 0x10b40ed81f517ce 0x1a4c45e403580e6 0x1cc293852117ce)) (q (w 0x44c17588bc8173 0x7e426780cf0076 0xe340b8818110ba 0x220418b81c304ea) (w 0x1cc01889a50172 0x260c11983d48077 0x428442e84cf07de 0x24ec2ce81f30392)))) (q (q (q (w 0x1cc01889a50bce 0x3b4c42e40b98386 0xf2c1ea839308de 0x22f2089c93b0b3a) (w 0x25044de41538db6 0x223442e88bd05e2 0x44c0a989830392 0x1aa4222845f0ae6)) (q (w 0x26940e180b904ce 0xec47b893b0062 0x149c2908be70cee 0x220205cc073006a) (w 0xec47b80b914ba 0x14845f38677006a 0x22f201dc0730a4e 0xec19b88f707d6))) (q (q (w 0xd2c23f403b80e6 0x1204244846708d2 0x24ec0d585e5076a 0x1674490883309fe) (w 0xec4b78031134a 0xd4356403b80e6 0x14e24c80528173 0xb4a089c62b0045)) (q (w 0x54e0f59073038a 0x3f8c45e41ab85ee 0x76e4f588bc838b 0x1e8c66a41f985ee) (w 0x6ac44081f910ba 0x17dc31841ab8002 0x8e01185a90b4e 0x24ea0fcc9f707bd))))) (q (q (q (q (w 0x3fac43e41ab8356 0x2d8a00fc181003e 0xecc3d841f983f2 0x42f2821f0b52) (w 0xd241a384490322 0x8b404f82d08323 0x9ec03985050322 0xcdc253838d110e)) (q (w 0x3a540c0811503f2 0x229427187070576 0x22a47fe88b50ff6 0xcfc0d582f71e7a) (w 0xc5204fc1eb068a 0x41fc08ac0cf0f46 0xd1417b88c710ca 0x3e406988388323))) (q (q (w 0xabc436887900aa 0x2ec1ef89f7066e 0x3db418a818120fe 0xbdc00081910e0e) (w 0x4541684191867e 0x22a44318ffd0576 0x6ac17b809f0322 0x64622c82f6813f)) (q (w 0x2fa43248115126d 0xc5429281810e52 0x64452788e5058e 0x6ac383809f05ee) (w 0x21f20c8c09f2026 0x41341c2807304fa 0x18fc0944223866e 0x1c1c3b28fb71baa)))) (q (w 0xbdc1be81910446 0xc520c8c09f0356 0x367c267822985c2 0xbdc26983f908e2) (w 0x467 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8523808833),(1,170161290305785447400775077515894284689414),(3,3136320309993406652420),(4,100616656592982),(5,7119405576766486559378405677662274),(7,128657491853459),(8,128657491853475),(9,131954348261400),(10,262472608174124453162366738452),(11,828731058161418325),(12,1080980471687856255),(13,25390246441303525526994953),(14,170157966931537548765697625984617628778512),(15,1080956273908097049),(16,36573990994972750306099206),(17,33252775138798868644429913488665878512562512068633),(19,8892398118148678606944),(20,10872832007),(21,55531041792007),(24,2040049),(25,10201727113),(26,132507057758304),(27,21103948884453163779499441867626586118),(28,563003283963379743),(29,72845934651164423063601197),(30,22542136057861),(31,6715299458700697673769),(32,382846103521140741),(35,4169428079253632917521),(37,299612623073551259420284297261),(38,2535558722513586158553627894292486),(39,7121285486749557244056),(41,121509726691477),(42,299612623073488204627119022112),(43,66498742336049359281422377),(44,16980516908),(45,3726679196038817456173),(48,5704785945),(49,1031393039849201684),(50,609123930057148853113309552725),(51,2039852),(52,999920078052008032),(53,9224480053219892379774),(54,14295769241),(55,1085497817156272224),(57,16980516960),(58,68725584338964),(59,869295894964641929),(61,131952670613609),(62,463922444504809545),(63,11678236816),(64,819717261098713120),(65,563012082607030337),(66,89070240276505),(67,29577594657422015279583664424739872774),(68,153824911901508053462608626762461172776964),(69,12396716473473078755361),(72,999917878492004448),(75,941353489002733713),(76,135252883783863),(77,299612623073551259420485754925),(78,1085498367919358049),(79,1026890542350868543),(80,38388006895668355785924614),(82,36573806527538610280341549),(83,1121531561441165408),(85,1080956273908129837),(86,1062952328209227820),(89,132506990280785),(90,7084004641198850965529),(91,990909029164474515),(92,1085489020191244384),(99,1139543209828933734),(106,36574175462419535453593641),(107,47830903496723),(108,18777455066106893084544300493750681606),(109,8892402629995650072620),(110,1252047977422446610),(111,132504104689847),(112,9076545751630419378238),(116,9076798001594171441248),(117,7969961829223414095968),(118,589330188904037272178364760160),(119,16980336736),(120,66498779211523657947078752),(121,963870386419851410),(128,100066363891861),(129,869295344537821337),(131,10805747849),(132,16980598910),(134,968391031161602144),(135,65289927187904619238072468),(136,184),(137,6571770613040181752829716633747481),(138,7858984081568635035689),(141,5111731778812772996171573687066664),(142,130306355658796),(143,1507386),(145,116560447602753),(147,311992929976338370547667189790),(148,9335106463470297022591),(149,69825498669141),(150,47830433685512),(152,106114214813844),(154,118210252169369),(158,17614238565688953697295518918458474502),(162,9335011884027079729196),(164,1126030761277186174),(166,106115624149088),(167,53332488216599),(168,172883549261455172962130883881838143807494),(169,1135024215428137025),(175,614089892989480783238155468844),(177,97315168198681),(178,9224362949183414722711),(179,8191327264456335106151),(180,122609909063777),(181,14227611673),(182,1126030763625996414),(187,314470925970250367427659972614),(188,104465886945382),(190,14462684238689358585862),(195,4612194980716792684564),(197,4612154448318535573549),(200,1026923527901511745),(201,1085473624947957913),(202,95668317397088),(203,106113677910112),(204,132504104689817),(205,954868685393428505),(206,106113677860960),(207,106113677795424),(209,725166411626971233),(210,139104395731046),(211,1085497266528452719),(213,1135032458946773057),(214,119988322760644801400455172),(215,12886286400),(216,139098422247448),(217,311994743918519630106273644550),(219,864792294733283392),(221,463903200232415267),(224,105565532790848),(226,1135024215428374652),(231,116558434132033),(232,135254628515995),(233,311995046149965557355403124777),(234,959367337286590613),(235,135254897287346),(237,138552760541308),(238,100616656707686),(239,824256600089059372),(240,100616522457190),(241,100617059360870),(242,819750800968704162),(243,783718705347706983),(244,819750800901554279),(246,34156213174255427399245861),(250,1085497817156264032),(251,1349347547130015785323133463859855702976831494),(252,9224331408041560252460),(253,76473228893603737730572332),(256,1076457079710228616),(257,100616656592968),(258,76171477247686484190658645),(260,563009332753834004),(261,34636696854536),(262,4612154448318334083113),(263,11145076283904078092395981117620753546623336972294),(264,96218744381484),(265,102816082649132),(266,102815814148140),(267,9224444023324233981996),(268,9224430485583491645484),(270,1581209),(271,481942341511651364),(272,1053944579064422445),(273,1139446444013756456),(274,76473413518691355457224749),(275,1107991623957405862),(276,837753102097981480),(277,4464575992128761897005),(280,53332421509152),(281,626466576730632096602820976680),(284,20771479596515615055783863879001645062),(285,869288197913411628),(286,71335072925421716334993452),(287,1062946280492335148),(288,129753781731372),(289,129754184384556),(290,1076465325107781728),(292,508966138500743215),(293,22541666254865),(297,783719254499467401),(298,9224480039473379688617),(299,596758434229875671898508238944),(301,1416263396513094104053278307507774748199469062),(302,129755191189548),(304,1126030763155767392),(315,3837125451857222901777),(324,153825576535775970380410001822637191462918),(325,18611342099258987767647473687058432016),(326,481940690969255986),(327,172882219850897889735917340519628510797830),(328,9334921798841734996012),(329,132503030710316),(330,100616656568422),(331,132503030800542),(332,72846193103767327667298384),(333,106114751733804),(334,131948912050234),(335,132503030800428),(336,106114751537196),(337,16107044949),(338,1085498365838499884),(339,869295894494970001),(341,106115624149036),(343,292766964148150304),(344,990910671720423457),(347,1117009816449097848),(354,1108016364579504230),(356,132504104657049),(363,563012082606768187),(365,36573806527532013210411049),(369,137451705688218),(374,136901614043176),(375,864792295471521856),(377,20937633113324120518495975431647395846),(378,12282306662),(379,125358553686081),(384,117112149860396),(386,132506520821965),(387,16711491696),(388,4612154448320146022441),(389,136900540309600),(392,12953387048),(393,75566940523918666772398258),(394,83571407069208),(395,92367097765989),(396,72846562344922716127887404),(398,4169419070954866581540),(399,954869234747514964),(402,1085468126852464684),(404,9334894729958393454633),(405,454911396825079841),(408,9335119974268373172288),(422,69822948040727),(423,19345137664821423367127046),(424,55615052323304918047432777),(425,529870376669163829950157144080),(427,106115691405456),(428,6174711827),(429,106115691405438),(430,16980599013),(431,828731058161459285),(432,106115691372670),(433,106115691307134),(434,106115691176062),(435,508967237810757673),(437,105015911309438),(438,105015911243902),(440,105015642808446),(441,105015642677374),(442,4362559519),(443,7084410014099555205247),(444,170158465473180467546736421825231422799876),(445,7047494005754975993983),(447,1134990673343651864),(448,9334876743599846637592),(449,2398346977998631411744),(453,37783101295528469560926214),(457,4464472393944773500953),(463,10872832067),(466,9076761955202013356184),(467,30529029805961730265759748),(468,13221773458),(469,106115624075417),(470,14161297554),(472,17614238560735380040744109782501294086),(475,995395580791103520),(479,11953868503918762827780),(480,6567261589164813189145),(481,11953940565911115702276),(483,131403519107230),(484,15053106174029839482925),(487,869295894494969900),(489,179227241136199),(490,1753287),(491,1630311),(492,172883715394664809134922252139825038114846),(493,132507057823788),(495,117108861214785),(496,970576426671518795110937862179),(501,132504104656992),(502,8892330561406831796320),(504,132504104607788),(505,4464575990481239482406),(506,4990022472863264961743147561582738),(507,13758644370),(509,1130534362044940390),(510,4464621033075656900646),(511,572024229395660831),(512,14698168466),(513,15771910290),(515,132506520682540),(516,8892321554207039815776),(518,2535524052635556007099489067450374),(520,1085493418237698092),(521,32039670535600664717017113),(522,490949539156008968),(523,16711688318),(524,68726255427661),(525,57181517660167),(529,132507124736176),(530,21762362033678585266511876),(531,75566940469854577502781607),(532,1067471873238515917),(533,15302434957),(535,8389353531),(536,1085497264380715104),(537,62128917282833),(538,38083487868848175575072774),(539,31133492715769044853112836),(540,1783450743219552262),(541,1783483732595408962),(542,4169401045560368406553),(543,12550856857),(544,1751925545827958790),(545,1085496715362746412),(548,1765436344710070278),(551,7859155241446165454892),(552,20771236180361458430016390423505928198),(553,314470925933356875981236019206),(554,12396644407632368042000),(555,12396716465226405969936),(557,132505178579040),(559,132505178087520),(560,114912656490593),(565,1135023667216056444),(566,2535551292152824576236997109293062),(570,963887429118500950),(571,76473782489601626668154976),(572,137455464046739),(578,8412224259351540105248),(581,309521583996649845228229173254),(582,563012082607071297),(583,1126030761478045798),(584,1031441426817392684),(585,36574175502954680610725929),(586,17946687563788653775548177312645267462),(593,136903762026592),(595,62126769414169),(597,1841997538375368710),(599,563005484933062701),(600,1130528864486801508),(601,1085473625619234912),(603,999917878962077846),(606,117110941868185),(608,119311441764448),(609,16711360638),(610,5071147160726861759037939098255456),(611,32039855012065095822385156),(612,119311441272928),(613,1062955627280990252),(614,1085493418036428896),(615,119311307055200),(616,2535571098588289134630544395599878),(617,139103053717600),(618,562985690569449504),(619,4612231009513811320873),(620,1117012018962038881),(621,1126015367845920894),(624,4685981958661636169763),(626,1126017017113288806),(627,136903492878432),(628,2535563672762512243093092331405332),(633,1769972933713297474),(634,34636696854548),(635,117110337642592),(636,563007134804320297),(637,2150158272886626212480041504374800),(640,122609975935072),(641,122610379333728),(642,69825498669088),(649,139103053652064),(652,4464621033075992010793),(656,121510733455456),(657,139103053766752),(659,121510330736736),(660,1080980471687749759),(661,122610244370528),(663,1053962173263904920),(664,995415378645057633),(665,53332153114649),(667,508965588677648429),(669,596758433676464350735444525152),(671,4612194985665400012845),(673,100066832621577),(676,7084112736386806186009),(677,132503365976160),(678,16980345016),(679,828731057423163460),(680,12913288357382577635351),(681,70729281728430707427049516),(682,122606217838688),(683,1338799980857118997800977933844484),(684,122610379268192),(685,122610378874976),(686,122609573568608),(687,122610245099646),(688,122609976205438),(689,1004422578033639521),(690,141574247968162236527217378487081768108036),(691,8892199942721368752172),(692,136903493353625),(693,963886878691082305),(699,8892393615650173878368),(700,121504558719041),(701,544758604907405215795451076616),(702,999920078052524128),(703,999920078052130912),(704,999920077515260000),(705,508963387439702057),(706,16175112236),(707,1026937276159164516),(708,120960776315042),(709,18611342116594985533689393480256978960),(710,9335169522662313492576),(712,132499473432648),(713,1139531116543664230),(714,8191322759758202986592),(715,128657491853511),(716,1745043),(717,9224480051020600803506),(719,973055026870090689722576289828),(720,139104127590444),(730,38083487868844327284375558),(735,277331515939669833294700625964),(736,135255903748198),(739,135253219131494),(740,1108016363505762406),(741,1085497816954896428),(743,262470491963644309505084358662),(744,68725986992187),(750,4058747620859629346857),(752,125902470783036),(757,4464621025926817808392),(759,1080947480499396632),(762,38085775508343431981654062),(765,132506923090022),(766,990910129816895584),(767,1135012671696379949),(768,8412688192240398573716),(772,131957435752551),(773,1053962173263577153),(782,8389361723),(786,4169459613797343404077),(791,16980517099),(793,37783101124391132689842182),(796,132507057872940),(798,8744788135109963817004),(799,139104127639596),(802,129207985799212),(805,132507057627180),(807,139104127393836),(808,130307497500716),(809,8855504637150434525229),(810,1135039063399366701),(812,9298240007368015970349),(814,1139516265283977260),(819,153825742628452979832212521878988984991748),(820,116561118937240),(822,572025879736918081),(823,968391027940376672),(824,1058448728715903020),(826,4169428086951019880493),(828,132507192090750),(829,16644579448),(830,132507191197798),(831,9150125548046733992021),(832,132507191599230),(833,131407411134566),(834,131403384602726),(835,75566940604991156847100007),(836,1080995317913337983),(837,1076488965479981159),(839,311992325771710000214114377734),(840,10268639276),(847,74962108472023056804348000),(849,614076292352563599938202968089),(857,8006846278831738691649),(859,486445941139071012),(860,986405426651365472),(861,17593863946259),(867,990910129817288800),(869,106115288473640),(870,16712130662),(871,941360630995689480),(872,68727060733997),(873,16576921702),(874,16577650814),(875,16577388670),(877,16577388646),(879,4990069520628943759026617751773220),(881,139104999874656),(882,1139548158436311084),(884,7711283998502376775705),(885,9335178529861367300136),(891,69826572542014),(892,1062952328209129516),(893,5497548608867060228121),(894,527420491890330075240539365420),(895,436883802565107737),(896,116556286296108),(900,16846250110),(901,16846119038),(902,16845856894),(904,1736788),(906,32039744327097051387052036),(912,106115691053182),(918,72846598742968721222590537),(919,100615514816536),(920,131951663906880),(921,3837377681477190623237),(924,69827377872958),(925,1067482318732836966),(927,1126017018187104358),(929,135804652871806),(930,131406606360702),(931,1126035162746568830),(932,1126035162746306686),(933,1126035161672564862),(934,130856783429758),(935,9224457524769951891552),(936,8892402629445894258732),(937,9777071615334374490116),(938,15302074468),(939,14499438098204019703812),(940,671091876325662793),(941,14647012050793696116740),(942,572025879736918101),(943,299612018278591051579737350150),(944,15089733908562725355524),(945,20771479569276702250084003486514790406),(946,1139548158974074924),(947,83570937692184),(948,3252489),(950,756686109782056985),(951,3219725),(952,105563317854232),(953,262473817026188621641226010630),(954,1139545957937119256),(955,314473947251642101741538902022),(956,21103969166864883309640132546888278022),(957,1769946542816641042),(958,309507981847180723676328042502),(960,3252503),(962,8412553035867897692205),(963,3219739),(964,75566940523866979389898784),(967,139104060350560),(968,9335178533709322321944),(969,9335160489622052815001),(970,106114751643692),(971,9335178518312065007640),(972,139104730939416),(973,97860830167064),(974,1139536612691804224),(975,68725315903513),(976,50583642480660),(977,671076481015029785),(978,6198646493503956721704),(979,1126035160867315858),(981,277327586008279246283613536262),(982,3252549),(984,2576128490155725788161253572739078),(985,1472735358306844738),(986,619044375591201459451106492519),(987,8053981256),(988,2576168110887181895000464695066690),(989,139102448910432),(990,837761898057048104),(991,262470491963644302907209203716),(992,170161290082639321332046295835908593729540),(993,959372833702871064),(996,139105066483736),(997,4464607518428148457545),(999,117111747002517),(1000,1139532766214004890),(1001,76473302878702678085271593),(1002,1067409743314001961),(1003,609123930057148783290159931400),(1004,10872832072),(1007,38387564223371075929284681),(1008,1085473625417711660),(1010,1085473623336812588),(1011,3837386685926860963862),(1012,277330608654923735874344075280),(1013,92369849565224),(1014,9335133493865295290480),(1015,125355198398564),(1017,136902150651962),(1019,9297992271449855631400),(1022,1067470223769706658),(1024,92367097765991),(1026,563003285439995949),(1027,563005484933161020),(1028,69827377668155),(1030,6752269531131325251685),(1032,105563989098560),(1033,12215140498),(1034,9335169522662314254456),(1036,1135013219842334844),(1037,1139548160853229750),(1038,89070643593240),(1039,1121514517064302688),(1040,170161456459292349969437142606721501855788),(1042,138549337931900),(1046,136901479964774),(1048,1004424227301081185),(1051,16711024680),(1052,855784545454309478),(1054,9076870060287720210528),(1062,120960776315028),(1065,864775246866546728),(1067,68727060521005),(1071,92367030714408),(1077,1053962173263904832),(1079,76171182099814293139365928),(1080,132504104607902),(1083,1053963823135244384),(1085,4169432559761368489989),(1086,16107044904),(1089,1080969466973888553),(1090,9335106465120234766422),(1091,16107511920),(1093,563012080190693401),(1094,4464440851153048338457),(1095,563006585048506409),(1096,5354855751008359005403812940939280),(1097,1130528865292820628),(1098,1139548160517644384),(1099,524932520450287525038859493436),(1100,64079820709081188481671212),(1101,563009882509910036),(1102,36573732614434585961635865),(1103,8892402629996657221728),(1107,990909026882715794),(1109,1139541012483850284),(1110,1783494180170465346),(1113,11342651539),(1115,117108324352147),(1119,963886881375977558),(1122,102265454215226),(1124,68726725247041),(1125,16980418604),(1128,968378385838825619),(1130,68726725288027),(1132,12483231802),(1134,1085497817693896824),(1136,1053962173800874068),(1138,14295523481),(1139,9076883552391952138342),(1140,139104395894904),(1142,136901546942560),(1144,68725181480980),(1148,116561118691400),(1150,990909029164671124),(1151,50583374045209),(1152,2535603294399887730677860480106521),(1153,1139548160853319900),(1155,16711622720),(1156,9335178536459846762674),(1157,68726725288001),(1158,68725181358105),(1159,58032608792107149542555684),(1161,16107864176),(1163,137453047832678),(1165,8744783632614144270549),(1167,5071211539955986386602288292544615),(1169,864759305693036608),(1171,267426484283608800524065120276),(1172,3394471157977940434963),(1173,1085473073514086485),(1176,132506520862933),(1185,120960776315033),(1186,53332622680085),(1187,468430992672546863),(1190,117108861214744),(1191,4169450606599229218833),(1193,277332120513260106701752254508),(1195,2150158272886884602024854072377348),(1198,117110941827225),(1199,131951664201840),(1200,4464603017027879886921),(1201,1058450378587562028),(1204,16711688294),(1205,131403116462125),(1209,563009333223718971),(1216,4612231010613926928420),(1219,139102516133984),(1220,137455464013971),(1221,34155954888303855178219593),(1222,842266049990410284),(1228,108863933407334),(1230,470473738999737561901295648812),(1237,2039977),(1238,4612154448317998538793),(1239,72844569857852184036704358),(1240,14228332628),(1241,53332421566496),(1242,62128917159968),(1243,11342651464),(1244,9261296970277639069883),(1245,508960090381361169),(1248,68726725025851),(1249,277330608654923735874344075313),(1250,12349489173),(1251,1876077),(1252,869295894964674705),(1254,3984951630217771032612),(1255,864796144299327633),(1256,16980517093),(1257,1085473625820364844),(1258,1031443625975152818),(1259,463926292795432998),(1260,1085497264917782673),(1262,486445391383207977),(1263,16711491710),(1264,1139541012483694636),(1265,53330676531259),(1266,1085496714625048620),(1267,828759099802132625),(1269,14295687321),(1270,116558433681473),(1272,8412580081103282741285),(1273,125908377247788),(1274,16712122561),(1275,1126004372997955628),(1276,68725987065888),(1277,14295572633),(1279,106114550341728),(1281,84023739051482589411090455),(1283,14295916706),(1284,1085497816954929196),(1287,1126035161471426738),(1288,508942496047669280),(1289,15772459052),(1290,12349284424),(1291,4612231016111485255740),(1292,35738154827801),(1294,35738154770449),(1296,609133602644441523650286543000),(1297,14295646361),(1298,9335169524311379607596),(1300,139103993241696),(1301,17614238548354468232217242232575541252),(1302,53332622876737),(1303,136903627808937),(1304,14161477780),(1305,14295695507),(1306,9335178537557612757036),(1307,136905708183705),(1308,828762947690086502),(1310,1058443780108345388),(1311,990906277969002591),(1312,619044375591201458900343898215),(1313,139104998916180),(1314,454916894383251476),(1315,16980467941),(1316,1507491),(1318,4169450606599229251601),(1319,1335444),(1321,1071974371340607590),(1323,16711876791),(1329,1085498367919071276),(1330,1532088),(1332,16980467756),(1334,12953264275),(1335,12349284499),(1336,53332018757652),(1338,76166901937214207715287081),(1340,1080994217999425581),(1343,89070643593281),(1344,1126035161068486818),(1345,1108016361559580774),(1346,75565759788164616591442071),(1347,7010591510957722460310),(1350,544992186539212836),(1354,68725651243067),(1356,1130524467246309524),(1357,9297717512835426492441),(1358,16711491686),(1359,1108018015256494182),(1360,17593863921672),(1365,68725986828313),(1367,4990005140191114753832524116992032),(1370,14295720083),(1377,8854761450292044595241),(1379,973051398690409051113929097220),(1381,69827377856572),(1383,4169450606599229415441),(1384,4612140935870721400873),(1385,544994935452770340),(1390,1139531116543770772),(1391,563017031214735420),(1393,106114684625056),(1398,7932928714643804045465),(1402,554002134774620196),(1405,328785314464317460),(1409,9076653869361651851427),(1411,328785314934104084),(1413,436889298781020180),(1415,454914145604149268),(1416,454911396825079828),(1417,3837377677627759034388),(1418,454916894383218708),(1421,4169450604949156732964),(1425,3726571092053158297625),(1426,15369535597),(1427,118761551495316),(1428,35738289135641),(1429,508960090381426720),(1430,968375087236694163),(1432,3726625148992582090772),(1435,436895897998401561),(1436,1080981019430133872),(1437,12953469097),(1439,50583374045204),(1442,53330676514864),(1445,9224480039473044013205),(1448,4685981958111746515017),(1449,62128917061677),(1451,454910297112125460),(1452,106114550341785),(1453,1728660),(1457,1532052),(1458,12953395348),(1459,68727664812092),(1460,8389402683),(1464,1126018118638256230),(1466,69827377741886),(1471,69827377725500),(1472,4169419077551936348201),(1479,71335072429967475556556808),(1480,50583374045252),(1488,69827377856604),(1492,8191327264457341984921),(1501,563017030879158357),(1502,9150125554644139286593),(1504,468418894219214865),(1505,1139541012482949164),(1509,563000536660934676),(1511,572019281996062758),(1512,9150148076491640676377),(1513,4685981958111478079561),(1514,1876180),(1515,4169450606598088564781),(1517,563012082607030332),(1519,9224425999028509573298),(1520,1117021365079736440),(1521,7083986620201862242329),(1522,1139543211641208872),(1523,1135035763589218428),(1524,508942496181854240),(1526,1139527816195817516),(1528,1135024216435081340),(1537,7010587004609315938406),(1540,138549807513658),(1541,1507349),(1542,9335119974268372779052),(1547,50583239335955),(1552,436871705521192977),(1553,2576128492272046993798200480104454),(1554,1139547059931512876),(1557,68727060832301),(1559,572024230469492798),(1565,131949516365865),(1566,572019281995767867),(1567,53332018872345),(1568,16711614590),(1569,16711680064),(1570,4169459613798484222000),(1571,16711630906),(1572,128657491853494),(1573,18611139252880031170941630281695674372),(1577,1108016363505238055),(1581,1677885447),(1582,16712130686),(1583,1080992568060772464),(1584,16710697024),(1586,69823350923289),(1587,53330676416557),(1588,1080969475564830879),(1589,68723839320089),(1591,4685981960310971211824),(1593,53332421550100),(1594,83015275585556),(1596,508963389520060457),(1597,572024230469492830),(1598,508965588745117766),(1599,7121262964351293382802),(1600,1053962173263708200),(1604,16711483432),(1605,11275272232),(1606,328780366661976081),(1607,5704802324),(1608,1581239),(1609,138551418626172),(1611,69826572148783),(1612,69825498406943),(1613,138546988474418),(1615,60480119693379),(1617,4464620998986635198472),(1618,427859558866821140),(1620,571989590349651988),(1622,4686036000755170156603),(1623,292766965087723561),(1624,292766965087592473),(1625,797228950245154852),(1627,2576145827663652890332513010057222),(1631,756671265435557895),(1632,508942496047669273),(1635,1126035160867201187),(1636,46734680629268),(1639,1116998271979683988),(1640,68726658211932),(1641,864783497633628281),(1644,12953510036),(1645,2147688455),(1646,119989060580864306060607496),(1655,128657491853384),(1659,3800358068347996520473),(1660,486445941138989091),(1662,609123930094064865855935275090),(1664,136903493427353),(1665,1126015367845797990),(1667,508942495980527641),(1668,76169189383025538523013145),(1669,382823562593116179),(1670,12885884992),(1672,88859885123836129285840904),(1673,4686036006802416951337),(1674,468400752277348360),(1675,7083837977222755590164),(1676,8449171795641484419092),(1678,6174711875),(1680,1491092),(1682,563017031214604365),(1683,8389304379),(1685,3837251568591855493145),(1686,4612172464368527310884),(1687,292766963879583761),(1691,864746659497156672),(1695,3837377677625946963973),(1696,1466426),(1697,571992890830872617),(1698,508942496047636505),(1701,572025878663045180),(1702,8389492795),(1705,14295695542),(1706,179),(1708,328785314866995220),(1710,277332120402588647808542720049),(1711,36574027762346912140042265),(1713,508942496047636512),(1714,481942341511651369),(1721,4612235519711112863829),(1722,563003285440045115),(1723,35737148137497),(1727,3984965149814021595204),(1730,4612154448320548675625),(1734,4612194980717128228937),(1736,14295720089),(1738,129205166981283),(1743,8412706208291128754380),(1753,138550948839547),(1755,508960089911664705),(1760,1139540462795399294),(1762,959368986084155450),(1764,486445391383535689),(1768,572010485164728400),(1770,16980336853),(1773,16980590701),(1780,990910679707459780),(1790,68726725304412),(1791,3837386685927331012616),(1792,4169428079254102941704),(1798,4612172464368527310916),(1801,508942496182009897),(1802,436884902009708561),(1803,136903627645081),(1805,8389353532),(1806,68725987041340),(1807,12953395221),(1808,119988322720105807885680644),(1820,572025879736623149),(1822,68726657876013),(1830,14228693133),(1834,119687235224564391571881990),(1836,207996898847158477818741964804),(1838,53331683155989),(1843,3984965149813551693844),(1844,68726658211900),(1845,563009333223923732),(1847,1531925),(1850,69827377766460),(1856,572025879736918108),(1857,508966138433806372),(1860,10404391531424638001170),(1866,139100973129882),(1868,572025879736934462),(1872,68725986951193),(1873,12886114368),(1877,563012082338439193),(1878,563017030879060028),(1882,828762948092846232),(1884,125902605230140),(1886,436899746289295377),(1890,454916894383218713),(1899,16175161573),(1907,74356059205296692592320662),(1911,563005485268705340),(1914,139105000104171),(1916,121504558719084),(1920,120960574849172),(1921,106115288711288),(1924,4464598510128509558804),(1930,3837377677625947004933),(1931,1139539363417989302),(1932,12550865044),(1933,16980590797),(1937,1053968221517553861),(1938,4169459613798752591917),(1940,9298276037813899034733),(1944,12953395363),(1945,12282175636),(1946,69827377856557),(1947,68726725287996),(1948,105007723020336),(1950,1499305),(1951,4612140932572992053308),(1953,1053962173263798330),(1954,16980345019),(1955,4612140935321771122748),(1956,12953542825),(1957,12550856873),(1965,68726724976685),(1969,130300651741249),(1972,125352446664809),(1974,1499289),(1975,69827377766445),(1976,172882219891447854267765631997889447329798),(1977,3726467505962992566307),(1978,139104060407995),(1980,131956697145449),(1997,1053967671761666148),(1999,105007723020320),(2010,69827377766465),(2011,16980476091),(2012,136350784495736),(2015,828762948562657443),(2016,277327888645634573858154684436),(2020,572010483352567839),(2022,864780199165861952),(2023,864791744641966144),(2027,53330676391977),(2030,3837386685926861209608),(2031,7896044184760928911382),(2037,35737148137504),(2044,12215025722),(2046,837769594772398143),(2047,3837377684775725506565),(2049,1053962173263659080),(2051,76473450488741795449864232),(2053,3837377678728411848740),(2056,9261296970277437530260),(2057,35738289020969),(2060,4169419070954866581545),(2061,7859177750649753051200),(2077,12886155328),(2078,68725986828350),(2086,53330676531245),(2090,105564458917952),(2092,137451705688234),(2094,4169419077551936512045),(2095,1135008272040009852),(2096,8412706208291262996684),(2097,136903493230745),(2105,138550881255464),(2106,15052975561944064507934),(2111,1499284),(2117,12282306708),(2118,136351723749416),(2119,16643981352),(2121,59380608049219),(2124,490945691871977504),(2130,101161244467268)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2478501 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x996381863f1129 0x1d943628a230451 0xdf411982650252 0x278c5f6412985ee) (w 0x4a611182f70252 0x278c19680731585 0x2fa446b4229918e 0x133c18a818118ca)) (q (w 0x8ce03984d3093a 0x2282163c1eb0ed9 0x278c16387711e66 0x8a408a8b5b0466) (w 0xbdc1be81910252 0x131a04fc09f0356 0x130448d41298816 0x6ae5248bf08323))) (q (q (w 0x2062109c2130641 0x1d22114c2f11492 0xab41cd42338cfa 0x170413083d4858f) (w 0x16b432c86830e12 0x1242f542e18da6 0xafc15e8a7e862b 0x14043a5432781ea)) (q (w 0xd601a8654865f 0x7e202dc44700b5 0x44c54641f98e1a 0x3ccc45e411395a6) (w 0x1c841fd82328667 0x15b21a5c6d30cfa 0xffc12d43698306 0xdbe79988b484b7)))) (q (q (q (w 0x21541c2c32705a1 0x136c186436f86de 0x4241be81eb0713 0xf2e79e88b4871f) (w 0x29240a2838f10f2 0x19c06783df057a 0xe3e1b78993013e 0x1fbc52482eb1169)) (q (w 0xdbc1c785870196 0xdb410940cb86fa 0x1d542c342138e1a 0x27ac1b7c37d06db) (w 0x4bc5838932871f 0x35c3ad82b30636 0x173c38c803d0bf2 0xd0c28f850b0872))) (q (q (w 0x2ca438d826f0502 0x21e448888231432 0x32c37a81810676 0x17f427f861c825f) (w 0xc6c3d189328637 0xdbc097897510f2 0xe3c42a80cb1556 0x1bb437784da825f)) (q (w 0x1be41ef907e8637 0x99c18d87190c1a 0x32c19d82b91432 0x234c180838f10aa) (w 0xf2c45a836f025e 0x4be1b882dc8197 0xc6e0c48feb0195 0x14b431b86790139))))) (q (q (q (q (w 0x274242898e813b 0x3e6c04f818909fe 0x2764c985250a5a 0x33c5b48f1911a5) (w 0xc6c43c809d05fe 0x3bd4253898e813b 0x424292852d1f36 0x21545558993013e)) (q (w 0x1d1a04ec0cb013a 0x1b5c45a431b913e 0xd44c786790636 0x14847cd84d30196) (w 0xd604e85270962 0x208c01a8f690715 0x134c4c980cb1222 0x33c3004035813a))) (q (q (w 0x264c5bf80348637 0xcdc27f809d09a6 0x27ac45a40358196 0xdbe50c8854813b) (w 0xcdc43c8275013a 0xd24206438f8196 0x2dfc28f850b18d6 0xcdc48888231432)) (q (w 0x12721e5c09f0196 0x33c17f8a310d66 0xd41c783cb10aa 0x31d425c43cb813e) (w 0xf4636a846f0302 0x2aac4c981090d91 0x2ec1e884c107c7 0x11bc04e8855064e)))) (q (q (q (w 0x1e221e8c3cb0daa 0x17f455589930212 0xd4065833707a2 0x1b5404e88550302) (w 0xf8c28040358796 0xf2c23786d5006a 0xd604e8855064e 0xf461d283df2115)) (q (w 0x1b5c1d28a330fdd 0xe3c04e83cb05d2 0xdf41b688b5006a 0x1c446db8932806b) (w 0x263c18188ed0ad2 0xdbc01a89910062 0xc44c7827d066e 0xd606580351322))) (q (q (w 0x31743a385030dcd 0x3c6c53c8530813b 0xa9a065c7270e4a 0x1b5c04c42a7833e) (w 0x117c1a5409986c2 0xdb633e86ab0846 0x22d401a8c9111dd 0x174c332853e806b)) (q (w 0x84e15d821286df 0xc843a586090da5 0x1aa2190c70d0e9a 0x27220fac58103ea) (w 0xd6c3a5438f90e2 0xf8e1ad87488797 0x1e520b4c169123d 0xd943ca43ef8aaa)))))) (q (q (q (q (q (w 0x258a1fcc39d072e 0x103c3f4440d86d6 0x387438d85710de2 0x62428b8f371c2a) (w 0xc0e18188ec881f 0x1ad42348fff06f1 0x107679988a286f3 0x22a20a4c70d0291)) (q (w 0xed40c544219e66 0x124a22cc86d0317 0x24413084450cbe 0x1b7c5f340918a02) (w 0x1024280852b07aa 0x117636980730afe 0x13241ea8c5303e5 0xec369867d08ba))) (q (q (w 0x70c2f3893b05b6 0x34dc5c8403b80e6 0x116c00842db91d6 0x98451e85810e16) (w 0x19f452981e10a02 0x11960d8885c88bb 0xc401a86a31271 0x261c44044678ece)) (q (w 0x15fc122874a88f7 0x916084850104c2 0x2ea47e683d703c1 0xae41758aed021e) (w 0xb6c28084c91146 0x43e388851d006a 0x107216dc3351181 0x43e087841d819e)))) (q (q (q (w 0x200c236c46d11c5 0x27da23fc51d11be 0xc34408848186d6 0x1c3416882cb019a) (w 0x3546a688c10576 0x210c23f87111886 0x43c479861b1a1a 0x15643a84485806a)) (q (w 0x228a243c6790aaa 0x1c2433c848702da 0x121e29385210a5e 0x36c249c64b0a5d) (w 0x172416a87488963 0x118c03e82cf0cfa 0x1b5c15c8a99093a 0x367c231807c85ab))) (q (q (w 0x20440b8840908ba 0xb5405d80cd160e 0x3f216ac8e30572 0x5c41c9845d8952) (w 0x14e42be857f088a 0x238c0248d0d05aa 0x15dc31c849285ab 0x124e2aa852b0526)) (q (w 0x1c2c38483730961 0x14ba24ec16d0e9a 0x1274385870908b6 0xb54249872d02da) (w 0x228c24388e307aa 0x1c4424288eb1a1a 0xd4087884308fe 0x1d44152852e82db))))) (q (q (q (q (w 0x179c184816c85ab 0x982243c0351a1a 0x682258c7090cf2 0x14840b2857f00d2) (w 0xfb4258852f0e16 0x1404337846f0982 0x16a467c877282cb 0x70c3148d65025a)) (q (w 0x200c471816d0092 0x59447584870a16 0x210c23f8711090a 0xd468685e7021e) (w 0x187c0e1890e821f 0x290c03988f30cba 0xd408788f70212 0x147430d8016821f))) (q (q (w 0x20e28e8082802f 0xdac0a487b50cf9 0x231c45482eb0dae 0x3cfc38d86ed0dea) (w 0x20c489833b0a3a 0x20e01a8711021e 0x1cc4cf90191271 0xd43888691134a)) (q (w 0x2e420b6c0830606 0xfb61da8b11027e 0xfb44be8329119d 0x11fe2918bc287db) (w 0x24ec4638f451f6e 0x22c21f6c32d07da 0x11fc393432b8656 0x11fe49d81090e4a)))) (q (q (q (w 0xfb46b18f6d0655 0x25f2195c03508fe 0x4cc3a48b3f0212 0x358c11b833f0272) (w 0x2b4c32f86d32026 0x70c19b861f1e4a 0xa0c01a85e70656 0x84c0ca80908273)) (q (w 0x24626488db0e1a 0x148c31f8f431211 0x1b9412287250e8e 0xcdc19680910212) (w 0x24626485010daa 0x384c19f81351179 0x42479c874a832b 0x1b542808091032a))) (q (q (w 0x24601a82830272 0x24ec58880bb0665 0xc6209cc03512fa 0x12e450480ed01ca) (w 0x1b5413086c30e16 0x39625884c90a02 0x140433e81671179 0x41416640ed8992)) (q (w 0xec25c80e70202 0x39436286c304ea 0x140426480ed04c2 0x1eec48981390daa) (w 0xd4041816d0122 0x225a01dc711021e 0xd4232833b0a3a 0x43c38880610076))))))) (q (q (q (q (q (q (w 0x20e28f88068077 0x24646187ff0b9d 0x22841ba8caf0b9d 0x287470d8e691b22) (w 0x22943fd833b0106 0xec087803513d6 0x3944c381da81cb 0xaec37e40e58076)) (q (w 0x3b6445885a81cf 0x178c076820d00cd 0x1c3418086c881db 0x224a082c6d70203) (w 0x3943a4874d0926 0x1a7c03f41398076 0x4e41b983710526 0x57c33e8a5307be))) (q (q (w 0x19c4cf81650dae 0x4e6072803b021e 0x15542e583190c15 0x1d243a6870b0e12) (w 0x59e2ee893882bf 0x117c16a852b0939 0x5b61b8837300fe 0x59a0afc6d702be)) (q (w 0x4e42c7815f0cbe 0x22ec4cf816512f6 0x39401d803500ce 0x128c52b4139821e) (w 0x4e20afc99f1172 0x394076815f08ce 0x3b601d810f006a 0x4e638587090c15)))) (q (q (q (w 0x21020afcc5d014d 0xcec50c416785ae 0x27dc05b881c832b 0xebc27f80d505c6) (w 0x285c38f870d06d6 0x186c01f888b02ce 0xfe01a833b08fa 0x229445083430b9d)) (q (w 0x31ac1c6826f0ff6 0x386c734883f0302 0x2de19d8083143a 0xcec05b89ad01cd) (w 0x386c22840b78bce 0x210450e8375195e 0x21143f881050106 0x59e15c80350676))) (q (q (w 0x40636b82b90201 0xd0c30a8e1b0b9d 0xcec04183870e32 0x9bc14082458dea) (w 0x20ac08088d7032a 0x6560c080351232 0x149c20482a50341 0x1d3409c85550926)) (q (w 0x39401d810f0e92 0x173c0f7820a859b 0x163c20d8c9f0b76 0x39a4166865f0cfa) (w 0x20c1c3833f1c36 0xe34140826f0dae 0x2dc0b38181032a 0xcec07685e7007e))))) (q (q (q (q (w 0x43c01d80e5006a 0x2de0b682cc807f 0x3b42f3820d007d 0x1bf201fc10f006a) (w 0x604193803b1fd6 0x43c072803f08ca 0x59e4c389a481db 0x60401d8feb00ce)) (q (w 0x43c072803f08ca 0x6566bb846482db 0x7be4c381011a11 0x7bc4d086d7016d) (w 0x3944c3846501da 0x2de01f803b021e 0x25f405b872d08fd 0x261c0f789a102ca))) (q (q (w 0xfc232810f0076 0x3b401a816d01ca 0x43c072803f032a 0xfe31f8c808077) (w 0x3cfc43640b78a46 0x39628e833b006a 0x1c44076c9eb10c5 0x39601d886701ca)) (q (w 0x1c9437280b70e4d 0xec07288810212 0x40416b8864816f 0x91c1a1808681cb) (w 0x4144328a191652 0x60401a87f501ca 0x20ec193819b0dfa 0xec433833b016e)))) (q (q (q (w 0x2dc41d819b08f6 0xc5c22c40878076 0x219c3888c8910fe 0x2de01a80870076) (w 0xc5c3fa88690715 0x1bb419f848e81cb 0x1c641c3804b0e5a 0x6041c688750236)) (q (w 0x21f4076883b02ca 0x322443f831701ca 0x1c4c01d8867066e 0x11f401a80870c52) (w 0x1e94433404b816e 0x6b411b40b78e22 0x61422a82350f8e 0x30406481330776))) (q (q (w 0x2e44508875f17ae 0x180c1308875167e 0x3c6c393865309fe 0x1c4405b83170e4a) (w 0x42419b87f510d2 0x21f430f88670156 0xec025888100e6 0x4243718087006a)) (q (w 0xee01d804b1102 0x214a025c67d14c5 0x21e28e83b51722 0x21c42180c50911) (w 0x238c28e81eb076a 0xed48524087806a 0x2de0ec812e8157 0x1b5c1d280cd1021)))))) (q (q (q (q (q (w 0x6bc01d40c1a116 0x40632e88f681cb 0xea05bc6d7016d 0x302c5e5410f9e7a) (w 0x22f419d851d05fe 0x20b208dc7111eda 0x1d9c30d89ed1b92 0x18423281eb211a)) (q (w 0x14e44068064825f 0xb040a4874b0cbe 0x2704420870d06d6 0x1b5c03085df0c36) (w 0xc9434789ec80cb 0x4bc03288871132 0x11943f8856b0246 0x19638880610236))) (q (q (w 0xcec28e8f3f1151 0x19425280090e22 0x129400488bc8237 0x394032811b025f) (w 0x2aa032c0350076 0x48c17489ed0a3a 0xec01a806508ca 0x196072871100c2)) (q (w 0xc0c4bd851d0cfd 0x19f4355411b806a 0x46c18189a48247 0x4ce2f2818a8237) (w 0x4cc10141499152 0x39401d80350292 0x187c1a841498236 0x221c39685c082db)))) (q (q (q (w 0xf5404d86d302da 0xbfc49d897d076a 0x39401d811b0292 0xc2c7dc409b806a) (w 0x24454411b8076 0x4cc01d809b094a 0x46c097803501ca 0x194388803b0136)) (q (w 0x2a746e489ec8013 0x184232862910b6 0x26c09989ec8137 0xd4032800908ca) (w 0x39438880610076 0x19617f81108013 0x1c4400480610362 0xc6a004c03b01ca))) (q (q (w 0x2401d809b899e 0x4be033908e8237 0x4ce62e82ed014d 0x19f454f84230b35) (w 0x4ca0a4c74f0da6 0xec0f5908f0616 0x43c41f41338012 0x2844443410f8236)) (q (w 0x56c0ab8fde8237 0x336c363844903f2 0xebc1d084f3067e 0x285c041838709fe) (w 0x1bc4139828717b6 0xe3435886f30dea 0x5b60c0833b15be 0x1140468dff0095))))) (q (q (q (q (w 0x17944e082450c1a 0x229445888a91142 0xe34635824719b6 0xf42022c1810676) (w 0x3e7c0fc404b8dae 0x12c0c0833b008a 0x5b4443816501ea 0x154497404581ea)) (q (w 0x56c0ab8149095a 0x1c6421a86ed0d62 0x9ac13d8c6b19b6 0xf541c68f5b04ce) (w 0x18a40c0833b064e 0x604022811b02ca 0xec07281330676 0x43c07a8009006a))) (q (q (w 0x24072803b02a6 0x216a004c009130e 0x2f8201dc0670d22 0x26445d40458e12) (w 0x23617e815e80ab 0x22072c70d0795 0xd6c1d5410f882e 0x46c4b988d88237)) (q (w 0x216c314833d033a 0x147400480350076 0xe641f783208237 0xaec10989ff0ace) (w 0x3ab44b6413386b6 0xa620a4c6f5066a 0x3ca400483f10166 0x4cc46c81490c1a)))) (q (q (q (w 0x25b408d80f50012 0x24e2059c10f134a 0x2cc0e18629139a 0x43c43f89a512da) (w 0x3c42bf40b3806a 0x22078c5010cde 0x3c2059c0b3011a 0x14845f040f18982)) (q (w 0x154004410f8a4e 0x1c3482c40558166 0x14ac23981248167 0x1d2c36483230aaa) (w 0xfe208dc70d0576 0x21da0a4c19d05f6 0x220abc8b90cf2 0x26441f41498292))) (q (q (w 0x526004814902bf 0x40c0f382c31dcd 0x179c27c40e381c6 0x40e0a48055006a) (w 0x218c1b082f1072d 0x57c004819d0206 0x8a445e41038012 0x2408184650293)) (q (w 0x5b606281868207 0xcd456f41858a3a 0x2409988a11b66 0x61e0048099006a) (w 0x1d1415287511891 0x16020c5c45f0a56 0x22e422f818b0172 0xd943908795033e)))))))) (q (q (q (q (q (q (q (w 0x192c62440b98012 0x22e434080db0ea2 0x1e541cc89ff0aba 0x22e206dc5550a56) (w 0xfc445c418b8d02 0x1d340c589ff0732 0x26400480b901b6 0x228205cc009030e)) (q (w 0x18a47ad835b06c2 0x1c3404c88a081b7 0xd9c32f80db0e92 0x18a456986d31eb6) (w 0x223445440db8386 0x61e1ea85c90392 0x1d0c0e1862913ba 0x62e1b085010e8a))) (q (q (w 0x117c33e887103e9 0x67c0c589dd1172 0x18a41b083650e42 0x19f40c3418b81b6) (w 0x140445c89dd0da6 0x2406d81c30c52 0x36c45c4187806a 0x19f20cac009006a)) (q (w 0x61c3a6819513ba 0xd4004818b0c52 0xae41738cfc830f 0x179c4bc8d850d6a) (w 0x21c44ee836c832b 0x14e42aa8501032a 0x240c580db0c52 0x2e40c386d7006a)))) (q (q (q (w 0xe6a06dc0550206 0x27fc17382271966 0x70c2f389dd0d0a 0x62c3a686290dae) (w 0x154004818701b6 0x15601a80b90206 0x2402a809910c5 0x1560048099117a)) (q (w 0xa9a05ccf4911b1 0x154004872105f2 0xe540cb83c681b7 0x10a46cf4103872e) (w 0x62e36a832e830f 0x2402a80db0299 0x36e17d800880ab 0xfd20a6cf030011))) (q (q (w 0x3c36a8501075a 0x29a44f08597110a 0x6564938874801f 0x3c329860304c2) (w 0x376c27f80c5167e 0x1c9439387111e36 0x3de406d81b101de 0xd41b286e3029a)) (q (w 0x15403981090012 0x494006896a801f 0x4963018652801b 0x29a447088ff1109) (w 0x1c9c27f85230a26 0x62c06d81b10dc6 0x36e02a8109001e 0x1c9c28981250e49))))) (q (q (q (q (w 0x424007874900e6 0x21b2007c0db00aa 0x21a43fa887f0ebe 0x70c58d88a8829b) (w 0x13fc38888b9029a 0x1c9439386e30c1a 0x1cc01a800f18ba 0x3e06d80550212)) (q (w 0x36e3928f1b0249 0xbe400482e7001d 0x36c04e400f8012 0x15403981090e4e) (w 0x156c393409d801e 0x4241cb81030e9a 0x2741b088ba8207 0x1c840cf839d0542))) (q (q (w 0x2402a800f0206 0x53405d8926824b 0x25453780f30216 0x31459f8194812b) (w 0x4947bc80950362 0xa8404e80db04c2 0x1c441ce860d09fe 0x1c840cf87250e4e)) (q (w 0x1b8c081836106ca 0x1cc0848009006a 0x40a04ac00f00aa 0x3c04a82a70e42) (w 0x238a004c00900aa 0xd64399800f8f82 0x23dc28e85e70832 0x200c46f8d0d10ce)))) (q (q (q (w 0x178c10640558e22 0x15b40ad8be8812b 0x224412785cf02fa 0x1a5c45684f30ed2) (w 0x33445dd88d51376 0xec20c8cbf1a3a 0x143c04a8d8d0c36 0x22f404ac2830bc6)) (q (w 0x1a3443780550e22 0x1fa204ec0350012 0x15c479f8e1d1c2a 0x347466881890676) (w 0x22f4388850f0832 0x2402a809d10c6 0x27dc7e74055806a 0x230426b870d06d6))) (q (q (w 0x23dc421851d0ba2 0x2401a8d0d10ce 0x143c257409d8e22 0x29d448940f38076) (w 0xec07989a50062 0x2743888009006a 0xcec20740f380aa 0x3474175854f076a)) (q (w 0xa081c0950a1e 0x347408187f10676 0x4f2001c50f012a 0xacc7b9900b0bf2) (w 0x25f40e481bd19f2 0x112409a82dd0eae 0xe0c19f838d1c2a 0x236c4f1832d06ea)))))) (q (q (q (q (q (w 0x6243998359087e 0x179c15c86d70a22 0x11ac17589211066 0x2401a80f30006) (w 0xe02a809d0e22 0x20ec21f8d7510c9 0x1c4400480031102 0x22e2001c055013a)) (q (w 0x1b2202ac8bb0062 0x406c00440958da6 0x27600188f71086 0x9bc2e781550039) (w 0x33441c68e151dde 0x62419d903d1c36 0x2a54450401d8a2e 0x246c885170676))) (q (q (w 0x3ce41f809d0006 0x3ce07989eb0005 0xec3b3905d1091 0x179c106801c8207) (w 0x3cc42287f10206 0x7604e8009006a 0x217204ec46f0589 0xc00e80f383b6)) (q (w 0x3b6076883a803b 0x1fa2001c003003a 0x61420c80750496 0x15c466880c5166e) (w 0xb2a00ec5170306 0x7438883010712 0x2da4460870d0576 0x343428b85e70612)))) (q (q (q (w 0x3d400488df1886 0x3832081c0350006 0x23542b88cd10252 0x1ad408c820e8217) (w 0x49655580088233 0x40a094c6291215 0x11aa081c003024a 0x1d5a092c8f70dfa)) (q (w 0x1adc67c85a50232 0x32bc1ba844915ea 0x223208cc5e7065a 0x42620a6c0490fae) (w 0x4640a680230a2a 0xf043d687dd0047 0x32bc19f84390956 0xdd46b1838d1a5e))) (q (q (w 0x41446d832d13c6 0x18419389211066 0xd42f3818f007a 0x1b5c03389a50012) (w 0xc9c0308022820b 0x8e2f3818f007a 0x3d423581050249 0x40c00188f7064e)) (q (w 0x2408188f71fae 0x219c55588808207 0xe00480030206 0x40e15c82eb05dd) (w 0x1d4a082d03b1085 0x16d40f98891037a 0x1ccc68e832d02b6 0xd646db8be91376))))) (q (q (q (q (w 0x6242888b45145a 0x179c4898283197e 0xd423e803b00b2 0x46608280030012) (w 0x13fc092cb2b2005 0x23943b287271baa 0x1ca20bec1890c7e 0x33c799817d076e)) (q (w 0x5f600481890212 0x1dd20c5c3df199d 0x5f441f81958dae 0xc08281190e22) (w 0x2164067895e82fb 0x464388805902fa 0x1b4c11941198006 0x6b682e893882fb))) (q (q (w 0x41408c8fd70011 0x103468388d8820b 0x289208cc067102a 0x42408c8729141e) (w 0xc07a86fd0dae 0x19c0308711064e 0x3a5208cc1051a1a 0x319c08c416982d2)) (q (w 0x46668680090506 0x1eda0ecc0671469 0x70c13a80351646 0x46401a810903b2) (w 0xc68680610e22 0x2ec68b4119820a 0x1b840ecc183199e 0x41400480f503b7)))) (q (q (q (w 0x163c1fe41e78232 0x1ac128824d0d06 0x10cc3058539086a 0x42427f852506d2) (w 0xbca035c33f01ea 0x1ac394860d159e 0x1bfc19686fd0dae 0xe3465f87110eca)) (q (w 0xc9c0c78be90506 0xc08481e700c2 0x46407a80350bce 0x23ca035c1050012) (w 0x1f7401141e780b2 0x12ac19f83c10f5e 0x32c44f18b45143a 0x336c193832d0706))) (q (q (w 0x48474a4023831e 0x12041b5808518be 0x1b5c01188d7081a 0x16437e89190eca) (w 0x79c03083270e22 0x1c4c004803500d6 0x3d408c80030212 0x74c34b4023820a)) (q (w 0x179c13c8c790c3e 0x31cc10f858a80d7 0x144459b81830496 0x70c0628b130776) (w 0x375419840858bce 0x2f8c090c7110e4a 0x8c0358fd70212 0x2401a81050232))))))) (q (q (q (q (q (q (w 0x193c01f40238006 0x20ec7b68862807f 0x3c6c803406b8046 0x41643e8dd50e4a) (w 0x1b5c0848a0f007d 0xc9c07a819b0dfa 0x4f466e403f90ce 0xd0472a80c3084a)) (q (w 0x32c41c68929002a 0x1034432832d1652 0x2cac2198c810be6 0xfc39484ff0a4a) (w 0x1bf43b2887d136a 0x1fd4434810900b2 0xc0c7832701ea 0x219c004806b0336))) (q (q (w 0x2d4c43340158046 0x1ac0cd8015020a 0x2400181090046 0x5ec144869a8007) (w 0x131c085844b031a 0x38346968cd1004a 0x5630d88d50bbe 0xd2011c1af0005)) (q (w 0x960118009091a 0xfe388850f1191 0x270a035c33b1e8d 0xcec5a285711c3a) (w 0x1ac2878d1d0312 0x1c4401f86150c4e 0x91c0ad828a807f 0x40f44fc8ebd1c3a)))) (q (q (q (w 0x145c0c4833b168a 0x7ac48586150c4e 0x1ac067842080d7 0x9401f806b1092) (w 0x8c0018009006a 0x24ec6058b14804b 0x2401a871105fe 0x714001802510ba)) (q (w 0x96001802510ba 0xfe01180091556 0xc03081530e21 0x96012803f0046) (w 0x367a01fc3bb1afd 0xaf41d4406189b2 0x28843e8406b857e 0xf5c03086d50abe))) (q (q (w 0x2f7c25040618012 0x4ba082cadd11fa 0x3c5c030411983d6 0x5140fd8011012a) (w 0xc9c16582d107be 0x3cf441f86690eca 0xc08c86e100ca 0x8e01180250212)) (q (w 0x960be8373135d 0x18600183071f71 0xbfc0048c411779 0x6b2032c0610006) (w 0x184032871120c6 0x8c0048003006a 0x24ac474871080c3 0x10f442d4065910e))))) (q (q (q (q (w 0xc030806513be 0x18601183370012 0x19618381291349 0x187c485905d1275) (w 0xc01a806100ca 0x155a030c0230012 0x106c84981550146 0x71c11681470296)) (q (w 0x6241c38ad3037e 0x1962e6858f066e 0x110405d81550281 0x191c31b87a9020a) (w 0x168c39183bf075e 0x19427f85150836 0x71c116826b04f6 0x1734569838d070e))) (q (q (w 0x19619b81890b1e 0x273a04ac0a5136d 0x108c2308051004a 0x1e4c0b782970246) (w 0x19f40be8a830e8e 0xbfc08480950da6 0x24ec3148f36804b 0x22f2028c337014a)) (q (w 0x8c03080251216 0x25601a80090006 0x300c05b837304a5 0x1b4c17f82b911ce) (w 0x25431488bc8147 0xc01280510146 0x2403080350046 0x27b423e8064804b)))) (q (q (q (w 0xcfc1114051814a 0x42401181eb02fa 0x3952032c003110e 0x1c8c08984ff0f5a) (w 0xe1c306847d045e 0x203c4f68849071a 0x42403280a500a2 0xd401183370312)) (q (w 0x221c012800900c2 0x2aac42440518006 0x5e445e40659276 0x294826890b067e) (w 0x8c40ad85ce812b 0x1a9c82684450ade 0x2d14133826b04f6 0x18a430b88331242))) (q (q (w 0x19f404a860d0c56 0x940288065014a 0x6240018035110e 0x240308023066e) (w 0x96011800916a6 0x146314833d1e6d 0x2a82030c0d9187d 0x293403084950036)) (q (w 0x2b4c0df85a3136a 0x163c2ef861f0306 0xc01290548037 0x210c762812080c3) (w 0x2402888f70212 0xd401188e300c2 0x6dc0ff4061804a 0x502032c2ff019e)))))) (q (q (q (q (q (w 0x1dcc2e780bd022e 0x19442181830462 0x1984133822b045a 0x1a5434d82490e22) (w 0x16c2d18dc9149a 0x200c2c78ad3037e 0xd430f85e511be 0x196471844d1a1a)) (q (w 0x3b1438884e51145 0x25608490551086 0x19404a8c2b11ed 0x8c01288e300c2) (w 0xe00480350006 0x32c51984030ca5 0xb1c071807e8047 0xbc41b086d716b2))) (q (q (w 0x1c82030c681004b 0x1002032c365071e 0x29b417d82cb057a 0x28e44788bc812b) (w 0x1d3403c870b0ac5 0x296288875e80f3 0x1941ca8193072d 0x32c036800280cb)) (q (w 0xbec004810900ca 0x18a44b940b78006 0xcf428b88d901b3 0x38e0188199134a) (w 0x3d243888805188d 0x41649c893b1a02 0x385c388898b12f9 0x30ac22689a51a02)))) (q (q (q (w 0x2dc071887d020a 0x322c01a80090006 0x416028893a81c7 0x4c401a805120bd) (w 0x24840528711019e 0x2408280511066 0xc01a80b705f6 0x14444040e381c6)) (q (w 0x2401a80e3020b 0x223c4d240e3816e 0x1d2409a80788227 0x1b5c1b0802500c2) (w 0x31e44c089a10146 0x7ac0e184c30226 0xc00480b701c6 0xd645154025806a))) (q (q (w 0x1c82030c511018a 0xaa4571839513ce 0x3cc4011800305f2 0x1c940048c8b05f2) (w 0x8e08480031e36 0x42401187d50e49 0x241c6204023806a 0x1e6001837d133e)) (q (w 0xd8c04981e903f9 0xaa457183950e42 0x218c04c82f91e62 0x1c9430689dd0132) (w 0x2cac00d40b78212 0x1f0c0c1841b2126 0x18342c7887d0196 0x2dc2e6872709fe))))) (q (q (q (q (w 0xd400480250046 0x277408480030e4a 0xd408487250c1a 0xcf428b80d88037) (w 0xd4004801b134a 0xc64580b90062 0xd401889a5111e 0x105c4d240238036)) (q (w 0x6c01180791856 0x2172011c0090006 0x2fc4388407980a2 0xd84581893b1d8a) (w 0x22f417c80510dae 0x2403c80511102 0xd400d80250006 0x2de63c89a080f3))) (q (q (w 0x53406986bb1cb1 0xd8415c82e705be 0x6ec03080a30dae 0x185c31581c3151a) (w 0x1860c1803d13ba 0x18446d80df1179 0x2dc419885d1242 0x6c0118079111e)) (q (w 0xc0048035004a 0x8e38683e28037 0x179c31481d30a31 0x2dc415e8402804b) (w 0xd9441889890196 0x36c32987490e8e 0x1c9439381a5085a 0x1b4c00180090212)))) (q (q (q (w 0x25c1a540618036 0x19f415484230d56 0x5e203cc2f90036 0x1e4001409786c2) (w 0x14443af893a80f3 0x22f2051c9211066 0x6c0048c2b012e 0x18403c887d0006)) (q (w 0x2401a8061020a 0xc04c805480f3 0x69404c88bc812f 0x1cea05bc01b0006) (w 0xd8c2b1846f084e 0x2643a4874706ca 0x1c9c6ea80db0fda 0x268448981090e4a))) (q (q (w 0x1b4c0018009016e 0x2de03c81eb0036 0x8c19e85170f09 0x6c36980030cfa) (w 0x2b4205cc009016e 0x24dc31485171bfa 0x1e400480b70172 0x42406540b7806a)) (q (w 0x2e605b868d0012 0x2e4065c9f51349 0x2e6001801b0da6 0x2dc415e81e50e75) (w 0x1d1c1b283631062 0x1c9c04c86530e92 0x4243928f1b01b6 0x6c36980030012))))))))) (q (q (q (q (q (q (q (q (w 0x2dc346807903d6 0x1b4c00180b90196 0x2dc0048c2b0036 0xd40308a748173) (w 0x9400480b700f2 0x6c03c80b70172 0x13ac343401b806a 0x34c07b8aae804b)) (q (w 0xb2c360879880c3 0x1faa03cc531012a 0xbec41f409594da 0x1c9c78d809900f2) (w 0x1b43cb40798212 0x1e408480030036 0x280a03cc0030012 0x15440ac87cd0f02))) (q (q (w 0x14cc26e836901f2 0x13fc08e8531018a 0x4409240b78306 0x60c05b8dd50fda) (w 0x1c9c78d84ff00f2 0x424392805914d2 0x154a03cc01b0012 0x23c049823b0c0e)) (q (w 0xe741ad872104ba 0x23e14d82f90556 0xc049c14910b9 0x271407c40b780f2) (w 0xae416f80d30306 0x324c45e86d706c2 0xc0048079016e 0x2cac0b6801480f3)))) (q (q (q (w 0x13200ac1830a2e 0x1bd4420404d876a 0x2e6524894c816f 0xc7a065c33517b5) (w 0x2334386835b13ee 0xd7c0658d4112ba 0xbec03280130c36 0x1e4004815f0a2e)) (q (w 0x4e001801b006a 0xc00d808f1915 0x32e17c87f680cb 0x23c1ca835b0f79) (w 0x1c4c07a80cb07e2 0xdf440b801481b3 0x32c06c887d002e 0x371200ac71301ea))) (q (q (w 0x29241698a651a9a 0x36443e861b002a 0x2401a80650196 0xc00d80790e26) (w 0x1d2a00ac01301ea 0x19636a870b0abe 0x2f42022c70b0089 0x1e404b801b00ce)) (q (w 0x7204bc0090026 0x26604c8711114a 0x1740a180a91d11 0x115c3e2876f0f0e) (w 0x3e40a7810b0c4e 0x187401e8b0b1842 0x3a840c189f90a2e 0x33647fc405d8bce))))) (q (q (q (q (w 0x26423e805d0176 0x42a04cc5170c3a 0x26430d81851656 0x179c28b8183007a) (w 0x1e40098015012e 0xd400480030036 0x1434315803e8007 0xdec03881a28013)) (q (w 0x2b8c1ca8a6502c2 0x343464880548027 0x238a00ac0030002 0x14447e0401b85ee) (w 0x238a01fc0c50306 0xd446f8803014a 0xc23e82f7002a 0xfdc0528cee80f3))) (q (q (w 0xa41cf84030802 0xd417d8f3114de 0x22840dd85648053 0x29c463983bd10c6) (w 0x106c00488a50176 0x14442e683590b1e 0xb240cc82d3006a 0xa405182fb034a)) (q (w 0x2603c8015006a 0x183456981c30f35 0x1e640d287250d82 0xd4004885d0f92) (w 0xc23e82f7002a 0x352c001400980f2 0xfa004c009067a 0x5401a8d1d010a)))) (q (q (q (w 0x1dc2004c0090a22 0xc04f8711083a 0x3b443940298012 0x2574362881a807f) (w 0x1e63888dd50592 0x1e44b784bd1179 0x1f243c840798012 0x1e4427885d010b)) (q (w 0x6ba014c0090052 0x4a03cc003013e 0x6aa009c2a905f2 0x3244009409785f2) (w 0xa403c800301ea 0x2c2c0e58e208027 0x18ac21d84c7111a 0x179c6b289dd151a))) (q (q (w 0xcfc611873c80f3 0x16c0a682691aba 0x1b6c471805b913a 0x141445182b900f2) (w 0x179c01e82771aca 0x237c40189f110ce 0xc04f8009006a 0x4c0148183002a)) (q (w 0x2f942968c808133 0x22045f285250c5e 0x2a341d080788147 0x173420d8505007a) (w 0x70c0c180030b1e 0x16c49d4079806a 0x141445e82b90db6 0x20cc49082771aca)))))) (q (q (q (q (q (w 0x70c03c85e7018e 0x4c04c87110146 0x5401a80290306 0xd2004c0090006) (w 0x1cc2004c00900a2 0x4e0048003013e 0x2ce407c80d31471 0x22e41738cd90176)) (q (w 0x4c42c818300f2 0x21f4001809f11e6 0x54004891308fa 0xfac004c03500a2) (w 0xc04f8923117a 0x22e2009c00900e6 0x1ff41ea89dd1332 0x1cac26086c30c1a))) (q (q (w 0x3bc112872718be 0x244c4d084d31452 0x2401a801310fa 0x65c43886ac8013) (w 0x246c830840908b6 0x3cd400140138982 0x2601a80090c52 0x343200ac2630d11)) (q (w 0xc00080298cf6 0xd433a800880a3 0x1e6762885c80b7 0x322c028805b1539) (w 0x144000871118c2 0x28cc3ec405b8006 0x11d416940999e62 0x2a7404c8bd31e62)))) (q (q (q (w 0x468682fd145e 0x144001800900b6 0x11dc0d540999916 0x128c05386bf0d7a) (w 0x14417e809900b6 0x16e00180011a1a 0x468688570fe5 0x2402d80510006)) (q (w 0x187c741896880b7 0x2402d80350386 0x14400180011a1a 0x16e64888a880a3) (w 0x266001809f11c5 0x20fa051ca6d1025 0x204a052c7990dba 0xbe479888af1466))) (q (q (w 0x262054cc91014f 0x27c451409980b6 0x3cf433440c78006 0x27c433905508fa) (w 0x187c3ef40d98006 0x1443468f79006a 0x38206dc0090006 0x1b6c272833f0dda)) (q (w 0x36c063817903ba 0x27c43380d90e22 0x2a2063c0990006 0x187c04c82f906a2) (w 0xc4402880350012 0x2e0406a40a9818e 0x26405481c3063a 0x1460048051006a))))) (q (q (q (q (w 0x2b7a00dc01b0005 0x1bbc0048035067a 0x164004c00300a2 0x26643e893b00a3) (w 0xd482a875916c9 0x2a402880788153 0x14643e80350132 0x2402880591101)) (q (w 0x1c4443e800305ee 0x6c0e080aa80a3 0xc01a82f710ce 0x153a00dc0510a1e) (w 0x16c00d4079876a 0x16c70f8b0e80b7 0x6c028850f006a 0x1e603c886c80b7))) (q (q (w 0x6c02880350d96 0x32c03c409980b6 0xd400d805b0132 0x1be200dc0510e26) (w 0x1cc04b405b8c1a 0xc04f89231102 0x154a03cc87d00e6 0x1f3c083840300be)) (q (w 0x1f841538a49019a 0x245b282f90966 0xf7c408409990fa 0x3340ea88108153) (w 0x3ff463540aba116 0x2ad440840c79146 0x2b2c02d8a7e81ab 0x228c063833b156a)))) (q (q (q (w 0x3cf400187710012 0x1e4004887d053e 0xc4402dc09b0132 0x10ac14982428133) (w 0x11bc6f4819101d6 0xa04dc0090982 0x58c35240d99ec6 0x163c3e5865f01b2)) (q (w 0xc9c37e809b10ea 0x26443385790012 0x21b401a800300f2 0x16c43e885f1076) (w 0xf544cc818a81b3 0x15e437e809b01b2 0x20ec04c8867064e 0x1e443e88370012))) (q (q (w 0x219a04cc05b0006 0x16c43e80090fca 0x15e44a1405b8132 0x1e404c84cf00b6) (w 0xcd46e2405b8006 0x2d9417c8a651492 0x2b7c79e88a300f3 0xc02d86ef006a)) (q (w 0xbe4269854c8133 0x2ac4514097812e 0x27a04bc099012e 0xd404b80998cda) (w 0xb6a04bc05b0006 0x468640ab8676 0x36604b83108003 0x25c06c809910cd))))))) (q (q (q (q (q (q (w 0x16e001803500b6 0x1caa04bc591126d 0x22f42698dd51156 0x22a204ccc910012) (w 0x10ac12040d9960e 0x36e004849b030e 0x4ec09f80d9107d 0xc02d8acb1742)) (q (w 0x267206cc0350c36 0xd54027866503c6 0x34c463877905ce 0x2407c8b0719b6) (w 0x179c001837d03d6 0xb9c05c404f806a 0x4ec09f804f19b2 0x1bbc5658ba1066a))) (q (q (w 0x36401a861b0006 0x2f3a027c09900b6 0xc3328ad303da 0x36a05cc0350bce) (w 0x242c48301042a 0x160425486e881b3 0x2dd42bd85391162 0xe644f2833f10ee)) (q (w 0x2c1c57d881302e2 0xc04c80bb019a 0xfc402d80350bce 0x37e02788b90012) (w 0xebc45884c1093d 0x11141c983e90952 0x1ce429c865f03ea 0x5c41cc833f16ea)))) (q (q (q (w 0xc04c8b0715f6 0xfc402d80350bce 0x38602788b90012 0x39a43dc813708b9) (w 0xcd4217861d0106 0x39bc1f28fdd1142 0x4c78088b1075e 0xd42f380030dde)) (q (w 0x7ac2a188a51152 0xd5a009c8b900b6 0x95c45083990862 0x13fc43b80270c3a) (w 0x37c5ad80e10026 0x22a42a188b907e2 0x26402781eb0012 0x4e41f805b0006))) (q (q (w 0xb9c1f58a491671 0x4e027801319b2 0x33641738a49056d 0x19c45d802780ce) (w 0x274a009c0130012 0x1b4009404f86ae 0x340c30680b88027 0xb9204cc7071eea)) (q (w 0x34c35e8c6906ee 0x22540da82110486 0x61c06d842b15f6 0x16c0f5800911c6) (w 0x134c24d89230d1a 0x4c001809f11ee 0xaf40a2830d0132 0x33440887711492))))) (q (q (q (q (w 0x7ac42680bb019e 0x134c49186e100b6 0xc04f88f70012 0x542e340998026) (w 0x13041ea8003107a 0x238c5a888a30db6 0x99404c84c111d6 0x248c34680350012)) (q (w 0x4c001809f11ee 0x2b7c06c80aa802b 0x5400186ef0026 0x186c0018ef9006a) (w 0x345a04cc015006a 0x1dc419d813b027e 0x2642678adf1742 0xc377805b0026))) (q (q (w 0x26600a80350c36 0xc3b880d9018d 0x228a05cc013002a 0x5400180b90af2) (w 0x1dcc1f440b98026 0x1f14475812d0116 0x13cc04d8049160e 0x4c46f88f311c6)) (q (w 0x16c62d80990bce 0x1e8c463408b806a 0x386c0d4808b18ca 0x2ac2c48e690106) (w 0xd442680d90176 0x4c00a80030ee2 0x173a04dc0b900b6 0x1efa06cc24b1952)))) (q (q (q (w 0x862061c0bd0186 0x1c3c3388cd30162 0x15e430e886b1182 0x26c27f85210a4e) (w 0x7ac00480b90572 0xc00a801300b6 0x2dfc5b180aa8137 0x33c00980150006)) (q (w 0x26e04d894309fe 0xecc38a854700f9 0x19ac0e583b90ee6 0x163c3e589d71fba) (w 0x12401a85e70006 0x22c0d488108163 0x1dc445180bb019a 0x39a400984cf0106))) (q (q (w 0x5401a809b1c36 0x7ac3708ccf0006 0x16c009809b099e 0x2ac4cc80d48117) (w 0x2c41ea88a30116 0x23ac4718049025a 0x1dc400a88030982 0xc009809b099e)) (q (w 0x1dec64d408b80b6 0x1ec422480d7000a 0x386c66d834906a6 0x34bc6a180831cd2) (w 0xcec632818118d6 0x1600180350e26 0x14bc05884430155 0x1484293812d0e36)))))) (q (q (q (q (q (w 0x238c045804909fe 0x1440188f311d6 0x26c26084cf0ee2 0x1bbc02d80130012) (w 0x404c8003002a 0xd2002c0030026 0xbdc40188df08da 0x14388851d0006)) (q (w 0x219c04387108027 0x1417b87710026 0x31bc20940138006 0x3e40de81f1000e) (w 0xa3c64b8ca901fe 0x237c02b88c102e2 0x177c78a82f71006 0x1dc43888035018a))) (q (q (w 0x9c43bb40158006 0x237c65b87790d2e 0x1bdc3df40579006 0x3140b984f51a16) (w 0x399c26e83bb00ae 0x3dd43068c0d19f2 0x237c0048015061e 0x177c78a88f71006)) (q (w 0x4c49180c50496 0x14388803505ee 0x122200ac0030ee2 0x31400a84ff1a6e) (w 0x14388803505ee 0x219a00ac0030ee2 0x248c34680150a52 0x1400182f70026)))) (q (q (q (w 0x1efc27983e08027 0x3a00acb3f00ea 0x189c40188df06b2 0xd417b85e70e66) (w 0x14388851d0006 0x1c44491851d1742 0x3e001800505ee 0x15e001875d0069)) (q (w 0x6202dc0c91a7d 0xbdc007868d0206 0x3e00980050006 0xbdc007905510cd) (w 0x3e0098003000a 0x29241e78a6f0fd5 0x3c00482fb033a 0x2d5c0de89568027))) (q (q (w 0x20cc4908c0b1662 0x13fc284851b0e56 0x16c306860f214a 0xd450a83b506a2) (w 0x1f944898f7905f6 0x4c002800f0012 0x1f9417d8913002e 0x3c01a80050012)) (q (w 0x21b417c854c8027 0x199440640179276 0x2bc45e8b2d052a 0x25f45b282f901a2) (w 0x2c44306872b1102 0x177c62d8c8f0042 0x3140078003000a 0xd427f801308ca))))) (q (q (q (q (w 0x183412e87e08107 0x220410282ab05f2 0x5c041887d0f76 0x3c00486e1000a) (w 0xe7200bc4ff0026 0xa6c17c82ab04ba 0x21b40778bc30107 0xd400b8b0f1276)) (q (w 0x1194062800f0012 0x31458740178026 0x1834041883b10da 0xc00480351742) (w 0x4c00b851d001e 0x3bc5e1872a801f 0x6f433340179276 0x142400b8b310042))) (q (q (w 0x316c78a800909fe 0xd400785e7191e 0x860098465018a 0x3bc2898a6919dd) (w 0x312a00bc93b002e 0x10540de802108d2 0x2c3c7848b5707d2 0x5c1da80491662)) (q (w 0x92c62d8f150012 0xd400785e7191e 0x5e0098465018a 0x860018e810069) (w 0x329202bc057002d 0x541ec87b902e6 0x34743d08b0f074e 0x31462d879f182e)))) (q (q (q (w 0x2e8431386150dde 0x179c00180570e66 0x5c28e8035001e 0x21241ac87c0802b) (w 0x1ccc00a88450fe2 0x5c28e8ba10c4e 0xc009800f0bce 0x14388400f806a)) (q (w 0x1634612400f801e 0x2403389a514d2 0xde411c4013801e 0x216c49c83b50bc6) (w 0x267c283882f123a 0x1417b8d0d07d6 0x4c01a800f0006 0x5600788bb211e))) (q (q (w 0x34341f58f290e2d 0x1bbc389800505ee 0x4c00a800f0006 0x24033800f1176) (w 0x1c0400780090d22 0x16004800f000a 0x397429e8bc10fd1 0x3e0028003128a)) (q (w 0x244c16481991141 0x11f46b9871b066a 0x143c00186ef006a 0x35cc00d4013800a) (w 0x1bbc23e8005006a 0x13447140158006 0x237c4018d0d0bce 0x11f417b80350026)))))))) (q (q (q (q (q (w 0x4e00a80050006 0xd449c85e90099 0x14417891d002a 0xd46b982a2802f) (w 0x6e00280030dde 0xb9c1aa88d11039 0x96c2a08851107e 0x1fc4420804d0df2)) (q (w 0x189c30a860d1ae6 0x6c1f88d1d1742 0x179c38d83350012 0x1bbc2878015006a) (w 0x347400e80050006 0x142878035002e 0x1dc200bc013002a 0x4c00b88df003a))) (q (q (w 0x11f417b8005006a 0x2403380150006 0x11f417b80288027 0x5600480670006) (w 0x28a00bca490129 0x6200dc2fb1492 0x66001868d08fa 0x6600c801b107d)) (q (w 0x167a00ec0130291 0x29b44624029958e 0xa4224404d9492 0x10cc68e83590256) (w 0x326464b805b0a22 0x5401a80050bbe 0xa44026802b0006 0xd400482f1003a)))) (q (q (q (w 0x11f417b81030032 0x214200ec0190006 0xe0405284531ba2 0x4c00e87f110ba) (w 0x5400285111a3a 0x6200ec0190006 0x6400e872f1eda 0x10c1428d108033)) (q (w 0x13ea00ec78b0892 0xad44a7828d148a 0x6f43338469017e 0x326400e859f0052) (w 0xdc0958f15192e 0xd400285df0032 0x372015c003002a 0xa407c85450efe))) (q (q (w 0x60c062853306d2 0x3c54095851106b2 0xd400285df0032 0x1fec4528003002a) (w 0xca447140159922 0x200c47b802b1182 0x11f417b801511be 0x5600180350026)) (q (w 0xa643182f90221 0x11f417b80b5002a 0x640018035000a 0x219a015cc910033) (w 0x5400c802b1e7a 0x56001847d05ee 0x5400480590545 0x2a6c00980928033))))) (q (q (q (w 0x11f4009801500a2 0x228c00cc019000a 0xae001847d05ee 0xac0818be30ee1) (w 0x4c00a80510032 0x14001847d05ee 0xf4c1d987b28027 0x113401a83e70bd6)) (q (w 0x29c4314015800a 0x219c07388648033 0x1c6c03c88628057 0x1428b80030dde) (w 0x6f40fb800e8087 0x14141ff80bd0f7e 0x17401e857119b6 0x1bbc00980090306))) (q (q (w 0x39d42f385170042 0x20fc01a80050006 0x10c5d086150c4e 0x1428b8003006a) (w 0x22f44518013115e 0x660098018801f 0x113400a86630d29 0x12445c817702a2)) (w 0x336c2f381a51152 0xc01a81830a0a 0x15800a 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,12885942392),(1,1867902),(2,1867872),(3,3136320309993406652420),(4,1867821),(5,7119405576766486559378405677662274),(6,8818525545970781085741),(7,76170739170757952747880512),(8,128657491853475),(9,1867861),(10,5132014188719172706904330966736921),(11,869295894427803688),(12,125357279068200),(13,12953501849),(14,7950984370516167955088969857966086),(15,1080956273908097049),(17,1108016363170390142),(18,619044377436087556347928756327),(19,959372835783901228),(20,12953501736),(21,527420491890285030441864233000),(24,2040049),(25,10201727113),(26,1867876),(27,21103948884453163779499441867626586118),(28,563003283963379743),(29,8053424152),(30,22542136057861),(31,92364614205464),(32,382846103521140741),(34,1130539859603079288),(35,4169428079253632917521),(37,64685390486609711858696257),(39,8892199941071162179628),(41,121509726691477),(42,12214796400),(44,16980516908),(48,40878122108445610698264905320493146133),(49,1031393039849201684),(50,120410953203838),(51,2039852),(52,999920078052008032),(53,1614003),(54,14295769241),(55,1085497817156272224),(57,16980516960),(58,68725584338964),(59,869295894964641929),(60,959372834844418109),(61,131952670613609),(62,463922444504809545),(63,11678236816),(64,819717261098713120),(66,1139543211171315736),(68,153824911901508053462608626762461172776964),(70,1121513418156654688),(71,106114214510636),(72,460545734469137488663927832592),(75,68177237901384),(78,9076870058088563261542),(79,125352849408065),(80,38388006895668355785924614),(84,959372284619038866),(85,105565599539261),(86,1062952328209227820),(89,104466155389054),(91,837753101964238872),(96,529902719198411212615589019712),(97,262470491963644302907679088646),(99,7084387493899240710169),(101,9298028309592723431464),(107,47830903496723),(108,172881056492385940738784938606127883649030),(114,1108007567077367934),(116,9076798001594171441248),(117,7969961829223414095968),(119,16980336736),(120,66498853138123086105657440),(121,138552760303640),(128,864759304619032620),(134,968391031161602144),(135,9150639024383072338016),(138,7858984081568635035689),(140,11342381100),(141,9076757455451884339296),(143,1507386),(147,311992929976338370547667189790),(153,869297540876206124),(156,1130515666857607233),(171,72241472142221457455186016),(178,72845713691105386831003744),(179,9150544396558122549344),(180,2821384590859673944454538919272256649443467361),(181,14227611673),(197,74961259993865907405520961),(202,1139511321240256536),(205,954868685393428505),(207,106113677795424),(211,1085497266528452719),(215,12886286400),(216,139098422247448),(217,311994743918519630106273644550),(221,463903200232415267),(231,116558434132033),(232,135254628515995),(235,135254897287346),(236,614076294123680727790730420249),(237,475419755578365027279826133017),(239,824256600089059372),(240,100616522457190),(250,596759038213111577154568560736),(252,7859168762142262829100),(256,1076457079710228616),(260,563009332753834004),(267,9224444023324233981996),(270,1581209),(272,1053944579064422445),(286,71335072925421716334993452),(287,1062946280492335148),(289,129754184384556),(293,22541666254865),(298,9224480039473379688617),(334,131948912050234),(335,132503030800428),(343,292766964148150304),(344,990910671720423457),(354,1108016364579504230),(368,623994323798536125658677641261),(378,12282306662),(386,132506520821965),(393,75566940523918666772398258),(394,36574175444392491486617625),(403,12013019161),(421,8892249483964524249190),(422,69822948040727),(423,19345137664821423367127046),(429,106115691405438),(430,16980599013),(434,106115691176062),(436,53332622934041),(437,105015911309438),(438,8892199935021566181472),(439,38388007003780587916230701),(442,4362559519),(447,1134990673343651864),(450,9932644377),(453,37783101295528469560926214),(457,4464472393944773500953),(463,10872832067),(468,13221773458),(472,17614238560735380040744109782501294086),(481,11953940565911115702276),(484,15053106174029839482925),(490,1753287),(491,1630311),(493,132507057823788),(495,117108861214785),(504,132504104607788),(505,4464575990481239482406),(509,1130534362044940390),(515,132506520682540),(520,1085493418237698092),(521,32039670535600664717017113),(535,8389353531),(538,38083487868848175575072774),(539,31133492715769044853112836),(540,1783450743219552262),(548,1765436344710070278),(551,7859155241446165454892),(553,314470925933356875981236019206),(554,12396644407632368042000),(559,132505178087520),(560,114912656490593),(562,83571205996568),(565,1135023667216056444),(572,137455464046739),(581,309521583996649845228229173254),(584,1031441426817392684),(595,62126769414169),(597,1841997538375368710),(603,999917878962077846),(608,119311441764448),(610,5071147160726861759037939098255456),(613,1062955627280990252),(614,1085493418036428896),(616,2535571098588289134630544395599878),(618,562985690569449504),(624,4685981958661636169763),(627,136903492878432),(628,2535563672762512243093092331405332),(633,1769972933713297474),(635,117110337642592),(640,122609975935072),(642,69825498669088),(656,121510733455456),(659,121510330736736),(661,122610244370528),(663,1053962173263904920),(665,53332153114649),(667,508965588677648429),(669,596758433676464350735444525152),(671,4612194985665400012845),(673,100066832621577),(676,7084112736386806186009),(677,132503365976160),(680,12913288357382577635351),(687,122610245099646),(688,122609976205438),(700,121504558719041),(703,999920078052130912),(705,508963387439702057),(706,16175112236),(713,1139531116543664230),(714,8191322759758202986592),(716,1745043),(717,9224480051020600803506),(720,139104127590444),(735,277331515939669833294700625964),(736,135255903748198),(740,1108016363505762406),(743,262470491963644309505084358662),(750,4058747620859629346857),(752,125902470783036),(759,1080947480499396632),(762,38085775508343431981654062),(765,132506923090022),(766,990910129816895584),(767,1135012671696379949),(773,1053962173263577153),(782,8389361723),(786,4169459613797343404077),(793,37783101124391132689842182),(798,8744788135109963817004),(802,129207985799212),(808,130307497500716),(812,9298240007368015970349),(820,116561118937240),(828,132507192090750),(830,132507191197798),(832,132507191599230),(833,131407411134566),(834,131403384602726),(836,1080995317913337983),(837,1076488965479981159),(860,986405426651365472),(867,990910129817288800),(870,16712130662),(871,941360630995689480),(872,68727060733997),(873,16576921702),(874,16577650814),(875,16577388670),(877,16577388646),(885,9335178529861367300136),(892,1062952328209129516),(893,5497548608867060228121),(896,116556286296108),(900,16846250110),(901,16846119038),(902,16845856894),(904,1736788),(912,106115691053182),(924,69827377872958),(927,1126017018187104358),(931,1126035162746568830),(934,130856783429758),(941,14647012050793696116740),(944,15089733908562725355524),(945,20771479569276702250084003486514790406),(947,83570937692184),(952,105563317854232),(958,309507981847180723676328042502),(967,139104060350560),(974,1139536612691804224),(975,68725315903513),(977,671076481015029785),(979,1126035160867315858),(981,277327586008279246283613536262),(991,262470491963644302907209203716),(997,4464607518428148457545),(1001,76473302878702678085271593),(1011,3837386685926860963862),(1024,92367097765991),(1028,69827377668155),(1032,105563989098560),(1033,12215140498),(1039,1121514517064302688),(1040,170161456459292349969437142606721501855788),(1042,138549337931900),(1052,855784545454309478),(1067,68727060521005),(1080,132504104607902),(1083,1053963823135244384),(1085,4169432559761368489989),(1086,16107044904),(1089,1080969466973888553),(1091,16107511920),(1093,563012080190693401),(1101,563009882509910036),(1107,990909026882715794),(1113,11342651539),(1115,117108324352147),(1119,963886881375977558),(1125,16980418604),(1134,1085497817693896824),(1144,68725181480980),(1148,116561118691400),(1152,2535603294399887730677860480106521),(1153,1139548160853319900),(1157,68726725288001),(1158,68725181358105),(1163,137453047832678),(1169,864759305693036608),(1176,132506520862933),(1187,468430992672546863),(1193,277332120513260106701752254508),(1200,4464603017027879886921),(1204,16711688294),(1220,137455464013971),(1222,842266049990410284),(1237,2039977),(1240,14228332628),(1241,53332421566496),(1242,62128917159968),(1244,9261296970277639069883),(1248,68726725025851),(1251,1876077),(1256,16980517093),(1257,1085473625820364844),(1258,1031443625975152818),(1260,1085497264917782673),(1269,14295687321),(1273,125908377247788),(1277,14295572633),(1279,106114550341728),(1283,14295916706),(1288,508942496047669280),(1289,15772459052),(1294,35738154770449),(1305,14295695507),(1307,136905708183705),(1310,1058443780108345388),(1311,990906277969002591),(1312,619044375591201458900343898215),(1315,16980467941),(1316,1507491),(1319,1335444),(1330,1532088),(1336,53332018757652),(1344,1126035161068486818),(1346,75565759788164616591442071),(1347,7010591510957722460310),(1365,68725986828313),(1370,14295720083),(1381,69827377856572),(1405,328785314464317460),(1411,328785314934104084),(1413,436889298781020180),(1426,15369535597),(1427,118761551495316),(1429,508960090381426720),(1435,436895897998401561),(1437,12953469097),(1439,50583374045204),(1442,53330676514864),(1445,9224480039473044013205),(1449,62128917061677),(1453,1728660),(1457,1532052),(1458,12953395348),(1459,68727664812092),(1460,8389402683),(1464,1126018118638256230),(1471,69827377725500),(1479,71335072429967475556556808),(1488,69827377856604),(1514,1876180),(1540,138549807513658),(1557,68727060832301),(1559,572024230469492798),(1565,131949516365865),(1566,572019281995767867),(1569,16711680064),(1570,4169459613798484222000),(1572,128657491853494),(1582,16712130686),(1589,68723839320089),(1593,53332421550100),(1597,572024230469492830),(1598,508965588745117766),(1599,7121262964351293382802),(1605,11275272232),(1606,328780366661976081),(1608,1581239),(1611,69826572148783),(1615,60480119693379),(1617,4464620998986635198472),(1622,4686036000755170156603),(1623,292766965087723561),(1624,292766965087592473),(1632,508942496047669273),(1635,1126035160867201187),(1636,46734680629268),(1639,1116998271979683988),(1645,2147688455),(1659,3800358068347996520473),(1673,4686036006802416951337),(1674,468400752277348360),(1676,8449171795641484419092),(1680,1491092),(1682,563017031214604365),(1683,8389304379),(1685,3837251568591855493145),(1698,508942496047636505),(1701,572025878663045180),(1702,8389492795),(1705,14295695542),(1706,179),(1708,328785314866995220),(1711,36574027762346912140042265),(1713,508942496047636512),(1738,129205166981283),(1760,1139540462795399294),(1762,959368986084155450),(1770,16980336853),(1792,4169428079254102941704),(1805,8389353532),(1806,68725987041340),(1820,572025879736623149),(1822,68726657876013),(1830,14228693133),(1845,563009333223923732),(1847,1531925),(1868,572025879736934462),(1872,68725986951193),(1873,12886114368),(1877,563012082338439193),(1882,828762948092846232),(1884,125902605230140),(1899,16175161573),(1931,1139539363417989302),(1933,16980590797),(1937,1053968221517553861),(1946,69827377856557),(1950,1499305),(1956,12953542825),(1957,12550856873),(1965,68726724976685),(1975,69827377766445),(1976,172882219891447854267765631997889447329798),(2010,69827377766465),(2015,828762948562657443),(2020,572010483352567839),(2027,53330676391977),(2030,3837386685926861209608),(2056,9261296970277437530260),(2057,35738289020969),(2078,68725986828350),(2086,53330676531245),(2105,138550881255464),(2106,15052975561944064507934),(2111,1499284),(2117,12282306708)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2478501 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x5401b80591171 0x24007818319b6 0xc00280350032 0x3244007c8a3107e) (w 0x219c0ed8770802b 0x5400180051e7a 0x228c036800f801e 0x26c200ac00f13d6)) (q (w 0x3e00a800f0026 0x140018fb5013d 0x14452800e800b 0x28cc524839e802b) (w 0x241400a801985ce 0x4c002800f11be 0x2403388ba800b 0x9c000400f800a))) (q (q (w 0x3c00280090006 0x1400980090e02 0xa002c59d0007 0xcf475c40098b0a) (w 0x3e001887d0012 0xdb435584451d41 0x3c33e834b055a 0x3e001887d060a)) (q (w 0xc26089b916e1 0x29245b48dc48027 0x32c00ac2d314ca 0x1e4565402181ea) (w 0x9e4318003138e 0x218a01ac6231e69 0xf141704037811e 0x46a021c0030b62)))) (q (q (q (w 0x10c01b404d86b6 0x3c34680270042 0xf542af8930801f 0x19f41fd85c10e8e) (w 0x8600183050da6 0x235c2d9823d0751 0x2da42c285990c1a 0xc28b8f6f1742)) (q (w 0x845b4829c804f 0x145c040837d004e 0x16b400140278306 0x10e565860d006f) (w 0x1b3c29d4051867a 0x13fc3068c490b56 0x7245bf8acb0bf6 0xc142f88901067a))) (q (q (w 0x22e445485430b0a 0xc01381eb0dde 0x15c01088b880af 0x2e8437d8aca80af) (w 0x325c21780d880b3 0x1884308823d1142 0x2ec40980590c1a 0x166469087fb1152)) (q (w 0x1660018057006a 0x2ec1f482b1160d 0x13fc69083af092e 0x22846a6861d164a) (w 0x1b4c02688a90a86 0x9c02b85ed00b2 0x22ec001800f03d6 0x9e5558548801f))))) (q (q (q (q (w 0xac227898d1021 0x3d4063830f156a 0xc3453280c68057 0xae07a802b03d6) (w 0xaa026c3851d45 0x2dc2015c00f00a2 0x1a0c32c40578272 0x16c42e083c50cfa)) (q (w 0x16600186d30b5a 0x16e460885711e5 0x17623884790f4d 0x27cc509852f0e16) (w 0x1e600186d30b62 0x206555802711e5 0xa041c0f500f1 0x14c07840878bc2))) (q (q (w 0x16c41ea83c5009a 0x21c00180f500b2 0xcf42f0404d867a 0x13404140538006) (w 0x1702007c00f0056 0x19f418283fb0e7e 0x166452788248057 0x20e76b8002809b)) (q (w 0x14ac29084710625 0xf1402b40878e16 0xc02c85b107aa 0xc369802a80af) (w 0x3e00788bc8057 0x166007806d107d 0x16c2036c77100f1 0x1b4001805700d6)))) (q (q (q (w 0x228202bc7711086 0x228c43188b91a26 0x33c2c28b6313f6 0xc02c800f00ae) (w 0x228c3fd80a080d7 0x33c35c893080db 0x122c43140798006 0x22e45c88a30ff6)) (q (w 0x4035806d00f2 0x3c02c805713f6 0x5d4657863280d7 0x22e44508283071a) (w 0x2ac45187fb10c6 0x27ec067858516c6 0xc007805900ae 0x844fd808a80db))) (q (q (w 0x15c035806d1176 0x3c079800f00b2 0x741a680fc801f 0x184406c84f3026e) (w 0x18746a6842f0a3e 0x1904001401d992e 0x15e1ed80028043 0xa02cc5af0005)) (q (w 0x1934001406b878a 0x1e6328800280db 0xf0a045c6430005 0x16c40014093800a) (w 0x26631d8002812b 0xa04dc6350005 0x142df409f880e 0x28e68c80028143)))))) (q (q (q (q (q (w 0xa052cb8f0005 0x27cc00140a793a2 0x2c67918002815f 0xa05acbd50005) (w 0x104400140b99426 0x2fe0028820817b 0xa063d0110005 0x18c00140c98922)) (q (w 0x16002895280c7 0xa06ac9030005 0x291c00140d986ba 0x376322800281b7) (w 0xa06fc8cb0005 0x1f4c00140e18b42 0x39e46e800281c7 0xa076c9d50005))) (q (q (w 0x1e7400140f1899a 0xe31e800281e7 0x31a07acc91001d 0x32b41ef88650af2) (w 0xae416582e910ce 0x1460288008818f 0x31c48b8b4b16b5 0x8fa063c2b90db6)) (q (w 0x97c038825900be 0x22dc16c85c90d12 0xae436d852f03a2 0x7202fc05900d6) (w 0x200c46088e30092 0x17c2f980a11a8a 0x147c45385fd07aa 0x2dfc70d860d09fe)))) (q (q (q (w 0x1bbc5b180ab0e32 0x1dc400080c71876 0x17e06680a8803b 0xae402f801d059d) (w 0x763b880510102 0x16c6568e3911ad 0x7c01a88f280b7 0x14400e80c703d6)) (q (w 0x1a403f401d8ee2 0x14840eb84c101d6 0x1a2400882c5013a 0x2bc0ef8a3d0102) (w 0x7843b882b90db6 0x4c34482c4803f 0x16c27f8d950436 0x7c7b7833d16fe))) (q (q (w 0x1b6c00e81e10372 0x4e4f580510572 0x16200ec18b10cd 0x7e058852f00f2) (w 0xda02dc05f20fd 0x11c448b40038006 0x28f400f40798e16 0xdac542883880ff)) (q (w 0xb1434282210e1a 0x4405885270d8e 0x7840dc80790db6 0x2dc416240118572) (w 0x20400887090d06 0x78403f802b0db6 0x210a008c2b900f2 0x1fc442c85ef0716))))) (q (q (q (q (w 0xbd423e8011007e 0x1e40f0807f0056 0x27ac009805b0572 0x4e08a8cce8023) (w 0x27ac440893b11ee 0xa02dc2f5007f 0x129c42e400393d6 0xac03c80031342)) (q (w 0x27ac47b805b0572 0xe00780f50022 0xf5423789890f4d 0x196430181390b82) (w 0xc404a803700d6 0x19c62186e10002 0x3e3668a3712d2 0x17c469540038006))) (q (q (w 0xea424c8a4e8023 0x38406c85990e52 0x2c202dc0e100b2 0x25401b80991baa) (w 0x17405840798006 0x36401b80950132 0x1fe452807880bb 0x26415c85930b35)) (q (w 0x1b6c06c803700da 0xbd46b18868813b 0x237c48c833b0302 0x6649080190012) (w 0x10a054cc9100fd 0x2a446f80438672 0x2484422807f0032 0x4447d401980f2)))) (q (q (q (w 0x182a054c3a10746 0xdc46f806d0132 0x1e403f85931922 0x34ac43440198032) (w 0xac47d82f500f6 0x21141d083a30572 0x6403f8003123a 0x3c001c07f013a)) (q (w 0x27ac00186cd00ba 0x14ac290857e8007 0x2d4001807e801f 0x661d780588007) (w 0x252015c19b1075 0x1b6008805d875e 0x1e673580a311e1 0x281c250407b8a3a))) (q (q (w 0x1942b0800c80ff 0x39401180b30646 0x1b5415d835b0e1a 0x8e17d811e801b) (w 0x196062879f09d1 0x34945d08611107e 0x56c64888af0a3a 0xc3778e9918f6)) (q (w 0x184431080648133 0x30bc63d8ba102b6 0x196001851d0dde 0x2764ff83910159) (w 0x327c66d84530d31 0xc2e986650306 0x2ae66486248147 0x9600184050049))))))) (q (q (q (q (q (q (w 0x2b65d08d5f16fd 0xc03e86b50bb9 0x2c6058805880fb 0x36c37540b381ce) (w 0x41d2063c0d91baa 0x9fc0ad84df0956 0x30bc63d8ba104da 0xc31186ef06de)) (q (w 0x3860bf8c8c819b 0x20c01982010d15 0x2a442240338006 0xbc3f3880e81cb) (w 0x3dc2016c003005a 0x1f40238c7d0b06 0x199464f83cd1c02 0x1ce2017c0030092))) (q (q (w 0x13c19f845f034e 0x24a023c3f113a6 0x13e68a87610f5e 0x24e43e80731101) (w 0x39e4be807312f1 0xb4c15f801501a1 0x5638980cb0596 0x33c59382bd01d9)) (q (w 0x22cc04a80b50752 0x5400bc2fb002e 0x32e7268058802b 0x1e616880bb00f1) (w 0x3464508e6f1615 0x22a400a8b69107e 0x545b48022802b 0x15c04e8046802b)))) (q (q (q (w 0x276401986a48047 0x228419a87190c1a 0x218c7a482f90552 0x22ba019c87d0dde) (w 0x20fc17c80651aa6 0x5c019801510c6 0x14e426084b6802f 0x166439b88b118fe)) (q (w 0x2fc4578005079a 0x349c2178d4d0c3a 0x132c01188a1066a 0x1bbc1eb805707e2) (w 0x22a400b80e50bb6 0x1600180151172 0x2c1c12581730955 0x72c28f83c90186))) (q (q (w 0x2b2c71e8e1b039a 0x1419e8901015a 0x39445487fb107e 0xc00b86ef0bb6) (w 0x13dc05a400580aa 0x1600282fb002a 0x21dc35e84c51891 0x130406480e9015e)) (q (w 0x22c405c80991a42 0x31ec29c802f019a 0xf5c45487fb107e 0x142eb80150dde) (w 0x19a00ac003002e 0x1400a88bb006a 0x29c45e4005843a 0x1c9200ac0051172))))) (q (q (q (q (w 0x22f406c802901c6 0x5433280050ba6 0x311407740178006 0x3c6c4318c4904f2) (w 0x175406c89ab01b6 0x22ec45488bd00ce 0x543328005002e 0x1dc5b240058006)) (q (w 0xaa417c820705f2 0xf5c08680ca802b 0x15c1f882430006 0x8e02e8314802f) (w 0x23c42b80151171 0x144318f491142 0x22a45b480d0802b 0xce02e8fdc8053))) (q (q (w 0x4cc00680479162 0xa400280490bb2 0xc41f80151152 0x22c400c8fdc801b) (w 0x22a40028057002e 0x1c07d40178006 0x31428e8d590906 0x312200cc0490082)) (q (w 0x14ac02c808b0136 0x27fc51f40418e9a 0x197c340815700fa 0x43445888b91152) (w 0x176001800507ae 0x22c04d852b1891 0x21c40cf86a903ea 0x10400283650e42)))) (q (q (q (w 0xe4c1d7844500ba 0x43445883cd1fba 0x5c0dd8019115e 0x22e4014800d1142) (w 0x1242ec800507ae 0xc00a88a9107e 0x43469388ae801b 0x1409988a107ae)) (q (w 0x20fc00a800d0046 0x176402380031152 0x22a441f80150092 0x16dc03640178006) (w 0x5c13c853f1946 0x176400a8049001a 0x3600188a9107e 0x2cdc3608b3b10c5))) (q (q (w 0x312445780ef004a 0x1c9c06d8f1b1e2e 0x20fc45e80d9014e 0x874002800d1152) (w 0x5629084fc801b 0x36c78d80251891 0x317401880d90e4e 0x5e002800d1176)) (q (w 0x234458879f0e21 0x5c45e8eab103e 0x154454883f05fa 0x6c00680051176) (w 0x1c434540059922 0x20c352800d88c2 0x2f404f829f00d6 0x3dbc00bc00300ae)))))) (q (q (q (q (q (w 0x640ec88668033 0x143b880010dc2 0x6600287711556 0x6400dc0a711ed) (w 0x41cc5434023800a 0x34c826833f117a 0xe1405d805f01f2 0x29c00281eb031e)) (q (w 0x4c4404017802e 0x4370805b1276 0x1dc400c8023002e 0x3f5c4404013800a) (w 0x14141d88570804b 0x21b4135827b1f92 0x3f5c5a287f510d2 0x14b4292852f0be6))) (q (q (w 0x9419b818f09fe 0x8c00c8771002e 0x36406a80050026 0x8c00b8013004a) (w 0x4e00287710032 0x5e8458eb500bd 0x4c039805111ed 0x144514019800a)) (q (w 0x6402180088047 0x22f41748016804b 0x140098073004a 0x24c08a804c802f) (w 0x6400b8025012e 0x4e346801300e6 0x2f4352841f0019 0xc02b809f053e)))) (q (q (q (w 0x17fc15d8078801b 0x1428787131a96 0x4c3888083001a 0xac59b88f8801b) (w 0x4c3888771001a 0x29c235400d800a 0x360028013001a 0x73c00bc005035d)) (q (w 0x7341a740198026 0x1cdc2dd873902b6 0x226c05086b50cd6 0x1d45d08483067a) (w 0x147440488f10496 0x6401585db018a 0x200c00689230dde 0x4c38881cf11be))) (q (q (w 0xc3b880010d1a 0x14040400d800a 0x6606f846a8027 0x238c2ca802f11d5) (w 0x228c2e9880307ae 0x14e400180050002 0x23dc377801318f6 0xc00288f300b6)) (q (w 0x1942298ea08027 0x4c38880190006 0x200c479801710ce 0x14006877111be) (w 0x2447a587fa8027 0x188464f86331c36 0xd2438c82870c22 0xcec1c68345068e))))) (q (q (q (q (w 0x174c33286ef1d32 0x6600280030002 0x5ac02d8c3d1811 0x3444380190006) (w 0x143b880130302 0x2d8c37c805e8033 0x99c306834511ae 0xcec1c68719070e)) (q (w 0x1402d89a10dde 0x183437c801c804b 0x1c64133828310ca 0x3a6419d838d068a) (w 0x9400c86e10dde 0x4c3b8816b0302 0xc0028001001a 0x7401f88bc803b))) (q (q (w 0x4c0b5801900b6 0x1400086e10ee2 0x1994071878e8027 0xc00280010ba6) (w 0x120c28484f28033 0xc22a80890f8a 0x1c0e68412803b 0x7457d8d5919ee)) (q (w 0x1a6434b80ab0c26 0x314270824b10f6 0x23dc05180190e22 0x5c43380351106) (w 0x200c47986650ba6 0x343b8800111be 0x600280030026 0x1443e88830719)))) (q (q (q (w 0x40c083371422 0x143b8800d0026 0x1400488f28003 0x23cc029801a800f) (w 0x302006c007000a 0x23aa009c0050002 0x4c4338049014a 0x238c00083d7021a)) (q (w 0x5e00180051086 0x11c4663805f0941 0x22c04d852f0e16 0x441d7801700de) (w 0x228c36b801310ce 0x238c08688eb079a 0x210c000800d07ae 0x144798c4311ea))) (q (q (w 0xebc538400d8006 0x23dc01080c500b2 0x1c0068711121a 0x5e00288f31086) (w 0x16e42de824f0891 0x3ec07c83dd02e6 0x1ad427984bf01a6 0x120c316861908c6)) (q (w 0x1404070848900ea 0x2cfc45f82090daa 0x147447c83d70bb2 0x1c4400b8923018a) (w 0x237c0008007001a 0x310c47a88431006 0x23da003c0050006 0x14006c05b004e)))))))) (q (q (q (q (q (q (w 0x1b5c15c8254802f 0x30ac47b80d90046 0x1a00bc005002e 0x360028843001a) (w 0xc29b81bb0f7d 0x23041b581688033 0x23ac4d980d70032 0x26d4346880311be)) (q (w 0x23dc06c8183007a 0xc15c86d71856 0x18407e4019800a 0xf5c4718b0b0092) (w 0x8c36b801908de 0x60c00b8867001a 0x1442180070002 0x15441b4400d8006))) (q (q (w 0x2cac63980f90016 0x31429989b50a22 0x400687110306 0x1c2e9884311be) (w 0x140018c4311ea 0x43400988a28017 0x14005800107ae 0xcc475400d8006)) (q (w 0xf5c471810d0092 0x210c000800d10ce 0x310c47a80070ba6 0x1e00280030016) (w 0x1c38880c500f5 0x2c08080051086 0x2c079400d800a 0x34062806311ee)))) (q (q (q (w 0x1442180070e22 0x10d2005c385000f 0xc35786f5128e 0xb2c3d19072801b) (w 0xc9c02d893b05a2 0x2202009c0071556 0x41cc7df4017818e 0x99c00583df117a)) (q (w 0x2aac00b8337168a 0x2e00380131fae 0x2c0108dc10161 0x3f5c5a9887d0106) (w 0x2e00380010026 0x40f4420833f03f1 0x2174003800116d2 0x173a009c00b00b6))) (q (q (w 0x9ac13d84470072 0xe342b8904d0de2 0x145c4248b671c3a 0x2c3f888450312) (w 0x5e0038013066e 0x2d1413e808510b1 0x21740038013066e 0x282005c00b002e)) (q (w 0x1d8c458801392c2 0x187445289c10a3e 0x7e445488a106ea 0xe341eb810d0096) (w 0xcec70d818119b6 0x2c0008c6b067e 0x7e200bc003000e 0x16ea00cc0070002))))) (q (q (q (q (w 0x147c3ad84370396 0x187406b85f50872 0x222c01e828106ea 0x23ec43688c7125e) (w 0x91c70d8cdb0002 0xcec0c0838d18d6 0x6e0018801000e 0x2704319851f0025)) (q (w 0x219443a83750c3a 0xc19d8e1b10d2 0x4c3d182d08027 0x91c00b80190036) (w 0xe346358cdb067e 0x1c0c083270676 0x400583d7021a 0x12c45e40138006))) (q (q (w 0x41eb810d000e 0xc02d800b0026 0x41b58018802f 0x3f743d583e68037) (w 0xe3465782811962 0x358c02483cd0bb2 0x6c46d832d0006 0x25f400b8881117a)) (q (w 0x24ec41983d7021a 0x604000805b0026 0x4e00180070016 0x4436804b1151) (w 0x1f2c4584017800e 0x197c30687190d5e 0x14bc295874d006e 0x99c025808301e2)))) (q (q (q (w 0x5c635833f071a 0x284443e800102ca 0x6040098337055e 0x14001800b000e) (w 0x1c345428a40802f 0x6e00180010dae 0x21947ad8cb109a1 0x5c43488630036)) (q (w 0x336c70d8165067e 0x21f4135827b18d6 0x2c0008a11071a 0xcdc0c082af064e) (w 0x5e00280070026 0x604508854b10f9 0xf5c086804b066e 0x5c005800103d6))) (q (q (w 0x6e00180070026 0xb401e80d7009d 0x2a400883930816 0xc1e680490bb6) (w 0xf5c04b810d01ce 0x129c00d809304ea 0x604005847d0002 0xc00b80070026)) (q (w 0x1c025883e8023 0xc00083d7021a 0x2fc00c80b68027 0x21141c38d63067e) (w 0xf340d8837f1c36 0x41eb810d10a2 0x21242ec80131076 0x440058465000e)))))) (q (q (q (q (w 0x7340d940178006 0x1abc37887cb07e6 0xc1e685d9017e 0x642c186328033) (w 0x20ec50e801702ea 0x43442883cd0026 0x41eb88491c36 0x6c41bf87f1108a)) (q (w 0x1c005801108ca 0x402540138006 0x94403e4017800e 0x1c6c28f877d024e) (w 0x404c50e8175001a 0x20fc00b883b09aa 0x4342ec88511c36 0x4c71e83d71092))) (q (q (w 0x11943f888450002 0x4400581b106fe 0xe05a8003000e 0x19c0018009133d) (w 0x269428b89391656 0x1c0b5818100b6 0x2600180670076 0x2a02006c0030231)) (q (w 0x1b5c193806b008a 0xec003816b1176 0x46000800300ce 0x4406e810f00fd) (w 0xec0b5806707be 0x4600480070006 0x11400f8679042d 0x15c00880af010e)))) (q (q (q (w 0x2445d86d7064e 0x19c01d800702d6 0x2600280010006 0x322c0048d45133d) (w 0x16c4d2833b001a 0x1c033803b02d6 0x183448540098006 0x19a2006c007006e)) (q (w 0x2c0b58001032a 0x11aa008c005000e 0x140058011001a 0x1a40ae81a08017) (w 0xb4404a8497001e 0x11c42958521002a 0xc9c04180b30e16 0x4001899f000e))) (q (q (w 0xce466080050016 0x139a002c009000e 0x16002800b0002 0x2c00184e710b5) (w 0x59a002c0050002 0x2c00280030002 0x6005800109ce 0x11943b386d10011)) (q (w 0xc003816b0e22 0xb42000c0010016 0x2d400080cf1aaa 0x0) (w 0x0 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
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
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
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
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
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
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h27 h28 h44 h58 h59 h64 h66 h82 h90 h94 h100 h113 h116 h122 h128 h188
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2478501 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3908,(R u1 Z6 1),(R u1 Z6 1)⟩,(R (R Z1019 u82 82) u116 116),(R u101 Z1898 101),(R Z2722 u181 181)⟩,⟨⟨Z334,Z3997,Z334,Z334⟩,Z1199,(R (R (R Z2138 u44 44) u58 58) u170 170),Z2841⟩,⟨⟨Z573,Z4083,Z573,Z573⟩,(R u90 Z1435 90),Z2330,(R u121 Z3132 121)⟩,⟨⟨(R u14 Z770 14),Z4147,(R u14 Z770 14),(R u14 Z770 14)⟩,Z1609,Z2476,Z3425⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3926,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1073 u69 69),(R u101 Z1933 101),Z2767⟩,⟨⟨(R u1 Z389 1),(R Z4034 u27 27),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1222,(R Z2168 u122 122),Z2901⟩,⟨⟨Z644,Z4099,Z644,Z644⟩,(R Z1495 u94 94),Z2356,Z3192⟩,⟨⟨(R Z805 u78 78),Z4163,(R Z805 u78 78),(R Z805 u78 78)⟩,(R u37 (R u1 Z1666 1) 37),Z2560,Z3609⟩⟩,⟨⟨⟨Z157,Z3944,Z157,Z157⟩,(R (R Z1127 u82 82) u94 94),(R u101 (R u71 Z1999 71) 101),Z2790⟩,⟨⟨(R u14 Z447 14),Z4050,(R u14 Z447 14),(R u14 Z447 14)⟩,(R u121 Z1274 121),Z2250,(R u121 Z2938 121)⟩,⟨⟨(R (R u14 Z673 14) u142 142),Z4115,(R (R u14 Z673 14) u142 142),(R (R u14 Z673 14) u142 142)⟩,Z1555,Z2388,Z3255⟩,⟨Z876,Z1735,(R (R Z2641 u113 113) u116 116),Z3670⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3980,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u71 Z1172 71),(R Z2059 u100 100),Z2807⟩,⟨⟨Z523,Z4066,Z523,Z523⟩,Z1391,(R u37 Z2281 37),Z3052⟩,⟨⟨(R u71 Z739 71),Z4131,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1586,Z2427,Z3327⟩,⟨Z958,Z1834,Z2659,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3912,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1023,Z1905,(R u101 Z2742 101)⟩,⟨⟨(R u7 Z342 7),Z4002,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1203,(R (R (R Z2143 u44 44) u58 58) u170 170),Z2856⟩,⟨⟨Z588,Z4087,Z588,Z588⟩,Z1439,(R u14 Z2336 14),(R u121 Z3142 121)⟩,⟨⟨(R u14 Z774 14),Z4151,(R u14 Z774 14),(R u14 Z774 14)⟩,(R (R Z1630 u64 64) u160 160),(R Z2485 u128 128),Z3446⟩⟩,⟨⟨⟨Z88,Z3930,Z88,Z88⟩,Z1082,(R u101 Z1937 101),Z2771⟩,⟨⟨(R u1 Z398 1),(R (R Z4038 u27 27) u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1226,Z2188,(R Z2909 u128 128)⟩,⟨⟨(R Z651 u69 69),(R Z4103 u100 100),(R Z651 u69 69),(R Z651 u69 69)⟩,Z1499,Z2367,(R (R Z3209 u94 94) u122 122)⟩,⟨⟨Z811,Z4167,Z811,Z811⟩,(R u101 (R u65 Z1692 65) 101),(R (R Z2567 u58 58) u178 178),Z3632⟩⟩,⟨⟨⟨Z161,(R Z3948 u100 100),Z161,Z161⟩,(R u7 Z1139 7),Z2023,Z2794⟩,⟨⟨(R u14 Z458 14),Z4054,(R u14 Z458 14),(R u14 Z458 14)⟩,(R u121 Z1280 121),Z2256,(R (R u121 (R Z2945 u113 113) 121) u122 122)⟩,⟨⟨(R (R u14 Z677 14) u142 142),Z4119,(R (R u14 Z677 14) u142 142),(R (R u14 Z677 14) u142 142)⟩,Z1563,Z2395,(R Z3259 u128 128)⟩,⟨Z917,(R (R Z1761 u66 66) u100 100),(R Z2646 u113 113),Z3696⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3985,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1183,(R u57 Z2074 57),Z2815⟩,⟨⟨Z535,Z4070,Z535,Z535⟩,(R u90 Z1422 90),(R Z2299 u173 173),(R (R Z3102 u116 116) u122 122)⟩,⟨⟨(R u71 Z746 71),Z4135,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1591,Z2435,Z3353⟩,⟨Z969,(R (R Z1844 u44 44) u164 164),Z2663,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3916 u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1050,(R u37 Z1909 37),Z2755⟩,⟨⟨(R u71 Z364 71),Z4008,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1210,Z2152,Z2863⟩,⟨⟨Z597,Z4091,Z597,Z597⟩,Z1459,(R u14 Z2342 14),(R u121 Z3150 121)⟩,⟨⟨Z778,Z4155,Z778,Z778⟩,Z1649,(R u57 Z2493 57),Z3506⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3934,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1091,(R u101 Z1941 101),Z2777⟩,⟨⟨(R u65 Z418 65),(R Z4042 u27 27),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1233,(R (R (R Z2195 u44 44) u59 59) u171 171),(R u57 Z2924 57)⟩,⟨⟨(R u14 Z661 14),(R Z4107 u100 100),(R u14 Z661 14),(R u14 Z661 14)⟩,(R u14 Z1508 14),(R Z2377 u78 78),Z3226⟩,⟨(R u1 Z825 1),Z1723,(R (R (R (R Z2591 u82 82) u113 113) u116 116) u122 122),Z3644⟩⟩,⟨⟨⟨Z184,Z3952,Z184,Z184⟩,(R u7 Z1149 7),Z2030,Z2798⟩,⟨⟨(R (R Z488 u66 66) u78 78),Z4058,(R (R Z488 u66 66) u78 78),(R (R Z488 u66 66) u78 78)⟩,(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),Z2265,(R u121 Z3029 121)⟩,⟨⟨(R u7 Z713 7),Z4123,(R u7 Z713 7),(R u7 Z713 7)⟩,(R Z1578 u27 27),Z2408,Z3263⟩,⟨(R Z942 u27 27),Z1788,Z2651,Z3756⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3989,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1189,(R u121 Z2096 121),Z2829⟩,⟨⟨Z544,Z4074,Z544,Z544⟩,Z1426,(R u101 Z2311 101),(R u57 Z3110 57)⟩,⟨⟨Z758,Z4139,Z758,Z758⟩,Z1597,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3380⟩,⟨Z982,(R u37 Z1885 37),Z2667,Z3895⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3922,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1058,(R u37 Z1913 37),Z2762⟩,⟨⟨(R u71 Z368 71),Z4013,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1217,Z2161,(R (R Z2884 u64 64) u184 184)⟩,⟨⟨(R u14 Z605 14),Z4095,(R u14 Z605 14),(R u14 Z605 14)⟩,(R Z1471 u157 157),Z2346,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨⟨Z801,Z4159,Z801,Z801⟩,(R (R Z1656 u94 94) u128 128),(R u57 Z2506 57),Z3551⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3938,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1106,(R u37 (R u7 Z1973 7) 37),Z2783⟩,⟨⟨Z436,(R Z4046 u27 27),Z436,Z436⟩,(R u121 (R u90 Z1265 90) 121),Z2219,(R u57 Z2928 57)⟩,⟨⟨(R u14 Z667 14),(R Z4111 u100 100),(R u14 Z667 14),(R u14 Z667 14)⟩,Z1515,Z2382,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R (R Z859 u82 82) u113 113),Z1728,(R (R Z2615 u59 59) u179 179),Z3663⟩⟩,⟨⟨⟨(R u14 Z264 14),Z3956,(R u14 Z264 14),(R u14 Z264 14)⟩,(R u71 Z1165 71),Z2035,Z2803⟩,⟨⟨Z500,Z4062,Z500,Z500⟩,Z1375,(R Z2274 u100 100),(R u121 Z3039 121)⟩,⟨⟨(R u7 Z723 7),Z4127,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1582,Z2414,Z3320⟩,⟨Z948,Z1817,Z2655,Z3811⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3993,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1195,(R u121 Z2109 121),Z2834⟩,⟨⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z4078,(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,(R u90 Z1431 90),(R u101 Z2320 101),(R u57 Z3117 57)⟩,⟨⟨Z764,Z4143,Z764,Z764⟩,Z1604,Z2466,Z3386⟩,⟨(R (R Z996 u28 28) u148 148),(R u101 Z1891 101),(R u37 Z2710 37),Z3902⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3909,(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R Z1020 u82 82) u116 116),(R u101 Z1899 101),(R u101 Z2729 101)⟩,⟨⟨(R u7 Z335 7),Z3998,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1200,(R (R (R Z2140 u44 44) u58 58) u170 170),Z2843⟩,⟨⟨Z577,Z4084,Z577,Z577⟩,(R u90 Z1436 90),Z2332,(R u121 Z3136 121)⟩,⟨⟨(R u14 Z771 14),Z4148,(R u14 Z771 14),(R u14 Z771 14)⟩,(R (R Z1627 u28 28) u160 160),(R Z2482 u128 128),Z3427⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3927,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1075 u69 69),(R u101 Z1934 101),Z2768⟩,⟨⟨(R u1 Z392 1),(R Z4035 u27 27),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1223,(R Z2169 u122 122),(R (R Z2906 u116 116) u128 128)⟩,⟨⟨(R (R Z646 u69 69) u78 78),Z4100,(R (R Z646 u69 69) u78 78),(R (R Z646 u69 69) u78 78)⟩,(R Z1496 u94 94),Z2358,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨(R Z806 u78 78),Z4164,(R Z806 u78 78),(R Z806 u78 78)⟩,(R u37 (R u1 Z1672 1) 37),(R (R Z2562 u58 58) u178 178),Z3610⟩⟩,⟨⟨⟨Z158,Z3945,Z158,Z158⟩,(R (R Z1128 u82 82) u94 94),(R u101 (R u71 Z2000 71) 101),Z2791⟩,⟨⟨(R u14 Z451 14),Z4051,(R u14 Z451 14),(R u14 Z451 14)⟩,(R u121 Z1276 121),Z2252,(R u121 Z2940 121)⟩,⟨⟨(R (R u14 Z674 14) u142 142),Z4116,(R (R u14 Z674 14) u142 142),(R (R u14 Z674 14) u142 142)⟩,Z1556,Z2389,Z3256⟩,⟨Z877,Z1737,(R (R Z2642 u113 113) u116 116),Z3689⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z3982 u27 27),(R u7 Z306 7),(R u7 Z306 7)⟩,(R u71 Z1174 71),Z2064,Z2808⟩,⟨⟨Z525,(R Z4067 u100 100),Z525,Z525⟩,Z1392,(R u37 Z2284 37),(R (R (R Z3099 u116 116) u122 122) u128 128)⟩,⟨⟨(R u71 Z740 71),Z4132,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1588,Z2430,Z3328⟩,⟨Z961,(R (R Z1839 u44 44) u164 164),Z2660,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3913,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1028,(R u37 Z1906 37),(R Z2748 u113 113)⟩,⟨⟨(R u7 Z343 7),Z4004,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1205,Z2145,Z2858⟩,⟨⟨Z593,Z4088,Z593,Z593⟩,Z1440,(R u14 Z2339 14),(R u121 Z3143 121)⟩,⟨⟨Z775,Z4152,Z775,Z775⟩,(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z2486 u128 128),Z3500⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3931,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1087,(R u101 Z1938 101),Z2772⟩,⟨⟨(R u1 Z402 1),(R Z4039 u27 27),(R u1 Z402 1),(R u1 Z402 1)⟩,Z1227,(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R Z2910 u116 116) u128 128)⟩,⟨⟨(R u14 Z653 14),(R Z4104 u100 100),(R u14 Z653 14),(R u14 Z653 14)⟩,Z1502,Z2369,(R (R (R Z3210 u94 94) u122 122) u128 128)⟩,⟨(R u1 Z814 1),(R u101 (R u65 Z1698 65) 101),(R (R (R Z2588 u113 113) u116 116) u122 122),Z3633⟩⟩,⟨⟨⟨Z162,Z3949,Z162,Z162⟩,(R u7 Z1145 7),Z2025,Z2795⟩,⟨⟨(R u90 Z469 90),Z4055,(R u90 Z469 90),(R u90 Z469 90)⟩,(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),Z2259,(R u121 Z3026 121)⟩,⟨⟨(R (R u14 Z678 14) u142 142),Z4120,(R (R u14 Z678 14) u142 142),(R (R u14 Z678 14) u142 142)⟩,Z1568,Z2401,(R Z3260 u128 128)⟩,⟨Z921,Z1765,Z2648,Z3752⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3986,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1184,(R u57 Z2076 57),Z2817⟩,⟨⟨Z538,Z4071,Z538,Z538⟩,(R u90 Z1423 90),(R u101 Z2304 101),(R (R (R Z3104 u116 116) u122 122) u128 128)⟩,⟨⟨(R u71 Z748 71),Z4136,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1592,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3359⟩,⟨Z970,(R u37 Z1873 37),Z2664,Z3854⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z3919,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,Z1051,(R u37 Z1910 37),Z2757⟩,⟨⟨(R u71 Z365 71),Z4009,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1212,Z2154,Z2869⟩,⟨⟨Z598,Z4092,Z598,Z598⟩,(R Z1468 u157 157),Z2343,Z3158⟩,⟨⟨Z790,Z4156,Z790,Z790⟩,(R Z1653 u94 94),(R u57 Z2497 57),Z3519⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3935,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1094,Z1958,Z2778⟩,⟨⟨(R u65 Z424 65),(R Z4043 u27 27),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u57 Z1253 57),Z2201,(R u57 Z2925 57)⟩,⟨⟨(R u14 Z663 14),(R Z4108 u100 100),(R u14 Z663 14),(R u14 Z663 14)⟩,Z1509,(R Z2378 u78 78),Z3227⟩,⟨(R Z833 u145 145),Z1724,(R (R (R Z2592 u82 82) u113 113) u122 122),Z3645⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),Z3953,(R (R Z189 u66 66) u100 100),(R (R Z189 u66 66) u100 100)⟩,(R u71 Z1158 71),Z2031,Z2799⟩,⟨⟨Z493,Z4059,Z493,Z493⟩,(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),Z2268,(R u121 Z3036 121)⟩,⟨⟨(R u7 Z714 7),Z4124,(R u7 Z714 7),(R u7 Z714 7)⟩,(R Z1579 u27 27),Z2409,Z3317⟩,⟨(R Z943 u27 27),Z1791,Z2652,Z3757⟩⟩,⟨⟨⟨(R u71 Z322 71),Z3990,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1191,(R u121 Z2100 121),Z2830⟩,⟨⟨Z545,Z4075,Z545,Z545⟩,Z1427,(R u101 Z2313 101),(R u57 Z3111 57)⟩,⟨⟨(R u14 Z759 14),Z4140,(R u14 Z759 14),(R u14 Z759 14)⟩,Z1598,Z2462,Z3382⟩,⟨(R (R Z992 u28 28) u148 148),(R u37 (R Z1888 u5 5) 37),Z2700,Z3896⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3923,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1060,(R u37 Z1915 37),Z2764⟩,⟨⟨(R u71 Z369 71),Z4014,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1219,(R Z2164 u122 122),(R (R Z2885 u64 64) u184 184)⟩,⟨⟨(R u14 Z609 14),Z4096,(R u14 Z609 14),(R u14 Z609 14)⟩,(R Z1472 u157 157),(R u14 Z2347 14),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨⟨Z802,Z4160,Z802,Z802⟩,(R Z1657 u128 128),Z2511,Z3555⟩⟩,⟨⟨⟨Z141,Z3940,Z141,Z141⟩,(R (R Z1123 u82 82) u94 94),(R u37 (R u7 Z1974 7) 37),Z2784⟩,⟨⟨Z440,(R Z4047 u27 27),Z440,Z440⟩,(R u121 (R u90 Z1268 90) 121),Z2220,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R u14 Z668 14),(R Z4112 u100 100),(R u14 Z668 14),(R u14 Z668 14)⟩,(R u14 Z1516 14),Z2383,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z865,Z1729,(R (R Z2616 u59 59) u179 179),Z3665⟩⟩,⟨⟨⟨(R u14 Z267 14),Z3957,(R u14 Z267 14),(R u14 Z267 14)⟩,(R u71 Z1167 71),Z2051,Z2804⟩,⟨⟨(R Z514 u27 27),Z4063,(R Z514 u27 27),(R Z514 u27 27)⟩,Z1388,(R Z2275 u100 100),(R u121 Z3040 121)⟩,⟨⟨(R u7 Z725 7),Z4128,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1583,Z2415,Z3321⟩,⟨Z950,Z1819,Z2656,Z3816⟩⟩,⟨⟨⟨(R u71 Z331 71),Z3994,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1196,Z2112,Z2836⟩,⟨⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R Z4079 u100 100),(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R Z570 u28 28) u44 44) u140 140)⟩,(R u90 Z1432 90),(R u101 Z2322 101),(R u57 Z3118 57)⟩,⟨⟨Z765,Z4144,Z765,Z765⟩,Z1605,Z2470,Z3388⟩,⟨Z1001,(R u101 Z1892 101),(R u37 Z2712 37),(R Z3905 u27 27)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3910,(R u1 Z17 1),(R u1 Z17 1)⟩,(R Z1021 u116 116),(R u101 Z1901 101),(R u101 Z2734 101)⟩,⟨⟨(R u7 Z340 7),(R Z4000 u27 27),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1201,(R (R (R Z2141 u44 44) u58 58) u170 170),Z2850⟩,⟨⟨Z578,Z4085,Z578,Z578⟩,Z1437,(R u14 Z2333 14),(R u121 Z3137 121)⟩,⟨⟨(R u14 Z772 14),Z4149,(R u14 Z772 14),(R u14 Z772 14)⟩,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2483,Z3430⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3928,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1076,(R u101 Z1935 101),Z2769⟩,⟨⟨(R u1 Z395 1),(R Z4036 u27 27),(R u1 Z395 1),(R u1 Z395 1)⟩,Z1224,Z2170,(R (R Z2907 u116 116) u128 128)⟩,⟨⟨(R (R Z647 u69 69) u78 78),Z4101,(R (R Z647 u69 69) u78 78),(R (R Z647 u69 69) u78 78)⟩,(R Z1497 u94 94),Z2361,(R (R (R Z3206 u94 94) u122 122) u128 128)⟩,⟨⟨(R Z807 u78 78),Z4165,(R Z807 u78 78),(R Z807 u78 78)⟩,(R u37 (R u1 Z1677 1) 37),(R (R Z2563 u58 58) u178 178),Z3611⟩⟩,⟨⟨⟨Z159,Z3946,Z159,Z159⟩,(R u7 Z1135 7),Z2011,Z2792⟩,⟨⟨(R u14 Z453 14),Z4052,(R u14 Z453 14),(R u14 Z453 14)⟩,(R u121 Z1277 121),Z2253,(R u121 Z2941 121)⟩,⟨⟨(R (R u14 Z675 14) u142 142),Z4117,(R (R u14 Z675 14) u142 142),(R (R u14 Z675 14) u142 142)⟩,Z1557,Z2392,Z3257⟩,⟨Z880,Z1755,(R (R Z2643 u113 113) u116 116),Z3690⟩⟩,⟨⟨⟨(R u7 Z311 7),Z3983,(R u7 Z311 7),(R u7 Z311 7)⟩,(R u71 Z1175 71),(R u57 Z2067 57),Z2811⟩,⟨⟨Z526,Z4068,Z526,Z526⟩,Z1393,(R u37 Z2291 37),(R (R (R Z3100 u116 116) u122 122) u128 128)⟩,⟨⟨(R u71 Z742 71),Z4133,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1589,Z2432,Z3351⟩,⟨Z964,(R (R Z1842 u44 44) u164 164),Z2661,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3914,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1032,(R u37 Z1907 37),Z2753⟩,⟨⟨(R u7 Z344 7),(R Z4005 u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1206,Z2147,Z2859⟩,⟨⟨Z595,Z4089,Z595,Z595⟩,Z1445,Z2340,(R u121 Z3144 121)⟩,⟨⟨Z776,Z4153,Z776,Z776⟩,(R (R (R Z1632 u28 28) u64 64) u160 160),(R Z2487 u128 128),Z3501⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3932,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1088,(R u101 Z1939 101),Z2773⟩,⟨⟨(R Z410 u137 137),(R Z4040 u27 27),(R Z410 u137 137),(R Z410 u137 137)⟩,Z1228,(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R Z2911 u116 116) u128 128)⟩,⟨⟨(R u14 Z656 14),(R Z4105 u100 100),(R u14 Z656 14),(R u14 Z656 14)⟩,(R u14 Z1503 14),Z2372,Z3211⟩,⟨(R u1 Z817 1),(R u101 (R u65 Z1703 65) 101),(R (R (R (R Z2589 u82 82) u113 113) u116 116) u122 122),Z3635⟩⟩,⟨⟨⟨Z163,Z3950,Z163,Z163⟩,(R u7 Z1146 7),Z2028,Z2796⟩,⟨⟨(R u90 Z476 90),Z4056,(R u90 Z476 90),(R u90 Z476 90)⟩,(R (R (R u90 Z1337 90) u94 94) u122 122),Z2261,(R u121 Z3027 121)⟩,⟨⟨Z705,Z4121,Z705,Z705⟩,Z1569,Z2404,(R Z3261 u128 128)⟩,⟨Z924,Z1773,Z2649,Z3753⟩⟩,⟨⟨⟨(R u71 Z319 71),(R Z3987 u100 100),(R u71 Z319 71),(R u71 Z319 71)⟩,Z1186,(R u57 Z2080 57),Z2821⟩,⟨⟨Z540,Z4072,Z540,Z540⟩,(R u90 Z1424 90),(R u101 Z2307 101),Z3105⟩,⟨⟨(R u71 Z749 71),Z4137,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1594,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3372⟩,⟨Z971,(R u37 Z1879 37),Z2665,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3920,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1054,(R u37 Z1911 37),Z2758⟩,⟨⟨(R u71 Z366 71),Z4010,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1213,Z2156,(R (R Z2880 u64 64) u184 184)⟩,⟨⟨Z599,Z4093,Z599,Z599⟩,(R Z1469 u157 157),(R u14 Z2344 14),Z3178⟩,⟨⟨Z791,Z4157,Z791,Z791⟩,(R (R Z1654 u94 94) u128 128),(R u57 Z2499 57),Z3545⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3936,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1100 u150 150),(R u37 (R u7 Z1962 7) 37),Z2780⟩,⟨⟨(R u65 Z430 65),(R Z4044 u27 27),(R u65 Z430 65),(R u65 Z430 65)⟩,(R u57 Z1254 57),Z2217,(R u57 Z2926 57)⟩,⟨⟨(R u14 Z664 14),(R Z4109 u100 100),(R u14 Z664 14),(R u14 Z664 14)⟩,(R u14 Z1510 14),(R Z2380 u78 78),Z3231⟩,⟨(R u65 Z849 65),Z1726,Z2594,Z3651⟩⟩,⟨⟨⟨Z247,Z3954,Z247,Z247⟩,(R u71 Z1161 71),Z2033,Z2801⟩,⟨⟨Z494,Z4060,Z494,Z494⟩,Z1372,(R Z2271 u100 100),(R u121 Z3037 121)⟩,⟨⟨(R u7 Z719 7),Z4125,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1580,Z2411,Z3318⟩,⟨Z945,(R Z1813 u100 100),Z2653,Z3767⟩⟩,⟨⟨⟨(R u71 Z327 71),Z3991,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1193,(R u121 Z2102 121),Z2832⟩,⟨⟨Z546,Z4076,Z546,Z546⟩,Z1428,(R u101 Z2316 101),(R u57 Z3112 57)⟩,⟨⟨(R u14 Z761 14),Z4141,(R u14 Z761 14),(R u14 Z761 14)⟩,Z1600,Z2463,Z3384⟩,⟨(R (R Z994 u28 28) u148 148),(R u101 Z1889 101),(R u37 Z2703 37),Z3899⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3924,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1067,(R Z1931 u166 166),Z2765⟩,⟨⟨(R u71 Z370 71),Z4015,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1220,(R Z2166 u122 122),Z2888⟩,⟨⟨(R Z625 u5 5),Z4097,(R Z625 u5 5),(R Z625 u5 5)⟩,(R Z1473 u157 157),(R u14 Z2348 14),(R (R Z3183 u58 58) u190 190)⟩,⟨⟨Z803,Z4161,Z803,Z803⟩,(R (R Z1658 u94 94) u128 128),Z2541,Z3557⟩⟩,⟨⟨⟨Z155,Z3941,Z155,Z155⟩,(R (R Z1124 u82 82) u94 94),(R u101 (R u71 Z1988 71) 101),Z2786⟩,⟨⟨(R u14 Z441 14),(R Z4048 u27 27),(R u14 Z441 14),(R u14 Z441 14)⟩,(R u121 (R u90 Z1270 90) 121),Z2221,(R u121 Z2935 121)⟩,⟨⟨(R u14 Z670 14),(R Z4113 u100 100),(R u14 Z670 14),(R u14 Z670 14)⟩,(R u14 Z1520 14),Z2385,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z868,Z1732,(R (R Z2618 u59 59) u179 179),Z3666⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3958,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u71 Z1169 71),Z2053,Z2805⟩,⟨⟨(R Z519 u27 27),Z4064,(R Z519 u27 27),(R Z519 u27 27)⟩,Z1389,Z2276,(R u121 Z3041 121)⟩,⟨⟨(R u71 Z733 71),Z4129,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1584,Z2418,Z3322⟩,⟨Z952,Z1822,Z2657,Z3817⟩⟩,⟨⟨⟨(R u71 Z332 71),Z3995,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1197,Z2117,Z2837⟩,⟨⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R Z4080 u100 100),(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,(R u90 Z1433 90),Z2325,(R u57 Z3123 57)⟩,⟨⟨Z768,Z4145,Z768,Z768⟩,Z1606,Z2472,Z3390⟩,⟨(R Z1017 u82 82),(R u101 Z1895 101),(R u37 Z2714 37),(R Z3906 u27 27)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3911,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R Z1022 u82 82) u116 116),(R u101 (R Z1904 u69 69) 101),(R u101 Z2736 101)⟩,⟨⟨(R u7 Z341 7),Z4001,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1202,(R (R Z2142 u58 58) u170 170),Z2855⟩,⟨⟨Z583,Z4086,Z583,Z583⟩,Z1438,Z2335,(R u121 Z3138 121)⟩,⟨⟨(R u14 Z773 14),Z4150,(R u14 Z773 14),(R u14 Z773 14)⟩,(R (R (R Z1629 u28 28) u64 64) u160 160),(R Z2484 u128 128),Z3443⟩⟩,⟨⟨⟨(R Z61 u130 130),Z3929,(R Z61 u130 130),(R Z61 u130 130)⟩,Z1080,(R u101 Z1936 101),Z2770⟩,⟨⟨(R u1 Z396 1),(R Z4037 u27 27),(R u1 Z396 1),(R u1 Z396 1)⟩,Z1225,Z2185,(R Z2908 u116 116)⟩,⟨⟨(R (R Z649 u69 69) u78 78),Z4102,(R (R Z649 u69 69) u78 78),(R (R Z649 u69 69) u78 78)⟩,(R Z1498 u94 94),Z2366,(R (R (R Z3207 u94 94) u122 122) u128 128)⟩,⟨⟨(R Z810 u78 78),Z4166,(R Z810 u78 78),(R Z810 u78 78)⟩,(R u37 (R u1 Z1678 1) 37),(R (R Z2565 u58 58) u178 178),Z3613⟩⟩,⟨⟨⟨Z160,Z3947,Z160,Z160⟩,(R u7 Z1137 7),Z2022,Z2793⟩,⟨⟨Z455,(R Z4053 u100 100),Z455,Z455⟩,(R u121 Z1279 121),Z2255,(R u121 Z2944 121)⟩,⟨⟨(R (R u14 Z676 14) u142 142),Z4118,(R (R u14 Z676 14) u142 142),(R (R u14 Z676 14) u142 142)⟩,Z1562,Z2394,(R Z3258 u128 128)⟩,⟨Z883,(R (R Z1760 u66 66) u100 100),(R (R Z2644 u113 113) u116 116),Z3691⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3984,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1182,(R u57 Z2070 57),Z2813⟩,⟨⟨Z529,Z4069,Z529,Z529⟩,(R u90 Z1421 90),(R u37 Z2294 37),(R (R Z3101 u122 122) u128 128)⟩,⟨⟨(R u71 Z745 71),Z4134,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1590,Z2434,Z3352⟩,⟨Z966,(R (R Z1843 u44 44) u164 164),Z2662,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3915 u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1046 u5 5),(R u37 Z1908 37),Z2754⟩,⟨⟨(R u71 Z362 71),Z4007,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1209,Z2150,Z2862⟩,⟨⟨Z596,Z4090,Z596,Z596⟩,Z1447,Z2341,(R u121 Z3149 121)⟩,⟨⟨Z777,Z4154,Z777,Z777⟩,Z1637,(R u57 Z2490 57),Z3505⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3933,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1089,(R u101 Z1940 101),Z2776⟩,⟨⟨(R u65 Z415 65),(R Z4041 u27 27),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1231,(R (R (R Z2194 u44 44) u59 59) u171 171),(R u57 Z2923 57)⟩,⟨⟨(R u14 Z659 14),(R Z4106 u100 100),(R u14 Z659 14),(R u14 Z659 14)⟩,Z1504,Z2376,Z3225⟩,⟨(R u1 Z819 1),Z1712,(R (R (R Z2590 u82 82) u113 113) u116 116),Z3641⟩⟩,⟨⟨⟨Z164,Z3951,Z164,Z164⟩,(R u7 Z1148 7),Z2029,Z2797⟩,⟨⟨(R u90 Z482 90),Z4057,(R u90 Z482 90),(R u90 Z482 90)⟩,(R (R u90 (R Z1338 u82 82) 90) u122 122),Z2262,(R u121 Z3028 121)⟩,⟨⟨(R u7 Z710 7),Z4122,(R u7 Z710 7),(R u7 Z710 7)⟩,(R Z1574 u27 27),Z2406,(R Z3262 u128 128)⟩,⟨(R Z938 u27 27),Z1787,Z2650,Z3754⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3988,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1187,(R u121 Z2093 121),Z2824⟩,⟨⟨Z541,Z4073,Z541,Z541⟩,Z1425,(R u101 Z2310 101),(R u57 Z3106 57)⟩,⟨⟨(R u71 Z751 71),Z4138,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1595,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3373⟩,⟨Z976,(R u37 Z1880 37),Z2666,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3921,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1056,(R u37 Z1912 37),Z2760⟩,⟨⟨(R u71 Z367 71),Z4012,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1215,Z2158,(R (R Z2881 u64 64) u184 184)⟩,⟨⟨(R u14 Z600 14),Z4094,(R u14 Z600 14),(R u14 Z600 14)⟩,(R Z1470 u157 157),(R u14 Z2345 14),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨⟨Z794,Z4158,Z794,Z794⟩,(R (R Z1655 u94 94) u128 128),(R u57 Z2503 57),Z3550⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3937,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1102 u150 150),(R u37 (R u7 Z1971 7) 37),Z2781⟩,⟨⟨(R u65 Z431 65),(R Z4045 u27 27),(R u65 Z431 65),(R u65 Z431 65)⟩,(R (R Z1256 u26 26) u27 27),Z2218,(R u57 Z2927 57)⟩,⟨⟨(R u14 Z665 14),(R Z4110 u100 100),(R u14 Z665 14),(R u14 Z665 14)⟩,(R u14 Z1514 14),(R Z2381 u78 78),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u65 Z851 65),Z1727,Z2613,Z3661⟩⟩,⟨⟨⟨(R u14 Z261 14),Z3955,(R u14 Z261 14),(R u14 Z261 14)⟩,(R u71 Z1163 71),Z2034,Z2802⟩,⟨⟨Z497,Z4061,Z497,Z497⟩,Z1374,(R Z2273 u100 100),(R u121 Z3038 121)⟩,⟨⟨(R u7 Z722 7),Z4126,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1581,Z2412,Z3319⟩,⟨Z947,(R Z1814 u100 100),Z2654,Z3810⟩⟩,⟨⟨⟨(R u71 Z328 71),Z3992,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1194,(R u121 Z2106 121),Z2833⟩,⟨⟨Z547,Z4077,Z547,Z547⟩,Z1429,(R u101 Z2317 101),(R u57 Z3116 57)⟩,⟨⟨(R u14 Z762 14),Z4142,(R u14 Z762 14),(R u14 Z762 14)⟩,Z1603,Z2465,Z3385⟩,⟨(R (R Z995 u28 28) u148 148),(R u101 Z1890 101),(R u37 Z2706 37),Z3900⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3925,(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z1072 u69 69),(R u101 Z1932 101),Z2766⟩,⟨⟨Z387,Z4016,Z387,Z387⟩,Z1221,(R Z2167 u122 122),Z2889⟩,⟨⟨Z641,Z4098,Z641,Z641⟩,(R Z1494 u94 94),(R u14 Z2349 14),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨⟨Z804,Z4162,Z804,Z804⟩,Z1659,Z2551,Z3608⟩⟩,⟨⟨⟨Z156,(R Z3943 u27 27),Z156,Z156⟩,(R Z1126 u94 94),(R u101 (R u71 Z1997 71) 101),Z2788⟩,⟨⟨Z444,(R Z4049 u27 27),Z444,Z444⟩,(R u121 (R u90 Z1271 90) 121),Z2222,(R u121 Z2937 121)⟩,⟨⟨(R u14 Z671 14),Z4114,(R u14 Z671 14),(R u14 Z671 14)⟩,Z1553,Z2386,Z3254⟩,⟨Z871,Z1734,(R (R Z2619 u59 59) u179 179),Z3668⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u69 69) u78 78),Z3959,(R (R (R Z295 u66 66) u69 69) u78 78),(R (R (R Z295 u66 66) u69 69) u78 78)⟩,(R u71 Z1171 71),Z2057,Z2806⟩,⟨⟨Z522,Z4065,Z522,Z522⟩,Z1390,(R u37 Z2278 37),Z3050⟩,⟨⟨(R u71 Z736 71),Z4130,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1585,Z2420,Z3324⟩,⟨Z954,Z1831,Z2658,Z3818⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z3996,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1198,Z2126,Z2839⟩,⟨⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z4082,(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,(R u90 Z1434 90),Z2329,(R u57 Z3124 57)⟩,⟨⟨(R u14 Z769 14),Z4146,(R u14 Z769 14),(R u14 Z769 14)⟩,Z1608,Z2474,Z3424⟩,⟨(R (R Z1018 u82 82) u116 116),(R u101 Z1896 101),(R u37 Z2716 37),Z3907⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
