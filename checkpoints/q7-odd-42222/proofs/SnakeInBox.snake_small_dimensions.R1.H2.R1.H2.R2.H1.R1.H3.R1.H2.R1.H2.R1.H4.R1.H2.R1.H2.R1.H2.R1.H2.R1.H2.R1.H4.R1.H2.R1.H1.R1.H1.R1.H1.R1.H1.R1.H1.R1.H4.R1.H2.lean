import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2296096 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 11274616839) (lf 57349) (lf 57349)) (lf 96768366002312) (lf 876635) (lf 69826438324327)) (node (node (lf 14027071633) (lf 123155772080156) (lf 14027071633) (lf 14027071633)) (lf 106114751766673) (lf 1531274456545771588) (lf 16980598971)) (node (node (lf 7969822190145161560200) (lf 138550679928886) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 101716973658265) (lf 139103322218715) (lf 3490073)) (node (node (lf 123705863954589) (lf 136353669906516) (lf 123705863954589) (lf 123705863954589)) (lf 140200551833759) (lf 61029808365607) (lf 3375445))) (node (node (node (lf 1122439) (lf 13422362631) (lf 1122439) (lf 1122439)) (lf 26941055131661) (lf 14027432133) (lf 7584210993)) (node (node (lf 46730922074117) (lf 116559507521576) (lf 46730922074117) (lf 46730922074117)) (lf 3959840803) (lf 188021991850006) (lf 139104060407996)) (node (node (lf 10478164982626875768844) (lf 13087801408) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 11585104749883086422042) (lf 8265136760400524181660) (lf 3309863)) (node (node (lf 8265006124671624773784) (lf 139654889193596) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 869299194305118368) (lf 7584145449) (lf 3318163))) (node (node (node (lf 756688309946753158) (lf 17046683655) (lf 756688309946753158) (lf 756688309946753158)) (lf 7449468971) (lf 1827023) (lf 2023603)) (node (node (lf 1237015) (lf 116559775957036) (lf 1237015) (lf 1237015)) (lf 846777897163571348) (lf 1794139) (lf 3227907)) (node (node (lf 2080595991) (lf 15033983072) (lf 2080595991) (lf 2080595991)) (lf 139100906021037) (lf 1008928926708908190) (lf 3506485)) (node (lf 3557105701) (lf 5704884293) (lf 7315742763) (lf 3457393))) (node (node (node (lf 1302663) (lf 126454038577176) (lf 1302663) (lf 1302663)) (lf 26941055115281) (lf 132505178546321) (lf 136905708208312)) (node (node (lf 1261025489527685128) (lf 126455917625396) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 9076626847213796245654) (lf 68725987057755) (lf 3178765)) (node (node (lf 35736342749209) (lf 136352864600136) (lf 35736342749209) (lf 35736342749209)) (lf 9298023808193998979228) (lf 1013430876934635680) (lf 3522881)) (node (lf 127005875364007) (lf 4899512329) (lf 8389501005) (lf 3375485)))) (node (node (node (node (lf 1409359877) (lf 12080021511) (lf 1409359877) (lf 1409359877)) (lf 1400875) (lf 1794253) (lf 132507192090855)) (node (node (lf 1812111379) (lf 138548935098396) (lf 1812111379) (lf 1812111379)) (lf 132504104607913) (lf 1531274456545656852) (lf 16846250171)) (node (node (lf 50031738724379) (lf 13087752250) (lf 50031738724379) (lf 50031738724379)) (lf 136902151184553) (lf 139103053766813) (lf 3277083)) (node (node (lf 88521223381137) (lf 131956428636256) (lf 88521223381137) (lf 88521223381137)) (lf 1581121) (lf 135255904018630) (lf 3539285))) (node (node (node (lf 1122313) (lf 14227767303) (lf 1122313) (lf 1122313)) (lf 11068532859376786292772) (lf 15906480325) (lf 1085498367919390896)) (node (node (lf 46732801187861) (lf 136350717116456) (lf 46732801187861) (lf 46732801187861)) (lf 102266796671155) (lf 123709622493337) (lf 210015244730462)) (node (node (lf 121506572230797) (lf 123158187999296) (lf 121506572230797) (lf 121506572230797)) (lf 9224227824150620029082) (lf 9298167940976408625308) (lf 3244331)) (node (lf 2885984291) (lf 1597507) (lf 991345) (lf 3440993))) (node (node (node (lf 24740957921293) (lf 94568200896536) (lf 24740957921293) (lf 24740957921293)) (lf 11745452199) (lf 53331750395921) (lf 137455463973042)) (node (node (lf 2080579607) (lf 136350985551916) (lf 2080579607) (lf 2080579607)) (lf 1499191) (lf 6376087635) (lf 3293443)) (node (node (lf 12819112095) (lf 16107724912) (lf 12819112095) (lf 12819112095)) (lf 139101174472885) (lf 1585320401457348688) (lf 3424567)) (node (lf 1368103) (lf 116561924366530) (lf 15906726059) (lf 3424627))) (node (node (node (lf 1187857) (lf 139648178307096) (lf 1187857) (lf 1187857)) (lf 62126769446953) (lf 8855446076609906966672) (lf 8389615723)) (node (node (lf 119307817394327) (lf 139650057355316) (lf 119307817394327) (lf 119307817394327)) (lf 101717107974313) (lf 68725987057749) (lf 3260687)) (node (node (lf 35736342732825) (lf 14228774996) (lf 35736342732825) (lf 35736342732825)) (lf 140200686117051) (lf 7181492323) (lf 3260743)) (node (lf 1384489) (lf 114912455598217) (lf 132507057873069) (lf 3506557)))) (node (node (node (node (lf 4630683653) (lf 12482723847) (lf 4630683653) (lf 4630683653)) (lf 10994736874783114616866) (lf 1925315) (lf 140203907735727)) (node (node (lf 1220629) (lf 100066832859176) (lf 1220629) (lf 1220629)) (lf 1466419) (lf 990910679573217476) (lf 208915598884972)) (node (node (lf 120409073885339) (lf 116560715481146) (lf 120409073885339) (lf 120409073885339)) (lf 9150449853405433594024) (lf 139103322218701) (lf 3522845)) (node (node (lf 123705863938193) (lf 136354877866086) (lf 123705863938193) (lf 123705863938193)) (lf 175926222913568) (lf 1108016365720617126) (lf 3490135))) (node (node (node (lf 22541666230281) (lf 15435874311) (lf 22541666230281) (lf 22541666230281)) (lf 1062952877965025450) (lf 15906480269) (lf 1007715)) (node (node (lf 99516339658901) (lf 100067101294636) (lf 99516339658901) (lf 99516339658901)) (lf 169328347856916) (lf 136904298930377) (lf 1148555360443678910)) (node (node (lf 6936696433977169445004) (lf 138551351017536) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 106115557187765) (lf 8523620447) (lf 3522861)) (node (lf 87650737709102135901454371) (lf 811075) (lf 991273) (lf 3391845))) (node (node (node (lf 112711552966797) (lf 105563317338136) (lf 112711552966797) (lf 112711552966797)) (lf 16040452263) (lf 101553901283135817486237712) (lf 17114783975)) (node (node (lf 84022336846697872777953286) (lf 102266661453876) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1396146124410372118) (lf 14832853203) (lf 3416479)) (node (node (lf 14966579355) (lf 16913031292) (lf 14966579355) (lf 14966579355)) (lf 103915996946589) (lf 123710025212121) (lf 3391803)) (node (lf 56628540153895) (lf 927851487757353094) (lf 68727060930667) (lf 3408249))) (node (node (node (lf 3288604689) (lf 100066027552796) (lf 3288604689) (lf 3288604689)) (lf 106114751783085) (lf 5704933395) (lf 8523833435)) (node (node (lf 101715631349897) (lf 13087719478) (lf 101715631349897) (lf 101715631349897)) (lf 106115288719513) (lf 68725718556749) (lf 3227925)) (node (node (lf 53330676293661) (lf 16107823216) (lf 53330676293661) (lf 53330676293661)) (lf 140200686117039) (lf 7315677221) (lf 3195211)) (node (lf 26940786663433) (lf 936859236700815496) (lf 132507057627309) (lf 3408255)))) (node (node (node (node (lf 73735) (lf 548871) (lf 73735) (lf 73735)) (lf 128654538801323) (lf 6241787981) (lf 9372022478413690945710)) (node (node (lf 46732801122323) (lf 13087604776) (lf 46732801122323) (lf 46732801122323)) (lf 3557187603) (lf 990910679573102740) (lf 139105000063196)) (node (node (lf 1286173) (lf 136351925076026) (lf 1286173) (lf 1286173)) (lf 1531963) (lf 121510330736797) (lf 3457315)) (node (node (lf 123708011454617) (lf 138554572243056) (lf 123708011454617) (lf 123708011454617)) (lf 106115691389105) (lf 843849) (lf 3277149))) (node (node (node (lf 92919001391241) (lf 16643981319) (lf 92919001391241) (lf 92919001391241)) (lf 3288719403) (lf 778319) (lf 679987)) (node (node (lf 98966516727957) (lf 13087637548) (lf 98966516727957) (lf 98966516727957)) (lf 101716973740181) (lf 1117015867454554312) (lf 9408965512754617893054)) (node (node (lf 8117414157133615890572) (lf 1695939) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 103916399665325) (lf 8523603999) (lf 3375413)) (node (lf 29140078370853) (lf 1613893) (lf 8120770601) (lf 3211631))) (node (node (node (lf 9961593105864873607174) (lf 10201194520) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 35737416622125) (lf 132506252353741) (lf 3080313)) (node (node (lf 1253401) (lf 109963242962996) (lf 1253401) (lf 1253401)) (lf 135802505322663) (lf 14698569883) (lf 3383707)) (node (node (lf 1318945) (lf 116561655005256) (lf 1318945) (lf 1318945)) (lf 7084401006900703232156) (lf 1013431976714764496) (lf 3408193)) (node (lf 88859811120685952419553286) (lf 4899528773) (lf 7584194637) (lf 3539321))) (node (node (node (lf 10805715081) (lf 13087506460) (lf 10805715081) (lf 10805715081)) (lf 132504104607919) (lf 119860996235458) (lf 114248139091603012690067514)) (node (node (lf 7969714099905612644488) (lf 123157516910646) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 136901614297241) (lf 105180088500219139439820828) (lf 3277079)) (node (node (lf 53330676293649) (lf 17047347326) (lf 53330676293649) (lf 53330676293649)) (lf 140200551866551) (lf 1892455) (lf 3342667)) (node (lf 10920688686960707141640) (lf 630851) (lf 1957999) (lf 10200743943))))) (node (node (node (node (node (lf 548899) (lf 11275395112) (lf 548899) (lf 548899)) (lf 101166412513416) (lf 12175328519692063703106) (lf 69826438324271)) (node (node (lf 14027202705) (lf 126454307012636) (lf 14027202705) (lf 14027202705)) (lf 132504104607917) (lf 1531274456545771540) (lf 17114816747)) (node (node (lf 1269787) (lf 139650191573046) (lf 1269787) (lf 1269787)) (lf 136901614280873) (lf 123709890977949) (lf 3522841)) (node (node (lf 106113677910169) (lf 138552693194836) (lf 106113677910169) (lf 106113677910169)) (lf 7084410014100092207262) (lf 61029808136231) (lf 3391829))) (node (node (node (lf 1237127) (lf 13422878792) (lf 1237127) (lf 1237127)) (lf 59926672416811) (lf 14832771277) (lf 13577312605488510795824)) (node (node (lf 46732801155093) (lf 123156577386536) (lf 46732801155093) (lf 46732801155093)) (lf 12282405043) (lf 188022797156374) (lf 2089087)) (node (node (lf 88521223397517) (lf 109964048269376) (lf 88521223397517) (lf 88521223397517)) (lf 105015911211163) (lf 9298167940976811344028) (lf 3326247)) (node (lf 8265006124671624773776) (lf 869299194305052832) (lf 8121016393) (lf 3342687))) (node (node (node (lf 900803498022609030) (lf 17046757502) (lf 900803498022609030) (lf 900803498022609030)) (lf 7449468967) (lf 1958095) (lf 2056403)) (node (node (lf 30238247673875) (lf 123156845821996) (lf 30238247673875) (lf 30238247673875)) (lf 101167217918100) (lf 6376104027) (lf 3252619)) (node (node (lf 6375596059) (lf 15435874371) (lf 6375596059) (lf 6375596059)) (lf 139100906021021) (lf 1144036915530023070) (lf 3522869)) (node (lf 29140078338053) (lf 5704818693) (lf 7449960491) (lf 3482023))) (node (node (node (lf 1433735) (lf 131951596797976) (lf 1433735) (lf 1433735)) (lf 35737416605713) (lf 132506252353681) (lf 16711876792)) (node (node (lf 1261025489527668744) (lf 131953475846196) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 9076653869361651826838) (lf 68725718605909) (lf 3162383)) (node (node (lf 53328528793625) (lf 138551887888456) (lf 53328528793625) (lf 53328528793625)) (lf 106115691405495) (lf 843875) (lf 3547567)) (node (lf 819750800968704134) (lf 12101424440460528091144) (lf 8389500973) (lf 3391869)))) (node (node (node (node (lf 2483101701) (lf 12080701492) (lf 2483101701) (lf 2483101701)) (lf 32438747504683) (lf 1925325) (lf 140203907735787)) (node (node (lf 5570207763) (lf 139648446742556) (lf 5570207763) (lf 5570207763)) (lf 132503030800529) (lf 121510599237843) (lf 16846119099)) (node (node (lf 10404368998033204142098) (lf 109963645616186) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 136902151184537) (lf 123709890928845) (lf 3326235)) (node (node (lf 106113677893785) (lf 136354475212896) (lf 106113677893785) (lf 106113677893785)) (lf 175926222913568) (lf 135255904018598) (lf 3359063))) (node (node (node (lf 22541666164741) (lf 14228185172) (lf 22541666164741) (lf 22541666164741)) (lf 11068532859376786243596) (lf 13758931085) (lf 1085498367919390896)) (node (node (lf 46732801122309) (lf 138549740404776) (lf 46732801122309) (lf 46732801122309)) (lf 1482805) (lf 136903762026697) (lf 210015244632158)) (node (node (lf 103914654638229) (lf 126456722931776) (lf 103914654638229) (lf 103914654638229)) (lf 9224227824150619963546) (lf 1826911) (lf 3309867)) (node (lf 6644080675) (lf 565315) (lf 925769) (lf 3490145))) (node (node (node (lf 24740957888517) (lf 98966247473176) (lf 24740957888517) (lf 24740957888517)) (lf 12819226795) (lf 62128917192777) (lf 17114800375)) (node (node (lf 3691192343) (lf 138550008840236) (lf 3691192343) (lf 3691192343)) (lf 30239992635415) (lf 8255168603) (lf 3326211)) (node (node (lf 14966595743) (lf 16643981379) (lf 14966595743) (lf 14966595743)) (lf 106115557073053) (lf 1585320401457348640) (lf 3506487)) (node (lf 30239321546787) (lf 1630279) (lf 16040943787) (lf 3539315))) (node (node (node (lf 2214731785) (lf 92369446043676) (lf 2214731785) (lf 2214731785)) (lf 62126769446929) (lf 1728595) (lf 8389615707)) (node (node (lf 88520954912905) (lf 102266795671606) (lf 88520954912905) (lf 88520954912905)) (lf 101717107974297) (lf 53332555767837) (lf 3293455)) (node (node (lf 53328528777241) (lf 15033172047) (lf 53328528777241) (lf 53328528777241)) (lf 106115691372719) (lf 6913024035) (lf 3293511)) (node (lf 26940786663461) (lf 119311039013001) (lf 139104127639725) (lf 3539325)))) (node (node (node (node (lf 4630814725) (lf 12483354682) (lf 4630814725) (lf 4630814725)) (lf 10994736881380318601250) (lf 1925339) (lf 140203773485287)) (node (node (lf 29138736029715) (lf 102265856147496) (lf 29138736029715) (lf 29138736029715)) (lf 3691421747) (lf 990910679573217428) (lf 208915598884956)) (node (node (lf 102265185861787) (lf 123157785346106) (lf 102265185861787) (lf 102265185861787)) (lf 9150449853405433594008) (lf 123709890863261) (lf 3178785)) (node (node (lf 123708011454621) (lf 138553901154406) (lf 123708011454621) (lf 123708011454621)) (lf 175926222913568) (lf 1108016365720617126) (lf 3539287))) (node (node (node (lf 40133852274697) (lf 15436144742) (lf 40133852274697) (lf 40133852274697)) (lf 8707709976289488486540) (lf 8707854109071898083468) (lf 1007699)) (node (node (lf 117108525703317) (lf 102266124582956) (lf 117108525703317) (lf 117108525703317)) (lf 1387137825643986964) (lf 123709622395033) (lf 1148555360443547838)) (node (node (lf 8117288054694580748428) (lf 13422362691) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 106115557187757) (lf 6510338079) (lf 3178801)) (node (lf 29139809902627) (lf 1614019) (lf 598057) (lf 3457381))) (node (node (node (lf 112160656195725) (lf 10201096216) (lf 112160656195725) (lf 112160656195725)) (lf 16040583343) (lf 101553901350691461298487312) (lf 17114783927)) (node (node (lf 100615985504407) (lf 105565196386356) (lf 100615985504407) (lf 100615985504407)) (lf 170427993604118) (lf 16846135515) (lf 3449251)) (node (node (lf 12819095703) (lf 17046683715) (lf 12819095703) (lf 12819095703)) (lf 139100905971885) (lf 123710025212065) (lf 3522875)) (node (lf 56628540137507) (lf 1035941177349128326) (lf 8389501035) (lf 3424633))) (node (node (node (lf 5436219409) (lf 102265050841116) (lf 5436219409) (lf 5436219409)) (lf 132503030849709) (lf 745555) (lf 8523833403)) (node (node (lf 119307817394313) (lf 109963377180726) (lf 119307817394313) (lf 119307817394313)) (lf 136902151184567) (lf 51132995575837) (lf 3277077)) (node (node (lf 35736342700049) (lf 16643981391) (lf 35736342700049) (lf 35736342700049)) (lf 140200686117023) (lf 892965) (lf 3244363)) (node (lf 3288670247) (lf 972888033719779464) (lf 139104127393965) (lf 3441023)))) (node (node (node (node (lf 188423) (lf 1597447) (lf 188423) (lf 188423)) (lf 128655344124075) (lf 6241755205) (lf 1974385)) (node (node (lf 29139004497941) (lf 109962437656616) (lf 29139004497941) (lf 29139004497941)) (lf 3959873587) (lf 6376022039) (lf 139105000063164)) (node (node (lf 51129505521685) (lf 138550948364346) (lf 51129505521685) (lf 51129505521685)) (lf 1414197357163462698) (lf 139103053717661) (lf 3211559)) (node (node (lf 123708011454609) (lf 139654083887216) (lf 123708011454609) (lf 123708011454609)) (lf 106115557105825) (lf 843817) (lf 3211615))) (node (node (node (lf 110511187435657) (lf 16644104312) (lf 110511187435657) (lf 110511187435657)) (lf 3288719399) (lf 909391) (lf 1666398938913718322)) (node (node (lf 116558702772373) (lf 109962706092076) (lf 116558702772373) (lf 116558702772373)) (lf 103915996995733) (lf 1008925627771322520) (lf 3162371)) (node (node (lf 2214846491) (lf 14227767363) (lf 2214846491) (lf 2214846491)) (lf 103916399665309) (lf 105785658228184424664121374) (lf 3391797)) (node (lf 24741763391493) (lf 46734412161093) (lf 1925227) (lf 3285391))) (node (node (node (lf 1187975) (lf 13892780056) (lf 1187975) (lf 1187975)) (lf 35737416622121) (lf 123709085556881) (lf 16712122584)) (node (node (lf 18143619768341) (lf 12080242740) (lf 18143619768341) (lf 18143619768341)) (lf 7010591510958326464662) (lf 9224371956933029675162) (lf 3178761)) (node (node (lf 18144022470681) (lf 123158724870216) (lf 18144022470681) (lf 18144022470681)) (lf 9298023808194401697964) (lf 1013431976714764448) (lf 3440961)) (node (lf 100617059377319) (lf 44535120453641) (lf 7584194605) (lf 3187075))) (node (node (node (lf 11879456905) (lf 109961632350236) (lf 11879456905) (lf 11879456905)) (lf 106114751766697) (lf 1744981) (lf 17114833147)) (node (node (lf 7969822190145161576596) (lf 126456051843126) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 106115288703145) (lf 105181121531399715726917660) (lf 3375385)) (node (node (lf 87046200935750735069642768) (lf 123159530176596) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 140200551866543) (lf 7449927751) (lf 3178833)) (node (lf 101716705222793) (lf 745549) (lf 69826572574827) (lf 10201653272))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 11543085063) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 828759099802173576) (lf 1695949) (lf 69826438291503)) (node (node (lf 7674638256168252833928) (lf 131951865233436) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132503030833297) (lf 1531270608053633044) (lf 17114816731)) (node (node (lf 32437673631771) (lf 105565599039546) (lf 32437673631771) (lf 32437673631771)) (lf 136901614280857) (lf 139103053766869) (lf 3195163)) (node (node (lf 123705863954585) (lf 139652204838996) (lf 123705863954585) (lf 123705863954585)) (lf 9371810785588751483038) (lf 13208364209366475784230) (lf 3424597))) (node (node (node (lf 1368199) (lf 1105999) (lf 1368199) (lf 1368199)) (lf 59926672416805) (lf 15906513101) (lf 132507124990160)) (node (node (lf 29139004465157) (lf 126455112319016) (lf 29139004465157) (lf 29139004465157)) (lf 12550840499) (lf 123709622493385) (lf 1720444884832075870)) (node (node (lf 121506840682651) (lf 12885549120) (lf 121506840682651) (lf 121506840682651)) (lf 7010609527555859234970) (lf 9298167940976811278492) (lf 3424553)) (node (lf 8265006124671490523280) (lf 869299194036617376) (lf 8121016361) (lf 3375457))) (node (node (node (lf 900812294115631238) (lf 85772107743256) (lf 900812294115631238) (lf 900812294115631238)) (lf 12819243183) (lf 1712209) (lf 2056371)) (node (node (lf 1677910035) (lf 126455380754476) (lf 1677910035) (lf 1677910035)) (lf 103366241173652) (lf 6241869907) (lf 3260675)) (node (node (lf 6375596055) (lf 15436636262) (lf 6375596055) (lf 6375596055)) (lf 106115557138605) (lf 1843297) (lf 3359031)) (node (lf 3557138469) (lf 117111747322053) (lf 7181459499) (lf 3359091))) (node (node (node (lf 1433759) (lf 136349643374616) (lf 1433759) (lf 1433759)) (lf 62126769446957) (lf 8265082710607389065360) (lf 2056315)) (node (node (lf 84122774184073) (lf 136351522422836) (lf 84122774184073) (lf 84122774184073)) (lf 9076653868811560468630) (lf 68725718605853) (lf 3211535)) (node (node (lf 53330676293663) (lf 139651399532616) (lf 53330676293663) (lf 53330676293663)) (lf 106115691405487) (lf 876643) (lf 3211591)) (node (lf 1035923583082487942) (lf 119311039013063) (lf 68726792233005) (lf 3416479)))) (node (node (node (node (lf 4630585349) (lf 12214255623) (lf 4630585349) (lf 4630585349)) (lf 32438613270563) (lf 1794255) (lf 140203907735783)) (node (node (lf 1812127763) (lf 94569274638376) (lf 1812127763) (lf 1812127763)) (lf 132504104607889) (lf 121510599237781) (lf 2072701)) (node (node (lf 10404369013426501148690) (lf 12482895930) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 136901614182553) (lf 139103322218709) (lf 3391773)) (node (node (lf 123705863938201) (lf 138553498501216) (lf 123705863938201) (lf 123705863938201)) (lf 21475369008) (lf 130857387475110) (lf 3408215))) (node (node (node (lf 40133852209157) (lf 15033171975) (lf 40133852209157) (lf 40133852209157)) (lf 97318390292621) (lf 15906611405) (lf 132507124760752)) (node (node (lf 83418980732527781374738436) (lf 139649252048936) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1387137825643986964) (lf 119311307448473) (lf 140204310257855)) (node (node (lf 121508719763613) (lf 131954281152576) (lf 121508719763613) (lf 121508719763613)) (lf 9224218816401005428890) (lf 6510338139) (lf 3391789)) (node (lf 2886000675) (lf 581699) (lf 925737) (lf 3514795))) (node (node (node (lf 9887797112474236461060) (lf 100065759117336) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 16040452267) (lf 53331750363153) (lf 16712130791)) (node (node (lf 3691175955) (lf 139649520484396) (lf 3691175955) (lf 3691175955)) (lf 170427993702438) (lf 6376087579) (lf 3350935)) (node (node (lf 10671579287) (lf 16644595832) (lf 10671579287) (lf 10671579287)) (lf 139101174472877) (lf 1585320401457250336) (lf 3522871)) (node (lf 56627600613411) (lf 6912811079) (lf 1941613) (lf 3252619))) (node (node (node (lf 3288473609) (lf 94568469331996) (lf 3288473609) (lf 3288473609)) (lf 91882494582086001678942224) (lf 696403) (lf 8389615675)) (node (node (lf 101715631349909) (lf 105565330604086) (lf 101715631349909) (lf 101715631349909)) (lf 136901614297269) (lf 68725987057741) (lf 3326223)) (node (node (lf 35736342732817) (lf 15435874383) (lf 35736342732817) (lf 35736342732817)) (lf 106115691372703) (lf 811077) (lf 3490121)) (node (lf 22542605918217) (lf 972891882211819716) (lf 139104396091597) (lf 3359103)))) (node (node (node (node (lf 78582687194285503361908741) (lf 12885426183) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 102816082665643) (lf 1053962173398220994) (lf 140203773452463)) (node (node (lf 46730922074131) (lf 105564391079976) (lf 46730922074131) (lf 46730922074131)) (lf 3959857203) (lf 972894631594852500) (lf 1711436586065690716)) (node (node (lf 119857371906203) (lf 126456320278586) (lf 119857371906203) (lf 119857371906203)) (lf 9150418326558640242840) (lf 139103322218653) (lf 3277089)) (node (node (lf 106113677861009) (lf 139653412798566) (lf 106113677861009) (lf 106113677861009)) (lf 175926222913568) (lf 925799) (lf 3178845))) (node (node (node (lf 40134926082057) (lf 16107044871) (lf 40134926082057) (lf 40134926082057)) (lf 1062952877763674252) (lf 663631) (lf 1007667)) (node (node (lf 117110136316053) (lf 105564659515436) (lf 117110136316053) (lf 117110136316053)) (lf 1387137825643986964) (lf 136904298930329) (lf 1148555359906676926)) (node (node (lf 8117414157133615939732) (lf 13423370312) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115557187741) (lf 69825498701855) (lf 3260721)) (node (lf 29140078338083) (lf 1630403) (lf 8121098281) (lf 3359079))) (node (node (node (lf 112161729937549) (lf 13087473688) (lf 112161729937549) (lf 112161729937549)) (lf 1450033) (lf 123709085556937) (lf 16577781943)) (node (node (lf 86871620378758) (lf 12080144436) (lf 86871620378758) (lf 86871620378758)) (lf 135802505339063) (lf 14832853147) (lf 3514795)) (node (node (lf 14966579351) (lf 17047249022) (lf 14966579351) (lf 14966579351)) (lf 139100905971869) (lf 123709890961617) (lf 3350935)) (node (lf 56628540203047) (lf 1646665) (lf 68726792478765) (lf 3449251))) (node (node (node (lf 10805715085) (lf 105563585773596) (lf 10805715085) (lf 10805715085)) (lf 106114751783081) (lf 679955) (lf 8255266875)) (node (node (lf 119309428072601) (lf 12214460470) (lf 119309428072601) (lf 119309428072601)) (lf 101717107875993) (lf 68725718556701) (lf 3211543)) (node (node (lf 53328528744465) (lf 16912449615) (lf 53328528744465) (lf 53328528744465)) (lf 105015911309487) (lf 7315431461) (lf 3260747)) (node (lf 26940786647049) (lf 972891882211819656) (lf 1080994218401956012) (lf 3506559)))) (node (node (node (node (lf 319495) (lf 1105987) (lf 319495) (lf 319495)) (lf 1417261) (lf 7315497029) (lf 62129856946257)) (node (node (lf 46731190542357) (lf 11274936360) (lf 46731190542357) (lf 46731190542357)) (lf 3691405347) (lf 188022797254726) (lf 139104999932092)) (node (node (lf 10477894764999764770828) (lf 139650460008506) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 1414197357163462682) (lf 139103053652125) (lf 3227943)) (node (node (lf 7084274890716363292816) (lf 138555109113976) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 7121298999747529801888) (lf 8121098343) (lf 3244383))) (node (node (node (lf 110512261177481) (lf 16912449543) (lf 110512261177481) (lf 110512261177481)) (lf 7449485359) (lf 1712335) (lf 2056439)) (node (node (lf 116560313385109) (lf 11543371820) (lf 116560313385109) (lf 116560313385109)) (lf 103916265447573) (lf 1117015867454554264) (lf 3187075)) (node (node (lf 2214846487) (lf 14228676692) (lf 2214846487) (lf 2214846487)) (lf 139100906021045) (lf 140202833862875) (lf 3424565)) (node (lf 3020234789) (lf 5704851525) (lf 7449976939) (lf 3309935))) (node (node (node (lf 1302673) (lf 116558433779736) (lf 1302673) (lf 1302673)) (lf 62126769446959) (lf 132506252353737) (lf 16712122552)) (node (node (lf 1261025489527685140) (lf 116560312827956) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 9076653869361651925158) (lf 1810525) (lf 3227913)) (node (node (lf 35736342749213) (lf 126457259802696) (lf 35736342749213) (lf 35736342749213)) (lf 9298023808194401697948) (lf 1013431976714698912) (lf 3473729)) (node (lf 127005338443943) (lf 4899528713) (lf 68727060930637) (lf 3195259))) (node (node (node (lf 14026940553) (lf 10469629980) (lf 14026940553) (lf 14026940553)) (lf 97318390276241) (lf 51132995624981) (lf 16980599019)) (node (node (lf 7969822186296669536392) (lf 131953610063926) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 106115288703129) (lf 105181121517887267174711324) (lf 3408153)) (node (node (lf 88521357631641) (lf 126458065109076) (lf 88521357631641) (lf 88521357631641)) (lf 140200551866527) (lf 6912794663) (lf 3211601)) (node (lf 828759099802173576) (lf 745539) (lf 69826572574823) (lf 10469212167))))) (node (node (node (node (node (lf 1589382) (lf 11543830572) (lf 1589382) (lf 1589382)) (lf 101166882300040) (lf 1679555) (lf 110620845065368920025317422)) (node (node (lf 1543675923) (lf 136349911810076) (lf 1543675923) (lf 1543675923)) (lf 106114751733905) (lf 12544200348022960848916) (lf 17114816699)) (node (node (lf 32437539397651) (lf 12482797626) (lf 32437539397651) (lf 32437539397651)) (lf 106115288604825) (lf 121510733455517) (lf 3244315)) (node (node (lf 123708011454623) (lf 126458870415456) (lf 123708011454623) (lf 123708011454623)) (lf 9371806279240076607646) (lf 131407143297191) (lf 3490133))) (node (node (node (lf 1630343) (lf 1695879) (lf 1630343) (lf 1630343)) (lf 11068262641749675245580) (lf 14832738501) (lf 132507124990128)) (node (node (lf 46731190509573) (lf 131952670539816) (lf 46731190509573) (lf 46731190509573)) (lf 12550856883) (lf 136904298930389) (lf 210015244730478)) (node (node (lf 121506572230805) (lf 116561118134336) (lf 121506572230805) (lf 121506572230805)) (lf 9224227824150620029098) (lf 9298154428528259072156) (lf 3195179)) (node (lf 2617548835) (lf 869298094524989600) (lf 6912811049) (lf 3408225))) (node (node (node (lf 1155085) (lf 92369177608216) (lf 1155085) (lf 1155085)) (lf 16040468655) (lf 62128917192781) (lf 1728691)) (node (node (lf 30238650343447) (lf 131952938975276) (lf 30238650343447) (lf 30238650343447)) (lf 103366442524820) (lf 6241869851) (lf 3285391)) (node (node (lf 10805829783) (lf 16107044931) (lf 10805829783) (lf 10805829783)) (lf 106115557138589) (lf 53332690051105) (lf 3408183)) (node (lf 3557072901) (lf 112163609419970) (lf 16040960235) (lf 3391859))) (node (node (node (lf 927837191354318982) (lf 138548666662936) (lf 927837191354318982) (lf 927837191354318982)) (lf 35737416572945) (lf 8855378520966094717072) (lf 8523849851)) (node (node (lf 88520954929289) (lf 138550545711156) (lf 88520954929289) (lf 88520954929289)) (lf 106115288719541) (lf 53332555767885) (lf 3244303)) (node (node (lf 18143888220177) (lf 14227767375) (lf 18143888220177) (lf 18143888220177)) (lf 106115691405471) (lf 811043) (lf 3227975)) (node (lf 1035927981531652230) (lf 114912455614601) (lf 139104396091627) (lf 3441021)))) (node (node (node (node (lf 2483200005) (lf 12214919222) (lf 2483200005) (lf 2483200005)) (lf 58827831877675) (lf 1794243) (lf 132507192058031)) (node (node (lf 3422740499) (lf 98967321215016) (lf 3422740499) (lf 3422740499)) (lf 8855234388183685070992) (lf 121510330671253) (lf 1711436586065690716)) (node (node (lf 102815008792731) (lf 13893058618) (lf 102815008792731) (lf 102815008792731)) (lf 7084382990303170461848) (lf 123709890928797) (lf 3490077)) (node (node (lf 106113677893777) (lf 131956831289446) (lf 106113677893777) (lf 106113677893777)) (lf 21475368992) (lf 135255433986214) (lf 3424599))) (node (node (node (lf 40134925950981) (lf 15033491552) (lf 40134925950981) (lf 40134925950981)) (lf 846773498580123788) (lf 14832738445) (lf 132506990543024)) (node (node (lf 83418980840616371454885892) (lf 98967589650476) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 169328347856932) (lf 136903762026649) (lf 1148555360443678942)) (node (node (lf 121506572181645) (lf 136352327729216) (lf 121506572181645) (lf 121506572181645)) (lf 9224227823600260169882) (lf 69825498701915) (lf 3457325)) (node (lf 6644129827) (lf 680003) (lf 991305) (lf 3539297))) (node (node (node (lf 95118293082253) (lf 102264782405656) (lf 95118293082253) (lf 95118293082253)) (lf 12819226791) (lf 62128917192721) (lf 16712130743)) (node (node (lf 3691241495) (lf 100067638165556) (lf 3691241495) (lf 3691241495)) (lf 170427993702422) (lf 14967087323) (lf 3391749)) (node (node (lf 12819095707) (lf 16912449603) (lf 12819095707) (lf 12819095707)) (lf 139101174472861) (lf 1585320401323032608) (lf 3359035)) (node (lf 30239724216359) (lf 98531217785703672605851654) (lf 7584194667) (lf 3375481))) (node (node (node (lf 5435957257) (lf 98966515908636) (lf 5435957257) (lf 5435957257)) (lf 97318524526761) (lf 6107603027) (lf 8523833451)) (node (node (lf 119309428007061) (lf 12214362166) (lf 119309428007061) (lf 119309428007061)) (lf 106115288719529) (lf 68725987057693) (lf 3178773)) (node (node (lf 53328528777233) (lf 16107044943) (lf 53328528777233) (lf 53328528777233)) (lf 140200686117047) (lf 7315677253) (lf 3162443)) (node (lf 2751782949) (lf 7969930299079227113608) (lf 139104396091565) (lf 3383707)))) (node (node (node (node (lf 1105927) (lf 12886007872) (lf 1105927) (lf 1105927)) (lf 129205167038635) (lf 5436448837) (lf 8855513644349823500462)) (node (node (lf 29139004465171) (lf 11274838056) (lf 29139004465171) (lf 29139004465171)) (lf 3557187619) (lf 990909030104334484) (lf 208915598770268)) (node (node (lf 119859250970779) (lf 131953878499386) (lf 119859250970779) (lf 119859250970779)) (lf 9150449853405299277976) (lf 139103053717709) (lf 3359011)) (node (node (lf 123705863905425) (lf 136355548954736) (lf 123705863905425) (lf 123705863905425)) (lf 106115691421881) (lf 991335) (lf 3195229))) (node (node (node (lf 79791760605864921497911300) (lf 16107233392) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1062952877965025420) (lf 647239) (lf 811091)) (node (node (lf 117110136348821) (lf 11543273516) (lf 117110136348821) (lf 117110136348821)) (lf 169328347742228) (lf 136903761928345) (lf 1148553160883421374)) (node (node (lf 8117414157133615939724) (lf 1597519) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 139101174472891) (lf 8523604059) (lf 3326257)) (node (lf 3557072931) (lf 1728707) (lf 7583899689) (lf 3408231))) (node (node (node (lf 139271) (lf 109961363914776) (lf 139271) (lf 139271)) (lf 26941189365801) (lf 132505178579145) (lf 2039929)) (node (node (lf 100066162565254) (lf 13087703092) (lf 100066162565254) (lf 100066162565254)) (lf 105015642841255) (lf 14967070875) (lf 3547567)) (node (node (lf 14966841503) (lf 13422420040) (lf 14966841503) (lf 14966841503)) (lf 139100905906333) (lf 123709890961569) (lf 3375425)) (node (lf 88859811084653856798556166) (lf 44535120453701) (lf 8389533805) (lf 3506553))) (node (node (node (lf 11879456909) (lf 10469531676) (lf 11879456909) (lf 11879456909)) (lf 132503030849705) (lf 14698586323) (lf 8255135803)) (node (node (lf 6789122479188201341064) (lf 116560447045686) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 136901614297257) (lf 68725718491165) (lf 3227927)) (node (node (lf 53330676293657) (lf 17046683727) (lf 53330676293657) (lf 53330676293657)) (lf 105015911309471) (lf 1603340847549022244) (lf 3293515)) (node (lf 3288670217) (lf 972891882211803272) (lf 1135037413930401964) (lf 3539327)))) (node (node (node (node (lf 581639) (lf 1597575) (lf 581639) (lf 581639)) (lf 26941055131685) (lf 7315628109) (lf 62129856946225)) (node (node (lf 29138736029701) (lf 13892911144) (lf 29138736029701) (lf 29138736029701)) (lf 3691405331) (lf 188022797254678) (lf 1139548160517701820)) (node (node (lf 10478164982626875818004) (lf 12885450816) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 11585104749883086422042) (lf 9298167940976811344076) (lf 3260711)) (node (node (lf 8264866511433774596240) (lf 139654620758136) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 869299194305118384) (lf 7584145481) (lf 3277151))) (node (node (node (lf 110512261243017) (lf 16912539772) (lf 110512261243017) (lf 110512261243017)) (lf 3154468903) (lf 1695943) (lf 2023635)) (node (node (lf 116560313417877) (lf 13892943916) (lf 116560313417877) (lf 116560313417877)) (lf 103366442524850) (lf 1117015867454455960) (lf 3195139)) (node (node (lf 6375612447) (lf 15033172035) (lf 6375612447) (lf 6375612447)) (lf 103916399599773) (lf 140202833862815) (lf 3473717)) (node (lf 29139809902597) (lf 46734143692805) (lf 7315742819) (lf 3342703))) (node (node (node (lf 1433745) (lf 123155503644696) (lf 1433745) (lf 1433745)) (lf 35737416605737) (lf 123709085524113) (lf 136905708208312)) (node (node (lf 1261021641035644936) (lf 123157382692916) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 9076653869361651925142) (lf 53332555817045) (lf 3326217)) (node (node (lf 53328528793629) (lf 131954818023496) (lf 53328528793629) (lf 53328528793629)) (lf 9298023808194401632412) (lf 1013431976446263456) (lf 3506497)) (node (lf 127005875314855) (lf 44535120437257) (lf 68727060930605) (lf 3219847))) (node (node (node (lf 11879587985) (lf 116558702215196) (lf 11879587985) (lf 11879587985)) (lf 132503030833321) (lf 46734814781461) (lf 16980599003)) (node (node (lf 7969822190145161576584) (lf 136351656640566) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 136902151184565) (lf 123709890978005) (lf 3424537)) (node (node (lf 106113677910173) (lf 131955623329876) (lf 106113677910173) (lf 106113677910173)) (lf 140200551833775) (lf 61029808365639) (lf 3342673)) (node (lf 101166882300070) (lf 876611) (lf 69826572574767) (lf 10470088732))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xe324d1c641057d 0x165c4c749a584ca 0x18e416749a78b52 0x33c29989a9893e) (w 0x26b606584a09357 0x19824d7c3bd0901 0x77c10249b18606 0x25740ef889a9367)) (q (w 0xe8a4dac5970b62 0x19a4dbc34b0326 0x10520c0c1910302 0x8ca0c8c6830d0a) (w 0xafa4dcc33f0646 0x1f6c39949bb868a 0x1cce02c826d0dc6 0x1f444dec7e50e75))) (q (q (w 0x27063a282ce937f 0x1b2e00286cd0d95 0x1cf24e1c66d0d21 0xd2434d49c58da6) (w 0x27262868698938f 0x100c36087cd0ee5 0x24416249cb800a 0x273e3f28782939b)) (q (w 0xde41ac49d18eb2 0x1b5c3b049d386de 0x27563c4838b0ec3 0x8024ebc2930561) (w 0x1f0c3d949d984aa 0x1b0636186c08f67 0xde447946c3800a 0x276e14a82931216)))) (q (q (q (w 0x16435f87df0dc9 0x41c08289dd800a 0x416090811f0096 0x1d6a4efc2ed0cb9) (w 0x278e3e989e18faa 0x24d400349e5871e 0x1fbc3a249359046 0xb344f4c75713cf)) (q (w 0x27ae12f81d10716 0x19723dac7ef0f69 0xe410349ed8606 0x27c617d839e93df) (w 0x15724f9c0b50585 0x2c416149f588c6 0x27e6257865e93ef 0x1f943f149fb85f2))) (q (q (w 0x1a4c4ffc75913fb 0xe3a501c38f1403 0x5dc5014a0593fe 0x281e14a82b09407) (w 0x1f9a3c3c6d50f0d 0x1a541588a09938a 0x7041574a0b852a 0x283e325865c941b)) (q (w 0x1972508c2ff0cb9 0x88c1c64a138612 0x1f8c3ad831b0d22 0x1b6436886d30e9e) (w 0x61c0cd8066942b 0x28660e282ae942f 0xaba50dc04f0109 0x1b343764a1d8372))))) (q (q (q (q (w 0xc0416346cd80b2 0x287e02782368ddb 0x18ea510c0b70589 0xc2c32e4a238f8a) (w 0x289e27a8692944b 0x1f82514c7870e81 0x18ec34987c50fde 0x28b63f286fc9457)) (q (w 0x28c606f8a2f8e76 0x1f4a519c6d70e85 0x19643e787d1142a 0x144c2818414942b) (w 0x28de3f78756946b 0x1fcc51cc7d50f1d 0x28f60ef858e9477 0x1fcc3a4c7d50e91))) (q (q (w 0x290628d869e947f 0x152a521c1690729 0x1f543e94a458a62 0x29263408648948f) (w 0x1fb2525c2a3057d 0x5c42a54a4d8fde 0x1b5c3a64a4f89d6 0x294632382c28e9b)) (q (w 0x1fb2529c64f0cc1 0xcf415f4a37946e 0x295e51b86a694ab 0x1e9a52cc7590729) (w 0x152c3f18a5b8fca 0x297e18289f894bb 0x1d7c3d5c7ad0f55 0x298e4ff839494c3)))) (q (q (q (w 0x124a532c64d0cb9 0x19ec34d4a678a1a 0x29ae28d869c94d3 0x124a533c4a714cd) (w 0x193432d4a6d8a1e 0x29c6253865a94df 0xb0a539c6410585 0x197253ac2a305da)) (q (w 0x1f7c3b84a778c82 0x29e602c84030dca 0x29ee3a287ef0df5 0x97c45d4a7d81ba) (w 0x2a060a8811494ff 0x198a541ca4d0f49 0xc143314a858606 0x2a261768a52950f))) (q (q (w 0x1c7a52bca570719 0x1604353471f8f76 0x2a2e144862c8b03 0x22a2546c3010405) (w 0x27b2547c3050602 0x18dc2bb4a918c96 0xbf418088948c6f 0x12cc0cc80fe9527)) (q (w 0x2a5e05a82c6952b 0x2a664848813000d 0x19a54dc45d0ac1 0x198a4b4c82b12d2) (w 0x2a7e2578a9d8616 0x11741fa4aa19142 0xc0c25586629547 0x2a9e25b8662954b)))))) (q (q (q (q (q (w 0x226644c8803000d 0x7f2554c9cf0fa1 0x1c9a555c30704f6 0x26f43ac47278fbe) (w 0x2abe1c582ad155b 0x231a52cc6d114b1 0x24b2558c8b50512 0x2ac6558827b04fe)) (q (w 0x2ace13d82fb03f9 0x1a52dca5b0f05 0x1a4a6c83b129a 0xa2455ac8371292) (w 0x1cb63f2872c956f 0x1222382c7df0e09 0x24840034ab989d6 0x13d434a4921902e))) (q (q (w 0x2af64f183929577 0x3e255fc46d0909 0x1b4c3d44ac18332 0xfcc21083c88da7) (w 0x11dc2494ac387ea 0x2b1e2f7869a958b 0x1ec2564c29b0599 0x22e400347b18fca)) (q (w 0x9d40334acb900e 0x1cbe3e1872e959b 0x812388c6d70e21 0x80a567c27503b6) (w 0xdac16d4ad1804a 0x2b560a4806695a7 0x19041714ad7848a 0x76c569836b15b3)))) (q (q (q (w 0xd9e1b3806695a7 0x8bc118843100a5 0xecc1da83f295b7 0x1ac256fc00715bb) (w 0x3fa570c36f0ca6 0xaca571c199096a 0x21540034ae58526 0x18f41944ae78ff6)) (q (w 0xf4a575c2df15d3 0x18cc3494aed8c9a 0x2bc6336869295df 0x2bce33385e30d21) (w 0xcba46bc8d7000d 0x1eec3b44af58d0e 0x19ec34c47698df2 0x2be630686b095ef))) (q (q (w 0xadc52cca590e75 0x2bf61a982be95f7 0x1a6257fc1df0405 0x81a580c429084e) (w 0x52c0ce4b0384fe 0x18a2582c5590ac2 0x17bc35046298b9a 0x196a584c353160f)) (q (w 0x2ab415b4b0b8c96 0x1c363f2870c961b 0x812587ca290569 0x20ac0034b1184ee) (w 0x12bc05980fc9057 0x2c560ed80669627 0x19a58bc4e90a9d 0x1f8258cc37106e6))))) (q (q (q (q (w 0x1ffc0034b1b949a 0x2c7e28a869c963b 0x2c8622e84b30ac1 0x2c7246bc80b11ad) (w 0x1f4432c4b1d90f2 0x2c8e39d86d18da2 0x12b4415c93d1055 0x2c961a7869c927b)) (q (w 0x11542b04b278a36 0x21e643c80069653 0x25064178941000d 0xc0c15f4b2b831a) (w 0x8ac2e08212965b 0x2cc07c4213844e 0x2cbe1868aa6844f 0x2cc60ed837505b5))) (q (q (w 0x1a72599c37905bd 0xc343314b358686 0x2ce629886a8966f 0x1a1b2c36506cd) (w 0x2c8c57243679212 0x43c1bb8aea9677 0x63407c4aeb854e 0x2cfe4788006967b)) (q (w 0x1a55ecabd0cb1 0xdf403349399272 0xa5415a4b4186f6 0x1b5636a870e9687) (w 0xc9a387c53f0d65 0x1dc42014b4586ea 0x2d2605d82c4968f 0x2d125a5c24f0409)))) (q (q (q (w 0xddc1944b45842a 0x2d140338377821e 0x2d3631a8692968b 0x1e125a7c4b31679) (w 0x2d463f387858faa 0x8125a9ca630d25 0x18b25aac251048e 0x1aa25abc61104ee)) (q (w 0x19cc18d4b598c6a 0xac431c848496b7 0x11b424f4b5d8146 0x1b4035839296bf) (w 0x68402e81a480d7 0x6963ea87e68343 0x1afa5b0c6670d21 0xa541574b638fbe))) (q (q (w 0x17f429886aa96cb 0x1af43b7840296cf 0x1fc12380668d7b 0xa3413c8066848f) (w 0x2be633d8af88edf 0x19a103c03f040d 0x279c3f0427784ee 0x1fb43f7873896d3)) (q (w 0x2db60ac838e96d7 0x125a5b7c3490d39 0x1f6c3774b7188ee 0x1bbe00280ad0d76) (w 0x2dce0a5807f00cd 0x85c0a886170d69 0x190432883270652 0x172420a4b758d0e))))))) (q (q (q (q (q (q (w 0x1fbc3c54b77885a 0x2de605182b68f17 0x2dee28684a70931 0x1a425b8c50516e1) (w 0x295a5bec17714c6 0x741684a578c6a 0x27fc1c64b7f8036 0x2e0e33686911703)) (q (w 0x2e0a4dfc9bf0561 0xb325c1c2650bbe 0xa5450e4b8583a2 0xd0410b8234970f) (w 0x27864f086fe846b 0x1f5c380c7ad0e01 0x53408b4b8981ba 0x255442180069717))) (q (q (w 0x86e124821a971b 0x8da5c7c1cf0599 0x1b1c3ba4b9180a2 0x1dd63cc86c78806) (w 0x2e32073c0e703f9 0x26fc32c4b938cf6 0x2e560518484937f 0xbe45cbc4b50cbd)) (q (w 0x2e6e01a80e29733 0x2e6a5cec4b10cb5 0xef42444b9f82d6 0x2e8e1de8abe9743) (w 0x2e825d2c4b70cb5 0x2ea60548ba789d6 0x3725d5c17701b9 0x12dc3304bad8a8e)))) (q (q (q (w 0x28b65168782975f 0x100a5d8c169071d 0x112c2a747738ee6 0x2ed6530854e9767) (w 0x1972392c7d50e49 0x77c16e4bb78c7a 0x27ae14d89ea9773 0x2e124cac903132a)) (q (w 0x27025ddc75b0e92 0x125a36cc6d90196 0x2706321849101de 0xd545dec0b70581) (w 0x2f0605a82c0977f 0x38a4fcc30d13f1 0x7041568bc3945e 0x1b9402c42ad852a))) (q (q (w 0x1b5e36b87028dcb 0x1a4237fc7d50dfd 0x9c403347038bae 0x32c1674bc58502) (w 0x2f265a88482978f 0x18e42414bcb8d2a 0x1cec3c182b3179b 0x2f3e1a882be8e77)) (q (w 0x27725e8c1c115c9 0xaba5e9c0c70186 0x18cc2414bd58526 0x2f66258866297af) (w 0xe2c5edc9e9178d 0x13a42414bdd8536 0x15a42b589ca97bf 0x2f863d4854e8ad7))))) (q (q (q (q (w 0x2f8e16186470929 0x1a4a5f2c6470589 0x19625a8cbdf16a2 0x1b443f149e593ca) (w 0xb7c1278ad48fc7 0x141426d4ad585c2 0x2f9e28d849289b7 0x198a5f4c29305a1)) (q (w 0x28bc1584beb8612 0x26525f7c0e317db 0xe524cac64d0c9e 0x2fce0708bf193c2) (w 0x2fd615283390589 0xe3a5fbc0a317dd 0x2fee5e38bf993d2 0x2ff60e4825503fd))) (q (q (w 0xb1a3bcc7790805 0x13bc3494bff85f6 0x26fa601c66d1803 0x1f943c180a9179a) (w 0x14a602c6590fa2 0x19343304c07885e 0x302e51484829813 0x3ac0214c0d8562)) (q (w 0x9ec1cf4c0f80f2 0x304e327865c9823 0x2b4a60ac303058d 0x17b434c4ad385de) (w 0x1a6c2688b76982f 0x134632183b70d3a 0x1b4e2a586d30f1d 0x1e3e065816b093e)))) (q (q (q (w 0x3066328860d0b11 0x1b72554caa90901 0x32c06f46dd8f9a 0x1f6c35d80049837) (w 0x13c0c481388d77 0x307e33386a8983b 0x862610c03d0409 0x1f8c5a64c238b96)) (q (w 0x1cf40d28692984b 0x309661289be8e7b 0x26fa613c81300cd 0x1f8c3494c298c72) (w 0xac2616c6671857 0x10242914c2f8e7a 0x18342c545238a52 0x101c207851e8a53))) (q (q (w 0x30ce23684a09863 0x178c61ac7e30d2d 0x1a4c3198480986f 0x1f943f387831873) (w 0x30ee3e987d10faa 0x30f615383350651 0x2bc261fc4dd186d 0x10f43164c418fc6)) (q (w 0xa4c50c4c438886 0x1adc31e86b4988b 0x1ade3c587ce8d6b 0x311e1bf838100cd) (w 0x1ad2566c2871599 0xfd2624c4430882 0x208a625c021004e 0x1ad2626c8030b72)))))) (q (q (q (q (q (w 0x313e3b78b190a7e 0x314644d85a512b9 0x314e1d983b507d9 0x31442dc85a31149) (w 0x31561498a1c98a3 0x19a62bc3b907d9 0xfb21b5c36d06d6 0x127a62cc4270846)) (q (w 0x17e43534c5b8182 0x62c0cc852298bb 0x10b42e3841498bf 0x1cf2630c62d0c5e) (w 0x34c58a473d8cce 0x1a58ac2df05ba 0x30c40034945928a 0x2cfe4078b3e98c7))) (q (q (w 0x120a632c4dd1859 0x2aa432c4c6788da 0x9c41d14aa988da 0xe9a634cb1900ce) (w 0x184435a4c6b860e 0x154c0cd8a171632 0x182c2f4862a8aa7 0x31be1418c4298db)) (q (w 0x31c645f88b918c1 0x182c638828d189d 0x201c45c8503146a 0x21c245cc45d117e) (w 0x13744788a35180a 0x11741418c6d18de 0x23c6306862c917f 0x843ff8b4f0ff5)))) (q (q (q (w 0x28d44394c4f8046 0xda41d14c719212 0x154c638833318e7 0x24405480a3189e) (w 0x26fc22e828318da 0x1f4c3ea87e715e2 0x22fc14984dd0cb2 0x3014436455398de)) (q (w 0x154e26e85531172 0x11b4554856f0c75 0x19643e787ef0f8a 0x154c63288cc9173) (w 0x103e2078006917f 0x9c1e985870401 0xf222c3c62d076a 0x28c42243c98766))) (q (q (w 0x161c1f84c658152 0x18bc216847b0792 0x161e1418c6f08ba 0x2112636c4dd1849) (w 0x2a40518855146a 0x17a42c3803f18da 0x31bc141845d0c5e 0x10bc02785268b0f)) (q (w 0x314c6304c6d810a 0x210c1b2891c98a7 0x133c6294c61983e 0x1a3462f84b30abe) (w 0x222a63ac28308ba 0xd2c6128c2d0152 0x155e26e8557074e 0x149c12985f10c55))))) (q (q (q (q (w 0xd2c19984cf070e 0xe941d3855f02ae 0xd944394c778506 0x31946124c798ffe) (w 0xc542ab8c770326 0x195c23d868d0556 0x161c63a828309ba 0x11742a988bf18de)) (q (w 0x118450d455388f6 0x244c298891c8aaf 0x210c298882e8b0f 0x1fb4630858706ca) (w 0x161e32c87cf0fde 0x161c1b488131631 0x1014206851e8b0f 0x134c26a8328917f))) (q (q (w 0x1a3423d8c629437 0x2bc42c383a298cb 0x19643e987d50fce 0x155c1a588bf09ba) (w 0x154c2918c5f0506 0x2bc22c3c68d08f6 0xa4c5c241a5834a 0x23ac449891518df)) (q (w 0x1f543a287e715e2 0x31d63e787d30fde 0x319263bc1c11675 0x161e2a98587100e) (w 0xa4c33388b90d1d 0x1f9c57888eb123a 0x22e632c87d30faa 0x161c63dc02118c9)))) (q (q (q (w 0x72410045878aa6 0x2bc44758293059a 0x1fbc3ea87450fce 0xd9432c87cf0fa6) (w 0xa0c0c7855698fb 0x31fe01282008aaf 0x17e42c84c7d98fa 0xd9458c88b89903)) (q (w 0x200c0518c769173 0x31f445c880f0ff6 0x173434748b98506 0x120c319823718fb) (w 0x1f9c26e8091025e 0x1f943c187d30faa 0x1914192412f8fa2 0x31fc63243258656))) (q (q (w 0xc541cf432b8506 0xd2c2ab88b90656 0x137432b82ab0506 0x1a3423d88bf0a46) (w 0x1a3a195c5530b0e 0x120c24486330aea 0x1f543f287e70f06 0x28c3e987d11676)) (q (w 0x155e45888490cb2 0x63c01e83150739 0x155c63d832a9173 0xcae26e85530b0e) (w 0x4c4097c12f0cb1 0x214211851f09aa 0xa0401d804f0aa7 0x11ec291834b18be)))))))) (q (q (q (q (q (q (q (w 0x108c23445878d1a 0x147c21682368847 0x2242234c13109aa 0x1ba226ac8fd0b6a) (w 0xee41f846e98f76 0x319401080271552 0x22fc2c3842309ba 0x2484195868d08f6)) (q (w 0x16d44014587987e 0x1a63dc8371677 0x11ec6188c3f100e 0x11a22c3c5870d1a) (w 0x63c140804f025e 0x1a3423d85230696 0x2c5c0ba8bd288d3 0x69c347861d0bfe))) (q (q (w 0x122433386a70026 0xb3c48e861d8e76 0x2c640518293059a 0x244c4838811121a) (w 0x204c427891711d6 0x187258bcaf10f06 0xa4c16682cf0146 0x20dc40787fb1086)) (q (w 0x5c412881d105e 0x11a458b836506d2 0x1a3423d88bf09ba 0x1f3c3f787ed0e8a) (w 0x1f4c3ea87a90fce 0x19643e887e50f06 0x13c45c855288d3 0x195c155818f0502)))) (q (q (q (w 0x1a3423d85230696 0x18760108c7e8aa7 0xaac1ce831518ca 0x11ec291834b0cae) (w 0x1a45cc4690d1a 0x30c445c827b18f6 0x31ea45cc68d08f6 0x19a30ecc650c3a)) (q (w 0x187413d827118f6 0x11a42a988b902fe 0x1a3423d88bf0a46 0xcac26e85870aae) (w 0x157a234cc3f1242 0x117c01d8c6d099e 0x157a01dc4b318be 0x16322a9c441087a))) (q (q (w 0x2d3c48a855f07ce 0x72406085f90bfa 0xb3416786670d4e 0x23ac48e852b0526) (w 0x2c641b28c61122e 0x317c1a5812f0aa6 0x1a3423d803b0966 0x1f3c3f787ed0e8a)) (q (w 0x1f4c3ea87e715e2 0x149a2abc4dd0cb2 0x313a202c405081a 0x3641a58557025e) (w 0x31e2206c4dd180a 0x2bc4602840d080a 0x19643e987d50fce 0x1a3423d803b09ba))))) (q (q (q (q (w 0x199c349403b8656 0x1374578891d081b 0x281c14988ea8a4f 0x1d0c58e80a90562) (w 0xd9429387eb0ec6 0x1a3423d84051632 0x17340948232880b 0x199c10b868f064a)) (q (w 0x13744a4899b146a 0x8ce01d89b68253 0x2bc4293cc2d1239 0x19643e987d50fce) (w 0x49c10b83248aaf 0x22b22c3cc4f146a 0x317c1d1461d8b6a 0x21ca45cc68d08f6))) (q (q (w 0x196460287d3034a 0x8cc45c8333034b 0x2a5201dc4dd0076 0x1632119c0230042) (w 0x22e635381c90bf2 0x31d448e82cd0cce 0x1d143f687e715e2 0x1f3c3e987ef0faa)) (q (w 0xf9c32c829309ba 0x55c0a9855f152a 0xd940338b1909aa 0x317c1cc82330aa6) (w 0xe66259868d08f6 0x199c1f3c5d70d1d 0x1c4aa894909ab 0x1f4c3ea87e7162f)))) (q (q (q (w 0x207c2c34c4f8cb2 0x2dd438745878232 0x19c627870f8d0e 0xd2c06c84dd0b0e) (w 0x9ec13882810732 0x224a2c3c32b0076 0x313e48b8b758b6a 0x1f4c3ea87e715e2)) (q (w 0x154c2c384dd0cb2 0x317c259803b04f6 0x161e195868d08f6 0x19c3878c2d0c39) (w 0x301444287ff0732 0x9ec2a9828104e2 0x11ec62f84b30076 0x161c26e832b0d1a))) (q (q (w 0x2a4617403b8666 0x161c01d81a48733 0x184c358403b89ba 0xee01d8aca8b0f) (w 0x187622f803d18d9 0x64c30e8365136d 0x1e0c633461d8a06 0x19643e88c2f8fca)) (q (w 0x31b642d80a318c3 0x1f9c5788bc7109d 0x1f4c3f787d50e8a 0x31e614986590f9e) (w 0x11ec3468c6d0c3a 0xc8c117461d89ba 0x227a636c1310647 0xe9a44fc9710b6a)))))) (q (q (q (q (q (w 0x195c155861d062a 0x31f230ec34b0326 0x85c24182310c66 0x31f60518c2498f7) (w 0x137430e8c7f8ff6 0x8b405e81308c3b 0x19c1b2810f064a 0xa04138834b0326)) (q (w 0x11ec1558c79045b 0x31fc26e827b113e 0x213230ec4dd0c3a 0x187626e861d18fa) (w 0x1e0c241863307cd 0x1f9405183e78fce 0x1f4442288850faa 0x187432c8c050fa6))) (q (q (w 0x1f941f3461d89ba 0x19643e987d10faa 0x187446388490146 0x248419584690076) (w 0x4c201dcc3f09ba 0xf9e027832b9372 0x11ec346881718c5 0x1b8c3ed871288d3)) (q (w 0x147c2168b908c3b 0x8425c80f88e27 0x195c0978c650046 0x11ec62f85230696) (w 0x148e234803b0d1a 0x1fec051846d17bd 0x1e0c2918c65105e 0x148e32c87d10fca)))) (q (q (q (w 0x148c13d8c4d000d 0x11a4346847b1862 0xf5c24e45238076 0x187402c43d78a92) (w 0x26e62d7890a8c3b 0x22ea631c1c90b15 0x30fc2918c798b5e 0x13c63645238076)) (q (w 0xa0c19983a306ca 0x110c21e862a98db 0xe8c195804f06ca 0x25e2195c3330506) (w 0x17343478c6d0cce 0x1f9c26e812f0656 0xda432c87d30faa 0x317c19982830746))) (q (q (w 0x18a2195c68d08f6 0x199c353868f0bf2 0xcac202888b08c6 0x1fbc3f684dd180a) (w 0x1f4c3ea87e70f9e 0xa0c1d183690cb2 0x1a3423d8c5f0666 0x17e42aa862a8657)) (q (w 0x199c35385e901f2 0x1ffc4218a35025e 0xcac40f88270042 0xe8c1b482cf0182) (w 0x1a3423d8c5f0506 0x1d1426e8c050526 0x19643e787ef0fda 0x18cc4d7432b8666))))) (q (q (q (q (w 0x101626e85cd0d1e 0xf9e19983e706c9 0x4a400384d512a9 0x317c26e840507ce) (w 0x1f543f3868d08f6 0x1f443f287830fa6 0xccc097832b0cb2 0x25c426a89788253)) (q (w 0x1f543f384dd0252 0x31cc19586590fa6 0xccc346847b18be 0x1f9c26e8b168253) (w 0xcac32c87d30faa 0xccc3878c68825f 0x4bc1b48c4906d2 0x317c09482710502))) (q (q (w 0x4a6195868d08f6 0x4be29c853714f1 0x6cc238846f1395 0x1e0c39d8483037e) (w 0x137460288788657 0x154435941298252 0xc9c093864101f2 0x30b44218369064a)) (q (w 0x1ffc51a82170d12 0x8c40f88270042 0x11ec62f83330252 0x4a626e8c050d1a) (w 0x1f543f38af10a4e 0xf9e26e86590fa6 0x194430983d10b25 0xf9c1668c750392)))) (q (q (q (w 0x11ec62f83a7060e 0x1fbc3a282930d1a 0x243c63888130f9e 0x1f9c5788909180a) (w 0xd2c32c87d30faa 0xf9e26e8129034a 0x14fc359865118e9 0x30b448e81911632)) (q (w 0x9ec138828100ce 0x204c484851307ce 0xec09481a5121e 0x1f9c57889210a46) (w 0x137432c87d30faa 0x4a659f803b126a 0x21540c8c0a31741 0x1f943c184dd000e))) (q (q (w 0x31ea0d2c6590fa2 0x207c3fd8a350146 0x1f9c1a584dd034a 0x1f943c187d30faa) (w 0xcaa0d2c6590fa2 0x28c2dd84890776 0x209440e87fb146a 0x9ec1168803103e)) (q (w 0x137423d82ab034a 0x2dfc3e887e50f06 0x19643e787ef0e8a 0x64442d41a58526) (w 0x1f443f28783034a 0x69649a84dd0cb2 0x1e0c5788191109d 0x1f443ea87e50fce))))))) (q (q (q (q (q (q (w 0x64626e86590fa6 0x6940c88c7d10ad 0x1e0c5d0419189ba 0x211443d87e50146) (w 0x64432c8c050fa2 0x4a401d85231242 0xc6a094cb3f09ba 0x6463f782090e9e)) (q (w 0x8c20d2c3691719 0xec63c41918322 0x2c0a01dcc3f0252 0x1b4439d4129807e) (w 0xa9c50d87128657 0x1a3423d834b06c6 0x2440e0832a87cf 0x19c0bf810f0262))) (q (q (w 0x9ec1388281114e 0x22fc26e83e70506 0xa9c50d851f085e 0x1a3423d834b06c6) (w 0x20dc1418b908657 0x286c28f842d0656 0x11ec34682a706c6 0x3104409432b8696)) (q (w 0x1374195800707cf 0x1a3423d8c310076 0x4941d1432b88d2 0xd8c172863d187a) (w 0xf9c0128023054e 0xd2c01d84dd18ca 0x2cec63243e788d2 0x11a419583e704f6)))) (q (q (q (w 0x1a2410b83268657 0xfc08043e7854e 0x8dc5bb822e880b 0x204c484836b009e) (w 0xd8c1a58503121e 0x11a617883a6885f 0x11a442d87fb06d5 0x2440518131009e)) (q (w 0x1d0c18e8a070206 0x1fac3f787630e9e 0xa543368af10fc2 0xd2c0c984dd085e) (w 0xf9e1f38a348263 0x211a217c949122e 0x281c05188630b6a 0x2bc43f587630e86))) (q (q (w 0x4c609889b688d3 0x310426ac90f184d 0xe8428fc36306da 0x64c09882710502) (w 0x2dd2291c34b09ba 0x10bc23d82ab045a 0xa0428f852305e2 0x4c4141827b04e2)) (q (w 0x204a116c34b09ba 0xd2c116881f07ce 0x4c413882810a3e 0xbc41d0422d89ba) (w 0x9ec44f822c87cf 0xf9a116c1310506 0x8b426e84690326 0x9ec13882810a3e))))) (q (q (q (q (w 0x24841a581310506 0xee01d84dd0656 0xb92098cbc90d25 0x8c01288430ca6) (w 0xcae0548c24845b 0xac21f3ca09056d 0x133c359442f979a 0x1914359446989a6)) (q (w 0x13746028b1c89a7 0xee61f8acb0076 0x147e39a87bb0e29 0x13c19f8323026d) (w 0x148e52687ce8647 0x181c3b887df0f71 0x1b0438345278806 0x16ee0858555800a))) (q (q (w 0x6a404681410156 0xc6c18e8a07055e 0x1d143a78743059e 0x1f3c3ec87ef0ec6) (w 0x31022f4c66d0526 0x138c2f4462989d2 0xc9a2f4c6591882 0x2644ee46c18d12)) (q (w 0xc7e085831e8da3 0x9ce142827300cd 0x4e2383c7ef1445 0x16fc4e5470f817a) (w 0x18ec34882af0356 0x1d8c3e287e70e86 0x1f4c3ec87ef0faa 0x19b414a86590f9e)))) (q (q (q (w 0x26fc055809908fa 0x6ae27884e3052a 0x1a3a2f8c5f10c5d 0x30b2389c6670fc6) (w 0x1fc56b41ab8356 0xc8e191836480ff 0x45a38ac7ef0e9d 0x1cd60278137081e)) (q (w 0x1cee191834b00ba 0x155a3b8c34b18d5 0x64439c455789d2 0x1d8c3a94191940e) (w 0x244a3c1c31d0ea7 0x20b449f88f90bd2 0x2c6419181190aae 0x155e01d89210e76))) (q (q (w 0x1a4239dc5b11125 0x173439d866d0fc6 0x242a39dc7710646 0x1ee659088930b72) (w 0x1f623e2c295137d 0x4d432c81030f06 0x19b43e287838122 0x1dc462787b9052a)) (q (w 0x6423b8c34b0646 0x19b43c1866d052a 0x155c39d8771052a 0xe8c490834b0076) (w 0xdaa0c8c9210696 0xe741b1836d0e6a 0xd2c01d819105e2 0x1c3a0c8c9391242)))))) (q (q (q (q (q (w 0xc8c1d14557809e 0xc8e490834b0076 0x281c2f480a310a5 0x1afe35f80048bd3) (w 0x1d0c5bf85e906cd 0x1f643f787630e8a 0x64408c86590f9e 0x4da1b3c3230526)) (q (w 0x2c6418e804f0206 0x1ce43f783a30e9e 0x19b40d58a071206 0x213447580a3052a) (w 0xd9c40688f511de 0x24841a5803b0646 0xdaa0d5c9390322 0x281a191c34b0aae))) (q (q (w 0x6fc36143678146 0xe8a2abc299052e 0x11ec01d81910646 0x6ac490834b0556) (w 0x13d41cc403b9272 0x145b186f48323 0xc8e37480588357 0xe6623680cb093d)) (q (w 0xcaa01dc03b1639 0xee01d832b89ea 0x19a2f4cbd70d25 0x8460746e988be) (w 0x1cd61268c228e1f 0xf4230cc4430c31 0xed41e943d1876a 0x1506220854087a7)))) (q (q (q (w 0xf1a2a1c4410a85 0xedc23c43c78766 0x79e01281e688f3 0x185a0f1c02503c5) (w 0x940f246178886 0x35e01180d683cb 0x119206ac02301a9 0x10f42334465887a)) (q (w 0x10e010804288cf 0x112020c0210081 0xed457640458042 0x11062208b728e77) (w 0x2eda123c443048d 0x10f421144438612 0x10f621a84528847 0xda1e7c01f079d))) (q (q (w 0x10e429d40378032 0x14ee21d860688a7 0x762228c43508a1 0x740eb41d9803a) (w 0x34600d80d083af 0x2a32303c5af1369 0xc2c5714743807e 0x1d3e1778ace8e8b)) (q (w 0x2cc23b8c29b059d 0x17ac11a4783854e 0x136e23b84da846b 0x304a3dcc30b154d) (w 0x2b7456147d385ee 0x15ae1d8856a8fdb 0x2d12293c43b0a4d 0x6c5e94813854e))))) (q (q (q (q (w 0x216e325899490ab 0x2c5243ccc4318a5 0x1b14002489f85ea 0x1636480048d8b) (w 0x16200ac6cf0029 0x1b8c02c46c98dce 0x16637580588d9f 0x6c2371c7190361)) (q (w 0x1ddc20141b18e2e 0x1b9e3e3863a8807 0x18ea375c7c90c75 0x1f7433c463b8f96) (w 0x6c63f781b08cf3 0x1b8a38bc7c30f81 0x1eb43b646e38f86 0x1db63d687908e33))) (q (q (w 0x523a8c7e50ea1 0x1f9437340158fca 0x1bae3ea86ea8dcf 0x1b3a398c7630e61) (w 0x1f7c3cb46cf8fb6 0x1afe3ef86be8ec7 0x19e23bbc7df168d 0x1f343b346798fbe)) (q (w 0x1bc63e686f08ecf 0x1c7237bc7cd0ded 0x1eec362471d8f9a 0x1dae3d0876a8d8b) (w 0x162002c7a10009 0x1e8420140598f42 0x1b7e3aa86de8807 0x1c8a385c7550e15)))) (q (q (q (w 0x1d5439b47238eaa 0xece1d980068e6f 0x1a203c407000d 0x104400343b7876e) (w 0xea61d480068823 0x1a1dac3b5000d 0x24dc00347559036 0x1e4a880068f23)) (q (w 0xf3a20ac81f0829 0x24e21e7c437075a 0x10fc1e84797904e 0xf4e21f83d287a3) (w 0xea221fc43f0e75 0x9c1da43a9903a 0x1cee00b8754876b 0x10523aac8250f21))) (q (q (w 0x19fc26d4415904e 0x1e46419894489b7 0x204a003c83f000d 0x195451e47a1867e) (w 0x1b0c2f087728f5b 0x1f063cb80668f77 0xb323e1c3b3092d 0xa4c16747c78526)) (q (w 0x1f2e0e0886a8f93 0x3da3e6c647092d 0x190c24a47d581ae 0x1f763208ae88fb7) (w 0x1f7e14b82990d85 0x1f96153837915e9 0xac43f7c9bd0e8d 0x2772409c2930f92))))))))) (q (q (q (q (q (q (q (q (w 0x1e8a40dc3a90eaa 0xcfc50f481f8d9a 0x118e231862e904f 0x22fe12e85d114f1) (w 0x24fc4b5882d13b9 0x124a484c1b71207 0x16c4451490f8c86 0x24e614d8b8e926f)) (q (w 0x251634e863d0cbd 0xa3a4a4c34905fe 0x2edc34e428f80ba 0x21824a8c34905fe) (w 0x1d5c4f38b8514de 0x213c12f829b071a 0x72c16649559092 0x242c49c829b10aa))) (q (q (w 0xd4018893312ae 0x1bfc06e80e30056 0xe3c3ab875b13ce 0x25e64f080e292e3) (w 0x25c604e816912e1 0x3724aac95510c9 0xe543ad86ff0196 0x26560b4809d04be)) (q (w 0x26be14d8bdb1761 0x25564aa89951166 0x224c4dac9af108d 0x2f6c1c6495592aa) (w 0x21ac12f89b78536 0x25544368873108a 0x14c42ad88f892ab 0x216c33986a90a56)))) (q (q (q (w 0xe543ab8a4d0cb6 0x23ac438825f02d2 0x22c447f8891109a 0x236242dc82b12aa) (w 0x24a24aac92305fe 0x2f8250fc8df05fe 0xa6c36c4a238dfe 0x2a3631e869c946b)) (q (w 0x23644aa83491289 0x1bec06f80351246 0x251604e80cb146a 0x2b0e3a5876d0941) (w 0x2e141e6846d0196 0x2b3e14d864d1326 0x24c447382ff0cbe 0x23424a2c94512c6))) (q (q (w 0x2b5e482891b1292 0x21bc43a89491111 0x251656b894515bb 0x2b8e06f8a7b0ee1) (w 0x258401a8ae98196 0x251448c8887013a 0x37c01487ec928b 0x10fc0658a350df6)) (q (w 0x28d656e809d0cb6 0x24e456ec1cb10a9 0xac14d89e7059a 0x28d456b4aed8062) (w 0x83410589dc946b 0x2d6c06e813b020e 0x1d2c3a88701063a 0x1dc401580310e8e))))) (q (q (q (q (w 0x19945c980cb15c6 0x25cc41c894b0d3a 0x12408241078536 0xb3449c81210396) (w 0x1bec37e89e70e1a 0x27408341218536 0x246444388e50692 0x251451a892f133a)) (q (w 0x21444a48864820f 0x22d24a2c8671096 0x232446588af1292 0x22ac4a488a8946b) (w 0x23b256bc88f112a 0x233c47f89011292 0x251451a8ad7020e 0x16ea083c82b10b6))) (q (q (w 0xc74354820d099a 0x216e14d867316b6 0x97c4b889b710e5 0x22040bb8bdc928b) (w 0x2514258899510e6 0x2bb406e494584be 0x1d5c3ad86ff01c6 0x221c04e8169071a)) (q (w 0x25144a589731232 0x287c32e491984be 0xd44aa865c928b 0x255636c86fa9293) (w 0xa6c491803501be 0x252457449b78196 0x236401a8ae29293 0x252431e869d0692)))) (q (q (q (w 0x252604e80cb136e 0x24c44738acf1421 0x23424a4c94912c6 0x26de482891b12a2) (w 0x287e437895110e9 0x5ac090c12101b9 0x247c492892909d6 0x28d6065809d102a)) (q (w 0x5ac4aac95501b9 0x2516065809d128a 0x13ac3c7c5310f1d 0x1a741a488df11d2) (w 0x28d44a2863d0c96 0x287c4a484b108da 0x4824a2c9b70536 0x2634275816b0196))) (q (q (w 0x25d404e89490962 0x26dc444883d129e 0x1e3e236878e8243 0x2b72090c9450241) (w 0x4844a64945839e 0x1a9a090c82b1232 0x246652686731902 0x173402481bd0455)) (q (w 0xbc0dd8014837b 0x56053804b077e 0x5436181bd0d91 0x72c48c8b930d32) (w 0xb3406780cd0392 0x214c42b83d1059e 0x1d6439688590ff2 0x2e14430864d1272)))))) (q (q (q (q (q (w 0x97c1c6875713ce 0x29c36140158536 0x218c22786c9020a 0x21a45c986af0c1a) (w 0x14ac29880cd0396 0x153c2a582cf059a 0x217c27581711356 0x1fe442980150962)) (q (w 0x1d64386878b10b2 0x193449c875f0f56 0x1d5c4f38b8510c2 0x5614d825f071a) (w 0x219400a895110a1 0x219c427884b108a 0x56083882b0242 0x23e4017c4eb18cd))) (q (q (w 0x38c01a88f30962 0x1d643ad89cf0dfe 0x27412f8169072a 0x29c4a888ec814f) (w 0x23fc480884d10e2 0x41c4158015119e 0x1bfc0658baa802b 0x2ec4258875b1186)) (q (w 0x29e436809d12e2 0x22c405389511169 0x232446588af1092 0x56083882b002a) (w 0x22a44da89511129 0x224c448886b1156 0xb3200ac015111e 0x26bc58e40a7928a)))) (q (q (q (w 0x1dc2082cae71532 0x1fea053c29b014e 0x5440387ff132a 0xe3200ac2c91056) (w 0x1d443ac410784be 0x48612f838d063a 0x4dc39680470455 0x4841c681030eb2)) (q (w 0x163c41941bd84be 0x1a9c2fc858a8e1b 0x1ffe14d8bc68e5b 0x279c3ab81071595) (w 0x6ec42d484f8ffe 0x1dc40de808d0282 0x19945c985cd0242 0xa6c08c869d0d42))) (q (q (w 0x1d5c526871513ce 0x214c3fc8355020e 0x2a6442788491096 0x1cac1084015802a) (w 0x15744a04005800a 0x6ee2d68ab48243 0x29e20dec6a10bde 0xd5c0de484f888e)) (q (w 0x5600a8105037b 0x41602c87bd0a75 0x1a9c19082410b86 0x5400343218ce6) (w 0x1b6636c8738802b 0x25f23dec0a30561 0x279c5c2885b94ca 0x21fc5d8885f8eae))))) (q (q (q (q (w 0x2b9c0de86d90f7a 0xe24155830f0526 0x26f450e41bd8592 0x212448cc1070eb2) (w 0x230442f81069293 0x6f44a486d90f7a 0xe24155830f0526 0x1b6450341bd8592)) (q (w 0x260c433891b0146 0x253400a8293037a 0x6f604882c6802b 0x1a9c3e385f918c5) (w 0x252651f86a690bf 0x25c634e86450589 0x2546490895111ad 0x8aa4cac4710905))) (q (q (w 0x1ef2024c2610092 0x2544415829b0db2 0x38a00ac01515ce 0x29e20bac03102ea) (w 0xc7a130c52f0a6a 0xc8c39587090422 0xd34583431f80b2 0x2a6400a894c8db3)) (q (w 0xe645d68482802b 0x1d043c587010f0e 0x2546065846d0e72 0x26d63648767079d) (w 0x1a9a00ac015000d 0xedc32449b78bfa 0x6cc0df86d0943f 0x26da51ac1790da3)))) (q (q (q (w 0x2b3e339838d146e 0x2b5e26f84e70ef1 0x127256ec2f30cb9 0x4e2571c6a51476) (w 0x9440f14ae9869e 0x7242c741e38b12 0x292e1768a4a95db 0x26da57ac1771281)) (q (w 0x31742c44b158ce6 0x2cc63398b38962f 0x2cee04e84eb0905 0x1bea5a2c9cf0911) (w 0x2eac24f8b478f16 0x5a44404b6388da 0x193c4ef4b7382ee 0xb840a980d493bf))) (q (q (w 0x277c46b4b7585ba 0x2e3e00a8b3f16ef 0x1dea5c8c9cf1741 0xe325d0c4510d7a) (w 0x281c4de8bad8eb2 0x2f360dc8afa9793 0x2f225e9caad071d 0x2a641348bc98146)) (q (w 0x6c00c80de97c3 0x2f265e48a98981f 0x2c72611c5ef1569 0x5a461186a106ae) (w 0x30c62368b3a984f 0x28c61ecbd3140d 0x309c620ca99187f 0x5dc0fb8bf6984f))))))) (q (q (q (q (q (q (w 0x16cc45d84b11186 0x22c414a864f0cb6 0x2f2412f8c271166 0xbcc59f4bc997c2) (w 0x2f86490869d176e 0x248c2588c311251 0x1ef43a087870b66 0x21d432782950cb6)) (q (w 0xd5c1a688ed120a 0x193c56e4be197c2 0x309e49188f317ef 0x22d645a8bf71161) (w 0x2f12618cbf7167d 0xbcc1d383a106da 0x83c35e86e09887 0x1361158229009a))) (q (q (w 0x15bc34c86650c75 0x834371420f8b9a 0x58c06286c90d86 0x7cc2b682ad01be) (w 0x5d414a81b903ee 0x137c107804d04ae 0x2e5424183c30782 0x24a40ba846d1676)) (q (w 0x16cc32d8c270962 0x2494482864f052a 0x28c4768815123e 0x1d043c387011466) (w 0x6e45bc873f0e5e 0x2f245f088b51862 0x5600a8ae7171e 0x20aa026c3550d39)))) (q (q (q (w 0xb9c15f4015802a 0x7de1dc843282c7 0x1a92107c4450a99 0x544a642298bfa) (w 0x5560aa80d4802b 0xe3a12bc4b10cc1 0x1a156cb31146e 0x1c7c3844015802a)) (q (w 0x6b4266810b03ae 0x1a9c06180c70486 0x2d6c18e8b150d52 0x1c545268771059a) (w 0xa6c1c7875713ce 0x14c45b144338ce6 0x1f4020456d8196 0x1bac3f946e187da))) (q (q (w 0x1dc453d8baa8dc7 0x5600a88988dd7 0x1c7e33985ff0d4d 0x19cc40ac5350d51) (w 0xebc1d88706916b 0x10ec21c86a49253 0x2e3e09f86a896c7 0x2eae23784c30905)) (q (w 0x2f260b0814501b9 0x99c5f0c1730725 0x30c612d838c984f 0x1212624c161071d) (w 0x58a627c3af0756 0x1afc38d41638546 0x120c20d84fa98a7 0x1b3c3ca846d157e))))) (q (q (q (q (w 0x1e6427d47959756 0x106c24247998d8e 0x139c2a4441b8906 0x106c3bb4c5f888e) (w 0x31961348abc98c7 0x31a621a84390a99 0x1d84635c2690719 0x106420b848898db)) (q (w 0x6c00c80e098e3 0x31d60bb838e98e7 0x19643ec8c798ec2 0x31f626f854a98f7) (w 0x31fe494829b11dd 0x1e62640c23d0d4d 0x2eac2418c838836 0x321e0b8838e990b))) (q (q (w 0x1a72644c7df0ee5 0x11742ae4c8b9726 0xc40b380e2991b 0x157622c855c82cf) (w 0x1aa200ac5b10029 0x323e526855b0a56 0x41c4f1c9e30cb1 0x324e0b986c89923)) (q (w 0x25161668945059d 0x22325c4cb890cb1 0x5444c4c9584ca 0x303c6278a78992f) (w 0x326e5bf880c9933 0x32761d783ab0901 0x13e20a0c1410639 0xd4446144f98eea)))) (q (q (q (w 0xd4446347759102 0x24fc53c4c9f910a 0x180c3534ca1905a 0x328e4fe89c28c07) (w 0x1b94652c1b30d7d 0x24c04f8ca4994f 0x309c50382af0dca 0x1d845198c311892)) (q (w 0xa0c01d4ca5852a 0x1ff443b8a788077 0x32ae11e85269953 0x289a09dc13b0639) (w 0x4ec1c74cad8cda 0x32be29186a88277 0xe841d382811631 0x32ce12f8b7c9963))) (q (q (w 0x328265ac4e91855 0x1d840834ca192d6 0x1f9c3c28480996f 0x32ee2748c2c9973) (w 0x148e60f85230cb1 0x30b265ec3b51831 0x9a45a94cbf89ea 0x280a5a9c66d02ee)) (q (w 0x28fc5e34a0389d2 0x330e14d8b311983 0x290a5a9c4e916a5 0x192c5ce4a4384d2) (w 0x331e3b6874a998b 0x1a4a658c3451961 0x32e623784e31972 0x332604e81691735)))))) (q (q (q (q (q (w 0x1704085870b0ef1 0x234385c31b063a 0x12c42b0408d863a 0x78c2c74ccb88ba) (w 0xd141d341e38c9a 0x28245784ccd8506 0x28241574ccf86ce 0x14c43524cd18d22)) (q (w 0x1ea637f87a899a7 0x21ca658c2ff1961 0x298c34b4cd5868e 0xa7414f86be94c7) (w 0x32406289dc99af 0xa8c17582e099b3 0x337631a86a699b7 0x243a66fc09b0561))) (q (q (w 0x156a3edc7db084e 0x1ba227fc4ff0a7a 0x1ba62ad85610a7e 0x329a3b3c7670ee5) (w 0xee41f7490f837e 0x26f44e78b5c994f 0xa9419c82be96bb 0x193c179865e99c3)) (q (w 0x9de145827699c7 0xe62145c0a91025 0xaca672cbc7198e 0x92410c4ce7838e) (w 0xe5400589788433 0x1ac2005c09f15f6 0x3382128c24f04a2 0x1c5c3ae49798606)))) (q (q (q (w 0x1d760b2838e8e2f 0x3386475866d1201 0xf1a5f1c3b317c5 0x109c1e34ce99602) (w 0x143434e4ceb8926 0x2e5e1828b9699db 0x1922677c16b01b9 0x372678c64b0cf6)) (q (w 0x197a679c49f168e 0x2eec1c64cf5894e 0x1c1c39c4bbb84d2 0x33e651680dc99ef) (w 0x204a67dc1690906 0x94c30b4cfd8146 0x34063b6874099ff 0x340e051895117a1))) (q (q (w 0x120c24e89cf0f19 0x341e2758d0588da 0x63c684c287074d 0x34360bb83929a17) (w 0x196a687c9cf0905 0x344e3268d118956 0x345633f85050d39 0xac268bc2931419)) (q (w 0x2a41ca8d19955a 0xbdc32e4d1b82e2 0x153453083929a3b 0x197268fc6af0a56) (w 0x171c67f4d21861a 0x28c4a887bc99ff 0x28dc6864d238526 0x127c3198b389a4b))))) (q (q (q (q (w 0x1d5c3c58a4d1a4f 0x18e424f4d2998ea 0x213a695c0cb178e 0x1414249484f889e) (w 0x34be3388a789a5b 0x1272698cb590599 0x19bc6974d3388da 0x296e52d84809a5f)) (q (w 0x317e27383bb18be 0x188e1c987170c45 0x153238bc3550581 0x1fcc6934a6194c2) (w 0x349e3a587490eda 0x31d2213c4270791 0x29f43e44d199a32 0x34d6225854c94fb))) (q (q (w 0x58a269c4d305bd 0x5641c84163868a 0x34de5028b608723 0x34e632782f90cc1) (w 0x12025f1c0b517c5 0x3421ebc7ab07ae 0x2c6c5b04d3b810e 0x343e68787a69a7b)) (q (w 0x34fe1c789e101c1 0x307a6a0ca33055d 0x29743494d43949a 0x11b42748b5094bb) (w 0xadc2ab82b096a3 0x17fc2fd8a789a8b 0x352625586609a8f 0x29e46a5c6690d21)))) (q (q (q (w 0x352a45fc25d117e 0x18cc60545d18ba2 0x28c5a686930f7a 0x28cc3c2842e9817) (w 0x28c60587eb0fce 0x352e17b8a649817 0x134a511ca2301c5 0xac2269c1470296)) (q (w 0x1b2435f87df0126 0x27c3ef4d4d8dca 0x354615b82af1a9f 0x354e04884dd0925) (w 0xada4fdc64f13f5 0x26c0b48bc39786 0x14cc2968a789aab 0x355e0ac80f68a5b))) (q (q (w 0x295a6acc64b0cbd 0x295e5dd85fd04d2 0x2eee13381790729 0x1a4c6adc547183d) (w 0x1d244fe87f31abb 0x35726afc6670e8e 0x1ce44e28a4d0fce 0x357c16681eb055e)) (q (w 0xaba6aec6670526 0x1dca6afc2cd03d6 0x1a4c348841f09c2 0x358e33586929ac3) (w 0x2e5a6b2c27b03fd 0x2cc24c4b978c96 0x17e44a487c69acf 0x25262c785890392)))))))) (q (q (q (q (q (q (q (w 0x28cc3a68d5f0719 0x345a6afc2930ec2 0x7443e38747137a 0x35ae66b82d09ad3) (w 0x35b605b8be514d9 0x35be04a80a10d7d 0x29b26b8c64d0b1d 0xf346194a6d816e)) (q (w 0x28fc1694d738196 0x2a0c2a54d758d4e 0x18e42504d778d52 0x38436b87f69af3) (w 0x21e26bdc1771672 0x1ec665855f099e 0x11741fa804100f2 0x335c3724d7d8962))) (q (q (w 0x5dc274854a9aff 0x26ee17f89ba9b03 0x1a4a6c1c2ff1ab1 0x27726a9c2b11aa6) (w 0x13e26c2c1cf0396 0x1a9c261841f0b7a 0x1fcc5b08693183e 0x1d1c3a4809b13fa)) (q (w 0x199c0658bc71026 0x28c43de4d878526 0x28c606582930146 0x273c2748aef17bd) (w 0x192c5384aef93fa 0x19a42ea869097bf 0x362e13f86269b13 0x1ac26c6c635178d)))) (q (q (q (w 0x183432886af02ae 0xe7c26982469b1f 0x134e1b786530742 0x162a6c8c17f00cd) (w 0xbec0ff4d938c12 0x63c6c84d958512 0x365e0db86c29b23 0x1afc6ccc0970561)) (q (w 0x366e0db81c70fbe 0x1b2257cc65115f1 0x51c07e4d9d8e3a 0xbd44d941478202) (w 0x2bfe17a8afe9367 0x1a42602c4eb1809 0x178c1578d9f8c6a 0x13946b14da1838a))) (q (q (w 0x13bc04d8c2489cb 0x15562aa810c9ac7 0xdac03380d305c5 0x19e183828704ea) (w 0x1a42069c4cd0aa9 0x2882171c6690ba6 0x2f5c347455586a2 0x2a6e2528a9a8d1f)) (q (w 0x368e20a82a9143d 0xb6a657ccaf0cb1 0x296c2a442db95b2 0x28f61da8a3c94b7) (w 0x297256cc6671801 0x26c42e4c0189de 0x1ec1014da58152 0x13d46334da783fe))))) (q (q (q (q (w 0x2e145b486929b53 0x1a143594b698536 0xb407146858a7a 0x53406a4dab813e) (w 0x2e6e0bb8b9a829b 0x36b63298531133d 0xc6c0d4823913b9 0x171c30c4daf82f2)) (q (w 0x36ce1a88aca9b63 0x32b26dac351058d 0x343c2a54db793fa 0x205640a86e49a1f) (w 0x1ac262dc52b18b5 0x12426dcc3710c22 0x1cdc3bc4dbb8766 0x24ac13288c48e6f))) (q (q (w 0x36fe26e869c9b7b 0x19cc598829b0dc5 0xa9419e83288dc7 0x13d40984dc18d02) (w 0xcec1604dc3813a 0x371e2588bea9b8b 0x343a6e4ca0f1719 0x18ba687c17109d6)) (q (w 0x1a9a6e5c3c90852 0x177c5b04dcd8c0a 0x37460a687e49b9f 0x374e011802505c1) (w 0x30e2675cceb0929 0x150261cc9cf13fa 0x36c4316415782ae 0x93c0f34db18c5e)))) (q (q (q (w 0x375e33386a49bab 0x54e170815305b9 0x14c459c86330939 0x376e1718d609bb3) (w 0x2a62226c44d0a99 0x2c6c58a4ddd854a 0xe8413a8d909637 0xd346084ddf873e)) (q (w 0x34d62988d349823 0xa9c0ed837505b9 0x17c021874e9bc3 0xf4601383d08e9f) (w 0x378e1b182a705b9 0x2e326f2c4e91815 0xcf434e4de78c96 0x37ae31986909bd3))) (q (q (w 0x2da26f6c9cd01b9 0x2fe43e34b698cda 0x33be0658cee97f3 0xb0a6f7c5eb0d35) (w 0xcb26f8c6410606 0x51c06b4217842e 0x3040ac80fa9be7 0x33ee27a8cfa9beb)) (q (w 0x18ea6fbc29b12a9 0x37ee5e38df98e9a 0x35fe018802b1afd 0x10fa1e9c02707a5) (w 0x2c4573443f804e 0x37fe05b882a9bfb 0x2b2a6d6c64f1b59 0x193412b4e019846)))))) (q (q (q (q (q (w 0x1646326859084af 0x337a103c30d040d 0x19ac65c4cdf852a 0x2b566e98ad49973) (w 0x32a200ac1e90029 0x10e41304ca990fa 0x206e39d881a84c3 0x4ba2a9c5530dd1)) (q (w 0x6c66c412f8872 0x336600e8d848dd3 0x213a296c4390a59 0x10ec6a34435886a) (w 0x351e00c8d7e909f 0x3212694c5311a51 0x10e43ca4c858872 0x22fe13588be8f2b))) (q (q (w 0x1f846bfca4d1671 0x361627486670d26 0x380e01280270b19 0x28f2702c6871531) (w 0x10fc32d4e078caa 0x33ee04e8cfa9c13 0x2cfa642cc4f1909 0x379c32d4e0b8546)) (q (w 0x1a242e4832e9c1b 0x384625a8b369c1f 0x13ac054846d1819 0x38453d82d29c27) (w 0x385e5ac8b849c2b 0x5ea53dca7b059d 0x6cc361461d8c3a 0x2c46e24e19837e)))) (q (q (q (w 0x386e2988d769b8b 0x376a70ec4ef02e2 0x27f415b82af1a9e 0x138453c4d4f937a) (w 0xb8c5b086930bc2 0x13b434b4e1f8cce 0x350c3ab4e218bc2 0xa945104d4398ea)) (q (w 0x17243604e238676 0x2d0c50486948d83 0xc2c6be46958cda 0xa3458c4e2597b2) (w 0xb12713c3a70742 0x1f341624e29854a 0x4de08881369c57 0x189a716c1c30fbd))) (q (q (w 0x333a212c62d084a 0x1454645462789d2 0x333e04a89949917 0xada717c0a30905) (w 0x26c5cf8e31945e 0x29605287de9c67 0xac271ac2a50581 0x38de4de89fd169a)) (q (w 0x38e634d842d0d39 0x345a71dc30314c9 0xf4271ec38d155a 0x5a457d4e3f896e) (w 0x16cc4af4e418136 0x16544524e438b5a 0x16b44c74e45914e 0x23e2722ce450b36))))) (q (q (q (q (w 0xa4c5e34e479672 0x392e3338b389c93 0x393645182691311 0x393e4718269111d) (w 0x392a728c58b07a5 0x1a045354e53949a 0x229c0e088e29cab 0x2640d58d3a9caf)) (q (w 0x26435f41ab8156 0x28bc06e4e59993a 0x39763f886a69cb7 0x275a72fc9e705a5) (w 0x37944c44e61955a 0x398e4bf88e310c6 0x39961c689ff15e5 0xf42733c4e914c5))) (q (q (w 0x35241e84e698962 0x342c1b28dde9cd7 0x129c7064d0b866a 0x39b617f82be9bbf) (w 0x2d82737c1391639 0x2f72738c38d13fe 0xba415f4e7382d2 0x96413186e49ceb)) (q (w 0x98c53c4e778eee 0x79e2bc81e69cf3 0xb4a73dc4ef1859 0x9541c64e7d83a2) (w 0x3a063ef86c89cff 0xb02741c33d0581 0x2c72742c2a305d6 0x35bc3724e878166)))) (q (q (q (w 0x155e2ab8b789d13 0x34aa745c4c30d25 0x34343ab89e70f16 0x3a3e70c87729d1b) (w 0x8a2748c6810d3d 0x2c47424e938c66 0x29605282b69d2b 0x1a420a6c14d05b5)) (q (w 0x33641684e978bbe 0x13de27b86969d33 0x177434b4e9b8bba 0x3a760d389dc8bbb) (w 0x33f274fc3cd0939 0x9ac1ca4ea18196 0x3a52752c1791d47 0xcdc34d4e9586aa))) (q (q (w 0x3aa617b8a529d4f 0x27e2693c5311a4d 0xef45ca4eab8c9a 0x3abe15382e09d5b) (w 0x1532758c51b1639 0xaca20cc54b0832 0x1c240854eb3945e 0x1cf639e82ae9d6b)) (q (w 0x35225cfceb3173d 0xd047484eb385ee 0x1f404182049d23 0x20e735858e80fb) (w 0x3952674cce90921 0x178427c4e6b8686 0x3ae60db87ba9d6f 0x1e4275dc415143d))))))) (q (q (q (q (q (q (w 0x1a1c5c64ebd83c6 0x6063cb81809d7f 0x1e821b2c79706c9 0x1e5c50b47a18f2e) (w 0x1dbe3cb876e942f 0x2b52268c79709a1 0x1e5c1394ad58f2e 0x227e3cb889e84e7)) (q (w 0x2d0258cc7971631 0x1e5c6234b418f2e 0x1fe3cb807e988f 0x2f121b5c79706d5) (w 0x1e5c13b4bc58f2e 0x32c63cb8cb084ef 0x3642621c7971885 0x1e5c0334d918f2e))) (q (q (w 0x389e3cb8e2680cf 0x342a566c7971599 0x70444647978f2e 0xd5c5354d0b838a) (w 0x29841c74ec18cf6 0xd45f74a6182ee 0x16cc2cd895c9d87 0x226c2cc88a49d8b)) (q (w 0x14346744ec79d8a 0x3b2e1328d0c9d93 0x20e3c881df0105 0x21fa766c0250765) (w 0x3ab2767c97b0a2a 0x2e4c5354ed19452 0x3b5601282da9da7 0x3b520f2c25103c9)))) (q (q (q (w 0x6042a942518046 0x134e2698ae08aa7 0x3b5645585b312c5 0x192276bc6110f81) (w 0x2cca76cc687054e 0x18345704b33854e 0x3b7626e8af09db7 0x2ca276fc4150765)) (q (w 0x2a62285c50b094a 0xd0c1944ee199be 0x3b961bc8a989dc7 0x1a773c1db0f81) (w 0xa9c1724ee99d62 0x16bc4af4eeb86f2 0x19ec2694eed8b52 0x164e309859289a7))) (q (q (w 0x209a309c67b0d5d 0x2322142c7a1050a 0x32aa413c357020e 0x38fc2c74cab8b7a) (w 0x3bc625a8ea89ddf 0x12526d7c1651b5d 0x146c6b34ef38766 0x3bd633d86b09acf)) (q (w 0x1f0277bc3410d35 0xc345d74ef98312 0x3bf612e838c9df7 0x1f02592c4dd1649) (w 0x81277fc1950306 0x161a033c1df00ce 0x3a9453c45878d06 0x3c0e0448dae9e03))))) (q (q (q (q (w 0x232782c0a91a1d 0x62456a408d8282 0x3c1e3ab8c868283 0x199c0c886390261) (w 0x97c5e64f098152 0x3c162368f04979b 0x2872600c6671801 0x1d6452689bd16b2)) (q (w 0x28dc5984f0b8eae 0x41a786cc87146f 0x1a0450f4f0b9e16 0x3c4615386551e1f) (w 0xf5a074c0e90281 0x1fc43fa89cf0eda 0x2ab45b2414188da 0x3c12789cc6b07af))) (q (q (w 0x3c16450886b0a62 0x19544a682f90cb9 0x77c32a8eee9e2b 0x38763338e1c9ddf) (w 0x27de17582a313ed 0x3c3c1c2805d0089 0xb8416f80f703c2 0x11632a8dd301d2)) (q (w 0x152a0f0ccbb000d 0xefc24042df82ca 0x1c40b285471036 0x24d41c6838f16b2) (w 0x283414b82990c72 0x293444c8c3111ae 0x1f6451987610f9e 0x3c5432c87d1139e)))) (q (q (q (w 0x28366d7838c9037 0x2a6251aca35140d 0x3c5e46b8daf8f8a 0x259645685b912c9) (w 0x22ca40dcf151036 0x2e1c48e4f19820e 0x41c46548cd919a 0x186c7004f1b867e)) (q (w 0x395672a882a9e3b 0x395278fc0b31055 0x6fc7814e559036 0x2d94503831d071a) (w 0x244414a8673071e 0x3c864b3893b1052 0x2704215c42b078d 0x29ac28d80b30272))) (q (q (w 0x4d2791c0f51383 0x19fc07480451716 0x3c62022c6550c8a 0x1145354b87970e) (w 0x3c84059851b1e46 0x1f3c38a8e551036 0x19643ec8a330ec2 0x2cc444940459e2a)) (q (w 0x1f3c52680451717 0x11672a8f150cb2 0x39563e78a4d1661 0x223c78cc5b911b1) (w 0x11678a80451e43 0x206c0228ed31309 0x3c8e59888b2808b 0x22b2466c8cd170e)))))) (q (q (q (q (q (w 0x1d8451988cd1716 0x19643e787d9149a 0xd5c1a18f21119b 0x1aa2022cf15008a) (w 0x392c4654b878a8e 0x2e2e32c87cf149a 0x3c9626e8c2d000d 0x1f0a793ce4b107d)) (q (w 0x307479387a10c86 0x405647a18166 0x1ca439586f100b2 0x2d8c09c80470426) (w 0xa640ac816502f2 0xe5415b8635052e 0x2e2c12f81b9143a 0x20ac0598f250f42))) (q (q (w 0xc6408c80d91862 0x28cc3b087cf149a 0x2e3432c87d90e62 0x392c45540019e2a) (w 0x293400088ad008f 0x206c78a86590f9e 0x394c3e74001808a 0x23a447380ad8cb2)) (q (w 0x60228f150002 0xe3a09ccb311235 0x293409c8c2d1ab6 0x19643ec87610f9e) (w 0x1bc60e08b648427 0x28cc10988ad123a 0x1962109c6590fb2 0x84c47488d11caa)))) (q (q (q (w 0x1f643b08f1a8427 0x2e1c61647298cb2 0x28741ca86350e52 0x293419f8b8b04be) (w 0x1f6451987610f9e 0x1f3c52680470cb2 0x479089650cb2 0x678a80450426)) (q (w 0x11643d85b910d5 0x321c43f4047980a 0x1ca6643886c8427 0x84c34e848b0c91) (w 0x1f643b08681008e 0x19541538f210cb2 0x21ca023c0011e2a 0x122e64382139662))) (q (q (w 0x122c324cc871115 0x1e86643886a8e63 0x1f6452687610e61 0x3c5402386590f9e) (w 0x16e443d40478002 0x97c1ca81710e63 0x29415747298e52 0x1d8439487a0814b)) (q (w 0x1ca61a086590fb2 0x1d843e78a4d0915 0x1ca432486590fb2 0x3c5432c87d90ec2) (w 0x1cc2023c0470002 0x39ec435448b990e 0x1f643b0848b1156 0x1f643b086490cb2))))) (q (q (q (q (w 0x3c5400080470cb2 0xf3c20b87668003 0x2aa42a4866f0ce2 0x1e2c2988b391bb2) (w 0x1f5c3d587cf149a 0x122e00f8c32808f 0xeb46ec46498036 0x26d2394ca4d0f16)) (q (w 0x14c46994731886e 0x34404789be8ecf 0xf3c3b4808f9a76 0x1da6298876716be) (w 0xf542bc82c901b2 0x1d843ae87cf0f16 0x20ac78a86590fb2 0x210c78847a1895a))) (q (q (w 0x30c43688a069037 0x5e440d891d16ca 0x25dc4a9884102ca 0x1e84456838f130a) (w 0x28cc3b08001095a 0x1b4678a86590fb2 0x19643e7878b0ed1 0x16f478085268ed3)) (q (w 0x2d846eb84e109da 0x260c2988c31185a 0x259c49d88291142 0x1f3c526875d0ed2) (w 0x1f444fe87d90ec2 0x3a3c15747698cb2 0x19a43358099083a 0x309461d8b4d0d2e)))) (q (q (q (w 0x26844c284e9196a 0x21044a98977115a 0xb2406c86d10ed2 0x425683d50af2) (w 0x1f444fe87d91466 0x2ce2368cf150cb2 0x1dda3b4ca4d0cde 0x1e862a5841909be)) (q (w 0x5940bc8c310e61 0xf3c3b287690f42 0x1e2c3b087ab0ece 0x19643e787d90fae) (w 0x23a444788dd0a62 0x1b4440488d511b6 0x15e400083d5095a 0x1dac39040019e2a))) (q (q (w 0xa6404b89be8da3 0x1da670c80a4812f 0x5b60ae816d0d91 0x649080011281) (w 0xabc0df81b30ddd 0x28cc31c8475137e 0x13f23b5c6590fb2 0x1d8c35486670ce2)) (q (w 0x1f3c526808f0dea 0x5bc22644fd8cb2 0x1e8604386ee889b 0x240dc3571da5) (w 0x2a463340019c0e 0x27dc000484189d6 0x222e1518dc48003 0x21b2456cc871639)))))))))) (q (q (q (q (q (q (w 0xe341c7825f02e2 0x22b248ec33911d3 0xe52456c7d90ec2 0x4456495384be) (w 0x1962000cf150cb2 0x44a048ad915a 0x94c2c540019242 0x259628481348b17)) (q (w 0x10642a682671741 0x92419349778726 0xc8a124c37505b6 0x1aac1c7860502f2) (w 0x1d7404786f90eba 0x1f643b087cf149a 0x16c444c408f8cb2 0x106c37c8d3a86eb))) (q (q (w 0x5e437ccd2f0646 0x2cc454c49b582ca 0x96c1e6852693ef 0x1d841c9841912ee) (w 0x10dc3eb87ab0fb2 0x2e2e3408b34970f 0x19c430289b5170d 0x2d9c59c86ab0cde)) (q (w 0x1f444e787cf149a 0x10dc1d6846d0a62 0x6c00f84a2936b 0x220c1e6887a9743) (w 0x356e0b889e4983b 0x1272047c08f093d 0x37161d683af0a62 0xe341c782670c39)))) (q (q (q (w 0x39ee17c8c129cab 0x10ba747c375129a 0x21fa217c9bd139e 0x3bda443c887095e) (w 0x36144b14ed38d02 0x384c31a8b509def 0x13d47844f018152 0x18043738e5c9e13)) (q (w 0x36144ce46e78ad2 0x3c462a3838e9cbb 0x1d9a78ac5a712c1 0xf340b884eb0da6) (w 0x3c6e19d82c68da7 0x32ba790c5a31299 0x3c964c889150ce6 0x12e2793cf211269))) (q (q (w 0x30144414f2988f6 0x18041304f2b91c2 0x3c5a130c6a71b9a 0x3a407b80911e1e) (w 0x1e2c04740e99ba6 0x21f4047c6590f9e 0x3cb6298886f0ffa 0x293424e857b0d55)) (q (w 0x3cb22bdc7a50f16 0x564796c54b09d6 0x14c4236857b0592 0x2446878b1c9e5f) (w 0x14c42368f2f01ee 0xbd406c80e91e56 0x91410240e9807e 0xa9c16b8245870a))))) (q (q (q (q (w 0x94477382da85af 0x6240be82d71dcf 0xb5e747803f05ea 0xb5c07b80911e2d) (w 0xa9c747803f05ea 0x13ac2bd854a85af 0x14c42368b1d02e2 0x407482d71e56)) (q (w 0x3a6794894d1d1e 0x235c298846d011d 0x1e0c3e08017104a 0xb64122808f8592) (w 0x3640c4817d1dce 0x3a3c794803f05ea 0x49c546417d81d2 0x18f432082d91dc6))) (q (q (w 0x3dc07482030686 0xbd4794803f02fa 0x278c1c641279d1e 0x2440938f16848b) (w 0xfc17a817d01ee 0x2cd2093ce8f1e52 0x19640238f2509ba 0x49c4a1896d0a62)) (q (w 0x18f479483d50002 0x2446ab40e981d2 0x14c42bd8f2c824f 0x181437c417d88da) (w 0x273c24f86a90d56 0x1f3c3e8878b149a 0x21dc3fe887d0cb2 0x5f40b2817902e2)))) (q (q (q (w 0x3a4795846d0a62 0x253400082c901b2 0x1f3c3c58b5e81d3 0x19620bec6590a62) (w 0xb665af82d78d6e 0x253407480c102f9 0x3a472e81e101d3 0xe40c480f681d3)) (q (w 0x1ade1db87c28af7 0x236237cc3cd1bb1 0x1be449a47c38b46 0x19643e78a4d0f16) (w 0x39ac64388828df3 0x3c9432c87d90ec2 0x3a400086f912fa 0xe3c781838c966b))) (q (q (w 0x1f6438a8761063a 0x3c14a86730f9e 0x24f42988b349aaf 0x18cc24f493d81d2) (w 0x1f3c3c58a4d0d52 0x1aa259ac5310cb2 0x30459a4e5d8c66 0x24d42d18790966b)) (q (w 0x83c3124ee38002 0x25fc2e68a7902f2 0x1d745b085f90c02 0x1eac6eb82291b9a) (w 0x1384526876113fa 0x1f643e887d709da 0x199c32c8c2d0f9e 0x20a449d89830a62)))))) (q (q (w 0x83e256897d12ce 0x3b8a114c7c311c1 0x3a4000893d041e 0x1272000c921129a) (w 0x12e2074c78b1cba 0xa8c74782f513e6 0x11b4687420f8002 0x3a140488b1d1056)) (w 0x7c3867a 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,42208019458415513488899451872347152481),(2,2150098839976533167854894152990724),(3,2064508),(5,2398315446752919101445),(10,66498742336049359281422377),(23,1531277205324406804),(27,9740205152083120300036),(29,40046908306449711013435598026268213301),(32,92369178460297),(33,109961364504713),(34,900812294920806428),(35,62642445466996144967280676786017992770),(36,90673421170501635002310673),(38,1139548159443640477),(44,14942214005766452543494),(51,4990044749133920792454660816437382),(53,175926222659593),(62,941353488532947089),(63,105015240040582),(65,75264709028462819206832230),(70,427414925790639929659021419506189495140375),(71,1146444366431866809851366926275694350429744678318744543256),(75,66524010487827),(82,119997251088368065554128902),(83,6287740115727599337909132443385860),(86,69827377963105),(104,10256632915856673923090),(105,1926992337962773258603244275417092),(106,10604445847),(107,12215107735),(115,55617081717386495095152791),(116,1860196661348515910),(130,2271904730338006148787891343589382),(131,175926222889001),(144,999920077515260000),(147,6789090952340601839637),(148,8892235968219786322073),(151,314468810017930061360973086726),(152,4612235508165166907412),(155,66499000599488434414002316),(156,14094447481683300024417),(157,96725650673923516201844767),(160,14130642861308592693321),(163,7969822189595405746312),(166,7010591510957521068184),(169,9076626847213796245663),(170,14966522007),(171,123160269373631),(177,106115154485421),(179,10330361344806667583505),(182,119686534126683053747314694),(186,10330613552982870097937),(190,572023679639789590),(192,1013405584475791494),(200,4612235504314728464413),(208,1008911880453062808),(210,106115691405438),(213,14124386227962115924295612256487645190),(216,124825206662251983023669283),(221,1966121),(222,103366442524693),(235,10847144907794660253730),(236,10847144912193109426215),(240,1134976933206696021),(241,1121523314097307816),(242,9408965512754080579751),(243,100067236438119),(251,8707854109071897624645),(259,1121506819946389657),(263,42208019458415513784087891097613754465),(265,14094150227615218933788),(267,75566534542408513138040986),(268,128654404575399),(269,128655344099495),(275,65289853292827638014066824),(276,1035937877538578484),(278,855784546460819582),(281,8301940162809621061767),(282,1139539910891774092),(290,8120705072),(291,1076457628526428294),(292,619026846056123071536842530966),(296,104465954168967),(299,1121523315909402808),(304,63473212966837899697884726256059154438),(313,1085464828586475654),(315,1085464828318040198),(322,619042866131027395395489865862),(325,382836208453263382),(327,8855234388183685071007),(342,572010483352559648),(363,2809977),(364,66526762410006),(365,855785096552431766),(367,12986944728738600329247),(369,25502392427),(399,1924905700249282630647034802247058569367169066872187518982),(400,4259869748675968034267924902659249044453457926),(401,14794640053176776130566),(402,855787295844155546),(405,563016479579480093),(434,869299743993495686),(435,1387155418434150425),(437,869299743725060230),(442,1376377),(443,75564800543959785789448349),(456,175932665503792),(460,1540282755311919129),(468,67),(473,1613958),(474,199),(475,1728646),(483,13691846853),(484,14228750533),(487,179227241021511),(488,1638599),(489,1884359),(491,176475576115236),(499,209460522156052),(513,14942340130748496445506),(514,65289410679062857581273236),(515,1679494),(518,208915733127260),(519,1794182),(520,1925254),(522,128657491853447),(524,1585320401457225760),(525,1531270608053706772),(529,1080987070704001168),(530,132507124736176),(531,14832795845),(533,13423386765),(535,1878051627853062164),(537,2576145813759862172041821817110553),(538,2292174757820739162940200003551238),(542,12396716473473078755344),(543,16712130759),(544,1004400035360940166),(545,138005420974249),(550,12986944728737324965905),(552,12396716465226405969936),(553,12913288357932669026334),(561,1085497267669303441),(562,1008921229187940496),(563,1080978823225868432),(564,1148553159742546110),(572,14631469267),(581,188022192783367),(616,139102382424235),(617,77078355922232001445683334),(618,837765198806908986),(621,1139532766214004890),(626,208915598630941),(635,1711436585125912605),(636,2150173130585465956269840052797468),(638,1416262032392599726266633678595959356915908631),(639,9408852907919050186912),(645,1013427027905683616),(655,2498849),(657,69827377963102),(659,277332120402588647808542720046),(660,1148553161084821670),(662,262472608284849956899566780422),(669,13503521126143666995246),(672,123160269373598),(673,139652943790238),(681,631417430230437543553942134918),(682,959366238379024541),(683,8052879209406021828303816793202694),(686,8892344075504718553248),(693,255045572327589054522597621764),(694,38386973823956482095521812),(701,55616823408919120069165201),(704,14093884496543895805991),(707,1148553160682168510),(709,1108012514745376934),(712,1121527164602728614),(713,9408947492308324499622),(733,1825580282690812405835944039596036),(744,208915598811243),(750,1711436585461579853),(756,14021056788618216644628),(760,1085481873164337325),(769,1720444884832051247),(771,109963445067897),(777,1148557009711120606),(779,1080995317913796782),(780,1144045712696983726),(782,1947304454500553425822304321011718),(785,34156213174242234870399008),(787,4612122914324446879769),(788,563016480385048635),(795,1603340846542389284),(797,1945622115810689074),(804,22951927815),(828,118781610915157872095215674),(834,1148553160010981566),(839,114860497212369227316109332),(842,37782916774040687840886804),(858,140203706269886),(859,120960574455942),(861,14351864145614343290884),(862,14352044320389790793794),(863,14499438098204019703812),(864,8744815141316982169778),(865,14647012050793696116740),(866,14794586003383372529668),(867,14794766178158820032578),(868,14610172612439680614406),(869,15089733908562725355524),(870,15089787958356128956422),(871,14351918195407746891782),(872,2679079),(873,314467903397433401924395737117),(874,3514653),(875,3547417),(876,1139543211641413805),(878,3252489),(879,3350793),(880,65289410742128096308297865),(881,4685914400817525776439),(882,14462598659850004201478),(883,4686022492707550281778),(884,193138595101796555179694358532),(885,29318849468126955990859796),(886,846776247090618516),(887,1703885825068828578298268649308164),(888,169328750534697),(891,3252503),(892,900789752583479393),(895,3449113),(896,3514649),(897,208915598884977),(898,3219739),(899,1860053722890649650),(901,3501383072076922303766703468594704344324210706),(902,1107994371125469286),(903,109961968525449),(904,3547421),(905,572025880273846364),(906,3383611),(907,9334881263146218266772),(908,3514697),(910,3252519),(911,1720444884227678255),(913,3350823),(914,3449129),(915,3219755),(916,227057674756163),(918,14094420484827164696698),(919,3481901),(920,30830265051100522454581254),(921,2271823009066154195719340926566406),(922,16040427691),(923,11252991316006586122306),(925,7),(926,4686035995256739479588),(929,905323042246541465),(930,9187491964736656031880),(932,3449143),(934,3547447),(935,7379566924828962529432),(936,3416379),(937,3547451),(938,79),(942,175928370536479),(944,3547457),(945,3219805),(947,1540300898059329606),(948,983017480915911195768203132934),(949,2454379561056098031118407612694534),(950,3514711),(951,1085473624947933318),(952,170428262178838),(953,14610298737421724516418),(954,8264992624863697272860),(955,14499618272979467206722),(956,15053020595190753755202),(961,6899911046515867852950),(962,3449173),(963,3514709),(965,3383639),(967,38386973855492674603425817),(968,1884262),(970,462804623993757532755614960456840637448198),(971,7121285486748617646214),(972,2515281263158786803703400460992540),(976,1703885825068828578299368362262532),(980,2892057),(981,3514721),(982,127006882062505),(984,3416421),(985,3481957),(986,3383655),(988,136902688120985),(989,20771398479256600583629474769317969924),(990,1387155418031472665),(992,95668115996806),(993,42041135700578828362116367539531137089),(994,66524413337620),(995,170427993727014),(996,170427993726998),(997,756690502862282780),(998,990909029164671124),(1001,16711606441),(1002,55617303037778584380014728),(1005,1130522268021661844),(1006,1112493574183149722),(1007,14647012061241271173124),(1009,3121273),(1010,1148520721598988442),(1014,972894081235075208),(1015,2548021),(1023,170428262178841),(1033,30240126713876),(1034,7951650389209365051927854758100998),(1037,1139527815324213374),(1039,12949965645805820968966),(1043,792358098851170328439966670889),(1045,1736788),(1056,1531277205324603421),(1063,2576145827663652890332513010057222),(1066,1582191373794443236556237485244420),(1069,1121512867796664404),(1071,945879890841889149390168711221),(1084,72845935074565467380719792),(1091,8006589573652508475420),(1093,6899911046516270407833),(1100,1376296),(1103,609123930057148854766536884358),(1110,85770027933761),(1114,1720444883153936415),(1116,14094352912688194994215),(1119,517249969199395741771411336494911381028870),(1126,628929761354021892525826514997),(1131,1474612),(1140,11806690912078437818409),(1144,1148550411634475184),(1153,554626153516774707917492453380),(1156,4543497451725481344975262858739716),(1159,12961311729172319095035640455412973574),(1164,292763116193030185),(1166,792338753787517688032287793193),(1168,1572928),(1172,227057338966066),(1178,1638472),(1179,123156577591392),(1180,1396148323769245737),(1184,1835104),(1186,6287740115727451741438544630120452),(1188,74357461193844301452730421),(1190,2031736),(1192,11400524733449293209620),(1193,1441187617906696224),(1194,2029367045683283148820),(1202,76472638611294281497002132),(1204,954858789118541908),(1208,1139531664621740180),(1211,32156604292975743719334785286896290057933293953056),(1212,1121499123700572329),(1226,1531274456545263635),(1233,135802304004277),(1234,175929444278317),(1235,16108011641),(1236,1540401503171698710),(1237,1540401503373025311),(1238,1540276157235519513),(1239,292766415063326745),(1240,1121531561642467497),(1241,8523220017553987543176),(1242,4203863350481196348852535874495183171033948166),(1243,1720444884832100455),(1244,109963646017594),(1245,1121502422235496621),(1246,3416373),(1247,66524010659860),(1248,626462042557841306031840534681),(1249,208915598770235),(1250,3449141),(1251,1139548160517480629),(1252,1139548160517742805),(1253,2150158270771006118228631549427716),(1254,103366241173525),(1255,3416405),(1256,2793793),(1257,77076068507949713904205980),(1258,187471095005216),(1259,169328482099220),(1260,92919873732657),(1261,9408740302525538148403),(1262,1582191371073917402547305542893572),(1263,16711606453),(1264,2629913),(1265,2629753),(1266,8120705056),(1267,3383607),(1268,2629943),(1269,31132238197548901095252000),(1270,136905707921577),(1271,828759099802067089),(1272,7121298999747328475305),(1274,8892344075504718184593),(1275,210019204194401),(1276,1121531561441042585),(1277,136903493345433),(1278,3416445),(1279,3121473),(1280,176480005865564),(1281,4612235510913945837593),(1282,25569009696),(1283,169328750534676),(1284,3121461),(1285,37783433354950488090910740),(1286,239481111590405252718306564951389849813831887297232900),(1287,17114800312),(1288,136905708019893),(1289,136905708019881),(1290,37783433413482439839727661),(1291,1013416030708703366),(1292,169328347856941),(1293,8154447273364238590130),(1294,1387137825644060713),(1295,137455463710854),(1296,959370086871089309),(1297,29319845686869884097691656),(1298,136905708019865),(1299,1711436586065502237),(1300,2793781),(1301,4612235511464171552818),(1302,2793753),(1303,2531609),(1304,382836208453230600),(1305,3547445),(1306,230481823502098235191470177477931819102396480563167238),(1307,176480139878459),(1308,3449175),(1309,3137879),(1310,135255433863337),(1311,3137847),(1312,9335178530960543547549),(1313,11806425149668885504025),(1314,1585336894333091872),(1315,3449209),(1316,1139545959749345458),(1317,136901815623861),(1318,3383679),(1319,12986944728738130567197),(1320,116010826244244),(1321,136903694680247),(1322,1139513522411446450),(1323,4685981958109330333737),(1324,169878908960800),(1325,29319919527918515348176964),(1326,4612235510914550038560),(1327,1121531561441140889),(1328,436900846270685209),(1329,4612172457769041264672),(1330,16711999672),(1331,9335174021313602404500),(1332,140204713017532),(1333,1139548158973935773),(1334,8302007727800892956829),(1335,16711999704),(1336,136905708282069),(1337,135802035544212),(1338,136901480063124),(1339,16711614643),(1340,2150158270771006118235229424582662),(1341,154485075099670),(1342,2029380556482165260308),(1343,7379472288206509449257),(1344,122610177507483),(1345,3137889),(1346,136903694655657),(1347,136903694655641),(1348,136903694672053),(1349,1085498366040219817),(1350,139104798605500),(1351,833265447134494760),(1352,140204444131497),(1353,833265447134036008),(1354,68009493813736415738118280),(1355,959370087072440473),(1356,1523770),(1357,8892344074404737130656),(1358,136903694753945),(1359,136903493427353),(1360,9187347835804684288040),(1361,8892344072204908544136),(1362,1121513418693976233),(1363,136902688047257),(1364,66526628192324),(1365,7121222428107295891592),(1366,2629941),(1367,19647000148815909365219348),(1368,797230050293841964),(1369,7121258459103539544200),(1370,1966192),(1371,106114751733872),(1372,12544222866020157857812),(1373,14020088513050138288157),(1374,66524815949856),(1375,186922681532436),(1376,68010047216041584393093256),(1377,170979561619478),(1378,990912329042010260),(1379,1139548160852983981),(1380,170428262178854),(1381,1409068),(1382,869292046204256390),(1383,4685981958109330366512),(1384,101166412267655),(1385,869295345141883030),(1386,74355727132375418508853392),(1387,123314344747336099095494722),(1388,1711437685778554909),(1389,6936768500368374202512),(1390,136905708019895),(1391,118760745795718),(1392,1148555359906439351),(1393,4686022494356213743686),(1394,1387138925356941332),(1395,1245208),(1396,76472675527300427052908684),(1397,56826413432934086005203094),(1398,135255433986087),(1399,1878069770600488980),(1400,208915598639163),(1401,208915733127213),(1402,123149664657433),(1403,140204713017564),(1404,1148557009375518910),(1405,2398315446753187594260),(1406,1139511872942653613),(1407,1040432130579177608),(1408,139104999809221),(1409,1085468676877262984),(1410,557139516568430222437820596368),(1411,1139543211641372845),(1412,1139543211641315501),(1413,17114800344),(1414,176475173322772),(1415,1535756613347213332),(1416,8892159402078050238600),(1417,75263491412734719762284680),(1418,1720444884228038715),(1419,14094420484829312180346),(1420,1148524020670529670),(1421,1715941284600668219),(1422,1277980),(1423,1139548159779242141),(1424,8892344074403931488409),(1425,2531449),(1426,1139548157631504477),(1427,1139548158973976733),(1428,8302025743848334500000),(1429,88521223381088),(1430,1121499673456427177),(1431,136902687924377),(1432,210015244525627),(1433,9408947465916891193494),(1434,83021651714145),(1435,136903694557337),(1436,210015244730465),(1437,12544222866021097381913),(1438,68010047053911997807755400),(1439,1490998),(1440,1148522920890466438),(1441,1387141124380196884),(1442,1878051627853185044),(1443,2810137),(1444,7822266263500544508056),(1445,7047484995257253568648),(1446,208915598639155),(1447,68009493651589786521206920),(1448,563017030140862484),(1449,309519165554800374005033672729),(1450,1076461477756739720),(1451,1148550410090700969),(1452,210015244501043),(1453,1414200105942532138),(1454,1878047778421514265),(1455,188022797279254),(1456,208915733127276),(1457,210015244730447),(1458,169328750534692),(1459,1720444884228038753),(1460,4612149939770501816361),(1461,3137845),(1462,21476155457),(1463,1139548159443738805),(1464,1139531116543770772),(1465,1008892082800304153),(1466,9076626847213796245656),(1467,16711606324),(1468,1387155418031357977),(1469,9335174021313602289812),(1470,37783433354953237272592409),(1471,170427993702407),(1472,25569009712),(1473,563012080190840877),(1474,1396172513025081385),(1475,4203842934868591659733589998682049191606558752),(1476,544953148775776276),(1477,139102986395805),(1478,2080894),(1479,1720444884831445023),(1480,1878051627853226004),(1481,16980598910),(1482,12544168821175362166809),(1483,1148554809278111897),(1484,1121531562246463641),(1485,84628386370172851560062996),(1486,136905708282057),(1487,1967574486820059665611604044750868),(1488,22952001543),(1489,186922681573396),(1490,136905708085401),(1491,12544222866020493402132),(1492,12544222866020493598749),(1493,1531276106215890964),(1494,27917819952),(1495,1121531560635859097),(1496,175926222757913),(1497,12987016787981905764384),(1498,1445708812874547232),(1499,16846364856),(1500,74357461157846844609806505),(1501,1441205211434917905),(1502,7859159753297432559773),(1503,9335011869184880951453),(1504,7859159753297432559769),(1505,1955517018993661739016),(1506,869292046472691846),(1507,170427993702425),(1508,10330604558978157584404),(1509,37783433354950489835978772),(1510,2398315445104255696916),(1511,828761849185280157),(1512,1387138925356982292),(1513,20737171488),(1514,169328482099236),(1515,1531291499445788692),(1516,136904298799288),(1517,176475307655193),(1518,2398342472200047820825),(1519,140204444491989),(1520,1441187618107891729),(1521,7969952807730373927046),(1522,116011094679700),(1523,9335025395928627650708),(1524,1396146124611698710),(1525,136903694753961),(1526,154484940881940),(1527,1955580069388444925960),(1528,154485746171936),(1529,2398292919958219440136),(1530,102816485318804),(1531,16711688375),(1532,292764215905927200),(1533,292764215704551449),(1534,101166411554855),(1535,869298094323605652),(1536,4686035998008269864989),(1537,1711436584387567645),(1538,544988886930464797),(1539,121506505031821),(1540,136904701575352),(1541,563000536660877337),(1542,3394583760614417907732),(1543,153933305774087),(1544,9334921800491069710505),(1545,16711614647),(1546,1121499673456353428),(1547,1139548160853246157),(1548,140203907670214),(1549,1261038133911388168),(1550,1035937875927556124),(1551,210015244755038),(1552,7416419876731041923217),(1553,139104127131760),(1554,563016480049242132),(1555,1441187617638129681),(1556,66526023950356),(1557,68727665008732),(1558,69827377963100),(1559,229254349103124),(1560,175926222905385),(1561,188022193176598),(1562,68727597793372),(1563,68727597662253),(1564,1878069770264944708),(1565,1697925785170124868),(1566,292766414929133588),(1567,3136239258945552908313),(1568,6862571637125964627993),(1569,75262753561000464883122310),(1570,169328482099245),(1571,1148522920622030982),(1572,175926222774297),(1573,118761216090247),(1574,109962438172793),(1575,186922681524244),(1576,126457260343417),(1577,10883876259756947587076),(1578,1387138925357015081),(1579,972891882211819589),(1580,995414278663643334),(1581,188031454863442),(1582,210022760964218),(1583,34155733495848673559027785),(1584,66526628192276),(1585,7971828805501675551770195547144212),(1586,544997681681211424),(1587,186923151433748),(1588,193520556695584),(1589,175929444278313),(1590,238051851247657),(1591,1396172513025105961),(1592,1531270607986597908),(1593,153933775577095),(1594,175928370536473),(1595,544965795038699540),(1596,238050777505817),(1597,66526963572761),(1598,12986944728738533384224),(1599,1860086709849972795),(1600,1720444884831576111),(1601,3791295481418417005295087090829540971006623764),(1602,6896326306411387140988765131210772),(1603,175928370536477),(1604,2150158270771006118239079124484100),(1605,1139534413400612990),(1606,8892344075504718520480),(1607,124829892900954307602407546),(1608,66524815925289),(1609,980472087565787576298069237766),(1610,6346436628220253446184),(1611,66498742336053757865033852),(1612,3791507817615253956627998588333557120564887568),(1613,170436516528135),(1614,186923151433795),(1615,8855288435223476666396),(1616,554629177676250378731163729936),(1617,229256563884091),(1618,8782476496976976179004525519249414),(1619,7969930299079226622021),(1620,386269332112014665571836854288),(1621,277332120513269112250800029745),(1622,1711436583582261277),(1623,69827176636510),(1624,77078208348275562740187270),(1625,309521886043776919736875819033),(1626,563017031751573589),(1627,238048629858345),(1628,68725584339012),(1629,572025880273756245),(1630,17114734823),(1631,572025880273657885),(1632,210560168116249),(1633,572010482949873689),(1634,140204444491977),(1635,2810167),(1636,84627943648315082530856985),(1637,9187564039927376715936),(1638,8892199939423304261792),(1639,1531274456545304595),(1640,4612235516959112183844),(1641,1720444884832075873),(1642,7121294495048188510236),(1643,14499438109751106387972),(1644,1582191373794258791636246970105860),(1645,9076622342513851834518),(1646,210015244632115),(1647,1387141124380139545),(1648,1135009372893569078),(1649,136903694753975),(1650,423385097908404249),(1651,1387137825643855877),(1652,76473782453572829649191112),(1653,972894631594885268),(1654,1139548159779446972),(1655,10330613560679719968788),(1656,1148557009912217778),(1657,3468357198620704030740),(1658,1121531562246709432),(1659,1391679361644118066),(1660,1535745066797285396),(1661,37782068178780597851987990),(1662,382836208453230614),(1663,1080995318115123391),(1664,2810165),(1665,3579051186508106375193),(1666,423388948212531220),(1667,3579091735398567878676),(1668,7121289990348245041297),(1669,94569274712101),(1670,1441205211434975257),(1671,29319919496391667547873300),(1672,136905708183753),(1673,136904701550793),(1674,139102919499964),(1675,169328482099241),(1676,3578961113415845879828),(1677,29319587364910404303454237),(1678,136905707937961),(1679,5172633493308537641615927313563680),(1680,136905707823257),(1681,436895896790540313),(1682,1724931987959316505),(1683,170982581739542),(1684,572010483352281110),(1685,1540401503171698713),(1686,9335038908376978964628),(1687,2576170576490284032236265043787782),(1688,14094708658023879335974),(1689,188022797279302),(1690,12987079847173117517856),(1691,572025879401078816),(1692,136903694672025),(1693,10256632915856673923093),(1694,210565000568940),(1695,292751569643028488),(1696,238047824592932),(1697,4686035998008270135321),(1698,119997251088368065889599494),(1699,1582191373794627758048966672064521),(1700,1121531561441304760),(1701,136904701305001),(1702,419240837358325359305714266051415610802180),(1703,69288544883575885248661720469967413254),(1704,119997251088368065554096134),(1705,7708078285741688073339318464585778),(1706,2398315440155648008200),(1707,513166912778795158592266172502437232025606),(1708,140204444418232),(1709,66526963572765),(1710,314474552489265624405592317985),(1711,1950094376470749225),(1712,980563363679120083354257047618),(1713,4612231007312170688537),(1714,869295894763479206),(1715,9335025395927688126617),(1716,56628540252201),(1717,973114565064546966433114931204),(1718,8302007727799416561821),(1719,118780098020886115820675078),(1720,136904701427878),(1721,12618036863913096044569),(1722,4686022494353596137494),(1723,4686022487209388245024),(1724,188021186387990),(1725,38387896215203361088258056),(1726,75264524615074624495222936),(1727,227057674960993),(1728,106390084249006641368277017),(1729,1148554808674230453),(1730,69827377766485),(1731,2576175533690902563982567602036761),(1732,208915598762029),(1733,1085498367919104169),(1734,170432557146137),(1735,1148555360108077215),(1736,869290396399935622),(1737,1108018015256764582),(1738,1085473625216458918),(1739,119988322805680797674160132),(1740,1387137825643929619),(1741,983043179517860691706351165446),(1742,10883930309550351187974),(1743,208915598770227),(1744,1711537191580508205),(1745,619044377214654560521313239220),(1746,954846687443263509),(1747,101166412513425),(1748,1531292598487195668),(1749,10330505473189352775685),(1750,1112489721328312415),(1751,102262701989908),(1752,9372031483412445790382),(1753,103915996815404),(1754,828761848849604756),(1755,1878069769794969629),(1756,9408965512754818982063),(1757,990910679573217414),(1758,8486367059600433004593),(1759,139104999669853),(1760,1139515171880214682),(1761,4612235504316674449433),(1762,188025011970115),(1763,1121520015763841193),(1764,16711614590),(1765,1085484072389091504),(1766,1720444884832018479),(1767,1711437685778685997),(1768,9408681751338913300631),(1769,1107986675685277831),(1770,126456656478375),(1772,1720563082667499590),(1773,119697676230361337695944770),(1774,12148170810),(1775,136904298897534),(1776,9076640358562769789097),(1777,9076667381809868628134),(1778,563003285439946777),(1779,16712130686),(1780,1139548159443689653),(1781,208915598770259),(1782,84631744164045148257460246),(1783,1139548160450330797),(1784,1121532109049372820),(1785,65288783480748355504734344),(1786,7969822186296534376471),(1787,2176963516271096414228),(1788,1400686560898859058),(1789,4501446951832281038873),(1790,99516339626008),(1791,99516339626068),(1792,139104126631980),(1793,15973802119),(1794,17114816570),(1795,15503646889),(1796,16711876807),(1797,12148170806),(1798,16711876734),(1799,8744815141316914987162),(1800,136904298537113),(1801,436895896656298013),(1802,2029313002487754702856),(1803,115463853326536569940009001),(1804,119988322805682997972582406),(1805,572024229395660832),(1806,572025878662881309),(1807,63140905975317496875534738511374712838),(1808,208915598680141),(1809,117110539198621),(1810,75264524615074624495427752),(1811,77077913200374232416256134),(1812,103366643851412),(1813,8117526766917590098068),(1814,119988322805688496067747846),(1815,12544200348022960726041),(1816,154484940767252),(1817,29319144589002841736323097),(1818,846779546632364180),(1819,1878069770264682516),(1820,139104999809212),(1821,136904701288617),(1822,292764215906009129),(1823,136903761911961),(1824,2398315446753187569689),(1825,16107765801),(1826,16108011688),(1827,14094321378694710378550),(1828,170427993727001),(1829,210015244755041),(1830,8855446054062535483441),(1831,8855247895676850700337),(1832,135255903756454),(1833,227057674985569),(1834,53171067135856878346886160816244195334),(1835,1080962877890625573),(1836,7971828801270250571536676159537156),(1837,1391629878721429524),(1839,227052842434582),(1840,176475307679764),(1841,72543814273084859612110960),(1842,572025876515258413),(1843,37782916796572980434305056),(1844,136904298930375),(1845,139102516633757),(1846,1121502422705283250),(1847,8117414157133011845148),(1848,572025879401078832),(1849,2398342472200047796249),(1850,846777347407757481),(1851,17614096554156082120668578286408024070),(1852,144294678971646624732516993322805295824902),(1853,16711606425),(1854,1396172513025007638),(1855,21476286529),(1856,1582191373190164848235603831078916),(1857,9334894775594569318548),(1859,117108257234972),(1860,14124629646585805067005501169647878150),(1861,1711436586065584219),(1862,3579091724402445123609),(1863,12282298521),(1864,1139540462862295213),(1865,14093884491596093440083),(1866,1139511323186667673),(1867,1711436586065731629),(1868,421963096293697819982762478461981328277508),(1869,1711436585461456925),(1870,12961311711839042777250506621497425924),(1871,1540287703718445129),(1872,46732935602201),(1873,1441214007527866385),(1874,1441214009675620369),(1875,1139548160517480635),(1876,136903694672041),(1877,1121523315103834265),(1878,12544168821175697711129),(1879,9076640358562769715350),(1880,139103053717532),(1881,9187586551327168585897),(1882,14757800599428658323474),(1883,20771398479258414525869332807241187356),(1884,170159296342070071981092742889091895443460),(1885,9224480051020600803506),(1886,1121505171081592934),(1887,16845856894),(1888,1148557007495995549),(1889,22064851788041319155441684),(1890,15436677161),(1891,15436677288),(1892,76473782476090827786043592),(1893,11806425167262682292249),(1894,1613991),(1895,9335047913369357680668),(1896,11400470688605705510937),(1897,139104060137645),(1898,138551888248956),(1899,9408924976504311513222),(1900,1148553159004086455),(1901,9408965510005368823991),(1902,208922041360443),(1903,128657491853509),(1904,1387210943368503321),(1906,140200551833658),(1907,57430765657765662059315344),(1908,121510330073116),(1909,9408947465916823945366),(1910,16107765881),(1911,9187518999530573209753),(1912,1121520014555685017),(1913,972894631594459270),(1914,1148557009711120574),(1915,9298059802900586733640),(1916,6420192104062886551686),(1917,1121531560635736217),(1918,175929444278319),(1919,869290396399902854),(1920,563003285439946781),(1922,524937357297381212463298945064),(1923,226505905414173),(1924,572025877857476637),(1925,4685896368824883978281),(1926,572010483352559645),(1927,1139545958205767814),(1928,1441205213448609857),(1929,4169256927073287872548),(1930,1117002666804568105),(1932,900818889641197609),(1933,842274297536028820),(1934,139104396091436),(1935,86321931657300),(1936,16643842121),(1937,14094150236411311956012),(1939,16644636775)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2296096,get4 s2296096 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2296096 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1eac5278d851111 0x2b6443f493d8fae 0x222c3e1893d1306 0x1f0e3e889fd05ea) (w 0x222e74a8c1f0271 0x84c5988a4f1221 0x29343d587c31116 0x12b432c87cf0fae)) (q (w 0x41078e8f0a62 0x1bba000c921129a 0x2934074420f801e 0x1c412c861c81d3) (w 0x25023e1c38f071a 0x1db43b340018002 0x222e59883cd0fea 0x237443785310da5))) (q (q (w 0x2a468346d391b2 0x2e3473d80009223 0x24f61eb838e8003 0x8c24f9c52f18f9) (w 0x2e844da4c7d86ae 0x1e2c3b3853116be 0x2d92683c6590f9e 0xe3c618875d146a)) (q (w 0x2cc43fb87611466 0x375e32c894c946b 0x20aa72ec2670d91 0x2db407c4e7b9cd6) (w 0x3a3e758887e9d0b 0x307c1c781711111 0x1f643b087cf149a 0x3b8e1538f0e9d2b)))) (q (q (q (w 0x1f02781c3cd08a1 0x3f407d824900f2 0x392c09c4f0f854e 0x3c5e32c87cf149a) (w 0x5b6618816d071d 0x1da63b482991b31 0x250c4b6816d82da 0x366651987611062)) (q (w 0x232a792c7eb15b1 0x355c5b24f298672 0x5e455e4d57940e 0x2cc44684f2b84ce) (w 0x1f645198d569e5b 0x3cbe0e082b69aaf 0x3cc62368dbf0905 0x3c920f0c1e11055))) (q (q (w 0x25326ccc9931b32 0x2c340834f2586ea 0x28cc0b64f338372 0x2b643f5816d8ec2) (w 0x11e626c84789e6b 0x198226cc269159d 0x3c9432782f90002 0x3ce623083f49e6f)) (q (w 0x29344de8b59055d 0x3cee1c787570eb2 0x1d9a789c1c11e25 0x24d260ec87f183a) (w 0x222c54c4f3d8b3e 0xe12445c9611302 0x18403182511d5e 0x2b7a79fc023004a))))) (q (q (q (q (w 0x3b8c4fb4adf807e 0x27de32c87cf149a 0x27dc4c8859912c1 0x8a611488e493ef) (w 0x3cdc17a8f3f13ed 0x27dc79f8ade93ef 0x27de0008f3705ea 0xddc07f82491df1)) (q (w 0x256256fc63d0c82 0x3b8e5af84a3079a 0xddc124808f12d1 0x18f432080d90686) (w 0xbd400080ff0312 0x14c4771408f9e6e 0xddc3e087830182 0x18f432082f50686))) (q (q (w 0x2f9a124c0390042 0x92404743778166 0x3a406083cd1216 0x1e2c2988ee31662) (w 0x3cdc32c87cf149a 0x92601080fc811f 0xd0c57580911e1e 0x5f448a8abf0182)) (q (w 0x25f44ae8d57077a 0x3714047883112da 0x1f3c3e8878b139e 0x8a431e80010cb2) (w 0x2a32047cf3705ea 0xd0c3c0848109ba 0x222c1de846d01d2 0x25844c08dad079a)))) (q (q (q (w 0x2b7a047c08f1322 0x245406083431066 0x25b44be8d5702fa 0x1e2c6e285971062) (w 0xbd400086590f9e 0x23e79b808f007e 0x2534047859711c1 0x27dc31f800106ee)) (q (w 0x3cdc703894d115a 0x3a62c587c0811f 0x3bca047c08f1241 0x3ec2bd8ad50c8e) (w 0x78459a80b305ea 0x3cdc17a80011e7e 0x23c0f0417d811e 0x3f401183b283c3))) (q (q (w 0x18fc059849505ea 0x8a401083b28453 0x18fc0f080b3092a 0x5f679b800102fa) (w 0x5f42988e950cb1 0x3614003408f811e 0x7863e7865882fb 0x2504490808f1299)) (q (w 0x8a6749849e811f 0x3cdc17a8a53011d 0x16bc4ae408f8002 0x1d0a2bdcf271322) (w 0x15ec1e983f31d9a 0xfce0008f37011e 0xfca2bdc0911745 0x1e421f9cf3715fe)))))) (q (q (q (q (q (w 0x162e01f894d0df2 0x162c4c58597130d 0x1e422c5cf3707e6 0x54c07446f98b2e) (w 0x162c32a81df113e 0xbd41f980210072 0x2a2404782a31e6e 0x65c68001011e)) (q (w 0xada047cc31121d 0x69c37740e9838a 0xd4c1624153801e 0x127c4da88f687e7) (w 0x37645ac8633170a 0x1e2c5268ba11672 0x196429887cf13ce 0x1d9c2c186aa8b17))) (q (q (w 0x279c3c58a4d059a 0x196465787cf0c6a 0x279c5268e168ddf 0x3642c5894c8e87) (w 0x1bbc45447838002 0x1e0c29888911142 0xcec71446ef8002 0x1f3c4f38ac9120a)) (q (w 0x225449781d10cb2 0xc4407786ef11da 0x73c29346ef8002 0x139c35582cd0f07) (w 0x16d431a866f0ce2 0x32bc02389e7149a 0x25f447d86590f9e 0x26444a1896d114a)))) (q (q (q (w 0x14c425c83d50dde 0xef445d46ef8002 0x326c21d81049117 0x32bc5ac86ab0cde) (w 0x41c2748a00921f 0x2a644ce88c90ce6 0x245619d835506a2 0x1dda396c1c90e59)) (q (w 0x19c4023876509ce 0x2ce421b83cf0cde 0x1e2c52687290ece 0x20ac023c6590f9e) (w 0x33624dac3d50af2 0x27de16682cf019a 0x12e437789b51299 0x1bbe2cc88f28973))) (q (q (w 0x14c427481411c95 0x201445e8a34936b 0xd0c1ab8a99115e 0x28060f18ec6917b) (w 0x28d66af87f71c95 0x19944a44a539306 0x31bc6638766951b 0x78c4954ad5879a)) (q (w 0x12dc71f8a0095bf 0x292225cc0010972 0x1cb45644a01854a 0x29265768ac88e5b) (w 0x25024b2c11112c9 0x78c4c344b98972 0x314478a899095d7 0x23fc68388fa95db))))) (q (q (q (q (w 0x2cd62c5804695ff 0x2b5c2a484170901 0x25dc0bc86cd1a5e 0x1aac33786710c0a) (w 0x1fcc0678b3916ce 0x349c3ab87810f4a 0x264463787430e92 0x25cc4a5883911ca)) (q (w 0x14c457f846d166a 0x26042c5897c882f 0x36457683d5082e 0x16e447944178002) (w 0x18163408a988b17 0x19643ec8d5f11ad 0x26464a680010b16 0x25341ea8579008d))) (q (q (w 0x73c0bc890e95af 0x19c43e389ab12ee 0x1d843d585b50cde 0x32bc4f3878b149a) (w 0x14c43e787d90fae 0x24ec4b389810cb2 0xf5456b88f711ba 0x420b85791322)) (q (w 0xd5416344179242 0x41c6da88c09323 0x3c6c78b4ad78ec2 0xb1a576c0b11322) (w 0x2c45768981122a 0x3c6a20bc4b9082e 0xa9474149158162 0x226420b892095db)))) (q (q (q (w 0x6c6938b7e882f 0x22ec5638e4295ff 0x2cd614989190b66 0x169c5b3ca6511c1) (w 0x357c3fb4be791b2 0x2cd4628c6651672 0x371445e4b3597ce 0x1fd43b0876d020e)) (q (w 0xd0c54c8b310fee 0x169c42d48bd966a 0x264242dc8bd12b2 0x12dc42d88bd8162) (w 0x78c4c9485b967e 0x2cd66c2896315aa 0x2cd446c89b511cd 0x2cd452988dc966b))) (q (q (w 0x3bdc4da800694a7 0x392c56b87f697cf 0x294c0588be71306 0x38fc25b8b3f10b6) (w 0x299456a892a90b7 0x234a495c923124e 0x216c476892b117a 0x105c25b80010972)) (q (w 0x22f44da8930917b 0x442d89271246 0x226420b84b70972 0xd544e044179282) (w 0x12b425780f50622 0x12e6340869c81eb 0x1a7242dcc510d39 0x216c4728caf0cca))))))) (q (q (q (q (q (q (w 0x28dc413485b8a62 0x3c62413c3431532 0xd0c1ab8827119a 0x12b459f851b10b6) (w 0x22640008417095e 0x2cc00080f51322 0x1d7427e40f5882e 0x1e2c3b084ed093e)) (q (w 0x1f3c3ec876b185a 0x233c48086590a62 0x36447f880d11de 0x243c0bc8b8689fb) (w 0x1aac3b5c5b5039e 0x16943e389ab093a 0x279c3c58a4d0e52 0x1f3c319866f0ce2))) (q (q (w 0x209e2988659195e 0x12bc4138a351339 0x239429188e6904f 0x11ec27e8531104e) (w 0x162c47f44fd895e 0xb322c5c4ad095e 0x1aac33786710ed6 0x26ac59c8dd916b2)) (q (w 0x1e2c52687290b4a 0x14c432c87cf13ce 0x209e0598bf48ed7 0xe3442dc2671c3d) (w 0x209c54c48bd9272 0x41c4d588c9117a 0x1d843a689fd0eda 0x392c3fb87f10fea)))) (q (q (q (w 0x25cc4a58839133a 0x46427e858b0ed6 0x2b445544fd895e 0x407a84fd1152) (w 0x3d64908417095e 0x228c4c585b912b5 0x105c25784ad01ea 0x105e0008b3e81eb)) (q (w 0x13f600d801d05a5 0x25da2c5c0f51159 0x19bc33887610f56 0x196465787d90fae) (w 0x162c4a6476b98ca 0x169c0f188828b17 0x209e71f84b710f6 0x293a41cc0a913ad))) (q (q (w 0x321c3af87ab0a62 0x169c0f1897c915b 0x12dc41388ad12b2 0x3d4000858b1c7e) (w 0x5c44f288a88b17 0x2a640488aec904f 0x22ac456c6731a1e 0x11b44da83051aee)) (q (w 0x3c1444d888f0a62 0x13ac0b88827096e 0x3d42c588a110d6 0x5bc0af89f68b17) (w 0x152c5ac84830022 0x2494298846d1552 0x21d427588ed123e 0x273c3e78a4d13ce))))) (q (q (q (q (w 0x19643eb87ab0fa2 0x464978001124e 0x2b7a0afc30515d9 0x248c4938911079a) (w 0x209e1528a5482df 0x5044988b31120a 0xc1429884eb136a 0x248c298816f11a6)) (q (w 0x21d400884b71c7e 0x42c58895124e 0x24dc4c5401181ea 0x169c4ad416f8022) (w 0x38fc4518aeb096e 0x46000801102de 0x1daa022c045110d 0x24cc4ab89610a62))) (q (q (w 0x5bc2dc894c82df 0x3d423d804502e2 0x5be00884af095a 0x113420c823b1a5d) (w 0x1eac16689ab0726 0x1f5c4f3878b0ec2 0x196431a87cf0fb2 0x226c2988171195e)) (q (w 0x225c40088911152 0x4022816f113a 0x12bc256847b01ea 0x464a089210022) (w 0x149a022c06f0a9d 0x39841c740f589ce 0x3c6a20cc0a902df 0x1982226c0b1060a)))) (q (q (q (w 0x29bc462458b860a 0x16b4700869a8ed7 0x221e78586810686 0x10ec3b38a3b0d55) (w 0x2c40af4895886e 0x23361e881e2917b 0x3c9444388bd11ad 0x2c418280fa910f)) (q (w 0x1aa463687f681f7 0xd541ab88ae917b 0x244653788e091a7 0x24440588305058d) (w 0x41c5c28d5f11a6 0x1aa43fb87610e9a 0x221c54c829b0ce6 0x221e79284170022))) (q (q (w 0x1c5a469c1c11279 0x221a38bc0b1060a 0x1fdc60f48878a62 0x2496003891f9abe) (w 0x239a493c3d11669 0x113446b458b8b16 0x2b2451f86a89257 0x27f420649378ce6)) (q (w 0x252e2748c1f0fe2 0x1524240844518ad 0x239c274846d124e 0x1e043d28a99089a) (w 0x7443a183d3126e 0x19342c545498af2 0x15244a5858b9326 0x3c940088001124a)))))) (q (q (q (q (q (w 0x15262988887082e 0x2c4492c3051b69 0x41c4608d5f11ba 0x260c72587f70ec2) (w 0x105c79288870a92 0x2d6468d4549963a 0xd0456388fd04d2 0x1fdc54c88b10d02)) (q (w 0x2a40b68c3d179a 0x23d4477880d02e2 0x221c54388ce910f 0x221c6c28900910f) (w 0x452443c0010022 0x14c4443414f829e 0x1524792800111ee 0x3cec0f58bf8910f))) (q (q (w 0x249e0b882931a36 0x3c1c3a18a871221 0xc146044911924e 0x1d0c537897c924f) (w 0x14c44888c870eae 0x3c940088549110e 0x221e1ab8b068a93 0x2262488c0991329)) (q (w 0x317c69745498a92 0x1aac35485ff0c66 0x25ce0e487c69297 0x25de4278d2f0d4d) (w 0x5c46bb86331159 0x349c3e448ad89d6 0x15262a48920932b 0x217e3a387f110bd)))) (q (q (q (w 0x1d846168f11195d 0x26d632c86670fb2 0x1b324e0c7d90cb1 0x14ec29387bf0892) (w 0x90c2c18435886a 0x26ac24e86ab0a9a 0x1e2c52687ab059a 0x18cc337867113ce)) (q (w 0x32bc3e787d70c6a 0x240251ac5310cb2 0xedc1bb4a37815a 0x1d5c5268e46947f) (w 0x294e56388fc949f 0x11dc51f85eb0829 0x146c34f842906ee 0x28fe6b386810686))) (q (q (w 0xa4c51f89191595 0x14c43a1876a947f 0xa4c48c88e90eae 0xc9c0a7832c8ed7) (w 0x191c23b84d1029f 0x2912196c3410d02 0x244196849309ba 0x1d643d789bd13ae)) (q (w 0x2c740b88c871abe 0x2cc2196ca3f0ed6 0xcb454c8d5f0fee 0x3c942a48011082e) (w 0x235c05a815e865b 0x744298893682bf 0x191c38b88d689a3 0x32dc436437786ee))))) (q (q (q (q (w 0x1c5e5988f0d0fee 0x2d41828353058d 0xddc38b8f0d10de 0x44196815f1532) (w 0x57e44c8f250a92 0xe343ae8c3110b5 0x1fdc3f8876113fa 0x23bc47a89011c96)) (q (w 0x35741c7432d901a 0x10041084377871a 0xddc00344018216 0x253c33389288e2f) (w 0x275c0df87a08ed7 0x1dac0dfc293055e 0x13f43e487c70396 0x1d5c3ac89e7137a))) (q (q (w 0x36419682930e2e 0x4640af847b0002 0x3cd4438432d8a92 0x203447788f51202) (w 0x321c1bb88888e2f 0x6fc5378d9886ef 0x1f1c0e58c6f0ed6 0x279c4de84fd0f92)) (q (w 0x3641bb87570eb2 0x3c942a4847b0022 0x57c19687170526 0xc145f141bf8002) (w 0x2a62196c80f119e 0x14c422681d1126e 0x23121bbc8e70b16 0x134626888af124e)))) (q (q (q (w 0xc6c18e80cd0801 0x1d343a981cb0ee2 0x1fdc49b87050e4e 0x236c79685310dca) (w 0x1344492829b1012 0x30c41c6875d04ce 0x464083892b1532 0xcb41bb86670166)) (q (w 0x57c0df80010a92 0x1d5a200c0111e4a 0xcb41bb84011ca6 0x152479280110002) (w 0x38d21bbc1bf02be 0xc1454c8401923a 0x239c4448f0d016a 0x1dc46fa838e89a3))) (q (q (w 0x10043fb8a990e9a 0x21bc05a83051c96 0x1d0a200c4d1190e 0x2934725858b0a62) (w 0xddc19684010eae 0x15240088001037e 0x83a0dfc15f1e4a 0x1f1c4eb81a7019a)) (q (w 0x223c14982af0f92 0x3ea107c801112e 0x1dc41c780c102b2 0x1d34107844d1532) (w 0x392c3fb87611466 0x11ec00880d90232 0x57c4558f250a92 0x4600081bf1122)))))))) (q (q (q (q (q (q (q (w 0x22ac0088e1d10d5 0x250449081bf02be 0x9a42eb8e708023 0x1f7c0da82ae81f7) (w 0x6fe1a1896482bf 0x3112196cbfd0719 0xdde32c87d91466 0x6d4131825913b9)) (q (w 0x275c5ea838d0156 0x1aaa200c7390eae 0x24d2226c43b0872 0x2dac59844d18b5e) (w 0x2c4376454996ca 0x160c166458b86aa 0x11c3b386ab16b2 0x29343c589e70a62))) (q (q (w 0x153a023c6590f9e 0x1c5e0bc839300e6 0xf34121894b121d 0x26ac3b386ab02f2) (w 0x1e2c2988a35008e 0x293422689e709fa 0x1ca4023c6590f9e 0x19643e789e70f8e)) (q (w 0x2d923a1c4170002 0x1dae339838f141a 0x253216fc53505bd 0x26420047438e86) (w 0x1ce43ab89d70eba 0x14c40238d308803 0x19643e78a4d13ce 0x1d0e3a188d6808f)))) (q (q (q (w 0x11e02383ab1551 0x13ac2c5c58b1639 0x4008894d008e 0x1e867868a98808f) (w 0x248420b80470e85 0x164446240479056 0x1d9c35583cd0bf2 0x1d0e298878b149a)) (q (w 0x12063c08dbf0901 0x12044f389730e85 0x120623688bb1116 0x2b1c49a85ab1569) (w 0x1a0471f84b70902 0x16ac07a8a5a8903 0x164421a895d077a 0x19c42fc82430b06))) (q (q (w 0x2ce435581c90cde 0x293439487c70ece 0xa4c57f89e70f16 0x33c298889508da) (w 0x1ce462240f5932a 0x38fc25b848101ea 0x281c055876a81eb 0xec43b08a330ea6)) (q (w 0x225437180cd0fee 0x14c423689951662 0x2bfc07a8a99019b 0x11a07ac8d70526) (w 0x11c07a8011166e 0x1b4c5b340f5882e 0x305221ac119096e 0x14c445644818162))))) (q (q (q (q (w 0x3d42408b1d0da7 0x3d60238011061a 0x3361498aff0199 0x1e2c240ca651839) (w 0x21f443b886d0802 0x33454c83430682 0x2d9a066c29315fe 0x1fd43b68767079a)) (q (w 0x21bc46c83431e5a 0x1fd43b684808803 0x10041aa833d0426 0x2cdc18684b7019a) (w 0x3d420b8011008e 0xc343698434819b 0x33433181710832 0x105c0088047061a))) (q (q (w 0x2c72023c82b1242 0x25e446b40cd8162 0x20ac023817c81eb 0x1b246cd80a4808f) (w 0x21c0a940a58dca 0x1f1c3e48c8717aa 0x279c39487611466 0x19644df87cf0fb2)) (q (w 0x3644a6829315fe 0x54e20b804708f6 0x440a984af166d 0x26420a9c8d7008e) (w 0x2c72200c0b30602 0xc0457684010f42 0x54c02380b50022 0x105e51b88fe8803)))) (q (q (q (w 0x1fdc49b87610659 0x222448a81391236 0x26742988a3502e2 0xc044a7883d12ea) (w 0x4e44da894c8273 0x29cc52f4139882e 0x54c05a83010272 0x11c00880010802)) (q (w 0x11dc69640019242 0x4e6054861c808f 0x2922000c0011281 0x4ec09c415393ce) (w 0x28cc3a9838f0562 0x1fdc135825d0ec2 0x4e63398b15159e 0x3bf4038815d0149))) (q (q (w 0x1f1a196c38d071e 0x279c52687070b02 0x1d343e344018526 0x1eec2b581a70c76) (w 0x3c04c84e309e2 0x2f544eb8b61081a 0x1b9c20087390fc2 0x307a20bc6670526)) (q (w 0x293420087c90936 0x34da200c66713ce 0x1d941e744198bc6 0x60008b8c886b) (w 0x28cc1ca87691cb9 0x8ec74e44818ec2 0xe341c787c700e2 0x5e41318abc8937)))))) (q (q (q (q (q (w 0x16060da86bf0dca 0x3c3e480870935 0x126e73b838c810f 0x126a369c0b11b69) (w 0x2e54429449b8eba 0x1b8e1d783ab1276 0x3212373c00115cd 0x2d623a1c6330cde)) (q (w 0x1a7a3b3c757149a 0x14d4427469f8be6 0x139c223854e8ed3 0x1d5c31a8d7e888f) (w 0x5dc051838f1a32 0x2de23b5c9410dce 0x20aa3d0c7bd1c5a 0x32c4ca476b8ed6))) (q (q (w 0xac42718c88909f 0x38a42dc9bd1c6e 0x362473c488b8056 0x1dae3b58920912b) (w 0x1da635387690d51 0x114401b86df0efd 0x38c0378c7107be 0xb0236fc4890a9e)) (q (w 0x1b823bfc2a305da 0x3052370c7ed0792 0x2112456c3551bfa 0x1dac46b48e99bfa) (w 0x38c00686de921f 0x291c6eb46df9572 0x247663a86e6922b 0x1ddc367866f0c05)))) (q (q (q (w 0x1146228877d0ef6 0x180e48e89150eb5 0x11423becc810e65 0x1a721efc3df0ed2) (w 0xba416044518c0a 0x335c4a246058546 0xfce1f988b6922b 0x229a48eca531161)) (q (w 0x2454492c88d158e 0xa944e64927923a 0x31c41d583de9257 0x1134071848917ae) (w 0x25dc49343df98e6 0xf7a4a5c44d0dca 0x153c4f982a5139a 0x16f423f857692cb))) (q (q (w 0x19bc2b286a70c76 0x72c16586c30ee6 0x254050844d03f2 0x247418189250397) (w 0x2443bf82c107e6 0x112403780e301c2 0xb7c2a78965089e 0x1c943d58c7313e6)) (q (w 0x29344e787b10dfe 0x1d643ad875f0ec2 0x1a040bb83930eae 0x9a448e41f9854a) (w 0x7470a42cb9122 0xf7a00cc01b0032 0x1d6c52689cf0dfe 0x153c4f987570eb2))))) (q (q (q (q (w 0x1b7448a803687bf 0x252c36486e50776 0x35dc353852f047a 0xf7c63a400d801a) (w 0xeac00643bb82ee 0x1134071848917ae 0x279c52686d7139e 0xeec3d287af0f4e)) (q (w 0x292c59681770596 0x7e449582a50d02 0xeee4e78bd6801b 0x14d416f8d770f4e) (w 0x2004134883485bf 0x1a044028979158e 0x1b763d480e288ff 0x34039806d1445))) (q (q (w 0x7e449582df08fe 0x32743b4400d82ee 0x19cc6bb852f088e 0xc1ff831e80e7) (w 0x2b2412186e5124e 0xe339891d0536 0xfcc59f80a71131 0x30543bf80030c8a)) (q (w 0x274050809500e6 0x1a9c63983df0122 0x29344e786ff0f56 0x1d6c3af89e70e2a) (w 0x14bc21c87570eb2 0xe3398d770a6a 0x1d443f9859b0641 0x10e449387470e92)))) (q (q (q (w 0x251a039c29b0a6a 0x1ca04ac8b7158e 0xc8c37287090216 0x14d4297843904b6) (w 0x5dc1c982cb1762 0x31d2039c925012a 0x5dc0068a990006 0x113c5da83928007)) (q (w 0x19141f940a784d6 0x112459f81cb012a 0x1c943d580e10a9e 0x1d8452687b10dfe) (w 0x1d5c3ac875b0ebe 0x226401882670726 0x15c048877f182a 0x38a02bc177014e))) (q (q (w 0x1d7c37f87ab008a 0x1b7438b40458eb6 0xc02b804500d6 0x2a643398d770a5e) (w 0x25c2001c177001a 0x180c001809109ba 0x1142006c6e7121e 0x17ec64c405789ba)) (q (w 0x113445a86a70e3e 0x1d6c52689cf0dfe 0x19cc63a87570eb2 0x3c8c61186a080d7) (w 0x38c0f88ac8812b 0x2543fb86d70e9a 0x5dc1c98a4b167e 0xc8204ac8990632))))))) (q (q (q (q (q (q (w 0x90c13083231d6a 0x2b2422686a70d52 0x1d5c4f38715149a 0x6406380c318ea) (w 0xea459f829b0dd6 0x15c339806b1496 0x139c2758177001a 0x243c301800309be)) (q (w 0x99c5f8400d8dce 0x27b202bc17702ea 0x15c44c8dbf0c7a 0x137400689710122) (w 0x180c373890f0006 0x245431a88148007 0xf7a006c44d128a 0x1d7c3d5817705be))) (q (q (w 0x29e0ef879080d7 0x97c1c98dbf00d5 0x226402b81770d02 0xa947148091165a) (w 0x5d60bb82ac8217 0x42e08581cb9532 0x116643804500d5 0x1b9c487810b0005)) (q (w 0x5dc02240038c06 0x84a022c4eb013a 0x5dc1c78757149a 0x114085c355067a) (w 0x243c373800303bf 0x320c5eb40039282 0x84e0e78d4683f3 0x280a130c27f0c5d)))) (q (q (q (w 0x361443342ad8cce 0x222a165c0030002 0x96c00642df8142 0x28ec5ac400d84ce) (w 0x8ec11e8d74863f 0x11ec15682ca8643 0xc00386a30712 0xe351838908f6)) (q (w 0x15c0fa806b1a19 0xb2e3d58c68855b 0xf7e19d80451111 0xa9441382bf10ce) (w 0x36141c486a30002 0xe2435186e687e7 0x5409581a0888f 0x31d402b806b09ba))) (q (q (w 0x11ec5258a750122 0x36141c486a30002 0x2442b68b3e8343 0xfcc22381a1058e) (w 0x7be0f78ac88893 0x31d43ab89e71202 0x684224810b8216 0x36140018447008a)) (q (w 0x21120d0c3f31532 0x219c42388ad1e1a 0x11240ef80068893 0x6841c486a30002) (w 0x77e6c283f31532 0x19041f9c9ed1131 0x6860d081df057e 0x340efc0130911))))) (q (q (q (q (w 0x1bf44f38a4d139e 0x1ac0718d0d0df6 0x3602b8177055a 0x15e0d082ed167d) (w 0x38c1d58b450df9 0x5dc00c82ad001a 0x343408dbe801b 0xa94162809100ae)) (q (w 0x15e0be84470006 0x343408382690129 0x2b240f680e280d7 0x1d5c3ad89e70dfe) (w 0x2cfc00684dd00d6 0xbb418180030122 0x15c54c817d02ee 0x1ca006c4470342))) (q (q (w 0x1d2c061870105be 0x9a456489371c2a 0x41c0fa81eb04ce 0x191459f80191a1a) (w 0x2a64001800d058a 0xc0c176817d00ae 0x3622381770342 0x343ab89e703dd)) (q (w 0xc02b8a99167e 0xf7a006c1a105da 0x1140854019867a 0xc00680191532) (w 0x111c0d082ed1b0a 0x25340d083031132 0x16ea001c44718f6 0x11ec487400d8186)))) (q (q (q (w 0x250400186a30712 0x279c526872c8007 0x1160b986e48033 0x2ee202bc33d1e51) (w 0x138c349406b8caa 0x3aa473487ac80e7 0x1f04129862c812b 0x5f62368e9e8217)) (q (w 0x22ea0d0c5e1025d 0x7ae43d8af30da6 0x4ba0f6c7ad0f21 0x10fc3f6412f89e2) (w 0x1a620f7c9b1007e 0x179c30c41f58a22 0xf22156c62d0c5e 0xa5409c42bf9602))) (q (q (w 0xf7e4ff8a268273 0x10fe66489e11485 0x111e4fe85d110b5 0x13c40518b5d077e) (w 0x4fc72a44499816 0x21a227cc31071e 0x295c480413d827a 0x114645589991326)) (q (w 0x111a23fc0130fbd 0x111e1ca87590016 0x2d8226fc5570f79 0x9ac30e44e78bae) (w 0xe341c785ff027e 0x29343b086a7183e 0x4fe33387e10fd6 0x23d2297c0fb1131)))))) (q (q (q (q (q (w 0x6b40eb4535923e 0x149a2b6c31b0aaf 0xc743538c1f099a 0x279c38a8a4d1272) (w 0x2ad22ffc29b0cce 0x324a297c0070a5e 0x21e4665460382c2 0xe341c7825502b2)) (q (w 0x332a30ec45d0962 0xe3c30e81590a06 0x12c47048d7c8c3b 0x149e12185268da7) (w 0x1d343f988b905a5 0x4ba36ec7931472 0x1a9c6e680710b7a 0xe3c5b0840d183e))) (q (q (w 0x1d844fe87f3071a 0x35cc3c9878d1472 0xa740eb412f8cce 0x279c38e8bc705a6) (w 0xc8413187e10d92 0x32c3338e6515e6 0x1d243f98b168dcf 0x1c263278b988dd7)) (q (w 0x10dc21d843915c5 0x14d621c85348877 0x1b2238bc46d0875 0x307c6138c310a72) (w 0x1f843f58a4d0ec2 0xf2462c8cca8e3f 0x2f641f683f501e2 0x3c6704845d0962)))) (q (q (q (w 0x1cca1e4c7610c39 0x71c3dd472582e6 0x2d8417182970532 0x28cc3f387bd16f2) (w 0x264a396c7890f0a 0x14545c547698b4e 0x4123d4c8450f4f 0x1aa43538267028a)) (q (w 0x279c3e381cf1c7a 0x1a82082cd170e72 0x1d5a133c51506ae 0x16cc42b415382a6) (w 0xa943d38b488f5b 0x16cc49a47af867a 0x221426c88828f63 0x2a643d3887a8fdb))) (q (q (w 0x1724152814e902b 0x29bc722414f8bea 0x209e00187b10962 0x11ec41380f10da5) (w 0x226400187b10962 0x209e3a68bc681e3 0x12d442b85ab10c5 0x222e1328e7090b7)) (q (w 0x39c44c948ad8bae 0x22e64c98dbd0bae 0x263a487c3890b2a 0x243c48ec95f0b32) (w 0x25e4181885b1812 0x218c2ca886090b7 0x216c25881ef04ae 0x219a42dc30308f6))))) (q (q (q (q (w 0x32b40f5490f8e06 0xc0c487859912c6 0x1fc44fe867301e2 0x12c40f741eb962a) (w 0x1fc44fe81eb121e 0x3c4001847b162a 0x16ac42b41eb8ce6 0xc0c001886104ae)) (q (w 0x16ac4ae490f81e2 0x243c25a81ef1812 0x3c4181800308f6 0x302448e41eb83d6) (w 0x7ac43184b503de 0xc23d885b1532 0x22ea0f5c0f10606 0x25e42eb85ab1116))) (q (q (w 0x95c45c485b800e 0xc0c1c4859510b6 0x1c0c003485b92f2 0x19cc58a87f113fa) (w 0x18841c6488b9532 0x1fac52687610d4e 0x19cc38186218fc2 0x1bac5e348b99532)) (q (w 0x30244808e690536 0x22e44c9864d012a 0x3c418180031116 0xc42d8a990ce6) (w 0x25655a81eb01e2 0x2d843f08a4d0d4d 0x7ae2fe85d70cce 0x6441498ea911f5)))) (q (q (q (w 0x20c447084b5027e 0x3c4001854510c2 0x2d843f08a4d16c6 0x4fa375c6670bae) (w 0x12d4324884b1e12 0x29345b186eb1812 0x15145b087e10f16 0x7ac2eb86670006)) (q (w 0x1d84519832c8dd7 0xf042798486865b 0x9ac12e815d14f2 0x27143ad838d071e) (w 0x18cc33786710562 0x1e243fb89b70c6a 0x1a1e0c0a9065a 0x64409f44f38dd6))) (q (q (w 0x199c2eb829316c2 0x1fe442c884b109a 0x13cc18682f710ce 0x4fe07880030a8a) (w 0x2d820c8c2930f79 0x13ce2eb86670c42 0x3aa2022c1610089 0x273c3a146218962)) (q (w 0x32c5e3828b0e8e 0x3212375c2930146 0xa2c3a38743939e 0x17ec23680cb178e) (w 0xc2a286a70d52 0xa4c66082930146 0xc2a286ea8bf7 0x240414985fb19ca))))))))) (q (q (q (q (q (q (q (q (w 0x239c2ca89931a96 0x254078813f09e6 0xc7788862827f 0x11b420b45fb81e2) (w 0x216e4a3896f106a 0x263c42d85fb11f9 0x218c25a830d1812 0x257a2fdc0f10006)) (q (w 0x3c400186210b32 0x216c75088fc90b7 0x275c4de885e90b7 0x263c3268d4b11fa) (w 0x199c2fd80a310b6 0x25409f899911c6 0x1bac672409581e2 0x166442b413f8526))) (q (q (w 0xc0c71d8bd910c2 0xf444a445fb9c22 0x105c430864d173a 0x199c3e9884d08da) (w 0x212c42c88530ff2 0xc0788e110bf6 0x17ee3e980f0882f 0xc258812f11b1)) (q (w 0x372a375c80911aa 0x11741f68aa303f6 0xf4c09788d910b7 0x23542bc800308f6) (w 0x166449a412f9012 0x3c4001830317b2 0x1bac097866290bf 0x17ec42f88cf01e2)))) (q (q (q (w 0x2382097c095082e 0x34da375c9df1a96 0x217e2f186e702c2 0x220c42f8bcf1189) (w 0x20c447d846d1b86 0x27b471d864112da 0x199c07881e90606 0xc84392485f882e)) (q (w 0xc86333838d071e 0x1a9c17184f10a4d 0x29344fe8c3905a6 0xc843ab875913ce) (w 0x17e42c843218cce 0x293416986a70392 0x1b9c190452793ce 0x1b741cc85370a72))) (q (q (w 0x23641e880cb077a 0x199c30d81e9173a 0x236c40488d5082e 0x217c470864d119e) (w 0x4bc00180f10dd6 0x7141f3412f812a 0x33dc1b3432195e6 0x3a844794539852a)) (q (w 0x2f62373c5990dbb 0xf4c37384b110b6 0x105c078800308f6 0x2afa2fdc5fb0af2) (w 0xef465c86e78e5a 0x25b4418894312ba 0x28c17b8d4b17b2 0x28c47786e68dd7))))) (q (q (q (q (w 0x302c27186670e2e 0x8f406387248dcf 0xe343e4838f0d4e 0x1e343f886490dce) (w 0xef45ae87590e8e 0x199c38b80a30642 0x12c453788fa8643 0xc84373c6dd1d42)) (q (w 0x105c375861b03d2 0x4bc2fd800301e2 0x15ec1614095812a 0x258c6b9878d139e) (w 0x2f6432089931202 0xc0c4f68e3b13be 0x4be708886711ce 0x2f64161c59912c5))) (q (q (w 0x4fc6fd432185ee 0x158c19089010526 0x11b470888670a8a 0xc8600180f1025e) (w 0xa2c3a385650e85 0x32c5e38ce51bf6 0x352c4808293027e 0x4bc05183211326)) (q (w 0x151404a886708da 0x25600180f11c22 0xc0788e1115cd 0x4fe3b88a98825f) (w 0xc0c5ec859512bd 0x3c4001859911ae 0xc861aa8b1e8517 0x319c54c84dd1bd1)))) (q (q (q (w 0x1bf44f389cf0ee2 0x5a404e80dd0df6 0x23cc19080cb10f6 0x2a144f684b10c7a) (w 0x18f415f44178fa6 0x12c422e8b9d07da 0x166420b88d9057f 0x15e4097828b07a6)) (q (w 0xc04a80f108f6 0x38ec5ec895c8517 0x12c453744178606 0x105c46c88e10af7) (w 0x27467c8ba2882f 0x32c44185fb82d2 0x18f443088fb0642 0x1f4c70889ed1c76))) (q (q (w 0x3c4145841711ae 0x1ea2145c003012a 0x216409c8a990782 0x151443187f910a6) (w 0x1e9c1e0887a882f 0x24cc41089570006 0x2a6433985388dd7 0x257c42b846d0dd6)) (q (w 0xc07886210e12 0xf0440a45398ac6 0x255c41089330272 0x151420b8b2f12be) (w 0xf067508b3e8273 0xc07885390272 0x4e604a828b0b32 0x2a643d3832d1105)))))) (q (q (q (q (q (w 0x2e8c3c48a3306ce 0x20c44a1898f0146 0x1c246a5886112da 0x14e6708884c882f) (w 0xcb619687891745 0x214c42c88451b4a 0xcb2375c47b0ff2 0x20c44a188830152)) (q (w 0x12d41868c0912da 0xc34532432d8dd6 0x2122375c98f10c6 0x54c58f89a506ae) (w 0x2a64430864d151a 0xf441968e110f4e 0x1bac1ea800301e2 0xc07884170a72))) (q (q (w 0x3a842d588fc82a7 0xc078841702a6 0x18846a5895c82a7 0x21842bd8856865b) (w 0x2cbc604895c882f 0x23ea29cc4b5061a 0x1b9c20b46eb9d42 0x105e00180f10a72)) (q (w 0xc09c8153065a 0x4e6145809501e2 0x166415f86dd10ad 0xa2c23d857907a6) (w 0x3c409c87d31c22 0x2e8a0a9c003012a 0x3b4a196c9d71452 0x2a640e288b10bde)))) (q (q (q (w 0x1e24519836716f2 0xcb429cc0a31746 0x54c20b812f0146 0x3c414581390fa6) (w 0x3c64a68095812a 0x29343b0844f0d51 0x7e2097c7cf0fb2 0x19bc33881398c66)) (q (w 0x7e632a879082a7 0x3a8a145c65505b9 0x9bc3e0432d82e6 0x2f520ffc1ff1b4e) (w 0x1f241c789d7027a 0x1f644f387611466 0x27406e413d8f9e 0x335c167441782d2))) (q (q (w 0x19be0b489e4889f 0x264338c2990561 0x1b9e28a8b1c8dbb 0x91238bc06b0f21) (w 0x16a44a6472584ca 0x38223a1c0950e5b 0x17bc00347a99cd2 0x21163408ea6902b)) (q (w 0x164a424c34517fd 0x19442c345938ca2 0x21663298b328b0f 0x3bd242dc6531dd5) (w 0x14344a0485f8c96 0x2c605888d690c3 0x3b62445cdc71c49 0x190451e48b98ca6))))) (q (q (q (q (w 0x247633d869c921f 0x1cc248fc03d1e71 0x12dc0f7401f803e 0x19e177806683df) (w 0x361a0a9c66702a5 0x19ec59347319d42 0x19e32a8066924b 0x2252493c0ab1cb1)) (q (w 0x70c2c0489584b2 0x19cc2b68ac88b03 0x13ec64e456d8536 0x24ae7778ea889f7) (w 0x2c7200ac1590029 0x33745e3493782d2 0x105a49cc9e7149a 0xba4035494594f6))) (q (q (w 0x241c3398c7e9297 0x290c64a839492cb 0x254472497182d2 0x14ec39187be92e7) (w 0x1a9c12185c30ada 0x1c545268ac916b6 0x1a121c29b13ce 0x107c385453b997e)) (q (w 0x1c8e2538a888e17 0x20aa3dfc353158d 0x29cc67a40f181e2 0x97c7324977816a) (w 0x2b9c4bb80f092f3 0x2b9c35183890022 0xfc675401183d2 0x26464018be292ef)))) (q (q (q (w 0x12bc4c88df10cc1 0x2b9c0788011016a 0xc145734011929a 0x2008c011129a) (w 0x4143e44991896a 0x1fac3fb89e705c6 0x345c07d8d5f0e72 0x18f467441058cce)) (q (w 0x37e410749958c7e 0x10346a9811b08d6 0x1d5c3f089d7071e 0x224414984010e72) (w 0x26442b189fb0b36 0x199c351838908f6 0x4457380f111ae 0x20c44b681048237))) (q (q (w 0x29bc4fd88a511f6 0x1a8c1c489910236 0x4457380f111ae 0xe2470880008237) (w 0x46e573811b0d46 0x1a8c1c489911a71 0x22646b48b3e841f 0x4457388d7041e)) (q (w 0x263c6898e42841f 0x8ac02589f68803 0x1f24024825f019e 0x17bc4f3872f118a) (w 0x220c39c873f0b9a 0x39ec1498d171392 0x25b44a188fb0d02 0x11ec2008a6f1326))))))) (q (q (q (q (q (q (w 0x70435183890002 0x7cc1c88b208093 0x23ec28687c71d8a 0x1d6c2008a6f1326) (w 0x2d9439c89c513ce 0xe2400080491532 0x26442d681c10d46 0x2f52024c3890d46)) (q (w 0x323a025c9a5155a 0x2262067c73902b2 0x46c10789fb0092 0x4457380f111ae) (w 0x2f644ca865e8023 0xc3400380498a1a 0xe2400089910022 0x46c57380f10d46))) (q (q (w 0x17bc1334011929a 0x46e2f18cb281e3 0xb1a107c0cb1af5 0x25446e422b9bfe) (w 0x35443ef8cf684cf 0x100604a882a8723 0x180a082cd690209 0x11cc24e472f84ba)) (q (w 0x5a469f49958986 0x26de2988d42936b 0x309c61881a1183d 0x27762538a6e8343) (w 0x2ef44bc89b70ee9 0x2dc58e47758022 0x26d606589b493e7 0x256c70e877510f5)))) (q (q (q (w 0x100417682a313ba 0x17fc5fa8a988eeb 0x1d5c2f085d3016e 0x387463a8d3710f6) (w 0x22ec4ee895b02ee 0x1dd447980fb12f2 0x16cc4ae88d91266 0x17fe20080110b36)) (q (w 0x23623bac9b712b5 0x129c2cc889b150a 0x444db89409177 0x27ee0658d2893ef) (w 0x27da4ffc8cf11be 0x277445248bb9176 0x288e2538a84941b 0x283451189dd11c1))) (q (q (w 0x289e4db88a29447 0x100445d8a2313ed 0x143c6dd45ff8bfe 0x83a511c3b71177) (w 0x21c443d8881006a 0x3a340f882d29453 0x288a0f8c20f1a4e 0x2f1a51ac80b094e)) (q (w 0x17fc0034a379af2 0x26c586838e8bff 0x193c32d4a3982d2 0x28f620084a71477) (w 0x10e400d87291a9d 0x350c69f87570eb2 0xd44a0817718ea 0x1dd40e086670022))))) (q (q (q (q (w 0x1dd62ff8011147a 0x14d4410810511e5 0x14d639888f8820b 0x16cc0824a3d936e) (w 0x2292082c5ff0eea 0x1eea3bac9dd0fa6 0x2d8417184e50532 0x1d644de89fd0562)) (q (w 0x71c0b4809b071e 0x16643ba4a3f836e 0x1dd4754889a8eeb 0x1dd60828401094e) (w 0x10ec3fb86391a81 0x1d6463a443b96c6 0x26dc3e988a29487 0x5dc1654a478022))) (q (q (w 0x199c5b1896b0fea 0x4143ba8a468597 0x27742cc88fa8eeb 0x2f5449487388feb) (w 0x10ec3fa82930e62 0x17c221dc5450cce 0x18fc24883c70842 0x17c6253827f0cb6)) (q (w 0x28fc2f8850f10e1 0x224440688b111fa 0x17c60e285450e62 0xec447782931bf5) (w 0xa4c41347f5875e 0x17c45b188f50fee 0x199c21d85ab0fea 0x24cc39888f28877)))) (q (q (q (w 0x10ee2a2843b12ae 0x199c16587f51479 0x100400887750876 0x41600381050bfe) (w 0x5be0b4809b02dd 0x3512165c09b1025 0x10ee6a88e190126 0x17c64f3878b146d)) (q (w 0x21ba2ffc30f0cc5 0x1dd61c78169146a 0x226a2f8c0cb0be1 0x1c2a3fac59f0b42) (w 0x2bc40a184cd0126 0xc7460f8a0716c2 0x1c5452689bd13fa 0xa5433387570eb2))) (q (q (w 0x5a404d8c3c8e17 0x21dc43e8730904f 0x18fc45d4a3590e2 0x28f621d8602946f) (w 0x199c3ab89290e15 0x10f2385c827052a 0x253221ec6cf0ef6 0x30c451e4105820a)) (q (w 0x28f651f8a388d9f 0x2ec460f84cd1d6d 0xc741718b61081a 0x1d444fe87570fe6) (w 0x199c3a389e70e92 0x138c2378130948f 0x17942ea87788263 0x27f43658b611493)))))) (q (q (q (q (q (w 0xa5c14c8537013e 0x24647858f330eb2 0x107c27c4a53820e 0x2d842068d8914ab) (w 0x296e151855494af 0x103420f84c31955 0x1b2c5244a7396c2 0x355443f4a7b836a)) (q (w 0x22843b580350f4e 0x2a1e0e086a30712 0x2f32546c7d311ed 0x3643d74aad8136) (w 0x2ae425d8a6e9573 0x22844ac85a712fa 0x256256ac0d9012a 0x25445088dd150e))) (q (q (w 0x16ac6114a8795aa 0x1a6c34e8505029e 0xcf45438e6b1c72 0x14c4746414f8d02) (w 0x226c4af895b04d2 0x33b45258b3f029e 0x53e340833d150e 0xd4065825f17e5)) (q (w 0x2dcc44c8e01126a 0x53c30d8e7b0d36 0xcf46768a4b167e 0x53e543847b0d02) (w 0x28e256acd3511bd 0x226c46c887b0382 0x321c3b38d1895af 0x22623b3c5310136)))) (q (q (q (w 0x53c73d8ad70b66 0x25fa0a7ca8708f6 0x2544ac4a87812a 0x2b7e04a897a95af) (w 0x2dec210808108cd 0x14ac048855b0ab2 0x293437f86a901c6 0x129c1c987570eb6)) (q (w 0x9a449b80818a1a 0x26d44424467806a 0xd4339846711fa 0x190c53644678e46) (w 0x224249bc4a70642 0xf1a4d7c86b135e 0x2442ac8b7b08b2 0x1bfc35480e30a56))) (q (q (w 0x129c3ab875b149a 0x2ec458e44598a1a 0x2b8e3398459136b 0x2b8a575c5a71105) (w 0x119c4ee8aeb02d2 0x24dc39189af006a 0x32c47c44678802 0x277c5148f0d1a7e)) (q (w 0x26be01a867316e6 0x1dfc59f820f1281 0xd44d78355016e 0x5d4451420f8ce6) (w 0x83e2008467041e 0x24dc4798e7310f5 0x349459844678e46 0x1c8e134846712b6))))) (q (q (q (q (w 0x14342338b0914fd 0xbb41518bbe88cf 0x330c78688f310f6 0x1c8c4af846712b6) (w 0x83e200820f1136 0x25446e8f13150d 0x156c29588bc88cf 0x19cc134808102b2)) (q (w 0x2d92040c50d094e 0x238c72b893d019e 0x143425386730102 0x2264107803508ce) (w 0x395c0bb893c8103 0x2982067c8e31312 0x16b4451844b0a62 0x2061078081019e))) (q (q (w 0x70476780151279 0x1a3406c88dd104e 0x19cc22c838e802b 0x28cc37888d6819f) (w 0x156c29586a90fee 0x129c28680cf02b2 0x254339814f002a 0x151401a8081041e)) (q (w 0x1a8c3b588dc802b 0x2bd446988d68103 0x5644c820f002a 0x15244ad89dd1d8d) (w 0x226c46c89590382 0x2a641078095002a 0x560828011029e 0x39ca067c1b91785)))) (q (q (q (w 0x220446188f904be 0x83e0ba8988829f 0x2ad222cc0951141 0x2ec443f44678e86) (w 0x17c431e87570642 0x25f41e68a8d13da 0x4471d8ad7012a 0x2a12190c015020a)) (q (w 0x5400880d90976 0x1c8e6ff8c148a93 0x204a190c3210a91 0x26c54685498196) (w 0x352c4a488f68eff 0x19cc2ca897d0c9a 0x9fc2f78c7c904f 0x2d6c0e282091182))) (q (q (w 0x1d1c4de875116ca 0x209c5438a8d178e 0x21fc3d38a99052a 0x20446e80110efe) (w 0x29f2040c389012a 0x202104c1690136 0xc8400a810507a2 0xc0c25380488103)) (q (w 0x2bb4246869c8093 0x330c59f4321867a 0x18f41908a991282 0xc0c54287d313da) (w 0x41400a80810092 0x18f4764477f8022 0x414253865b0c7e 0x16544c348278102)))))))) (q (q (q (q (q (q (w 0x2364427895a917b 0x1d9c438493d91e6 0x22023b3c8cf11f2 0x1d9c065884f0412) (w 0x1f4c73d89ff0413 0x2a0c56a476788f6 0x236446f81771e5a 0x2f5477e89089293)) (q (w 0x24c04f87390eae 0x22f4293816102e6 0x23e406584331026 0x293a293c67303d2) (w 0x149c0bb8c750866 0x83c4a482090232 0x83e33983d103d2 0x10ce46f8cc3119d))) (q (q (w 0x90c3b881d30019 0x1aa46d584cd17f2 0x326c18e8e47116a 0x1c5452687290dfe) (w 0x31d43ab875b13ce 0x82408c894102ee 0x19cc49e8433052a 0x2a643e9820f0c36)) (q (w 0x41400888270ece 0x1dfc040801503d2 0x563d380b8801b 0x2532040c3cd0be1) (w 0xc7c695400d801a 0x2692082cd27178e 0xd9a107c1c507ae 0x21fa121c46d1da2)))) (q (q (q (w 0x237419d841902d2 0xc7e00880951306 0xf5e19d833910d9 0xf5c437833f115d) (w 0xce404a88c08867 0x149c4b988dc8a4f 0xcf4133431f863e 0xc0c369431f863e)) (q (w 0x27f4381452797b2 0x260c4bf87678eb2 0x1dfe33980951762 0x25fc1a888ad1181) (w 0x1dfc04a898310fe 0x3400880d90a4e 0x1dfe133831f1532 0x25fc1328acf12f9))) (q (q (w 0xd4c04a88c114de 0x2a6413385270efe 0x12c400880d9063e 0x16b4455431f801a) (w 0x1dfe3ac89fd1b9e 0x24e2413c265072a 0x2bcc48089930bfa 0x209c181862104ae)) (q (w 0xe543ab875913fa 0xe56008800d04ca 0x149c1ca84191331 0xe5600880d9001a) (w 0x15c46385d71a6d 0x342938169072a 0x15e19c801101b2 0xf5c44488ad1109))))) (q (q (q (q (w 0x34293833b00ae 0xe3202bc01101b2 0x229a1cac2650efe 0x26c41ca899912f2) (w 0x8741af8a6d0c7e 0x3429384b10712 0xd7e02b801101b2 0x19cc00887671761)) (q (w 0x21ac1a8888c872b 0x9a43b3838c87af 0xe56339839507ae 0x220a1ebc6730ecd) (w 0x29b41eb8bb103d6 0xc0c4d882570c7e 0x342588011072a 0x24041348e7284af))) (q (q (w 0x19344d88a891156 0x1d5c5268b151326 0x232c1a888891762 0x4400684b104ae) (w 0x95e1af80571532 0x1934544801911f9 0x23f200cc6730962 0x6472286210ffe)) (q (w 0x327c5d8875713ce 0x15c54c835f04ae 0x4406c800d0a4e 0x1fac3b087748033) (w 0x239c33380110e06 0x2d8449c87e080af 0x18bc31685cd0bf2 0xfd431081fb119e)))) (q (q (q (w 0x11745ec86d30f52 0x4406c805711c6 0x64473800d0962 0x32545674019863e) (w 0x16b4452405789b2 0x5a44f5425780ae 0x229c47e8885118e 0x149c54c8257131e)) (q (w 0x2a2449b833d06a6 0x12c400880d90092 0xc7c00680191a26 0x1242ca88e08093) (w 0x95e18f800d1a26 0x18fc582812b14cd 0x1ea45ce8a9b123e 0x95c471845d0da6))) (q (q (w 0xc7c00c850d0092 0x12c400880d90712 0x9ac0524019801a 0x364369852e8093) (w 0x1c7a052c00d0022 0x22dc39842578876 0x203451f431f9162 0x28d40b78a3911de)) (q (w 0x23f218fc31f067e 0x1d84519861d17aa 0x2bcc0e283610fd6 0x15141c4831f043a) (w 0x29431080110556 0xc7e2798019001a 0x5bc3b0861d10f9 0x2d8c47a896f0fee)))))) (q (q (q (q (q (w 0x2943108011063e 0x13cc00c8667001a 0x251c39888fc863f 0x342a2870b0c3a) (w 0xf243fb435f8022 0xd741af8b6312de 0x199c279831f1532 0x188400c82ab0712)) (q (w 0xc7e003800d014a 0x29bc04a859512f9 0x220a1aec00d0962 0x342c1348e410b2a) (w 0xd7e1a083431132 0x15e02b820f1189 0x9a40e08e410fd9 0x15c1ab88990c36))) (q (q (w 0x4400c835f1532 0x34258831f14de 0x2442a48b3e80af 0x188432d863f14ce) (w 0x4400c835d00ae 0x15e00684b1063e 0x4406c86d31c89 0x83e00684b114de)) (q (w 0x29bc1e982bf12fd 0x247c58242bf8962 0x152447e435d88ba 0x3641c4835d06bf) (w 0xd7a1aec00d0022 0x2441ae812b1996 0x18fc15f850d14ce 0x83c310865b07a6)))) (q (q (q (w 0x29bc00c80950022 0x15c00684b1063e 0x15e04a89828033 0x230470e835110fd) (w 0x2544bd88a10236 0x6413380570cce 0x1a8c1c4876b0022 0x291c3b842bf8032)) (q (w 0x230c19c8a990536 0x25ac47c80cb12f2 0x21b218fc011127e 0xce4333811b1c3a) (w 0x289c18f81cb0676 0x12ac23d8a890022 0xc7e0068019057e 0x5d454c8e1d0865))) (q (q (w 0x223c46f811b0022 0x640088667063e 0xc7e4fd89008237 0x46c473898d1512) (w 0x3400c82bf0956 0x1784650411b8022 0xc745b082e3098e 0x30c462487150fce)) (q (w 0x1cf439c89c5184e 0x2a6414a86f10e16 0x28e44618881067e 0x24fc4b581c114a6) (w 0x199c00888a3105a 0xafc4db8010857f 0xd762cd8986857f 0xafe08d8019057d))))) (q (q (q (w 0x5dc0e085311e75 0xafc4c688ab0022 0x95a08dc0190236 0x28cc451882d127e) (w 0x1f845268b630fd6 0x644fb42578cce 0x24fc4b58534857f 0x12ac754831e86bf)) (q (w 0x46c15f898d00ae 0x46e00c800d0022 0x1a8c1c4876b04cd 0x99c19e81ca84cf) (w 0x46c00c801115be 0xafe2558a3a8397 0x228a1b0c00d0396 0xd5454c8175029e))) (q (q (w 0x64008833d06a6 0x19344c3414f8236 0x228c47c865b1ad2 0x2ab443843958032) (w 0xd041a189fb1162 0x234c54c43c982ee 0xf2600881770792 0xe541e489fb1121)) (q (w 0x441b0814f13fe 0x72c255811b0032 0x2a944bd414f801a 0x6404a800d029e) (w 0x46c19e8a9902ea 0xd5c440414f8022 0x275c0e2809b1186 0x1cb97aa))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,139653010686105),(1,123153825833025),(2,2150098839976533167854894152990724),(3,2064508),(5,2398315446752919101445),(6,109959686586433),(8,69827041959960),(10,9335065914029609517205),(12,9187491962535887700033),(15,3763460089245669244944),(23,1531277205324406804),(27,9740205152083120300036),(29,40046908306449711013435598026268213301),(32,92369178460297),(33,109961364504713),(34,118477608307068424572575750),(35,1139531116745236628),(36,419246652974228025740598390206047004631046),(37,4169256924874264649764),(38,1139548159443640477),(43,9298280526013585653825),(44,14942214005766452543494),(51,69822587350208937536323718),(53,8523251547150365376681),(57,1711436586065551445),(62,941353488532947089),(63,105015240040582),(64,1860043275852242969),(65,75264709028462819206832230),(67,435612938825829275540284432597376827564038),(70,427414925790639929659021419506189495140375),(71,435574390970560118228777566605317358354438),(74,136897721180225),(75,66524010487827),(82,76171514127672629022097473),(83,100616656707686),(86,69827377963105),(88,86321931657268),(102,99516071190556),(103,16019927501525649010622472),(104,10256632915856673923090),(105,1926992337962773258603244275417092),(106,10604445847),(107,12215107735),(115,55617081717386495095152791),(116,169328347815956),(120,1139543211976794269),(122,1121499123163668532),(125,572025879736623145),(130,4685909895566818746390),(131,175926222889001),(133,72845455337600367404908678),(141,9298280513369201901633),(144,999920077515260000),(147,6789090952340601839637),(148,8892235968219786322073),(151,62642445469470210956024119208540569606),(152,563017029738209300),(155,66499000599488434414002316),(156,462804624541409830061243905413651257065492),(157,96725650673923516201844767),(158,113944136488027611631886342),(159,170436785004566),(160,14130642861308592693321),(163,7969822189595405746312),(166,7010591510957521068184),(167,9187329828551255851073),(169,6896333739189557541592742880313364),(170,14966522007),(171,123160269373631),(175,983017480915911197967628943364),(177,106115154485421),(179,10330361344806667583505),(182,1072079650509884784176798081030),(183,292764215905853465),(186,572010483352559641),(190,1540287703718469705),(192,1013405584475791494),(200,1387155418165714969),(208,520004628351200906427675632863762456977414),(210,106115691405438),(213,14124386227962115924295612256487645190),(216,124825206662251983023669283),(221,1966121),(222,103366442524693),(223,9335038892430503157908),(229,762647537022877452764862390297),(235,10847144907794660253730),(236,10847144912193109426215),(239,12544200348019940556805),(240,3375225),(241,1121523314097307816),(242,9408965512754080579751),(243,100067236438119),(245,69827377897575),(246,108863933456486),(247,9187433422341425930393),(248,2576168106353267182933206282477590),(250,1139548160517742797),(251,8707854109071897624645),(252,16577388646),(255,6789181034780524003462),(259,1121506819946389657),(260,554652150366173326682916036633),(263,9187491950991015608385),(265,1582191373794627735529869023584265),(267,75566534542408513138040986),(268,128654404575399),(269,128655344099495),(275,65289853292827638014066824),(276,115465033918162785513750550),(277,846777897163399252),(278,855784546460819582),(281,8301940162809621061767),(282,1139539910891774092),(289,382846104460763161),(290,8120705072),(291,1076457628526428294),(292,7969822186296669536391),(296,104465954168967),(299,7728152706908456741698939453349913),(304,1085497266528428201),(307,9187487471584200876097),(313,1085464828586475654),(315,1085464828318040198),(322,619042866131027395395489865862),(325,8523251547150365376678),(327,8855234388183685071007),(342,76776124683524217620529326),(351,136903493492919),(353,138551887888487),(357,247727118509875222),(363,2809977),(364,66526762410006),(365,855785096552431766),(367,10330559509787811454981),(369,25502392427),(399,76169041822589797190344729),(400,76473782440060379754594485),(401,14794640053176776130566),(402,855787295844155546),(405,563016479579480093),(406,1441214007527809041),(430,126458870366249),(431,67706561085287942656008217),(432,9187329829650767478849),(434,869299743993495686),(435,1387155418434150425),(437,869299743725060230),(442,1376377),(443,66524144902189),(456,65965413987459128811088709012177338372),(460,1540282755311919129),(468,67),(473,1613958),(474,199),(475,1728646),(477,1878068670753316884),(480,100061262815257),(483,13691846853),(487,179227241021511),(488,1638599),(489,1884359),(495,1445724208050642973),(499,209460522156052),(505,136905707921448),(512,136903425777729),(513,14942340130748496445506),(514,65289410679062857581273236),(515,1679494),(518,208915733127260),(519,1794182),(520,1925254),(522,128657491853447),(523,10330559522981749661718),(525,1531270608053706772),(529,1080987070704001168),(530,132507124736176),(531,14832795845),(533,13423386765),(535,1878051627853062164),(538,215511124738119),(541,119997251088368065889640454),(542,2271867584580155762065474714730502),(543,34155290679404314486874137),(544,1004400035360940166),(545,138005420974249),(547,11419241649460362296378322640699306585317047435270),(548,69288544861289337764097563979617083398),(550,25636626511),(551,118788399055730829789544452),(552,623994323835330557705716727873),(553,12913288357932669026334),(556,9187433404195859341352),(561,1085497267669303441),(562,1008921229187940496),(563,131949918855233),(564,1148553159742546110),(572,14228807835),(575,119988433544700833395154950),(576,589382020818824303714407374620712511971334),(581,188022192783367),(589,53171270007002193323556708665327460358),(604,139102986404027),(616,1638521),(617,77078355922232001445683334),(618,837765198806908986),(621,1139532766214004890),(623,983017481616946023962197041158),(626,208915598630941),(627,208915733127281),(635,1711436585125912605),(636,2150173130585465956269840052797468),(637,7059120378777737954406932310155292),(638,20804198407),(639,9408852907919050186912),(645,1013427027905683616),(655,2498849),(657,69827377963102),(659,9187564039926101483672),(660,1148553161084821670),(662,262472608284849956899566780422),(668,626470504374031889441134911513),(669,1134976933206597661),(672,123160269373598),(673,139652943790238),(681,631417430230437543553942134918),(682,959366238379024541),(683,10847144907794861588519),(686,8892344075504718553248),(693,255045572327589054522597621764),(694,6369444227231715122959442204016680),(701,136904701649097),(704,1349327127030779783071730587415475434436050950),(707,140203505017022),(709,1139510222869700636),(712,1121527164602728614),(713,1148547113099509926),(733,1825580282690812405835944039596036),(744,208915598811243),(750,1711436585461579853),(756,14021056788618216644628),(760,227053849206809),(765,3136275291039496085526),(767,75263602129241704745992344),(769,119686534126683053747281926),(770,846777347407683732),(771,109963445067897),(777,1148557009711120606),(779,1080995317913796782),(780,1144045712696983726),(784,1121520015763759273),(785,34156213174242234870399008),(787,4612122914324446879769),(788,563016480385048635),(795,1603340846542389284),(797,1945622115810689074),(804,22951927815),(823,66524815794201),(824,169328347611155),(828,118781610915157872095215674),(834,1148553160010981566),(839,114860497212369227316109332),(842,37782916774040687840886804),(847,9335178522163913654445),(858,140203706269886),(859,120960574455942),(861,14351864145614343290884),(862,14352044320389790793794),(863,14499438098204019703812),(864,8744815141316982169778),(865,14647012050793696116740),(866,14794586003383372529668),(867,14794766178158820032578),(868,14610172612439680614406),(869,15089733908562725355524),(870,15089787958356128956422),(871,53175367006693155433501265334951419910),(872,2679079),(874,3514653),(875,3547417),(876,1139543211641413805),(878,169330495365139),(879,3925393985485653871756437195514511943075569684),(880,65289816597522066475122840),(881,1531340431739609141),(882,14462598659850004201478),(883,139103322218524),(884,193138595101796555179694358532),(885,8486321985119372877849),(886,846776247090618516),(887,109963377434678),(888,169328750534697),(891,3252503),(892,1884281),(895,3449113),(896,3514649),(897,208915598884977),(898,3219739),(899,1860053722890649650),(900,136904298651801),(902,1107994371125469286),(903,109961968525449),(904,3547421),(905,572025880273846364),(906,3383611),(907,7010591510958326489190),(908,3514697),(910,3252519),(913,9187325324954447355988),(914,66528037314605),(915,3219755),(916,227057674756163),(918,2031729),(919,980482666146410127409010647046),(920,314474552452475726196831068185),(921,2271823009066154195719340926566406),(922,16040427691),(923,11252991316006586122306),(925,7),(929,69826572361793),(930,9187491964736656031880),(932,3449143),(934,3547447),(935,7379566924828962529432),(936,3416379),(937,3547451),(938,79),(942,175928370536479),(944,3547457),(945,3219805),(948,1135033558256656425),(950,3514711),(951,1085473624947933318),(952,170428262178838),(953,14610298737421724516418),(955,14499618272979467206722),(956,15053020595190753755202),(958,519972560624358351501683926580834131378182),(961,18611443550928946813727391438361403431),(962,3449173),(963,3514709),(965,3383639),(967,38386973855492674603425817),(968,1884262),(970,462804623993757532755614960456840637448198),(971,7121285486748617646214),(972,2515281263158786803703400460992540),(976,983017481616946023962465476614),(979,139103321940125),(980,16711950535),(981,3514721),(982,109961363660824),(983,9335065927773974864024),(984,1638441),(985,3481957),(986,3383655),(988,136902688120985),(989,20771398479256600583629474769317969924),(990,1387155418031472665),(991,1139548160852926637),(992,95668115996806),(993,6490608781232529090569229977190406),(994,66524413337620),(995,170427993727014),(996,170427993726998),(997,756690502862282780),(998,990909029164671124),(1001,16711606441),(1002,55617303037778584380014728),(1005,1130522268021661844),(1006,1112493574183149722),(1007,14647012061241271173124),(1009,3121273),(1010,1148520721598988442),(1015,2548021),(1018,109962437992551),(1023,170428262178841),(1033,30240126713876),(1034,132507057365116),(1037,1139527815324213374),(1039,12949965645805820968966),(1045,1736788),(1052,1387155418165714973),(1056,1531277205324603421),(1058,139104060186811),(1060,869294245496037524),(1063,572010482681421849),(1066,1582191373794443236556237485244420),(1068,1148520721666203798),(1069,1148520721598955670),(1071,1148557009912447166),(1072,139103053717600),(1084,72845935074565467380719792),(1091,1139543211641249949),(1093,9187564039926101622977),(1098,517249968732870609721648218416342255255558),(1100,1376296),(1103,609123930057148854766536884358),(1116,140201826934967),(1117,8302007727800892760198),(1119,517249969199395741771411336494911381028870),(1126,1121523314231525544),(1129,292766414929207328),(1131,1474612),(1140,815235105437220888),(1144,1148550411634475184),(1153,554626153516774707917492453380),(1159,127005875396777),(1160,1531274456545533971),(1162,65304613033049719708100419187558629380),(1164,292763116193030185),(1166,140204712886460),(1167,8892303531561723437201),(1168,1572928),(1170,1148557007496159389),(1171,973123632967559884220785664006),(1172,227057338966066),(1173,1121523313090568345),(1178,1638472),(1180,1860056472474804249),(1184,1835104),(1186,25692071991265921446649878),(1189,8523251546600475345065),(1190,2031736),(1192,11400524733449293209620),(1193,1441187617906696224),(1194,2029367045683283148820),(1202,1860088912900251715),(1204,954858789118541908),(1208,96720412005798554229776409),(1211,65289853518014216452341897),(1224,1144051209113960601),(1226,188022730219590),(1233,135802304004277),(1234,175929444278317),(1235,16108011641),(1236,1540401503171698710),(1237,1540401503373025311),(1238,1540276157235519513),(1240,1121531561642467497),(1241,8523220017553987543176),(1242,175932329959449),(1243,572025878662881305),(1244,109963646017594),(1245,1121502422235496621),(1246,3416373),(1247,66524010659860),(1248,3539065),(1249,208915598770235),(1250,3449141),(1251,1139548160517480629),(1252,1139548160517742805),(1253,2150158270771006118228631549427716),(1254,103366241173525),(1255,3416405),(1256,2793793),(1257,77076068507949713904205980),(1258,187471095005216),(1259,169328482099220),(1260,92919873732657),(1261,9408740302525538148403),(1262,136904701649109),(1263,16711606453),(1264,2629913),(1265,2629753),(1266,8120705056),(1267,3383607),(1268,2629943),(1270,136905707921577),(1271,828759099802067089),(1272,7121298999747328475305),(1273,117110136283164),(1274,8892344075504718184593),(1276,1121531561441042585),(1277,572010483352526873),(1278,3416445),(1279,67706561323979820337889305),(1280,1139545959749345461),(1281,4612235510913945837593),(1282,25569009696),(1283,169328750534676),(1284,3121461),(1285,37783433354950488090910740),(1286,9187491975732778549288),(1287,17114800312),(1288,136905708019893),(1289,136905708019881),(1290,37783433413482439839727661),(1291,1013416030708703366),(1292,169328347856941),(1293,8154447273364238590130),(1294,1387137825644060713),(1295,137455463710854),(1296,959370086871089309),(1297,1013428677709635718),(1298,136905708019865),(1299,67706044576453876708081689),(1301,4612235511464171552818),(1302,2793753),(1303,2531609),(1304,382836208453230600),(1305,3547445),(1306,450657327092879388056857313305),(1307,9113705001090228134022),(1308,292763115253375001),(1310,2576175528250072234376139045543942),(1312,9335178530960543547549),(1313,228704928669721),(1314,1585336894333091872),(1316,123315045777652445849600045),(1317,136901815623861),(1318,3383679),(1320,116010826244244),(1322,2211045119104011747347490360803356),(1323,63140905975317195086882775011005145116),(1324,169878908960800),(1325,959367338091978909),(1326,4612235510914550038560),(1327,1121531561441140889),(1329,4612172457769041264672),(1330,16711999672),(1332,140204713017532),(1333,1139548158973935773),(1335,16711999704),(1336,136905708282069),(1337,7707630123940677681275092622393393),(1338,136901480063124),(1339,16711614643),(1340,2150158270771006118235229424582662),(1341,170159296017521804134466056760737304461316),(1342,2029380556482165260308),(1344,122610177507483),(1347,9187559529174681911361),(1348,136903694672053),(1349,1085498366040219817),(1351,833265447134494760),(1352,140204444131497),(1353,833265447134036008),(1354,68009493813736415738118280),(1355,959370087072440473),(1356,1523770),(1357,8892344074404737130656),(1358,136903694753945),(1359,136903493427353),(1360,9187347835804684288040),(1361,8892344072204908544136),(1363,136902688047257),(1364,66526628192324),(1365,7121222428107295891592),(1367,19647000148815909365219348),(1368,797230050293841964),(1369,7121258459103539544200),(1370,1966192),(1371,106114751733872),(1372,9335065927773974863897),(1373,14020088513050138288157),(1374,66524815949856),(1375,186922681532436),(1376,68010047216041584393093256),(1377,170979561619478),(1378,990912329042010260),(1379,1139548160852983981),(1380,170428262178854),(1381,1409068),(1382,869292046204256390),(1384,101166412267655),(1385,869295345141883030),(1388,1711437685778554909),(1389,6936768500368374202512),(1390,136905708019895),(1391,9187487471580643852353),(1392,1148555359906439351),(1394,1387138925356941332),(1395,1245208),(1396,76472675527300427052908684),(1397,1035913681101463580),(1399,1878069770600488980),(1400,208915598639163),(1401,208915733127213),(1403,140204713017564),(1404,1148557009375518910),(1405,2398315446753187594260),(1406,1139511872942653613),(1408,139104999809221),(1409,1085468676877262984),(1413,17114800344),(1415,1535756613347213332),(1416,8892159402078050238600),(1417,75263491412734719762284680),(1420,1148524020670529670),(1421,1715941284600668219),(1422,1277980),(1424,8892344074403931488409),(1425,2531449),(1426,1139548157631504477),(1427,1139548158973976733),(1428,8302025743848334500000),(1429,88521223381088),(1431,136902687924377),(1432,210015244525627),(1436,210015244730465),(1437,12544222866021097381913),(1438,68010047053911997807755400),(1439,1490998),(1440,1148522920890466438),(1441,1387141124380196884),(1443,2810137),(1445,7047484995257253568648),(1446,208915598639155),(1447,68009493651589786521206920),(1448,563017030140862484),(1449,309519165554800374005033672729),(1450,1076461477756739720),(1451,1148550410090700969),(1452,210015244501043),(1453,1414200105942532138),(1454,1878047778421514265),(1455,188022797279254),(1456,208915733127276),(1457,210015244730447),(1458,169328750534692),(1460,4612149939770501816361),(1462,21476155457),(1463,1139548159443738805),(1464,1139531116543770772),(1465,1008892082800304153),(1466,9076626847213796245656),(1467,16711606324),(1468,1387155418031357977),(1470,37783433354953237272592409),(1471,170427993702407),(1472,25569009712),(1473,563012080190840877),(1474,1396172513025081385),(1476,544953148775776276),(1477,139102986395805),(1478,2080894),(1479,1720444884831445023),(1480,1878051627853226004),(1481,16980598910),(1482,12544168821175362166809),(1483,1148554809278111897),(1485,84628386370172851560062996),(1486,136905708282057),(1487,1967574486820059665611604044750868),(1488,22952001543),(1489,186922681573396),(1490,136905708085401),(1491,12544222866020493402132),(1492,12544222866020493598749),(1493,1531276106215890964),(1494,27917819952),(1495,1121531560635859097),(1496,175926222757913),(1497,12987016787981905764384),(1499,16846364856),(1501,1441205211434917905),(1504,7859159753297432559769),(1506,869292046472691846),(1507,170427993702425),(1508,10330604558978157584404),(1509,37783433354950489835978772),(1510,2398315445104255696916),(1512,1387138925356982292),(1513,20737171488),(1514,169328482099236),(1516,136904298799288),(1517,176475307655193),(1518,2398342472200047820825),(1519,140204444491989),(1520,1441187618107891729),(1522,116011094679700),(1524,1396146124611698710),(1525,136903694753961),(1526,154484940881940),(1527,1955580069388444925960),(1530,102816485318804),(1531,16711688375),(1533,292764215704551449),(1535,869298094323605652),(1536,4686035998008269864989),(1537,1711436584387567645),(1538,544988886930464797),(1539,121506505031821),(1540,136904701575352),(1541,563000536660877337),(1542,3394583760614417907732),(1543,153933305774087),(1544,9334921800491069710505),(1545,16711614647),(1546,1121499673456353428),(1547,1139548160853246157),(1548,140203907670214),(1549,1261038133911388168),(1551,210015244755038),(1552,7416419876731041923217),(1553,139104127131760),(1554,563016480049242132),(1555,1441187617638129681),(1556,66526023950356),(1557,68727665008732),(1558,69827377963100),(1559,229254349103124),(1560,175926222905385),(1561,188022193176598),(1562,68727597793372),(1563,68727597662253),(1564,1878069770264944708),(1565,1697925785170124868),(1567,3136239258945552908313),(1568,6862571637125964627993),(1569,75262753561000464883122310),(1570,169328482099245),(1571,1148522920622030982),(1572,175926222774297),(1573,118761216090247),(1574,109962438172793),(1575,186922681524244),(1577,10883876259756947587076),(1578,1387138925357015081),(1581,188031454863442),(1582,210022760964218),(1584,66526628192276),(1585,7971828805501675551770195547144212),(1586,544997681681211424),(1587,186923151433748),(1589,175929444278313),(1591,1396172513025105961),(1594,175928370536473),(1595,544965795038699540),(1596,238050777505817),(1597,66526963572761),(1603,175928370536477),(1605,1139534413400612990),(1606,8892344075504718520480),(1608,66524815925289),(1611,66498742336053757865033852),(1612,3791507817615253956627998588333557120564887568),(1613,170436516528135),(1614,186923151433795),(1617,229256563884091),(1618,8782476496976976179004525519249414),(1619,7969930299079226622021),(1620,386269332112014665571836854288),(1624,77078208348275562740187270),(1626,563017031751573589),(1629,572025880273756245),(1630,17114734823),(1633,572010482949873689),(1634,140204444491977),(1636,84627943648315082530856985),(1638,8892199939423304261792),(1639,1531274456545304595),(1640,4612235516959112183844),(1641,1720444884832075873),(1642,7121294495048188510236),(1644,1582191373794258791636246970105860),(1645,9076622342513851834518),(1647,1387141124380139545),(1648,1135009372893569078),(1649,136903694753975),(1650,423385097908404249),(1651,1387137825643855877),(1652,76473782453572829649191112),(1653,972894631594885268),(1654,1139548159779446972),(1655,10330613560679719968788),(1656,1148557009912217778),(1657,3468357198620704030740),(1658,1121531562246709432),(1659,1391679361644118066),(1661,37782068178780597851987990),(1662,382836208453230614),(1663,1080995318115123391),(1664,2810165),(1665,3579051186508106375193),(1666,423388948212531220),(1668,7121289990348245041297),(1669,94569274712101),(1670,1441205211434975257),(1672,136905708183753),(1673,136904701550793),(1674,139102919499964),(1678,136905707937961),(1679,5172633493308537641615927313563680),(1680,136905707823257),(1681,436895896790540313),(1685,1540401503171698713),(1689,188022797279302),(1691,572025879401078816),(1693,10256632915856673923093),(1694,210565000568940),(1695,292751569643028488),(1698,119997251088368065889599494),(1700,1121531561441304760),(1701,136904701305001),(1702,419240837358325359305714266051415610802180),(1704,119997251088368065554096134),(1706,2398315440155648008200),(1708,140204444418232),(1709,66526963572765),(1712,980563363679120083354257047618),(1713,4612231007312170688537),(1714,869295894763479206),(1716,56628540252201),(1717,973114565064546966433114931204),(1718,8302007727799416561821),(1719,118780098020886115820675078),(1720,136904701427878),(1721,12618036863913096044569),(1728,106390084249006641368277017),(1729,1148554808674230453),(1730,69827377766485),(1732,208915598762029),(1733,1085498367919104169),(1734,170432557146137),(1735,1148555360108077215),(1736,869290396399935622),(1737,1108018015256764582),(1738,1085473625216458918),(1739,119988322805680797674160132),(1742,10883930309550351187974),(1743,208915598770227),(1744,1711537191580508205),(1745,619044377214654560521313239220),(1746,954846687443263509),(1748,1531292598487195668),(1749,10330505473189352775685),(1751,102262701989908),(1752,9372031483412445790382),(1753,103915996815404),(1755,1878069769794969629),(1756,9408965512754818982063),(1757,990910679573217414),(1760,1139515171880214682),(1764,16711614590),(1768,9408681751338913300631),(1769,1107986675685277831),(1770,126456656478375),(1773,119697676230361337695944770),(1774,12148170810),(1775,136904298897534),(1776,9076640358562769789097),(1777,9076667381809868628134),(1778,563003285439946777),(1779,16712130686),(1781,208915598770259),(1782,84631744164045148257460246),(1783,1139548160450330797),(1785,65288783480748355504734344),(1787,2176963516271096414228),(1789,4501446951832281038873),(1790,99516339626008),(1791,99516339626068),(1792,139104126631980),(1793,15973802119),(1794,17114816570),(1796,16711876807),(1797,12148170806),(1798,16711876734),(1799,8744815141316914987162),(1801,436895896656298013),(1804,119988322805682997972582406),(1805,572024229395660832),(1808,208915598680141),(1809,117110539198621),(1811,77077913200374232416256134),(1813,8117526766917590098068),(1815,12544200348022960726041),(1816,154484940767252),(1817,29319144589002841736323097),(1818,846779546632364180),(1819,1878069770264682516),(1820,139104999809212),(1821,136904701288617),(1823,136903761911961),(1826,16108011688),(1828,170427993727001),(1829,210015244755041),(1830,8855446054062535483441),(1831,8855247895676850700337),(1832,135255903756454),(1837,1391629878721429524),(1839,227052842434582),(1841,72543814273084859612110960),(1843,37782916796572980434305056),(1845,139102516633757),(1846,1121502422705283250),(1847,8117414157133011845148),(1849,2398342472200047796249),(1850,846777347407757481),(1854,1396172513025007638),(1855,21476286529),(1856,1582191373190164848235603831078916),(1858,96722035251743392795787329),(1859,117108257234972),(1860,14124629646585805067005501169647878150),(1861,1711436586065584219),(1862,3579091724402445123609),(1863,1139532212229275676),(1864,1139540462862295213),(1867,1711436586065731629),(1868,421963096293697819982762478461981328277508),(1869,1711436585461456925),(1872,46732935602201),(1874,1441214009675620369),(1877,1121523315103834265),(1878,12544168821175697711129),(1879,9076640358562769715350),(1880,139103053717532),(1881,9187586551327168585897),(1884,170159296342070071981092742889091895443460),(1885,9224480051020600803506),(1886,1121505171081592934),(1887,16845856894),(1888,1148557007495995549),(1889,22064851788041319155441684),(1891,15436677288),(1893,11806425167262682292249),(1898,138551888248956),(1899,9408924976504311513222),(1901,9408965510005368823991),(1902,208922041360443),(1903,128657491853509),(1904,1387210943368503321),(1905,12618527819496411611158),(1906,140200551833658),(1907,57430765657765662059315344),(1908,121510330073116),(1910,16107765881),(1917,1121531560635736217),(1918,175929444278319),(1919,869290396399902854),(1920,563003285439946781),(1921,101553901382216658555822096),(1924,572025877857476637),(1934,139104396091436),(1935,86321931657300),(1936,16643842121),(1941,544988885588189201),(1943,169328347783188),(1944,12544925518279790469140),(1949,4685896368824883904544),(1950,13422698599)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2296096 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x32c0e587ef0f91 0x43408e41cb91f2 0x2a641a18208821b 0x53c4ff81cb02ea) (w 0x46c00c801106c2 0x228208dca4b0033 0x149c543809501f6 0x476008800d01b2)) (q (w 0x47456f853103e1 0x25445088f70196 0x4402b86670236 0x46e07d8ab480af) (w 0x46c45281eb114d 0x11dc6dd411b88a2 0x292c293811a823b 0x4406c800d0032))) (q (q (w 0xb4c27287828237 0x174c4f3893913fa 0x34dc3ab87590bc2 0x53e0658169071e) (w 0x23f40a78d6d1109 0x12ac00c80fb128e 0x4406c800d0a4e 0x16b44cc40fb8af2)) (q (w 0x3429380fb029f 0x15c506801101b2 0x46c2bc80191496 0x46e1db8dba81f7) (w 0x14c40baca5d09ba 0x23e440781cb82ee 0x2d820f8c6670022 0x1d5c3f982e30342)))) (q (q (q (w 0x1d1c4f3874913fa 0x20b449f89871cfa 0x440f880cb13f6 0x26320d0c011144e) (w 0x68600881a1063e 0x6820f8ce2310e1 0x15c25580fb1512 0x3402b8d13001a)) (q (w 0x202c0e588de80af 0x3433384ab0022 0x28cc36740fb84ce 0x307c79d87f70ec2) (w 0x10342f084f90986 0x25ac12b8b6105c6 0x70451c882d127e 0x25407d8011136e))) (q (q (w 0x1c44c80a500ae 0x12441e28ede80af 0x33b4321867d0cfe 0x2302052c4b10a1a) (w 0x97c3408a87158e 0x330c7468a9904d2 0x292c04a88f70a62 0x83c00c8adf04ce)) (q (w 0x256008805708b2 0x1a7443089fb167d 0x640068d110c7a 0x292c008809500ae) (w 0xafc04a40578032 0x36402b85ff001a 0x25425583890022 0x292c1334057801a))))) (q (q (q (q (w 0xbdc6a480190c42 0x25600680570c9e 0x3ee18189a31361 0x3ea082c5310209) (w 0x3425580570032 0x72e0f580068343 0x250c47d873111c1 0x6840e5896d1326)) (q (w 0x4404a85450802 0x2e7451b8a348397 0x23d440688ef147a 0x44480880f119e) (w 0x6842a2800d0956 0x251c4b7873083d7 0x2b6a104c99911c6 0x18642fb824d1176))) (q (q (w 0xf14317862d0b8e 0xfb431f802103f6 0x2f645ce8aa3123e 0x72c0f5820908ba) (w 0x15c00c80110d46 0x151400684ab07a6 0x72e04a84010342 0x5dc298866702e9)) (q (w 0x5d647c8901101e 0x7ae4c6835f11bd 0x7ee4db884f11cd 0x72c0d081eb02ea) (w 0x100425580950022 0x3ec02b41a1801a 0x3400c84010956 0x64052894081f7)))) (q (q (q (w 0x218434e41cb801a 0x10040e581a08413 0x83e04a8b3e8397 0x72c107884f13fd) (w 0x68405280950022 0x3ec00680190802 0x21c44078a2281f7 0x203447a8011147a)) (q (w 0x26c404a88cf11de 0x193400684010956 0x24040ba805701f6 0x100425580950022) (w 0x27740f54175801a 0x12ac4d8817503f6 0x25407d864d0802 0x15e008800d00ae))) (q (q (w 0x250404ac0cb0209 0x640528011041e 0x2534006840100ae 0x1fac51987a0801b) (w 0x5cc12c88950d92 0x461c7838d02c2 0xb3c0ea81d310a9 0x1f8c5794019859a)) (q (w 0x296180812880af 0xe24000800310b9 0x30a424240fb8d46 0x5d629d800c820b) (w 0x5ea0d0c5b10019 0x1c45c7826d0a3e 0x1a9c1c6838f047a 0x343a1866700ae)))))) (q (q (q (q (q (w 0x29343b081a1000e 0x151432c87cf0fb2 0x5d60ba800d01f6 0x21e20bdc5af0019) (w 0x2c84259845d0a02 0x9540ac817b126a 0x1f643b0838d071e 0x3407d865908ce)) (q (w 0x21aa07dcae702ea 0x229c0bac88d01e2 0x21bc07888ae82f7 0x3ee07d882a8343) (w 0x1b0a0e5c57316c1 0x70c15b415f82be 0x7ee0af81eb8156 0x83e14a8cf7140d))) (q (q (w 0x85a0d0c1a111c5 0xf404242178d12 0x216337800c807b 0x95e001847b1571) (w 0x6840bd80a31e5d 0xc3a1821d010a 0x3432c87d91466 0x6e45bc417b84ae)) (q (w 0x99e47188c7114e 0x1b2215fc7a71639 0x22bc40288b709be 0xe341c7825f02c2) (w 0x29346138c31089a 0x1f6451987610f9e 0x5ec12b800d0cb2 0x5d40e28b78863f)))) (q (q (q (w 0x214133831f111e 0xc3a1825702f6 0x3432c87d91466 0x5643738c9682eb) (w 0x1a3406c8bb1071e 0x1d84001847b02ea 0x5d600686590fb2 0x54e0a987950d51)) (q (w 0x5ee0018085057d 0x36c302877111f9 0x1a9c11e81530122 0x245c442867306aa) (w 0x273c4f38947106a 0x2934226868d0fa2 0x95e03886590f9e 0x1df2133c0f11639))) (q (q (w 0x99c45988050ce6 0x313c0a94267889a 0x8345ad431f889a 0xd5430242a18542) (w 0xa8443988eb06bf 0x2840488d6f089e 0xfe41fe84fa86c3 0x1d8c18f80db06c2)) (q (w 0x273c38a89e7008a 0x964226868d0fa2 0x5842a2825704ce 0x29340f4838f00e2) (w 0xe343a180030f9e 0x1d840bd8175010a 0x95e00686590fb2 0x1ff4406809106bd))))) (q (q (q (q (w 0x21412b84fd181e 0x1f6436b87cf13ce 0x5d60ba800d0cb2 0x3c45bc81c51165) (w 0x3c648b887311a2 0x8f40a982a11d11 0x202446a81a100e2 0x11341c6838f0d4e)) (q (w 0x3c433983671892 0x1a340bd8175010a 0x1c5400185450e86 0x28cc3b087cf149a) (w 0x19643e889cf0fb2 0x3c60038085801a 0x54e5b1866712e9 0x1cda0bac47f16f1))) (q (q (w 0x2bcc399826d1032 0x13c411e85bd0b62 0x30b45b086a709c6 0x1f444fe87430cce) (w 0x1f3c526808502a6 0xe3c0b0838d00e2 0x3432c87d90ec2 0x19ac039408581e2)) (q (w 0x3c627885dc80e7 0x1a5a0a9c637090d 0x2734577417b8bca 0x8662e582188343) (w 0x5ea12bcde7143d 0xcec58e417b89e2 0x9b623c88b884cf 0x21ea150c4d71501)))) (q (q (q (w 0xb5c699431f95d6 0xd7e1528a1e85af 0x2f8201ec2770079 0x17440788a79117e) (w 0x14fc76b436180e6 0x34ca1cac6b30d62 0x252c3c843c9886e 0x2145c643d78546)) (q (w 0xff6548889087f3 0x10063f0878b0731 0x28c0c880cb1cb5 0x1d6c3f383608833) (w 0x5cc135844686c3 0x9ae60584f10146 0x1e143de8175157d 0x28c3f587e71466))) (q (q (w 0x10ce6f2894082eb 0x111e4728de51315 0x11364678de511f1 0x11462db8cc511b1) (w 0x3b9a22cc0731395 0x35602f82f701aa 0x172c136c26d0fc9 0x11243c6817c88cf)) (q (w 0x19245a38c0e88ef 0xf2621c83c888f3 0x11b455f856f041d 0x1a443a087870146) (w 0x2a641b389c50fce 0x7da107c6650d0e 0x18e434884850b9a 0x273c4fe87bd0c6a))))))) (q (q (q (q (q (q (w 0x302c26e80a3137a 0x11fe05189be83ef 0x322a243c3cd12c5 0x332447944d986aa) (w 0x172c126861689bf 0x1a6c2e38eba89e7 0x1a7423484fb9c72 0x35430b44698d62)) (q (w 0x79417240d59a96 0x147457b41e58ca6 0xa4c23f451f8bda 0xe5623183948a5f) (w 0x118e4df8293167d 0x6760ce807907ed 0x144628885f315ed 0x11a41a0873504d9))) (q (q (w 0x47a136c85f054e 0x303229ac169013a 0x1cc44a453b852a 0x1cc45f454982f6) (w 0x144c2ae456f81e2 0x1576357860b1d76 0x35bc3d1813108a5 0x58411d80450d9a)) (q (w 0xb4c1c7838d053a 0x1fac4f38761178e 0x4c606580850fc2 0x280c1c7863517b5) (w 0x1d8419645b782ee 0x4c62db87eb0262 0x10dc229823b103d 0x32c2f8839905a6)))) (q (q (q (w 0xcb63c5864913ce 0x5840b98177167e 0x27f41c7838d00e6 0x1f3c3ec87d10ec2) (w 0x16f6042894d0cb2 0x114c3cd8d6f18c5 0x13340a185c5035e 0x13362de8006835f)) (q (w 0xa8c6e982e91005 0xa8c73a88988b7b 0x1336266894d0b62 0x15762ae850313e9) (w 0x25022e5ca050d21 0x152445945dd98f6 0x30ca2a4c907121a 0x225464c83ad01b6))) (q (q (w 0x1cc3248d8904b2 0x2b2c1e4817302c2 0x1524336869309e2 0x19241c7838d02c2) (w 0x1d8436b89cf13fa 0x1f3c3ec87d10f16 0xd4419d894d0cb2 0x36e2668007163a)) (q (w 0x279c4fe8d9f178d 0x177c1c687570eb2 0x379c1f944cd84ca 0x19240d743f3810a) (w 0x273c3b6831b063a 0x1d2c21c83b10ea2 0xb3c6728dfb0e8e 0x6be23680cb0536))))) (q (q (q (q (w 0x2142a4cde713d9 0xfce1f980da8bfb 0x2a640d7c66d035d 0x181666288cc8bff) (w 0x182e14f829d1395 0xa9419d81a10eb1 0x2d4c1348a99071a 0x33620d0c8fd11f2)) (q (w 0x169c3c8461d8142 0x2d040c0855c8c43 0x60635786b30c22 0x1d2c3b683990a56) (w 0x1884411895d1cfa 0x17fc0658687054a 0x306459f8545010a 0x379c06c87a90a4e))) (q (q (w 0x31ac55a455d810a 0x39f44f387570bff 0x187231bc0cb0f22 0xf241d680df053e) (w 0x17c437f8bc705a6 0x1d5c3ad89e70f16 0x34fc0b081730bfe 0x187601a85ff8196)) (q (w 0x279c2f889150869 0x17fc3ab802b0062 0x24cc4ab882118d6 0x15ec2bc861d12be) (w 0x114a018c55d0c6e 0xf340be84a1028a 0x11b447d8cc511e6 0x1744363879f0a8a)))) (q (q (q (w 0x3c403988f511de 0x1d643c589fd0c0a 0xc447e8c6b0eae 0x7a404280db0aba) (w 0x133c09b403187e6 0x15045a0807f00ee 0xf9435786b10c5a 0x183460c8d8f0976)) (q (w 0x1a1c19d835d14de 0x16dc0d7882f1532 0x2146f3847b01b2 0x734781858480ef) (w 0x18345a088fb00d2 0x1dec35786b30bf2 0x153c4e586bd0a56 0x1a5c050841d1b02))) (q (q (w 0x2bbc61c87ab199e 0x1d7c3da89cf13fa 0x19ac67087570eb2 0xe3c33286310cd2) (w 0x23e40bb84e91406 0x23bc40688f5101e 0x2146f3861b00ee 0x2a64343835e80d3)) (q (w 0x379c2db81af105e 0xc403481a1010a 0xc7a018c3f301b6 0x3643d485271832) (w 0x1b0c02282de80d3 0xa740e787730eee 0x17440788073053e 0x27f437f8bc705a6)))))) (q (q (q (q (q (w 0x1d5c3ac875b13ce 0x2204034888518d6 0x21f443880cb0b6e 0x36c01888770ffa) (w 0xc606d89df07e6 0x149c60c876912c5 0x11645580d90f52 0x62018c031000d)) (q (w 0x238200cc033005a 0x14bc4c540698dd6 0xcb203bc8df089a 0xe343e78545010a) (w 0x5843e889fd00e6 0x1f643b0838f02e6 0x2864a68b3f0cb2 0x2842238c7b00ed))) (q (q (w 0x23646b988e080ef 0x26f43ab878b0322 0x106446b40a18eb2 0x4de343818081b7) (w 0x1b5c5ae83e101c5 0x14ac69987930f1a 0xd9c1488a99026e 0x28c0428de70f7a)) (q (w 0xf8455f4181879a 0x1d04380878701c6 0x203c0c041a18146 0x21c447988fb0342) (w 0xf8a06dc0db119e 0x1224278843d0afa 0x68675088d68303 0x34cc3c689cf1745)))) (q (q (q (w 0xa4454c81370a56 0x2146f387bd06ce 0x1c1a09bc0a3101e 0x1e6c3ef87770cd2) (w 0x3141df856b0f3a 0x2afc20d8bab08a6 0x1e2c3c3817d1866 0xf3409b87390e82)) (q (w 0x23cc47d80a308da 0x23bc40688f510e2 0x36c0b081a1119e 0x60206dc0850a8a) (w 0x7540b98903077e 0x643e38bef03a6 0x1d044f387190f0e 0x64406380c30e72))) (q (q (w 0x20b4051829319fa 0x237c4c3893f12d6 0x36c22685b712b6 0x27f42b740198c36) (w 0xe3c1c6878d02c2 0x236447088e31ae6 0x28446d880911aa 0x36e77e83608143)) (q (w 0x1e72050cea10141 0xe3422988bf02ea 0x1bf45e484e309e2 0x112423b8c0b0eb2) (w 0x23cc47d88fd0146 0x233c477880d11ea 0x28604285450142 0x31c4e2875901b5))))) (q (q (q (q (w 0x20b467e81910892 0x256c46f893f12d6 0x284731844d0b6e 0x6623d80d90032) (w 0x16dc09bcea111bd 0x6600c8cc5089a 0x17c20c0c7a91831 0xe3c69f875707ba)) (q (w 0x19ac09841a18196 0x15bc3d1840108a6 0x21477e838d0d9a 0x7363cf84528263) (w 0x174407880730d8e 0x1d643c589fd0732 0x6840b981310eae 0x1cc3054131810a))) (q (q (w 0x27f45e385d101e2 0x1d5c3ac802d13ce 0x4c40b0838f1a7e 0x235446c88e30196) (w 0x3a842a288db1012 0x15bc0ba86c881e3 0xe3c1c6816104ba 0x23f4224826b0eb2)) (q (w 0x23bc40688f511e6 0x3c60c080f1119e 0x72429480db1cc5 0x27144f3875b0f8e) (w 0x33f40c880c70e72 0x237c49f896b105a 0x11ec06c844d0b6e 0x3c206dc0851bce)))) (q (q (q (w 0x1dc00c80db198a 0x5d430140198062 0x4142ba869080ef 0x28cc4e789fd16f2) (w 0x196431a87d90fa2 0x235c051894d08fe 0x2e742d388d881b7 0x1612098c88f11c2)) (q (w 0xf3411e823b0ac6 0x28c23c88a50e66 0xefc1c841a18f6e 0x1a443c385bf172a) (w 0x5d43348e190e82 0x180c53c80c51a8a 0x68401a825b01be 0x28c23c846d0022))) (q (q (w 0xe3460584f109c6 0x1bf41c7817302c2 0x250c2d388968023 0x444e78eac8343) (w 0x169c44e401188da 0x460d0801112da 0x276c2e6820f0729 0x15a4519863b0d22)) (q (w 0x29e46a281750cd2 0x257444d825b0c06 0x44411893312ae 0xe340b0817304aa) (w 0x11b430d8653071e 0x13c427180a308f2 0x316c0f241759816 0x1a1c1bc81a18d66)))))))) (q (q (q (q (q (q (q (w 0x1ef41b382911532 0x1d5c3ac878b137a 0x2e74098846d02ea 0x1ea460c87d30ca6) (w 0x1a1c0f2413181b6 0x1ef41b382911532 0x74e60c879082eb 0x7963de89db02e9)) (q (w 0x238c3e98451111d 0x1de03b88be841f 0x25b4418898f04ba 0x347211ec1611286) (w 0x1fd4008426b8ca6 0x302c27184f1047a 0xe3c10787d307aa 0x31ac44d4011871a))) (q (q (w 0x1f4c0088cc512be 0xc400c80db0262 0x5d41268dd08023 0x119c29f80d50c2e) (w 0x1a1c1bc86b10d66 0x1d644de83671532 0x194c23d80d90022 0x6406d8131041e)) (q (w 0x225c03b40118062 0x2ad4635825d113a 0x302c27184f108f2 0x5841c68d4b0146) (w 0x36c098820f071e 0x1f2c02881f680ef 0x116c4de8b791a16 0x14fc75d86150f82)))) (q (q (q (w 0x1a1411685870d62 0x2a6434383790d66 0x26f43de83670522 0x446a580770eb2) (w 0x21406d8131041e 0x4600c86530062 0xde46c0852b0d65 0x19b43af8a990f56)) (q (w 0x5dc501838f0cca 0x682028c65311be 0xde43298687054e 0x1da06aca9900ef) (w 0x14203bca990f16 0xc400c80110866 0x30fc03b87568023 0x1a00cc46d071e))) (q (q (w 0x136458e40118022 0x1e42018c0850022 0x2a4444c859b197a 0x55c3574077929a) (w 0x308c2fa85c710be 0x4c62d6889881b7 0x25346f385fd01b6 0x13434d8e390a12)) (q (w 0x2145c9807706aa 0xc42ee80310022 0x26fa018c8d7163a 0xa5447540778526) (w 0xf0401840db8526 0x1d6c63a894082af 0x165c0e94175938a 0x4e20fbc3b50343))))) (q (q (q (q (w 0x1e6209cc6750cee 0xc6c18e85c5098e 0x1b8c1e481390e0e 0x1e1c2368c670836) (w 0x1ce43a087150f16 0x1e9c54c8367052a 0x44346847b01b2 0x2c742a280310146)) (q (w 0x194c1bc826c8273 0x256c2d988a2841f 0xde41538468845b 0xd9a11ec6530686) (w 0x2e4c11e8a9902ea 0x55c01880850022 0xe3a008cb1d0272 0x32c67d403187be))) (q (q (w 0x2784664413988da 0x19bc00841578716 0x17b40fa4175929a 0x273c19e8f3083eb) (w 0x105c14d86fd1532 0x1d6211ec0cb128a 0x13d41c780310776 0x93609c83fc8063)) (q (w 0x1e2406586d709bd 0x9342368c6719f6 0x2e74548804509ea 0x1160428de7013a) (w 0xc2126c0311155 0x9b60088169013a 0x3314134815712c5 0x17f4126826d1332)))) (q (q (q (w 0x4404e8169008a 0x34c29a404582ea 0x1c4414b8d051b56 0x14ec60683cd0dae) (w 0x23cc3c480c9018a 0x319c67d88ef119e 0x11b423c813900d2 0x34e04e816909ea)) (q (w 0x4e64808ea111cd 0x3314008818101a6 0x282069c175008a 0x4e40ba8cc501e2) (w 0x2512022c04501a6 0x2cfc050c29b0196 0x11ec06c87af1532 0x3a842fd88d881a7))) (q (q (w 0x14e447940f18196 0x2e7406980f1119e 0x1140ba8de70022 0x15240ba40d3810a) (w 0x33fc34d4139810a 0x14ac19e86130d66 0x32c0508cf31532 0x2e4c6f3809d02d2)) (q (w 0x55a050c46d010a 0x23cc44888fd04d2 0x440b481390142 0x33140ba804501a6) (w 0x27411e404582ea 0x2332050c0851726 0x5d40228e3b0af6 0x23cc2cf88fc808b)))))) (q (q (q (q (q (w 0x34c008806901e2 0x1a60ba8045198a 0x163c37d81c91cbd 0x122078c0cb082e) (w 0x1d84519838b04ba 0x17ec5d180c90f12 0x23d446788f311fa 0x5a407888ef101a)) (q (w 0xf440428de7013a 0x34c0228cc500d2 0x2e8a022c1750022 0x229c024ccc9145a) (w 0x5d2034c09d12be 0x352069c04513be 0x13d4217853b0f1a 0x356236888f1156))) (q (q (w 0x2362078c09d1b51 0x1b5c06a8cc903ca 0x3c406087891466 0x34c008809d19f6) (w 0x2e7402287d308da 0x3b5404281751bce 0x379c5ce80450fa6 0x223a06ac08502ea)) (q (w 0x12604e80490486 0x1244ae859b1135 0x3545c9820f1532 0x4423d87d3173a) (w 0x1140ba80851bce 0x273c07840d581a6 0x33244cc86fd0273 0xc44b14157887e)))) (q (q (q (w 0x2740b4824d02ae 0x79614a8ec282af 0x2aba11eca5906cd 0x236413481c1052a) (w 0x2a6403480491136 0x6040ab8b93041e 0x34c06a8d4b0af6 0x2740b4847b008a)) (q (w 0x1160ba80850022 0x2632024c9d51675 0x23e2034c8f90142 0x274463a40a1826e) (w 0x30bc3ac40d39082 0xc403484eb071e 0x114008809d02d2 0x1bfc67788ce80d3))) (q (q (w 0xe3c3ac875b085e 0x5a403480a109d6 0x1a60228011013a 0x142050c17513be) (w 0x137429d40519bca 0x17bc10786991532 0x237a06ac47b1726 0x1f4c00881690032)) (q (w 0x5d4022806913be 0x5d45bb80688033 0xb7c12d8e80826f 0x22ac4a78e130192) (w 0x105c3c683c90c92 0xe2c37e80e300da 0x274275842f0eb2 0x11b429d406d82d2))))) (q (q (q (q (w 0x1b45c9820f1532 0x2142758051026e 0x277c3e98011013a 0x11ec0ba804500d2) (w 0x363c29d8e0480a3 0x23c44c6827309ea 0x29bc46183e501aa 0x642368bcd1832)) (q (w 0x20bc46f88a3045a 0x2143e989df00a2 0x5d4008809d02d2 0x239a00cc04500d2) (w 0x8f2028c98d01a6 0x3102036c8df1c9a 0x11b402440d382d2 0x2a6403680d31c9e))) (q (q (w 0x1445c987d3041e 0x1a400c80310142 0x2740b4847b008a 0x4604281750022) (w 0x135200cc23b0719 0xde41bf83810f8a 0x4600883f88063 0x1052022c0cb14f9)) (q (w 0x365a024c5130a06 0x27a43e44051838e 0x388c4728069871e 0x23fc00880cb1302) (w 0x2165ab855280db 0x28646e8bdf11bd 0x377c069c0111055 0x32c03440d58d46)))) (q (q (q (w 0x4de00880a101c7 0x55e47b8ddf11f1 0x5d64608ddf1185 0x44548813702ad) (w 0x388c18741378d46 0x4dc45088a319ea 0x379c008838901b2 0x1c8a036c6a300da)) (q (w 0x377c45141378676 0x8b614d8bfa841f 0x379c67a423d91fe 0x8b444842438d46) (w 0x1b454c823d1522 0x23dc07188dc845b 0x23e2126cbdf0022 0x8b412688df01c6))) (q (q (w 0x1b60368a99047a 0x114a116cddf1305 0x964301423d8992 0x1d5c0af824d871a) (w 0x2f540e18d4c84b7 0x27c4de825a84db 0x204c3a389e70126 0x9b212dc0cb1c92)) (q (w 0x237a139cbd5036a 0x24fc4b5882d04b6 0x1e7411e40d581aa 0x1db40af8ee30942) (w 0x1d2c049809f137a 0x39241e688130e8e 0x6044ac897d0196 0x24ec41486a3198a))))))) (q (q (q (q (q (q (w 0x3520c0c97f0022 0x230a06ac011026e 0x4406a88c117be 0x35600886a302ae) (w 0x4446e8b830301 0x8b43518a911bbe 0x440ba86a30022 0x82c18d41818d46)) (q (w 0x1d1c4de875104e6 0x19b454888df1c92 0x24fc4b5882d1186 0x55c14d8181131a) (w 0x1a8c00880d51532 0x228a06ac17302c2 0x379c06a88a114e2 0x1a8c008806d129a))) (q (q (w 0x272c2768a6280db 0x1b2c6b0866b1492 0x6d40e180930d86 0x27f45ea89d71b12) (w 0x5dc6868759137a 0x6063ff8a9881ab 0x60209bc8a1026e 0x1d5c4f381371c46)) (q (w 0x4de0088177071e 0x6d4131825904d9 0x1f245ea80d5018e 0x444b3893b11ba) (w 0x279c27e8759137a 0x3560bb838f0eae 0x392446c808111c1 0x379c68883d11832)))) (q (q (q (w 0xe3c3ab89e70d46 0x1334471408182ee 0x1d5c4f380811c92 0x20606a8177071e) (w 0x1b44a68137000e 0x24c0af406d9596 0x4de3b980d58562 0x13b427086350cd2)) (q (w 0x298c5be800b137a 0x13b409b400b8eb2 0x362434886970c6a 0x1b459f41378cd6) (w 0x13428d882a80db 0x6062e68622809b 0x32c5e383cd1585 0x33a446c88e108d6))) (q (q (w 0x19ec2538cc514de 0x8b61e38b708417 0x147c2f380911b46 0x1c0447180dd1a22) (w 0x2f1c5ee874b04ca 0x82c46f81770196 0xa6c34c86a31bce 0x19ec026851b1cd6)) (q (w 0x26f4622420b8022 0x392211ece490e8e 0x8f4105425b93ce 0x25340698e6b1532) (w 0x93c2c8420b80da 0x2be43068d8f0706 0x23cc1e8859911f6 0x55c76588fd1a22))))) (q (q (q (q (w 0x7145b289c50eb6 0x23dc4678e6b1532 0x1a8c6f383890416 0x1b433d894d009a) (w 0x5dc071420b8022 0x23043518ddf1186 0x82c45888af0022 0x1b433d894d009a)) (q (w 0xf6c01b404d8022 0x1eac25180e10a9a 0x1fac3f4878b0dae 0x4dc34840378fc2) (w 0x1aec29986db006e 0x24c0da86e91a9a 0xde15882af013e 0x1b60bb86350b95))) (q (q (w 0x9640368bd3006d 0x343201bc17704c6 0x2e0bb80370016 0x18d43b984e114b9) (w 0x2f4c0bb82af1aa2 0x98c12c82250a5a 0xde2f285d502ee 0x1d62036c7df01a9)) (q (w 0xde41c78a991946 0x25343e9889881ab 0x377c440404d809a 0x26c022413790fe) (w 0x2840b781368417 0x1a8c6f3801113da 0x89600886a302ae 0x21c454880e310dd)))) (q (q (q (w 0x202127c177009a 0xdc68640819522 0x26c71b87590016 0x203447a83fd119e) (w 0x93c277808111de 0x2e026894d044a 0x22c4548816f115d 0x2534112824f0016)) (q (w 0x82c473400b809a 0x2c48088891522 0x2534026822502ee 0xde35181368017) (w 0x21c4548823d10dd 0x82c46e408190da 0x440b780a0826f 0xa4c5f68cee8143))) (q (q (w 0x28446b816f8136 0x884260810c8143 0x6c43578541041a 0x23ec0ec860d1b1e) (w 0x159c38287210b32 0x1ba43728059052e 0x314064838b04b2 0x1c0436a875b01ba)) (q (w 0x1d044e2802d0066 0x71415b8d550e72 0x34442a2809b11e6 0x23d447e8157119e) (w 0x28447b88ef101a 0x1a8c6f3867b0022 0x5d2016ca9102d2 0xb445788b102de)))))) (q (q (q (q (q (w 0x13400880811522 0xb6005894d0d46 0x3562019cbdd1531 0x16633d83030642) (w 0xcc02c806910dd 0xdc13281770196 0x4443f886d10e2 0xb4005894d009a)) (q (w 0x1662d58958806f 0x4447b8a91026d 0x82c46f406982d2 0x1a62040c169094e) (w 0x347c26e85f90302 0x23643d5844b1766 0x204765816f0ebe 0x19ec1328b0b0956))) (q (q (w 0x2060b486a31bce 0x5a4040820b115d 0xdc0348a91167e 0x2e005894d005a) (w 0x38342538c871145 0x22941e685f10eae 0x344444d83d11832 0x224400888a1114e)) (q (w 0xb635188a91bce 0x27f434b84ef041d 0xb42ef89710eb2 0x1a8c45480111142) (w 0x134005886b111a 0xf4460c8ec6805b 0x4445088a71a22 0xde45486a31bce)))) (q (q (q (w 0xdf42a084fb0d5d 0x33b434e84690a0a 0x1a8c6f3833d054a 0x82c44740698cf6) (w 0xdc132803300d2 0x22340b4802d1156 0x2284454889110d6 0x2e02680110016)) (q (w 0xb65788a09140d 0x22644a6826b0015 0x129428780848017 0x131c2dd403388ba) (w 0x3d400540378352 0x5dc5fd400b929a 0x2a4446788df0536 0x34c0058a9917be))) (q (q (w 0x2e4a6826b129a 0x2502026cb0b1299 0x38c59f4069894e 0x2534026806902ee) (w 0x112005c00b01a6 0x9ac005404d96e6 0x127a005c899129a 0x21f40658323039a)) (q (w 0x11cc745849e8103 0x21665480cb0cd6 0x202050c9e50015 0x2141fd85e51bd6) (w 0xe32040c7fd1b12 0x114c24f408584b2 0x127a062c6330cd6 0x1a4452484730986))))) (q (q (q (q (w 0x1b343cf80c50d26 0x243406580c58646 0x21471189071022 0x1f3c3ec878b0ec2) (w 0x15143518b1d0cb2 0x7c447540c98fc6 0x5a40b081730192 0x2852064c00b0142)) (q (w 0x23ea071c66d0536 0x13e460c8995079a 0x362434986910bca 0x1f3c3e8878b13fa) (w 0xcc32c83d111e6 0x203c47788f510e2 0x19b44f2816901c6 0x2c2a280110192))) (q (q (w 0x388c3ff88b28067 0x1d841c7816910da 0x19643e787d913ce 0x2c01980c99162) (w 0x3d626689168067 0x27f40428e230101 0x1f643e8878b0ec2 0x38c07a86590f9e)) (q (w 0x5840b485450d46 0x3384348408182e6 0x19643e88e2313fa 0x20447e88710bbe) (w 0xcc06489e502d2 0x1282019c00b01a6 0x128a040c3ad075e 0x31606284370872)))) (q (q (q (w 0x314404829316fd 0x1d844fe8081010a 0x1f643e889e70f16 0x5cc06586590f9e) (w 0x151435189e502c2 0x1b40e18d50818b 0x28cc4f2824d00db 0x233c32c87d90ec2)) (q (w 0x314477880d11ea 0x196412d87ce818b 0x31445888af0193 0x75a019c00b0066) (w 0x156c38e84a5090e 0x96414e852b0c06 0x17c45e382d31352 0x5a4444850f071a))) (q (q (w 0x1e2c3b089e502b2 0x19643e787d913ce 0x2c065883d12ea 0xcc48088cb01a6) (w 0x38c71189128067 0x2c050817716e6 0x230c63d800a8143 0xcc06980a1018b)) (q (w 0x25ac03686028143 0x13f41c788df127e 0x28cc3e789e718ea 0x19643ec8761010a) (w 0xcc05080c50016 0x1f22019c007167e 0x34498406d828a 0x2861bc83631342))))))))) (q (q (q (q (q (q (q (q (w 0x31605a84a90201 0x1a4411c82230e65 0x27f418d813b071a 0x1f643e887150ec2) (w 0x2ad2071c66d0f9e 0x1be41da85a91832 0x2dc53a894c81eb 0xbb46e940f581ea)) (q (w 0x436151894d143e 0x92209bc02115a1 0x37cc07e41458046 0x55e328858e81fb) (w 0x5862578d4919d5 0x45e340867f022d 0x5be31f850d0921 0x5ce20484130be9))) (q (q (w 0x5d618d82410d4d 0x344c2801110d1 0x6c604e8cee8303 0xe341c7815d117d) (w 0x50c35441c389ca 0x2fdc4664143863a 0x766153828a839b 0xaba0f8c5310945)) (q (w 0x72e39c87e10396 0xe345b0861f14e5 0x1d844fe8c1f0d4e 0x1f3c3ec87d1149a) (w 0x27f42f4420b8cce 0x177c34b420d939e 0x8860b58c00841f 0x35ca111c33b10e9)))) (q (q (q (w 0x11846d842259a02 0x33ba11cc07b00be 0x2934114423d8136 0x18fc75d42298f16) (w 0x92602384930483 0x156429e88430239 0x476252850d08ba 0x47408dc4150235)) (q (w 0x2e4c4e481f50bce 0x267a08ec50d094a 0x7d64cd8ddf0b52 0x136c05c81850225) (w 0x206c0fa853d09fe 0x1a742fa83530682 0x102408e8b931392 0x44e28684a50826))) (q (q (w 0x287a0fac3531595 0x2cfc63286530b7a 0x25341328e7302d2 0x2a645738b1d1242) (w 0xaec6ac81f5156a 0x1a745b7833d057a 0x2e4c05a80b7171a 0x93608e850d094a)) (q (w 0x1ac462380311015 0x142c22f811b0b8e 0x244252812b0ac2 0x55435940318ca6) (w 0xc41ac89d310b2 0x11540ce41558ca6 0x171c08d8b011652 0x129435986b10a7e))))) (q (q (q (q (w 0x10420cec9c90a1a 0x269a127c38300c6 0x14fc08d824f0b0e 0xd64095855b0a16) (w 0x27242528155002a 0x253410e850d0d3a 0x46a00ac4a51ab2 0x4ae28685110bd6)) (q (w 0x5544df82931161 0x356400a88c9115e 0x4ac286869d0122 0x67200ac4a51392) (w 0xc4c329803113a6 0x4ac286869d0cae 0x5600a84a51392 0x544a684a51615))) (q (q (w 0x5449280b8802b 0xfa40b786b0802b 0x117c11980ff1632 0x14fc57080d70ac2) (w 0x12940cc850d0ab6 0xc1c2c38e448063 0x46c2e38031072e 0x272434e81990a16)) (q (w 0x383a018c50d094a 0x35e2e386b10c82 0x39442ca85931065 0x1ab45a08837004a) (w 0x156c22f82a101ae 0x20ea0aac5c70ac2 0x35c5a088370b52 0x3b40cb81151ab2)))) (q (q (q (w 0xfda06bc155030a 0x2c04594845501d6 0xc41ac80d70236 0x1a7409580150166) (w 0x2e3428684a51392 0x2e4c08e8113049a 0xc62cd8790802b 0x164c06bc5950f21)) (q (w 0x1adc55a83b5004a 0xf141248b8d0a1a 0x5424984990c8e 0x12945c9850d023a) (w 0x3ae06582ca802b 0x3442076c9e918dd 0x3a6c0e141138c96 0x4ae04889be823b))) (q (q (w 0x170c0d480890009 0x3c5ad831d0d4e 0xd34563400582ea 0x1fc44fe8ad88113) (w 0x6541b241559c96 0x83a0b7c3a7073e 0x243c035417589de 0x65612d878080d7)) (q (w 0x6760488c771131 0x36240bd80730ee5 0x15c4262870682f7 0xb8c348841f09f2) (w 0x1f3c336829515e2 0xa543de87d113fa 0x11620d4c7d91466 0x24c33841c38dba)))))) (q (q (q (q (q (w 0x8ce2df8706841f 0x9261c7872f0719 0x83c12480511aa1 0x51a124ca330ec2) (w 0x51e25b830d007e 0x8ca126c0b315d1 0x107c3e781c308fa 0xa543e889fd0d26)) (q (w 0x70e3ec8a33140e 0x11ec127c01101f5 0x7cc6ce855684b7 0xc6c09d823b00e2) (w 0x1d4c1c6838f059a 0x7ce14d87610e9a 0x21a135c66d0fb2 0xdb4566426d8eba))) (q (q (w 0xe7a139c3a70742 0x64c1d3427984f2 0x31c0ad80dc8517 0x1d940e78d6a818f) (w 0x3a6200fc3cf003e 0x7c250863908ea 0x31c2dc80df0056 0x47200fc0cb02ce)) (q (w 0x1f444fe87d90ec2 0x23e5dd808e8057 0x52403c83eb0215 0x31c6ea8204818f) (w 0x31e144839f074e 0xd9206fc30702dd 0x42e1d083a7051a 0x63c6c8836504f1)))) (q (q (q (w 0x1a7208ec3350216 0xd920adc681066e 0x59e1d383a10502 0x5ea0e7c0510ee5) (w 0x4c15b415f82be 0x2bc2009c0ab020a 0xd346f7410589d2 0xd8c153832684f3)) (q (w 0x12146c317062a 0x10ba14bc2af0ce6 0x94c30c42a189ea 0xaf63368e96856f) (w 0x2d9434881b30385 0x27f43ec8a330cda 0x1b740af41c38fa2 0xe84143836482bf))) (q (q (w 0xb2e183833702de 0x248216fc6c10829 0x19643ec876118ea 0xb7a189c83b1282) (w 0x1a7434d8e391436 0x13541538313066e 0x18f4030805b00c6 0x20fa16fc80f0c9e)) (q (w 0x193c41d82df0a46 0x216c42189410a62 0x18402d806309aa 0xb7e4078023004a) (w 0xb7c3fd82f10001 0x16c03184d510b6 0x944011802500c2 0x169440142df901e))))) (q (q (q (q (w 0x1e443fd82f50627 0x944327883b0caa 0x2a8c1248836862f 0x5c2d18823094a) (w 0x9c010881d104a 0x18c030801112d2 0x202c32c87d900b6 0x19bc58e42499242)) (q (w 0x926124883a863f 0x1e4412482e90625 0x20ec18b82510caa 0xbbc18942498c9e) (w 0x193c41d82510627 0x203c12486550f22 0x93c415424985be 0x3fc0ac89e485bf))) (q (q (w 0x20ec01080230952 0xc863378ae6862f 0x20ec191c2df062e 0xcb40008320865b) (w 0xcb641d88431242 0x16c0018a6b12d1 0x210c490806300c2 0xcb458e82bf0686)) (q (w 0x180452a40038c7a 0x1aa43538b610a6e 0x1f3c3e88a4d13fa 0x209412d8659185a) (w 0x4642a28667103a 0xafc1918b1c857f 0xafe41d883f0f22 0x20fc15f80ad1281)))) (q (q (q (w 0xd8c16a89210006 0x1954327883b0492 0x18c26a885b1086 0x8c012806100b6) (w 0x29545b04003901e 0x20744128119185a 0x2ce43e889fd0022 0x1a9c30086a90a6e)) (q (w 0x3432c87cf149a 0xb9433383631242 0x9442d8843054e 0xc8400640ad8046) (w 0x2b42c688328493 0x1a9c2fc8249163a 0x2b9c32c87cf149a 0x24840068667004e))) (q (q (w 0x210c15382e506c6 0x2b6011802510b6 0x19643ec816d025d 0xbd42a2880b1006) (w 0x2b406c800119b6 0x207441280170cce 0xd8c490800d1d5e 0x216c42182a705ca)) (q (w 0x89a056c023004a 0x1f640b68b1d031a 0x202c40184a90cb2 0x466d82f505be) (w 0x8440e8825002e 0xd8c490800d1d5e 0x216c42182a705ca 0x25a2097c023004a))))))) (q (q (q (q (q (q (w 0x4bc57380111cd6 0x9417283631242 0x18c03082a70046 0xc7c056883f00b6) (w 0x2484006812f15ce 0x210c15382e506c6 0xc011802510b6 0x18c030805b09aa)) (q (w 0xbd44014003901e 0x2ac0c681c301ee 0x26fc32c8b1d0122 0x209400b80230656) (w 0xa544078021103a 0x120458e40ab8006 0x5640c6813b1862 0x1f6407c87150ec2))) (q (q (w 0x26fc32c80910f9e 0x207441280170046 0x12a433682950042 0x200c17a8316815b) (w 0x2ac4b48657015a 0x203c0118cdb1016 0x18441f8003004a 0x8ca055c05b00c6)) (q (w 0x23c6188a790116 0x207441280171e56 0xa5438a813b137e 0xbd473f81fc811f) (w 0x107c270808f1006 0x27f45b286910d26 0x1f643e887611466 0x2ac4a086590f9e)))) (q (q (q (w 0x202c001866d0042 0x94407802319b6 0x49c503408f907e 0x8c3b08a33071e) (w 0x2c4c4b440ab8042 0x8c6018105163a 0x18c030805b0042 0x2b405587ea815b)) (q (w 0x20ec17c87091282 0x8c66d880b011e 0x20fc001880f004a 0x2b62e08d60811f) (w 0x26f44fe831b0876 0x1d5c3ac80d50e2a 0x202c63a81770016 0x90c14882a31282))) (q (q (w 0x5c0118b7505b6 0x203c012881d104a 0x25a441f80030cda 0x1840478ae70022) (w 0x345c6805b00c6 0x2b434840d58cae 0x26f44fe831b0876 0x31d43ab87590e2a)) (q (w 0x19b440e8825002e 0x3292056c003052a 0x41640e8825002e 0x25a432b800d1bbd) (w 0x16c03180610022 0x202c57380ad105e 0x203c06a82ed0016 0x2e340478ae7107e))))) (q (q (q (q (w 0x6a2056c657001a 0x337c40e88250a8a 0x3563ec8a330006 0x3544a089d91a19) (w 0x840828b651006 0x1f643b08a33004a 0xc41d8ae70cb2 0xe1407a89b481ab)) (q (w 0x3544058e0b05ca 0x20ec32c87d90ec2 0x2b9c0088969015a 0x940118389011e) (w 0x203c031806100b6 0x23e41f80030632 0x203c70582e71ba5 0x1f6451986f0815b))) (q (q (w 0x200c41d80d58cb2 0xc40782ef05e6 0x50c01b8b64820b 0x2934519831b063a) (w 0x26c04f80930e2a 0x26fc61687cf0fb2 0x207400b8ae70cb2 0x20ba01bc2950cda)) (q (w 0x293407b8b390332 0x19644df87cf0122 0x2c72049c0210046 0x6640c5894102aa) (w 0x55478f8b1c824f 0x168c386412f9b0a 0x4bc4178a951046 0x8c01b812701ee)))) (q (q (q (w 0xde01380250042 0x210c01b865d1075 0x8c08282db06de 0x2b4405880f004a) (w 0xc41f808f102e 0x23e2d98802806f 0x2e743e981059046 0x4be5638aca824f)) (q (w 0x25a209dca0f1075 0x18c03080111bbe 0x5dc469414380b6 0x2b9c40181431282) (w 0x202c09d82f905ee 0xc407883b021a 0xdc5c6867b1242 0x2b9a0a1c5b10277))) (q (q (w 0x200c17a815598f6 0x4ec490880f0286 0x35606a88028287 0x1fec66d82f51016) (w 0x201a0b6c82b0022 0x28cc40d8b65038a 0x196404d87d9163a 0x202c5738295137e)) (q (w 0x203c40185bd05ea 0x208c2dc80370006 0x50c417813b002a 0x94011816d006e) (w 0x4ec4908003101e 0x1fec05589c0802b 0xa8c40580030022 0x24644034143901e)))))) (q (q (q (q (q (w 0x2c740fe8ec11006 0xe3c573825502d2 0x1f643b080ab071a 0x202c0a189690cb2) (w 0x5417082910546 0x840118b8d0276 0x18c030805b004a 0x248401b8003101e)) (q (w 0x2d9410f8004802b 0x1d845198b5b071a 0x1f3c3ec8715149a 0x207400b89bf0cb2) (w 0x202c002c00d0ce6 0xe1417282910546 0x8c49080150d46 0x203c0318061004a))) (q (q (w 0x20ea00ac0030632 0xbc41798ae708fe 0x14c4093882e8157 0x1ce441d8a4d0d52) (w 0x19cc0518367137e 0x202c00182951056 0x49e4078015015a 0x2ce458e8b250281)) (q (w 0x250441185311c26 0x846718745096e 0x62c58e413b8046 0x24405480f70283) (w 0x1fec09d883b137e 0x19cc01b8021024e 0x20ac05582e10c8a 0x2b44058003052a)))) (q (q (q (w 0x944078023002a 0x4ee1a78b1c824f 0x50e00a8add101d 0x1fea0b6c09b137d) (w 0x2c9c58e816d0126 0x9417086451016 0xbbc06a41a98046 0x49c0a1883b0352)) (q (w 0x202c14a8037101e 0xc3398015015a 0x49e2f9841481ab 0xa5449280ab1055) (w 0xdc00180ad1016 0x545c6836f04a2 0x2c7201bc80f01aa 0x20ec01b80ab82da))) (q (q (w 0x94417882f315ce 0xa5406a8b8d06de 0x203c00a80ad1016 0xc4c3c840158006) (w 0x54327883b0caa 0x5b45734037901e 0x193c41d8003052a 0xa54049880f002a)) (q (w 0x210c339864f1076 0xdc00180150ca6 0x169441d4093901e 0x5432a87910c9e) (w 0x18f456340ad901e 0x16746ca883681ab 0x24c40580ad1006 0x193c41d86550f22))))) (q (q (q (q (w 0x2c744078025002a 0x179c2ce88368127 0x1a7471c8509082a 0x19543c8863d0d36) (w 0x203c00a864f1076 0x20ea056c093069e 0x203c00a864f0cb2 0x5b62d888028287)) (q (w 0x2ce4417828b0512 0x24c0a187cf149a 0x19cc01b859d106e 0x20ec00186531086) (w 0x5432a87910c9e 0x15fc6194037901e 0xa54236808d0e0e 0x201c405841f14ae))) (q (q (w 0xd2c1a38691081a 0x1a9c59c8537006e 0x1e2c52689fd183e 0x50c3e787d10e2a) (w 0x24c08c80ad107e 0x19543c8881d104a 0x5432988430ce6 0x1201bc003101e)) (q (w 0xc01b8921052a 0x203c00a86531086 0x2c7452d8aca800b 0x445d88c9112d2) (w 0xbac1748ae71006 0x1f643b080051016 0x2484327883b00b6 0x18401b838504a2)))) (q (q (q (w 0xc18c80150ca6 0x20ec32c880f00c6 0xe40780150c9e 0x2c72002ce031065) (w 0xc040a240158222 0x1dc4054037816a 0xc444ec8abc811b 0xb24012818b1242)) (q (w 0x3e40ac81450cae 0xc01080230122 0x2b6183816c8127 0x18402d80930346) (w 0x8c04880f9028a 0x9e420a40938042 0x24c4df41118a0a 0x24e001880b0526))) (q (q (w 0x145c60382350829 0x17ac093414380b6 0x201a093c1431d22 0x191c2aa814392a6) (w 0x1f643b088030926 0x377410b416d8cb2 0x164c3c88b6909aa 0x49441f8143082a)) (q (w 0x146c28c812d0a0e 0x1f643b0816d09ba 0x196449080010346 0x3e440182fd02b2) (w 0x24c05a8037028a 0x9c01280210046 0xc031806100b6 0x31945638836806f)))))))) (q (q (q (q (q (w 0x19146ee8629107e 0x200c4908351058a 0xaac05881450602 0x51418088030286) (w 0x16c0ac81a30162 0xaac01b882b00c2 0x248432c87d90ec2 0xbc58e40939282)) (q (w 0x24c07c80910162 0x8c32c87d1139e 0xdc41589410042 0x13ac630402f8556) (w 0x5140c58091163a 0x8c01782fd01fe 0xdc41589410042 0x62c4f28920805f))) (q (q (w 0x20ac4a084eb163a 0x208a049c159006e 0xee4092c3ef077a 0x24c2a784451552) (w 0x2504013802102b2 0x20ac32c87d70f56 0x6740014037806e 0x50e04889d68127)) (q (w 0x1f64519803701f2 0x8c017880b0cb2 0x26a2017c0030042 0xc06580dd0a8e) (w 0x1b5c3e7878b13ce 0xd2c56540378fb2 0x10542f5805481f3 0x2e2c41f416d8862)))) (q (q (q (w 0xc0d884e9163a 0x205a0cec4dd1282 0x20fc1c78dc106d2 0x2b1408c84ef022a) (w 0x1bcc0ce8969015e 0x135407080090d8a 0xa6c2a38b8d1016 0x254724829d053e)) (q (w 0x207400b8bc71a56 0x1374031806100b6 0x250404880030196 0x1e2c4f38941006e) (w 0x1f6436b87610f9e 0xde0178ae70cb2 0x20fc057cb4d178d 0x205c4fe89e716de))) (q (q (w 0x319c051880b0022 0x19643e787d1139e 0x2d3416741158006 0x4920cec9fd0006) (w 0x142420a85e70846 0x67441f8a690a3a 0xee41a38b8d022a 0x2c7440b880b0a62)) (q (w 0x319c05183991552 0x9c01081b10022 0x1e2c4f3894100b6 0x273c3ec86d70f9e) (w 0x32c01b86590fa2 0x4560178ae70006 0x179c2c980d7106d 0x29a45b78517082a))))) (q (q (q (w 0x11e0138025008e 0x2b2a06bcbe50925 0x2bc46ee41259092 0x27f4023883f058a) (w 0x25a401b86590fa2 0x16c0318061022a 0x20fc6018b1c808f 0xcc41a483471532)) (q (w 0x67604a8842822b 0x27f44a08115008e 0x2b9c00186590fa2 0x160c0024047805e) (w 0x339a002ccd30bf2 0x392440541a3813e 0x1f3c4f38817008e 0xbc57380030cb2))) (q (q (w 0xe4c11d86e4808f 0x2403782d3089e 0x26ac06e80e10a9e 0x5c065804702ee) (w 0x279c4a0881d104a 0x1b5c3b087cf0f16 0x19643eb87ab0fb2 0xdc001802f15ce)) (q (w 0x24404680028013 0x319c6ff8b1c808f 0x11c048800319de 0x273c3ec86d71282) (w 0xbc57386590fa2 0x47806e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,139653010686105),(1,1105974),(2,115457396966121217158864935),(3,2064508),(4,9224380961928495816825),(5,1148483880039546905),(6,8523808833),(8,5704785945),(9,12545173145333883379717),(10,120409073868828),(12,175926222905383),(15,31243054494590179717076945435104293165068768673798),(21,933444572722355162153188827142),(22,563000534916046868),(23,1008925074055553145),(24,1884201),(25,631425589077569216715839307801),(27,1008925072847478877),(29,40046908306449711013435598026268213301),(30,4888575758291153446160486982844550),(32,92369178460297),(33,109961364504713),(34,247727118711201812),(35,1008925073787117689),(36,1053966022695166087),(37,4169256924874264649764),(38,67705601575334447069470740),(40,14647012061240331747334),(43,69827377963053),(44,116561655242836),(51,69822587350208937536323718),(52,136903762026592),(53,1040435979876753577),(54,1396168114978594847),(57,208915598630997),(59,66524144902164),(62,941353488532947089),(63,105015240040582),(64,22951780374),(65,75264709028462819206832230),(66,175926222905389),(67,435612938825829275540284432597376827564038),(68,1139548160853024941),(71,11275395145),(73,756686660075200565),(74,69825498374169),(75,66524010487827),(80,9298019303495060914296),(82,8892235966570518880409),(83,100616656707686),(85,702628065880457241),(86,869296443176837241),(87,14020921680629395283993),(88,86321931657268),(98,68009936495060139323367560),(99,40047658864556163249005360330107592838),(100,66524144902169),(102,99516071190556),(103,16019927501525649010622472),(104,10256632915856673923090),(105,14227611673),(106,1139546511585542317),(107,8117540287062321045652),(109,102266795630643),(111,58337607614447471155159174),(113,62642404879886762221145037419164336134),(115,55617081717386495095152791),(116,169328347815956),(117,30240126771225),(118,1445712108926181417),(120,1531292598487195673),(122,1148535015250239645),(124,106115556941868),(125,116556755902488),(126,7969822202239789465736),(130,13423149191),(131,175926222889001),(133,72844901921773406295163014),(134,1126035159055245432),(136,626473225896548592885767184519),(137,140204444393673),(138,14020394794663338369121),(139,139105066533019),(141,8634067138275356352716),(142,8892199941072772898950),(144,999920077515260000),(146,869294245227429932),(147,76472601830410969242894471),(148,8892235968219786322073),(149,81921736876082),(151,1139548160852983852),(152,1376369),(155,12349415559),(156,1878069769794723865),(157,139101174472732),(158,113944136488027611631886342),(159,170436785004566),(160,106113677860892),(161,169334790348853),(162,972878684850651271),(163,9187383865151862284436),(166,7010591510957521068184),(167,138554572242985),(169,881516070650769097028815585300),(170,83571004678209),(171,140203236311206),(173,139102986444987),(175,63144577091452131050422632925630611460),(176,75264709028477112924971156),(177,106115154485421),(179,58337607614451869470163078),(182,9335119974265152184455),(183,58337607614451869671432326),(185,131957301928108),(186,14020088508101597437981),(189,119697676230340995455664173),(190,1540287703718469705),(192,1144030863786180673),(200,1387155418165714969),(202,187470423957529),(206,1143988528896991257),(208,140203907399801),(209,1387137825643896837),(210,106115691405438),(213,14124386227962115924295612256487645190),(215,38085775436271543822770201),(216,10330613577174139248665),(221,1966121),(222,103366442524693),(223,9335038892430503157908),(229,1855552873854050354),(230,1121523314231615656),(231,2150158270771006118239078185058310),(233,140203907399782),(235,10847144907794660253730),(236,8523251548799699968166),(239,12544200348019940556805),(240,3375225),(241,1121523314097307816),(242,22065073162481002552172564),(243,100067236438119),(245,1387155418031431685),(246,108863933456486),(247,9187433422341425930393),(248,1540300898059206678),(249,1072092950022124671798241320966),(250,139100905971756),(251,17114734713),(252,16577388646),(253,983017481616946023962465419270),(255,6789181034780524003462),(259,1121506819946389657),(260,1139548158973935712),(261,13909417057456000352321),(262,1878069770264944660),(263,169328347652115),(265,1582191373794627735529869023584265),(268,131403183644839),(269,128655344099495),(272,4686035998008269840409),(273,7084401007450525270044),(274,11400551755048265637913),(276,15237582624166085640214),(277,846777897163399252),(278,9335038906727107461268),(284,9372031483411975774345),(286,10330613560681330614297),(288,9224425999028509573298),(289,1148554809278374072),(290,8120705072),(291,1076457628526428294),(294,626464158657663481803384758412),(295,116556756066369),(299,1126036807986757758),(301,8523522113),(304,1085497266528428201),(307,103916399665180),(309,933444572316526791981420437510),(310,435612939211224768873209418580099483213830),(313,58337607600940520563802246),(315,1085464828318040198),(316,1139548160450371757),(322,619042866131027395395489865862),(326,5071216475998816592039199890538648),(327,8855234388183685071007),(331,520003635101325144764193829908785708310534),(336,15385147554159988547604),(342,76776124683524217620529326),(347,1144045712696983743),(350,1711436585461309485),(353,138551887888487),(357,76471679376103796976590982),(363,66526762410054),(364,66526762410006),(367,14228119617),(369,25502392427),(402,855787295844155546),(405,563016479579480093),(434,869299743993495686),(435,1387155418434150425),(437,869299743725060230),(442,1376377),(443,66524144902189),(460,1540282755311919129),(468,67),(473,1613958),(474,199),(475,1728646),(487,179227241021511),(488,1638599),(489,1884359),(491,855784546662424678),(499,209460522156052),(513,14942340130748496445506),(514,65289410679062857581273236),(515,1679494),(519,1794182),(520,1925254),(522,128657491853447),(530,132507124736176),(531,14832795845),(533,13423386765),(537,1008875041712414745),(544,1004400035360940166),(545,138005420974249),(561,100063678734356),(562,1008921229187940496),(581,188022192783367),(589,53171270007002193323556708665327460358),(604,139102986404027),(616,1638521),(617,77078355922232001445683334),(618,837765198806908986),(620,1139534412930850942),(626,208915598630941),(627,208915733127281),(633,131957436235947),(635,1711436585125912605),(672,123160269373598),(673,139652943790238),(694,6369444227231715122959442204016680),(704,1349327127030779783071730587415475434436050950),(709,1139510222869700636),(760,227053849206809),(771,109963445067897),(784,15435636777),(787,4612122914324446879769),(788,563016480385048635),(804,22951927815),(823,66524815794201),(828,118781610915157872095215674),(839,114860497212369227316109332),(842,37782916774040687840886804),(847,9335178522163913654445),(858,140203706269886),(859,120960574455942),(863,14499438098204019703812),(865,14647012050793696116740),(868,14610172612439680614406),(870,15089787958356128956422),(872,2679079),(875,3547417),(876,1139543211641413805),(878,169330495365139),(879,3925393985485653871756437195514511943075569684),(880,65289816597522066475122840),(882,14462598659850004201478),(886,846776247090618516),(887,109963377434678),(888,169328750534697),(891,3252503),(892,1884281),(897,208915598884977),(899,1860053722890649650),(902,1107994371125469286),(903,109961968525449),(904,3547421),(905,572025880273846364),(906,3383611),(907,7010591510958326489190),(914,66528037314605),(915,3219755),(916,227057674756163),(918,2031729),(922,16040427691),(925,7),(930,9187491964736656031880),(934,3547447),(935,7379566924828962529432),(938,79),(942,175928370536479),(944,3547457),(951,1085473624947933318),(952,170428262178838),(953,14610298737421724516418),(955,14499618272979467206722),(956,15053020595190753755202),(962,3449173),(963,3514709),(965,3383639),(967,38386973855492674603425817),(968,1884262),(971,7121285486748617646214),(981,3514721),(982,109961363660824),(984,1638441),(985,3481957),(988,136902688120985),(989,20771398479256600583629474769317969924),(991,1139548160852926637),(992,95668115996806),(993,6490608781232529090569229977190406),(995,170427993727014),(998,990909029164671124),(1001,16711606441),(1002,55617303037778584380014728),(1005,1130522268021661844),(1006,1112493574183149722),(1007,14647012061241271173124),(1015,2548021),(1023,170428262178841),(1034,132507057365116),(1045,1736788),(1052,1387155418165714973),(1056,1531277205324603421),(1058,139104060186811),(1068,1148520721666203798),(1072,139103053717600),(1091,1139543211641249949),(1093,9187564039926101622977),(1100,1376296),(1103,609123930057148854766536884358),(1116,140201826934967),(1131,1474612),(1140,815235105437220888),(1159,127005875396777),(1160,1531274456545533971),(1166,140204712886460),(1168,1572928),(1170,1148557007496159389),(1171,973123632967559884220785664006),(1172,227057338966066),(1173,1121523313090568345),(1178,1638472),(1184,1835104),(1190,2031736),(1192,11400524733449293209620),(1194,2029367045683283148820),(1202,1860088912900251715),(1204,954858789118541908),(1211,65289853518014216452341897),(1224,1144051209113960601),(1234,175929444278317),(1237,1540401503373025311),(1238,1540276157235519513),(1241,8523220017553987543176),(1242,175932329959449),(1244,109963646017594),(1245,1121502422235496621),(1246,3416373),(1247,66524010659860),(1249,208915598770235),(1250,3449141),(1251,1139548160517480629),(1253,2150158270771006118228631549427716),(1255,3416405),(1259,169328482099220),(1265,2629753),(1266,8120705056),(1267,3383607),(1271,828759099802067089),(1272,7121298999747328475305),(1273,117110136283164),(1276,1121531561441042585),(1278,3416445),(1280,1139545959749345461),(1283,169328750534676),(1285,37783433354950488090910740),(1287,17114800312),(1288,136905708019893),(1289,136905708019881),(1291,1013416030708703366),(1292,169328347856941),(1294,1387137825644060713),(1295,137455463710854),(1296,959370086871089309),(1298,136905708019865),(1301,4612235511464171552818),(1303,2531609),(1304,382836208453230600),(1305,3547445),(1312,9335178530960543547549),(1313,228704928669721),(1314,1585336894333091872),(1316,123315045777652445849600045),(1318,3383679),(1320,116010826244244),(1327,1121531561441140889),(1329,4612172457769041264672),(1330,16711999672),(1335,16711999704),(1339,16711614643),(1341,170159296017521804134466056760737304461316),(1349,1085498366040219817),(1351,833265447134494760),(1353,833265447134036008),(1355,959370087072440473),(1356,1523770),(1357,8892344074404737130656),(1358,136903694753945),(1359,136903493427353),(1360,9187347835804684288040),(1363,136902688047257),(1364,66526628192324),(1365,7121222428107295891592),(1368,797230050293841964),(1369,7121258459103539544200),(1370,1966192),(1371,106114751733872),(1373,14020088513050138288157),(1374,66524815949856),(1376,68010047216041584393093256),(1378,990912329042010260),(1380,170428262178854),(1381,1409068),(1382,869292046204256390),(1385,869295345141883030),(1394,1387138925356941332),(1395,1245208),(1400,208915598639163),(1405,2398315446753187594260),(1406,1139511872942653613),(1409,1085468676877262984),(1413,17114800344),(1415,1535756613347213332),(1416,8892159402078050238600),(1420,1148524020670529670),(1421,1715941284600668219),(1422,1277980),(1425,2531449),(1427,1139548158973976733),(1429,88521223381088),(1431,136902687924377),(1432,210015244525627),(1436,210015244730465),(1438,68010047053911997807755400),(1439,1490998),(1441,1387141124380196884),(1445,7047484995257253568648),(1446,208915598639155),(1447,68009493651589786521206920),(1448,563017030140862484),(1450,1076461477756739720),(1452,210015244501043),(1453,1414200105942532138),(1455,188022797279254),(1456,208915733127276),(1458,169328750534692),(1462,21476155457),(1463,1139548159443738805),(1464,1139531116543770772),(1471,170427993702407),(1472,25569009712),(1473,563012080190840877),(1474,1396172513025081385),(1476,544953148775776276),(1478,2080894),(1480,1878051627853226004),(1481,16980598910),(1483,1148554809278111897),(1485,84628386370172851560062996),(1487,1967574486820059665611604044750868),(1488,22952001543),(1489,186922681573396),(1490,136905708085401),(1491,12544222866020493402132),(1492,12544222866020493598749),(1494,27917819952),(1495,1121531560635859097),(1496,175926222757913),(1499,16846364856),(1504,7859159753297432559769),(1506,869292046472691846),(1507,170427993702425),(1509,37783433354950489835978772),(1512,1387138925356982292),(1514,169328482099236),(1524,1396146124611698710),(1525,136903694753961),(1527,1955580069388444925960),(1530,102816485318804),(1531,16711688375),(1535,869298094323605652),(1537,1711436584387567645),(1538,544988886930464797),(1540,136904701575352),(1544,9334921800491069710505),(1545,16711614647),(1546,1121499673456353428),(1547,1139548160853246157),(1548,140203907670214),(1549,1261038133911388168),(1551,210015244755038),(1552,7416419876731041923217),(1554,563016480049242132),(1557,68727665008732),(1558,69827377963100),(1562,68727597793372),(1563,68727597662253),(1565,1697925785170124868),(1569,75262753561000464883122310),(1573,118761216090247),(1574,109962438172793),(1577,10883876259756947587076),(1578,1387138925357015081),(1582,210022760964218),(1587,186923151433748),(1589,175929444278313),(1594,175928370536473),(1596,238050777505817),(1606,8892344075504718520480),(1613,170436516528135),(1614,186923151433795),(1619,7969930299079226622021),(1624,77078208348275562740187270),(1626,563017031751573589),(1629,572025880273756245),(1633,572010482949873689),(1638,8892199939423304261792),(1640,4612235516959112183844),(1642,7121294495048188510236),(1649,136903694753975),(1653,972894631594885268),(1655,10330613560679719968788),(1656,1148557009912217778),(1665,3579051186508106375193),(1668,7121289990348245041297),(1673,136904701550793),(1674,139102919499964),(1680,136905707823257),(1681,436895896790540313),(1693,10256632915856673923093),(1694,210565000568940),(1709,66526963572765),(1713,4612231007312170688537),(1714,869295894763479206),(1716,56628540252201),(1720,136904701427878),(1729,1148554808674230453),(1730,69827377766485),(1732,208915598762029),(1733,1085498367919104169),(1734,170432557146137),(1737,1108018015256764582),(1744,1711537191580508205),(1745,619044377214654560521313239220),(1746,954846687443263509),(1748,1531292598487195668),(1751,102262701989908),(1753,103915996815404),(1755,1878069769794969629),(1756,9408965512754818982063),(1757,990910679573217414),(1764,16711614590),(1773,119697676230361337695944770),(1774,12148170810),(1775,136904298897534),(1776,9076640358562769789097),(1777,9076667381809868628134),(1778,563003285439946777),(1779,16712130686),(1782,84631744164045148257460246),(1787,2176963516271096414228),(1790,99516339626008),(1791,99516339626068),(1792,139104126631980),(1794,17114816570),(1796,16711876807),(1797,12148170806),(1798,16711876734),(1804,119988322805682997972582406),(1805,572024229395660832),(1808,208915598680141),(1809,117110539198621),(1811,77077913200374232416256134),(1813,8117526766917590098068),(1815,12544200348022960726041),(1816,154484940767252),(1817,29319144589002841736323097),(1818,846779546632364180),(1819,1878069770264682516),(1820,139104999809212),(1821,136904701288617),(1823,136903761911961),(1826,16108011688),(1828,170427993727001),(1843,37782916796572980434305056),(1845,139102516633757),(1846,1121502422705283250),(1847,8117414157133011845148),(1849,2398342472200047796249),(1854,1396172513025007638),(1858,96722035251743392795787329),(1859,117108257234972),(1863,1139532212229275676),(1874,1441214009675620369),(1877,1121523315103834265),(1878,12544168821175697711129),(1880,139103053717532),(1881,9187586551327168585897),(1884,170159296342070071981092742889091895443460),(1885,9224480051020600803506),(1886,1121505171081592934),(1887,16845856894),(1888,1148557007495995549),(1891,15436677288),(1901,9408965510005368823991),(1902,208922041360443),(1904,1387210943368503321),(1906,140200551833658),(1908,121510330073116),(1910,16107765881),(1917,1121531560635736217),(1919,869290396399902854),(1920,563003285439946781),(1924,572025877857476637),(1934,139104396091436),(1936,16643842121),(1950,13422698599)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2296096 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a244218cc31531 0x1052037c0030d06 0x13544b4868b0fb6 0x16c2988cc30732) (w 0x1bc001806300c2 0x2e4c349883e80df 0x11c004866500de 0x1f443c589fd006e)) (q (w 0xbc57386590f9e 0x1416840099282 0x7c424f86390c66 0x1600180cb0a62) (w 0x94017c1571065 0x18e45e34037804e 0xc32c87cf13ce 0x1be2bc86f8808f))) (q (q (w 0xc40e88250425 0xc0ea8036811b 0xf3c36881d6806f 0xa74046803700de) (w 0x2e341ea8bc705a6 0x26b44f38a4d000a 0x12fc023849f0a66 0x1e2c06586570012)) (q (w 0xc57386590f9e 0x2bc00140379282 0x1f444fe87cf13ce 0x249441f85470cb2) (w 0x2c745c68177102e 0x127c01b80e102d6 0x1425e80cb008e 0x1f6436b86570012)))) (q (q (q (w 0x1f3c4f3878b149a 0xc4a08ae70cb2 0x841448200800b 0x8046264037804a) (w 0x1be5c98b6e808f 0x1405a82fd058d 0x2341cd8046811b 0x8401182fd01ee)) (q (w 0x2d400484ad004a 0x9ac41f4047800a 0x2c7419d83551532 0x5c2d1838f02e2) (w 0x242568823104a 0x19643ec8761000a 0xc02389411242 0x242568c4c808f))) (q (q (w 0x2d402386ed000a 0x21c1574047800a 0x20744128017137e 0x1f6451987610526) (w 0x1e2c4f389211356 0x202c043c6590f9e 0x2364a08003008e 0x2074412801714f5)) (q (w 0x209400b87ba815f 0x1a5c3498669103a 0x27f4272809709de 0xabc4df800f0fa2) (w 0x19643ec8a330526 0xc1c6b240e18006 0x2b2c07081b31006 0x139404b8697015e))))) (q (q (q (q (w 0x144a0802509de 0x3c04687d113fa 0x19643ec8a33055e 0x11c4058293137e) (w 0xc1c626400f8006 0x3c58e818b0faa 0x18401089bf0122 0x2400284ad0592)) (q (w 0xc023880b0526 0x6fc0b6400f811a 0x2cc408b84d51482 0x146c1268843026a) (w 0x16c059818b124a 0x8b204bc06300c2 0x442057c1270812 0x2e3433d869d1c72))) (q (q (w 0xd340578a991662 0x200c1838202815f 0x4640578807143a 0x12b44a080250042) (w 0x1f3c5268009000a 0x244007883f011a 0x26fc32c87d91466 0xc023880b0526)) (q (w 0x2c741a78096808f 0x234007883f008e 0x250432c87cf149a 0x2b407b400f800a) (w 0x62c0108023008f 0x24a046cb1d000a 0x8404680ef0406 0x260048005004a)))) (q (q (q (w 0x23601280211555 0x202c05882fd01ed 0x24e0c580210046 0x2658e80050012) (w 0xa4c4df826d055d 0x209400b83011016 0x1d843e789e7103a 0x248432c87d91466)) (q (w 0x8c07b80031282 0x1c3204bc0050042 0xb141488641170a 0x25c401831106aa) (w 0x94010802301ee 0x1f3c4f38005004e 0xc16486570cb2 0x1f643b08b1d16da))) (q (q (w 0x2600489210cb2 0x19643ec8a330285 0x2400280b10006 0x21c0014009963a) (w 0x1405882c4810f 0x21c405833b1bba 0x20ac4a0862909aa 0x18c004883f001e)) (q (w 0x21e58e806100b6 0x1dcc0468e191005 0x57c334841d1596 0x30ec0398697055e) (w 0x209400b8013196a 0x1f645198293103a 0x1f444e7891113fa 0x20fc27480030cb2)))))) (q (q (q (q (q (w 0x21c04989410012 0x3c4158005163a 0x246ad89208013 0x6f463340879282) (w 0x273c007882b09d6 0x21c08a800505fa 0x243e889fd1282 0x20e440540058cb2)) (q (w 0x19643ec8a33000a 0x3c41580090006 0x2625c813e800b 0x3c4241883f09ba) (w 0x1f3c3e889e7139e 0xc32c80cb013a 0xe1c1d0400f88da 0x20fc03786a30972))) (q (q (w 0x1842418da909ba 0x11b400182c900c6 0x8c17e80f70122 0x1fec00281990042) (w 0x16a441b400f801e 0x13741ec8823191a 0x1f444e78483090a 0x12840028b1d0326)) (q (w 0xe64295846d0196 0xc32c87cf0f16 0x16d4646883680df 0x1632043c803189a) (w 0x12441988370c12 0x200c04385a50b6a 0x94037809117fe 0x14ac0028193004e)))) (q (q (q (w 0x2c740498ae70732 0xaac3e889cf001e 0xc32c87cf0f16 0x8c6fe8b4e801f) (w 0x329a024c7fb0042 0x13d441b8c3b08ba 0x12cc0248b1d0056 0x8440e8825002e)) (q (w 0xae00887fb004e 0x9c0128599005d 0x1432c802b1046 0x96c5c6800f1242) (w 0x20da017c00f1242 0x17ac2f38807134a 0x1a7471c8501082a 0x24840028b930d36))) (q (q (w 0x3c32c87d90ec2 0x2484127802f107e 0x7f2007c47b001e 0x41c12a88030602) (w 0x841a98807071a 0x19643ec8761004a 0x13d41de8aa8805f 0xbc41f802b1046)) (q (w 0x196400780110ff6 0x41c401402b800a 0xd4407b88070602 0xac58e8dfd031a) (w 0x19643fd87d90ec2 0x1401080230022 0x36dc58e402b801e 0xd1c3e88a99107e))))) (q (q (q (q (w 0x205c32c83310692 0x2b9a007c00f0056 0xbf4062402b978e 0x25a4015802f8332) (w 0x16c0318061001e 0x1f3c4f38021000a 0xae001829b0cb2 0x2fd40488e7d003d)) (q (w 0x279c40e8825002e 0x1f6436b87cf0f16 0xbc57380cb0cb2 0x18c030800f12d2) (w 0x200c001800500b6 0x2b2c01080251566 0x1f444fe86910bc6 0x18c01584d50cb2))) (q (q (w 0x363458e806100b6 0x2b9c32c87cf13ce 0x1840078969005e 0x84002805b00c6) (w 0x135200fc8170006 0x3c4b4801f1c46 0x1ffc02d806300c2 0x2b9c32c87cf13ce)) (q (w 0x3c4b48817005e 0x1402d806300c2 0x2200fc0030042 0x7c41f83490a1a) (w 0x279c0178ae70196 0x8440b86590f9e 0x3c4b480050006 0x2602d806300c2)))) (q (q (q (w 0x7e58e81691bd9 0x18c0308a2112d1 0x1ffc6ee801f00b6 0x1b5c06587cf13ce) (w 0x2400186590fb2 0xcec4da401f801e 0x1843ff84d5003e 0x1f3c4f3805b00c6)) (q (w 0x2432c87d90ec2 0x2d4742401f8006 0x1d8400f87fb0952 0x25a400486590fb2) (w 0x16c0108023001e 0x26002806300c2 0x3e01080231679 0x1fea00fc34b00a9))) (q (q (w 0x2b02015c191008e 0x26c4b487fb0952 0x16c01080230152 0xbe048806300c2) (w 0xa007c4a9001d 0x2c740078ae71c92 0x1f3c4f38091005e 0xc14989bf0cb2)) (q (w 0x205c00280091016 0x3c015882a801f 0x2440178b1d0326 0x140108023137e) (w 0x19643ec8a330526 0x205c00180091016 0xe8413d8314800b 0x5c09e400f8746))))))) (q (q (q (q (q (q (w 0x202c32c881d104a 0x1600280030012 0x2c3fd830d0405 0x840f480371242) (w 0x26002883b004a 0x20ac25b801115cd 0x9c60c8030802f 0x20ca015c0091006)) (q (w 0x946b8402f9ae2 0xc6002883b004e 0x9c01285a7005d 0x210a017c0051076) (w 0xdc0048921001a 0xac0ce4009800a 0x12dc2588ae71282 0xbc41184571896))) (q (q (w 0x20ec00180091006 0x26ec5654009800a 0xde0f186208057 0x2600485ad106d) (w 0x2fa023c0ed18d5 0x2e5c07f8145031a 0x445c687fb061a 0x20ec0108023001a)) (q (w 0x1e42024c82b000a 0x1441d8e3b0b32 0xc2409b40559046 0x1441d80091006) (w 0x20ec184820280df 0x960128021000a 0x2e3200bc4ab002d 0x21e002800d0016)))) (q (q (q (w 0x1441d830d026d 0x23649080870ff6 0x26004880300de 0x2e8a017c02f1045) (w 0x1e42037c0a3032a 0x15e41e9409394ca 0x2b63068790812f 0x1e42057c5890f21)) (q (w 0x19343c840b18b1a 0x2fe32887908167 0x1e42062c6150f21 0x7743c840e18c1e) (w 0x3be537879081db 0x1e4207bcc090f21 0x364c3c840ff9a26 0x44671d8790820f))) (q (q (w 0x1e4208ac5791c89 0x19c3c841179d56 0x49e76d879080cf 0x3b1a09bc90f0f21) (w 0x24ac3c8413d8af2 0x50e2bc82ac827f 0x1e420a2c9b30f21 0x7343c8406b80d6)) (q (w 0x57e0ec879082af 0x8e20b6c57909e5 0x15e406341718af2 0x62e2bc82b6818f) (w 0x20ea018c0310f21 0x34706818d800a 0x39b20cec0051242 0x3fc37041a9854a))))) (q (q (q (q (w 0x1d1400480270b2a 0x6340ce80230042 0x55a004c899005e 0x222c49a88990b4e) (w 0x2455a8027031a 0x2fac0c64009833a 0x379c4fc40218012 0x21c006804915ce)) (q (w 0x240f480211242 0x3ab2004c18d000a 0xc02a88d7032a 0x25a4258893508da) (w 0x16c0318061094e 0x63400484b515ce 0x242588935011e 0x2546f34009831a))) (q (q (w 0x244a0818d0cba 0x340c46b40218006 0x22640c6802105fe 0x248400489410006) (w 0x18c03089690022 0x2a9c0c6402180b6 0x8e0108ae7020a 0xe00180470061)) (q (w 0xc55a859903a5 0x44908899004e 0xc1446b830b0012 0x84573818d0046) (w 0xc5d289348007 0xc2c490800d1bce 0x140108ae70046 0x17e40584003831a)))) (q (q (q (w 0x260068b8c800b 0x74a010c2ff141d 0x166c44c40238b4e 0xc047893501fe) (w 0x7a40464003831a 0xe00180250006 0x9631a86391795 0x27143c387e70d1d)) (q (w 0x2a401282b50e82 0xbec1d3402589ea 0xa451840278692 0x2e8c49a845d07e2) (w 0xecc1da80a3032a 0xbe573882b0006 0x1ada018c09b13ad 0xc46b82930256))) (q (q (w 0x11c28780aa808f 0x253446b8293005e 0xbbc18482fb167e 0x7b444c402f95ce) (w 0x165c023cb3f0b62 0x26f41da81c515ca 0x12605186d91596 0x43c1b1876f0745)) (q (w 0x47409a802f062a 0x2a6458e83350326 0x1240038a070542 0x11ec05e8657137a) (w 0xc46b80a301b2 0xbc2198006805f 0x248432c87d10092 0x1ada017c8d70022)))))) (q (q (q (q (q (w 0xc048809b1dd2 0x20ac7358b1c8093 0x118a02ac9210022 0x19bc02a405b9172) (w 0x20ac0248daf1242 0x235c34689210022 0x2fc0f68da280ab 0xbc55a859d06ea)) (q (w 0xd3c05c86b71056 0x10441da80550d3a 0x36433d8407081e 0x33c565402f8006) (w 0x2504760803502ee 0x12ac25380b9126a 0x20ac024811b0d6e 0x2fdc49080110016))) (q (q (w 0xbc4a68cf10552 0x101c207841111ae 0xc06c868d076e 0x33c415d891c805f) (w 0x184337894c80c3 0x20ac35b8dff163a 0xbc5b789210022 0xbe001867b076e)) (q (w 0x151425488610235 0x13640d7800680c3 0x20ac05e80bb1c16 0x2532031cae70a8a) (w 0x36ec46b84a70256 0xa441db850f016e 0x90c39640878006 0x18c04380b90572)))) (q (q (q (w 0xa32043cab5171a 0xe841d18acd0e6a 0xcd429f84a7001e 0x1acc0c9850f1b76) (w 0xda405e80b90d62 0xedc54c8ddd1172 0x23600186450c82 0x129c49a8f21024d)) (q (w 0x2dc6dd8a9b0552 0x285c18c83b70a1e 0xc32086451b72 0xae415d8e26811f) (w 0x36e450b808f0172 0x2e340468063010e 0x18e00186450c82 0x5a470580cb12a9))) (q (q (w 0xa440488b1d0172 0x26fc4a6408795ce 0x2dc6dd88d7094e 0x2441db80870a1e) (w 0x2484008882b0522 0x18e031800315ce 0x2a6404883b700b5 0x20ac00180b711ae)) (q (w 0x95a02dcae70022 0x32c5c440878006 0x2c740b488b9167e 0x3814043894d00b6) (w 0x2445c683b71532 0x16e0018ae700c6 0x31d44a084a509a1 0x104461684dd0236))))) (q (q (q (q (w 0x444158407081e 0x18e00187d90ec2 0x1a043cdff1369 0x44043406380c6) (w 0x31d4430408d8ec2 0x1f643b0808d0d6e 0x18c008882b00aa 0x2c72031c0030712)) (q (w 0x37fc59f894119de 0xc6445c809100b6 0x3641db802f0d6e 0xc008882b171a) (w 0x23463c8860811b 0x1b5c031838900aa 0x1964008882b0fb2 0x22645fa803280ab))) (q (q (w 0x32c5a682d103a2 0x1c6ee8a1f017e 0x20ac35b84dd1c0a 0xedc45c8b3f0022) (w 0x3ae2019c0031532 0x27c334808d8cd6 0x2f5410786930d2e 0x27f401988d71c6e)) (q (w 0x1f643e889e71466 0x137459f86590f9e 0x1cec1d486b71172 0x4441583b70eaa) (w 0x2a6402a8007171a 0x68c04640338006 0x2d343498697055e 0x2502046c2e3041e)))) (q (q (q (w 0x2445038c7500b6 0x1d8451986b701b2 0x20ac32c80630fb2 0x23e00184dd0022) (w 0x2cfa04fc8b91531 0x1bf445c80dd0196 0x5dc0168e371532 0x2e426e850f1282)) (q (w 0x104424a811b0122 0xedc20383b3081e 0x4441582ab01b2 0xb6001800d171a) (w 0x290c4de89fd0119 0x25043aa873b0752 0x44415802d094e 0xa5404f408d929a))) (q (q (w 0x2440228bef167e 0xd404684dd0d6e 0x12ac4a0893502ee 0x2e34005802d094e) (w 0x20ac1db894d001a 0x23c016c0030022 0x27f45788032806b 0x18c61287d10122)) (q (w 0xb601a802d0cb2 0xca01ac0630cb1 0x4441586b71dba 0x27f40438003006a) (w 0x443ec87d10ec2 0xce32c802d11ae 0x24436b8b9b1269 0x46c35b87eb0956)))))))) (q (q (q (q (q (q (q (w 0x2c744a085251806 0xbb407a8e050486 0x101c2078411021a 0x20ac01688d70d1a) (w 0x2e344a68de70022 0xd60018033001a 0x14940b48df700b5 0x12540488dff163a)) (q (w 0x101c1d9840f1b76 0x32c01688d70d1a 0x444158033001a 0xc59f83b701b2) (w 0x12ac01b8934805b 0x2e3400581e9005a 0x20ac019894d001a 0x2c01a83b50022))) (q (q (w 0xb6019800d171a 0x9a456587bf1569 0xbc7588e7304be 0x20ac5008ddd1c16) (w 0x33c433d8de70022 0x2c1db802d000e 0xc32b800d171a 0x39ac121804c8067)) (q (w 0x10441648da3061e 0x3641c48407081e 0x2c0f4867b1bce 0x12432b800d171a) (w 0x20ac003803311ae 0xd6001802d0022 0x125425581e51269 0x218428d81770172)))) (q (q (q (w 0x2cfc45c8a99005e 0xcc46b8049006a 0x195c0068b8d0016 0x1c06c83b70766) (w 0xc008882b005a 0x2c02a894c8017 0x3ea005c02d000e 0x101c207841100c2)) (q (w 0x2c57386a30002 0x1252000c0030712 0x13a461a402d8956 0xce00187c0805f) (w 0x110201ac00306c9 0xc3b740378006 0x1260018246808b 0x2c62026c003113d))) (q (q (w 0xc03f40558006 0x186001836a80b7 0xeda031c003080d 0xc208407f8006) (w 0x23600183b2810f 0x9da047c0031789 0xc658409f8006 0x2de0018c428157)) (q (w 0x1e5a05ec0031599 0xc03340cf8006 0x3760018efe80cf 0xa1207ac00309a5) (w 0xc01e41058006 0x43600181fe807b 0x31a08dc00302dd 0xc06f40c78006))))) (q (q (q (q (w 0x42e001810a81bf 0xb2a08ec00302cd 0xc13941278006 0xe001803a8257) (w 0xee1e585830161 0x23a0abc5310441 0x59e08e811b0306 0x1820b4c3090125)) (q (w 0x19e033806b0072 0x39a035c33701bd 0xc1c06e8ad303b6 0x39e4f7806081bf) (w 0x1dc40eb80c318a5 0x46405d40c39592 0x5be05686ae8177 0x5de54c83310351))) (q (q (w 0x284a0c1c305152d 0xc34507418d9bce 0x28cc4fe8da0833b 0x378a0d1c7d90fa2) (w 0x379c77d41a983f2 0x9ec1a289f0835f 0x9f413780328367 0x2e608c80b8837f)) (q (w 0x24820b3c33302cd 0x24820e1cae70016 0x33c54c41cd8012 0x75e2588940819f) (w 0x25020eccddf1281 0x64c4a041dd894a 0x78e25a89408327 0x25020f2c4a91281)))) (q (q (q (w 0x14544a041f18aa2 0x7fe287894083fb 0x2502100c4551281 0x11744a042038a7e) (w 0x84e2598940841f 0x25020ccc1991281 0x6144a04187830e 0x66e0cd8940830b)) (q (w 0x25020cbc1971281 0x15644a042178ac2 0x8862ad8940843f 0x1502113c55f1281) (w 0x1514232422d8a8a 0x8d62a284ba8467 0x67a11cc5450a41 0xbbc095419f8a8a))) (q (q (w 0xf602e803c8257 0x1972001c3890005 0x66410b4243860a 0x38431642478426) (w 0x3ba070c033008a 0x83c317424980d2 0x93e0f18662849b 0x23a128c1d70cc5)) (q (w 0x95e1d083a706da 0xa3a12fc0011241 0x34490426980ca 0x9b60cd806084d7) (w 0x1dca137c7550d91 0x1d5437242738eaa 0x9f63aa86cc84ef 0x1dda142c7550ef1)))))) (q (q (q (q (q (w 0x1d54201428b8eaa 0xa3e3aa8dda851b 0x126a14ec7550f85 0x1d542c0429f8eaa) (w 0xaa63aa89ca8543 0x38a156c7551491 0x1d540bd40e38eaa 0x7ce3aa81f282f7)) (q (w 0x2d920e7c755039d 0x2fc0b742b79646 0x379c0f1866082df 0x66c0c380e08573) (w 0x22c15840e1841e 0x1442b882990e0e 0xa660eb83d08117 0x4741cf819b0069))) (q (q (w 0x27c31642bb8666 0x92e1258032813f 0x3af215fc66d1415 0x5c402042998532) (w 0xfd2020c20f07ea 0x66c0194171841e 0x52412542c5830e 0x52611b80750462)) (q (w 0x66c0478055073d 0x104c11c4055830e 0x66c09542318bea 0x27bc019412b80c2) (w 0x10740e782ae846f 0x30ec34b8b4d0cd2 0x1f444fe80731856 0x19643ec8a330dba)))) (q (q (q (w 0x73e36e81fa80e7 0xfda0fdc0ed1621 0xc2c5d7424b841e 0xbbc05381a88597) (w 0xa24095839e8353 0x724002412b85de 0x12740e4803a800b 0x2d6431985f9059a)) (q (w 0x1e2c5268b390d56 0xee0f0853113ce 0x78601f84ad0201 0x2ba10ac2151595) (w 0xbec42340af876a 0x372167ca9310a2 0x335448242d184ea 0xb4c198822285a7))) (q (q (w 0xb4e10786248447 0x85a16ac2130809 0xb8e0ee82db841e 0xe34131825904dd) (w 0x11ec07d8b9284b3 0x13a403940fb8022 0x27f40e7817a80e7 0x1f643e88a3302f7)) (q (w 0x65c0c28032839f 0x19e17a8066830b 0x8b20cbc5951569 0xb4406f42e5899e) (w 0x19c2ce894c81bf 0x39c1d240678fa6 0x19c06f82f5156e 0xfc109817080cf))))) (q (q (q (q (w 0x21040548b0e81bf 0x18405e8c2081cf 0x62a0b8c2ef06da 0xb9e316862f0b8e) (w 0x1f7215ecb1b0579 0x118401e414d829a 0xba60eb80ee807b 0x2a72175c0b31449)) (q (w 0x10b411842ed83c6 0x3da0adc15b108a 0x29c0b840f78956 0xe7c0c3804482e3) (w 0x19ac13940458742 0x13bc61541878cd2 0x2d418081e08463 0x249c0ef8ae483c3))) (q (q (w 0xb8a0efc9110d7e 0x30aa139c86101c2 0x8b217bc66b09c2 0x1a7217cc4d702a2) (w 0xb44093430f8cfa 0x11c423782a8824f 0x5940bc82768553 0x1d74131827682f3)) (q (w 0x270a13bc179157a 0x26c07442d18bc6 0xbbc07a8b8c8623 0xc4e758869c81eb) (w 0xe841d383730179 0xc66034865e862f 0xe7a18fc34d1595 0xc5c06e837104ea)))) (q (q (q (w 0xccc5654275860e 0xc8628b8c16862f 0x2d6a141c2831595 0x1d8414f43238536) (w 0x17942ea87d905ee 0x89a14fc02f0cb2 0x13dc1424227830a 0xa7413e84e5055a)) (q (w 0x9f61c682631b12 0x70a0fec1fd1639 0x17c0f342858306 0x109403ec23300fa) (w 0x33c444429d8c5a 0x1b5c3a681b10ee2 0x6342988b5f0f26 0x219c25580cb1306))) (q (q (w 0x304c4808b2f0cc6 0x8d433140cf8612 0x11ec067830901b2 0x4d400f81328363) (w 0x10842a1805d02a2 0x88410b8499158a 0x7e034819303fe 0x17611e809b1c61)) (q (w 0x91a034c5df19a1 0xa640774133841e 0x2a641118e34826b 0x886107822682a3) (w 0x1962111c26301c5 0xe3c1c6807101c6 0xe7a038c29b13c6 0x974137406180c2))))))) (q (q (q (q (q (q (w 0x3a94071c75d071a 0x17c032819e844f 0x67e0e480b080bf 0x2b2a0e4c0dd0749) (w 0x66417e8247999a 0x8be1178aca84bb 0xaa2035c12700d5 0x2aec38385d30bc2)) (q (w 0x6dc0e3866d052a 0x49e3c287e70f02 0x193c5d482cb12bd 0x9be176899684c7) (w 0x56c4cc85e30049 0x2d0c54c81671596 0x46413187891466 0x265c18580a908f6))) (q (q (w 0x19c45381c104de 0x15c455d4025925a 0x266454c866d024e 0x714565834d02ce) (w 0x2f444538275056a 0x251c41a87891466 0xa4c4cb830b0152 0x210413741279336)) (q (w 0x1e143f3812682b7 0x5f44af412782b6 0x229a0adcb2f02d2 0x28cc298815b17a2) (w 0x2a43c087890f16 0x9bc4cb81271082 0x96496802511fa 0x2fa2093c66d0461)))) (q (q (q (w 0x2b2a0adc73913ce 0x8741ad416382c6 0x8c61a28aca82fb 0x2b2a131c33f1595) (w 0x9fc565426f8502 0x9fe19c8aca84eb 0x2b2a140c5f31595 0xd5c565427b84f6)) (q (w 0xaa610e85f48533 0x2b2a156c21d0bed 0x13c565427184e2 0xbf65598aca809f) (w 0x2b2a196cb031595 0x1b64565433395fa 0x23e0478aca8673 0x2b2a055c0ab1595))) (q (q (w 0x304456540b7816e 0xcf640a8aca8677 0x2b2a082c1051595 0x87410c40a5814a) (w 0xcfe4438aca8433 0x2b2a086c10d1595 0x47456540898112 0x3e0078aca823b)) (q (w 0x2b2a1a0cd8b1595 0xc56540d581aa 0x9e613c8aca8007 0x2b2a0d9c1b31595) (w 0x6fc565425784ae 0x59e0b38aca837f 0x2b2a134c21d04d1 0x98456541498292))))) (q (q (q (q (w 0xaee15d8aca84c3 0x2b2a1a1c69f1595 0x4a4565405580aa 0x5ce10e81728253) (w 0x2484004c6570011 0xd1617f8920843b 0xd2e00681d90301 0xd1632b8305068a)) (q (w 0xc6432f81e30301 0x60632b800d1bce 0xd361a28a770055 0x248213cc67d04f1) (w 0x6061a28181069a 0xbfc11880550155 0x283c0c040558302 0xd1658581808157))) (q (q (w 0x211c1a281d70f59 0x2ae05583050606 0x15405580111241 0x1540ec882a80ab) (w 0x33aa02ac1810d46 0x2c57340ab80fe 0x346f38a5f0303 0xc0e49081d98cae)) (q (w 0x1c33984ef1c35 0x2c74573816b171a 0xbfc118822b0306 0x11ec02a8a990606) (w 0xa9401589208457 0xb020ecc1d90456 0xce432f8645091a 0xbfc0fa80d5025e)))) (q (q (q (w 0x2dbc322833281ab 0x8a2115c1d905fe 0x197c59f80b30196 0x3cf404942a599c6) (w 0x29143d282a50956 0x3a3c573816b0a62 0x2ad411584dd0a36 0x11ec02a82ff01aa)) (q (w 0x7640fa8b8d0306 0x7640fa828480ab 0x84181405580aa 0x16ac49a402180aa) (w 0x34e0698ae680ab 0x195c0068de70485 0x84415801115ce 0x35650880219242))) (q (q (w 0x8406a86410055 0xae24784268043 0x283a06ac2e70749 0x248459f8b8d05e6) (w 0x72618581c88307 0x60e1c486a30305 0x192c0ecca131131 0x79e0f382048457)) (q (w 0x8ac1ea83d10045 0x348c5734023926a 0xbfc46b8e0d03ae 0x20ac3dc86a3141e) (w 0x8e0c180230226 0x5c49041138386 0x3ba00bcb0b0046 0x44a011c1d31c7e)))))) (q (q (q (q (q (w 0x13a45154183833a 0x24a0cec2950cda 0x4f404941d38b32 0x5c09e8022840b) (w 0x2e3400bc1830226 0x1ee432786ee8047 0x195c011800d1242 0x34490830b0cba)) (q (w 0x732011c6570046 0xbaa089c657002e 0x8e00b821d0046 0x812004c0170011) (w 0x7320c1c1130616 0x5c32b81830f72 0x94c14e82ea8307 0x1ee418680230592))) (q (q (w 0x60c5f581e30512 0x7ec5aa829c839b 0xb240e683a501e6 0xa243dc830d0046) (w 0x3ce0c18beb03c6 0x8cc205818b0849 0xa240f380d50072 0x5a40f181c901ba)) (q (w 0x1ee45f5828901e6 0xc345c6800d1242 0x195c01182c90306 0x38840c34023802e) (w 0x166c0494039851e 0x3ce0118ae681bb 0x1d040c1c7871081 0x21c20c3c0a301d2)))) (q (q (q (w 0x22620c5c34f1a46 0x2fdc0c3818b018e 0x24c00489210cc6 0x8d45f5813c830f) (w 0x24840c3847b0046 0x22620c3c0930012 0x24840c380890886 0x37444c40898012)) (q (w 0x1f4c0638234830f 0x235c1a4818717d6 0x248401180930112 0x11ec07980dd0012) (w 0x2240d888aa8113 0x3cc06e80091242 0x22ac06782c28113 0x24490809301ba))) (q (q (w 0x35402f8142818f 0x12ac593832100fa 0x2fac14484430fa6 0x24840498023002e) (w 0x31c41588990012 0x38ca004c0dd0112 0x74c49a405f8372 0x2d42004c00904a2)) (q (w 0x25459f407d8122 0x9446c280088113 0x24d433184ab1056 0x66c08540099b92) (w 0x74c0044035806a 0x5c0eb80408013 0x7440ad40418046 0x169c47980cb18aa))))) (q (q (q (q (w 0x104079800905e6 0xd2a049c09703d2 0x31e01180170cae 0x1ce2067c2250321) (w 0x7c43540d58be2 0x3544eb80910136 0x226c1e680cf1056 0x25c04988910082)) (q (w 0xc2417980f3002e 0x235c00480c71242 0xbcc184813505fe 0x7e00480c71242) (w 0x195c184834b1241 0x24e0048023002e 0x31e049813d0491 0x1ec4448806f1135))) (q (q (w 0x20ac00482f30126 0x8446b8113018e 0x10200fc0f3003e 0x7c0eb80931c12) (w 0x104174801e8083 0x7c1798088803f 0x2e340118ae70012 0xcca004c113002e)) (q (w 0x16c400bc89905f6 0x1914004894d04be 0x3c740fa869b1726 0x8e2d5889a803f) (w 0xaea020c0091299 0x5241d3408984f6 0x31e0e786588127 0x112067c66718b9)))) (q (q (q (w 0x15cc4e14035806a 0x1bc454c40d596ca 0x3ce0c98b1c81bb 0x1a614a866d00d1) (w 0x2c72085c2f30631 0x379c759411383fe 0x4f61778082826b 0xae2044c3090111)) (q (w 0x3e458e4143861a 0x56e0048ab481f3 0x61e13d831f074d 0x3ba0c5cb2b1639) (w 0xc2c0b341919322 0x6c6146872a8327 0xbaa0c8c5950321 0x2455a81910b2a))) (q (q (w 0x2ec40ae827c8323 0x1d844fe8085071e 0x1a5a042c7d90fa2 0x12dc6c1415d89d2) (w 0x88c32c41918322 0x6e65c1829b048a 0x24ba0e4c15b1151 0x166c45541cd801a)) (q (w 0x8e0118ab4839f 0x2e320e8c3ad05ad 0x16a455a41a18342 0x2eb44de817a83a7) (w 0x219c13287f910a6 0x24063886482f7 0x214c433817b10c6 0x168c49a417b8ff2))))))))) (q (q (q (q (q (q (q (q (w 0x22641da80de83c7 0x7dc02041ff8302 0x24d40048f2083ef 0x66c02181fa840b) (w 0xbec01380e1058a 0xa2412640278512 0x306a070c4d10087 0xa4c05182b3145e)) (q (w 0x9c46b41fb838a 0xfc4573802903f6 0x7b410780df167e 0xed478e85af126a) (w 0x165c070882b011a 0x9c13984d0804f 0x244a683750b2e 0x9e0fb8b8d04be))) (q (q (w 0x6c2014c09101d1 0xc6c18e82110212 0x9ec10d822e81c3 0xcc401a40e985fa) (w 0x4260138962806b 0x6c62ef83e716c1 0x7b656487ef1071 0x7de118827b045d)) (q (w 0x7ee33682951251 0x5e210dc2631639 0x8765bf82cd0476 0x34ec245807311ad) (w 0xa2c0b286f5043a 0xeac20e838f071a 0x279c3c58761041a 0x1f4461d86350cd2)))) (q (q (q (w 0xbdc01787cf0fb2 0x13a400886591856 0xa64097402f9056 0x2c7407d8a1900e7) (w 0x1f645198295180a 0x20ac55a80070cb2 0x28cc0db8b64825f 0x2020b2c6590fb2)) (q (w 0x89c37b86c31a76 0x4416481650c92 0x1d7450387cf0f16 0x273c00986dd0ec2) (w 0x19643ec8a330fa2 0x32742a389e48027 0x4c64d822700a2 0xa545b286dd025e))) (q (q (w 0x28cc3b087cf13ce 0x19643e889cf0fb2 0x96c5c640139056 0x9dc1ff86788103) (w 0x2c7404c80730542 0x19643ec8761180a 0x275c04086a301f6 0x1f6451987070996)) (q (w 0x19643e789e700da 0x3ec03940998526 0x1cc36e82a080e7 0x2f5423680990762) (w 0x301458e806d03aa 0x1f6451987cf13ce 0x204295816f0cb2 0x2cfc3e3801d01f6))))) (q (q (q (q (w 0x4c32c87cf13ce 0x235c01781d31056 0x194c77286b280db 0x20ac07d808100da) (w 0xbc46b80130a56 0x1a009c02f000e 0x1f7c12c402f805e 0x3445af406d855e)) (q (w 0x1b40da86bf0dea 0xb243b087cf0f16 0x28cc36e81eb0022 0x1d740e886590fb2) (w 0x1d843e7878b1742 0x1b641586590fb2 0x19643ec87610eb9 0xbd442c8a9880e7))) (q (q (w 0x2040088ae70133 0x5940d540d19056 0x28cc00880d1140e 0xb2441586590fb2) (w 0x2e8416c81d10182 0x20ac32c87cf0f16 0x70444c407380e6 0x1ce46b801300e6)) (q (w 0x262068c33f03a5 0x2a6204cc2d90182 0x16d455a8e01020a 0x1cc5b280991132) (w 0x2c740088ae700da 0x19643ec8a33180a 0xbc04080fb0026 0x2cfa036c82b11ae)))) (q (q (q (w 0x19643ec8a3317aa 0x2c7426e80d080e7 0x235a040c82b180a 0x20aa039c06d00e6) (w 0x204017409983a2 0x640bc402f91ae 0x273c3b081a703be 0x19643ec8a330fa2)) (q (w 0x279c1498c9b0f8e 0x1f5c3d5854b0f9e 0x2640178b3f0cb2 0x1b441588d70026) (w 0x2fa4406401380e6 0x4a00cc01b003a 0x4e46b8073038a 0x1c5414a8297140d))) (q (q (w 0x145c1a1401b949a 0x21940048862803b 0x2584004895e805f 0x1ce0138ab480db) (w 0x2532040c30d049d 0x19c3a740998042 0x34618b811c8183 0x1a9a07dc05b0291)) (q (w 0xc7c18941058cce 0x4be1098220823b 0x2e320a4c6531719 0xde45c640bf817e) (w 0x2b60568b8c82cb 0x2e320b7c6111719 0x3145c6417986de 0x69e1bf8b8c818b)))))) (q (q (q (q (q (w 0x2e320d5c3711719 0xdf45c641b586e6 0x7461bd8b8c836f 0x2e320eac2031719) (w 0x1ac45c641df8d6a 0x80e3598b8c83d7 0x2e3210ec6af1719 0x48c58e42218d72)) (q (w 0x43e0878b1c8247 0x2c72111c3471639 0x62458e4225866a 0x63e0c78b1c8313) (w 0x2c72096c12d1639 0x5fc58e404f809e 0x89e6d98b1c82ff 0x8e2029c11900a5))) (q (q (w 0x27f406a41198232 0x3563ec87d11466 0x7aa115c5a30159 0x3b411b423382de) (w 0x3b60e2810d037e 0x882086c2290df5 0xca2110cebf02ca 0x5b4193422985f2)) (q (w 0x7aa0b6c1650442 0x2b4058422182ca 0x8d609d86a08163 0x8de1838141074d) (w 0x7140548b0f174d 0xed401d80468473 0x2cfa023c0270082 0x2fc057423b8076)))) (q (q (q (w 0x11c121c0ad015f 0x5240bc8202848b 0x93e16f89208493 0xfc16a802b0495) (w 0x83c545402b8426 0x6d40d5803284b3 0x3cc11183a68357 0x98e162824684b7)) (q (w 0x173419e84dd1869 0x9c1568009129a 0x7aa139c42d0b8e 0x26446b4277817e) (w 0xa1612e88d684fb 0x2ba110c1490441 0x70a057c273040a 0x84c03d81df0356))) (q (q (w 0x2341f683f103e2 0x2bc10783b50c5a 0x654717407b84e6 0x137438940af88da) (w 0x1ee020807b0b9a 0x35a0cac42b1cdd 0x35e4f982270226 0x3782000c001000d)) (q (w 0xc9a0a6c1db029a 0x16ac4b041df842a 0x1a720f8ceed156a 0xca20fac64503ea) (w 0x77a087c21b021e 0x43a0efcebf03a2 0xb720dbcebf036e 0x69c16e42058432))))) (q (q (q (q (w 0x86613382c6834f 0x21614f80850cb1 0x1a6c71c81730231 0xd24010800916de) (w 0x6aa010c2ff176e 0x66c6844227850e 0xe8413882c48337 0x63c0194267873e)) (q (w 0x63c047806084e3 0xf5a030c25702fe 0x7740ca417182e2 0x27cc06b81131c56) (w 0x48403d862a81af 0x95c13682668243 0x8d60fe8234832b 0xe7a12bc1a503d5))) (q (q (w 0xbbc1ce4037806e 0x6d4047426d84f6 0xc2c1d382738742 0x8ba145c0f90282) (w 0xcc10a83250246 0x182091c18f02fe 0x8b210ac0f905e6 0xa9c0b2816d021e)) (q (w 0xc62087c21b1d7e 0x754097422f8612 0xfc046824a825f 0x87e03d821e83ab) (w 0x9420afc16502bd 0xac09942518612 0xa362e680428267 0xc5c136814d0589)))) (q (q (q (w 0xa3e177806706c6 0x74675f81d10465 0x4c602081311569 0x882119c7b10045) (w 0x16c409842219d7e 0xa662d7889a852f 0x74a14dc2970262 0x4c414b829b03fe)) (q (w 0xba44cb41319242 0x45608a87b10b5a 0xba14bc02703a5 0x84c16d429b8b5a) (w 0x196032812e853b 0x8840b28205065d 0x6ea097c1491d7e 0xa7e2d882058082))) (q (q (w 0x41c16984290559 0x41e05f80ad0496 0x95453181590539 0xb4c31685cd00f6) (w 0x1a125c20f015a 0x2b41a0407380e6 0x69e0ed81a684ab 0x69a0edc065013d)) (q (w 0x2044a641a78292 0x6dc0ef80328543 0xa7449a41b78436 0x165c2d7825500f6) (w 0x1ee0c585a9156a 0x165c125832b11b1 0x13d42d785a9156a 0x9fc0de418b80f6))))))) (q (q (q (q (q (q (w 0x1c43e8890b041a 0x29441088f30cb2 0x62c18085a9156a 0x7a403d84f50b5e) (w 0x8ac19e834080e3 0x16a455a81ff12c6 0x1c6150807103d2 0xf442cb86070161)) (q (w 0x7a42d48ab503fe 0x2b9c41580710542 0x932038c82b0022 0x248203dc20f043e) (w 0x2532038c13100e2 0x2b2052c1310286 0x19406f809f012e 0x56c4a64065841e))) (q (q (w 0x208449980c6812f 0x27c10781da813f 0x235c2cb85af015a 0x242a056c725156a) (w 0x2140dc80cd0432 0x16bc47988211266 0x2ad4056830100ca 0x41a032c1e90e4a)) (q (w 0x2ad40538213007e 0x16bc2d48597013e 0x2484052813100ca 0x24d4015829c810b) (w 0x69c0c285a9156a 0x16bc04288d70546 0x2484098806505ea 0x7ca015c007014a)))) (q (q (q (w 0xb4433687eb0b2e 0x19647988211216 0x34c038802b1055 0xa84573402b9242) (w 0x248441585a90022 0x4c40158027156a 0x1c605281c28057 0x21655a83d10341)) (q (w 0x21404fc1e503a9 0xac09885a9156a 0x16bc479402b80e2 0x2c0158ae680e3) (w 0xa2c4a6402b9242 0x2961788060810b 0x258a056c5ad1121 0x65c07740b18b56))) (q (q (w 0x2411981d70012 0x265a069c94d018f 0x944bf40df8486 0x3be00481ba804b) (w 0x34a083c7b9108d 0xe8a069c8990b62 0x165c121413181f2 0x6162ca81688287)) (q (w 0xac069894d02b6 0x34e0a18ab48057 0xae01581438b52 0xaa20c5c2791b45) (w 0x65e34d8e390b8e 0x23fa0d0c1d31299 0xaa20d3c8d701d6 0x31413b41b9810e))))) (q (q (q (q (w 0x2674004814e818b 0x23fc00488fc829f 0x5600a83288377 0xe601c808b1385) (w 0x226200ac1650029 0xe45b2408b853e 0x81c47940398cda 0x6bc47941bd929a)) (q (w 0x540878716835f 0x3afc0d78165054e 0x51a00acde70436 0x23cc0de81bf00fa) (w 0x4fa03ec94d0b56 0x1f4236819d0ac6 0x24ca03ec94d0cda 0x3b40288091028e))) (q (q (w 0x2f545bf80e313ae 0x3a943f089e70526 0x1fac51986dd0ec2 0x14618685d702ba) (w 0x14400a807d1531 0x564a6861b061a 0x14641581171299 0x5604c88d7002a)) (q (w 0x1f9c3c2884100a1 0x175c00a84ef0d2e 0x22c015809911ae 0x6042ca85ab1242) (w 0x25a00ac5a91242 0x1c00a805181a6 0x1f6114816c802b 0x70a069cb930d35)))) (q (q (q (w 0x125a071cde71a42 0x3b65b887cd0482 0x38e04580e30e59 0x43e4a68de71a41) (w 0x9540a3c597012d 0x540718ab51e3a 0x12c49040158116 0x624080404b838a)) (q (w 0xa9c026803f096e 0x24044b180910142 0x25341868e6715f6 0x4045198028809b) (w 0x57401f84b70fd6 0x16ac2ed890111e6 0x1f438b4029861a 0x56401482a702ca))) (q (q (w 0x176c30d8ebf009a 0x16ac6f381c504ca 0x240203ec94d061a 0x2a642ca8069027e) (w 0x5ec4a681c500fa 0x12c41589210016 0x22c015801511ae 0x5942ca871680fb)) (q (w 0x1340ac8029054e 0x379c0e282650bb6 0x20ac0bd830d0b56 0x12c4a689210016) (w 0x5f4045802b11ae 0x45a014c01500fa 0x4d442b404d8b2a 0xa4026884d0b56)))))) (q (q (q (q (q (w 0x235c005804b129a 0xa649080150116 0x22c4a681ef00a9 0x2e040ae404b8052) (w 0x20ac008804b10ce 0x5413285db0056 0x379c0b040119242 0x2a3c4a689f314a2)) (q (w 0xa4008808b03d2 0x4604b89210302 0x124c705812d1781 0x1962014c1e1095a) (w 0xddc46b404b8346 0xadc0af891a809b 0x13448082f5014e 0x235c0e2804b0b2e))) (q (q (w 0x1362748c368097 0xc0410c85af00c9 0x44490804b019a 0x156164808b002a) (w 0x15401f84ad01f9 0xc04026882b0592 0x54008804b019a 0x4202ac08b0056)) (q (w 0x294402a802909a2 0xc04066804d1056 0xac00a80110096 0x24840aa80070116) (w 0x22a008c02b0022 0x2c5738015821e 0x3b2014c9210017 0x1a642f685e7011a)))) (q (q (q (w 0x4c7588e871726 0x74c01480110056 0x44045858b0052 0x79a008c1c31242) (w 0x356c00540139696 0x2e490802b0022 0x4ec1d08227046d 0xb2a008c141060e)) (q (w 0x1ee44a640299bce 0xa601488a88097 0x9c2026c595012d 0x7441d182030296) (w 0x15675f81a5044a 0x122032c18d1299 0x80c1d0839f0296 0x3afc0d2822504ae))) (q (q (w 0x196032800a80fb 0x166c03285950391 0x1040dc408b8b2e 0x1061a48e39138e) (w 0xe7c1d3818f0355 0xe82050c2230123 0xa1c05e81ab02fe 0x226411182fb0142)) (q (w 0x6d4172821c8143 0xc2c1d0869d032e 0x50409d80111152 0x9145c980bf0056) (w 0x22a2008c08b0016 0x228205ec3070616 0xa454f889b0472 0xac14a810f1152))))) (q (q (q (q (w 0x46005801111ae 0x95c1d082690091 0x69403583370236 0x2fc05e80111532) (w 0x22c00582451726 0x7ac0da822c8023 0x34c0cb8173043a 0x2e4c05f802b0276)) (q (w 0xa6045800b048a 0x714179805d1121 0x22c0b488470056 0xa44a6865d0016) (w 0x235c04580bf0022 0x379407f88a08023 0x2418588470466 0x8a024c02b0016))) (q (q (w 0x8e004800b0f72 0x12403e80691531 0x19445481c91156 0x71404580bf0016) (w 0x4ba02ec01111ae 0x2a6444882910206 0x1a5401882b5023e 0x5ac04d8a330e22)) (q (w 0x5d442380490fd6 0x22ac01185db09de 0x17403288a90392 0x714045802b0022) (w 0x1ee4119401191ae 0x7a4005894d0012 0x16b406f40238022 0x1ec407f897e8063)))) (q (q (q (w 0x2401789991bca 0xa401180310b5a 0xac04588d70022 0x9600480248047) (w 0x3fc3c388411055 0x17c188806d0e82 0x22c01585ad005e 0x253446b80230022)) (q (w 0x9140e94011802a 0x42011c08b002b 0x5fc13840118286 0x22c088894c8053) (w 0x460a180111132 0xc64ce80091331 0x44024c5ad00a1 0x253418480908023))) (q (q (w 0x4407c889904f6 0x21400540518016 0x340c415405d8022 0x253410a8b3f15ce) (w 0x44005802b00ba 0x5202fc05111ae 0x6940c540158b2e 0x1ae07c80a480cb)) (q (w 0x17e02f8023000d 0x226405f8a131299 0x314179803680db 0x5e44a680b70492) (w 0x1b6026806c806f 0x80c0d280db01cd 0xa0434e8119099e 0xc7c5c9802b01a6)))))))) (q (q (q (q (q (q (q (w 0x166c05f81c10022 0x2e4c2cd80370016 0x20ac008800b063e 0x2c02f88d700da) (w 0x2cbc05840238046 0x2ea43dc8962806f 0x7045a187410f0e 0x64c54c80371156)) (q (w 0xc6054899d0062 0x22ac03380771201 0x16c447380310152 0x2402018c8e70062) (w 0x26745fb8867015e 0x260c01584eb0016 0x239c4c180310286 0x2c015805f0046))) (q (q (w 0x2a7c0d040238022 0xc7c5c9869b1e3a 0xcea018c0110016 0x2e4c07a830900ca) (w 0x2e7a01bcde7063e 0xa4401b88990382 0x379c0168ebb126a 0x235c04d808d00fe)) (q (w 0x9e418f8d15003a 0x2e40d08b93023a 0x1a6c78e803115ce 0xac5c9831f023a) (w 0x8c00380110016 0x7c0e98098803b 0x7600e80070022 0x1e40fb85c901d1)))) (q (q (q (w 0x6940d580fb00ea 0xbec11881b3074e 0x504139401f84f6 0xc2443240238122) (w 0x211a016c0bd108e 0x3e4011809104f6 0x2c18388988047 0x19040c781b68063)) (q (w 0x69407c8055001e 0x69407c8122801f 0x8c0188ae6806f 0xaa011c0110016) (w 0x162018c01d1e02 0x2c4a68a9f165e 0x16455088a880b3 0xc6018800b012e))) (q (q (w 0xb40188dc910c9 0x50c011800b11ae 0x253454f80248047 0x235c02e800b0712) (w 0x16c4011829b0b5a 0xa0c04840238046 0xbcc4a6402581f2 0x6d40478090805b)) (q (w 0x23c1cf403181f2 0x3e401883a102fe 0x166c07f82328063 0x253400486271056) (w 0x1440f4801d0056 0xa0c02a40598046 0x56c18a89970292 0x8c06c80591532))))) (q (q (q (q (w 0x1440f480110016 0x2c01880510b5a 0xbbc00c40318022 0x7ec01c40519002) (w 0x13c01e89b88073 0xe8c0d281ab1126 0x2a6201ec28301f2 0xa0c32b80d9001e)) (q (w 0xbbc1108892801f 0x63c019816f001e 0x14401c803d02fe 0x28cc3e789e7156a) (w 0x19643e889fd0fb2 0x245c15381b6801f 0x4c2019c26f0506 0x2a6201cc03302f2))) (q (q (w 0x245a01ec14900aa 0xcc01c803d006e 0x7a40e0831516ca 0x28cc32b80d9001e) (w 0x442d486590fb2 0x7401180310016 0x940e9400f8056 0x440058031001e)) (q (w 0x966b18096801f 0xca2018c3091121 0xa4475f81a5062e 0x40c15f82b11532) (w 0x1fac5198711023e 0x13bc01285d70d2e 0x74007809b02d6 0x8c015800b0022)))) (q (q (q (w 0x4404c800f91ae 0x9617d88988047 0xce00580a1001d 0xe7c0d281271125) (w 0x941188283003e 0xac011803303a6 0x2c008800f003a 0xc3c154400b8092)) (q (w 0x15c005400f8402 0x760a680288023 0x2c0a38047000d 0x7c0088096803f) (w 0x273c3d586de8023 0x1f643e887d70dae 0x2740b584eb0cb2 0x460088ab4803f))) (q (q (w 0x8e05a8a5112ed 0x9617d828904b5 0xa6079811305c5 0x2c006804b1241) (w 0xce08388a88057 0x2b92015c02b15cd 0xac05181c512a2 0xb432e402b91ae)) (q (w 0x248401581691122 0x16544a680b30b5a 0xae005800d0022 0xac01bca131141) (w 0x16b42ca894d0166 0x2c00689210022 0xc601680308057 0xe64a6819115cd)))))) (q (q (q (q (q (w 0x10201ec8e91829 0x3449082ff176e 0xac4a680070016 0x442ca80fe8057) (w 0x85a015c02b129a 0x4ec0fe8235001e 0x75c07980110c36 0x3c0e782e8801f)) (q (w 0x2484015894d04a2 0x42007c00b001a 0x28c426402b8b2a 0x6c454c81a911ee) (w 0x24843dc806917aa 0x37940194041801a 0x1fac51980411142 0x235c0e287030b2a))) (q (q (w 0x2c333800d1242 0x330c0bb40338022 0xf40158171167e 0xcc11181911132) (w 0x2c007800d1242 0x16b40084033929a 0x2f5405640338066 0x3dc51982f30612)) (q (w 0x71438185950fd6 0x54415e80f6807b 0xf446b89f305fe 0x34490894d0066) (w 0x44005800f0cce 0x22642d082e8801f 0x44007894d04a2 0x3e005800d1242)))) (q (q (q (w 0xad43a08183006d 0x235c0e282931b4a 0xac3dc80b3001e 0x2534005800d1242) (w 0x260c275878e8067 0x3c01980390042 0x2534005800d1242 0x84018865c8043)) (q (w 0x34490802b0166 0x2262010c94d0016 0x2484010802b84a2 0x16b44a6800b001a) (w 0x55c42e40218022 0x843dc800f1b0a 0x2534005800d1242 0x253400689210056))) (q (q (w 0x3e00885ad0016 0x25342558beb1131 0x2c0068921001e 0xae2d080108043) (w 0xac00780ff1299 0x5a4119400f8042 0x2b9a010c61b0b2a 0x42015c2ed00de)) (q (w 0x2c00689210042 0x74a006c94d001e 0x36008800d0c36 0x4a007c02112c1) (w 0x1340b44011807e 0x253400582df1242 0xec00540139132 0x165c0a240218026))))) (q (q (q (q (w 0xce49188ed007e 0x23cc02380110675 0xcc18380671202 0x182008c00d0016) (w 0x7c07c8b3f05de 0x2ad4008892115ce 0x2c16f8ab10026 0x4c2d78021001a)) (q (w 0x2a008c82b1132 0x4c008801f9976 0xce19e80428043 0x4ac1478ee101f1) (w 0x1f6451980c9167e 0x2ad4573800d0cb2 0x21c02980e8806f 0x91c0cd80630e1e))) (q (q (w 0x49417d8035004a 0xdc00688d70462 0x34f43524035956a 0x1ec2e685f90a56) (w 0xd40ee804304b2 0x9d400580730cce 0x56c4a68ab5001a 0xde0068284806b)) (q (w 0x2b2406783d1033d 0x1c40e589e7149a 0x19c01b80db0b2e 0x3418381671532) (w 0x66409940378016 0xdc4a64039860e 0x1cc0ad80350072 0xde0e18035956a)))) (q (q (q (w 0x4dc17080e50155 0x78c0fc8145014e 0xd40e68ab504ea 0x340f2815b0016) (w 0xbd4094803705ea 0xee01b800d156a 0x29343e380050209 0x1c414981cb13ce)) (q (w 0x2c1e8859711ae 0xc04011832c800b 0x3455a8073000a 0x56c0058035039a) (w 0x27c01d803703ca 0x1644c8ab5006e 0x193c08540238b52 0x259400d4035929a))) (q (q (w 0x64005800d1532 0x253200cc8d713ce 0x1fac51980190112 0x1400584e70fc2) (w 0x248404c8035001a 0x267200cc00d0046 0x8bc4a6401b830a 0x6c18f82090c7a)) (q (w 0x3400c80231242 0x7c200cc181000a 0x1400c861b0102 0x944011894c800b) (w 0x8c1354005800a 0x1644c800b000a 0x1200cc10912bd 0x3cc06b401b8b62))))))) (q (q (q (w 0x12011c00d0462 0x16b400240378f62 0xf600680988077 0xbc0dd80eb04f9) (w 0xd400d800d0076 0x35a40dd40358036 0xec4cb80b701fe 0x3e4079802311ae)) (q (w 0x6c01b80350052 0x2532002c005001a 0x6b40704023953e 0x2a7c00d894c8053) (w 0x6c1354005800a 0x93c002c00b000a 0xe4455401b8016 0x16bc0e98019048a))) (q (q (w 0xd600d85a90b2e 0xe0e9800311ad 0x6c01a8199001a 0x9740e940358b62) (w 0xd600d800d006a 0xde2d485af0031 0x83c455833d04c1 0xdc2d48ab5004e)) (q (w 0x2e4201bc5b1001a 0x212c46c87d1013a 0x13d40058f090cb2 0x1c4c146888e8073) (w 0x13d400580391e12 0xd401b85a9156a 0x1bc5b10036 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,8523841601),(1,58337312344917061095039020),(2,1744992),(3,2064508),(4,2040049),(5,126),(6,45),(7,900826036400169032),(8,954831298240454696),(9,14228062248),(10,2072697),(11,9334921795542863675432),(12,900788102712000584),(13,1572960),(14,32071479521657768093780933359457992732),(15,68727597703253),(16,954824700163956776),(17,117110941622392),(18,8892199937773230882844),(19,16980516960),(20,3501383071578177821897209424932992212105748509),(21,75262753146615416383529013),(22,106115288719480),(23,83570937692184),(24,9187347845148318285864),(25,72845197092186684153135148),(26,84120760483925),(27,810714459823317021),(30,1482872),(34,8892199942722308997216),(38,983143),(45,12819243169),(53,869295343664463900),(65,75264709028462819206832230),(68,9187347846251118592044),(73,71333744660766468464836652),(74,69825498374169),(75,983152),(89,16712130662),(91,9187347846801814454316),(93,116558434312221),(96,900826040628535465),(97,421967083977695079762037259926978739355652),(99,16711483488),(104,869297544769044524),(106,207266330927157),(110,169337273360425),(119,2039849),(120,1531292598487195673),(121,106113677393948),(123,1121513418694000742),(124,106115556016156),(127,136903493492838),(130,210015244755054),(134,10367642188706764013590),(138,1080956277599502377),(144,596759038213111577154568560736),(146,869294245227429932),(156,1878069769794723865),(158,75264709028467767009157222),(167,138546787581993),(169,881516070650769097028815585300),(173,2039920),(177,106115154485292),(195,9334921797191528087596),(202,7121289990349184041004),(211,9150404814656218832921),(217,869299193835233324),(236,136905708019752),(246,3136212235148765478941),(250,1139531664151961644),(254,139103052759068),(258,983081),(261,13909417057456000352321),(263,132505178546272),(266,1121502422368616476),(280,106115557138476),(281,16107765928),(285,100064081944673),(286,10330613560681330614297),(296,1121506821087240288),(300,8892402610753190043744),(303,16980115583),(305,72844901903755708579184684),(307,7121298999747529146412),(309,12885942392),(310,58337681405931213911490604),(317,106114751733804),(318,8053489708),(321,132504104607788),(331,16979533920),(332,109962438058024),(335,41),(349,7121285486749086908460),(351,4612172457768638652436),(354,106114550341728),(359,833265441161150488),(367,14228119617),(372,136902687375456),(374,136902150922336),(395,106115557187628),(399,139101174472748),(401,1414200105942573098),(412,1139543211641413676),(435,1387155418434150425),(694,6369444227231715122959442204016680),(905,572025880273846364),(906,3383611),(915,3219755),(916,227057674756163),(963,3514709),(984,1638441),(985,3481957),(1045,1736788),(1100,1376296),(1131,1474612),(1168,1572928),(1172,227057338966066),(1178,1638472),(1190,2031736),(1267,3383607),(1318,3383679),(1356,1523770),(1359,136903493427353),(1370,1966192),(1395,1245208),(1439,1490998),(1471,170427993702407),(1489,186922681573396),(1551,210015244755038),(1558,69827377963100),(1880,139103053717532),(1950,13422698599)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2296096 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0xbec11880930365 0x1405d403984f6 0x3400d8125006a 0x5a01dc8ab006e) (w 0x94c12c401783ea 0xfe55a804504c6 0x2cfa01dc2970075 0xe414c4041832a)) (q (w 0x2c00687130b9a 0xec27a80370036 0x196409c87d08073 0x16a401f403b8076) (w 0xb7c01d8847059e 0x8c401a800b000a 0xe400d800d006e 0xd6002882b0b62))) (q (q (w 0xd400381fd002d 0x83c14c4017801a 0x307c2fc852b0242 0x19643e78a4d020a) (w 0x16a455a8283004a 0x3400580f3002e 0x6200bc01b006a 0x22ac00685af0066)) (q (w 0x662d48ab5004e 0x3cc00680170005 0xb7c4908019006a 0x20ac2d8800b000a) (w 0x3044804003800a 0x267412889630056 0xc402040179156 0x69a00cc31f129a)))) (q (q (q (w 0x16542d5800f05d2 0x2ad415580190592 0x3413e8017004e 0x2c00282df1242) (w 0xb7c49082c50006 0x258a007c00b000a 0x22ac4ce82511746 0x15941084017813a)) (q (w 0x71c1e187270aee 0x6b42b680c30e36 0xc8c5bf8595047e 0x1a8400c85cd03da) (w 0x1ce4494871513ce 0x1cfc3d982950ce6 0xc490831f06ce 0x34005800505be))) (q (q (w 0xa200cc027156a 0x340f68323047e 0x6e14a800b0ce6 0xc405b81871121) (w 0x6a012c31f129a 0x54a00dc5d90b9e 0x165406181c70786 0x2dfc11f81ad0036)) (q (w 0x137401281ed0646 0x5c0138ab50032 0x24a43c387b3001e 0x1d0439f89e70e2a) (w 0x9f414a83670e72 0x24840068ae7013a 0x19cc00282df0006 0xc01e400f8016))))) (q (q (q (q (w 0xafc2eb8096802f 0x13d400b88d70152 0x452007c003001e 0xc0a74019804e) (w 0x2a6400781e90032 0x1e1c07840198006 0x16b406e802f0e82 0x3c00c801711ae)) (q (w 0x2532007c0031532 0x22444c40178006 0xc490800d129a 0x66005800505be) (w 0xaec133805b01a1 0x9f41558317062a 0x6c17489348037 0x16cc0f482c90b36))) (q (q (w 0xb7c490800f0032 0x34001800b000a 0x2cfc17981948033 0x3c18b8019129a) (w 0xb7c0018921001a 0xe9a001c00b000a 0x5c063827b0612 0x248400180f301f2)) (q (w 0x34005800505be 0xc17680168007 0x2c00282df1242 0x82001c0051056) (w 0x11ec00180130b52 0x253400f8002800b 0x3c0778004801f 0x11ec2d68012800b)))) (q (q (q (w 0x3e4a68009156a 0x16c400840178b52 0xc23d8005002e 0x8c4154005801e) (w 0x2a007cae7000a 0x3e00780030476 0x3c573800d00d5 0xc04a800a801f)) (q (w 0x2a00bcb3f001e 0x741364019985a 0x6e17780f906c6 0x5c006816311ad) (w 0x3400d8a98803b 0x5c06a889901b2 0x16c4007801d0cb2 0x20c119400f800e))) (q (q (w 0xb407b864f0012 0x3c00b894d0026 0x812004c00f009a 0x4f2004c009001e) (w 0x3ac419c400f8c9e 0xc0068011156a 0x16c400485a90d1a 0x5c10a894c8013)) (q (w 0x24c2004c00d0012 0x2482000c00b0002 0x82c32c400d8012 0x400685970016) (w 0x24005825f0012 0x196439487ce8003 0x2c004826b0002 0x13bc00c40018006)))))) (q (q (q (w 0x5400380010006 0x2532004c03d000f 0x764135400d800e 0x34059800b000e) (w 0x3407f87b08023 0x32c08640118022 0xc0008531047a 0x2a7c0ad8ae70016)) (q (w 0x34005800704d6 0x2cfc008800911ae 0x2262000c0051056 0x1c135894d001e) (w 0x12ac79e40038016 0x56c32780030cbe 0x2c135894d005a 0x20ac000829f000e))) (w 0xa 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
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
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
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
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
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
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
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
  intro h28 h30 h31 h43 h44 h50 h52 h58 h59 h64 h66 h73 h81 h82 h113 h116 h122 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u107 := (R u43 Z2170 43)
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2296096 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3899,(R u1 Z3 1),(R u1 Z3 1)⟩,(R (R Z1019 u82 82) u116 116),(R u37 Z1885 37),Z2817⟩,⟨⟨(R u71 Z369 71),Z3973,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1222,(R (R Z2138 u44 44) u58 58),(R u121 Z3138 121)⟩,⟨⟨Z598,Z4048,Z598,Z598⟩,Z1434,Z2358,Z3437⟩,⟨⟨Z788,Z4137,Z788,Z788⟩,Z1598,Z2607,Z3707⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3915,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1079,(R u101 Z1932 101),(R u52 Z2866 52)⟩,⟨⟨Z455,Z3990,Z455,Z455⟩,(R u57 Z1253 57),(R (R (R u43 Z2194 43) u44 44) u59 59),(R (R Z3210 u122 122) u128 128)⟩,⟨⟨(R Z678 u30 30),Z4066,(R Z678 u30 30),(R Z678 u30 30)⟩,(R Z1473 u31 31),Z2377,Z3505⟩,⟨⟨Z807,Z4167,Z807,Z807⟩,(R Z1655 u128 128),(R u52 Z2654 52),Z3756⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3937,(R Z188 u66 66),(R Z188 u66 66)⟩,(R u7 Z1145 7),(R u101 (R u71 Z1999 71) 101),(R u121 Z2938 121)⟩,⟨⟨Z493,Z4008,Z493,Z493⟩,(R Z1337 u122 122),Z2276,Z3321⟩,⟨⟨(R u7 Z716 7),Z4090,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1535,(R Z2430 u107 107),Z3569⟩,⟨(R u50 Z879 50),(R u50 Z1729 50),(R u37 Z2710 37),Z3829⟩⟩,⟨⟨⟨(R u71 Z327 71),Z3955,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1194,Z2056,(R (R Z3102 u116 116) u122 122)⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4029,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,Z1391,Z2332,Z3372⟩,⟨⟨Z764,Z4111,Z764,Z764⟩,Z1552,(R Z2487 u128 128),Z3619⟩,⟨Z961,(R u52 Z1834 52),(R u50 Z2770 50),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3903,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1023,(R u101 Z1891 101),Z2833⟩,⟨⟨(R u1 Z392 1),Z3978,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1226,(R (R Z2143 u44 44) u58 58),(R u121 Z3149 121)⟩,⟨⟨Z609,Z4052,Z609,Z609⟩,Z1438,Z2365,Z3446⟩,⟨⟨Z795,Z4149,Z795,Z795⟩,Z1606,(R (R Z2641 u113 113) u116 116),Z3715⟩⟩,⟨⟨⟨Z141,Z3921,Z141,Z141⟩,(R Z1098 u30 30),(R u101 Z1937 101),(R Z2908 u116 116)⟩,⟨⟨Z459,Z3996,Z459,Z459⟩,(R (R Z1282 u73 73) u81 81),Z2262,(R (R (R Z3234 u31 31) u59 59) u64 64)⟩,⟨⟨Z687,Z4072,Z687,Z687⟩,Z1496,Z2381,Z3521⟩,⟨(R u1 Z817 1),Z1659,(R u52 (R u50 Z2658 50) 52),Z3760⟩⟩,⟨⟨⟨Z261,Z3941,Z261,Z261⟩,(R u71 Z1167 71),Z2026,(R (R u121 (R Z2945 u113 113) 121) u122 122)⟩,⟨⟨(R u43 Z500 43),Z4014,(R u43 Z500 43),(R u43 Z500 43)⟩,Z1341,(R u37 Z2287 37),Z3325⟩,⟨⟨(R u71 Z739 71),Z4096,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1539,(R (R Z2456 u44 44) u64 64),Z3575⟩,⟨Z917,(R (R Z1763 u66 66) u114 114),(R u101 Z2736 101),Z3837⟩⟩,⟨⟨⟨Z334,Z3959,Z334,Z334⟩,Z1200,Z2061,(R u57 Z3110 57)⟩,⟨⟨Z579,Z4033,Z579,Z579⟩,Z1422,Z2341,Z3386⟩,⟨⟨Z770,Z4115,Z770,Z770⟩,Z1583,(R u57 Z2499 57),Z3647⟩,⟨Z970,Z1857,Z2783,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3907,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1046 u5 5),(R u101 Z1899 101),Z2841⟩,⟨⟨Z440,Z3982,Z440,Z440⟩,Z1235,(R Z2164 u122 122),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨Z635,Z4056,Z635,Z635⟩,Z1442,Z2369,Z3458⟩,⟨⟨Z799,Z4159,Z799,Z799⟩,(R (R (R Z1630 u30 30) u31 31) u64 64),(R Z2645 u116 116),Z3722⟩⟩,⟨⟨⟨Z158,Z3929,Z158,Z158⟩,(R Z1124 u82 82),(R u101 Z1941 101),(R u57 Z2923 57)⟩,⟨⟨Z478,Z4000,Z478,Z478⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2266,(R Z3259 u128 128)⟩,⟨⟨Z699,Z4077,Z699,Z699⟩,Z1527,(R u43 Z2388 43),Z3534⟩,⟨Z833,(R u37 (R u1 Z1678 1) 37),(R u52 (R u50 Z2662 50) 52),Z3776⟩⟩,⟨⟨⟨Z293,Z3945,Z293,Z293⟩,(R u71 Z1174 71),Z2034,(R u121 Z3036 121)⟩,⟨⟨Z514,Z4018,Z514,Z514⟩,(R (R Z1365 u28 28) u59 59),(R u101 Z2307 101),Z3331⟩,⟨⟨(R u71 Z746 71),Z4100,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1543,Z2462,Z3591⟩,⟨Z926,(R Z1813 u107 107),Z2755,Z3859⟩⟩,⟨⟨⟨(R u7 Z342 7),Z3963,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1210,(R u57 Z2074 57),(R u57 Z3117 57)⟩,⟨⟨Z589,Z4037,Z589,Z589⟩,Z1426,Z2346,Z3415⟩,⟨⟨Z774,Z4125,Z774,Z774⟩,Z1588,(R u50 Z2548 50),Z3663⟩,⟨Z976,(R Z1867 u116 116),Z2795,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3911,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R Z1072 u69 69) u81 81),(R u37 Z1907 37),Z2858⟩,⟨⟨Z450,Z3986,Z450,Z450⟩,(R u57 Z1245 57),(R Z2169 u122 122),(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z652,Z4062,Z652,Z652⟩,Z1447,Z2373,Z3483⟩,⟨⟨Z803,Z4163,Z803,Z803⟩,Z1637,(R u52 (R u50 Z2650 50) 52),Z3746⟩⟩,⟨⟨⟨Z184,Z3933,Z184,Z184⟩,(R u7 Z1132 7),(R u37 (R u7 Z1973 7) 37),(R u57 Z2928 57)⟩,⟨⟨(R (R Z487 u66 66) u73 73),Z4004,(R (R Z487 u66 66) u73 73),(R (R Z487 u66 66) u73 73)⟩,Z1317,(R Z2270 u107 107),Z3263⟩,⟨⟨Z704,Z4084,Z704,Z704⟩,Z1531,(R u43 Z2401 43),Z3563⟩,⟨Z875,Z1712,(R u52 Z2667 52),Z3820⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3949,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1184,Z2051,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z546,Z4022,Z546,Z546⟩,Z1385,(R u101 Z2320 101),Z3341⟩,⟨⟨Z758,Z4105,Z758,Z758⟩,Z1547,(R Z2482 u128 128),Z3615⟩,⟨Z942,(R u52 Z1821 52),(R u50 Z2765 50),Z3864⟩⟩,⟨⟨⟨(R u71 Z365 71),Z3967,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1217,(R (R Z2112 u73 73) u107 107),Z3129⟩,⟨⟨Z594,Z4043,Z594,Z594⟩,Z1430,Z2351,Z3427⟩,⟨⟨Z778,Z4131,Z778,Z778⟩,Z1592,Z2594,Z3670⟩,⟨(R Z991 u28 28),(R u37 Z1874 37),Z2806,Z3895⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3900,(R u1 Z17 1),(R u1 Z17 1)⟩,(R (R Z1020 u82 82) u116 116),(R u37 (R Z1888 u5 5) 37),Z2821⟩,⟨⟨(R u71 Z370 71),Z3975,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1223,(R (R Z2140 u44 44) u58 58),(R u121 Z3142 121)⟩,⟨⟨Z599,Z4049,Z599,Z599⟩,Z1435,Z2359,Z3439⟩,⟨⟨Z790,Z4138,Z790,Z790⟩,Z1600,Z2613,Z3708⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3916,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1080,(R u101 Z1933 101),(R Z2883 u64 64)⟩,⟨⟨Z456,Z3992,Z456,Z456⟩,(R u121 Z1265 121),(R (R (R u43 Z2195 43) u44 44) u59 59),Z3211⟩,⟨⟨Z680,Z4067,Z680,Z680⟩,Z1487,Z2378,Z3506⟩,⟨Z808,(R Z1656 u128 128),(R u52 Z2655 52),Z3757⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3938,(R Z189 u66 66),(R Z189 u66 66)⟩,(R u7 Z1148 7),(R u101 (R u71 Z2000 71) 101),(R u121 Z2940 121)⟩,⟨⟨Z496,Z4010,Z496,Z496⟩,(R (R Z1338 u82 82) u122 122),(R u37 Z2278 37),Z3322⟩,⟨⟨(R u7 Z720 7),Z4093,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1536,(R Z2434 u107 107),Z3570⟩,⟨Z881,(R u50 Z1732 50),(R u37 Z2716 37),Z3830⟩⟩,⟨⟨⟨(R u71 Z328 71),Z3956,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1196,Z2057,(R (R (R Z3104 u116 116) u122 122) u128 128)⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4030,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,Z1392,Z2335,Z3382⟩,⟨⟨Z765,Z4112,Z765,Z765⟩,Z1580,(R u57 (R u50 Z2490 50) 57),Z3620⟩,⟨(R Z964 u81 81),(R Z1840 u44 44),(R u50 Z2771 50),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3904,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1025,(R u101 Z1892 101),Z2834⟩,⟨⟨(R u1 Z396 1),Z3979,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1227,Z2144,(R u121 Z3150 121)⟩,⟨⟨(R Z621 u5 5),Z4053,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1439,Z2366,Z3449⟩,⟨⟨Z796,Z4150,Z796,Z796⟩,(R (R (R Z1627 u28 28) u30 30) u31 31),(R (R Z2642 u113 113) u116 116),Z3716⟩⟩,⟨⟨⟨Z155,Z3922,Z155,Z155⟩,(R Z1102 u30 30),(R u101 Z1938 101),(R Z2909 u128 128)⟩,⟨⟨Z460,Z3997,Z460,Z460⟩,Z1288,Z2263,(R (R (R Z3236 u31 31) u59 59) u64 64)⟩,⟨⟨Z690,Z4074,Z690,Z690⟩,Z1497,Z2382,Z3524⟩,⟨(R u1 Z821 1),(R u37 (R u1 Z1666 1) 37),(R u52 (R u50 Z2659 50) 52),Z3762⟩⟩,⟨⟨⟨Z264,Z3942,Z264,Z264⟩,(R u71 Z1169 71),Z2028,(R u121 Z3026 121)⟩,⟨⟨(R u43 Z503 43),Z4015,(R u43 Z503 43),(R u43 Z503 43)⟩,Z1355,(R u37 Z2290 37),Z3327⟩,⟨⟨(R u71 Z740 71),Z4097,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1540,(R (R Z2458 u44 44) u64 64),Z3578⟩,⟨Z919,Z1765,(R u101 Z2742 101),Z3841⟩⟩,⟨⟨⟨(R u7 Z339 7),Z3960,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1202,Z2064,(R u57 Z3111 57)⟩,⟨⟨Z583,Z4034,Z583,Z583⟩,Z1423,Z2342,Z3388⟩,⟨⟨Z771,Z4118,Z771,Z771⟩,Z1584,(R u57 Z2503 57),Z3649⟩,⟨Z971,Z1862,Z2788,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3908,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1049 u5 5),(R u101 Z1901 101),Z2843⟩,⟨⟨Z443,Z3983,Z443,Z443⟩,(R u57 Z1239 57),(R Z2166 u122 122),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨(R (R Z646 u69 69) u73 73),Z4058,(R (R Z646 u69 69) u73 73),(R (R Z646 u69 69) u73 73)⟩,Z1443,Z2370,Z3469⟩,⟨⟨Z800,Z4160,Z800,Z800⟩,(R (R (R Z1631 u28 28) u31 31) u64 64),(R Z2646 u113 113),Z3724⟩⟩,⟨⟨⟨Z159,Z3930,Z159,Z159⟩,Z1126,Z1957,(R u57 Z2924 57)⟩,⟨⟨Z479,Z4001,Z479,Z479⟩,(R (R Z1312 u28 28) u58 58),Z2267,(R Z3260 u128 128)⟩,⟨⟨Z700,Z4079,Z700,Z700⟩,Z1528,(R u43 Z2389 43),Z3545⟩,⟨Z866,(R u101 (R u65 Z1692 65) 101),(R u52 (R u50 Z2663 50) 52),Z3780⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3946,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,(R u71 Z1175 71),Z2035,(R u121 Z3038 121)⟩,⟨⟨Z525,Z4019,Z525,Z525⟩,(R (R (R Z1366 u28 28) u31 31) u59 59),(R u101 Z2310 101),Z3333⟩,⟨⟨(R u71 Z748 71),Z4101,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1544,Z2465,Z3596⟩,⟨Z932,(R Z1817 u107 107),(R u50 Z2758 50),Z3860⟩⟩,⟨⟨⟨(R u7 Z344 7),Z3964,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1212,(R u57 (R u43 Z2076 43) 57),(R u57 Z3118 57)⟩,⟨⟨Z590,Z4038,Z590,Z590⟩,Z1427,Z2347,Z3417⟩,⟨⟨Z775,Z4126,Z775,Z775⟩,Z1589,(R u52 (R u50 Z2554 50) 52),Z3665⟩,⟨(R u52 Z977 52),(R Z1868 u116 116),Z2799,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3912,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R Z1075 u69 69) u81 81),(R u37 Z1910 37),Z2859⟩,⟨⟨Z452,Z3987,Z452,Z452⟩,(R u57 Z1248 57),(R u43 Z2183 43),(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z665,Z4063,Z665,Z665⟩,(R (R Z1469 u30 30) u31 31),Z2374,Z3500⟩,⟨⟨Z804,Z4164,Z804,Z804⟩,Z1646,(R u52 (R u50 Z2651 50) 52),Z3752⟩⟩,⟨⟨⟨Z185,Z3934,Z185,Z185⟩,(R u7 Z1135 7),(R u37 (R u7 Z1974 7) 37),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R (R Z488 u66 66) u73 73),Z4005,(R (R Z488 u66 66) u73 73),(R (R Z488 u66 66) u73 73)⟩,Z1320,(R Z2271 u107 107),Z3317⟩,⟨⟨(R u7 Z707 7),Z4085,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1532,Z2406,Z3564⟩,⟨Z876,Z1723,Z2700,Z3823⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3950,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1187,Z2052,(R (R (R Z3099 u116 116) u122 122) u128 128)⟩,⟨⟨Z547,Z4023,Z547,Z547⟩,Z1388,Z2325,Z3351⟩,⟨⟨Z759,Z4107,Z759,Z759⟩,Z1548,(R Z2484 u128 128),Z3616⟩,⟨Z948,Z1825,(R u50 Z2766 50),Z3866⟩⟩,⟨⟨⟨(R u71 Z366 71),Z3968,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1219,Z2117,(R u121 Z3132 121)⟩,⟨⟨Z595,Z4045,Z595,Z595⟩,Z1431,Z2353,Z3432⟩,⟨⟨Z780,Z4133,Z780,Z780⟩,Z1594,(R u52 Z2600 52),Z3689⟩,⟨Z1013,(R u37 Z1875 37),Z2808,Z3896⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3901,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1021 u116 116),(R u101 Z1889 101),Z2824⟩,⟨⟨Z386,Z3976,Z386,Z386⟩,Z1224,(R (R Z2141 u44 44) u58 58),(R u121 Z3143 121)⟩,⟨⟨Z602,Z4050,Z602,Z602⟩,Z1436,Z2361,Z3443⟩,⟨⟨Z791,Z4139,Z791,Z791⟩,Z1603,(R Z2620 u59 59),Z3710⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3919,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1089,(R u101 Z1934 101),(R (R Z2906 u116 116) u128 128)⟩,⟨⟨Z457,Z3994,Z457,Z457⟩,(R u121 Z1268 121),Z2260,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z682,Z4068,Z682,Z682⟩,Z1494,Z2379,Z3510⟩,⟨Z810,(R Z1657 u128 128),(R u52 Z2656 52),Z3758⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3939,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u71 Z1163 71),Z2011,(R u121 Z2941 121)⟩,⟨⟨(R u43 Z497 43),Z4012,(R u43 Z497 43),(R u43 Z497 43)⟩,(R (R Z1339 u82 82) u122 122),(R u37 Z2281 37),Z3323⟩,⟨⟨(R u7 Z723 7),Z4094,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1537,Z2435,Z3572⟩,⟨(R u50 Z882 50),Z1749,(R u37 Z2719 37),Z3833⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3957,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1197,Z2059,Z3105⟩,⟨⟨Z574,Z4031,Z574,Z574⟩,Z1393,Z2339,Z3384⟩,⟨⟨Z768,Z4113,Z768,Z768⟩,Z1581,(R u57 (R u50 Z2493 50) 57),Z3644⟩,⟨(R Z966 u81 81),Z1849,Z2773,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3905,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1028,(R u101 Z1895 101),Z2837⟩,⟨⟨(R u1 Z398 1),Z3980,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1228,Z2156,Z3158⟩,⟨⟨(R Z625 u5 5),Z4054,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1440,Z2367,Z3452⟩,⟨⟨Z797,Z4151,Z797,Z797⟩,(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R Z2643 u113 113) u116 116),Z3718⟩⟩,⟨⟨⟨Z156,Z3925,Z156,Z156⟩,Z1105,(R u101 Z1939 101),(R (R Z2910 u116 116) u128 128)⟩,⟨⟨Z462,Z3998,Z462,Z462⟩,(R (R Z1309 u28 28) u30 30),Z2264,Z3256⟩,⟨⟨Z694,Z4075,Z694,Z694⟩,Z1498,(R u43 Z2383 43),Z3528⟩,⟨(R u1 Z823 1),(R u37 (R u1 Z1672 1) 37),(R u52 (R u50 Z2660 50) 52),Z3763⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3943,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u71 Z1171 71),Z2029,(R u121 Z3027 121)⟩,⟨⟨(R u43 Z509 43),Z4016,(R u43 Z509 43),(R u43 Z509 43)⟩,(R (R (R Z1363 u28 28) u31 31) u59 59),(R u37 Z2291 37),Z3328⟩,⟨⟨(R u71 Z742 71),Z4098,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1541,(R (R Z2460 u44 44) u64 64),Z3579⟩,⟨Z921,(R u43 Z1773 43),Z2753,Z3854⟩⟩,⟨⟨⟨(R u7 Z340 7),Z3961,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1205,(R u57 (R u43 Z2067 43) 57),(R u57 Z3112 57)⟩,⟨⟨Z584,Z4035,Z584,Z584⟩,Z1424,Z2343,Z3390⟩,⟨⟨Z772,Z4122,Z772,Z772⟩,Z1585,(R u52 (R u50 Z2544 50) 52),Z3658⟩,⟨Z973,(R Z1865 u116 116),Z2793,Z3880⟩⟩⟩,⟨⟨⟨⟨Z61,Z3909,Z61,Z61⟩,Z1051,(R u101 (R Z1904 u69 69) 101),Z2850⟩,⟨⟨Z444,Z3984,Z444,Z444⟩,(R u57 Z1242 57),(R Z2167 u122 122),(R (R Z3183 u30 30) u58 58)⟩,⟨⟨(R (R Z647 u69 69) u73 73),Z4060,(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,Z1444,Z2371,Z3472⟩,⟨⟨Z801,Z4161,Z801,Z801⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u52 (R u50 Z2648 50) 52),Z3742⟩⟩,⟨⟨⟨Z161,Z3931,Z161,Z161⟩,(R Z1127 u82 82),(R u37 (R u7 Z1962 7) 37),(R u57 Z2925 57)⟩,⟨⟨Z482,Z4002,Z482,Z482⟩,(R (R Z1313 u30 30) u58 58),Z2268,(R Z3261 u128 128)⟩,⟨⟨Z701,Z4080,Z701,Z701⟩,Z1529,Z2392,Z3548⟩,⟨Z869,(R u101 (R u65 Z1698 65) 101),(R u52 Z2665 52),Z3784⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3947,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,Z1182,Z2048,(R u121 Z3040 121)⟩,⟨⟨(R (R Z541 u73 73) u107 107),Z4020,(R (R Z541 u73 73) u107 107),(R (R Z541 u73 73) u107 107)⟩,Z1374,(R u101 Z2311 101),Z3337⟩,⟨⟨(R u71 Z749 71),Z4102,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1545,Z2472,Z3613⟩,⟨Z935,Z1818,Z2762,Z3861⟩⟩,⟨⟨⟨(R u71 Z362 71),Z3965,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1213,(R u57 (R u43 Z2080 43) 57),(R u57 Z3123 57)⟩,⟨⟨Z591,Z4039,Z591,Z591⟩,Z1428,Z2348,Z3424⟩,⟨⟨Z776,Z4128,Z776,Z776⟩,Z1590,(R u50 Z2560 50),Z3666⟩,⟨Z982,(R Z1869 u116 116),(R Z2802 u114 114),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3913,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1076,(R u37 Z1911 37),Z2862⟩,⟨⟨Z453,Z3988,Z453,Z453⟩,(R u57 Z1250 57),(R (R (R u43 Z2191 43) u44 44) u59 59),(R (R Z3207 u122 122) u128 128)⟩,⟨⟨(R Z673 u30 30),Z4064,(R Z673 u30 30),(R Z673 u30 30)⟩,(R (R Z1470 u30 30) u31 31),Z2375,Z3501⟩,⟨⟨Z805,Z4165,Z805,Z805⟩,Z1653,(R u52 Z2652 52),Z3753⟩⟩,⟨⟨⟨Z186,Z3935,Z186,Z186⟩,(R u7 Z1139 7),(R u101 (R u71 Z1988 71) 101),(R u121 Z2935 121)⟩,⟨⟨(R (R Z490 u66 66) u73 73),Z4006,(R (R Z490 u66 66) u73 73),(R (R Z490 u66 66) u73 73)⟩,Z1326,(R Z2272 u107 107),Z3318⟩,⟨⟨(R u7 Z710 7),Z4086,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1533,Z2411,Z3566⟩,⟨(R u50 Z877 50),(R u50 Z1726 50),(R u37 Z2703 37),Z3824⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3951,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1191,Z2054,(R (R (R Z3100 u116 116) u122 122) u128 128)⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4025,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,Z1389,Z2329,Z3353⟩,⟨⟨Z761,Z4109,Z761,Z761⟩,Z1549,(R Z2485 u128 128),Z3617⟩,⟨Z950,(R u52 Z1828 52),Z2767,Z3867⟩⟩,⟨⟨⟨(R u71 Z367 71),Z3969,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1220,Z2124,(R u121 Z3136 121)⟩,⟨⟨Z596,Z4046,Z596,Z596⟩,Z1432,Z2354,Z3433⟩,⟨⟨Z785,Z4135,Z785,Z785⟩,Z1595,(R u52 Z2604 52),Z3690⟩,⟨(R Z1017 u82 82),(R u37 Z1882 37),Z2811,Z3897⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81),Z3902,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81)⟩,(R (R Z1022 u82 82) u116 116),(R u101 Z1890 101),Z2829⟩,⟨⟨(R u1 Z389 1),Z3977,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1225,(R Z2142 u58 58),(R u121 Z3144 121)⟩,⟨⟨Z605,Z4051,Z605,Z605⟩,Z1437,Z2362,Z3445⟩,⟨⟨Z794,Z4148,Z794,Z794⟩,Z1605,Z2639,Z3713⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3920,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1097 u30 30),(R u101 Z1936 101),(R (R Z2907 u116 116) u128 128)⟩,⟨⟨Z458,Z3995,Z458,Z458⟩,(R u121 Z1274 121),Z2261,(R (R (R Z3233 u31 31) u59 59) u64 64)⟩,⟨⟨Z685,Z4070,Z685,Z685⟩,Z1495,Z2380,Z3519⟩,⟨(R u1 Z814 1),(R Z1658 u128 128),(R u52 Z2657 52),Z3759⟩⟩,⟨⟨⟨Z247,Z3940,Z247,Z247⟩,(R u71 Z1165 71),Z2025,(R u121 Z2944 121)⟩,⟨⟨Z499,Z4013,Z499,Z499⟩,(R (R Z1340 u82 82) u122 122),(R u37 Z2285 37),Z3324⟩,⟨⟨(R u71 Z736 71),Z4095,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1538,Z2439,Z3574⟩,⟨(R u50 Z884 50),(R (R Z1761 u66 66) u114 114),(R u101 Z2729 101),Z3835⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z3958,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1199,Z2060,(R u57 Z3106 57)⟩,⟨⟨Z577,Z4032,Z577,Z577⟩,Z1421,Z2340,Z3385⟩,⟨⟨Z769,Z4114,Z769,Z769⟩,Z1582,(R u57 (R u50 Z2497 50) 57),Z3645⟩,⟨(R Z969 u81 81),Z1851,Z2781,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3906,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1032,(R u101 Z1898 101),Z2839⟩,⟨⟨(R u1 Z401 1),Z3981,(R u1 Z401 1),(R u1 Z401 1)⟩,Z1231,Z2161,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z628,Z4055,Z628,Z628⟩,Z1441,Z2368,Z3456⟩,⟨⟨Z798,Z4158,Z798,Z798⟩,(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R Z2644 u113 113) u116 116),Z3719⟩⟩,⟨⟨⟨Z157,Z3926,Z157,Z157⟩,(R Z1123 u82 82),(R u101 Z1940 101),(R (R Z2911 u116 116) u128 128)⟩,⟨⟨Z465,Z3999,Z465,Z465⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2265,(R Z3258 u128 128)⟩,⟨⟨Z696,Z4076,Z696,Z696⟩,Z1499,Z2385,Z3531⟩,⟨(R u1 Z830 1),(R u37 (R u1 Z1677 1) 37),(R u52 (R u50 Z2661 50) 52),Z3764⟩⟩,⟨⟨⟨Z287,Z3944,Z287,Z287⟩,(R u71 Z1172 71),Z2031,(R u121 Z3029 121)⟩,⟨⟨(R u43 Z512 43),Z4017,(R u43 Z512 43),(R u43 Z512 43)⟩,(R (R (R Z1364 u28 28) u31 31) u59 59),(R u101 Z2304 101),Z3330⟩,⟨⟨(R u71 Z745 71),Z4099,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1542,(R (R Z2461 u44 44) u64 64),Z3589⟩,⟨Z922,Z1788,(R u50 Z2754 50),Z3858⟩⟩,⟨⟨⟨(R u7 Z341 7),Z3962,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1209,(R u57 Z2070 57),(R u57 Z3116 57)⟩,⟨⟨Z588,Z4036,Z588,Z588⟩,Z1425,Z2345,Z3412⟩,⟨⟨Z773,Z4124,Z773,Z773⟩,Z1586,(R u50 Z2547 50),Z3661⟩,⟨(R u52 Z974 52),Z1866,Z2794,Z3881⟩⟩⟩,⟨⟨⟨⟨Z88,Z3910,Z88,Z88⟩,Z1058,(R u37 Z1906 37),Z2855⟩,⟨⟨Z446,Z3985,Z446,Z446⟩,(R u57 Z1244 57),(R Z2168 u122 122),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨(R (R Z651 u69 69) u73 73),Z4061,(R (R Z651 u69 69) u73 73),(R (R Z651 u69 69) u73 73)⟩,Z1446,Z2372,Z3477⟩,⟨⟨Z802,Z4162,Z802,Z802⟩,Z1633,(R u52 (R u50 Z2649 50) 52),Z3743⟩⟩,⟨⟨⟨Z164,Z3932,Z164,Z164⟩,(R Z1128 u82 82),(R u37 (R u7 Z1971 7) 37),(R u57 Z2926 57)⟩,⟨⟨Z485,Z4003,Z485,Z485⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2269,(R Z3262 u128 128)⟩,⟨⟨Z702,Z4083,Z702,Z702⟩,Z1530,(R u43 Z2394 43),Z3551⟩,⟨(R u50 Z873 50),(R u101 (R u65 Z1703 65) 101),(R u52 Z2666 52),Z3786⟩⟩,⟨⟨⟨(R u7 Z303 7),Z3948,(R u7 Z303 7),(R u7 Z303 7)⟩,Z1183,Z2049,Z3052⟩,⟨⟨(R (R Z545 u73 73) u107 107),Z4021,(R (R Z545 u73 73) u107 107),(R (R Z545 u73 73) u107 107)⟩,Z1378,(R u101 Z2317 101),Z3339⟩,⟨⟨(R u71 Z751 71),Z4103,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1546,Z2474,Z3614⟩,⟨Z940,Z1819,(R u50 Z2764 50),Z3863⟩⟩,⟨⟨⟨(R u71 Z363 71),Z3966,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1215,(R u121 Z2096 121),(R u57 Z3124 57)⟩,⟨⟨Z593,Z4041,Z593,Z593⟩,Z1429,Z2349,Z3425⟩,⟨⟨Z777,Z4130,Z777,Z777⟩,Z1591,(R (R u50 Z2566 50) u58 58),Z3668⟩,⟨(R u52 Z989 52),(R Z1870 u116 116),(R Z2804 u114 114),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3914,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1077,(R u37 Z1913 37),Z2863⟩,⟨⟨Z454,Z3989,Z454,Z454⟩,(R u57 Z1251 57),(R (R (R u43 Z2193 43) u44 44) u59 59),(R Z3209 u122 122)⟩,⟨⟨(R Z675 u30 30),Z4065,(R Z675 u30 30),(R Z675 u30 30)⟩,(R Z1472 u30 30),Z2376,Z3503⟩,⟨⟨Z806,Z4166,Z806,Z806⟩,(R Z1654 u128 128),(R u52 Z2653 52),Z3754⟩⟩,⟨⟨⟨Z187,Z3936,Z187,Z187⟩,(R u7 Z1141 7),(R u101 (R u71 Z1997 71) 101),(R u121 Z2937 121)⟩,⟨⟨(R (R Z491 u66 66) u73 73),Z4007,(R (R Z491 u66 66) u73 73),(R (R Z491 u66 66) u73 73)⟩,(R (R Z1336 u82 82) u122 122),(R Z2274 u107 107),Z3319⟩,⟨⟨(R u7 Z714 7),Z4089,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1534,Z2418,Z3568⟩,⟨Z878,Z1727,(R u37 Z2706 37),Z3825⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3953,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1193,Z2055,(R (R Z3101 u122 122) u128 128)⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4027,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,Z1390,Z2330,Z3359⟩,⟨⟨Z762,Z4110,Z762,Z762⟩,Z1550,(R Z2486 u128 128),Z3618⟩,⟨Z952,Z1831,Z2768,Z3868⟩⟩,⟨⟨⟨(R u71 Z368 71),Z3971,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1221,Z2126,(R u121 Z3137 121)⟩,⟨⟨Z597,Z4047,Z597,Z597⟩,Z1433,Z2356,Z3434⟩,⟨⟨Z787,Z4136,Z787,Z787⟩,Z1597,Z2606,Z3696⟩,⟨(R (R Z1018 u82 82) u116 116),(R u37 Z1883 37),Z2815,Z3898⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
