import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1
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
private def s2296215 : Store4 := (node (node (node (node (node (lf 286739) (lf 128105521160357) (lf 16980353181) (lf 3449251)) (node (lf 1695903) (lf 12282388627) (lf 2056419) (lf 11544100904)) (node (lf 101715631349897) (lf 69823350956079) (lf 3195139) (lf 17046683727)) (node (lf 106113677910173) (lf 181425459019842) (lf 3522875) (lf 106113677910173))) (node (node (lf 11074084997) (lf 97318390292621) (lf 23623073824) (lf 11275395112)) (node (lf 82814444134824463330082835) (lf 11437512784544503480342) (lf 15638143161) (lf 1409103)) (node (lf 981871590655615122) (lf 140200686117039) (lf 3244301) (lf 981871590655615122)) (node (lf 12013838499) (lf 647239) (lf 3490121) (lf 12013838499))) (node (node (lf 1368199) (lf 11745452199) (lf 128108608643239) (lf 15436144742)) (node (lf 86321931657363) (lf 12416524441) (lf 16846119099) (lf 105565599039546)) (node (lf 8117414157133615939724) (lf 175926223028256) (lf 3522841) (lf 8117414157133615939724)) (node (lf 94569275629700) (lf 120960776290500) (lf 3277149) (lf 94569275629700))) (node (node (lf 756688309946753158) (lf 106114751766697) (lf 140203773485231) (lf 126454038577176)) (node (lf 84023517546408279781031942) (lf 139101174472891) (lf 14093884496544902398014) (lf 139650862661696)) (node (lf 1318945) (lf 1614019) (lf 3522857) (lf 1318945)) (node (lf 127005875298467) (lf 6376104027) (lf 3457383) (lf 127005875298467)))) (node (node (node (lf 1335429) (lf 8560118009301034123428) (lf 8523604059) (lf 3359103)) (node (lf 3288604689) (lf 20669939748) (lf 1859763) (lf 11274838056)) (node (lf 7969822190145161576596) (lf 69823216705583) (lf 3285391) (lf 17046683734)) (node (lf 106113677893777) (lf 1794255) (lf 3408193) (lf 106113677893777))) (node (node (lf 13221601413) (lf 846773498580123788) (lf 15772475619) (lf 12482723847)) (node (lf 12013723795) (lf 828762948696850582) (lf 15571026104) (lf 2064556)) (node (lf 15944730714125) (lf 140200551866551) (lf 3260687) (lf 15944730714125)) (node (lf 1351717) (lf 1827023) (lf 3244363) (lf 1351717))) (node (node (lf 1677795333) (lf 16040583343) (lf 1071984270166769830) (lf 17046757502)) (node (lf 10537345173) (lf 11585104749883086422042) (lf 140754468946140) (lf 13893058618)) (node (lf 4228112407) (lf 141300197744801) (lf 3490077) (lf 4228112407)) (node (lf 30239724216359) (lf 120960776175764) (lf 3408225) (lf 30239724216359))) (node (node (lf 95118293049477) (lf 864788446912512144) (lf 909361) (lf 11544002588)) (node (lf 819742003734659206) (lf 106115557073053) (lf 1153061709118554334) (lf 704579)) (node (lf 2214846489) (lf 1613893) (lf 3424565) (lf 2214846489)) (node (lf 1384489) (lf 6376087579) (lf 3342703) (lf 1384489)))) (node (node (node (lf 1335443) (lf 163830319898658) (lf 8523603999) (lf 3473791)) (node (lf 11879456909) (lf 20669825044) (lf 8523800663) (lf 11274993704)) (node (lf 1269787) (lf 96114251522628260181950494) (lf 3416479) (lf 1269787)) (node (lf 864779649745617040) (lf 1925339) (lf 3522881) (lf 864779649745617040))) (node (node (lf 7231862348606289805445) (lf 3288719403) (lf 811077) (lf 1597447)) (node (lf 1220629) (lf 106115288719513) (lf 8255135803) (lf 12214362166)) (node (lf 88521223397525) (lf 140200551833759) (lf 3522835) (lf 88521223397525)) (node (lf 335909) (lf 5839151123) (lf 3359063) (lf 335909))) (node (node (lf 2751668233) (lf 4362477615) (lf 16846282987) (lf 100065759117336)) (node (lf 1237015) (lf 7010609527555859234970) (lf 140754468700348) (lf 139650460008506)) (node (lf 10805829783) (lf 9445602264933595480224) (lf 3227943) (lf 10805829783)) (node (lf 56628540203047) (lf 52232641372183) (lf 3514795) (lf 56628540203047))) (node (node (lf 9961593105864873607174) (lf 417827) (lf 974899) (lf 10469531676)) (node (lf 10330320810210796666888) (lf 1564735) (lf 1148555359906676926) (lf 2064579)) (node (lf 35736342732817) (lf 1630279) (lf 3359031) (lf 35736342732817)) (node (lf 10920688686960707141640) (lf 1810525) (lf 3482023) (lf 10920688686960707141640)))) (node (node (node (lf 1409359877) (lf 102816082649251) (lf 23623090268) (lf 10201653272)) (node (lf 7674638256168252833928) (lf 11437260579116744491030) (lf 7986667575) (lf 12215222326)) (node (lf 10404368998033204142098) (lf 140200686117051) (lf 3547567) (lf 10404368998033204142098)) (node (lf 2886000675) (lf 13758931085) (lf 3375433) (lf 2886000675))) (node (node (lf 319495) (lf 7449468967) (lf 1892455) (lf 1105999)) (node (lf 1946361877) (lf 12416639129) (lf 16980598971) (lf 12214517814)) (node (lf 121508719763613) (lf 1581121) (lf 3408153) (lf 121508719763613)) (node (lf 95119098552453) (lf 14832836819) (lf 3539287) (lf 95119098552453))) (node (node (lf 92919001325701) (lf 4362477585) (lf 7449927727) (lf 13087473688)) (node (lf 47830836387863) (lf 9224218816401005428890) (lf 69826975096895) (lf 13893107776)) (node (lf 12819095707) (lf 565315) (lf 3408169) (lf 12819095707)) (node (lf 96218610196643) (lf 12618104422856248672278) (lf 3457381) (lf 96218610196643))) (node (node (lf 1695889) (lf 3959840803) (lf 811091) (lf 10469687324)) (node (lf 1261025489527668744) (lf 69823350956091) (lf 17249050817) (lf 1695830)) (node (lf 2214797329) (lf 4765294601) (lf 3506487) (lf 2214797329)) (node (lf 128104447402149) (lf 14832853149) (lf 3391859) (lf 128104447402149))))) (node (node (node (node (lf 9518817198302440767492) (lf 128104447385737) (lf 139103053652125) (lf 3187075)) (node (lf 1695919) (lf 12550824099) (lf 2056403) (lf 100066832859176)) (node (lf 119307817394313) (lf 69823350956063) (lf 3227907) (lf 17047347326)) (node (lf 106113677910169) (lf 1695949) (lf 3277119) (lf 106113677910169))) (node (node (lf 13221568645) (lf 103915460059301) (lf 1859683) (lf 1409159)) (node (lf 10134659219) (lf 105015777091735) (lf 17181769944) (lf 1695916)) (node (lf 981886983952621714) (lf 140200686117023) (lf 3162383) (lf 981886983952621714)) (node (lf 15235063971) (lf 778319) (lf 3539273) (lf 15235063971))) (node (node (lf 1630343) (lf 12819226795) (lf 131407277777063) (lf 2064391)) (node (lf 10268876947) (lf 864792845495894168) (lf 141304224768221) (lf 12482797626)) (node (lf 8117414155484147122316) (lf 1441187619047604256) (lf 3277083) (lf 8117414155484147122316)) (node (lf 1368103) (lf 120960776290452) (lf 3318163) (lf 1368103))) (node (node (lf 147335631970308) (lf 97318390276241) (lf 140203773452463) (lf 16912678936)) (node (lf 100615582834835) (lf 103916399599773) (lf 14093884496544365527102) (lf 1695811)) (node (lf 35736342749213) (lf 1630403) (lf 3309867) (lf 35736342749213)) (node (lf 127005875364007) (lf 6241869907) (lf 3506535) (lf 127005875364007)))) (node (node (node (lf 1597573) (lf 8560118005452542083208) (lf 6376087583) (lf 3383707)) (node (lf 10035244966473436856328) (lf 20669939732) (lf 1728691) (lf 13087604776)) (node (lf 7969822186296669536392) (lf 69823216705567) (lf 3293443) (lf 16913317990)) (node (lf 106113677861009) (lf 1925327) (lf 3440961) (lf 106113677861009))) (node (node (lf 11074183301) (lf 846771849111306380) (lf 15504007331) (lf 12483354682)) (node (lf 14161207443) (lf 855785096552431766) (lf 2056315) (lf 17047060606)) (node (lf 51129505521685) (lf 140200551866543) (lf 3293455) (lf 51129505521685)) (node (lf 2751766563) (lf 1958095) (lf 3260747) (lf 2751766563))) (node (node (lf 22541666230281) (lf 1450033) (lf 1071983720075411622) (lf 85772107743256)) (node (lf 10268876933) (lf 105015911211163) (lf 140754468946108) (lf 12482953274)) (node (lf 6375596055) (lf 7121298999747529801888) (lf 3440927) (lf 6375596055)) (node (lf 56628003282983) (lf 52232641470487) (lf 3440993) (lf 56628003282983))) (node (node (lf 112711552966797) (lf 1466419) (lf 24696963120) (lf 100066027552796)) (node (lf 1253401) (lf 139101174472877) (lf 1153061709118554302) (lf 1597526)) (node (lf 4362346527) (lf 565253) (lf 3473717) (lf 4362346527)) (node (lf 26940786663433) (lf 104576584825608357357961242) (lf 3375473) (lf 26940786663433)))) (node (node (node (lf 1597587) (lf 102816082665643) (lf 52232909938719) (lf 3506559)) (node (lf 10805715081) (lf 1499191) (lf 8523800631) (lf 126455112319016)) (node (lf 32437673631771) (lf 106115691405495) (lf 3449251) (lf 32437673631771)) (node (lf 864779649611399312) (lf 1053962173398220994) (lf 3547567) (lf 864779649611399312))) (node (node (lf 1105927) (lf 3288719399) (lf 811045) (lf 1105987)) (node (lf 15944596496403) (lf 12953526455) (lf 17114833147) (lf 13087719478)) (node (lf 88521223397517) (lf 7084410014100092207262) (lf 3178773) (lf 88521223397517)) (node (lf 2751766533) (lf 1794259) (lf 3424599) (lf 2751766533))) (node (node (lf 79790579942186610048679940) (lf 35737416572945) (lf 1126030764498763946) (lf 102264782405656)) (node (lf 30238247673875) (lf 9224227824150620029098) (lf 2089087) (lf 12885450816)) (node (lf 12819112095) (lf 9445602264933327044768) (lf 3260711) (lf 12819112095)) (node (lf 88858040197222780681601030) (lf 65427317907479) (lf 3539297) (lf 88858040197222780681601030))) (node (node (lf 1187975) (lf 417811) (lf 1007715) (lf 13087506460)) (node (lf 1261025489527685140) (lf 35738356244535) (lf 17249067261) (lf 17046683715)) (node (lf 2214830097) (lf 6912925767) (lf 3408183) (lf 2214830097)) (node (lf 1333088032240467976) (lf 6241869853) (lf 3506545) (lf 1333088032240467976)))) (node (node (node (lf 2483200005) (lf 1053937981860438178) (lf 193520355475488) (lf 10469212167)) (node (lf 1543675923) (lf 11437512784544503578662) (lf 17248887001) (lf 12483657786)) (node (lf 102815008792731) (lf 106115691372719) (lf 3383707) (lf 102815008792731)) (node (lf 87650737709102135901454371) (lf 14832738445) (lf 3408201) (lf 87650737709102135901454371))) (node (node (lf 581639) (lf 11879702699) (lf 13208400242012121219142) (lf 1695879)) (node (lf 1677893637) (lf 106115288604825) (lf 17114816747) (lf 126456051843126)) (node (lf 6936696433977169445004) (lf 35738356162593) (lf 3424537) (lf 6936696433977169445004)) (node (lf 94569275629730) (lf 14832787605) (lf 3391835) (lf 94569275629730))) (node (node (lf 92919001391241) (lf 97318524526761) (lf 8523735087) (lf 10201194520)) (node (lf 47832447000599) (lf 9224227823600260169882) (lf 69826438225983) (lf 12885606464)) (node (lf 12819095703) (lf 581699) (lf 3424553) (lf 12819095703)) (node (lf 100616656707747) (lf 12618104419007622332438) (lf 3359079) (lf 100616656707747))) (node (node (lf 1302663) (lf 3959840787) (lf 811059) (lf 126454307012636)) (node (lf 84122774184073) (lf 35738356211759) (lf 141304291885248) (lf 15436734566)) (node (lf 4362346521) (lf 22012280900) (lf 3522871) (lf 4362346521)) (node (lf 128104984289447) (lf 139103053766813) (lf 3424627) (lf 128104984289447))))) (node (node (node (node (lf 1106053) (lf 128104984289417) (lf 1826911) (lf 3219847)) (node (lf 927837191354318982) (lf 12550824083) (lf 2056371) (lf 102265856147496)) (node (lf 6789122479188201341064) (lf 34638576148527) (lf 3252619) (lf 15435874390)) (node (lf 88521223381137) (lf 1794253) (lf 3350935) (lf 88521223381137))) (node (node (lf 10000375941) (lf 6936768500368374268044) (lf 843875) (lf 12214255623)) (node (lf 12013707411) (lf 855785096552530086) (lf 17181769912) (lf 1409110)) (node (lf 1286173) (lf 105015911309487) (lf 3211535) (lf 1286173)) (node (lf 11476983971) (lf 909391) (lf 3162443) (lf 11476983971))) (node (node (lf 1122313) (lf 12819226791) (lf 1071984270166999238) (lf 2064519)) (node (lf 10537312403) (lf 11585104751532957909034) (lf 141304224768189) (lf 13087752250)) (node (lf 8117414157133615890572) (lf 1441187619047604256) (lf 3375389) (lf 8117414157133615890572)) (node (lf 30239321546787) (lf 118761350267028) (lf 3342687) (lf 30239321546787))) (node (node (lf 95117487743109) (lf 106114751766673) (lf 1076488969238724782) (lf 139648178307096)) (node (lf 100615985504407) (lf 139100906021037) (lf 14093884494345342271550) (lf 1597519)) (node (lf 2214846493) (lf 1728707) (lf 3375413) (lf 2214846493)) (node (lf 6715398561535624495238) (lf 6241869851) (lf 3539303) (lf 6715398561535624495238)))) (node (node (node (lf 1204359) (lf 8560118009301034123400) (lf 8523604055) (lf 3408255)) (node (lf 9731940489) (lf 169328146415636) (lf 137454121795762) (lf 11274936360)) (node (lf 7969822190145161576584) (lf 69823216672815) (lf 3326211) (lf 139653412798566)) (node (lf 864779649745649816) (lf 1794243) (lf 3473729) (lf 864779649745649816))) (node (node (lf 13221666949) (lf 846773498580074636) (lf 15772442787) (lf 12885426183)) (node (lf 14161240211) (lf 855784546461073558) (lf 8523833435) (lf 102266795671606)) (node (lf 10478164982626875818004) (lf 140200551866527) (lf 3326223) (lf 10478164982626875818004)) (node (lf 303139) (lf 1728595) (lf 3293515) (lf 303139))) (node (node (lf 1677860873) (lf 35737416622121) (lf 15638257833) (lf 92369177608216)) (node (lf 10537312389) (lf 138001528610971) (lf 1153060609606779068) (lf 126456320278586)) (node (lf 86441664369572614550798358) (lf 9445602264933595545776) (lf 3359011) (lf 86441664369572614550798358)) (node (lf 56628540153895) (lf 47834326425623) (lf 3473761) (lf 56628540153895))) (node (node (lf 918820095555379332) (lf 450611) (lf 1007735) (lf 102265050841116)) (node (lf 13745439023113) (lf 139101174472861) (lf 1153061709118423230) (lf 15436636262)) (node (lf 35736342732825) (lf 13758931077) (lf 3506485) (lf 35736342732825)) (node (lf 10920688686960707141640) (lf 14967087323) (lf 3441009) (lf 10920688686960707141640)))) (node (node (node (lf 1597603) (lf 102815948431523) (lf 105785658223678075989245982) (lf 3539327)) (node (lf 11879456905) (lf 34638307581975) (lf 7986798679) (lf 16912810024)) (node (lf 32437539397651) (lf 106115691405487) (lf 3482023) (lf 32437539397651)) (node (lf 2617548835) (lf 14832771277) (lf 3227975) (lf 2617548835))) (node (node (lf 73735) (lf 4228259887) (lf 565285) (lf 1597575)) (node (lf 1677893651) (lf 101717107875993) (lf 16980599019) (lf 12214460470)) (node (lf 121506840682651) (lf 9371810785588751483038) (lf 3211543) (lf 121506840682651)) (node (lf 303109) (lf 1728659) (lf 3473751) (lf 303109))) (node (node (lf 84122371432581) (lf 4362477609) (lf 1957999) (lf 105563317338136)) (node (lf 47830433718291) (lf 9224227824150620029082) (lf 69827243663455) (lf 13087801408)) (node (lf 14966595743) (lf 9445602263833815416992) (lf 3309863) (lf 14966595743)) (node (lf 88859811084653856798556166) (lf 65426780905495) (lf 3391845) (lf 88859811084653856798556166))) (node (node (lf 1302673) (lf 3959873587) (lf 1007699) (lf 10469629980)) (node (lf 1261021641035644936) (lf 35738356244527) (lf 141304359002305) (lf 17047249022)) (node (lf 4362346525) (lf 98531217821735768159698950) (lf 3424567) (lf 4362346525)) (node (lf 1333091880732508168) (lf 191321265094684) (lf 3539313) (lf 1333091880732508168)))) (node (node (node (lf 9463472261) (lf 1053944579064422562) (lf 193520355475488) (lf 10470088732)) (node (lf 5570207763) (lf 11437512784544503578646) (lf 17248886969) (lf 12886310976)) (node (lf 102814874558611) (lf 106115691372703) (lf 3178761) (lf 102814874558611)) (node (lf 11208532131) (lf 990906280989720716) (lf 3424585) (lf 11208532131))) (node (node (lf 1122439) (lf 12819243183) (lf 13208400242012121219110) (lf 704519)) (node (lf 1946329093) (lf 12953526441) (lf 17114816699) (lf 16912924726)) (node (lf 8117288054694580748428) (lf 1441187619047604256) (lf 3473689) (lf 8117288054694580748428)) (node (lf 92370051022980) (lf 14832836757) (lf 3178845) (lf 92370051022980))) (node (node (lf 684626317392527492) (lf 106114751783085) (lf 13503584176538181550126) (lf 13892780056)) (node (lf 47832446984211) (lf 106115557187757) (lf 14093884496544902529118) (lf 126456722931776)) (node (lf 14966579351) (lf 680003) (lf 3457321) (lf 14966579351)) (node (lf 100617059377319) (lf 12618104422856248573974) (lf 3408231) (lf 100617059377319))) (node (node (lf 1433735) (lf 12550856883) (lf 679987) (lf 16912711708)) (node (lf 88520954912905) (lf 35738356211743) (lf 3162371) (lf 2064463)) (node (lf 4362346513) (lf 22012280840) (lf 3359035) (lf 4362346513)) (node (lf 101716168335497) (lf 16980353229) (lf 3506547) (lf 101716168335497))))) (node (node (node (node (lf 1204357) (lf 6789194545579406164104) (lf 6376087639) (lf 3416479)) (node (lf 1187857) (lf 169328146415636) (lf 1859795) (lf 105564391079976)) (node (lf 7969714099905612644488) (lf 69823216705591) (lf 3260675) (lf 2064470)) (node (lf 106113677893785) (lf 1925325) (lf 3375425) (lf 106113677893785))) (node (node (lf 11074117765) (lf 846773498580123812) (lf 811043) (lf 12214919222)) (node (lf 10403111059) (lf 855785096552530070) (lf 17181638840) (lf 15436447846)) (node (lf 18143888236565) (lf 105015911309471) (lf 3244303) (lf 18143888236565)) (node (lf 8338730055520019054755) (lf 1695943) (lf 3195211) (lf 8338730055520019054755))) (node (node (lf 22541666164741) (lf 16040452263) (lf 1044962122311188646) (lf 17046683655)) (node (lf 86321931657349) (lf 11585104751532957909018) (lf 141304224522429) (lf 12482895930)) (node (lf 4228128799) (lf 175926222913568) (lf 3440925) (lf 4228128799)) (node (lf 56627600613411) (lf 120960373522580) (lf 3375457) (lf 56627600613411))) (node (node (lf 95118293082253) (lf 106114751733905) (lf 1144045712696787118) (lf 92369446043676)) (node (lf 711652314142883974) (lf 139100906021021) (lf 141304358887615) (lf 1695939)) (node (lf 35736342749209) (lf 1859779) (lf 3391797) (lf 35736342749209)) (node (lf 8486285992611741450374) (lf 6376087635) (lf 3285391) (lf 8486285992611741450374)))) (node (node (node (lf 1335431) (lf 1400875) (lf 6376054815) (lf 3441023)) (node (lf 10805715085) (lf 169328146415636) (lf 8523800679) (lf 13892911144)) (node (lf 7969822190145161560200) (lf 69823216672799) (lf 3350935) (lf 17047715966)) (node (lf 864779649745649808) (lf 1925315) (lf 3506497) (lf 864779649745649808))) (node (node (lf 13221798021) (lf 1433647) (lf 1053968771877191842) (lf 12886007872)) (node (lf 7748434236364146507923) (lf 106115288719529) (lf 8523833403) (lf 105565330604086)) (node (lf 10478164982626875768844) (lf 140200551833775) (lf 3457297) (lf 10478164982626875768844)) (node (lf 2751766533) (lf 6107619411) (lf 3342667) (lf 2751766533))) (node (node (lf 2751602697) (lf 3288719401) (lf 15638249640) (lf 11543969816)) (node (lf 702645114753925252) (lf 102816351084699) (lf 139104999932092) (lf 16912957498)) (node (lf 10805829787) (lf 9445602264933595545760) (lf 3211559) (lf 10805829787)) (node (lf 56628540137507) (lf 65427317907527) (lf 3490145) (lf 56628540137507))) (node (node (lf 918828891648401540) (lf 483379) (lf 974947) (lf 105563585773596)) (node (lf 18143619768329) (lf 139100905906333) (lf 1153061708313116862) (lf 2064451)) (node (lf 2214830105) (lf 112163408068740) (lf 3522869) (lf 2214830105)) (node (lf 1333091880732508196) (lf 14832853147) (lf 3457393) (lf 1333091880732508196)))) (node (node (node (lf 873787397950718084) (lf 129205167038635) (lf 122610177917086) (lf 10200743943)) (node (lf 11879587985) (lf 65425170161703) (lf 7986798647) (lf 139649252048936)) (node (lf 50031738724379) (lf 106115691405471) (lf 3514795) (lf 50031738724379)) (node (lf 2885984291) (lf 14832738501) (lf 3342663) (lf 2885984291))) (node (node (lf 188423) (lf 7449485359) (lf 195719646969892) (lf 1695751)) (node (lf 1946329107) (lf 12416639145) (lf 16980599003) (lf 13893025846)) (node (lf 121506572230805) (lf 9371810785588483047582) (lf 3375385) (lf 121506572230805)) (node (lf 95119098552483) (lf 14698569875) (lf 3490135) (lf 95119098552483))) (node (node (lf 92918464454789) (lf 3288670225) (lf 8523735143) (lf 10201096216)) (node (lf 30238650343447) (lf 9224227824150619963546) (lf 69826975227967) (lf 12885549120)) (node (lf 10671579287) (lf 1597507) (lf 3375401) (lf 10671579287)) (node (lf 88859811120685952352403462) (lf 12618104422856248672326) (lf 3424613) (lf 88859811120685952352403462))) (node (node (lf 1433745) (lf 3691405331) (lf 1007667) (lf 13892812828)) (node (lf 1261025489527685128) (lf 35738356244511) (lf 17249067201) (lf 704591)) (node (lf 35736342700049) (lf 113263053914246) (lf 3473719) (lf 35736342700049)) (node (lf 1333091880732491784) (lf 16980353243) (lf 3359091) (lf 1333091880732491784)))) (node (node (node (lf 10000343173) (lf 97318390292645) (lf 23623090208) (lf 11274616839)) (node (lf 1812127763) (lf 11437512780695877238806) (lf 17248755897) (lf 1597612)) (node (lf 120409073885339) (lf 140200686117047) (lf 3227913) (lf 120409073885339)) (node (lf 11476967587) (lf 1695823) (lf 3457353) (lf 11476967587))) (node (node (lf 1237127) (lf 16040468655) (lf 13208400238163494748198) (lf 1106006)) (node (lf 10182728842672787832836) (lf 12953526425) (lf 16846250171) (lf 139650191573046)) (node (lf 8117414157133615939732) (lf 175926223028272) (lf 3490073) (lf 8117414157133615939732)) (node (lf 94569074278532) (lf 14564237461) (lf 3195229) (lf 94569074278532))) (node (node (lf 756683911430455428) (lf 106114751783081) (lf 140203773485287) (lf 10201251864)) (node (lf 47832447049751) (lf 106115557187741) (lf 14093884496544902529086) (lf 16913006656)) (node (lf 14966841503) (lf 811075) (lf 3506473) (lf 14966841503)) (node (lf 127005875314855) (lf 1777817) (lf 3424615) (lf 127005875314855))) (node (node (lf 1433759) (lf 12282388643) (lf 13651140118577370775602) (lf 139648446742556)) (node (lf 119309428007061) (lf 69823350956087) (lf 3187075) (lf 2064591)) (node (lf 88521357631641) (lf 22012264456) (lf 3391803) (lf 88521357631641)) (node (lf 128104447402121) (lf 14832738461) (lf 3252619) (lf 128104447402121))))))
set_option maxRecDepth 524288 in
private def p2296215 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x58402284210b9618042ce84a9089a0df438683730e111f2e05c87708b5f16bc1c047b189f6129a3c9c1b103ed1e0e07b87b1068d1dc607c876d8e5e0a2a3b3c26b04da1f2a38cc26d053d17de20083c283fb0a9c0fe82ac848b0aa415382450ee1166e13682888aff035c069812e8acf06c42aec26d051915063b6855c8a77076c3aa451b81b6126414e451986e610fa288c26504ba02121fdc6010a750f2e259828709f21b8425c86d10dea1c0c3c983cb07320db413780b1098a192414585650ace146c288857d0a7216241fd86650192030c33f80170f7e092c12a86ab0d2e06dc11643fb82f603cc1a380d10f990f2e25984b90da209bc05882870e0612d437a87190c9212ac24183c109f20f7c24d86e10cca0ddc384817b0f760a2c38685650ace109424a83ca877f14642a0428789660a1c34b87e5089a1c343c1866507f61c0c25a86f50e321e4c25c86d1095617dc1b483bf0e120dcc1bd859b0a2215fa1dfc3bf094e0adc15e87df0d7e1b842b382f30a2216241a045f789661bd438182870d2e1f94226870d084a12d425c86d104de1e0c33283fb0e3212ac24183c701621c2424a828b0aca159c1e5c51b0a2217dc29c85c908fe03cc1e5841e8a4b1494038428789661e0c33283fb09721b4414384b30dea1c0c3b387830cca02e433f82ef0d550a1e028826f03620a1c3f3c72f01f11f962598709094a1e0c33283fb09721b4415b82bd0d7e1b843f1c27505e6036c24c829d0fc315c428d858706811e0e25987830fb21b823eec42508751f6615f87228f0712e425986d107f61edc34b81b109ca159c39182b90a221afc2c482550f051ede160872287f712cc1fd86650f6e1c8a1fdc4b3096a1c0c37a816f02f619fc1fd86e08f6f12cc3ec869705820af43ee457f84de159c2bf828b051202e40d487b68fbf02c439347d989661f6435f82b309661f6435f82b90fbb19940bd86e08fb307a425982930fb219943ee867f02ea0afc37047dd89661bd438184b50e32120c3edc0c907be0f0a3ecc4b30e0612d437a80eb0fb205bc33f47d987f60b0a3ebc06b0455145628a855c8fab077c15245058a0a07da3e9c6010ab51d3e3a784208a0b14142ad45a98b520e023e8c17b04aa01440fb87cf81f215742f8853c8f7712d425984810f751f36255824b04aa1a5c35587cd058a0d041078175045201ac33f47cd890a0bc417987cb8d7e0adc15347b78d561edc33f47b3814e1eca1fdc3fb05da13423e4c2b905491f1e12a83468f8b05bc3e047c384aa1e1a3e0c05101f11efe0ba83468f7b0bac27c84d08f77111c222824708cd1ede17787b68f7301ac0a247b780d6050c1158111041e0b222d5c1db054914261c085090b551ed6035822c860b0724182829a843b09040d2821c8f67055c091453f8ba214fa19ec33d0f63141429d474785ca085c1154583892e073414d453388ee11c43a3452987ee1ec227ec60b0b61070613e831305a906ee0dd800903810fbe1f78120862301c418885290bce160a05fc003017e13f430185328f630ecc1e347af81ca02123d6c2ff067d1826304860b0ac91eae228848c8b4b025c11f808489ff13fc2d283808f53115c206846c89cb09bc14444e38c0a14020c9c49305fe115c201418d831a01d40c9446d89ca11b427147a7895e0b123d2c47108ee13823d1c493060e0a723d0c549010a046c19382d48a93084c2a4479f89ea1d423b1c11d0ec5169e2d383808a930c9416945178a2e1522196c4f309990cae195832d01091e7610a82d88eef12e425e870e862b0c543bb479b881a13823c4c14f05aa0b640a987888f330b9c266479786520a9a3cac0c9020d1e4e25a84b707251e4620082ed09991e3e27c84a48eb71d6c2ed478b87be1e2a3c6c4f309451e2e064810a8f13090c04245d9886e176428a856b05211e1e1a3876505211d2e2b385110e951e1625984c88f070bcc19e4781897a0b6a3bfc3ed09911df60ed827f05511dee27c84a68ef30c7c2754777862e02123bac1dd06360aaa3b9c23d0ee3054c042476f84be0774106476d8a2a15aa3b5c25f0109175630385d48ed30ecc1e147678996134425a87188ecb1c5c2c44763876a02ba2ebc6010bad1b16362862b002d154e2f385528e8f1d1c19f476189ba1d142e3475f853e1d7629085568eb7182c2f54759860e13823abc0710702149430285a68eab0a94154815b01cd1d4e20084cc8ea312cc265474f8b1e173e2e885ce8e9b0f7c254474b8b120d1a3a4c7450bd51d1e26f87338e6618222efc6010bbd15ee28c857a8e8b182c3044743897212323a0c51b0b620f6239fc16d068d1cf620084ce8e77183c2bac6010ae91ce61ec87378c1e16ce30085b28e6b0ecc24647338c16161a398c28b0adf14642b7472f8ace181c29c472d8bee11fa296c5970a1f01c4287852c8e5706c4144472982f60d02393c26f05151c9615c872387be129a390c60b0bb51c7e2c385218c1615c2282c6010b1504be00180710a0218142924063825e04b403181150a42140e00185050a051c762f885d88e3709b414545918a32164238cc3f707fa0e4a2b4c0030702140c2ff85a88a27144c2b447178c0e159a38ac2e3059608a21c7c38f002d100e0e6843d08f60a6a1fdc3fb08060e4a389c1d108b210f2388c0df081e0bf41ec847d0539106e1f984070835) (q (ReplayFast.packedGroup 6 0x10441344309895e0c24295c45b09bd0fa63478840823314ac30740d3895e124c17982750682161c290857d0e8a1e8c14d87a7058e20fc27084df01a6035c11c819907d204640ea85530a8521060058015002616da41fc2f91019205640a846a907b152c235483b88ae123c26e42698616138203fc07f00ea09a241cc765051120de178845509d520d605c816d105120ce2c48717106306c4272482f85660d541a7831d0a2120b615984a48ffb1b643fe482b88961bea378c00b0de120a63a58726904f1d941a0482580a21e4a411c3010606142a3e7c7cf0f2520860bd8346903f12bc17c879a903b0a94154815b0146039a40dc6b7002a002c00985e690330f6440bc4fd0a6d20562e785f2902712bc3cd480d895e2032408c79b0d711cde26e873707ad1cce25782f9067e1ccc406480f8b9e10823cdc4910f352036247845709bd202e1bb84469013109421f46c580161b12403c40908221d5a402c04b02f203e2401c05103ed200605c87c48b4f002c2d347ff89f213cc37047fd802a004c00585e08ff715842d147f98f420df23fbc4930392116c14d873b09bd1fd605c828a8fe70a2c38b85890e511f9612a833e8f4314bc29e478980061e062b182108b4f004c00a85a68deb09541a246c5802a004c36246f1802a004c2df46ed80a20df2372c1c90dc91bae17886e7880a13b2372c1c50afd14b61d0852d06e91b56249829a8d67117c222469f82ae029c074468b89060f0a339c50f0b8916161ab8585025d196618982dd05620d2c28880e50fe518e610a87e5002918d613e83290f010e361428283071918ce13882730a050e6e1cd822907320f1a132c27d065212f4169425d85ba09741328315010a18c608d82d08c3b0a0c16c460b89060f12303c48b078d18160d886668c0709b414e460184da0a6a2ffc361078d16b610982150b5a02122fec02900d917ee36c821700161b6410a8217002617822fcc2e30f4117c603d8788802f191400b45ef8c3217c22f3c6270bdd178631785e68ba318fc2f045c38c8217422dfc61d0b8516ee32485be8b6f18842dd45a78c4616da1c9c63b0725161631c85a6806700cc2c2436380860d8a1abc63306ad0dde1d383768b5b18ec2d6437587420d6c1ba43938c6a0e4a00ac0150725002e00583928027004c1c940178de2005a2f8c659002d17be35980168bcf1b5400b45e18dd6005a2e8c6ed002d170e33980168b7f1bd400b45bb8d16005a2dbc69f002d16b637380168b4f1b9400b45858c62005a1c6c38d002d0d8e1b1801686af0d5c00b436586ca005a1b0c361002d0d9e1b380168a1b161428643818b860e02038c5c300e1000e2e180028a0f179c28345518bfe15422cac5ff0b29168630285a68a03181428045938c0a16fa291c6030a4502862c980a08ac3164c2b0452b8c0214aa2cec6010b39149e303852687d7181c1f5459f8ba216da2a6c5d10b41022e2f8808a8a9717c42f745318be21782297c5f10b3d066e305819a88ff17f423f452b8bf611fa293c5f908fd0fae2dd83ea870316b41c0419b8a9a066a0a6c54b0299028629880a0811714bc04540718a5601c2291c52300e1142e29380708007142c00145078a0e000a286c50d000515fe01b857e8f4309f43d0471189321c423c4c0810f111fce13e82a68e27125c389454984fa15223d1c2750f451dbe157876e83af00e40eb41d38072074a0eac03903a911761d2845c882b0e8c20a4053806a014a1bac03b06e9038601b80e08fe30ca43f845a58756169202fc03d00bd017601e805c81cf00fc07340e9807e03a20f3c04103cd11961d5846483cb01040f2436f86c20dba233c3ab08cd10be1b3842e882f0ea420b437786c60dda29ac4250879138e00184e30a691fc625e84f08a03140400147ef80ae081a3f6c40509e116062c985808afb182c2be4773812e1dca3f5c47b05191cb6305872c8fd3085416947e5897e0b4a3efc48509d90e6e1cd82288f9b114427681dd090a0a923bac1b9040d07f636481fc8ecf09f425f821705a5176e0d8864c8b63117c27542d788aa11aa168c2d7090a0b422c1c26d0b0515c6368840d0d95156e1d583a708910c6e18e831b0109147e02080430891114627784ed0756121422882a503be11920fec62b010906360db82150449054e137828e829f0ebc20383d68273019c0c28144820703441ed41018bfe147a030c4fd0b31007e1578774803b058402280610ab601840c6815302a200740818101095207fc22682ab0e1a125c35f401d80c2192400f818d08e2053c0498161008a199402e801d02721dc405c867f0bb6050a09cc04502c201840c684710c92007c332809300ba008c0a981510ee202e433f8139078e122c0fe80fd8e12126435f406182a6192437081810cfe024c0c180610cca05440b080450ae1007e049801f01fa01722b8c0b90ece1dc20c6c709008a054c2d8866506720634049864900ba007c011815100c21d9c00e85710d7e07f424585db078d15c60a7816101b603dc29b860b0ae20a7417986d10bb6050c17186aa8bb7100438745b182c201142d8855b8d2e09541a3858b0c02156c3c945b1820203f4081815302a2058402287cd09521134386842507920f0c1b4848b075a0dfc0fe87090b32168435f83730c1617442d885db0b1e0f6c21f829506811f361f881010206) (ReplayFast.packedGroup 6 0x1b2c2b887490d0a09542ba86ad0572194c0bd84768aeb1b4436585710e921a1412a84910c560ddc31486c30d8e0bfc336889d0aea1b3430081c308921f6e22a852a8e93124416082b70ca61ab40bd80db05fe107c301857b0ba519b62c5860f068a11b43cd816b02fa116c44f44db8af215d42cf860f10f911de431834688671b14219849b10f61b0427986d109b611dc0bd83df0ca51656180845b04a214ae3a4846c88ef107c2e385d30a421d142b0847708aa115c3668595038614ac34282550bdb06c40f745958c560ddc224452b8386077c356849305fe1e9414d4477883e174c2c884770b8e1d143d6846d060618a436186c711421b2a26dc6c509e615c226ac37b08761c842cc4477860209441a2443389aa1b14279887b0d8212a436888150d9a1134342825509b610cc0be804f083e174c2e585610b3a07dc21a837e88671b1427986d110f61b0425484d5102a1b34226868509b610cc2e4841f083205d41f8866d0d360bbc26784830fb510ce43d86c10d8a13cc368862909aa1b1c41184a9102a1b34226868508ee136c29584d704aa0c0438b85d5086612a440a86cd089a1a1431486c3036210dc144836b0c6510ce2a8859508f2109c218843303ae07bc2ab855f09fa15342e7837b06fe107c1ba804500a205841ec865301a20432295c25506020c0c31486c30d8e11ac29587ad0bda17cc411859d0b9e165420f816102f605d4329866d10fe0dd4450c89f0889136e12a83010c521b0c36384db08d617d42b08807009e1e4a40ac6c509e61b4443d86c109aa15c4247845706020c0c31486c30d8e14ac26e84ad0eae1eb60be8259102914ae30986110b9e152c20f833b08d5135636284f309521b4426a8685089a1b34247889c89ab21ec36086c504aa13cc36886290d861b1c29587ad08ae116c45083450b16163c2ce85cf0842107c1f0840d09aa201a450c6c509e621ec36086d10a561eb422b845b04aa18a436186c702c205ac0bd817502fa194c336850b0b2a0cfc2c5859d10fe0dd43cd889f895a1d5a43fc37d008a2116064810e8f5b2284368452b84aa18542c8833e88ef1b14279887b0d8212a4368889f08721134342825508ee18542c887ac88ef095436882ff092618a436186c71146116c23b85210b0e0d140b5817d100e21143ab447784aa0bfc24986290d861b1c23b84e10f361044204852b10fe0344301452b8926168c29584d58b52013c2ca837506f911de22d825505fe124c31486c30d8e11dc26a84ad053a034443f85d3083e05ac0be875690ff16442b7887f068a194c0b081090162159a451c6d105fe22862b8846c913f1b1427986d10d9a21ec36082ff0926227636884570d9615c43d483730c2618442cf853111370f5c44cc4790875225e214848c912b032c1e280230215223e1fb83c28f8b02e43e2488b8e4210ea43ec3d908ea1e6a1b8c37107b91b1644b86c50e46194a362c87b0d8205ec44b887d0d0a2234366888b0d36094412c86290d8e1b1436582ef112a12541b9866d01722264207840d111e0c441f8874f0681226620f85c70ba613f42b783d708fa0a2a447c40d111d225e34d887d0d0a0b0432982b70d5a1b2c44ac26d10f61b040bd80db0d8a0bbc3368893817222463b680f2911f0a1c264488b90fa1a1444587b70ca5223622684a491171b2c43d86c102f621f4342888b0d5a0adc252844d0d9a109424a83730eb6115422b86d1050e21923adc75b08d5222e43d86c102f6126406d888b05e20bfc368828709da219420284551029222e1a2871f0c05205640a841e90cb13a4275840505e22192444c40509d1221e3b2828a90fb1b1443d86c110fa1ab412a869b05de19b43a5c88502ea1d2a442c26d0e551f6e0bd81750ca61f6c3364881896e0fdc266487d910221f2441c40d0831220643d86c102f6095436283470b121c5c34d82ef0cda06c405c829090ff05ec1a2487d8e4a194a43dc4f910f61b123adc75b08751f16148872f0f8921ee175869a908f15bc14845df8876178c2ef859f0c1e0f5c23a84448ed70af443d8847063606043b5834c90f7062413383548d9303d429c87170acd1b1626584d1096a1b241fb86c490f312cc246487782de03ca43ac59f0bc521ce27984ea90e313cc253486f84aa200a282c505068d1b161fe86c485b70b6c16982df024121b617e886b82d60d02434c161021d21862a5858c8483090443047e985061fa2433c285023a0b52432c34510c7154c2c74861834a086a42fc2b3094d217613682ff0539216e21c844e90b314c42bb40a9815203a2305c60b072e1a2a3d7c2b106360a9415381e30f5d215e1d783b10ad1104e1ed83dd0762140c209485584fe0a041b044138b52104c285485387f6172a222c491081a1372123c447088a091c0f247498e9211aa3b0c76108311cfe12a873e90a30c1c13a88130e76146a423c2b306360d3a13cc279084e149a182c2750609168623c843e8a571684423852b0ead09361268301067d035e0b480d701ed06ce27e83da808f011c0d981f683eb07dc0ca81f4909f1bfc00a800b0026005a426c2f90fc9212e25a84b70ff9212612a869c908f0c3c1868524908b12b4270484382ea0d02420c037006a03da2a9c5cf083d150e1d1841e82cf059c17b834089c7093417a833e81c3138c070435f86ba0d7c3964269895e))) (q (q (ReplayFast.packedGroup 6 0x1c0c27984e888f7154c2b6439b8dfe0024354438d919e0c9404242cd829203ca151c7650e350a860e6826d11310a6615084710531097639780f284930bfc47d424585661dba11fc47b08de0a6a11ec23f08cd067641e858c826f12e43a940098506085400782e3001203241ef813709060b4c16c8249045204c60ac8773047a021404a8107021e0a8c34f400985c6003c004838d04ba09143f48283042a0b440538483023604dc098806b097a12ac48186df059a0674387839b0c3b0bfc35e439b867e161c3a2879b0e0d0676156819d04550b3612e82e3042a003c004838d048a01ac1258228826314441cd813106a2127c1a5425d92060854007890904ba1b7c1718249042a08ac0d181a91212003c3b9861d02b208f40428263059a092c4818009071a0bc419f87d10b1a02c42a5814507fe005416b84528c3b08540078009071a0b8c0a0861d07fe0052485c26d0a352426124821505c608a219bc3770895092610a800f00120e34171806b00ce005418a832b085a187425f81590bf20cdc1248452920f11e438549058dc211e436e490385c6240625c873c91ef1a4447b86928c1712fc24641378c1608540078009071a0b8c43a890107820ffc09b861d0029240610a82e30506003c004836f072e0e643eb822903461dcc0a082cd0919182e10a800f00120e3417187e9048a0b4425c860b07fe01ac08d80c90fae08a40d481b70a221b7c34a866310de156438b85d50fd51f4634a87d10cc523fe178876691fb02e40b6878691f7228419f48f989e61d4247bc4790d2d22c602580f51162149240dc3070da91e761fb83fd1035130605e8632871b0b8c08f84c1071a1e7247ac257049e201a479c50111e3153c0eb404b82f2012c07b461d897e1872477c213044923b608f82d491d7144c2c588e984aa2082473c8cf054a069c121833491cb06bc0d5850291c70bc417984ed097a10ca463c3c3118e21d2470c60b11812176249885c91bf047c0a148d1850e0fdc26446c3809a1b0a336c40d0cd921ee1ac88d086230e8c188457185d215c23adc3a50eb5215e1d1887a839300e40e44403892e100a365c4950d9516160198584900f0e8c40347ef892a1fba31cc35d10ad09161418638812716ac122401d8126007229dc00f0a750176157805c84bf098c12f48dd856e229a46dc2b709cd14b601d852c8be301d42f8487d857e21f2359c4290d65169e35185a6918312fc46045fd873217f246cc33f068e0bd40be850a83cf06940f3489984aa07bc2a0c541051107b62ab858703da21a61a3804510d11b0e0bc86c290ef22ec07447e18e4220221cec21705b1088e3ff84cc803b00740c7421f81b621da09ac7e10c0102660e6885880cb0dac0da843680430194003802f0042088c10f82d501320e7409a81208fdf13f4390889907b51dbe189827d0549097e0dc87ee80bb1dbc0ee825f00ba008410441c1862612e40e04755888e112424480ab00ef16ac3aa405d80ee01743b7432584fa077419282a491af103420f41c185c209f40e080a7054d23560ef874888f3115c23c453b802214ea469c2e3023a050a28cc4250a3123461b58568919f0aa40ad82a488ff0f6c2cf847e911311544444575892e0dcc06d85750875233601f80410555232e14080e6919313ac274815f082d231e1ff83f9001521d61e283c3072e0dba2d5c03f00820aa2239c49508e611d421f887507b5147e10480210419118e224844708c6147a29dc27f0a75168613f85aa81470ed405183c682af16841ed40a7814e055a462c1750c95230e35484f30d55209e27984a486771044270423187560ea4274412f82fa0cec1628197046204ba405c17b0f81055e0ab80e681f302ec02480f88f57209c148436384fe0d8a378c007002206f2273c1df089a139c15282ab091200fc40544e7889a139c0ef82490a3e111c1bbc04306ed147e44681df0de1139e0ef844d0e92147c1bb40ab85020a9412484e7055202ac37887ab08cd1bc62448429054a139c23346778cee1bc239bc4d1099e126c3dd45df88ea137223cc373092210342ef847308f21cda460c4b90982213a45fc1b104e602d414642bb84d60a32133c2bb04ce097c18d808501ca0aaa45ec3f3081210623f5c3c107860da405887eb086d22ee0878151021517661e183c101620da42ec48b98aa2142a11bc237046610f245bc1ad036a18cc28088b5816e0a2a459c28908f610da2d2c1ad0a05055618f834f069a05542d2488781da03bc443834086a705841a948b1817602d428048af835a0a2240cc169081e206407b41c98392071409748ad89fa0f7242cc49701b60dcc45683db08fa11e414f8859087d22b624b85b90b6a15ec298829f08f610fa455c47d07b522a606483c8914f113425448a5830e032408448a387e20f22450c5890e2e221244ec56f110921fe129817d068d21f627b872290f7103c2038756904b11542224815817205b43f3c7e7052118ae12a817b068e162c3e9882482ab05440aa862a8ae306240c0831b0ae11fe615b888c8fbf0dcc1bd47dd838617b23adc45b0ead1d2622684488d970dcc22c875a8d8f0dcc1be443388661b3a362c48f08ae1f72361c7f901ed0c46206840f06211a1627b84a68c571f7c153462984fe0784156457590ea0f722b8c511069910ce43d86c10d8a13cc219849d0da2) (ReplayFast.packedGroup 6 0x11c40d88289075615b412b824f0a7e15342e780f70dda107c1ea814b0a5920e633c84950cf520de2b585130a96162c2358837067d20be0bd886306811eee24b87ba90571aec24c87048ed71dac38347cb8d4a125435347bb892a1ae23b5c4950e15171619c87330c6e0d14075847102f61dac149849709320b0c3dd84a106ee150431e86f70e0a12cc35985c5051602e43e4c24909911eee251844d0e091dae0bd87330c6e11c43b5828b051202e43dd82b70d7a19ac3d786988f7718143b987af0aee1a523d7c4b305de1d4a3b9c1b10d011dae0bd87330c6e15b428985cf0b160d1c1a0825505e21dcc15b876b0d791e86202841e8ee71a543b5c4b30dcf1b9c20f475d899210143aac3f108391cce39982b70c6e1cde27985408b8b15b428985cf0b1621b4120834704a2143c2e2841f08420f8420a47338c6e13dc27986df0c6e13cc381c5ad0d2918de1a286ab068a18dc15b80fc8dc70bbc39e4637868a18dc37186fb05d61bfe14384ca8df70d1438746f985d6132a371c34509f21c3a1c6c3cb09861a2a03cc07907191b6603c88c6826301e4098400980f20022133c07904cd1ade03c87368d4701e43b5457180f215c2347c079105d19de03c87ae801701e4005401380f2004a288c0790a21005603c80148cb301e432c431b80f20c6a32ec0790ee50cae03c832a8c7701e43dd409380f2024a2fcc0790bf10c5603c8314810b01e40424637868a1b8434b85ad82f615de12a81b1073d156e35784990db5150635e84990e0d136e066836d079113662008249042e19a209bc2e7026d00b61e0802d07850d161a284c18926124435c43458922123c38280eb068a0adc23bc44d03be12941bb8754868b0d14248869088470b9416d434580a20d1423b842289571e843764477892211c438384010f9619e2211c4910e0e1ef4352434589220d1436d43ab88e215040fb434583620d121d4c58b07f6202a1d3c74f068d0d161a2886e873f11c441c8346868b05ec12a855f0fa6173c2c5834509b2107a16dc4b9099d0ac633e83ff07f2213a124c40107ee0ff433b423185f20d020f6c27d055101e603c8249091e124c11886fa80f301e416d86fb03da0e2c32e41ed85b61bec0f686b70df2036c158438b889a0e0e160874c85630e0c36c824905b61bec0f686b705fe01e41d383ab0e92070c37c82b10713103426d42db85b61be20cec19d06890e0e37c86ff09f201e415e888d0df60b6e23c824885631adc12486d50db1091627c82e1099507ee170824506261e3c0fd834c84931bfc38184b3095509060be8259068d01e603c868e846307b435b421b86e60f5a0f6c0790d1e077c226855a83cf0ac40c3834a83af130414840a39172075a03cc0a300f21adc37f84f909e61b64381808184aa092203cc0a3010201e437c40e788ea20ea03cc40d00f2197405180830db213e437f408382f6095423b407987be028c03c80818e0613cc37f40798572039c05181e90c76020c04080790716124437f84f909521b6420682550362243417882f908660b9c25c827d10ce0b4c15282a7048216b40e181e701a2031c22081ed091a079627e81a5875a0f62073c6ff07060e241c58677014613e427986d90e0605d412a83470b12162c38b87d3036222142f6890d051223f435b81c305e209ac3e4865c81470ea436c80a30fb21972051c5770462069405186b7061e0c3402886b7092609b43718637074e0e7c1d586f901b6103448186fb03620b6c0e181c5089622c421185370a7213f42ea83d900ca18e2051c6f907521b6415980eb0aee0bc41188081014609ac14080e70556070c0d880510a8207ca0cdc4270335028e075808107060a9c15280e70386001c1b781b100a207cc2af80a30b9e0fc444141a587521b6442f82310aee1adc1838433092609b40d282f107521b640f486f901b6026437d81b100a2079416d882b0436001c43a80b10d910b6e14f875d03e507961d380830756122414181e50895086e37d8389010602041c5848d05b610ac10d82dd05aa048409b86fe834b15dc178823107521b640f483a70712020c04083ab090e122c241885f0d6e0c1c21986f901321bec22581e5034a004416d41a5834a07922bbc5770cba0ea43ec86d88aef1be4371839f00a21a8c35b826d0a36036c2b985770af21c5c28a853f0ace22fc41e80d7009602ec0e446a384621be402880eb081a0ea436c838907160e0c15987330c2a184c2b085cf0f26107c125816102de1a8c1aa82e90ced1cce37c88130dfe070421943a9875208c6381823109661bfa1d4c3a904aa1a8c37f83830e6610cc460853385ca132a1d4c1b107521adc12a838907160e0c37f853305f210cc46088f10cee23f4392865c91e30b9c3a94533875206c412a86e30c6e0cfc2c4858b0e2e1f4c14482910f2617b413882730a660064280845b11e1243612a833f0b161f4c2c487170b0e1d143718637073e06c43c9828905221e941388273003210242b443a984aa0ce4149824907521c0a3e5c16f0f950ea6041808107520eac2778231097a0cca484c2f3108522be4578502905712041d383ab03860734415481b84ea206a481c3df0132197244cc56f09c920f60d881f28fa3026c14f46d584da0bfc36a4209856e08223b7c9050db50e6e1cd872f89720b9c39e455388f21a92255c3ab0752)) (q (ReplayFast.packedGroup 6 0x1cbc25c827d0d3a0b9426783f707fa1ff42fd87670a5a0b6419383b507dd06963b7816b8e4a13ec0f2868d0c3e1a44206824d0b2a069421984af05f209bc40986150c2616042e782c7083e10641f2816b02fa05d4292859307e90696348840d05721d3413e84b90e5e199c0ba841f0b8e174c27e87450b2214ac17882a5054e110406881a5091914ae23684690685093647b81e58b8a22a41ef872f05721d34126840d097209f41bb8255036207940ba83471162162c17887d30fba0a920f2c1b104aa103430d86750ce214ac17882a5054e070c22080d10bda12340f285568a570954206852b0cda11543e985130bae17b40e1844b090e10a412487ea849b0ae413e85ab0dee18f437481b104aa1a8c33c824d02ea17d41a3850508d61624027845b0e2e201c0eb882311611a8e25c80c90ab61a8c35248b18682161c2c487450e2e1e9414448a98572113c3a648978192219a422c2f9108a204a439c2b90f6109362b78591049a19e2437c52d07861cde1fb88b08e67013c1bf470385e2112c22a846c849b1bdc31e86e904991a8e2fc886f0d45093612682738e0609cc45a424d849a1ccc1a08737068d21be2fc800900aa1742433c40105de217e34584ce908b1824272483986d20dea41bc1b7040e096c131808490671b74415c4790db51f2623c85d08f7704140bf80848bff13f42e3841e89af0d942ff410580b60614082447f82fe135a239c47308fd1e5e25c85328f2311e433d476b88f219e23b1c3730cf500ee01b803b07b90f4e17783d2817f026c05f475382e6107a39bc25310451cce0b181710a151c0e47281d687730c0c43541d783ae0a221b3c3f707fa0ee4296848d0726002c00a801306cd1bee383881f0d9d04be097833e8df312e4265423d888e1124214823c8dd71854306856f0baa22ca359c84d0eca13922e2c4330b6320cc42645ad8182031c00b455b84fa038c3b1452d896a225a277c3fd0903002c00a85c4814700e4051426783be099a1cfc4bb0b6108ce0ef82670419060e0c58183010903f61cf855b046603f443e8480846708cc1d580fd81fa21f411980fd09de198c159831f0f1e12cc2d684e681fb08cc07e87250a59156e2ad839e8d1f0f1401188748ab713dc27c870f09221c1a238c15f06650e7e1cf87bb08e20e7c2ad45c5802617ba2b8c2fb04a20cfa2adc44d04660e0c27744d7830a0212238c39f08e2135a2a0c54b0c6d11c62b885410ab606c425984f308e21a3a2b8c68309321a42277c6510932197a273c4b310e5118e20088a8827312f41718138873f135c1cf823308c60eac3db846309e61daa231c1df089a0adc1bb846289830bc422a840509dd0eae32f84950cc10e7e26b839f0dbe08cc32a84f30e490e7e27385c50e4a15c427385c505721a5424d81b104aa13041d5839f008a058408780c90cf9139e26b84f30e4a12cc119847109ce1932347c28904aa20da2b8c57104661a3c32a412f82d604ba351c185021d15c626b85710b8a1a3e15c874c8c6f095423545c58466198a2b8c23309e6129415c864d096611c4273c255106e176c14444d789ae03f2260c175073d03f626080fc89af135c15b84e70901135e2b884d707be171424886e10d2e09540d8839f075605840ba8045108a19fa2e2c6910db609540d8839f075605840ba8045108a19e226bc23308e2193433286550bb60954144856b0a26152c2c5846b09ae1f9209cc1390bf11206240848f09221c122b8c233057214b633284910cbd136e22f84290895055627a84b302a912ae17686a286c712240ef84470a3e0d8a23bc32904fa0ab2237c2490561050e09f814302a2023c0c8436385020d8a21bc00b002600542e843d589ea1e421e7c3ff09b50d1613e879682ab05543bc423384661dac1198477079e0d1417587ca868b0d1437f43cf84660f3c45143538ae21a3a119c3d508ee12941e7844d046610e437d869500a206c41d5824b0dbe150418f835310bd08ce1a28287087203ac25582330d221a1c24c85c50d0508ce3c283f108de06c423882890ad61c7421b835900a20eac28a81f3046600e42b685cf0a9a095c376885f083205a442b852c8b8b0c7c3bc85ad89da110c2bbc2ab054a057446544ab868a128614386e10df21aaa1e9c2870ea50f3e1e98477079e1dac23884b309420a2c05c88390f5e1f2a250c17b0ada144c2e7858b083e1bac1a043d3879e0d1424043cf87aa11dc252844d079e05ec2bb86910d2a0f4c05c86670f5e1a021e9c471051615b429f85cf01e60f4c20f43cf82f60d1434b8083079e1c22240c4a10e1911de1a284770e6e03f223bc0eb068a0f5424084ab09e611dc3b544ab8e12125423b870c894312543844481890213cc27b87030dbd0f3e02883d3079e12ac07b4481868a1a5c38785ad0ffd0f562e283d5056e0af42ad43d58b8a0f5441584a106ee219c31b8051036211c4144856b0a2a07cc0e1844709021acc399886f0a821f143e4486f8c6e1714415886700a206c41d584390e660acc437816f10bd0f5639984a307aa113a458c3fd0ff920ae45182b30f771eec41548a38db6125436e43d5887217141ea886690df1b7c33787af1091219e34386910566126434143d588e2014442f817902d206c414483ab0ada093c29f854d0b9e1bb41bf852d06d20f541e780f5083202c4451485f80a2) (ReplayFast.packedGroup 6 0xe2c3c8810680c30b041ef80c903ca118c200812f076a1a7c074807502fe22ec09f813d00b20182097c2c107be03240f284010f160424243848b076a00f402c81610f761d3426b834103b2080c0d38587041e08642be87a70865041e1ef838b0e0a19e444b855281970bfc20680ca820b149428588b703ad032e0ba88631085024e2c8856f0b0212bc118812f09c900b61d283a308d900a612d88ee8037006c36f802d0036007435783df01260c1c36080cb049a00a406181ec80530f0c1e2886f07ee0ff401487fc8197006c41940938db61a1c35781070126030c06585e1049a0412049c6af0d0e041c36d83c3078a21bc1fb83fd06d21ff40d880290d821bac409402981260a1401485e0820f1b6c0ed86dc805b006c00e81070d5e0c1c01686c08223173c4414107803a006c36d86870d5e00b4082c6c11026227430a402d805a0b6c01683b50766120c245840107fa1a742fd812081c7121c29087450c0202fe23681c3020900a601780290e8e1a7204fc5651109024e21681dc80df0ebc1f5402d85ca1a7200dc02d00361a52016c01b003a1af417f801d003600b435e88a1108619f2016c01b003a1874092801b07be007407586bd005a161c2c485210e2e024c42e86d5038a1bbc13682890e3606bc05f402d84da190c37e8707005a103421986fb095e06ac2718231077218540e2817d0b0201c43c082c4805b1aa400482e301920494322802d07860f141ff83f90562230410b81a506c201a4017822a805b191400482e30192122c24183b3076a0d941e780690016085c16982d902621c5200dc01d005a0f7c348868305fe187c344868d00de199c0ba8843026a161c2c485210e8a1c5c42e879b01ba12b42cd871b032a006c2b4406f8d0609b417f80c908c610043978433095e207c30a85910af61604118885d058e05840688111020e04fc09e8023011a0186177839900dd00b61ef8061005a027c219402d8e5e0bfc0ff80e305fe19e42068255032619ec139824d031e0f0c01680c30b7d063e25c824909b210a40c7427385ca12e424583b3076a048426c84ce82430b4c09082d883ff0bfc33486a502ea10343b988b080c30f7c00e86b9081a07fc030872f0cd605d43e3858f0b9e05d403084b90d32107417283f1099d07fe34c81ff112e19aa0ffc6b9081a05d40ff425f8b0e1d14408424d885607720ffc1b111610776141874283b7115c3d486150c2215ec2988402839b0e2430141b388da1384256875a81c72284071412182b204820d5c4af10361cec270409f895e0bfc136884d0d661fdc2c381ab035e14842be835f01261e8c16382c5013e1e220c9c2ff08ae11b430a86110af614c40c941a5850a04741ce8012831f1f6c229410d839a14d207dc2a30681038e0ba86f4812700dc01c8298811f00a41b740798d7211e435d406185fe0be4356401d80f2192408682b5003a030c06585bb03b609fc3be88cf01f620dc355401d87be01e408688dd0e1a1c2439282b509f601841b9808f008a016400e837d10ea04242cc83ad01a206ca047c0790dc20f7c08688dd0e1a1c2439282b50e9a13ec030867f02ea10941b9810b021e22ec06880e3031e023c04b809303f2052424583ad054a0f6c17885b90b6a1644298834302d711a421d414990ea00bc1e24093840e070c0ed88090b76178c018854d10710186324809301a20182086c0790d2e1b8438086f30c8e0f7c3848255021a19fc0ba83470b12163c38b85cf04e6106c2d4410d85721ec406488670d5501861b981e508c60eb41b483db00c20dea072c14907b903060c7810c80f305ac1ef807911ba1dba03cc3df02d623740b582b5034a0f7c03c805900b61d340ff82030182038c07280fb010a21d419284870916239c1b240c18efa0934154407980f205ac15a81a507be1c9427d80c101c603940ee825f08f2170c0ed88370d4d097e15a80c101c603940ee840d01a21c94065810f02c2107c2e385d309fa1d142c883d9103e14ac1d6843305e20f0c13e84b907de131c16a41dd856a19e437b863d0dd21c142a981dd0ba2076c41b41dd88ae05d4065810f031e021c12f81c30a6a178c39085cf0bd6107c45e846b082209443ab40c1856a042c3be80c30196077203cc16b07be030402d8059056a06943a680c9012621d40ff820301c6121c245836500f2239a126c28103bb1f242e140c187be05ac15a80c1034a1c9406480931176043c06884fb030a079404283ad03ba0c941268433081a1ce440f424d8e0a154c41b825b0eea1742073c0e707b1041622a83368127032415a810b0212041402c8093091621541e241ed819617820f2c0c90bed069601f804100f601f446681ed0669030607180c10215066e2a986a682d705ac1ef887282d705ac34382b907be129c36d840d034a0ddc0d881e50d8209bc126866f051e066c1f2428f8c2a184c2b785cf051e1064095841e87cb116c20682b910260bc415382a507ca038c0f084830881116e245828104fe110601685e087cb0ae4254862f054e0a9406880e301ca078c0f084410bc2021424680cb00aa0eb408783d902c217fa0cdc26f095e06c431686d30dae0fc41fb83fd098610643b087fd0b8e174c2e5845508b610a42be87450ade1674229844b04d20a3c10781c3016e02f4164819b0a02045c43d87330a49093644b869c83cb)))) (q (q (q (ReplayFast.packedGroup 6 0x1ca441785890b16163c203871707f6173c144872701f210840d680b50a0e0a02076c17b0c861bbc37e826f056e03f417882f505ee07643858093016a03b40a1850b04ba02ec457425d8ada173c14740ed86e6034407682ab0d8e070c3f08598812709bc39388910aca034439080930555076615b844d03be1f542448446814f015c15b829901d612f413e8329064a0d143ea85a1014e18d410b84650fe2057420b842f0e69015e02b84330d7a0bcc0ec870680af015c0bd825d017219f212ec6bd04ba02be06d870680af12f414c833901d6002417182b1015e005c00281b900d200a417c80570016085c1128263065618c4042405785c606e40348029000a0db41ff80570c0e05142f88084815f0b8c14280ae828709640a142f987f2237a158c0cd02f602c406285d101c6179a0ffc26f02f61c9c3b8856d0b9e10841f981fe84bb097438d4299853213cc35442998d020ac414c88db0d5219a435287cb0d4e10941b980b90466115426a843b086a211c2f24233896608ca16bc2d710c90ac617c869902da0ac435242f9853219a216dc8e30b9e1e82166c0b904da1db410f42b181b60a8e1368892853713ac13f84ec85331aa425984f308021322119c4e709d20bc4119428f82f6107c21083e10a120a062e083f483b305ec06d81d884ff101422a857481c7038c38d41d986821c7c0ec4273836a169202bc057037200c212fc37311150936136826f0d5902fe24c80be8467101441741ff883e01340ff423188d6107c22a87ec8323025c0c841ff8ce610520bec2f30d79051e0a382cc81c7036c12e40dd897e0e72069c00d000a17ba03cc29b053a07440e7857e80771d042e3401d82fa00ec071807901ba10cc0ff84af03d20074092817b0e52034c12f41ff895e03f41bb87290b0e1d1441f881f09be1c1422a88d4803b00740e680fb0cf1007635c801d0cd5037611884b90dee1ba431e80dd03fe1cf433c40dd8172037441787f3036a102431985a882fb00ec071807902fa10cc2d88232848b19e433580990cf5089e05c87e6803b103405c8843003a1fca0bec4b9044e05f4119c691046310340bd841f0b8e174c3a285910a5505f639e817c844f0b9c172817b02fa1dcc348819b0ccd00ee071807905f200ec219421981721f9c148804d0ada173c403841e80771cbc01d419b881a086201dc2f105fe00ec1808303046205ec075819b0d6a1ac431286b9081a089a0cdc4b9056e09f446d82a7014e0b54172819a846319e433588db0f2105f612a805102f60d1c282858b0c0a0fec05c880a80770c0418180fd0e5e05ec0be840d0076020c34686890cce089e20f85d30b2215bc120810482fb1a440be8678843302e423d829082ef11e438340bf81b6148427e80be81c701e4071869502ee1af417f820f8e0e073607e814e82ef0ce438384d309f61fe448340fb82da02e407d40e38c5601e206fc3b510e900ee4208817007503760b680b90f55032e19e80f6817f22ac28d40938386076a017c02f06c101e619c84d300f2020607e801a80f3020432680930cbe198c06e8661081a032c32882ff0cb6195c30b80df00c202fc1e180e30aca161c03c864b10ce193a05fc2ff0cb6195c30b83fd08021204325842902ea00b409a8615017d037e17f80b10e36159428987450b16207c42186530c960e6c0bb40dd8196194432d86570c2e197c206842504da0bfc07e84570f52185430686110af614c40ec86c50e26037c1e687ad113e149a065c8dd00721982049c0810c9a198c30b86570cb603f432f820f0ca20bfc0e680dd0196194c40f88450c2a06d404940cb8cbe083c32880cb0c960ddc01c866108020b9c35b420f86ee134c15b853b00721984226888d03be1d2411e80ab0a3e17ba040c663041e0204328420f83d2176c3598653041e0ff41fb84010902192c0ba865f081a193c45882e511fd083e0f485db0d66194c211864e82ef031406685ee815f02bc1ff83f902ed00e623c865e804b1d1c012803883ff0b9c172866880430e14010410d892e04320f6c4b307a9038e07e80e2804301d401041638932058a0f2c2af046504d607e813483bb036440c4039870e00e2083c2e5020d076e24a851882ef0b8c0bb41d981fa180a0d5c38d050d069e25c8244811f0e64047417184b205c41a3402d8b2215bc19f834104b2094401641a58aa2074a0cac2ef09a1064e46088ed109d05de0d284bf0025050e0bb804d0f0502be08e814311a602bc0358483076e06920c7c4b90f3105f612a81b111f9053e06d81cc820f085c1134101889a077c104409384de024a00ec5870e8a1e9200dc01d00361c3a00ec01d00361afc37087010de6191c07583df020e07a41c5870d0e120dcc35588970cfe05d4097825104b2053c0da81630a160414080856d00a615341be416390da037c20788ad0b0d053e2cd85650a4213f43888131829e1d5a097c3470b12162c38b859d0b3610d41bd41078d2e1afc3708255020e1d2c33f41078d7e1b8439786d101130bcc47d4079867e0d042b88089005b058c082401b805a006c36d838b120901861d9888e80730b9410b8747044e098c036402d80361edc27d801b003a0e2c03c82ff04da01840838175108604d42c785cf11ae0bfc42185870e8a00b42c6854b0b121c5c01c86e90e0a074422b846d08d6104412c8104820f) (ReplayFast.packedGroup 6 0x1782088c4b3063e13d427640f38322129a00fc70b003e198408880fd0382006c25e82330d261b7412a80f307e20644200867b051e05d42c6858f0a96173c23588890839044638586cd0466007c33080fd03220a0436e81110d76113c41641118d9a007c33080fd05021b7438280f307e221f4386840d047a0444309428184661a4c12a828101121aea140c0fd003e19840c8872484671c2c00f866101fa070400d82c10245070600f82d70cc103fe07e81910e45007e07f801f09f21c2a00fc70b01e608cc00f81c1057a1a4c07983f102de10844298800838303cc200867b01720ac200fc2810cf602e415887050e160a0433d816f017203ac07186bb03821b34137801e85031c2c20080f28467100433d40ff8dba05ec07983f1046609541d340f38e160a0407f8661057608cc36e80ef0cf602e414f86cd04de03cc38242bb81fe198417086dd003a0aec12a870d050e16342a581a285c303fc330805101de19ec0d8822285bf13cc46440ff81fe03f41ef868b0e16064426442d781fa1f640c8870a859322f4206841f0ea605943ad816908d50a3e12a87be84bb0acc1a9419189f213cc00d40ff8e0a1c2c14786cd04de02c407e81910cf603cc36e82b1003a198438680ff02460b0422740f389f2097400fc16f0ee2038c14580510d7615b434982b30a7e173c079841f01a21014206801f0e1a0c7c2284191851e1b3413780b10192198414585650ada144c3a285cf0b160aec36e82ed09f2064420688511026107c35d82f102c20acc1a742bb91d208ca158c6dd04660ea439f42a989ea1de2147c28f0d4d0a7e25c82e109f2133214cc2e504121342147c70b05ca1344140c4f90dba0074279870c84bb1f6433041e785be0c4c0f3424d84de0b22113c051044d08f62578758846b13dc276420989f2082400d4233803a015c386422382de089a10cc0fd04de12bc39641bb90ea0f1400381ba841312cc196420180ae1c22077c2ed03c1039e24884fd0e8a039a061c4d306ee126c36d84790dba13ec31d865501de15ec1df856f0186053c2678367014a0aea0a7c289052209bc05c86c105ce19ba061c4790dba134c32a80fd0c5a1b5c0d481b1035a1a1c10086af04da053c06d830f061a0a7c0bc80c28403077c11e82088207122c1d68103055107fe304844482f301340bc80f6829b02e410f4113881e044c1ee85b3029902fe06d84fd017e1fbc26083dc81ff006c41380ff0f1907e642886ae8377008c0a141b784ae093c3ab41a382f60b5a0d0c2e10df1067e1fb84ee8337210c325419588020652052c0b9080219ba015c0a500fe03f401581bb0de2067c269801b0335067e052802b037a068c0d086e10dbe0f2c2798879077613220cdc0cf05de1b7a091c3df10e102960cf80a4818722e40ea40a58dbe01fc01585e103360b9436081a9024602c40d482910ada14fc062866f0186195405281f904021b6c40e81fe824702c4148856d0a7e031433780c30caa06dc25282b7024507fe10f86ae836f02c414885650e8a031433780c30caa03f431686d30ffe0c240b78218833700ac0df412382461aba03fc07f005606a40cd81bb037a1bc40d081b7089e127436f84d107760ff41fb852d0ff9078620084d0836f1a1c07e80b10c5a1b4c0db80c900121954360826f051a15942b587450a2a200c36f8401032212bc23488f509b906de07e80cf01fe1b7c3c6801a833701fc0d482c1056e06dc0cd866e836f00ac06285e1033f06dc34e419b81621abc2ae856d0a7e1954091c21f0db501fe01581a900fe1a740db85e101860314337865502460ef436d816f0dbe066c0c8c3cb0445048e45386dd0dbe21c441586e080ff00ac0dd81bd0de2067c0d181a103c2032400481ff0dbe12d425b84010ffa01ac114807f024606440a041e1819e07840ffc48d0776133c36f41e181fa1b7c0ecc4b3003506ce25f812082d313742368235113d03be20684910ba616e42d18377110611e420f83f10dba05bc0b481790cde07fc1ec80ef036607841bf836903b107fe30a862d0da611d41f1875b09b906ce20685d3083e05bc33784790dba05e40b4888307e212442d1862d0da6034406d80ef0d5e07fc17881b283ff18a41bf8369078e033406285e083c310342e9841f02f205a444183f1092216e431686d309160eb424183d901a2036c35781b305e20a9c24f84c90dbd06ce30a81b283b3124430a85b907820f2424383ad076a03341ec85e101a2036c35781e10e0618a20b6c01d09f21a720b3c4b9096e048a0a1c87702150496194831301f71c3c00e86de81db0d6c1ae83da80af134c14c8057096613cc07683d30cce05b447c82e5086602e4137816681db015c27984d305320f4c07688db02f60494219826f01f6050c05c81d907e2108439885d283b313cc3c2414381fa13cc33d8763084a08cc22a84d5087610d444c85e481f709bc0bd863d0dee19e405c80fb05150496259853281db015c14c84d309e60f4c092817b049a10cc25980ed028602e40b3c28b0ada144c2e7858b0e520bc4373414382f61f8c33540ed8d7203b433c412589e61e5a07dc8290a2609440ff858b02cd03b617980fa80af015c34a40a78b72179444d405780ae0adc053843304de0ddc383817b01da236c33e870b017222443b8809305e2221a076c17b0c861bbc137812501da)) (q (ReplayFast.packedGroup 6 0x15bc05386f680ff0e8c20c8543008201fc33a812b051501fe0ca86a0808313e4279801a804f0e841d2843a804b1b3c418869480370104012801d01fa006c332870f00fe1c240bd8027012101fe012804101fa006c03f8097803a19940bd8709012319fc05c80e30d7e09d434b81b10f8501fe0128041003a1c3c200807f035613141bb828080ff1c3c37188c280db1b8c35540418082009407e801b003a1c3c332817b0de61c04461806d074e0d1c1f8858f0b9e107c1f084230a1210cc2e0882901720fd2036c01d0cca1094128825902f61bcc32380fd0e120dcc03685c70e4205aa036c857083d0106012801d01fa006c332804101f60074100806d08661e5c355406d86e605ec37986470e0203f413786ab07a619fc05c8727105222442b2825904a2036427e81308083009400e80fd003619940d88051102a19fc387801d004f0f4c35540258dbe03f400d8025097210cc02084b70d3a0bbc013402581fa006c012843300821b8c34e40418cde195437086db017209bc145856d0b9e05bc46b40258d3a0b943718024804f03f400d869d120210cc20086e10caa1b8c2688485090612d442580c300d60f0c03f80c50f6a1f5c11d821d004e01040a087b302b201b2020c6e100820544036c2ad03f21b6a013c167001e025c0a040258dc203f400d84230f2e0ff41fb8737018617ec0128107045200ac013806d050a0a0c2f0406d81ba06cc0568874804b03f400d86e10f2e030c21183f707fa17ec39b83f10caa19bc0b780b9004a01b4407856c80db12e4146855d04d61abc00482d303661524193800703da003c0de80910e8d00962fd84b9035206c43a38687012217f40368025000e0f1424581208157051c19d407785ae0ddc03b80ab048d07b6131825b001d06962128809087616a411c81a483cb062c04c41a184161cd4004419d83d2015a0c8c2af03f5060e121833282af00dc16a4155857a08f209cc04d06f9004627e872102ad0026008821500120482002c0050955049e002825c8227001423f402f800a00ba07bc00509ad03ce002815481df001413340e1800a04e2067c005030502fe00281e4813300141194085800a144203ec00506c101ee002838e80e7001432c4043800a0c6a020c0050cb900fe002832a807b00142fc4037800a0c52007c0050109003601b80e0800b0034002800f007a07a403985ef01ee178415e803f00861a142dd403f801e003400280410f9200fc24d800f001a001401e81e900e617bc07b85e10082109407784970b76049c2e880db10b20dcc14d86c303a2073c05f801705e20c6429b859903da10cc36385bf009205bc10f811301661612039c0730079010e0078005001a1f24020403f807e03cc01e403f807a07a40078005001a00fa020c03d03d2003c002800d03fa03cc01fc5e1070603dc2f7403d800a003c0068017007e03bc007800d000a174401e85e100821f642f78851034210ca020c00f001a001401e85e10ba216dc03d80ef008601042dd887d03da17bc04c836f05620e4c0678528807b003c002800d007e16dc077801d04aa00f42dd828710ca115431b819d05b617ca01fc0ef001e003400285d10932005c27c819100fa17ba01ec00f000a003401e803f02c205d40bd85bf0bde0f7c3ca42458872091200fc7d5003d0406080801e84cf099c00f42e18872228a16fc43907550b5e1b1801e85770e7c00f42b189b6007a0f2c1e5003d0aae1c5801e815702ac00f42818d6e007a13ac8db003d091e3a4801e847b223400f4235848e007a119c677003d078e0f1801e8463110c00f420d88be007a105c42b003d077e0ef801e83fb113400f41c1887211920dfc44b003d034e224801e8197111c00f40c18852007a03ec00f000a00342f080f704aa0144065407385820e2c039887d0466007a03dc00f000a0034069862100fa178407b8619058201ce03d8073007a00fc1ef878b018103de0078005001a007402b85ba81e7010401e82bd041a0984105800f000a06fa03ec38500f6105c31f80d30c420af41c3807d01e613dc4468465024e13a2079c07d00860104324846708f21d2432040cb81de036c00e800f000a00342dd807d00f601cc0bd80f7019614f41fd82f105e6152c2e581fd097a08c2069c645001e001400680d30bc200742dd84b309e60ff426440d381a603cc43e861881e718fc069838501de01f403d8073082e03cc13a81fd063212f411a40f381de036c24c80510c4603cc29b8521053a0bc411a812789661912079c387001e001400680f701ea05840b780b10b7e049c17487b881a703bc00780f301a6192403e807b00e618fc42881c081e719241ef82bf01de124c07986448467192423c863e838307f40d38644824f0fe41ff839281df189c0078005001a08f41198645038212bc11e826f0c4e01040078005007e003427c82b3055618fc178840d0f361854309856f0b02173c163841f0516049c07785be847b003c002800d0bc20074322800f000a00342dd85e10c4e08f415c82b7001e034c31084f3096609540d1c1a310c2208211ec645000a003c00685e109e608f431380570e4a186211ec627007e010415582f10c8a12cc27987e50b1a152c31b845509d21dfc16f42338b760c7c15988cc8383189c03e807b00e601040078005007e00340fe827d08ee19241568313003a) (ReplayFast.packedGroup 6 0x15ac29f854d0a2a035c1bf883d0f260dac12b80c2846f08dc09182c309ee08ec3a8867c8477048c16181e10cf908de33f801d0cde19f40f2c4f903af0694124812c8247048c16082bd0c9619bc0ce801d0cfd048e0eb866f003a19fc0ce864b024619f2039c07304fa0792119c1a50f3905b605c816c8407108442987c0834b12d41014005834a001201ec03d000906860d080048013002400242318dc600120f6c1ed000901fe03f8004845b0a64002402980520012115c423000908a61e9800481c3038400242278fd20012010c021000908962fd8004810b0214002407380e600120c6c18d000908863b3800480cf019c002421f8442001210bc217000901a60348004842b0854002421385de0012100c261000907461158004838308a4002406b80d600120dcc22d0009067e1728004833706e4002411585d20012059c2e30009028613d811501660ec405085b907b5065e109800482d7089400240e98d3e03a403a81568223192c06d8678807300e4088815d896a067c096c7bd0009044604b8203007103ce2598111063e0aa411885768073195404b801d050e199401c864d01e605d4147858d0b1e152c2e7863708aa1d7427440f3803a199432587af0009025e27984f90cca007432a4039856e00e433284b309e608f40968653012e13a422a84cb01e6109432f82df06e610d426a4097807219940ae833109e612cc04b84c882bb0adc01c866509e608f421284e70f9a101407e84550cca13cc25984c907e210642e3825f0cbd04b61948345064a1f340ae812c81e70adc01c866501e619540b582f104de0a2428980050b160bbc0cd416b856e00e433284f301e619543e6840504de0a242b680050b9e0bbc462841e81e707840794039803a195427c803902a9051e0b58251014d04b625984ed09d607041c884168087010c1a6407180e2051c2b183f3022e12c409685450a8e15f4289824d0522065c108404b809608020e7c4f708f21c3a08cc425023220ea09cc0570c9900fe25e803f09e1049e093800480930dcc2a68139092a216406d81cf03a20122020c495046e215c020421d85ba0012105c797000905c62b881710b0d075e33e81d70cfe07843cf420389960786175800483af19f427c876b02a9069616e82eb0d9d01061b9804107ba0ebc06c81468347204c36d4191876a03a20b8c7210a421c4c0e882fb047d04162b78591005a05c42b882fd0209058e13b87d0820310ec21f823903a503be060860a81cb1bb42d1856f035e158402881a50aba07cc12b80b502cd001600286a88187059c05a80c30d91001607280050d3a03bc3408163003a0a1c3558849034500160eb866901ca05bc0028773044e1a02002c16302021a640728155000a0644334869b02de02e413785530d560a1c088828b080a15b426485cf0ea90406080866903af0bb40b181e082db159c2b6853f1001040635282cd01cb193c0b187250d32040434086a90fb21a7400e87730d561e1446883fd0b4e0a8407241638d5205b446141018202230c3db41018aa60aaa077c01d033a1aaa072c4b505760834274815f012d037602d8080817f1c1c05f82b5024502fe02d86db003a1c2202dc7d909ee0ce402d80ad8ffe1c3a02dc0ad08f2016a056c4f90e0d025e1f6841680b703bc08080ef056a025c02d820305ae026204bc1fd017d01b60e1829506e2034a029c04f04a61e4a000c70f0ffe01b434b821b0d56082c33f809700a61afc15b87090d7e05d407e8373000215942b684fd0e4215342e7802783b60dec21081c306d20fc408183c080031bcc323842500ca0dcc0ba80fd00020414207841f0b8e174c27e80e5005900061b9817501fa09640b883a70b0e0fcc39080ad004e075c000827280cb0944365405382ea1bcc323870906e6014c097816304b209440824053884a15942b6856b0a261c8429f854d0e3a162c389806510da090406e851d029a014c36340978ffe0aac04b421b8936127c00d420b83561b8a036c7ff00da1aac17282ef0da219fc4188765051d01b6105801b093e01b2105c49b00db06ac3ff80fd04aa01b4332820907e2100433f8175074d01b60d8825511fa01b433f41af835e02ec2ae420181ae059a0fdc34b06a2122c24f83c483f303f438c41c985ee21aa098c3f5026216f20dec26d01fa1d7c41e412785d2049a01ec4bd0079069640187fb0dd901261b9854d0b3e1b1c1ed83dd00920ec42078503014d009e01381a4836f009c16440a3804e028a0cac027036d05a60138168831f009c2b44079804e01e2016c02700590416013810482d7009c46c4167804e07220acc0270c7105460138412828f009c3ab4137804e0e02098c02709fd041e01385ae81f7009c2874071804e01c206ec0270a45030e01386e4815b009c2d440a7804e142a048c479086d01fe1a78355063a021203cc49700f1010624a821a804f009c34681b10082196c1d183a101fa1bdc37685990b4613f42b783d708fa0a22020c04101fe1bf2020c6fd057e1b5c00e8701004e1a341d284f304aa18dc2fa85910ade1efc4188675026e10ca013c02703fa1bf400d82c10082196a00dc8270f1e006a020c1e9057a1b5c00e80570e01009e02085c70e4203f4212802680831bf402083a30832150c1f8809100fe09bc219818f053e19d40ba86d681230e8c1d283a101fa))) (q (q (ReplayFast.packedGroup 6 0xdcc23c82e1084a1b4c31680f10226067c04080b902de088c3608565009a09bc39088910876036422c807081e302643ff84ca819f0b0407f408782de080a023c087008e1c5c041820b10561ffa043c42500c704240d88113099e1344241821b0bb1011e2ac857303621b4c31680f108aa115c3ff809900020384178815f0b061abc08c80c7019e19543608083001e02e42b680870a2e11a426481ef008e05bc1f881c700c503c62ac85dd0362043435781190caa200c2ee810d0d5e046432a842501fa10f40e5860d0b921b4c316825703d603c408d822b07e205bc47a841c823703f421286d30c5a1b04041826f095e20342b2872d10760c2c1f3819481e302e42e485390da618b43ff80990992082c0b783f10d8203c420e814b00e1046615c80fe81cf103406d80e70a6e0532015c10909a2086c42f802b0371003609d800c822f05040064115827e0032089c213001904460c0800c80cf019c006406980d20032066c0cd0019043e0c4800c8213100400640c5818a0032035c06b0019041e1ff800c81f3047c00640f382360032077c133001903b608e800c81d3134c233400189d20002072c4ed00010386275800081bb083400040d78646000206ac3210001033e197800081930c7c00040c786520002059c4f50001029627b8000814312ec00040998966000204ac0ed02a10236247811880db0a5c036408180fa053a008c4950021017606a80a080b70a0c0d040098506002202bc07d0149015602d805c804721f4011403f8ae2020201ec03d046210cc006801d000205d401f84f30072132432883f10e9e242201fc01d0002015c12a8834807b082c00e803189e60002010c00d003a0e6c2d6855b002e01a401f80010eee00f40708265065201540c9839500420e5c018408b8166003203ec01d000203ac0ce862b027101d60a2800c80e70874169406f87f2003201dc2c5058e084408b803a807f0a14141803f091601f406483df078900fe063803f09160f7c0a4405f910a15042b5403f816601a4063803f02760b3c0e8404f83da066c0b5403f807e031c24583df0db100fe0278391030a05fc0118417007d00a60cd8028809f044c230802280230dcc008403b826e158a011c05f03d2000407e804f00de007436f82bf07be008c0c388a501920fc408780d10d1e0eb4383840d0076220a037c04f0002017c0068073086612bc00e86df057e1bbc32181b101fa0f7c383837702ee1034037888502a61af405880750212043c068868f075a0f642da84fd0b66152c2e3860f036d01d62068161019e062c20f81e30132171c2448745104a06fa039c00d07be017c000801d009e1b7c15f86ef0c8603f4383847900de01d403986bc80eb08741498567016206ec470848b07660ed409080e9032e033c084406f8aca15b42b587450b9e152c0db404f81fa0f7c02f81e90002007406b877b0e461d340ec885b012a013c14980ad045a067c04683fd07ee122c1428283044a178403a8894809f003407e801d0d5e1b6c06e86c1095e103400e862d0da606c403783f3009e1d4c20f812b02ca054c3ad81fe809f01bc1f984af01fa171c2e985cd0afa1d142b7856104d21114027815280df12bc20680fd1106171c2e985c90b9a15f43a2856f0ac209a40a98445009e045c037404f817a02dc25781070eb606540278173011614340f881290332093206ec27d0119035e000801d05720afc357805f0db61034442801d057e0ae435780fd0aca15b405485cf0d8210641f8822c815b007404fc6c1013e02a6183874503450256200821304110236116819f07fa0fdc39b822501de0ed40d940758d3e0b64168815b0151017e000801d00be1a1c41582aa80bf0afc1ef877b057e1a5439182ab039e1c1a011c0c907920afc0648187114a043c1e187690046017c03a8095011a064409e81e70f650106064800c800300041ef86650e121c3c10d804101b608a4006816f0545000600086650e1e035c0008665015a01040bd80e30e11035e0d580b904620032056c0ad09421c3a061c1e10dfd000602080010d2e1c3c06180d711420a3a061c6e10ffe1f62000c0010f6d022608a800c810321b405340418e1e020434b86bf00820374332404181021a5c35f82b700021c24044800d017208f421286f30c8e1bfc0f0819f0dc21b4439388350aca096427e87210081022600082288103022406180810cca003438788eb10621cbc36840d7801a1c3c10980fd04521004104408181860ce404040c38112003435f870f0dc21ffc093408981121c3c06181e10dc1030e12a8339036223f4040866481131c3c00086fe810720c4219400d8246020c061800d10b61292006c0c30cfa003433f801d03ae19ba006c08301861c8c0918605011219f425280f30019030e33e84f909e619fc00e866e811319ac09186670c9619c430d8051048a030a041c083057e19bc00e867f011213cc33e408981060afc33781230cce095415c866b0cfa082c0448432810708dc159800d8c9619bc14981230cce23a42c5859d0fa60fec0bd82550ce20144041880b06fa1e0c0fa80f9016a052c1e8800c8187030c08881bc8187030c45f81af00a20714286859702b214f406b80e502ce0dd406d817882b3030c0d788bf038a14342cb80fd00a21454297879306fa095c1ba816702b20772061c0510ada) (ReplayFast.packedGroup 6 0xacc1008009086609bc04681fd03be01da007c0890042004403a802d002e08540e0400d807a000401286bd0d2a0024013843280130af41008089004200640c68017001204440878349001e065c014805b05a100261008089031a0af4004834b001a11bc18b80ed0596013c03d4025807a000435e8025004f214438340258d7a10cc01380110049009e35e80eb01620012012c02101120004012806d001a01bc23788c101e603b410b8027010a05ac017803705e2083a01bc1fb00e500460448111021e021401b800f032e00440e04009822a01d40768069011e03dc00483c6807f077c0fe805506ee032c06980c101d100f601880890046025c0ae80708077008c32840358ac21e4a018c0230cc500b604480490109008603580208013120c1d980088057000425780fd060e206c18281c50075009e25f8008803b0074015402580ea01b4010c8c100b9005e06280cd002d00661aa834d021e00da008c0ef05a1000e15f82bd0c99000600880010046198c00181b10f8a004400080230cc6000c05286ef003e09b40288005016a02ec38380db037a012c29c87170e5500163318051015e1b22001c0230cc60294001869502de02e410082bd02aa1c1c07186bd01920d3404980048023000405980c2800f0af400d4003814a022434a8201057a0d341aa810f009900060158003013200f400180cf0001000e015807d01fa00ac331800105820aac1ef800702ea006435e80bf06e6000c2d185b90ba617940134003884a01941b986bd02ea1bbc32181e90b2200b4001824105e20c44367841f0022171a00cc17505561bbc3218171020a174c3838373083e04bc12c8856800f0b04155842507be03f4377864303d2010400386bd017e00841b980650866000c2d185b90bca1f7c0ed83690386040c1e2400384de109407e85910ade09040e4828b0512029c0d680030aa2027404d81d308e5001e160874d07be0104012800705560a4c00c85a30e0e1b1c0228142804b07b410288ba803309b414980fd0dde190c2c8856f0af6090401f871b0b3606a4139809b02c60a740e18063040e011c02c801680070724139814680030094343807d004a1a1c00c8099006200d40ba864d02321a0c265819f08660bcc09a86890c3e09b41ef84a31212162438b828b09ca02c405b80bd035a0184001855509920ff41f4885b03aa0374021822f08e2000201ac1130995009600c802b004a06c40ba8255051e1e1c28285890b1616342c780b7017a00d438b85d50fa6152c2e788b30e5617b41ac82710c66063c0298637083e08e420580a6804b026408981090062133200cc01900fa00aa00cc6950056017c33183df0572009412a81b101fa198c32181750f7e1e1c28285870b12162c2c680b10032011427e87170baa1f4c2a5810b0e5622cc2f680d10e0e09c41bc805308d608e404a402584aa0ae41ef81b100820084012856b0a2614542c5886903ed0086092808b0442008202fc6bd110a144c2c581b10c8621b443f82a10ae203ec2f4845d00bd006e0fe801a8087028406e80e0803f010c35e401184fa004400f40478eee011a008c27d018e019c15280d103860042021c0890566010a024c0f30091011e141804680db041c0358074808701fc088810f010a010a033c0c7054d018e0be86ce80bb02240338069006e089c00b828501da055a02dc0ed002d001e00380de809b035c06a800e8093045c10f82d0805700ac36f40478116085400480f905b100ae015882b008d00ae024801b008e00ac34380cf056e1954357804d0d82214436d404d8972013402d85370092006c0158687056e1abc06786550db6053408484ce80af1d1427e80fd00ad016e3a284fd0092006c0158687056e1abc0678655008e03f436d805781b6103402b83d908aa177a02bc4fd0a42036c20681cd00da07e2026c049003600ac34382b70d5e09b40678655009a159402b819f0d81015e024801b00561a1c15b86af0152011a015c1e9008e012407e802b0caa046435780ad0972067c116805b0e6e03041bb8234805706c402386d30c5a014402b805d0102021c015824b1006157c2a6837f0862018a043c06b1096133a040c051017205bc40087cf07f6172c47a841e809307f4343804902321954149804700ae08ac36086db06ee01e405880b902260a0442f4079895e09bc02881b101fa0a342b2856d0ad61d1429f854d0a2a02ac18480f5100a1bb40f983cd0146109c10c405787e2042402b808680931abc0fe8687008e012432a80ff093a082c04f40498db6011c0b68851021208ac36040478092011c35781190caa1a1c0d880f100bb1f14089404781321ffc26587ff00921a1c02382930132067c26487370182037400080e108a6057c0c1404981321ffc06786550db6017425282b70d5e09b402482f1121615cc2bc87170a7e01340a6807182121332024c0490ffe026407080dd0e6e1322026c7f50225012606786550ffe1b6c02e84a5056e1abc06d826d01321b4c3168373009a109402486c3036a01c42bc82f100f101760fe808105260172040c1fd084a033c32a87ff0db60264369862d0d5e01c4178890b009215e2038c0e504fe038202ec0470d0e1b6c1b9847905c2033c32a81e9084a1b4c316804d036a06b40788113033e02e4360826f00ba0a2c28085650a9e1c84080404d8db6)) (q (ReplayFast.packedGroup 4 0xe0018005000200740048023000e13e40f0800f007222040d280150016004c0198080800f000400e80310002000c00280090c860202002c005000e000400e84f903c2003c44081a50121001e0bb8000800b000400e803f0d2a13e40f0800f110206941f4400380061af4000801d09f208cc09640038006000400e8023000e13e40f08881034a003c00a84810016004c00285d0801f000400e83fd0259001e000801d00621c1c002c00101ce0022001c001003a0024001862500760204000801d0d06001c35e4003801209b400180050022020c21985650a4215f401540058002007401180090cc602e400240038002007400b84330046003c001803100361932007c001003a003c42880070d21005e000801d004600440078662802300040d3801c801f0004004869503fa1c1c0a680570a6d0026000801d00120794377400d80260d5a004c1e5007a003400480110d2a0144000800f086612bc38380fd0002103444187610ba611a401a400f81120494007822108dd00460008177007d00261f8800d007a0004149801f01d604c4256840907c6002434a800f086609bc04681b101fa0004321829300a21c1c03c81dd016a02ec008880303e6093c12b846911e605a413c860c802300042ab855f04321534218837e801f049400740098002) (ReplayFast.packedGroup 0 0x1003a000c00284f903c2003c44081a5002a002c00640058dde)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2296215 : (runProg 6 (evenMask 217) (s2296215,get4 s2296215 0) p2296215).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2187 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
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
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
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
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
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
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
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
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h28 h30 h36 h44 h48 h50 h54 h56 h58 h64 h90 h100 h106 h107 h122 h123 h124
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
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
  have u42 := (R u106 Z2117 106)
  have u112 := (R u48 Z2435 48)
  have u114 := (R u50 Z2541 50)
  have u52 := (R u56 (R u50 (R u36 Z2659 36) 50) 56)
  have u118 := (R u54 Z2753 54)
  have u53 := (R u56 (R u54 (R u50 Z2754 50) 54) 56)
  have u62 := (R u56 (R u54 (R u50 Z2764 50) 54) 56)
  have u38 := (R u56 (R u54 (R u50 Z2765 50) 54) 56)
  have u22 := (R u56 (R u54 (R u50 Z2766 50) 54) 56)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2296215 := ⟨⟨⟨⟨⟨(R u1 Z15 1),Z1011,(R u106 Z2374 106),Z3861⟩,⟨(R u71 Z331 71),(R u121 Z1277 121),(R u121 Z2939 121),(R Z3980 u22 22)⟩,⟨Z589,Z1562,Z3319,Z4130⟩,⟨Z787,(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u53 53),Z3596,Z787⟩⟩,⟨⟨(R u65 Z64 65),Z1105,(R (R u48 (R (R Z2461 u40 40) u44 44) 48) u64 64),Z3900⟩,⟨Z410,(R Z1366 u28 28),(R u124 Z3098 124),(R Z4006 u22 22)⟩,⟨(R Z647 u69 69),Z1588,Z3375,(R Z647 u69 69)⟩,⟨(R u65 Z845 65),(R u37 (R u7 Z1971 7) 37),Z3658,(R u65 Z845 65)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u71 Z1167 71),Z2624,Z3930⟩,⟨Z467,(R u124 Z1440 124),(R u121 Z3150 121),Z4050⟩,⟨Z702,(R (R (R Z1629 u28 28) u30 30) u64 64),Z3439,Z702⟩,⟨(R (R Z916 u90 90) u114 114),(R (R u106 Z2164 106) u122 122),Z3746,(R (R Z916 u90 90) u114 114)⟩⟩,⟨⟨(R Z192 u100 100),Z1219,Z2847,Z3955⟩,⟨Z519,Z1530,(R Z3234 u64 64),Z4078⟩,⟨Z758,(R u101 (R u65 Z1692 65) 101),Z3515,Z758⟩,⟨Z958,(R u37 Z2278 37),Z3789,Z958⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1018,(R u48 Z2385 48),Z3880⟩,⟨(R u7 Z342 7),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R u121 Z2943 121),Z3985⟩,⟨Z595,Z1568,Z3324,(R Z4146 u107 107)⟩,⟨Z798,(R u101 Z1895 101),Z3615,Z798⟩⟩,⟨⟨(R u65 Z68 65),(R Z1126 u118 118),(R u121 Z2525 121),Z3907⟩,⟨(R u65 Z427 65),(R Z1391 u123 123),(R u124 (R (R Z3102 u122 122) u123 123) 124),(R (R Z4015 u22 22) u62 62)⟩,⟨Z657,Z1592,Z3386,Z657⟩,⟨Z864,(R u101 (R u71 Z1999 71) 101),Z3665,Z864⟩⟩,⟨⟨(R u36 Z156 36),(R u71 Z1175 71),(R Z2645 u123 123),Z3938⟩,⟨(R u106 Z479 106),(R Z1472 u30 30),(R (R Z3205 u118 118) u122 122),Z4055⟩,⟨(R u7 Z722 7),Z1642,Z3456,(R u7 Z722 7)⟩,⟨Z922,(R (R u106 Z2169 106) u122 122),Z3759,Z922⟩⟩,⟨⟨Z290,(R Z1233 u120 120),(R u56 (R u54 Z2863 54) 56),(R Z3961 u22 22)⟩,⟨(R Z545 u107 107),Z1540,(R Z3258 u123 123),(R Z4087 u107 107)⟩,⟨(R u48 Z765 48),Z1712,Z3566,(R u48 Z765 48)⟩,⟨Z970,(R u37 Z2291 37),Z3825,Z970⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z1046 u5 5) u22 22) u53 53),(R u48 Z2392 48),Z3884⟩,⟨(R u71 Z363 71),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R u57 Z3011 57),(R Z3991 u107 107)⟩,⟨Z599,Z1579,Z3331,Z599⟩,⟨(R Z809 u112 112),(R u101 Z1901 101),Z3619,(R Z809 u112 112)⟩⟩,⟨⟨Z87,(R u7 Z1132 7),(R u54 (R u50 Z2547 50) 54),Z3912⟩,⟨Z440,Z1426,(R u57 Z3124 57),Z4036⟩,⟨Z679,Z1598,Z3410,Z679⟩,⟨(R u50 (R u26 Z879 26) 50),(R u57 Z2080 57),Z3716,(R u50 (R u26 Z879 26) 50)⟩⟩,⟨⟨(R u36 Z161 36),(R u56 Z1191 56),(R u101 Z2740 101),Z3943⟩,⟨Z493,Z1494,(R (R Z3210 u118 118) u122 122),Z4064⟩,⟨(R u71 Z736 71),Z1656,Z3501,(R u71 Z736 71)⟩,⟨Z935,Z2188,Z3763,Z935⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u57 (R u26 Z1244 26) 57),(R u57 Z2922 57),Z3966⟩,⟨(R Z567 u28 28),Z1553,(R Z3263 u123 123),(R Z4100 u62 62)⟩,⟨Z772,Z1765,Z3572,Z772⟩,⟨(R Z993 u52 52),Z2329,Z3830,(R Z993 u52 52)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1060,(R (R u48 (R (R Z2456 u40 40) u44 44) 48) u64 64),Z3896⟩,⟨Z386,(R Z1362 u28 28),(R u57 Z3015 57),(R Z4000 u22 22)⟩,⟨(R Z621 u5 5),Z1583,Z3339,(R Z621 u5 5)⟩,⟨(R u1 Z823 1),(R u101 Z1938 101),Z3652,(R u1 Z823 1)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u7 Z1148 7),Z2594,Z3919⟩,⟨(R u26 Z452 26),(R u124 Z1430 124),(R u121 Z3138 121),(R Z4042 u107 107)⟩,⟨Z694,Z1606,Z3433,Z694⟩,⟨Z902,(R u106 Z2144 106),Z3724,Z902⟩⟩,⟨⟨Z181,(R u56 Z1202 56),(R u56 Z2813 56),Z3947⟩,⟨Z500,Z1498,Z3230,Z4069⟩,⟨(R u71 Z745 71),(R u37 (R u1 Z1666 1) 37),Z3509,(R u71 Z745 71)⟩,⟨Z944,(R Z2193 u44 44),Z3780,Z944⟩⟩,⟨⟨(R u71 Z322 71),(R u57 Z1253 57),(R u57 Z2926 57),(R Z3972 u107 107)⟩,⟨(R (R Z572 u28 28) u44 44),Z1557,(R u124 Z3303 124),(R Z4117 u107 107)⟩,⟨(R u48 Z776 48),(R u36 Z1822 36),Z3578,(R u48 Z776 48)⟩,⟨Z1000,(R u106 Z2362 106),Z3835,Z1000⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1012,Z2375,Z3866⟩,⟨(R u71 Z332 71),(R u121 Z1279 121),(R u121 Z2940 121),Z3982⟩,⟨Z590,Z1563,Z3321,Z4131⟩,⟨Z790,(R u101 Z1889 101),Z3610,Z790⟩⟩,⟨⟨(R u65 Z65 65),Z1107,Z2488,(R Z3902 u22 22)⟩,⟨(R u65 Z415 65),Z1373,(R u124 (R (R Z3099 u122 122) u123 123) 124),(R Z4007 u22 22)⟩,⟨(R Z651 u69 69),Z1589,Z3382,(R Z651 u69 69)⟩,⟨(R u65 Z847 65),(R u37 (R u7 Z1973 7) 37),Z3660,(R u65 Z847 65)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u71 Z1169 71),Z2627,(R Z3935 u62 62)⟩,⟨(R u106 Z470 106),(R Z1441 u90 90),Z3187,Z4051⟩,⟨Z703,(R (R Z1630 u30 30) u64 64),Z3446,Z703⟩,⟨Z917,(R (R u106 Z2166 106) u122 122),Z3756,Z917⟩⟩,⟨⟨(R (R (R Z270 u5 5) u22 22) u38 38),Z1220,Z2850,(R Z3958 u62 62)⟩,⟨Z522,Z1534,(R Z3235 u64 64),Z4082⟩,⟨Z761,(R u101 (R u65 Z1698 65) 101),Z3524,Z761⟩,⟨Z961,(R u37 Z2281 37),Z3791,Z961⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1020,(R u48 Z2386 48),Z3881⟩,⟨(R Z360 u40 40),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R u121 Z2944 121),Z3986⟩,⟨Z596,Z1569,Z3325,(R Z4160 u62 62)⟩,⟨Z801,(R u101 Z1896 101),Z3616,Z801⟩⟩,⟨⟨(R u65 Z69 65),(R Z1127 u118 118),(R u121 Z2529 121),Z3908⟩,⟨(R u65 Z428 65),(R Z1392 u123 123),Z3105,(R Z4016 u22 22)⟩,⟨Z665,Z1594,Z3388,Z665⟩,⟨(R u26 Z866 26),(R u101 (R u71 Z2000 71) 101),Z3666,(R u26 Z866 26)⟩⟩,⟨⟨Z158,Z1182,(R Z2646 u123 123),Z3939⟩,⟨(R u106 Z481 106),Z1487,(R (R Z3206 u118 118) u122 122),(R Z4057 u107 107)⟩,⟨(R u7 Z723 7),Z1653,Z3463,(R u7 Z723 7)⟩,⟨Z924,Z2183,Z3760,Z924⟩⟩,⟨⟨Z293,Z1235,(R (R u56 (R (R Z2884 u40 40) u52 52) 56) u64 64),Z3963⟩,⟨Z546,Z1541,(R Z3259 u123 123),(R Z4088 u107 107)⟩,⟨(R u48 Z768 48),(R u50 (R u36 Z1728 36) 50),Z3568,(R u48 Z768 48)⟩,⟨Z976,Z2299,Z3826,Z976⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1051,Z2395,Z3885⟩,⟨(R u71 Z365 71),Z1341,(R u57 Z3012 57),Z3994⟩,⟨Z602,Z1580,Z3333,Z602⟩,⟨(R Z810 u112 112),(R u101 (R Z1904 u69 69) 101),Z3620,(R Z810 u112 112)⟩⟩,⟨⟨Z88,(R u7 Z1135 7),(R u54 (R u50 Z2548 50) 54),Z3913⟩,⟨Z441,(R u124 Z1427 124),(R u121 Z3132 121),Z4037⟩,⟨Z680,Z1600,Z3412,Z680⟩,⟨(R u50 Z880 50),(R u121 (R u106 Z2096 106) 121),Z3719,(R u50 Z880 50)⟩⟩,⟨⟨Z162,Z1199,(R Z2748 u118 118),Z3944⟩,⟨Z496,Z1495,Z3211,Z4065⟩,⟨(R u71 Z739 71),Z1657,Z3503,(R u71 Z739 71)⟩,⟨Z938,Z2189,Z3764,Z938⟩⟩,⟨⟨(R u71 Z319 71),(R u57 (R u26 Z1245 26) 57),(R u57 Z2923 57),Z3967⟩,⟨(R (R Z569 u28 28) u44 44),Z1554,(R u124 Z3291 124),Z4101⟩,⟨(R u48 Z773 48),(R u36 Z1773 36),Z3574,(R u48 Z773 48)⟩,⟨(R (R Z994 u28 28) u52 52),(R u48 Z2333 48),Z3831,(R (R Z994 u28 28) u52 52)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z1072 u69 69),(R (R u48 (R Z2458 u44 44) 48) u64 64),Z3897⟩,⟨(R u1 Z389 1),(R Z1363 u28 28),(R u124 Z3095 124),(R Z4001 u22 22)⟩,⟨Z628,Z1584,Z3341,Z628⟩,⟨Z833,(R u101 Z1940 101),Z3653,Z833⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u71 Z1158 71),(R Z2615 u52 52),Z3920⟩,⟨(R u26 Z454 26),Z1437,(R u121 Z3142 121),Z4045⟩,⟨Z699,Z1614,Z3434,Z699⟩,⟨(R (R Z912 u90 90) u114 114),(R u106 Z2150 106),Z3735,(R (R Z912 u90 90) u114 114)⟩⟩,⟨⟨Z184,Z1209,(R u56 Z2815 56),Z3949⟩,⟨Z503,Z1499,Z3231,(R Z4071 u107 107)⟩,⟨(R u71 Z748 71),(R u37 (R u1 Z1672 1) 37),Z3510,(R u71 Z748 71)⟩,⟨Z945,(R Z2194 u44 44),Z3784,Z945⟩⟩,⟨⟨(R u71 Z327 71),(R u57 Z1254 57),(R u57 Z2927 57),Z3975⟩,⟨Z574,Z1558,(R (R Z3314 u112 112) u120 120),Z4123⟩,⟨(R u48 Z777 48),(R (R (R (R u36 Z1839 36) u40 40) u44 44) u52 52),Z3579,(R u48 Z777 48)⟩,⟨Z1003,Z2365,Z3837,Z1003⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1015,Z2382,Z3868⟩,⟨(R u71 (R Z333 u69 69) 71),(R u121 Z1280 121),(R u121 Z2941 121),Z3983⟩,⟨Z593,Z1564,Z3322,(R Z4142 u107 107)⟩,⟨Z795,(R u101 Z1891 101),Z3613,Z795⟩⟩,⟨⟨(R u65 Z66 65),Z1123,(R u57 (R u50 Z2490 50) 57),Z3905⟩,⟨(R u65 Z421 65),(R Z1389 u123 123),(R u124 (R (R Z3100 u122 122) u123 123) 124),(R (R Z4009 u22 22) u107 107)⟩,⟨Z652,Z1590,Z3384,Z652⟩,⟨(R u65 Z849 65),(R u37 (R u7 Z1974 7) 37),Z3661,(R u65 Z849 65)⟩⟩,⟨⟨Z141,(R u71 Z1172 71),(R Z2641 u123 123),(R Z3936 u62 62)⟩,⟨(R u106 Z473 106),(R Z1469 u30 30),Z3188,Z4052⟩,⟨Z704,(R (R Z1631 u28 28) u64 64),Z3451,Z704⟩,⟨Z919,(R (R u106 Z2167 106) u122 122),Z3757,Z919⟩⟩,⟨⟨Z285,Z1222,(R Z2855 u120 120),Z3959⟩,⟨Z525,Z1535,(R Z3236 u64 64),Z4083⟩,⟨(R u48 Z762 48),(R u101 (R u65 Z1703 65) 101),Z3563,(R u48 Z762 48)⟩,⟨Z964,(R u37 Z2285 37),Z3792,Z964⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1021,(R u48 Z2388 48),Z3882⟩,⟨(R u71 Z361 71),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3988⟩,⟨Z597,Z1571,Z3327,Z4161⟩,⟨(R Z807 u112 112),(R u101 Z1898 101),Z3617,(R Z807 u112 112)⟩⟩,⟨⟨(R u65 Z70 65),(R Z1128 u118 118),(R u121 Z2532 121),Z3909⟩,⟨(R u65 Z431 65),(R Z1393 u123 123),(R u57 Z3117 57),Z4034⟩,⟨(R Z675 u30 30),Z1595,Z3390,(R Z675 u30 30)⟩,⟨(R u50 (R u26 Z873 26) 50),Z2064,Z3668,(R u50 (R u26 Z873 26) 50)⟩⟩,⟨⟨(R u36 Z159 36),Z1187,(R u124 Z2682 124),Z3940⟩,⟨(R u106 Z484 106),Z1489,(R Z3207 u122 122),Z4060⟩,⟨Z728,Z1654,Z3477,Z728⟩,⟨Z926,Z2185,Z3761,Z926⟩⟩,⟨⟨(R Z295 u69 69),(R u57 (R u26 Z1239 26) 57),(R u57 Z2919 57),Z3964⟩,⟨Z548,Z1542,(R Z3260 u123 123),Z4094⟩,⟨Z770,(R u106 Z1756 106),Z3569,Z770⟩,⟨(R Z991 u28 28),(R u101 Z2304 101),Z3828,(R Z991 u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1054,Z2408,Z3886⟩,⟨(R u71 Z366 71),Z1358,(R u57 Z3013 57),(R Z3997 u62 62)⟩,⟨Z605,Z1581,Z3335,Z605⟩,⟨(R u1 Z814 1),(R u101 Z1933 101),Z3645,(R u1 Z814 1)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u7 Z1137 7),(R u54 (R u50 Z2560 50) 54),Z3914⟩,⟨(R u26 Z443 26),Z1428,(R u121 Z3136 121),Z4039⟩,⟨Z682,Z1603,Z3424,Z682⟩,⟨(R u50 (R u26 Z884 26) 50),(R u121 (R u106 Z2100 106) 121),Z3721,(R u50 (R u26 Z884 26) 50)⟩⟩,⟨⟨Z178,(R u56 Z1200 56),Z2806,Z3945⟩,⟨Z497,Z1496,Z3225,Z4066⟩,⟨(R u71 Z740 71),Z1658,Z3505,(R u71 Z740 71)⟩,⟨Z940,Z2190,Z3776,Z940⟩⟩,⟨⟨(R u71 Z320 71),(R u57 Z1248 57),(R u57 Z2924 57),Z3969⟩,⟨(R (R Z570 u28 28) u44 44),Z1555,Z3294,Z4102⟩,⟨(R u48 Z774 48),Z1791,Z3575,(R u48 Z774 48)⟩,⟨(R (R Z995 u28 28) u52 52),(R (R (R Z2354 u38 38) u42 42) u62 62),Z3832,(R (R Z995 u28 28) u52 52)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z1075 u69 69),(R (R u48 (R Z2459 u40 40) 48) u64 64),Z3898⟩,⟨(R u1 Z396 1),(R Z1364 u28 28),(R u124 Z3096 124),(R Z4002 u22 22)⟩,⟨Z631,Z1585,Z3351,Z631⟩,⟨(R u65 Z840 65),(R Z1957 u118 118),Z3654,(R u65 Z840 65)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u71 Z1163 71),(R Z2616 u52 52),(R Z3923 u107 107)⟩,⟨(R u26 Z457 26),(R u124 Z1438 124),(R u121 Z3144 121),(R Z4048 u62 62)⟩,⟨Z700,(R (R Z1627 u28 28) u30 30),Z3436,Z700⟩,⟨(R (R Z914 u90 90) u114 114),(R u106 Z2156 106),Z3742,(R (R Z914 u90 90) u114 114)⟩⟩,⟨⟨(R Z189 u100 100),Z1210,(R Z2832 u53 53),Z3950⟩,⟨Z509,Z1528,(R Z3232 u64 64),Z4074⟩,⟨(R u71 Z749 71),(R u37 (R u1 Z1677 1) 37),Z3512,(R u71 Z749 71)⟩,⟨Z948,(R Z2195 u44 44),Z3786,Z948⟩⟩,⟨⟨(R u71 Z328 71),(R u121 Z1274 121),(R u57 Z2928 57),(R Z3978 u62 62)⟩,⟨Z583,Z1559,Z3317,(R Z4128 u62 62)⟩,⟨(R u48 Z778 48),(R (R (R (R u36 Z1843 36) u40 40) u44 44) u52 52),Z3589,(R u48 Z778 48)⟩,⟨Z1004,(R u106 Z2372 106),Z3840,Z1004⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1017,(R u48 Z2383 48),Z3875⟩,⟨Z334,(R (R (R u26 Z1309 26) u28 28) u30 30),(R u121 Z2942 121),Z3984⟩,⟨Z594,Z1566,Z3323,(R (R Z4145 u62 62) u107 107)⟩,⟨Z796,(R u101 Z1892 101),Z3614,Z796⟩⟩,⟨⟨(R u65 Z67 65),(R Z1124 u118 118),(R u57 (R u50 Z2497 50) 57),Z3906⟩,⟨(R u65 Z424 65),(R Z1390 u123 123),(R u124 (R (R Z3101 u122 122) u123 123) 124),(R Z4012 u22 22)⟩,⟨Z653,Z1591,Z3385,Z653⟩,⟨Z859,(R u101 (R u71 Z1997 71) 101),Z3663,Z859⟩⟩,⟨⟨Z155,(R u71 Z1174 71),(R Z2644 u123 123),Z3937⟩,⟨Z477,(R Z1470 u30 30),Z3200,Z4054⟩,⟨(R u7 Z713 7),(R (R (R Z1632 u28 28) u30 30) u64 64),Z3454,(R u7 Z713 7)⟩,⟨Z921,(R (R u106 Z2168 106) u122 122),Z3758,Z921⟩⟩,⟨⟨Z287,Z1225,(R Z2856 u120 120),Z3960⟩,⟨(R Z541 u107 107),Z1536,Z3246,Z4084⟩,⟨Z764,(R u101 (R u65 Z1704 65) 101),Z3564,Z764⟩,⟨Z966,(R u37 Z2287 37),Z3823,Z966⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1023,(R u48 Z2389 48),Z3883⟩,⟨(R u71 Z362 71),(R (R (R u26 Z1313 26) u30 30) u58 58),(R u57 Z3010 57),Z3989⟩,⟨Z598,Z1572,Z3328,(R Z4167 u62 62)⟩,⟨(R Z808 u112 112),(R u101 Z1899 101),Z3618,(R Z808 u112 112)⟩⟩,⟨⟨(R u65 Z71 65),Z1129,(R Z2537 u114 114),Z3910⟩,⟨Z436,Z1425,(R u57 Z3118 57),Z4035⟩,⟨(R Z678 u30 30),Z1597,Z3395,(R Z678 u30 30)⟩,⟨(R u26 Z878 26),(R u57 Z2076 57),Z3670,(R u26 Z878 26)⟩⟩,⟨⟨(R u36 Z160 36),(R u56 Z1189 56),(R (R (R Z2696 u100 100) u114 114) u120 120),(R Z3941 u22 22)⟩,⟨(R Z487 u90 90),Z1490,(R (R Z3209 u118 118) u122 122),(R Z4063 u62 62)⟩,⟨(R u71 Z733 71),Z1655,Z3500,(R u71 Z733 71)⟩,⟨Z932,Z2187,Z3762,Z932⟩⟩,⟨⟨(R Z296 u69 69),(R u57 (R u26 Z1242 26) 57),(R u57 Z2920 57),Z3965⟩,⟨Z551,Z1546,(R Z3262 u123 123),(R Z4099 u62 62)⟩,⟨(R u48 Z771 48),(R (R Z1761 u100 100) u114 114),Z3570,(R u48 Z771 48)⟩,⟨(R (R Z992 u28 28) u52 52),(R u101 Z2311 101),Z3829,(R (R Z992 u28 28) u52 52)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1058,(R (R Z2430 u107 107) u112 112),Z3895⟩,⟨(R u71 Z368 71),Z1359,(R u57 Z3014 57),Z3998⟩,⟨Z609,Z1582,Z3337,Z609⟩,⟨(R u1 Z817 1),(R u101 Z1936 101),Z3651,(R u1 Z817 1)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u7 Z1139 7),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3918⟩,⟨(R u26 Z446 26),(R u124 Z1429 124),(R u121 Z3137 121),Z4040⟩,⟨Z685,Z1604,Z3432,Z685⟩,⟨Z891,(R u121 Z2109 121),Z3722,Z891⟩⟩,⟨⟨Z179,(R u56 Z1201 56),(R u56 Z2811 56),Z3946⟩,⟨Z499,Z1497,Z3229,Z4068⟩,⟨(R u71 Z742 71),Z1659,Z3508,(R u71 Z742 71)⟩,⟨Z943,(R Z2191 u44 44),Z3778,Z943⟩⟩,⟨⟨(R u71 Z321 71),(R u57 Z1251 57),(R u57 Z2925 57),Z3970⟩,⟨(R (R Z571 u28 28) u44 44),Z1556,(R u124 Z3297 124),(R Z4116 u107 107)⟩,⟨Z775,(R (R Z1813 u100 100) u107 107),Z3577,Z775⟩,⟨(R (R Z996 u28 28) u52 52),(R u106 Z2361 106),Z3833,(R (R Z996 u28 28) u52 52)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1103,(R (R u48 (R (R Z2460 u40 40) u44 44) 48) u64 64),Z3899⟩,⟨(R u1 Z398 1),(R Z1365 u28 28),(R u124 Z3097 124),(R Z4004 u22 22)⟩,⟨Z635,Z1586,Z3353,Z635⟩,⟨(R u65 Z843 65),Z1958,Z3656,(R u65 Z843 65)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u71 Z1165 71),(R Z2618 u52 52),(R Z3924 u107 107)⟩,⟨(R Z462 u42 42),(R u124 Z1439 124),(R u121 Z3149 121),Z4049⟩,⟨Z701,(R (R (R Z1628 u28 28) u30 30) u64 64),Z3437,Z701⟩,⟨(R (R Z915 u90 90) u114 114),(R u106 Z2158 106),Z3743,(R (R Z915 u90 90) u114 114)⟩⟩,⟨⟨(R Z190 u100 100),Z1213,Z2843,(R Z3952 u107 107)⟩,⟨Z512,Z1529,(R Z3233 u64 64),(R Z4077 u62 62)⟩,⟨(R u71 Z751 71),(R u37 (R u1 Z1678 1) 37),Z3514,(R u71 Z751 71)⟩,⟨Z952,(R u124 (R u106 Z2265 106) 124),Z3787,Z952⟩⟩,⟨⟨(R u71 Z330 71),(R u121 Z1276 121),(R (R u57 Z2929 57) u58 58),Z3979⟩,⟨Z588,Z1560,Z3318,(R Z4129 u62 62)⟩,⟨Z785,(R (R (R (R u36 Z1844 36) u40 40) u44 44) u52 52),Z3591,Z785⟩,⟨Z1006,(R u106 Z2373 106),Z3854,Z1006⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2296215 ok2296215)
