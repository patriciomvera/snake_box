import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s2296182 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3244301) (lf 155653) (lf 155653)) (lf 53330676293657) (lf 1135012671898730668) (lf 123709890928797)) (node (node (lf 86321394720901) (lf 12214919222) (lf 86321394720901) (lf 86321394720901)) (lf 88858040197222780681601030) (lf 1728707) (lf 7046996005)) (node (node (lf 117108525703317) (lf 138549740404776) (lf 117108525703317) (lf 117108525703317)) (lf 6936768500368374268044) (lf 909391) (lf 138554371817676)) (node (node (lf 10404369013426501156891) (lf 15033172047) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 12282388627) (lf 53332287348761) (lf 8523849851))) (node (node (node (lf 873787397950718084) (lf 3277089) (lf 873787397950718084) (lf 873787397950718084)) (lf 123708011454621) (lf 69823216672815) (lf 69825364451415)) (node (node (lf 1433735) (lf 15436144742) (lf 1433735) (lf 1433735)) (lf 26940786663433) (lf 8486466157489704943750) (lf 131407277777095)) (node (node (lf 47830836371475) (lf 105565330604086) (lf 47830836371475) (lf 47830836371475)) (lf 11879702699) (lf 5704933395) (lf 1144045712696787118)) (node (node (lf 414347110381682700) (lf 139652339056726) (lf 414347110381682700) (lf 414347110381682700)) (lf 7010591510958326464662) (lf 15101272217) (lf 17114816699))) (node (node (node (lf 13221798021) (lf 3342663) (lf 13221798021) (lf 13221798021)) (lf 15235063971) (lf 140200551866543) (lf 53332690051105)) (node (node (lf 11879456905) (lf 117657945423896) (lf 11879456905) (lf 11879456905)) (lf 32438747504683) (lf 12175328519692063703106) (lf 1925227)) (node (node (lf 7896026205551422750854) (lf 116560715481146) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 26941055115281) (lf 414379549934632980) (lf 1007735)) (node (lf 4228128799) (lf 864792845495894168) (lf 14967070931) (lf 1139548160517701820))) (node (node (node (lf 84122371432581) (lf 3211631) (lf 84122371432581) (lf 84122371432581)) (lf 368677) (lf 106115691389105) (lf 1013431976714698912)) (node (node (lf 1220629) (lf 123155772080156) (lf 1220629) (lf 1220629)) (lf 1053937981860438178) (lf 7315497029) (lf 8389501035)) (node (node (lf 119307817394325) (lf 14227767363) (lf 119307817394325) (lf 119307817394325)) (lf 864788446912544936) (lf 4353854988144777674774) (lf 1728691)) (node (lf 14966579351) (lf 9224227824150620029098) (lf 53332555702301) (lf 1148555359906676926)))) (node (node (node (node (lf 548883) (lf 3244303) (lf 548883) (lf 548883)) (lf 87046201075363972919820304) (lf 35738356244511) (lf 139103053717709)) (node (node (lf 112711552868493) (lf 12886007872) (lf 112711552868493) (lf 112711552868493)) (lf 127004935774371) (lf 46734412128261) (lf 57181181870116)) (node (node (lf 954848893111279762) (lf 105564659515436) (lf 954848893111279762) (lf 954848893111279762)) (lf 8707709976289488437388) (lf 1958095) (lf 8523735147)) (node (node (lf 102814874558611) (lf 16912449615) (lf 102814874558611) (lf 102814874558611)) (lf 1499191) (lf 14564384981) (lf 8523833451))) (node (node (node (lf 4630585349) (lf 3309863) (lf 4630585349) (lf 4630585349)) (lf 123708011454609) (lf 106115691405495) (lf 105785658223678075989245982)) (node (node (lf 927837191354318982) (lf 17046757502) (lf 927837191354318982) (lf 927837191354318982)) (lf 468400752277372964) (lf 15638143175) (lf 1044962122311188646)) (node (node (lf 84023517546408279781031942) (lf 13893025846) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 12819226795) (lf 14430150867) (lf 7449976881)) (node (node (lf 121506840682651) (lf 138553901154406) (lf 121506840682651) (lf 121506840682651)) (lf 855785096552431766) (lf 6376104027) (lf 68727732019293))) (node (node (node (lf 188423) (lf 3260747) (lf 188423) (lf 188423)) (lf 15235113123) (lf 7084410014100092207262) (lf 436900847076180048)) (node (node (lf 14027202705) (lf 139648178307096) (lf 14027202705) (lf 14027202705)) (lf 58827831861283) (lf 1925325) (lf 7449960491)) (node (node (lf 48930482233367) (lf 138550948364346) (lf 48930482233367) (lf 48930482233367)) (lf 3288702993) (lf 121510330785989) (lf 1007715)) (node (lf 4228112407) (lf 549473243359494186) (lf 9224371956933029675162) (lf 69826438225983))) (node (node (node (lf 10268778629) (lf 3252619) (lf 10268778629) (lf 10268778629)) (lf 94569275629730) (lf 869299194305118384) (lf 843875)) (node (node (lf 5704425491) (lf 94569274638376) (lf 5704425491) (lf 5704425491)) (lf 216197523944275980) (lf 14027432133) (lf 1024109)) (node (node (lf 7969714099905612644488) (lf 15033172035) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1466419) (lf 122610110881943) (lf 8523800631)) (node (lf 35736342749213) (lf 9224227823600260169882) (lf 68725718556701) (lf 3227907)))) (node (node (node (node (lf 1204357) (lf 3211543) (lf 1204357) (lf 1204357)) (lf 106113677910169) (lf 69823350956087) (lf 9298167940976811344076)) (node (node (lf 918820095555379332) (lf 1695879) (lf 918820095555379332) (lf 918820095555379332)) (lf 127005875298467) (lf 13758931077) (lf 61029808365607)) (node (node (lf 1237015) (lf 13892943916) (lf 1237015) (lf 1237015)) (lf 4228259887) (lf 12396644407632502292496) (lf 69826438324327)) (node (node (lf 837756402579759250) (lf 117661971955796) (lf 837756402579759250) (lf 837756402579759250)) (lf 279253416822489110) (lf 1777879) (lf 8255135803))) (node (node (node (lf 9463472261) (lf 3350935) (lf 9463472261) (lf 9463472261)) (lf 2885984291) (lf 106115691372719) (lf 140202699612375)) (node (node (lf 5435957261) (lf 100065759117336) (lf 5435957261) (lf 5435957261)) (lf 101716705222823) (lf 15638077577) (lf 860263)) (node (node (lf 100615985504407) (lf 126456051843126) (lf 100615985504407) (lf 100615985504407)) (lf 16040583343) (lf 14430134419) (lf 7315529777)) (node (lf 6936696433977169445004) (lf 12953526455) (lf 6376087579) (lf 68727664902236))) (node (node (node (lf 1237127) (lf 3244369) (lf 1237127) (lf 1237127)) (lf 2751766563) (lf 35738356162593) (lf 436900846807679008)) (node (node (lf 3025491222364862709779) (lf 102265050841116) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 96218878664867) (lf 1925315) (lf 15906726115)) (node (node (lf 396330512580509704) (lf 12885549120) (lf 396330512580509704) (lf 396330512580509704)) (lf 4362477585) (lf 972894631594852500) (lf 811059)) (node (lf 10805829787) (lf 105016045559979) (lf 53332555816989) (lf 572024230268092478))) (node (node (node (lf 6198790635083801870468) (lf 10200743943) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1368103) (lf 869298094524989600) (lf 6913024035)) (node (node (lf 5704458261) (lf 11274838056) (lf 5704458261) (lf 5704458261)) (lf 486415151055273996) (lf 15906480325) (lf 8389500973)) (node (node (lf 1269787) (lf 16912449603) (lf 1269787) (lf 1269787)) (lf 417811) (lf 999917878962176198) (lf 15638143161)) (node (lf 53330676293663) (lf 103916399599773) (lf 123709890978005) (lf 3326211)))) (node (node (node (node (lf 1335431) (lf 3244315) (lf 1335431) (lf 1335431)) (lf 106113677893785) (lf 34638576148511) (lf 69825498701915)) (node (node (lf 1302673) (lf 14362402902) (lf 1302673) (lf 1302673)) (lf 8486322024707362447494) (lf 1630279) (lf 4058752127208773959718)) (node (node (lf 30238650343447) (lf 126455380754476) (lf 30238650343447) (lf 30238650343447)) (lf 7449468971) (lf 1008921229322190992) (lf 140203773485231)) (node (node (lf 18143888236557) (lf 139652204838996) (lf 18143888236557) (lf 18143888236557)) (lf 531458844581478422) (lf 1777877) (lf 16980599003))) (node (node (node (lf 11074117765) (lf 3162439) (lf 11074117765) (lf 11074117765)) (lf 3615787041520735256611) (lf 140200686117023) (lf 9371954918371161129118)) (node (node (lf 3288604689) (lf 13087473688) (lf 3288604689) (lf 3288604689)) (lf 8560118005452542083208) (lf 1044953874094915720) (lf 1908967)) (node (node (lf 118209782210711) (lf 12482797626) (lf 118209782210711) (lf 118209782210711)) (lf 35737416622121) (lf 48933972369477) (lf 495455339618631728)) (node (lf 8117414155484147122316) (lf 106115288604825) (lf 14967087323) (lf 139104127525053))) (node (node (node (lf 22541666164741) (lf 3211615) (lf 22541666164741) (lf 22541666164741)) (lf 24741763391493) (lf 35738289045536) (lf 123710025212065)) (node (node (lf 10403111059) (lf 10469629980) (lf 10403111059) (lf 10403111059)) (lf 129205167038635) (lf 5436448837) (lf 15772442795)) (node (node (lf 101715631349911) (lf 123158187999296) (lf 101715631349911) (lf 101715631349911)) (lf 106114751766697) (lf 47834326425623) (lf 2056403)) (node (lf 10671579287) (lf 138001528610971) (lf 53332555767885) (lf 140204511707358))) (node (node (node (lf 42334217674757) (lf 11275395112) (lf 42334217674757) (lf 42334217674757)) (lf 56628003282983) (lf 680003) (lf 1053968771877191842)) (node (node (lf 86321931657363) (lf 116559507521576) (lf 86321931657363) (lf 86321931657363)) (lf 130303739125925) (lf 8707854109071898083468) (lf 7315497005)) (node (node (lf 50031738724379) (lf 14227767375) (lf 50031738724379) (lf 50031738724379)) (lf 3959840803) (lf 999917328870719638) (lf 15571026104)) (node (lf 53328528777233) (lf 139101174472877) (lf 121510733455517) (lf 3227913))))) (node (node (node (node (node (lf 286725) (lf 3326221) (lf 286725) (lf 286725)) (lf 53330676293649) (lf 1564735) (lf 139103322218701)) (node (node (lf 95117487743109) (lf 12482723847) (lf 95117487743109) (lf 95117487743109)) (lf 88859811084653856798556166) (lf 1859779) (lf 7315431461)) (node (node (lf 117108257235077) (lf 139649252048936) (lf 117108257235077) (lf 117108257235077)) (lf 8707709976289488486564) (lf 1712335) (lf 130307833036972)) (node (node (lf 10404369013426501148690) (lf 15034081376) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 12550824099) (lf 53332287332377) (lf 8389615723))) (node (node (node (lf 1089541) (lf 3162407) (lf 1089541) (lf 1089541)) (lf 106113677861009) (lf 69823216672799) (lf 69825364418591)) (node (node (lf 1433759) (lf 16912449543) (lf 1433759) (lf 1433759)) (lf 57727649128487) (lf 14027382981) (lf 131407143526567)) (node (node (lf 47832446984211) (lf 12214362166) (lf 47832446984211) (lf 47832446984211)) (lf 12819243183) (lf 6107619411) (lf 1144045712428351662)) (node (node (lf 414348759850450956) (lf 126458870415456) (lf 414348759850450956) (lf 414348759850450956)) (lf 855785096552530086) (lf 15101272217) (lf 16846250171))) (node (node (node (lf 7231862348606289805445) (lf 3162443) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11476983971) (lf 140200551866527) (lf 53332690018337)) (node (node (lf 14026940553) (lf 123155503644696) (lf 14026940553) (lf 14026940553)) (lf 32438613270563) (lf 1695949) (lf 7449976939)) (node (node (lf 1253401) (lf 117660227125306) (lf 1253401) (lf 1253401)) (lf 3288703017) (lf 396363501956268052) (lf 974947)) (node (lf 2080595991) (lf 1531963) (lf 16846151899) (lf 139104060407996))) (node (node (node (lf 92918464454789) (lf 3285391) (lf 92918464454789) (lf 92918464454789)) (lf 303109) (lf 106115557171361) (lf 1013431976446263456)) (node (node (lf 46730922074131) (lf 126454307012636) (lf 46730922074131) (lf 46730922074131)) (lf 1053944579064430763) (lf 5167947789) (lf 7315742765)) (node (node (lf 101715094446217) (lf 14228676692) (lf 101715094446217) (lf 101715094446217)) (lf 797232803100295312) (lf 4353854987594686316566) (lf 137454121795762)) (node (lf 14966841503) (lf 9224227824150620029082) (lf 68725987057693) (lf 3162371)))) (node (node (node (node (lf 548899) (lf 3260687) (lf 548899) (lf 548899)) (lf 88521357631641) (lf 69823350956091) (lf 121510330736797)) (node (node (lf 95118293049477) (lf 1597447) (lf 95118293049477) (lf 95118293049477)) (lf 100617059377319) (lf 5704818693) (lf 59380205125668)) (node (node (lf 954846693886673028) (lf 11543273516) (lf 954846693886673028) (lf 954846693886673028)) (lf 1433647) (lf 1712209) (lf 8523735143)) (node (node (lf 120409073885339) (lf 16913129596) (lf 120409073885339) (lf 120409073885339)) (lf 34638307680279) (lf 119311441764505) (lf 8523833435))) (node (node (node (lf 2483134469) (lf 3195179) (lf 2483134469) (lf 2483134469)) (lf 7084274890716363292816) (lf 106115691405487) (lf 140202833862875)) (node (node (lf 1187857) (lf 85772107743256) (lf 1187857) (lf 1187857)) (lf 468396903785332744) (lf 15638077637) (lf 1071984270166769830)) (node (node (lf 87421443301523) (lf 116560447045686) (lf 87421443301523) (lf 87421443301523)) (lf 16040452267) (lf 14698586323) (lf 7449944145)) (node (node (lf 103914654638229) (lf 139653412798566) (lf 103914654638229) (lf 103914654638229)) (lf 855784546461073558) (lf 6241869851) (lf 68727664902236))) (node (node (node (lf 319495) (lf 3293515) (lf 319495) (lf 319495)) (lf 8338730055520019054755) (lf 9371810785588483047582) (lf 3579091739248066953248)) (node (node (lf 7674638256168252833928) (lf 92369446043676) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 10994520702001000833058) (lf 1794255) (lf 7181459499)) (node (node (lf 48930482233353) (lf 139650460008506) (lf 48930482233353) (lf 48930482233353)) (lf 35737416572945) (lf 117112149942421) (lf 1007699)) (node (lf 6375596055) (lf 549473243359494170) (lf 1810525) (lf 572024230805094494))) (node (node (node (lf 11342520453) (lf 3187075) (lf 11342520453) (lf 11342520453)) (lf 92370051022980) (lf 869299194305118368) (lf 876643)) (node (node (lf 1946361877) (lf 100066832859176) (lf 1946361877) (lf 1946361877)) (lf 486415151055323172) (lf 14832771277) (lf 893005)) (node (node (lf 7969822186296669536392) (lf 15033983072) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 450611) (lf 119311441649815) (lf 7986798679)) (node (lf 53328528793629) (lf 106115557187757) (lf 68725718491165) (lf 3252619)))) (node (node (node (node (lf 1335429) (lf 3227927) (lf 1335429) (lf 1335429)) (lf 123705863954585) (lf 69823350956079) (lf 8265136760400524181660)) (node (node (lf 385041) (lf 14227767303) (lf 385041) (lf 385041)) (lf 127005875364007) (lf 14295801989) (lf 65428391780391)) (node (node (lf 17044108140563) (lf 116559775957036) (lf 17044108140563) (lf 17044108140563)) (lf 7449485359) (lf 15101206733) (lf 110621361574202983892762670)) (node (node (lf 981871590655615122) (lf 123159530176596) (lf 981871590655615122) (lf 981871590655615122)) (lf 531458844581576742) (lf 14564384921) (lf 114248139091603012690067514))) (node (node (node (lf 11074084997) (lf 3178821) (lf 11074084997) (lf 11074084997)) (lf 2886000675) (lf 106115691372703) (lf 140202699612319)) (node (node (lf 2214731785) (lf 102264782405656) (lf 2214731785) (lf 2214731785)) (lf 128104984289447) (lf 1044953874766020804) (lf 7047274537)) (node (node (lf 118208171548823) (lf 138550679928886) (lf 118208171548823) (lf 118208171548823)) (lf 8781505959783715651750) (lf 14698569875) (lf 7047094321)) (node (lf 8117288054694580748428) (lf 101717107875993) (lf 6107586587) (lf 8389492828))) (node (node (node (lf 1368199) (lf 3342673) (lf 1368199) (lf 1368199)) (lf 3020202019) (lf 35738289045536) (lf 436899747296051232)) (node (node (lf 10134659219) (lf 105563585773596) (lf 10134659219) (lf 10134659219)) (lf 102816082665643) (lf 1925339) (lf 15906726059)) (node (node (lf 396334361072549896) (lf 13893107776) (lf 396334361072549896) (lf 396334361072549896)) (lf 97318524526761) (lf 990909030104334484) (lf 679987)) (node (lf 10805829783) (lf 103916399648923) (lf 68725718605909) (lf 572022031244836926))) (node (node (node (lf 1155085) (lf 10201653272) (lf 1155085) (lf 1155085)) (lf 30239321546787) (lf 1597507) (lf 15772475619)) (node (node (lf 46731190509573) (lf 13087604776) (lf 46731190509573) (lf 46731190509573)) (lf 97318390292645) (lf 15906611405) (lf 7315497005)) (node (node (lf 32437673631771) (lf 16913031292) (lf 32437673631771) (lf 32437673631771)) (lf 3959873587) (lf 999917878962176150) (lf 1900760)) (node (lf 35736342732825) (lf 139100906021037) (lf 139103322218715) (lf 3350935)))) (node (node (node (node (lf 1335443) (lf 3277083) (lf 1335443) (lf 1335443)) (lf 123705863938201) (lf 69823216705591) (lf 69825498701911)) (node (node (lf 1433745) (lf 15033171975) (lf 1433745) (lf 1433745)) (lf 8486322024707295297670) (lf 12027664488512300269574) (lf 4353900032388126785574)) (node (node (lf 47830836387863) (lf 138550008840236) (lf 47830836387863) (lf 47830836387863)) (lf 4228243495) (lf 1728595) (lf 140203773452463)) (node (node (lf 51129505521677) (lf 123159664394326) (lf 51129505521677) (lf 51129505521677)) (lf 105015777091751) (lf 14564368537) (lf 16980598971))) (node (node (node (lf 13221601413) (lf 3211591) (lf 13221601413) (lf 13221601413)) (lf 11208532131) (lf 105015911309487) (lf 9371950412022486253726)) (node (node (lf 5436088337) (lf 10201194520) (lf 5436088337) (lf 5436088337)) (lf 8560118009301034123400) (lf 1044953874766020744) (lf 15638257833)) (node (node (lf 6715326495144419672198) (lf 13087752250) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 3288719401) (lf 51132995625029) (lf 60480387940400)) (node (lf 8117414157133615890572) (lf 12953526441) (lf 14832853203) (lf 139105000063196))) (node (node (node (lf 22541666230281) (lf 3277151) (lf 22541666230281) (lf 22541666230281)) (lf 3020234789) (lf 35738289045536) (lf 1013431976714764496)) (node (node (lf 12013723795) (lf 13892812828) (lf 12013723795) (lf 12013723795)) (lf 102816082649251) (lf 6241787981) (lf 9224444023324234498218)) (node (node (lf 101715094462601) (lf 126456722931776) (lf 101715094462601) (lf 101715094462601)) (lf 97318390276241) (lf 4353854988144777773126) (lf 2056371)) (node (lf 12819095707) (lf 102816351084699) (lf 68725987057749) (lf 140204511707326))) (node (node (node (lf 42334217805837) (lf 11543085063) (lf 42334217805837) (lf 42334217805837)) (lf 56628540153895) (lf 811075) (lf 7047241797)) (node (node (lf 117108257235091) (lf 117659019165736) (lf 117108257235091) (lf 117108257235091)) (lf 130303739125901) (lf 663631) (lf 68726792233005)) (node (node (lf 50029859659795) (lf 14228774996) (lf 50029859659795) (lf 50029859659795)) (lf 3959840787) (lf 1777753) (lf 15571026104)) (node (lf 53330676293661) (lf 139101174472861) (lf 139103053766813) (lf 3326217))))) (node (node (node (node (node (lf 286727) (lf 3162383) (lf 286727) (lf 286727)) (lf 87045020344130017658339344) (lf 35738356244535) (lf 123709890863261)) (node (node (lf 95118293082253) (lf 12483354682) (lf 95118293082253) (lf 95118293082253)) (lf 88859811120685952352403462) (lf 1613893) (lf 59380608024644)) (node (node (lf 117108525670533) (lf 100067101294636) (lf 117108525670533) (lf 117108525670533)) (lf 8707709976289488486540) (lf 1695943) (lf 1957999)) (node (node (lf 102815008792731) (lf 15435874383) (lf 102815008792731) (lf 102815008792731)) (lf 12550824083) (lf 123709622509781) (lf 8389615707))) (node (node (node (lf 872488965) (lf 3211559) (lf 872488965) (lf 872488965)) (lf 123705863905425) (lf 96114251527134608856825886) (lf 105784551419033653416149022)) (node (node (lf 1695903) (lf 16912539772) (lf 1695903) (lf 1695903)) (lf 57727112241161) (lf 15637995717) (lf 1071984270166999238)) (node (node (lf 47832447049751) (lf 13087719478) (lf 47832447049751) (lf 47832447049751)) (lf 16040468655) (lf 5839151123) (lf 7449976937)) (node (node (lf 88521223397525) (lf 138553498501216) (lf 88521223397525) (lf 88521223397525)) (lf 855785096552530070) (lf 1777817) (lf 16846119099))) (node (node (node (lf 1105927) (lf 3195211) (lf 1105927) (lf 1105927)) (lf 15235080355) (lf 140200551833775) (lf 53332555735073)) (node (node (lf 11879587985) (lf 126454038577176) (lf 11879587985) (lf 11879587985)) (lf 58826892337187) (lf 1679555) (lf 7315742763)) (node (node (lf 18143619768341) (lf 123157785346106) (lf 18143619768341) (lf 18143619768341)) (lf 35737416605713) (lf 414377900465750036) (lf 974931)) (node (lf 4228112411) (lf 34638576050203) (lf 14967070875) (lf 2089087))) (node (node (node (lf 9731907717) (lf 3309935) (lf 9731907717) (lf 9731907717)) (lf 95119098552483) (lf 106115288670369) (lf 1013430876934635680)) (node (node (lf 1946329107) (lf 138548935098396) (lf 1946329107) (lf 1946329107)) (lf 1053944579064422562) (lf 7315628109) (lf 7315742765)) (node (node (lf 119309428007061) (lf 14362001475) (lf 119309428007061) (lf 119309428007061)) (lf 864788446912512144) (lf 122610110882003) (lf 8523800679)) (node (lf 1318945) (lf 9224227824150619963546) (lf 68725718556749) (lf 3187075)))) (node (node (node (node (lf 9518817198302440767492) (lf 3293455) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 106113677910173) (lf 35738356211759) (lf 139103053717661)) (node (node (lf 112710479093893) (lf 1105987) (lf 112710479093893) (lf 112710479093893)) (lf 127005875314855) (lf 11953868503918561476612) (lf 59380607778852)) (node (node (lf 954848892909928580) (lf 13087637548) (lf 954848892909928580) (lf 954848892909928580)) (lf 3288719403) (lf 6510223437) (lf 7449927727)) (node (node (lf 102815008776339) (lf 17046683727) (lf 102815008776339) (lf 102815008776339)) (lf 34638307581975) (lf 15101272279) (lf 8523833403))) (node (node (node (lf 4630618117) (lf 3309867) (lf 4630618117) (lf 4630618117)) (lf 8264866511433774596240) (lf 106115691405471) (lf 140202833862871)) (node (node (lf 1140957193) (lf 92369177608216) (lf 1140957193) (lf 1140957193)) (lf 468400752277372936) (lf 15637979273) (lf 1071983720075411622)) (node (node (lf 100615582834835) (lf 117659958689846) (lf 100615582834835) (lf 100615582834835)) (lf 12819226791) (lf 14295916691) (lf 7449944113)) (node (node (lf 121508719763613) (lf 139654889193596) (lf 121508719763613) (lf 121508719763613)) (lf 106115288719529) (lf 6376087635) (lf 8389607532))) (node (node (node (lf 581639) (lf 3342667) (lf 581639) (lf 581639)) (lf 1351717) (lf 9371806279240076607646) (lf 436900847076180000)) (node (node (lf 1204243) (lf 94568469331996) (lf 1204243) (lf 1204243)) (lf 10994736874783114616866) (lf 1925327) (lf 4501501009324950700074)) (node (node (lf 144128933447761928) (lf 12885450816) (lf 144128933447761928) (lf 144128933447761928)) (lf 4362477609) (lf 990910679573217476) (lf 1007667)) (node (lf 6375858207) (lf 549471593488007194) (lf 53332555817045) (lf 572024230805094462))) (node (node (node (lf 10268844169) (lf 3219847) (lf 10268844169) (lf 10268844169)) (lf 94569074278532) (lf 869299194305052832) (lf 811043)) (node (node (lf 46731190542357) (lf 102265856147496) (lf 46731190542357) (lf 46731190542357)) (lf 486415151055323148) (lf 15906513101) (lf 892973)) (node (node (lf 7969822190145161576584) (lf 15435874371) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 483379) (lf 122609976631495) (lf 7986798647)) (node (lf 35736342749209) (lf 106115557187741) (lf 105181121531399715726917660) (lf 3285391)))) (node (node (node (node (lf 1597573) (lf 3277079) (lf 1597573) (lf 1597573)) (lf 123708011454623) (lf 69823350956063) (lf 1826911)) (node (node (lf 9961593105864873607174) (lf 14228185172) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 6715398561535624495238) (lf 117111747289221) (lf 4353927054535982596166)) (node (node (lf 30238247673875) (lf 117659287601196) (lf 30238247673875) (lf 30238247673875)) (lf 3154468903) (lf 14027432081) (lf 140203773485287)) (node (node (lf 981886983952621714) (lf 126458065109076) (lf 981886983952621714) (lf 981886983952621714)) (lf 531458844581576726) (lf 15101272277) (lf 17114833147))) (node (node (node (lf 13221568645) (lf 3227973) (lf 13221568645) (lf 13221568645)) (lf 6644097059) (lf 140200686117047) (lf 140202699579551)) (node (node (lf 3288473609) (lf 105563317338136) (lf 3288473609) (lf 3288473609)) (lf 128105521160359) (lf 972891882010476680) (lf 7047274537)) (node (node (lf 118209782161559) (lf 139650191573046) (lf 118209782161559) (lf 118209782161559)) (lf 1450033) (lf 8043744303020015894674) (lf 60480388137040)) (node (lf 8117414157133615939732) (lf 12416639145) (lf 8255135771) (lf 139105067180253))) (node (node (node (lf 1630343) (lf 3178845) (lf 1630343) (lf 1630343)) (lf 303139) (lf 4362584112) (lf 123710025212121)) (node (node (lf 10403094675) (lf 10469531676) (lf 10403094675) (lf 10403094675)) (lf 129204361732267) (lf 1053962173398220994) (lf 16040943843)) (node (node (lf 396334361072533512) (lf 116561118134336) (lf 396334361072533512) (lf 396334361072533512)) (lf 106114751783085) (lf 990910679573102740) (lf 549504032302579762)) (node (lf 12819112095) (lf 105015911276699) (lf 51133398294557) (lf 4686022498755334094910))) (node (node (node (lf 24740957921293) (lf 10470088732) (lf 24740957921293) (lf 24740957921293)) (lf 56627600613411) (lf 565315) (lf 15504007331)) (node (node (lf 5704491029) (lf 11274936360) (lf 5704491029) (lf 5704491029)) (lf 97318390292621) (lf 14832738445) (lf 8389501005)) (node (node (lf 32437539397651) (lf 17046683715) (lf 32437539397651) (lf 32437539397651)) (lf 3691405347) (lf 972895731106496662) (lf 1900728)) (node (lf 53328528777241) (lf 139100906021021) (lf 123709890977949) (lf 3178761)))) (node (node (node (node (lf 1597587) (lf 3326235) (lf 1597587) (lf 1597587)) (lf 106113677893777) (lf 69823216705583) (lf 53332690001951)) (node (node (lf 1695889) (lf 15033491552) (lf 1695889) (lf 1695889)) (lf 1384489) (lf 12027736546106338197510) (lf 4353927054535982366758)) (node (node (lf 47832447000599) (lf 139649520484396) (lf 47832447000599) (lf 47832447000599)) (lf 7449468967) (lf 5839167571) (lf 1144045712696983758)) (node (node (lf 144131132739452940) (lf 126458199326806) (lf 144131132739452940) (lf 144131132739452940)) (lf 105015777091735) (lf 14564368537) (lf 17114816747))) (node (node (node (lf 11074183301) (lf 3227975) (lf 11074183301) (lf 11074183301)) (lf 11476967587) (lf 105015911309471) (lf 1843297)) (node (node (lf 10805715085) (lf 13892780056) (lf 10805715085) (lf 10805715085)) (lf 8560118009301034107016) (lf 1044953874766004360) (lf 15638257833)) (node (node (lf 7895918115861830975622) (lf 12482895930) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 4362477615) (lf 51133264076869) (lf 60480119504944)) (node (lf 1302559) (lf 12953526425) (lf 16846135515) (lf 139105000063164))) (node (node (node (lf 9739988966106397196292) (lf 3318163) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 335909) (lf 4362469408) (lf 8302034753247350751392)) (node (node (lf 14161240211) (lf 116558702215196) (lf 14161240211) (lf 14161240211)) (lf 129205167022243) (lf 7315529805) (lf 1941613)) (node (node (lf 88520954912905) (lf 138551351017536) (lf 88520954912905) (lf 88520954912905)) (lf 106114751766673) (lf 4353854988144777773078) (lf 1859795)) (node (lf 14966579355) (lf 138001260044443) (lf 53332555767837) (lf 140204511576254))) (node (node (node (lf 9887797112474236461060) (lf 11543830572) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 56628540137507) (lf 1614019) (lf 7315677253)) (node (node (lf 117108525670547) (lf 123156577386536) (lf 117108525670547) (lf 117108525670547)) (lf 130304007577765) (lf 647239) (lf 139104127639725)) (node (node (lf 50031738740763) (lf 14362001487) (lf 50031738740763) (lf 50031738740763)) (lf 12550856883) (lf 53332287348821) (lf 15571026104)) (node (lf 35736342700049) (lf 139100905906333) (lf 123709890928845) (lf 3178765))))) (node (node (node (node (node (lf 286739) (lf 3211535) (lf 286739) (lf 286739)) (lf 87046200935750735069642768) (lf 35738356244527) (lf 139103322218653)) (node (node (lf 112710479126669) (lf 12885426183) (lf 112710479126669) (lf 112710479126669)) (lf 100616656707747) (lf 5704884293) (lf 59380608024612)) (node (node (lf 702645114753925252) (lf 102266124582956) (lf 702645114753925252) (lf 702645114753925252)) (lf 8707709974640019669132) (lf 1827023) (lf 7449960551)) (node (node (lf 120407194837147) (lf 15436734566) (lf 120407194837147) (lf 120407194837147)) (lf 837769598262853778) (lf 14564384981) (lf 8389615675))) (node (node (node (lf 2483101701) (lf 3227943) (lf 2483101701) (lf 2483101701)) (lf 123708011454617) (lf 96114251522628260181950494) (lf 105785658228184424664121374)) (node (node (lf 1695919) (lf 17046683655) (lf 1695919) (lf 1695919)) (lf 216195324652584968) (lf 15638077639) (lf 1071984270166999206)) (node (node (lf 84023517438318590189256710) (lf 12214460470) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 11745452199) (lf 6107586579) (lf 7449976913)) (node (node (lf 88521223397517) (lf 139653010145376) (lf 88521223397517) (lf 88521223397517)) (lf 828762948696850582) (lf 1794139) (lf 2072701))) (node (node (node (lf 73735) (lf 3244363) (lf 73735) (lf 73735)) (lf 12013887651) (lf 140200551833759) (lf 53332287299617)) (node (node (lf 14027071633) (lf 138548666662936) (lf 14027071633) (lf 14027071633)) (lf 58827831877675) (lf 1794253) (lf 7449960547)) (node (node (lf 18143619768329) (lf 126456320278586) (lf 18143619768329) (lf 18143619768329)) (lf 4362477613) (lf 414379549934518292) (lf 974899)) (node (lf 6375596059) (lf 279255615845777434) (lf 14698569883) (lf 69827243663423))) (node (node (node (lf 92919001325701) (lf 3342703) (lf 92919001325701) (lf 92919001325701)) (lf 95119098552453) (lf 7121298999747529801888) (lf 1859683)) (node (node (lf 46731190509587) (lf 139648446742556) (lf 46731190509587) (lf 46731190509587)) (lf 1417261) (lf 6241755149) (lf 68726792478765)) (node (node (lf 6789122479188201341064) (lf 14362894422) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 864788446778294416) (lf 119311441748167) (lf 8523800663)) (node (lf 18144022470681) (lf 9224218816401005428890) (lf 51132995575837) (lf 3195139)))) (node (node (node (node (lf 1106053) (lf 3326223) (lf 1106053) (lf 1106053)) (lf 123705863954589) (lf 35738356211743) (lf 139103053652125)) (node (node (lf 112711552966797) (lf 1597575) (lf 112711552966797) (lf 112711552966797)) (lf 127005338427555) (lf 14295867589) (lf 1892455)) (node (node (lf 954848893111279748) (lf 11543371820) (lf 954848893111279748) (lf 954848893111279748)) (lf 3288719399) (lf 6510223377) (lf 8523735087)) (node (node (lf 120409073868947) (lf 17047347326) (lf 120409073868947) (lf 120409073868947)) (lf 65425170161703) (lf 123709622509721) (lf 8255266875))) (node (node (node (lf 4630814725) (lf 3277119) (lf 4630814725) (lf 4630814725)) (lf 8265006124671624741008) (lf 140200686117051) (lf 140202833862815)) (node (node (lf 2214731789) (lf 94568200896536) (lf 2214731789) (lf 2214731789)) (lf 468400752277356552) (lf 15638143185) (lf 1908841)) (node (node (lf 118207768879251) (lf 123157516910646) (lf 118207768879251) (lf 118207768879251)) (lf 16040452263) (lf 14698602707) (lf 7449747505)) (node (lf 121508719730829) (lf 106115288719513) (lf 8255168603) (lf 8389607516))) (node (node (node (lf 1122439) (lf 3178833) (lf 1122439) (lf 1122439)) (lf 24741763391523) (lf 1581121) (lf 436900847076114464)) (node (node (lf 1812127763) (lf 100066027552796) (lf 1812127763) (lf 1812127763)) (lf 10994736881380318601250) (lf 1794243) (lf 16040960235)) (node (node (lf 396334361072549908) (lf 13087801408) (lf 396334361072549908) (lf 396334361072549908)) (lf 3288670225) (lf 990910679573217428) (lf 811091)) (node (lf 3468267126628559306774) (lf 105016045559987) (lf 68725987057755) (lf 572024230804963390))) (node (node (node (lf 11342651529) (lf 3277179) (lf 11342651529) (lf 11342651529)) (lf 94569275629700) (lf 869299194036617376) (lf 7181492323)) (node (node (lf 1677893637) (lf 105564391079976) (lf 1677893637) (lf 1677893637)) (lf 486413501586505740) (lf 14832738501) (lf 8389501005)) (node (node (lf 7969822190145161560200) (lf 15436636262) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 417827) (lf 122609976533143) (lf 7986667575)) (node (lf 53328528793625) (lf 139101174472891) (lf 105181121517887267174711324) (lf 3293443)))) (node (node (node (node (lf 1204359) (lf 3195163) (lf 1204359) (lf 1204359)) (lf 88521223381137) (lf 34638576148527) (lf 53332690034775)) (node (node (lf 1187975) (lf 14362001415) (lf 1187975) (lf 1187975)) (lf 8486285992611741450374) (lf 954875284410613892) (lf 4353927054535982596134)) (node (node (lf 47830433718291) (lf 123156845821996) (lf 47830433718291) (lf 47830433718291)) (lf 4228243499) (lf 15101206673) (lf 131407411994799)) (node (node (lf 1286173) (lf 138552693194836) (lf 1286173) (lf 1286173)) (lf 531454995955236886) (lf 15101272277) (lf 16980599019))) (node (node (node (lf 10000375941) (lf 3293509) (lf 10000375941) (lf 10000375941)) (lf 6644129827) (lf 140200686117039) (lf 8265145767599913156766)) (node (node (lf 5435957257) (lf 10201096216) (lf 5435957257) (lf 5435957257)) (lf 128105521160357) (lf 1044949476048404616) (lf 860201)) (node (node (lf 118209782145171) (lf 105565599039546) (lf 118209782145171) (lf 118209782145171)) (lf 35737416622125) (lf 1744981) (lf 60480388137008)) (node (lf 8117414157133615939724) (lf 12416639129) (lf 4501428942933745877018) (lf 139105067180221))) (node (node (node (lf 1122313) (lf 3277149) (lf 1122313) (lf 1122313)) (lf 3020234789) (lf 4362584096) (lf 123710025212113)) (node (node (lf 14161191059) (lf 13087506460) (lf 14161191059) (lf 14161191059)) (lf 102815948431523) (lf 1679437) (lf 16040943787)) (node (node (lf 88520954929301) (lf 117660629778496) (lf 88520954929301) (lf 88520954929301)) (lf 106114751783081) (lf 1761367) (lf 2056419)) (node (lf 14966595743) (lf 105015911211163) (lf 68725718605853) (lf 140204578824415))) (node (node (node (lf 24740957888517) (lf 11274616839) (lf 24740957888517) (lf 24740957888517)) (lf 30239724216359) (lf 581699) (lf 15772442787)) (node (node (lf 5704425477) (lf 13892911144) (lf 5704425477) (lf 5704425477)) (lf 103915460059301) (lf 15906480269) (lf 8389500973)) (node (node (lf 50029725442067) (lf 17047249022) (lf 50029725442067) (lf 50029725442067)) (lf 3691405331) (lf 999917878962077846) (lf 1769656)) (node (lf 35736342732817) (lf 106115557073053) (lf 139103053766869) (lf 3211529)))) (node (node (node (node (lf 1597603) (lf 3178785) (lf 1597603) (lf 1597603)) (lf 123705863938193) (lf 69823216705567) (lf 69825498701855)) (node (node (lf 1302663) (lf 15435874311) (lf 1302663) (lf 1302663)) (lf 22542605918217) (lf 15503909063) (lf 4353927053985891008550)) (node (node (lf 30238650327059) (lf 102266795671606) (lf 30238650327059) (lf 30238650327059)) (lf 7449600047) (lf 6107603027) (lf 1076488969238724782)) (node (node (lf 414348759850500116) (lf 138552827412566) (lf 414348759850500116) (lf 414348759850500116)) (lf 101717107859607) (lf 1843417) (lf 17114816731))) (node (node (node (lf 13221666949) (lf 3260743) (lf 13221666949) (lf 13221666949)) (lf 12013838499) (lf 140200551866551) (lf 53332690051153)) (node (node (lf 10805715081) (lf 116558433779736) (lf 10805715081) (lf 10805715081)) (lf 1400875) (lf 876621) (lf 1908905)) (node (node (lf 7896026205551489900678) (lf 13893058618) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 35737416605737) (lf 414379549934633028) (lf 59380607877168)) (node (lf 2214846487) (lf 12416524441) (lf 14832853147) (lf 139104999932092))) (node (node (node (lf 9740061023700435124228) (lf 3342687) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 2751766533) (lf 106115691421881) (lf 1013431976714764448)) (node (node (lf 7748434236364146507923) (lf 117658213859356) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 837765199746654370) (lf 6241755205) (lf 893035)) (node (node (lf 101715631349909) (lf 139650862661696) (lf 101715631349909) (lf 101715631349909)) (lf 106114751733905) (lf 4353827965996922093590) (lf 1859763)) (node (lf 12819095703) (lf 7010609527555859234970) (lf 68725987057741) (lf 140203706269886))) (node (node (node (lf 9887797121270329483268) (lf 12214255623) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 56628540203047) (lf 1630403) (lf 7315726405)) (node (node (lf 86321931657349) (lf 126455112319016) (lf 86321931657349) (lf 86321931657349)) (lf 130303739076749) (lf 778319) (lf 139104127393965)) (node (node (lf 10404368998033204142098) (lf 14362992726) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12282388643) (lf 48934106603545) (lf 2056315)) (node (lf 53328528744465) (lf 864795044787617948) (lf 139103322218709) (lf 3195149))))))
set_option maxRecDepth 524288 in
private def p2296182 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15743dbc641029d192e35786b90c961a1a3dac795095e25dc4c78a630dfe247413084f709da1ed43db86dd0f36252c1b687990efe0d1c1788b0515fe065422e81e515ca2c0a582c3cb08a605c40cc81e5160706dc4734aff8eb6100c2028aff126a240c1d586b7160309c41544aff8eb6100c202893515ef0ed41d24aeb81e2270e2c189b58402053a0cac0d90329192e33489aa895f1e54257895f0f2e25dc4c7864b01ea03c447388c9136a1f0c1fe891d04c2169451b87770ee6240c1db86b9067e24d456089aa8c971e54257895f0f2e25dc4c789c311ce26d43e183fd123a098432587730d5e1ae44d58ad98cd21bb4343464b8b3e269c32587750af616942c888c9134208040a7811d126a0ed44818acf867e1172325c59f134e192c2d282011191294e3448a4b8e9e150a4e1c7950f2e1e6c4a58977131e298c257895f032e2b644d389c3159e0ffc4af8ad9134e167c3b986af032e257c28986b90d7e2b944d589030cd20d3412e86891496121449a84f915d202245294ad98bba07ec32587730af6164457585408c971afc5768902895f1e543cb8977131e298c3ac8af711ce03d457d88c9095e172c30189a70b0607d42a0814f0e8a1d3c28e8111134216443bb8773148e15d41dd83b10d5e26ac24c890315b224d2257c7950f2e25dc4c78a6315ee239c07a8afb11921d643e184af08c62bfc4d385dd0b0607d42a385410346053c242851d00e6044427c89a10a1616442b986150c952bfe2cf8a6495fb1bb456444af8eee1dd4257859f134d12be2bd85dd03ea151c0d1848500e612bc27c4afb877a2be62d2877695ef26d41fd87c295eb101422b4af388060e8a578c3bd15df164c3bb4aed869a1172575c51d13412ba61db8ae78b461dda572c1e503e607ec46489a70b461992571c3f90f852b86078854295bf0fec10c87c309ee06ea424c6ff0f850a1e14383a284b3096415747ed89821fb44244add811e0c2256dc277082e0e4a56cc27b0d3506560ec819495af1ec456ac7490d0d2b4e1f982d9060d279610989e495a304d41d34acf8f861ef43cb89c295331ae454c4acd8eda09ec1c94acb8de226f2564c6af0d0a1a34334826104ba246435d88e8958f01240258396958b1a1c561c7490f592b06359827b05512afe1f083df0f4a07640c948438a1a143c260807d108621ac3fe4abd8bfe165c2aa426f86fa10a41f1426984d2004c1374abb89e61b4c26a4ab981760aa418d87e5812a20143f2884f0a21109e04a8427105f202c431882e956f075c55ac0c501512ace09880a89563079422b4aaf88221152556c1030aa12aae062832501512aa63f2884309812a9e385861b0fa12a96334868695470e541c9812304fe09f44e54aa190da1f9a54fc6bd09412a763c087ac95371b3c390833106560f8254cc49f148e1d743544a9783ba171431c47d38a3a15723e8c7d30e821f4254ac78d07912a4e3a3874d0f9d2a463a4868894ef1da420d83948b43168453b4a8f8a3615ca542ca8501522a360c2843d07c52a161698a8495170ef43bb4a898dba0bc2422c84509812a1e1b9840507952a1621d83e0950718bc3ee4a818882110c0544a7f8c5a1f7253ec2d707cd29ee080860d14f314a42a74a77843605a253ac79b0f4226b2515c42b145529ce30d87ce94e30d4c0544a6f87ea1efa536c43f074929ae2cd810102d129a617482f10d8a0b3a533c75d0a9d1166201845894cb144c3324a638f2e1e6426a4a618c1a297e1fd87be94bb10dc21c80a894b70aec11d82bc94b310a41d24a57850e0e9a52ac28b0151294e32d866503ae08aa528c4f109de1eea527c59f0ee529363ca87ba907f218c41f4a4b880a114a524c7a107d1291e24f8574948b1e04521c6f70f59290612183e8947f1e1c3d74a3d8a8a1d2c3d74a33946613a251dc3bf144128e62cc8778946f0efc2d28a358d7e1de2519c4bb0972123c28c4a31886a1f6a517c021145b11f423f84b8945710b40544a2988620ea2513c32303aa02a2512c6a712b5288e2818505097528862d2877c943f0d5c0544a1d8a56153a274c4bb097213a424b4a1b8d7223fa50cc3bd0ef1285e28e8542942b127c3544a139022205e43688169423166c07d816a905721b4415496392c60082507c89512f602a2506c93b110a0082505c5a1044e05b2504c1dd0325281e2c48776940b0254260880710da2112501c6010a9d280630687be93ff1e543de49fd8bfe153a4fdc59d0ef127e6294857493ef17740fd864c93eb1e6c3b149f383b2036409d49f18e161cda4f7c61b0c9927b60f9845c93d715243b149e98c1a1f0233fc5290ae114fe3d9867f0a7d279e2f487ae93cb089405449e3812a017c402886b0fe927860428308901f21043f9c0950fe6203a4efc215045202a24eec0570195276e1848305047a0b924ecc20108ad275e1db89d58b3a1dda4e9c66913a3096c34349cf8346067c03b89cd82ea05cc4e5c00d012a1f9c43688069393068c0cf807f02ea20043f5c00d0fd31fac3f449c78bee182426a49c5886a10fc1ff49c38be6180c26a49c1801a13043f48869108d26fe2ff87ba937b1e1c3d649bb87e20f5c18249b98f3a1e7c26a420f843e083c05449b787ee088423644d189a200824dac5fb0c1e13524d9c27f0e1a1a5a2f0c50d0bc2194a4d8c5d10c2e19324d7c34708a9) (ReplayFast.packedGroup 6 0x725dcc38516ea182c0c4801d0f460f8a5dbc51701952ed63d285c894930df421f8a4897670e141c184ce86df0dbc1b887ea9763061421e83de975f0df421f8bad8f420f82594c06301952bfe1f5835506ba2a8255cc66b0ea90636336875482570e14296812b031a037a550ca2b015206141ef4a9f8f661eb42eb85eb0f06211a542c5bf0f4a063e0c7897787060f9a4b9c7590aa125be3b0855292d70974465496786d60e524b1c36b0725063e3d284cf031e253e1c283e6831f063c267492592f60b5c16c8015121b007443a48f388fa154a46bc01d10d922e60e08ab8912b0fc454248918ede2a82010c89d0041223e45288b8911721cc445486f910221ba436c88910d921d644a896290d722644354869914221a242ec87510b9212e454884a908b21e4422483d90fa20f2446c799165120c62828a9e89ab224426a4045808a20c223fc05508fd11ce446847289431414250449d89fa127224dc4fd0935127623b849c893711dc24d44d5911e135200fc01f09a9005600a84d4803b007426a402192d6008245cc9730041222e45c802090df2494010486d929e0082435c967004121a64b7802090bb235c010484b92ee0082422c8f3004120f648680209063222c01044cf899e008223fc47f004111ce23980208903120401044c5898a008223ec47d0041120e24180208fe320c43f8481d90622072401c83110051fee41887fa89832174260409590ba0252006c85d001920de42e8836904f21a4413481390d2204a41cc8691079208e43688448fcf21b43f347ff90da1ffa402c86b100920364358822901321ac41c479390de1e4a260c84b098102564068094900b201404a47ef90120252006c7ef00191fc63f8800c957313ec55c4aa38b062bfa519c76b154528b65168a3290170d344054a558766295258fc049163d210e27d8842950b0df45424a9b8a122a6a274ca2d09d12eae35989d293c7011c4f14aa18afe2a8256fc60f15bd2ea61be83a4974f0ef451049b38eda26ca5d2c3bb16052ca62958b289533164454c4ad38dfa2b4a54fc47f153d29de1b98a7694170ef4505428580960a12140c04b05010a0e02582828e271404389462989fe18a2312c4ff0c49189e27f8626891b11d4246405f808e017a02ec04700b91276026849c8937013424d451189f61442094c0490251049e0248126955714245554ab78a0e2ada038c04f00e114662818518827b014409e414180a2050209dc051027504fe028813e8533014c14c429780a60a5a38fc5090e3d0a5602982948537014c14d46398a0e18e229ac4810a691c76284871c8e43142439047238a121c8a33cc4830cf118ee283863a8c6f141c31b44a188fe12825a9c32b16a52a5e2838a9693e701444f94ba38a2e02a25d0c70b0cd21a5a5cfcb210f5d2e76316865e9737127c3524aa18a3a04742ae43e587ca0252408c00d154220423f3c7e70019289e0b180ca818b03145134b9982fe0f325cbc2d707c120663d183e08fd305fc00687e910312e5609c83a497271d6c3ee45bd8b7a16e43ee4b9189e613d41824b8f80a2014c1d54b8d826a15da1d0c88501520df402880530741221649f888497170df41f88b8697130df45c3c7a305b20f825c2c25d11592dbe3d18a838d9e1f6a311c9df15051886311862114092a0e21783eb15062dba5c1c7050e69207e40f8094840b0254102881f900a21ac40f4b81813602642264b7f8e2a1f6a541c7a115052df628385030cc52dee138839290c7127c2bb482f955220ca405c33b069e1096212882f01290f96431880a87bf0f943ad83de96f31c143554b7786d62b3225bc499096d2dd62de85bf07c52dce04281b0892f11f424b4b7187d610bc23645a180a2013c43a85a110e52dbe52e80a906aa11b25b6c49f0ae12dae0458267060d2da6097857296cf14742a04b658a1214143554a55874a0e8c0988a5496c71e043d7442d87da10b25b0c5b90ae12d7e219843101512d7602980550d552d6e222844701512d6628e855e96af134c30849b98e8a1502442c885015124ee3d0893b13712d5608886150ae52d4e36b82e096a3099416b8300969f0b5c1254b4d8f021f3a5a5c085042e06ea3f1c86b0fc6003241ac86910692d260f286528ff321a43fc4b478b4a1afc03784bc968b19d43b14abb8eb212043df87bd0b762aea5a1c0eb02992d062ba85770a5e18e259fc9ab0eda24d259ec9a10ede24d259dc35908d12ce62c68572966f178c3d7484d909a130259ac25d0d6e0aba599c58301e20552598c27107551df61dd877c965f0dac1cb4b2d8c1a153a595c5290b0e153a594c5f70b912c9e28780b50e7d2c962d286bf00de12e2591c5db0a812c863a58540963f046408a89ca963b16343bb4b1b823a1dbc1ca442d885a06141ef4b1986ba0d540544b1783ea194a531c6e90f59201e4038094938f1e54257899912ee263c531848f0f2a25dc4c784af13321e5c4e38759162b16642a64b138d5e2c462cc8772961f19a434a4b0d877a2752585c3bf13a92c2635c8772960f023c1834b05851a0e8a581c6bf0ee92bfe0fa80ed0bba194c2a087310e9e1a1a572c4ed09d61f0a423c84709811ed60f98456895f1e544bb898f14c612bc36e86ff123a09843da895f0c961dcc3ba857b0b22167c2d283b11342269c46489350a3a1dbc078811d0a82)) (q (ReplayFast.packedGroup 6 0x1f743df861507f622444688943173a2f3c4a242a597aa241c49e88830ed2108c21082a507f623445f28bf51289283600a8a0c97eb1bb41a1819b128616343b986650d5e300a5f2c5830e4a07d42ee83e5029e19340cf881b022a18640c142a588061f0c3df846d0dba1d5c19a8be5072e09ec4a382a50af62c225f2c11d071a250c5f282a8854b0e5c0a8827104f60a944a3873717cf1c1460549b997aa241c12b836b01e224f449c8b1b12862f9c4a584af0f7e1eec1fd86dd11a2210c5ce89450b0607d42ee8b33029e26e402c8bf497cf2b344a3876917f92f561fc8bea91b3186430f8a048e4b016c0ff81548b6b05540a7805b163d066660a81990b6a106c4e387bf0f761b74392889312c225e44aa8be112260fec12b88dd01d6210c1a18419082e1fcc3f7837305e20bac03d8077078a0b0c163884d0fd62c7c29380d08e4b106c4e387bb0f7e100c078872507f20fec5ea825711b1066e3b7857f023a066c1cb815105420bc246cc6dd082e106420d840306e60d0c17882eb078a0b0c60b807500ee236460c8bc517ce066e2bf851d023a15040cd814e97cf2f9c2c6896512fa225c4e54c198a4204540684c1791ce1f743ed86150e0a224439b88df17cb1abc6064bd5923a23343ee86151122245453f8917179f160c0fa89cd8bba1932392c3890782257c3ee87770c2a224460b45b598321c944e387bf0f760fe41fd86dd0b6a224c4b089791226237412b8bcf06860dcc17882eb00ea01dc1618b1f12ce1d044e683ca8b6b271c3dd87bf07f60fe41b980f10b6a2f92421c34100ea0bc22dac373179e095c58d86dd06860bc417582c310862f5403a807718360f2c3a08967158e045408c8bc517ce15ec2c6896512fa16d260dc17302ea2f14602c59f17cf30143b94bd591c2239c5ce88de9087095c1a182eb05860bc4078884300ea01dc46cc1f50b062f540a748438b060dcc12b834305d60b1c1788bcf159a03c446c88d517ce1d144dc85430b9a1764016882310862184389873a97cf0dcc58d88df159a238c4b38bd312c52f9658d891d122a23345f28917173b16345ce4be5959a246458d89150b0607d42c886b917cd1c961b987690e4a2c6c5668a7712c626445e9899497c325ec1fc87e9980e2f82392c78d0ed20dcc60e87cf09fe258c1398a77023204543e68ac7163607ac3848c1b07f62a541e585b10fd2189442c885b102e20ac1f2817f059a0d0402d807504ae0abc39282f08fd31e343b487cf06e60f2c2d884ff14ee046408a8ac70f8a2f94466817f0fd2206c02c83e503fe2cca60dc78d0ed20dcc3e784ff12c609c453b8111159a2c6c3e186dd183e095c60d4be58b0618f40fa8be4983f245454c8918980300546004c1d8f1a1da457186dd04ba1f3c27f8c1b8d6e1a3423a848b17ee016c1a782ae98330dcc1c483c10eee2c6c60bc59112ad273e290854091af007c00e801510d913de3df87990f861bfc37e8953180e007c46b444d8bb2194a0f5c76904ee0e4a0ccc8b517e222bc45f81990806106c46484af0f761f6c36e870506861adc39b419997e222bc1b988bf117a22ec43888b7179e00dc45580f5033211342ee81ea889b067c0d1817302f201d403d87f3139e2134161878f079106665f888af04ae06640f5c8c30686167c226419986e62fc44578bcf117621c445b81f903d60f943f9881509ee12bc3dd86dd06860bac17882c7033201ec1e58791109913de1b987690f1a29dc3e783cb0c3605d4093403787f61f0c3df877f0f2e1e641e58171036a06dc01b84f7003a042a5f8c8bd07f22fc260acc17182a252260bcc15128222cc60b8907067e11741008455128a100c208894b095e1f7453f86151122250a60bc93d11062fac1fe88d103e6115c22e8411081e202a5f5c93f17d530562028c13869a1152608c34d155d303e35c8c0d8b221dca5f5cc0717d52fc66038bf098171ae43534c098a1a2812006c00d105a0b32603c7bf0f861e5c3cc86ff0029301635786dd0cca300e285873e8fd323543f44c01803a007c41e4a1382fe284c0934bff8eba15c25fecb1b07260e545e9894297f708041a6845a97f30cfc22a4bf788361da41b98a7717eb2f741c94bf38b22267a5f8c7bf0f861e5c3cc86ff17df007c00e888a97db127c25a4beb8f7e1f0c3cb87990dfe283600f801d14192fa600f801d10b92f9e24f8155029e015c08884b9148e121428d854297cb03b40aa814f00b2016c5f285dd0ca6151c27d847517ba26e41c94be592d226044d38bdd17a12a3e0888615151d2f8e1e0877697c31efc3e187970f321bfc486c01f12192f7613b8bdc97bf2c6c44884030c2a1f723f4c3730ed21e3454a83cb0f9e0b0c2d887e897bb09cc58f4bdb86861cfa5eac0ed0bba151c23a865309f601245ea84170b692f6635c88e297af1b743434bd581da1774329854709f611d458f45b5822a03b41b987f1163e0b041e383c90b6a1d2c3c785410bce2132226c6650ee6142c35786ed0e7d0d8e226809906c52f4e088827115312f463b48392979f0dcc13b82c107261d041e44bcd91ea23c44e54bcb83b203640a04bc987e202141804bc78eb2153a5e2c9691302226c4e54bc3867a1b845024bc187e227825dfc7150ce61b6a5dec35b06a60e82098c42907d60ebc2338b1902622ea25ddc2d71032007a5c3c385170e) (ReplayFast.packedGroup 6 0x146c61688fc944b0474363c59111f500de47b803683330664476464b8dd6211a0ccc8f9033222b2237c015003e00744224199833223bc47b88f510f211bc3b986af0d7223fc32588fd0cca142c28b8693120612bc5ad87bb0fb61b745c146938816309a325c0f10402160c22e8b3308ae0d4419e840913c600a41318a52896f1ddc237c5910b3e23ec47e851d1872080461684af08ba232c3df834707fa23a20ccc3b10eee313c35786b90b22167c47f88fb11fa14740cc41bd87f2192a0ccc1bd066a30b40cc8470837b30b4512819987f6232a0a3c199096e24cc4a488c71312228c4cb81bd12ba0d3422e820103da07f422a840b080e1fcc4298867135a2694078825d0d6e2cd462e82a9028e052c529859f090e197c28886150c5a1cf44cf87130d261f4a0dec8c7076206f44d6843508de0cd412e86b7055209c41d483a301b61d6c3bb87dd0b22078409e41bd87621b1c19a833b069e11bc2018c27135206f42cf8bf48d8f1b1c4d28bcf87622d062cf87768d8f160c31e836d01e226244b888a30e4a097435b81bd0d8e0aa44cf8279179d06f64d285830f8a0db4078898b131225c4451825d0d6e1b1c62c8a5318ba267c2438847109a164462387f3135206f40f7849f029e04445a046c798b21e3428e87671852186c2a087550f96107c20e85d90d8e2812632c8270509318e38587650f9531861008c4898bf03540854c5d8dbe19ac3434c5b8222053a62cc51f0b9a150262bc41f0f9d27c635a89f098a71a1c154866704e21a9a3f4c0a301320d9225bc199096e24ac3f48955189e2f8448982570d5e1bb434386690d7226523f4c7e9117d243600a890c9173102c3da47e991260d343f4891304ae1adc37682f10d1a1cfc22e845509c6080445c47e992f61fa41fe8c3793da237261ac34d188512de0cc84b695cb05d41e64aa58dba19f43dd877f138e1d9c3aa4aa385e20bac03e82c715521ff2348c3b10c9711c42358433163112de552864b154612dc19a8343121224141d8877708e2167c2c883fb186912de552864b1546097425b86af0d22241c3768ad98d0e1ae433489468d23097435782a918a62b941fd86b915b20ec43bb859f0b2230d4376825d0e6e30dc62b86910d0d315e4d18c05980a267261ac8cd122e301448a4ad9920a2b644984ae58d5e1efc512877f138e1ae449883b10eee11ac2cf8591080630d2512c7c30f7e1b744f889c6896f314425b8a250686095c1fd8c4f119e1adc3768b350e7e1a3434380570a1612143a784bd185a167c4974a258686095c35b86ed0e6e1a1c15487050cce19a41388a24896f31441a182570f861efc3ad8797138e1dcc381857b0b3e164457284f1096e313c62b8936896f24bc4968b350c3614743b38057096e156a62bc92112b2255c35b8c290c361d9c15484030fa609c408883aa98a324244828c4f87621dd246bc95311ad2a8e62786af18a20ff41fc8953126e234c12e8c531546256462a86dd0f761e5c3cc859f14ca235a62ac6af0d0e19a435c895a98a709741b68951129a221c35782a9166a016402d86b912b619a413c82750d0e1b7437586df0f761dfc4e3870b0eca309c39e87cb0eaa107c285861511b214843308bc498a31f0c27b87bf0dfa1bfc3ab877f0f2a1e644e38c2f09aa09741d8847108d60cd41aa835d08060aa43908b5f054a09c428286ad130d313e62783fd07f2234c3b9859f0b2225646028956989f1f0c27b87bf0dfa1bfc3cc8775076230ba624c40b08ad301628e8c2c97d300545f4464b869a3014357845d040207cc325888311a2097462489070dda0bc4564873f08aa138c45c464b8d5e0d3422a8403081612bc3dd86dd0e6e1c143254c4d8092011c0a8464b8fb609743254c05869a117410081ed03fa07cc625834d08aa100c2058407095e1efc3dd86dd189a0ff46068c04989b239c35b8c1d0fb5312e527894498930ff45f54c05980a14743b9859f1136260448b880704ae0bc43ff857f18913016602899a98932b8401684e300f904e609c8574988f19a438587651881311624c87050d492a3e2c8814f185a2a3c3264c4384021172620c839187f126c34a4c3d882610543f74c3b8cd21acc3434c398f1a102c5394c37919a274c4714c358d72267453989a298671b3c38f4c31840207cc4704c2f9252007c00a801d10dd04e609c86390ae130b62c180ed185717742a04c298f1a29ca613c78d0549307e3ab87590d520e7c2ba4bf18d4a1aa41978720954b22cc4588b850d6e307c45a8bf1076222bc3ba86ed0d722a944624c1f869a307a612c3b1184716443bb4c218b9a17644264c1f88aa100c20588c9095e1eec3ed86dd183b1c1439b4c1b8816304a60bc709104529ce3b38a72982b16445fac6b90ef10a963b2870b0f9906660cc899711462624463894901e20a944d68bf5134a2e744cf857f0a3a157e08e876f06e62c6c1cb855f02a2106420b827b00b6300e3f7883909392fd64a488c7132e03c41b98bf50832105c601899f0f6f047428e85830f6d300e2ab858301e2262445187250fde20e424d86b7181e26a45fec76d04f619a434d4bf596362b345f2c99f179f303c4d447b791221edc2a049b98c2a1f3a152c41b0ed20dcc58d8acd14ee0e4c4cf8bd31351066660a8199126e25044598bd5120e0dac07882571372100c152894b095e))) (q (q (ReplayFast.packedGroup 6 0x33aa660c9d3126e066c61a894497ab0edc62188b29623172c2a04af9916627c61db8af893a72c4466a89d313e234544838bd511da16646768ce1123d2f5635f8b1093e32c44698894113a62bec4598cc112862c4435c894701e233142e58bd50f861efc48386dd095e0d0c4f849d387f2241c58886af0d72251c35f88ed0dda274a67dc4370e3d33065888cfb1a61043e49f87c30f7a17ec3078d2682130424008810e943f0eec6978cc116be083450f84689a5f08741af847099f733ec612891e99f72c4435786b9128e1db413d866919f52c466068943174e22cc0cd8c4f123e2c444a080f10f6e25125a0c3bb0ee92b6607887b6954b17ec506419b8b3e1ddc56c83bb11da2d041fc890704ae0fec4688d3712820ef445983b1123e0dac0788d2f199a250c28e8a17198a066c2e58aa49a5f241c3768d2e96832b6469b8941077a22cc0788b41127e1ef43df86dd0b96180c2f98cc5141a250c37e8d2f19992d0656c893f0f321e5c506860317aa241c5a083bb076223b448f8ce1128e34e62cf8b089a6f165c3b986af15b217fc5ea89071a460eec476825719da247c1a182a904f6335269ac5970ee52b662cf8ad89a570cc438f4ad98ee634ac36e86bf11da09743578ad89a670d1c0f2845c9a5f241c35786bf0d7223b44e989469a5724dc5278b411a5634bc66a4a4b81e2292a697cd2f1a631afc4764d2f8d5e19a41a68d311a5e22ca698c25d0d0e1bb448383fd198e2342697c3b7123e34b613d8cf89a5724fc3de87c30f321e5c3018a0c9a53047467b4d278f2e2832691c5970eed34566918beb0dfa3452692c7990f7d348e3de87c30f2e3452690c27b072d347e29487629a2b24fc2fb8d149a3b07d40a74d1b8e0a1f6a68cc5ff0f7d345e3b0854e9a2b18245064d13923e1e1c4994d1187d20f841f681929a1f103c686c1f108ad342e0f2816e9a1308045994d078b1219fa682c32d065e1f6a681c83b093533f61938cfc81df03bc0aa8d018052150a5cbc383172d33fe1c2818907c533f612182e099db0ec43bb4bf397e633b267bc36b08220e52677c58d0c5a15c42bb87590a622c7453f83b503be04ea52cc37d14b12fce5f986b91351292e5258cee97e72fcc357866919ee24cc3b6827b19f71a5c12e8cf90e521a1a67cc25d055133de6798487091619a4076898911462d041d8895d04ba07cc1a68b3505523174343845300b609e43768cf50a7a17540a781c9193133d60cf81a3038a01fc3ff880695e709c45794cf38cd233ba678c49b1072211a677c25d0d11203e34b869504f2203a676c6bf12012fce5f989a50bba07d40768c2d0b06146c28e899f19d7053c5aa864c901f203c24d4bf3934a17740768bf299d3074c09d4bf3998a2fca65cc0db02812e8e32f86650c5e2e8a559c5f10c56197a149c3af16be0e8c1d2829315651b963728cb899cf148c29289c099cb0b741254ce38236045c4e54ce184b60d0c560437586ea0ddc3f34cdf8c5a19fa66ec78118c5336e38c87da99b309743434cd78bb62d8a656c6e91959335635c894699a71d9c30d87ca988b1d9c2ad8c450f95334637b89d0999f1aa4352832f052933362c68772903b0f2c06783c907961b140bf881d1099332e2ed87aa999303c42a04a178afe285a663c34d13d933162bf8b6683cf05cc0f3819e9987106c6144cc187622d7c2354cbf8b062c8a65ec37308362b325c1c1791705328e4c08ca29977127c4cd49e186ba2782656c34d195a1cda65cc66b13a132de0df81cb0c992b6e1b98ada991f0dcc08c8c8e996b211c33687ea97331d4c2908b9899670ce42098454996320ac4034caf8cea0a443534cad99421eb43d9845d08aa1e0c3c285e503da0c7c5024cab87960c5c1664ca986e62b32653c41b0f99329645389751409328e44d8969140932861a58c94993f10d41d241c383860f2a64ec5e50dde1eaa64dcac710fd094633682509933313462b8a04992f243c43d890b140932560fe845c8e0f1c1c34a425980b20962127c24f04e60aa25eec39317ba0e52649c05904be0aba648c74b0f1e1e44635884c991f10641ca414798ba051c3758822991b1cdc39f831d0fc9322e4c5801f002a00744474c89906a1fba486c97b1219321e1fe88aa97df1e643cb88bd002a2fba642c341055d13de27b890899070d0c1a689089903108c210880684a309443434b3188062cc263fc05b03fa05525f7c8bd0f2e1e645f741f983f2194a25bc73f096e143c4034c7d83f6115a63dc5a90a8231e66358c6898ef294c1b9892298eb173432641538092011c0a94c7389f6140439e4c718902120c3b1468386760c6c18f82a90d061cda637c84d0fe20de40c64c6d89f613fc3284c6b8a82137c2a14c698fda215c2f64c678fce209262bc47908ea150a623c1ed0812115a60bc339080e11522d4c51f0b5215025c1c51f0b9a18642db48118a3a148440881288413207c1044a8f8a0213fc3e54a5388f211ec3aa4a258f1a187c62b44b78e7e1cdc2868c1683331e3420e870f0f99051e62e868d090e208a01bc14711da24040cc8037089e23e445683c1096d11be47b846e806f23b447c819911d60dcc45688ef006e03c448184af0f7e0fec4658bdf11f62e7447e858303ea177454740378f1a106c3b488f906e622b401b88cb12ce044408e88fb0f9e185451285730cbe) (ReplayFast.packedGroup 6 0xe1c638429f853e0e5a6f6cb210f5537ae2a18de98e9e1a126f3c5d10c32193265ac66b1969379638586969bc704d42c589f89b17175c6c547e38fc620cc2464ddb8d121a1c270848c9b7317fc6dbc54d1ad712143444cfb904e1fba625c62d0ae12e4e189830f0d2d250612a87ea927b087410680a8927702d405b873e927310d4235846917262aaa441c5b90b7a33ec3ec4459816e02cc3284187830e1722087c10f12921ba422c48598b121de222cc10f12922a744a584591ad624da22ccc4b11da11644a0894488b324f449c8883021e252422c891f1276216405a88d113b236e26cbc45711a3103c46849438f061b9c3d649419286365a49dcdb9127e310c4a289431282165c3b9845d08aa1abc6db81e5080624ea4a1c859189623b46dc8459123e24f46f089430ede04742bf851d01e2259c680840d081e053c0fe89e290b3312c47688591bb6250c6f0c58d1b19376e42c8c4b11da376c6cbcd97128121666b5893710b236e462189449ad7312c47683bb1ad61dd26eec3bb1b1135e6110847090b337744a18859128a35ac66648599af221626efc5db0b0636626eec8591bb736e422c891f1baf15fc08e80f102a1216662588ed128221644a28d978b2e363635f877297871afc3be4a7986d62c6a42cca7910b2312c476810f12920eec49b8883127224f41a888d1867a2f0c6c688d097871eb43d98d850f0a177c5024b438b9635d257cc35111a31bbc5e14859989623b422c891f10b2251446883bb1a1e24da468ca7911a2250253ccc4b1b1223b2468cdb910b225140f78b3290b321644a18459123e36e408c8c4b11da163446881ed038224dc3be86bb128e1db44b348d188b2247c6dc81190b1a36e40a68b4301c203c446889410c0229e242cc459123e0dac22c891f1b72312c4768b1b081e073449b83bb15f1189e42c86269897365c4a386b91b2e251c6258beb1281272e13b827313950a7e14f81509897375c6dc8459123e2b646254dd983c204ea6ebc9431b2e303c4a34dd58dd2332a6cbc6b51b2d374e24280570971374631685710aee1d64298813b03be1f726e7c11d16b1373619682949b9714a42c48d0713f2359c0f0854f0b7218e26e4c5d31409371e2cb8be286eb0dd41cb4dc58c5a16342bb4dc384e2258a6e0c74114c536e66db8db911da043c4a486b71b7f09745624dbd820215526ddc25d158136e635f8a3b116536de08786e9129136d635d87789b67177c6d8c6ef0f6536be3b487810f5e19045a64dad869a0aa26d5c6e90d1936a622a845d1a1e10341018a049b4f0d2c101845c9b4b07840a04d7b8c3a185c5024bd581d607cc0aa493b8e7e1cdc28587050cca1f6c2fe893a88b335ec4a08bd5128a165c3b98da7076a23b46d28937021e25245f58459128d2f566d289371b4e0ed4476834d17a9369e6bd89410b321dda6d2cd7b1282368e2cc8cec9727074c0eb8b929b431bc43d94d7b9af615ec08789490b4a167c45989451b3f176c6cc4d9d876a274a6cdc7490f5536660788b9e9af735ec3b94cad8d6e32b26bdc777076a35ea6cbc10f19b225226cac6e90d0d364e12e868c99f31adc67c4d9186e21f9a6c7c3b51b1136362e78d8b8f0a1eba6c4c6bf147136163708d849b0f0cf45e18a051b0b1e0c3d64d838e1e1c245024d7b91da043c4a486af0d7235ea6c0c51d01e22c8a6bfc6bb0d5535f62c88a34961f1ac43b2870b161d2e863588ba088b31ba422c4d7b99b2251a6bcc10f129235de2ed8d758dd21eca6b5c6b91ad6251a6b9c45d0e7e07f42884d718f02298a6b7c5cb0f5d336633486e919b111662cf834d0d5e1cdc39f87050e16142c4a587b30f5a172c3bf86650fb6079422c4d6d8bb61eca6b5c10f12921ba433486bf11da1abc66c4b9397260e926b4c37f05220eaa6b3c5750ae20784069813a9acb116c3e88a7303e2080c38787090f16281425b8c0909ca19226b1c36b08222c6a6b0c257055d357e1d184030fa1357640287fd00f9356e1a8845c9a9b1e246a64d59908220e43f98c3d0e1e1f426abc51d0ab53556209833d08b5354e6a9850f0e79192e36f864a9aa71d943858669082a203a6a8c5290a99353e38582a50fa21e2446c4d4d8f1628126a5c6691a9309ec34b4d478ce61d8a6a2c5f70a9d350e24c8b0e9a83124c2a64aad89262ab2604c50f181134fe3c587ca9a7b10445534d3b823a160458d87530ab934de3a7868a9a630c5c2134d158dba30ee12e8c3a833712642b0410f821e23b40cd89450d7e28dc60687730eea22cc4a18599076a250456c891e95f31afc51b877b11661664448894093a71aec3ba410f8d6e043c4e9893715f2247c1a6819b128a117422a8aaf03f6100c4a589c711a21f6c1fe8705120e31163768736821f2be448f810f128234546224cc18f3217dc3df4c45920e33844a38beb8b322c22087c9d3126e0d340cd8945021e2344552c1fb08b9043e0878af9123e066c4a28d31154a241c6228ce10afa3302552c93f17d61bfc5524c45821e34c457c891f03362514483870319c213cc4a387bf0d72303c3ab877f095e250c30d851d188934c635b89d3126e2be448f834d0d9e1bf4368890704b633844a386b916021a9a693cbeb120d043e4e9893715f2247c1a6819b128a1ef408784af11a210440fd845a9983251c607894295f3330457c4cd58b22)) (q (ReplayFast.packedGroup 6 0x7c3678ea909721ab43578dfb176e29ac5d784291d2e3374751895912be2a9c4ad4a6b849a100c5e58a6b1d2a10bc7598ead11f53ace7508cd912b63a8e1a6873e9d4325741a68ea09d2b093466e8ea31d2a26944cf8eb1954e26a2757c70b0fa13a8e49a89a1119226ac3b7827b023a2cba74ace951d36230c4d1892f023a0dac6904cdd91fa23ec480890311fe186c66e4dfb8a161b742018a2b1502386444a8e970c0237ec751873f069a3ab64758a7911593aae4818e1711fd3aa625386a709413a9e2cc80c5064602a406080c90a963a9625e84b50d72128251cc3f10b323a343ae838305ae1d641f082ff05620f9c0ed8e9900320c04196824b018a2bfc05480c101923a9451c86b9094212d42a5c54b0a9206ea752c39b179629ac1e042b185ae0e0c6c4826516a20ac41254ea392ba257c70b895a9d4324044998ac113513a7e0ed80c5064602a4060816902de0e745e54e9d869a23f274dc78114e53a6629485891d190bfe16b801900261e941f88383011e021400f8a2b150219dc4bb87a303b62254225832d06620bfc36d4e97933e3a56703899c9d27006400987a507e21e6c30687c11d231bfc37e801e9d1f0d345604e8d8032004c3d283831d0a007c745c6770f461d8a743c3231d0d3a2635b86b111fd3a1e57f844a9d0b123c305854c851f08ec121828f17922a82741c493020a1542740c7951cff1ef427987be9cfb106c5e84b5789922d5a53ec5f70c1230ba3d2c3f103161e945d98a7c81c7038c4e74e7b869e0cec46c4e79904a0a125d6c42f175939de21583de9ceb181c25787be9ce7146c2a04d259a4a30ba738c18b036d39be04583089cdb1f3c18f87ca92ef1e8c4bb4e6b8c1617e46174e698f0e1ec2733c2d3060139963d2818b07c5206636988189cc717ec3df4b698a622da258ac4110816247c3cd89330f461e9461787591cc6172c2ed892b091e2c52731c4110816247c3cd89330efe1eba40ac3e5102a04a2730c5df0f65397e3c08d85153a1ebc37a85cf140939762cb8cec9cb718b42c7865e903f207c1034e59880610143ee87a1021d2a4e5498acc969f0e0c33a8265169d2ff63598bfc99ef1da467b4e57831606e272ac5dd01ea14742be8540976b062c5da4e45938e17dc3dd4c8d8096323263dcc5718f5361e0768e4e9733147c5cc48838f3e220a678c47719e1204623c88108ad71aec2b5437781c60dda4fec52913f9300633b8c0086cf1e843ce879f127d0d861b0809b06cd359630d8d6498df11d463744fb86a2361a17cc4fb05f132366398c8c98f713fc63d4b998e962e62341c6b70d0517263a285c89107134c4414d838a02360a604c4fb181135ee27f8d7a9397012c4e54d3b8ede34ea690c7691a41338e0248ce29a0303dc680462189fe18825d1cb7d1745236627f88d8945b288c5164cf189fe33c26c0c75d1c89336635a8cd88fc711d43f14ce788f2339a408c049102132964c68ca495430fb45504bcd90ee2f325ddc383177515ae1da856a9833160c6c04b838f222e0a1bbc377183133961da8db498030e0c67249e187ee27825dfc79d177d28364888c00927f24fc506412b81f604aa6f8c7a31be120c602a8830894301542504e5387e206ec0da808b0312212a2b7c98f002a15ba5dbc085176d1c1e28f85210fe21c1a728c243052d1c1e420884d09361c1a6d6c6b51b59393e2f485409a17117402b8d0a9c9b0b641f34e4b880a259a70fc6fd0f792fc608e85811a391cbe2f885fd003d15be4c7801f003a212a17cc7310e5d0bde2b885770eba1d843ac8531027627cc5cd8bf103be387a179c6e91b25020e0418011008200cc17b82f305f20f8c06584f90352064a2b4c56f0ad212d2724c1e30b8218e205cc0bb01721cea2bcc42906fa0e8a254c579095215ca678c61b0c3233c25f0cbe1122509be214879b04dd391e1be828b08760e8a722c54d0a9e00fc069848284df0fbc1be826f03b20e92721c78d021d39061d18e3f8ec215c271ec6ed1c09287e1fd8a1e96770fe459d4e3b88d211ac1ab893c8ad715ac3bc4e3987fa2422709c4c91c2538de29a87629c6b1bb4719c2611c0938c60288053075138be1c0813c9c5b02040d84e2b8e821eb2714c7db0fb2078c31b4e2780a2014c1d34e2583b22922711c28b088a0e8a15ec35b00c6099c15e428786fe0a1a710c59f0ef5387e36b83e885930b2436641d981b2076270ec70b0dd21ac439b4e1b8e16334a70cc4ed0a31385e3c082a49c2b1afc2cf877c9c27134c3094e1189e2125a705c957068e24526afc61b1c161c2c1388d5e9c1f25541a389129c1b256c1a389189c171c2c3b38dfe9c13119c199893c9c0f1ba47024c818ed23204403861f0f9d381633486b10d0d380e3b28ba09c03142428387d89bff19a435886969bfb37f46ff89930b0226426ffc5830afe266a6fec8bf118615f4460472f98121cbc36641d983b204f26fdc1010b3615524fec58513f937e6315879f0fb937de47c88fd0afa23ea6fac37f08fd37ce008801b04d535fe07a80eb117d2fa648b8acb13492cde3c08b368ad70a3435d8d7f0d4e15ac3af83a691b7236c5f44ab58e961f2a0e8c1d1156926e635e849f0d55172628d874b137217226f8c79b0f4a322a196c329065a092a1c3c01f070d14ce29980d50b9137be00e8015020d0e1e00e801509aa) (q (ReplayFast.packedGroup 6 0x381a4dbc40305ae0e0c125832d05322ebc75547e98032004c3d283f117760e662018c1287231adc12f848b1b550d961cc8747072103061b2825d02c20d9406086dd0c431adc56240c185fe0b5c1f8830704760302215c59f0d7212f21b2c28f169e0a4415883f102c223e447788eb169e21dc47888f505ae0e0c00c86e9153a240c3d083e108062a04055845508ae1eb43d98d851c560cf43c285e512ce06fc50242918cea0ac400c80130f4a0e0c00d82911d460fc416b867505220bfc1828bb1175e0d921ecc06d176d0a3e1c182d705fe0fc400c801305622bfc310842b060a0a3c5d68675003635e44db83bd021606c41ec8d648c4310ac00c82b10026006c16b83f105fe2bfc3d281610f4e18840dd810b060a1fa4276846d08e2289c51547e98032004c16b83f105fe2bfc3d28305051e19d400f86cf181518865c8861088570fc400c801305ae2bfc5a782ff05620c1470886dd051e0e0c5d6816103ca088410c893d043a3864038842b06662e5c1ef87050efe2fb40ec83ab0c42332c4cc8cd3132118866fe8993125e230c4cd80f1085b04740a7436580361ae435386a90d9e127c39083310eea35a41db813c81830fc417f816101820b5c5d78241060a0cd41b28e930d7232ba1b2c6b70dd21e8c60e86da8183099416b82ff07e20c1400c8aff0fd2030406442fd88061152064c2d705fe0fc4182801900261e9400f8bbb177e3a1a060c2d705fe0fc41828241099203043d082fc81830e0c1f882d705620584126801900261e9417f830515fe1adc132801b07c20c8c1b280c1019236ac2428bed0a6a2d1217ece931815058615883f10032004c3d282d705fe0e0c00d86211d22265c17e8b510602240411d824102c22eb421689ad0af224cc3b486dd15a20ef410c847095a324cc463813b187626a435c8a990d52267c24c857f1b9d15e61d8857882c3006400987a50c423a441f882ff05fa2d4448086dd02c230ec4d4416182c2188416b83f105fe0bf4180824104760e0c5688baf1acb2a6c6054ad187e20e0c16b816115a20f8400c80130f4a188474882ff05fa0c04120823b056238444cb893318161b3c54d871b003e2a0410784ed042e02fc4d288c715b22fb44cf4ad187e20b5c00c80130f4a188474882ff05fa2d44180824104761b745688b91003e1b3c4808c3b181626a2568c3f107060b5c0b083e105fe0bf41808241047609345a8801900261e943108e910562265c00d81bb021635942d18ea715363ac45688e369d633acc4804ea788822e8a6b2c3e1080624044ae834d0d6e0c041268d6513ba2a026b2c90112ba26b454d8d65133e2b447594d65934a0d3435b89711312228c2be8d6482c3006400987a50c423a4416b83f105fe0bf41808b51049a0ac400d8df1172205840dd810b0b4a24043b98777076e1ae4750416187e20bfc158801900261e943108e9105ae0bf418087a11be22e440b083d9030a13b43d18b5112022574120823b049a38444cb86dd070606947538eb1041e087c2cf833300e212d4752849f0e393ac6480895d134a08bc04d8e991d620eac759cc0b1d413ac64638ead81e204444e14ea7869a1adc00c8b4b0152307419941618026006c0db81b90216058470bc15f0eed0bf600983f100321e9416b82ff0c423a4436e838305fa385c4808a71030a0f7c1f380c51be23a3627981b69c2f0cd435b82d70706097470b465d84e233e2310c3f100320b5c17f838300360c1c182824d0476099419a8aff1d1a228c4c4890112ba1adc75389a91d623ab44d6870b158224cc5d8862108060e8c1d583b7118e04f42ab87650cd20abc02d8c41187918861f882ff05ae0c1c1268305066a006400987a504ca24041c18ead135a2b0449987650e1625c445182411bfe0a943e882790efe1e2430a83e1112a1b6c06280ab0192007c26b862111b2267c4d2858d0c0a1972758c9a9066a0c943918ead975e2b044994ea787e20bfc16b83070032004c3d282b1060a090411d838300363a8e35c86a70d520c9424f85350ec63a663d187a10e413a5e67b8e9596aa1f3a749c3250e413a361f8879b0f792fb62c88bec95a30edc5684e1785521a1c13886670495277618283010dba093439f82af0a16277217fc01900261e941f8808f05fe2eea5a7c289169d29c600c8b5106b629c2535c30506021b7412686869473385c609895e8a971e6c50042b180320e0c16b83f10b323a343ac83e10eba0bfc1588a391d320f9c0ed8ea7060a2fac2a581a9034a15542428e890dba0934346454b94d6015c16b838307e21664746875907c20bfc51c824d0eba0ac47498e890a9610bc21f8dfb1d423ab466e4dfb9202381c47f454b8032004c3d283831d263a642cc8e8d0eb20b5c1f883e107ce076c17f875d056228e41268ea7060a152c5358dfb080618ec7588e9511fa23ec4808e9b12053a562cc801900261e941c18e931d323a343ac82d707e20f841f381db05fe1d741588a39049a3a9c182854b14d637ec31d8eb100ae100c74b8429145601b474a4e979d463a5a758c6010cb937ee74480c31bf53a8e74484031d46269475889ac9d473a8c756c34d055d3a8e4ac8e9b12bd337666c895a94d70fc42cc8e8d07060b5c3ac83e105fe152c00c8e9907ce076c75383050dba28e411d824d0eba0ac400987a508063a4c752850b09da) (ReplayFast.packedGroup 6 0x143c0fc498b98b615da47bc7f11081004600888f692ef25dc49449838f0e298a4bdc403156125de00888f7051a1aec5b249118bbe173c27d4567811606e2284c6ef0bd61eca281c27b1741133667d828489971d2c63144c399f2094414243458d6e0a3e12e828e81b307ec57640a78ff20172052c52d0901027604e8570802303644a98011117a112406480d912a6004445e8af112fe1d9c1de892914421abc35c89870cd21c2c6a44011868a0044052859f1305029649485910b3225fc56c897a80230d14008859112fd004606c89530762050c0088403053a029c0528557189e132c1bf8381027a130c1d444cb853a050c2ab80a7014a0e941d1813d0036130e35c8296868b03644a98ced019224a41b584c3053a1414283857112fe13341a244c38286004420180c901b2254c14e85050996029c05285090eba1d843ac8ced12520dac20d810f013a25fc26689870d5a0a54261801b1a21133608e8d208987090c14a409d8a0a02942838976802303644a98505014a141c0088af1013a15c42bb8ced122102762c8801181b2254c00888bd013a24a4224c5a519d9027606c8953077a288435c8b77130d00464bf80111306050c06480d912a629e449483b112fe3a6c614898b04de043a008c97f01b2254c2b388bd0022027458d8928813b03645e7895280230a7405380a5013a140c261836906da0dac08789290af210a41d88e5d074a04f4008801b00e20a5c24b842a8193263c70087950192262a06cc5070a1203644c783990fbd036660989dd0e161ad4347844912520d3414e84cb014e133426184030816043c1be8d71131637c406c8e5107460edc45e87370dba1ef41fa89ed11b5288e379829093bb261c1a68cf904e21ae45b249b78d721dd2224c44f071230442244345930e1ae41a244498892263a4bbc577122314c409d45678b46159a224c0a7014a141c28487df1c021e8422447e9880a31f23d2c05d0ff21fba391c33f15811c7610187f28e2f09ec1b246db84ce39ba352c3731cf9159e1138b7c81b30df43cd84cb014e02941f083e907ea064c06c801b052e0eaa1a2c505014e14243528b650cea0a52155c25d05550cde0378a22856f0dac2088bd0856b208c19b8345100d0a4619f825705d5099630785fb003d08ee1c1823b05221e6c1fa82b504ca130c266895307761ef43df870305ae0d641f381a908e1099600c826512b6030471a890884cb0eec13242b5852208ec15b82b48667384425984e90186386215bc7c50f360fd42dd838306661f043078717056e19dc16e86db0ace0f8238bc7c5089e0e0c05280a7130e260c38b844b1c6a2e5c48843338666261c3cd83f50b76260c05380a5099a130c3e2844f0e3a112c5cb87028e3b0e0c38bc3b50a96357c4bf45bb8c0e1efa2b3c3310e450cce1c1879b06660adc33b876309a6006c1ec85350acb1afc606454b876a35f21ecc3f50a950cce1fa879b1cfd0ade06083f50f36007c2fd87030f810ad6148879b056e030415a42b78a12141c3ec898e856b113c14883f50f3608ec1c182b51c1a26ac74087bd0e060bf440c42b585220fd43cd838300360bfc740854b0f7a1efc38185fb0cee1b3c3b182b70fb214d42b28773056a1dda15bc2910f360e0c3b183f5003638d4488891d1d022c0c2a587bd0f7e2aec38185fb04961b3c29a82b70fb215943b942ff9c6a2472148c98b0182246c11d82899c6a26a2132c3ed1a5e28ac71d42419afa267a11dc675169e0a2435d8b650d4e1aa412089d3076a0efc11d891b12ba24cc463834705220e0c132876285232abc53a42658ee6167c2b389a5133e2b642cc8996847719d41c1801900261e6c1fa876304763a0438a87bf15762a1400f423b87ea1e6c1c18a9b047509061dd89d2847719d41c187590f8216ec307801f05ba25dc36d871707c2061422540c58d722e6a060c0c10189058e0e4814e818b05841f880c508062e5c064c77f14c503161f882ff05ae03145d88a71175e032426481610e3a058c11d825d1d5508ee3d38dfb182608ea0b1c42902c508ee51c895a818b032426482b107e2006400982d705fe0e0c00d80c515fe2eb41828b9109da1c740b18a2b043a032c0dd806d0215058e16b83f105fe006457f83010476032418284ed17220ac4009801b1c120ccc550893d019606ec0b1810a818b03240b083f100320b5c17f829107b2090406287a504ca29c418381851d191e961ec82ff02c20a4447783f104820cd417e424185ae2d441808241136d0f66148816107e20b5c17f8b9707be1e840c28a7111de23ac48184111d550a4612e8161053a3a24147c6e9158903260b083f10032004c3d282d705fe2eec201828f060a2bfc1ec80c918263372064c28f05ae0fc400c80130f4a007c4bb8185052203221ecc2d707e2006400987a5003e25dc0c282ff14e219dc5dd8a2702c10a3e1f882ff05ae006400987a5003e25dc0c28a711776100c0b083830fd20f644778bad051e3aaa1ecc6b704ba1fa40b083d9018233721ecc01900261e9400f86dd07e20bfc16b8bbb08061b04158838315fe2eb41478429145608740558e0514d61a344c28931132a25b444f89ab0ea21d0c3a4848b090e2f744ee87cf118a39ec1ec89a28fd3006400987a5003e0fc417f82d712ee06145388bbb0cee05843f48a27818226de47f89b7049a))))) (q (q (q (ReplayFast.packedGroup 6 0x1abc6b78b090ee61abc13281430e8620bc1e0825d14ea1a1c36e8a15942a1db44998dd9120928564d48dd9123120be3b98b090502365429485570d5e14dc132874307120ec455d8951129a257461d825d0f2a1b7437586df0dda36e450a87bd1212374c2e5860d07e6234c087868901d607d40d1819f005a05e441783369bb7182446b4d959bb60ec46c0cd951b01376e4ab876b12b537661fc89fe9ba725641d8892e9adf1d0412e8d6f14290a066e082809b9f18dc3ee4dab91fe1dac47d4d9793461dac4cd4d958eda36526c0c9310ede26726b4cd69133d322601681a285030a0464483b51b0236326cac76b125936062c485971af3266c3b7892e9ad31dac4d44c89850214dc13285990ee61abc6b488a313122404576834d1942304c12e8c9319f207b419b831b191135a63ca8d6903e635e436e8d1b069a0d1c474880d1195346e3ca84550e6e100c68d4d798f7626fc3068c309ad31e5422e84571d3a0d341a38403137e23a46fc86fd0dfe11ba140c44f02860a041c483c11acb16646c6480d8f2a0ff4500480984c209744744281840214dc132845d08ae0d3419e84030b321dcc35f86af0e8624043ca87db0fba1c1430a8d650e6a1a14343850d005e095435c848d11fe20cc3b58809101a126c14086989acb1b7439887bb0b96193a67dc201131e365c6214cbb9bb215c25cdcc351202377c47c426582722e6c09c8265123a29d44814c2584020cca132c13904ca2e6e1da8b9a84cb04e44818cbb04ca0fe44e38c24997732ec09c89c719f5099609c8cfa8023004413240c1802203026a4c0111d2134be0088e9e8e5f0044397416180220582158c0110561074600881d09a53004471d4a1f8022287a690c0111bdd0e1e0088386927b004449e469180221a42149c011052506f600881bc802b004400a401d80220072603c011180d2ee60088bb8970f00445c34b1980222c625dec01117792bfe0088afe803f004400f4131802204c25afc01116bd2d6e0088b5a950300445404a5d8022297252ac01114a90e8600883a08c47004431149e5802227924efc01113bd225600888949457004451540a9802202a2107c011041d32ee09c8cbb19f737044d64cbb8272257c4818c2507fa239c09c8cc7120530963a187bd0dba307e12e8aa097db24143b7891497b30cf422a4bd192421db44ad4bcf92421dbc4ab4bbb8dfa15ba5dbca970ae52ec60478301172200f40dd4baf919e1dbc46f451592661dbc4cf406580ca124428a84bc892b041424a8554973724d43b6876f1356303c4d04b7580222dd400e801509aa31c25bec01117122e1c00a8c7085ef183445e82d9119904e609c876905ee1d9c2c8892c82731d9409c82f70ece1b1e2c8899c8273367409c82f70ece1b1a17bc1390ece1da43b28b9b126224b447586bb199a0bda5b0cd7112650bde3b48b61173624ac0788745125e0bdc65f893285ef1da45b08b9b125624bc3b28931027223ac35d8767125a1f140a1877d124208045be8c490b96177408788cf0f360fd417b87c086670d1c22e42f787ea127c17b8a97066601ac25c803f007606e25cdc765161204e447f83b50ece35f44ce4b7d8b061d146644b6586a2278a5b0c7690e822e6c2e58b7d16c217fc3d7893296c32df43b481390eca1d9c5b289310f8a050c5b04b7d8eca04e45be4b9b8eca1da43b3813916ca050c5cd8b2a975b0fcc4a94b9b8a522df4498849f1acd2df65848d8f11fd2d9647d899d19ca24b250ac5890a521d0c6db439f813a0e7a09cc7650ed21d9c09c8a1517d62aee498895b07622aea1cfc49f13f20e7c3544b61893e372a55dca07133928563b387690eca285455d899d184a24c25a8c74304ba1adc6ca4abb942a1d9c3b48aba960324cc1d88778942b04e43b387690eca1d143a1895b1242255c4aa80f104ba1adc35c8591093e28543bc8c1f12b232fc6168a750d0e160c4ae88d312121b7466483fd0b961f02579c5f515a314bc5da4abb8d72303c627892c94eb1d0c53a4aa18d6e1a1a53ac6ed0d6e274250ac6b9199904e66e08c350ece1d943a18139133e26a450a834d04ba127c35c86b7166a374c344413982721d943b38a75186a268c4ce8ccd0d5e1d0c12e86870dba1eec3cd8a859836043a53ac767186a2c242c8859f133529c65798c12827304e461a876714e216444cd4a718af6172c3a285970b1a33244c84a15934a16344cf41398ece1d9409c8a71133e26a41a68cc711ca18142fa8c8b0ce6097435b82a904e21ae450a4a718c0e1d943b98cc717b104e614e8c351d3a1da4497876713361d944d187c519761ae412e86b714e22d8409c4a718eba2c043544a6b89a617dc4944a39933a2cac4ca4987926624ac30688ce92ef1e8c2698a970c72078c1f183df06fa0b6448244db8c9a136c32849538f361f02494c99711ca182c2fc8c8a917b18342fb860911b50cde3a18dda819304441be83a6813b19d43ae849f0b0e291c33f813900a216e46c04011802203243b2876912ee261a008ca6b013a0cdc45e8a3912a6032400883b51a5224a2535c7750d7e00424bfc61b1121141e1da8778866f004435f85a5066d0276008897f013a14161df8d7c813b25fc008854b12fe16442828507013928e65d28010944f0fbc3de42b387de15e42148775056611a24eec7090d99263e1018d5a83f3) (ReplayFast.packedGroup 6 0x1ae42c987729c7737542d28b091b01375602c88b107821dbc61188c09b831e543ed4dbd8c1a36f259fc6b7069a0abc3a1805908ba304c05981c10d061e92186c30d0a962cfa643c0a916b62e5259fc0591b3a28dc3b5430d861a2cfc6438dc1076e2c726e0cdc10b1a18b402c8795199a38ec3bb8a7f115a22d44178403094e198c680c34d03ca116a643cb3f00b2321c574876a990f34e459fc30d00b22cfc6808c871c7622d26b7ccd912b9321e6438d011c7601643a088ad1186231446386b31ade375445f4c879a0201643ca8e3b115a230c4628c3b0dba1ef402c834d0dda2a9464388ae9c770edc5774d0180b227c43b5c8c10ed6231259fc6b9167d1d0e3a18688967f2cfc02c8d01116938ae03680a89a030edc5104b3f80b21dd41db88c30ee60164456834d10e222ec2bd87450b3222fc5c28d00861b0c3459f8b3d00b238442c98e2b077e36d2715cb3f0d722cfc71d8e2b199a2cf259fcb3f0eca1da44984e3b92be1da44904e2b8d7238ac02c8e11167a164c3bc88a9145e38ac481834d0cb938ae35c8e2b00b2384459e85930ef21da44408a2f8b26127c54c86ab0d5204bc0ad86730cea28bc25d84b90e42124471bc09b0a3138ae138876911d638661a68cf8967b2cf43b487671259384646487691161382635f85069c0316946724dfb83f631225bcc27109322de26e0c0591b82231a186ce090eee37ec2c98e01061938261db8dfb80b237ec4648767181e2302680c6b708ba0abc0f882031a0233e4609831b0f4938062d28bf4861b0c343b28767133937ee4648765118937d631887dc9bdf1b0450248318f2a1f62397c6ad10621a9a2f8c5f10e5d376638a86730d5936e63ca89389b5717ec3078c2e9b2f18245eb4d95887e0df41d54d798a6e22f4494428b851602a205ec1b50372074c05e822e9ad30fd41f14cdd8a52161c7424cbf8bee15ba632c3811be91cbe2fe85850e5e005400e847f0cfd312e2fe859514c92fb600a801d003e21aa5ebc01d002a007c0104bcf89aa2ebe00e801f08f92e6e00e801f002a21a224ac60b092929b61be8a6c96a31e5431685290b0a17fc4fe85731a821efc32f80d30356041a591c7a106fa1d8a55dc493020a155253acabb11fd286e2c68c4a942b014402a8574927324e45184a01841e2e8a4c5c6bf12051d1e4e38a008273264c30388dc80b3016409c877713161d1a4dbc9a70c0e239a09cc0590eea1afc09c48018f7e1bf42fd890c8273262c09c80590eee15ec3ba86af0e8a16442cc88011b5603c46ef85410b9635a209cc0590eee04e44d5876b0b2226824c5c059136d1dc62fd85158dfa11ba186c9ab0ed62682140c1d907c5099666e88ee80b31d1402c83b5050203c41328cbf0619099602c83b504ca0c3635f8b510ee5099614080f100b20eec1da82650e8a160c61685410b961afc6068515175e1e543df83fd17da30945e7428180b20ed4140892b061a1dbc35d8a1480b301642bd8745143603c44c58b230ee1262e4c58b5100b11dc650d80f100b215ec3a285410b96050c4c583c10ee209946168c0d0a2a29d45d74b518b22167c6bc4a758f2a297a50dc98b00b21dc4140892b0ede2856606899093170ec402c8281142a23bc47a88f90b3e262c47e4a15876201642bd82650e8a1d0c50a80f10a82172c53a825d0b3e25645918a1b12b929d65a88745142a03c402c857b0a82172c02c8265069a310c2cf8743134a097450dc6b717ae293250ac2810762255402c834d1886167c4c94801932a1dac4c847478b22167c6cb469998ca200202cc77300b21a64475876d14351a660a1805907821dcc35782650e862c2412e86870dba1bb43748a14861b24ac3b6899480b31dcc357828104ca1d143a187410e8e0ec402c895512a2253444388ef01e2097434386890d721b742438d9512b6337453a8c5d12ba24243ca8a4d0f7a172c1fe83f31992234c087858303ce2564316882f14fe1f6424c805508062d6c38283cb079202ac34c8179062a281202cc773050209943a2874100b223d447c80f10d7236ac4c588fd0c5a20bc02a84a70cb6198c2e581e50a8a121c18687af12010c366d5862d10ee23c447a87410e8e1e5453f87d9080610fc2228b5b021e1c7c055860707920f2c36088cb08a60c340b981791409262e07887450402160c68489c301de115c4c7845d03920c444f140599b820162417c62d0ae215dc3ac839d14fd01663b986b90d5e0d3402c84f984ba0aba19bc4a70cc501663b9834d0d5e0a0413281430e86011c02b805b00b20cdc078898b0b0615fc0a58453080620bc4d4899f17e6269412e8a750d1230ec472862d14fe37e448d84850dba1d643ce85711916129c047860509f120be1a6845308061e543ee8b9b14fe20bc4d189810b9630ec71a8cf90dba1bac48b831b0f7a0ff467a88e097371d0c6b48dfd04ba1a2432b84851d49262e07887730d5e0a0413287450a82172c6b4898b105e2e6c4d2482f869a20bc526498b8c5a2e7432d81e5094e262a6b4c74304ba1a1c36e8a4d1ad10cde02c805b008e265c4bc89950f2a097461d86dd0dda1eec3de89130b960ff41f98cf9066e23740878279106a03ac0f387ee905f1b7468d4281850220bc1da83bb12421dbc4ab85891b1920be2cc8281161220bc47788ff07622aee3b688ea905f0a045848d950ee6)) (q (ReplayFast.packedGroup 6 0x172c2e687c10dba351c25b834f180508162be861b0842108c10244918c3614ba0adc0c504fe100c4f88921083624dc47788890b4a056c281895a82b71e6c35c8a2f182a127c248815b00d2218c5238a970ec214c452084808a5f09ec35a82b78e163b4213fc0c513e2169415b852f12ae24844aa88ef16ee256c35c827e8a5f03144f8888911de24845bb895b1b8628ba15bc8ef1242185430d89571c6e15c44ad427f8afa25da062c9f1018a23ac2088c7d018a23e413f8cd7120109fe06288cb13e216945e686150c3623ec47588f9028614bc2b888ff0c82190c101861f19ee0adc13f827d139d14be47586150c3623ec5b4852f0ae31ae460a849f0ae2218a297c8ff11f633dc15b811104fe15cc29788ff08221a4c0878d4f06a2116a6a7c41110ee23c447a8d4f09ae11bc1fa89af08b623a419a80c105b21bf4422808b06092f4e6c18d4d0f992f3606289f111d623e45e688ff1bc607c41018df711fe21dc47a8bd311f6351c6ac849c9c7f1f443e7878b1b05378e0628bcd11fe23e44f888eb1bc637de6fb8bd399ee2f4c15b4de391d623fc208887719ee0adc0888271153223ec092845b1aaa0d446f14bcd818a27c45bc88ea96cf14742908126939f21dc47a87ef1026076c5e6812701ee2d9a0edc0e9139d031606c80c48327076c0c94e37854a1d345664133826615da062cc11018937366b889a88ae315c40ad875d09d2004c6674d5388222dda248c4e9097612e400984911c6e0a525bcc4111d5d25de4b18d4716f21f42225c79b07ea03e41c2818919fe0f9c16c82d3089606c40da808f0bf600723e4c3850312393400e40c593e224ac46785a512ee27c476f861b125a18545b48619124e21fc6e684031db21f241a686b7018a2414060886f01fe3aec71f849f1aa624c26e6ca85125a2da4440892712462fe448280c110de097435b80ff028e3b8441d8ebb09362c3c4988dcd145d25de2d289f11db63b7c2be892d1d26100c76c812f07ea031448280c110de03fc75d8ee1152e25dc6d58566945f305435c8a2e9d771e6c1fa888107c235a416c82d3030a36ac75d40c58d6e0d343768c3b0e6e274449887050cce0312749c927124621fc12e834d0d6e31743e787d10e921e2c387868908b6121c7494edb93e23b6c76f8ed907ea1e6c35b834d08261054493892310fe3b742e585cd0f821b7425b4ee19c7e126424f8b0f12613b7676c834d0826249c43f864d1dc2080c4828c3d0987209c35b86ed1c6a130a76dcedd11022fe476d8905021e0ff4060879b1dc2172c3e086ff0dfa30bc0c5856710de2ecc07c8cff07ce06d4194844a9dc31e6c06083fd0c9a3b840f2886f01f20e140c483e7036a0b646d54ee1811603fc1fe864d03ca06ec6d586fd167d3b7e66b89329dbb2d344994edb8f1a1f3a749c71d1099097e12f8eda9c93218c5238a970ec239222b3c0ff0acd04be07c812e9b2f17dc6cb471d83e21c721b2c04900960d92102c64d040a1922097c385025e3a4a47bc8f70939112e0ea844a9d67062c7594edb89161a2276cc4110816247a749c5311d253b5e14e898a9dab262c3bc4ed381b2239a768c6970e92318a265c4cb0ab93b3e081886c82d7013c0b54b2d82022cb2766c36d0ea93b2e3c68c629d9330e40874ec182023b02763c3b70eed3b16349810e9abf357c48a4ddb9422153c2fb8dda9d8707242ae45c78b8e14d275fc53714223afc2a74e499c920f8a75cc1851d713a8e6598e9f08ae3a8c22e44db89b611664d88a0486830d0422c4cd18cd21acc6684ec18c1a0ff45e387c09d7f22f446e4eb186fa3ac263ac61918e93af607f80f9004123ce24088f29c33082c70c428b9c620a2c1d44b3f8f362cfa728cc49021d0c9e1938e509d772d2c05442058176081222cc459055d3ae610581b09cfb17ec73e4eb58166207a2b7c60f0add3ac675a8eb08ac3012402685609d6f07ec5674e2b809e38aa5b9c01703122dcc0544eb58756090c1f04eb38bf606d2758c3ab07c20c9c14b472f8bba03d45b340c992ae186c146872f0e961e342ae80c9126d3aae1fe87468e5f186c1468a730f96100c38283a30ebe1cba753c26710e906060c080d09d470d2c61e4e9f83d207dc3f74de39806351e30d8d56980713f46014c65809201345ac8896976f267c61c8948903b040440e4a578c1e02340dd481d81f203fc43a41c38386207206fc3810a6204dc5db80de94231e5c6a3458b83ba075c0d843b3876604d42c58de300de28440b5810318ca295c4344e938312037a748c91b07ee2392043c087037539be00a801f1cdd39f63078014899b012c2664df581fe018410b816896fb13545be4dd58f3e37d25bfc79d16fd01ee379807b05e11dae3d08cfe861b088c10880a880b30c3402c85a51516016602c8dd50ed6164402c8dd519da39f26eac6b9174e303c35c8059189e3752746c983021d3a1e4d3876713353a164d68767133d38ee3188ad08e871014087430d861a1d0c71d80591cfa14146c04e7d91621db44624e6f803a222a71dc30d0e86303c71d4bd9881a2f6271dc6bb00b228ec6ea4e19842e02a26eac8b10ede23025e8c6fd070d2cfe1f987bc8ee3232c3b888e894eb245c37e8bd68e870c347378a751c7637542c98bd104ba1dcc35787431c320d3402582af00520d3412e8c73167d39be1868e3b1baa) (ReplayFast.packedGroup 6 0xf8c0c58cff151a065c1f082bf10e222ec4a780230216222c567801905ba0b6c0f280111cde021c054494f931e11e612b8347082610541748a231ab905864a7803502c20ff41f988ab1bf622ca0b0c03502c222cc6fd84788ab3183c2fd8e6e88f31e3461c8c1b118222b42ac8a351161058601a8a2f006a253c520847915620582520cc131159156661c8558946b0a943e688c50e0a15aa4a7c035129d28be63e88aa92f7152c456494f935e22ba29fc60f0a0b1bfc3e041618f361e9c0b087c10dfe1bf4737818b036e022c17d894f1115137e6c187cc8923076c09444798f4e05843cd860f0bf61f24737888b0dfa0b645b5444b88f211d44b08ae1116d0ad626f84e50d1901be024889315d621c201ac44b006a26b44f8893512be269c15a8d750bc601bc47342b5931a25d445389431aea177c2e782b19a1e0ad2037c035123a112c4d6895f00de12442e581010b3a153c158898312950ac645482b1139e25ec72944919aea26b2037c0351332269c037857d134227c422589ad134e24d44af8d0f0bb626344ba88a70f5e1ecc3c187850dea36a45178505120501be2258035135a26644d3895f13e224d468785db0922076c4c68975114e36143d787b30e961e1437a85410a7e21346d480e10fe2095454884850b4a28bc48183bf168e01bc2858b4902dd28be1a58a2e856b0ad46d44a2f86723292509c40508a9112e01a89f10b4a112c14e83bf1da9112e4af89a71206284c769893512be1e9c4c688a702860d3422a840f081a10144a58b35131e112c0b0880510961fd4011805c9427240c49a895f134e247419f898d114e33e44c789af0d6e1bb46878bd904e6025420286e5052220b41674a1196b220ec24e4235846a1d523e3c52b1a891cbe6be89568c87062c2fd85668ab31e341b5841119ee0f2c51287cf019e16c4509452f81ee122c2a1449181ee122c2a3415b8a0213fc3e8412f87ea3aca095c61b0afa27da01ac5a5006a03161df8a3480770d4c7334035806a25644f8892f08223a7422a4035807600d46b8895c806b04ac01a803b13e2248406285a502b6106c49b84910a5e04bc07d8ece825f153c6ed85f70c1204bc46b4491807627c449085a5018a00d4095815b06d6255c477895b04f62ff42488559072d15c6334868882b7255c47789210ae2190c07d810310da14bc0ad4643924223bc2b889570a9e376c2fb860911ae056c097c12f070a2ab4436457196ee256a095c0c5007627c4095892111de15c45f5895a8ae30dac28d84918d6619a43aa87c71a9504ae4f8803b006a255c30d88ef025624820adcc29126d04ae5bb895b0eba258c3e8827117cd00d6062803b11de27c449085a50a5200d4201841b126e1e6c09580fb020621b41c1815b0a5e09244ad83e917fa2a5c24c8d06825714a459585f70c12235c0978aad10da04ac31c8b68806b00ec47789f10b4a03142948921006a03ec081886d092214a4297864312b500d601d88ef13e216940628529124200d4248c9370f1a09fe74a8966806b2cac2fb8034825f19dc0ad40358a5215444f889210c86259c4ad81111bb614bc2b983850c7221b40eb803502d100ee4f8812f11d6104401d8901018a09fc74d88fa84ff24043c089f111d616942948490825f00ec4f8812f04fe10444f8803b025e09fc63e872f11c909fe4998b37119d04be01d80c50b4a27c4097827f0806104476c89330ae2220408083f10562273c2a785511cd62ee416c847d07be00d45e581a902d1273e15883f10ec21d64295852d09020f8424a82d9002915c6522890484ff04bc062803b0b4a27c42b8827e92ef25c43c08a528ae31cbc2b88bb68e5f36bc22b45718e5e0ac41f88101114a15c42a785510c1617e46f887c912ed15c645282b107e204043b087590a5614b424084950116005416c83e107ce34bc180824d17d63a8213fc9331d3624b2097c0c5020200ec4f88b2b0b9604bc208827e825f03140808b2b0b4a14a401d89f10ae21cbc097810f0f1a1242097c1010a52154450a812f056225de741847c8e5f2fe422b8daf123515c62e5827f96c624ca01dc9f1007623ac06285a504fe23ec47584110ae231f4465457191d61044764872f05ef26bc474427f94f615c4465403b807603142d289f104fe2a144bb841117f2273c63e88df0c362de447182f70a5e28442a78d4101f62172508c2f70a5e22f45088385155a217217bc3f30f361d84295852d03260bdc16c87c10dfe236a0c9c3e103260f9a4e7c41117f231f446649778f3636f430683f5090a1f0436e89770e5f36f43cd83f50c1a1f042788b2d0a561cbc37e84d492ef202435b868c84ff03142d289f112ee100c76c827f0f3622045968dbd0c1a1cbc1fa87610f822064278870292ef22043d3853717f2241463e88cf130e04045968ec10e5e2f1c29586ff17a11cbe5968dbd0562112c24984808c872a4c5aa87168923104474b403b93e21694062849108222fe46a9857100762a122b8c41118f900ee53d8529119a238c297803b01f6040c42e403b8a5214bc59585511d7e22f41c2885d00760104569452f8cea056a248ca7b04ff0364467420598fa233a0adc38313e90316062815b12ba335c4aa415b818a25540ad89570afa09fc4f8892111de050c39786b70846108420d8937092215f43cd8887129a254446983f5040a))) (q (q (ReplayFast.packedGroup 6 0x254c43686dd1c0a256c35d806b03a224843db89570b22127c72484b913e600fc05e41d18f360df41f08819129e0ed472382e082c300244ac8011006a255445a858301e21504662851b12ae058447784df08061e9c24889370f360fd467f823b03a221b2248ccc512ae106c2a5892082c300d445a816112b111e6662872e851b0a3471a895a83a3160c2a38cc5090a255c35f806b0b2212e424c849f161e256a0b0c0f10b061c9435b8a4b0d06160c0788887129a254462c8541198a146c4ab8591028e33ac0f78806802300d4004895902c222d44aa825d11de004449b836d0921004647780110bba234c2e587a70f360fd411d87c10dba09541318261121214fc37e88d703a20984484826304aa177446983f50b0603c4443894d12a21d2c3c48ae118421a043fd87f1019a21b4045806f03ca0554593805e802303c40084321876a24820e8c887129a25443e684790e1224846108967022a1fc20dcc8890f821e643cb88d7011e2c1c56e832105ca006c009810b037607440dc45c98f36093430785fb0b6209844848ad30f92022c43644df89be234a2d8c60f0bf6235a0b0c00902c225522b5c79b14dd137e0fa8cd482c325640b088ef09be1d341b584791241137e0b088ef12b200d445a80f10022177446985cb092224dc1fa89530dba15ac490896715b20e4c088895704e2137a2b5c6dd0b0603261da80c889231e34614847912ae24845bd849082c3256401a88b501e200442ee88d30bb2172c2c18c59110e253439281610e921e3449b83f512a61b7455044df9c0a2a644ad44918f1a309c3e6895b0e0a26e2064ce0512b635f406440118b06004223cca730f9a0a944ab87050ad6256a0b0c7cd02c21f3a008c541198a146c3a589570f9e0a942c8861516da256a004c011001200d445f8993132e2764209841512f225844498c4306a2397a22dce6517ad04a63c087cd08ae32cc6508a9d16c607b440384e50d86174c4114011801200d4094810f0f1a102c0088c4913b207f40f6898112d2226c4d28a3f033232742e98bd2825300240948d711349113654e86ef0dc2328450285d316c50bee3c0845d03fa2d8c64e8d851b9104a600481290806104417d8ddf12660df461a8901076a3ab41d242fb806a0042094c009006a00444ec89a50f021f3422a8729153900464618cd7118d00260048993006a22fc10080111ca20fcc1fa8e0f186d00460048993006a004446e81291bf6043a094c8dd132622fc3cd82fb08061044495837d07c6331c09442fb98fa2372008c00900220bec2018411081624ac4a7810e85f700244c9803513b222fa16ec835091904a64bd88f8802300d400488bf122630944c94009806a00244618129002105fe28f852102fd04a616e83f307fa2514205812885bb245c1a382a70293043c1fa8148854f102c4d7412b98d616ac2f64011806a0024461801108061044205892f021e0df4095894f11c230c4153857b1c123a744f642a781e211740a78e9d031f044457b412b922e0d1c095814993da2382095c917068e100c208892f0816043c3cd837d07c20afc209889b1302065c095857b1c1223f412b8acf03fa052c61e8479104e000c12c82a70d6a0a12095c40b021e1e6c2018411125e0df41f1818b122e0f8415f80f1025633f45eb83a30c1e0ed43e088fd0dba0a42095c79b07c2206436c89530ec6172c7394011806a002446180f1113625a44c081290022251422b878d06da07f40f683cb03321f3c2d887f317a6217c3128487142d04a661884568023004422b81290292259c4974011832e26bc0088916825315ec704812a802323843cd853f113a0044497836b19ee046416e81e503fa063c2fd818b00de04a43e0418f8f36030444e896913022f5c3e4818f09a223f40118bdc85bb1e6c078889b12d226046aa845b1d3a0d440c785a70bf6062c2e48c6b17a5063e3cd80c1113a2f5c3e4818f04ce1342008c8e10f3614fc06080f1113a226c4b487a706fa22540558085002207940f6806f17ae1f240c786c109a2099c47e86b71496121c71f8c7b0b521d2c26f418f8f36030444e8bd70f922b4c04584d0825723f474e845b02962cd2094c08b05f6063a037c5fb1ce1004622d814f1d3a04441da83a704e20a345d089a2801300d400882011892043c16e800907e60fd420a84110402160c078898f184a01bc4e18c6d187a2334409812880130b7420a8411080600441008c49021e160c07880350012310c4c7806f138631b41a68c3d0222204c09488cf11960df457b412982561774248400985ba104c20a8411080600441008c49021e1e6c2c180f1006a33fc621898f184a01bc4e1815518ea31b41a68c3d0222204c004844d0182253c437802313c5002623b80091a8e04a2226c583120a0df41d283ab07c20ed467e88e90d82016c64b8c09089925ee1da83a51afa07624a7c79b0a7e03041be8b8b1ad2062c5be42dd93b2004216dc4870a8d058630f8d82802300d40b084111162102c087801107e60fd445788ab03f604ac567897b1181004620888b10816043c1be879b08060f8c0b8801117120b6c3cd853f031639ba008c40b021e1e6c20888b106fa100c1f1817100220b6e4558d7f03f6021e2ee819e802322bc20184111162102c087837d002222b41da83a3051a38d446240118f361044458837d0806) (ReplayFast.packedGroup 6 0x3044538ca3711f129be02c83b70f8a113c573803494c335c44cb46bb8b46016401a40a594c202946c688ac851b1aec3b940a594c235c446380a5182222c2052c28d1186016409488bf069a029430687c1954a22aa052ca6f183622cc3cd837d069a0a344618059025222fc3e286b9154a22ac1fa87c1153632bc5ae8a4f0aaa153c24980a494df0a344618059025222fc4628a6f0c1a03644554a6f853a2e1471a8c1b1c0a22bc45986dd17590a363b986af00b204a445f85ff051a0a745c286691b6e1d64535cd150f75298602c81290b3222fa527c0fd020a222a34dc04d00961a6a522c99f026a231a085c18907ae042c01e8bc8904f016409445c78db2092433c454b8b96331206ec0dd0b8d0d9600a801f18e1056e1b2815b1d3e209c34983730f1a152c35244b7890e1bac25b4a2387ea0fcc46647078a3a1c1a041c4c70105058602381608edb1db451149f38afa27ca3a2c79514c11c1e3a287069483016462044db98da136a51acc431ae509fe02c827e810702640414a3386ca28ca1cfc587073d28be02c8ecc83d710840f542b78eca0ada0b0c0ad02c111ee23d8cb4944f0fc45b942f387e20bca321c3f10c85288e3598d4a93e71d9c6a3477189e61dc2281c7650a05279e02c8e4a93730164597464187e2190229fc3fd0a7d25ee0268c0292cf0df4546459b8b362ab22e4c3f10b91258e02c8966929f01644b148b98bfe365a42fc53714d521263cd8a2690331d3c2a244dd8e6e1cf426e8510902b00b403f481183ee11723fdc6dd0e6d1fc60f980ed029d06563a581948fcb011c75a428d9a722312094c28d02521b8635f8a4e8d070dbc46f44c38b3e3822117c1ed045d04a6261828d02521b840a187a70a6e1f240878c491172079434188ca8f930dbc3618751919623a4397c34713d91b86261828d025222b457488eb0822168c370810f0d262c2447f46e185ee1b0e3cd83f3167e197437e87bf0be611ba261ca85051a04a4261859f16120a341b7834d0d8627b447146c3851a0dbc23c834d187627b436e8b3f1199130e094828d0b3e2c245428e8906de130c36188cd11c6345459f46c3869a2cd45578cf908ba31cc659804703ee3a7c3fc882700ba000c12f86690509130e261847911c5130e19f82570552012c5578c731966130c75146838c0e00da340c69311c5197630188488bdb1bfc617436f8c0e15aa0c6c3d7036104a66b88901182617b46b88901025226244b888a30d1e097435b8415082610441a68ca1187a201c413814719f2324c3c5851f050a0dbc0c645ed9ae224044638c13069a100c2058411021e24cc1db85b386fa19741d1454b879208cc141453188ea11ec34242fb841e06da179c1890c8206d2156c6b705e504a629881291202228c4c489a91aa624cc1db88c7069a115438586b5069a1cdc39e84dd051a18f41a686b50e16104c20a825d0a9504a62988781025221dc47888f511fe0ab41528781082a0bec2488af915391136288873a855b1e0445683b70bda23aa094c5310b660edc156889f130a25b4462844d02510bee209841505f50ab629885b3076e0ab22a5c2af0e7a016c3f242ad8f022a3c2a5834d0d6a1c2c15684b30d010ab6023804b05591a06609844d882a104c226454b8d6a1c2c43888bb0a9519062fa86050b931f243d1801c8a6314c42e489011352354c49945c98a621e042e488eb11fe17b620882a48b9314c42d9c5b3182224c22d9c34d1aa621fc49389231826104c20a82fb1aa6249c43f870b0d6a152e1a684df051a18f422e854b01761cf22a5c34d1966304c22e8415103d14c62988d71120114c629889a91836043c1be8a71174114c66e6834d1c39137e3c089e6896f37a42a244b388ee11ec34a44918ba61eba23cc25b1c790c862d9852103050a363e28537089e0022117c1fd100d07460248814837314c409b8572832b31e45904161804a3572064c7bf0f36349a061c47b08ea1a2a038c5fb15a10046274849700e2030c2594009801200d445a895912aa00442c18d9f12b901be62c8a0480d71bbc6c1401180d6004401a800912b2255445a858301e201bc12e816111a607d42ee80c882c324dc20d841d083e09743c6824d116a2554130890907fa05842e581b90dba17342ec8887129a25440ca81ff0c82360c3e5419584c609542c180f1029e05544088ae10d02278c05a84b682c3106c49088ef076a03c423c406f92b222d44aa858301e201bc46981f50bba0974064c26311de25440a781550c9a194c0e4861b0a1e255c4f18d7d08420c82037c79b12b2100c3d388b512aa160c078894d12a20fd467f825d11de08ec2e4886d04aa098c130895312121bf437f894f0116235c490818b00de10841f181e50ec22ed40eb822f01562c7c0a740bd8dfe235a035c011080600d4004895912aa22d42c181610b961774469819511de01ac49b841b12420ed406486dd0dda38e43e080bd0eb6242414683a280d70fd40354195806a002445a895512b205842ee88d30b9a17642e580110b0603c4443894d12a21c940ca8937083a107c40386b7028d065601a88b501e225642c18725110e25344a883f512a61b7435b8aa11496317412887510e9e122c3418c99108e1fac0e281c901a102f614387c103721d6c3cc8267074a21b40ca80d3017901ae3d388b501e225643cd8cff0476)) (q (ReplayFast.packedGroup 6 0x36140dc839f940a13ec64a434b8b8a2822015c2ed05d600ac03e433981260c7c226423b92d208ec4ba42a7922e29fc48a423b94fe2592102cd370a8906e62f28db083071e14248415b8bce31ac190819e82a720143fe83e5103633d403f85d5033a033c0c141398f320072094c0c1120903560608868814b005c007888a813b096c39140138b0227ba004c0090aca004a004c0d5027200240a980a5013a104453780df94f2266a04ec0d5027200240a9809d014a24bc4ec809d01aa04e40048153125e248c43f80130b3224b43d387c5167a04a405284031db22c5406f88cf130e33fc11d8abb10dd037e20984150c3616041008c4306a2037c38484da82730294009809d01aa04e453786c31ae2273a09cc09d16c1037e20984150c36334c3c484da81ab1f1404e8b3d02520294495899108220354530861b1a7503563708012813b004c1da8d890986280a009c0a502861f1409c815b040a004c6e58499093e027458788fe813b081405281430272056c3e280131b9602742cc844f03720f0442c84a51aa218341a68bfb082227b4467401382b6081404e8599027200243e280df01aa23fc29480a502861f1415380130493309c08740df873e305206ac0a502720274102815b0a5200241538bfb0695004e2948a1506fa27d4009860d19ba254c21e86d101821c0a009c37d0f36035433c801b0026092408387c7032503561be84d30db2064c1f380d501bd0a9e201840b021e1e6c1be89f50b8e0f82102c15b0b3202940a1844f06720f045fa809d02b6029419c8139054e14dc004843b00b21e9c2088ed9125e24b443f8923126209743598669040a261c4a986dd1c090ce60ad8beb027202740ad8009067210ec47e88fb154e23fa21dc34b17f602921a5c0a51d3a268c71a8c3b122e1b7460d89ed021e23843068bac867302940a184030816043c3cd837d07c6076475842a791f6358c47541b9982224ba0adca030273027400480a50c7a167c58481530f92209c4ca834d1c6a1a4c4f681390191054e2cf85ff1a321d643cb8799029335042a6848f179d02766b887c5013a052402c8129132e113c61180a502860f041cf89a9134a08042948901114a16440048153032e3a0c359866904ba36dc624892910be043c3d1837d0ec6259c33b86390372120a0a9cd710f8a02740a480590252265c2278c23014a050c1e0839f1352269410085291202228c4c4859111ca03ac56786b30cd209746db89ed0f6a172c19c834b082a30ec3448807034613843ff8814829335c402c8129132e24040a4815a813b02746b889a51406166402c812900122fac480825d133e30e408780a514de24cc1be820108ae100c4518971028626a43598669040a23940a98e831b6e2ee44948e8b111d081620984150c3616041008bd513da016c15086970e22136a0a9c7590a5a3ac44b3813c813b02746b8815a813b35c4480809d02930d3445189890b3e029412e86b7183627b408788e50876246c3768ca11966115420a8805109e28d434684d90e7d02766b886808013054c2b28153054e02940a1844f152200241e08a06801300240a9844f054e2a440a480a5013a3184087409d8a5202943e283f307ea0df44fa809d14e61d420a9c009054e0294542829d15261b0c1008a9b18721604537810f02a6249c1f983f5120a08144678415082603ac5ea89ed016a278c403800100ee205c4d8818303392a6e537892c95272a141538e090b32280a542c009014a052454288fb1872043c1f983f50ea12a160528a8504020d344f68acf144529ce1fa8a9a8293002415380a511fa3a7460d814894071f142278a0294c31f1453947c9904e23e2361c99b1ac624ba1cfc6b9073d1a063e289971d0a04a2004c7c5054e113c54986bf00b200242cc8beb181a141c6b889a51352267c69e893282b7056c48042a78b3e36342cf86c3161202943e4810f054e0ff43408a6118911a061a689ed0d010a9e34982a712311f261fa87c915370d344f68a23152f38d447146c39ae21b0c4e78a93814a35c44c488a312021adc1a68c1b13da043c47283f112361bb46098ca1196610543f988531b261cfc26c8a34840b081453c87b511bd0816102892e952301643e2800894e73a1c09489928df7173c373c6fb0dce213217dc08f05f50636042818d1791280e02c8008939f165c05289cf021e102c3c6836d140624cc58d899f04ff14a413f4a038b2e339415289a8939f165c45289cf126610441b58a7311ca2c6c4cf85290476280a539c4110f69273e2cb837d076a33944d48e35123610ec47287b508060e8c1388e02887b29cc2a7443b8c0222944e780c107e210f421d8a03041e02a42968085111e04140dd4a8f91fa268c1da8b0494f729e449749cf939e29ea546c0fd020a008253dc0c1140718045018a738a9a350407e847c94df10444ec4a6183e6232a361c0590252298217bc34b10210106020847c82b7304449940a5814a29bc58580a514de35c402c87c5089e00d435d8a7313ae29ec48088eb0bfe104457382f70d86043c3c685150202057c62488cb0cbe056c30a8e6c8a2b17fc3e38abd178e294428a89be94f70d345578beb126129ce22780a514de35c44eb80590f8a00d471a8a73120223a43618ec494e738d412e8c11183638144998905021e1b7459f4a6f814a01640948a6f1256) (q (ReplayFast.packedGroup 6 0x63c00484af089e29fc6fc836f12fa237c403881702b60ccc705815307e62e5c32e8023170e21aa11ac0f102aa053c0b180590f920db422e8333016a201c3f981d105c2324441580070a420b343658754831f03c402c80890a6e050c11a875b0efe1e8411d8407080a0db4499818f133e147466287550b960e040f2820106d226921c0c57f0a3a02244b8898901e2100c077814f02220e941da890118fe19b4671418f846a1e7c044879d19161d641c082010b06063a1c0c9a5199a1b845f9860511c9063e044823504761014499875b031d0b2e3168b38846b150c0788089080614dc0a1872312660df411a81e504020b2c4d28cc50b960da62618036846b150c044872312660dfc1c0888f00460df44a4840701e2100c3a6836902c625c44c488a300b205540a786d90a3a1e8c1a68c7f0fe6338c648823519f11e8e2038089004626245b2845c8db3150c044872312660dfc1c0888f00460df44a4840701e2100c3a6816313120b2c621898f069a1b6234fc59f0a2e19922a1c0890e4624cc3d487a304022694004840308a2130c480874d00b2147434f88a3131207f42a18427063633e22a1c40301121e8c10087dd0c2a26940f988e50f52147439189330e9a229407880590a6e050c1e185410b961f4c08885428f9300244c784268f47100c04487a28f53100c04482cb04021e8e39189330e9a063e0788089080611741a68901031e053a3a6c5830afe0b2a391c08908061d0416585830e461d061b58bde8e47103c2068405001202244c488a301e2100c165820100bf342422e80b506660d3402f42e1840203c4004834d05c11b6e4a28405125d194e28786528db3278c0aa46d7880a24ca314c3b51605116e3ee845b07550a2e6ce828b0e3d150e1d283ab076a3414107803689231f6c3df85bd1cfe1ef4367836486571b5c195871e86cb13541b2430b9cfe0c2a22dcd05052e091600d82450ec6170429a440b8a3e15021b2c01d06c90e7e35b833984b60aa2185c7bd0d9e30ba17cc8e50c0a2692165c99f14fe2692038c63100e1017e04a882d0fde1fe40aa82e10596000c02f42e187ca216c62c815518ae18a432889e30052150c3a5874f05f108ee3ca87a11291022604480091bbe269c4ba898d114e08ec2618cad120508ee004808912ea26344538935081a103c3494089847602243d08ddf130225a444d845b1289022611d80890a3a15fc02c8ddf130225a444d869f05c21e1c203849085c308ec19c8059011214742bf869f1bbe226c4b4889d1302155c1c48403128a0df41cf8d99061617a447082e111fa1b6448b8b8b112a0fc404c8e6517ae18dc20587e085c30df40a183b50db60a1c53687e103b2078452483e30c6e0fc426982e08db70df40a183b5050e29b40ec8d8714920f8c47083f116a5022611d8ddf130225a444d808908b7101c2048692811308ec19c8ddf113626041c48403021e0df404486db0db2245c5768c3107e22e2c22d46db821e0df44cd88fd151e0ed472386bf050e2e541d283a1026e1ba43588021057a0a9c26dc2611589022611d8ddf011215ec19c810f1336226c4b489810806136c36d46d98de21b6226dc37d076a2e5426d46d980122b3c14881ed03fa34c226dc37d076a391c35f8287074a0e8403281370041022611d810f1bbe266c6cc85cb0bd2238436c80891c762f5a044c23b1bbe36642f488e1113625a44c084db0672043c1be899b113a03c41c484030012102c3f086350e46245c44a80c107e233fc0108163084e0c4422e81e501121b6e65688fc811302241da8bbd0db613b459447238476377c44d898109b60ce41c4840300120d1c378845d03da109c18b82911c6a2a3a36cc23b1bbe36642f488e10bca174c44d89691302136c19c810f08061b045c5884d10460a9c40183470de2117411783170055102e11d8ddf1b3217a44708339021e0df444d8969113a260420184c90816245c44a809b0e3e1a3c6568a8e881708ec6ef889b1302136c19c8389080600241a386f108ba07b4213830b062e1c7c148868f151d08ee02c823b0eb21dfc3d0810f080e10241b68a530f5e172c370840b0afe1b0c36c84ff073d102e0c1889712fa102a388c4ff08251b86316858d199a286c253865a84770ce42018537028608ec2bf8d990b961f7430a844b0db20c2c188840708ba043c0f2837d171e167c5d146d980b21b0c28e857f0d3e155c209839e8d8715fc2ab8c64873f0e7c6cc469f839a3b0a11dc63d0806002411d8a7f0672130c34f88fa81bb292406e8b228d3f25f444b8cac8517026c1da8e231c5e0a2a349c1830815058e0e081628d031afc71043398672101c204840510fe248c4938a3f073f060c2f28d85073d0ce619c84e1081e10346ef898112d2226c6c281b9030613ec64a8ca28cf3226c4c087f3108203c402c814f071a045433c874f0ce203bc5e2467989361a7a270cddf125d0ce608787a114c61e143c1874b0e8218f42018679124e248c43f80f114fe1f7449686150afe33140dc8ec30f52138455484fb109e0ce233cc7410e9a18f42018009081a103c64d81b909c215fc11d85c714fe25f22e3c7850f060e7a270c74109c213fc53f841289c303c43c287831932136e0fe8d5a892336146cc84910bca0e7a226c0f10afe10b221dc26105d510562c68dd0882713f46ab897c8817) (ReplayFast.packedGroup 6 0xb861b5836d123d0b260008456854f16442b28be2848b113c0a1815281130004044824513b22692122c24509862404145c00118250916000844f028624cc53c815b133d02260448ddf113626044b4800108ae11540f6805e846b1e1c76640898112130c02c80010a6e050c22b845503ca07b40fe823b046a15fc3618d990b96174c2f2859f14ca197c315844b18260cf447a8def08dd08ee2c68ccd0c5a0cdc1174235982623ea117cb1d0b1a20ba077c21f16b50226227814302a60004270808912d2260444d8963023203ba0adcb1d1bc20f020a9c59f02b503be5ec8692811300044ec405f8372060c27d4001811203b40f9805f0afe14740048001131a229c0a986dd089a24d472a854101de269c2ea85e70fe2045c23d84c3183e240a0c7c57f0a3a3322044c0010012239c0a9805f0afe147404489ad01e2063c1fa83fd0f72247400480011296101449a80890a6e050c19981e5040200dc26189a6831f12bc58887be82a7017c2bf851d0012022400089ad095e1eec2e58cc880bf017c1c481530b060804004800112ea26344538c43062208d20a9c009000202244d684af00be26844d38b1d076a054c0c787ba83b338d44d5418f8dba002400089031876303c4d541538002002404489ad00be26844d38b1d076a240c1a68ccd0d5e03c44c688a70b9626dc0f98c0f1356068c59a8c9319f238d425b80ad063633d202fc009000224d420289a102a603c44d3840f081a160c1008009131a229c02f415380120004038c44f0286333458e8ed70781000620180090a6e050c02c80f1031e12bc6e087dd0e0a185400085570a3a15fc3618ec3089601c410089c302a6037408784070a8203bc2e585d90b9a156c2098a4d0dba263c2bf87f319c628144bd8c910ce20b220a9c0010012100c0c784af0fba185402c80f100e2270c08e82010afe14747618dc1124e07640a9810f080e150407781551caa172c2ec88cf149a0ff436e822f120907663df85bd0615054e00080090806063c25787dd0c2a03c403889c3023a15fc6e0823b0d9e054c0ec423b801212bc3ee861501e2270c08e857f0f7a0fd40ecc9f7119d054e6d5856a80e300042bf851d0aae0024201818f095e03c40448537028601c40f2815301ba15042e58629006d03763ee8dc106fa037424881d903c20fcc524813d00362d4a0a9c009031e12bc00080710e8211440fe81f30a3a100c3ee86150afe016476186c3089e050c4978927119e37e40a985bb06de181c1fe8387021e293448284d7080e1b742978261085501c629b80010afe0024201818f095e1f7430a851d01e2016476185570aba044403880dd021e101c2a080ef02aa172c02b855b0826285c63587bf149a121436e822f047618a412288fc8477370436786dd028637e4317828b047619e4237824598fe30ec4bd423b941a13b42cf8ea4845f113c17383ff032e0584117826105e108be05a833f13c503763ee8dc106fa29b46ca8491076a09141f9845b16a61a8c06e4071800203c428e80590afe0024201818f095e1f7430a855d023a3b0c2278143125e37e40a98c2f0c0619e452689050dba09841a3815500e20c5c2ad82f11c6a02b44bd41539b821b3c3dd865502b501c63018a4d0dba10ea000c0090806063c25787dd1b82022429b814302a601c4087840708120b840f281f304021144000899b11be18bc3038a4d006e1b3c1454001840207f40f983891b821c1400484af0fba29fc318863511362604618823b045e20141fe8817109e0a9c13080010af61dcc35784dc800322744c0889b01e200045eb86cf074a1eec0a885cb03b615042a38b9900520b0c5e2400189ae0e043078151149a074436e80010857357417842e180e2043c204840702a60e24201818f0a6e050c1708583089603c42c18c4d18da08d2170c3891b821c1400484af0fba0164227842b112e25f44cd8df90c5e0b842bd87770ee60ed435786b911f626741a6854285c322644be80f1029e05541d2805717da0b8448a86798c061bfc52642e185ce0b845f686cf0f7a1eec30383fe885737043828009095e016453f889b130210ac2bd87770ee60ed43578c0f11fa3a744d185438cd22cd402d880e885700242578dc114fe1f74318823b113a260431a838901e2053c0aa83a517ae10ac15383fd0dfe23843dd85cb03b6068c05681d08857260422782e704c20d1c1c083fe874b1b3c38c87bb0152172c05581db03a10e060cb84d70c1e05845448a4c84773a043de86cf17ad01c60048403031e12bc0a9807106fa12443ee86150476160c1c089cd14450e060c78403001212bc038833284770024201818f095e054c038837d09220fcc19982a682a7113c0c7823b0012100c2578153021e101c202892d124e248c43f8a7f0db6080411a4153831e002420184af0fba37040388153125a29fc318892f06160fcc1b4cc25120901c60f9820106d230c44cd807107ea3a043de8b6f17ad0da653f868282a7113c11d815285c3180c5288a4d09da38d4215899c8477050c2bd815b8eee1dcc35f83c082a711740048403031e12bc3ee861502a627dc32685cb0f7e0d1c511415382a611740788155016a103c2068403031e37043828009095e1f744cd86790c62268c5bf8bd706663a041f982a682a71174078836b02aa02d40a78059158e103c20683c30806)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3ac044411b8c5200043ca807f0236043c46e892b028b10143da411b80021e5403f88dd07e62cfc74087bf0dfa24342de84030f6901fe1fe853f10021ef2013c14512023a340a2890110ee23c447a802703da0b9c3e283c302960e240ad88fb0dd207f446581f301d636143d98d8b0bd62134401845708ba046c03f814c83fb10fc1be87a101820fc44b38b8b0ed63994422846f092a165c6e7415b829610fc3d08145120221e401381ed0b1214a453f88fd0dd2056c46581958bc61eca0adc37d01820fc45c5843d0c162dd20a5c145120221dc47888f5004e113c0a188eb0782348c67d88fc828b359401341378b2e0004470823103f9025608e899e8113047414540718bc635d2031c38508f9009e0008997004e01c407081431afe050c00088f9076a07b446e8e8d0f420df421f8e47026e03041f88e271cca321c67f806310e901c601380e1000223e40f68143125601c44c88d7f11ba0224087840514f1022600080c107e202540f28201132602241798441088621d4007826702950256000809508ad02263d080890fb902561f880c10f42100c72c8cff10ea022c04480950b1618da04ac5bd1cad022606087a107e233fc43a8267011600ec6fc862f00c6283a038c0011256009c47c81ed00b20dac038810f080a115c0a2839480e30004038892a80c7022c133806280e300040a180e11afe2374038899313b20fc406087a10806396467f86310c6a21d4133808b0076283c031c35b1782018c5e484f1124901c61f880c10f4233bc3168a7f00aa2bcc2208443029601c475340278002265c47c8961112625e40f682e7004e0ed4044899102b608042c08095021e316c536415b800223e41da8681132504de3d0837d087e29b41f88280812b091422b408983da000447c8961112625e42618993040202241da810f06fa10fc7238a6d172a0a1c1d0813710ea1afc15e408988ae102411740278002265c495815b1322009c10085810329009e0f6800111f2265c495815b132204744f3810f14f2100c4c98e590c5e009c3d0800103e623741f880c119fe21d40078267011600ec507835b0111009e000899706d601644c8811d072e29e4207840d112625e422e814d016a278c04a8003004e20a4703828282b700044958961112625e40a18cfb089e056c4c9411b851a046c22e833d06a2109a146c409147e11742f585d709f501fe19e8351084e07140ce802500fd0a2e2c0814e848b101c204836d0f0e016451f845d06a202546c287ad105a2be429185ab046a0f3411b82cc845f28fc488845c83db07b411788e9101230943768e0511fa23fc2cb8b08845f07b46c7822e83db07b400088dd0e5e244a117c1ed0ea208bc6b28244846307cc11842458aca07cc000844f028624ac4c880eb085a054c6fe422f83da00044668c25045d08ee0758bf0846303ac08e857b029d08be46e88cd11c2165c1468a9683fb264c2c4899a83db00040f6862911f223a471a8beb11fd07b600081ed03fa244c48288e907b2043c2028565046107f600081fd11d63094495892f0b2e38d4146893083fb07b40fe83d9021e083e20289ae83fb00040f681fd13b21e542018405021e0fd42b58e7f0f7a17ec5b7890c83fb0004227814302a6264a0f6c1ed06d207b4100845703fa246c0f6890f121621ec621898f11a107f661281ed8002113c0a1820f045e07940f6810f03fa24cc6898a43120907f65f48405000207f44898601173a08c653c891483fb0004565823b132d07b600081ed132e246c11d89a483db00040f6892b120a24bc69a86f10d5e136a0f6c44f028607b40a9891683db0f0c12289af113626044b481fd03da103422888071056250c37887b30f5a171c27382ed05e208c416742898b0a337a11dc597051a0a22117c8f91b8e23f2107c2450666245a0cac42d132106361318940830f18cc0c3414b8152083c1ad818c8113099c045803b041e0c0418482d90e0213b43028b290cc218bc05440718f4206243208cff0b92110417d406380c6099c021400181120024000807113b2269a038c089001201c4145890280e30024044800100e2268453c84c3126901c60448009000201c4609890280e301c404480090b1a3b5c283407181120024038412b8b8618ea06fc5c10c75037628d8cea811302240f982c88113000406e808913b22382044c0dd01be002404484af0f4e0004077810f13b204ac48b83fd0a7e1ef43df85fb14e904ae00089d9113626044b480f104c20d1c22981ed03fa04ac2bd814b0ee6382435782af11f903be1fa843f06fa124206ec0df01e2022407780dd0b96065466288de832b000458e83b51196340411d40dd801212bc29b844f02861efc526819501ba0ffc37f86fd11b618ac6fc8831088a34e438f40dd887e03720cac22f14fe18b42c68b9d00aa05fe5ad80c70cb503be31e80df01e201640048089095e1e9c0008537028639d41b783fd021e0db4077817f0a3a15fc6628c6b08960a9a0bfc63d01e202243d38001089e225c4be8965122a382c22981ed03fa04ac2bd814b0eee1dcc1da86af11f62024157412b86da06541e483cb05820f9440d885702fe04ac2a042a78e220a9a077c607045e29fc5ce805501dd0a9e0ca875507920f2c36585ab18d106563c787910329037e1228001089e050c4ec892f054e037a16dc5d905b5) (ReplayFast.packedGroup 6 0x34843c38289021e277c311835d16e106463168a7f1aa21e742f841038222047447d8529059503ee2ca85370dd2097466c8d930a621a1c62e898511c612143a487b10b96175c15a854d155214b4419810700461232017cd2317d60f04080810301f6057c625802f11d60a3c499402f8a6e00bc132895c805f06440178901135206ae12e8e8e805f06ac47a88f111fe1ba433486851c0e142454f802f05b906ae0d58403080a3964087836706961f6c19583e9070633644344191919625ac46788e31d1e234a0abcd851b16142450284fb1021054e3ce87dd0512195c5d1414582ae034c674406381be05140318beb02a607640c884a1047e37e42ca83190f3a0a243ed87dd13ca1b543178ba31c56195c0b484b5197227aa031c0df028a38545f58063047f229443c8cd91141018e6fc8beb1c2a165418c879d05121f6c3ee89df05321c1436a862f1746172c12584930a921d8c11f832d1802018a196ce15065908fe6f9823f0081092e5f587db06561c142a8876104960cb60878a3f126624043b689a88633165418c855512e615442fe83c48633124c2478bae85131e7466d424b8ec614b4688414581be05140ec8d39028a0644201824b126624045bb89a8849736047448403035623ac47d887911ea23c447f86e906d62b141318395024a28cc0558a81045726f408741ab98260cf44ad4191851214a42ca8551094a1dca0a2c4030b2a385469c8773161a05142948415094a15420a2c145029724c44758cd9126505160a5814502bb2ddc53c899c829722b45bb88c481bf16544e385ff01be27f43e3854f0aaa1d842968493091e0d940a589bf0f7e1b7420386cf0fb21f6c317815d028206ac2ca85ff0aaa124c2a7852d032200642ca85ff0aaa153c3b08a670ee6054c0ec84ad02d209a419689e483b32c2c0a9419191e620f423f80531bb238d4434415d886a2714222815d032e28041cd801900aa22242d080271bb230ec434415d938a389c2228a008297271c4df85950bfe037c2aa854f138e123c3b083650dfa247471a8b091355037e2ca89c70322052c2ff89bf01be0f4437e891d1a72076206fc5ff0b2a294453285130a9a354406f414b8bfe16544df87bf080e052c0808b0d07fe08ac1e88a5114ca144c6a8822502ba12d425e805509421a8454087da8457385c36786d11cb6199428b8a83150221f40298ea91c6a3764450414b8bfe1efc4df814b03571654691846308be312c3ed86cf07a1052e2ca89bf080e1b7418c89bf0dba17fc3df8595080e348c20e877302a61afc134822b07b206ac08280fd0cca312c25583d10a9a1b4436787611b82052c527884507120e820a4c14906fe092a115c1530b2a26fc20385ff04561efa1d0cc3b0741107645780271a7230ec48c422b938a08aa203c5ff0cf21bf41e840bd817a2422115c9bf0bfe16543ee87db0c5e1b3c1e88a5114ca144c115809b017e30cc25e86a1096905263ae8677029106462ff85950a56350426984c7138e26fc3df86dd0e060fcc75584070c562acc4468533020e084c0c844079a6a2fac4c58c3b13550f4626a801f002a007423e84810a990d963e38364878b1d841b243a58df20bc4271868c87430cfc00082610d6e1bb40f38c9304a20a44178868d062a138c142848d106e20a21cfc76709950e0638682790d390dbe3c68ca686d30edc09a8a6c867b2ddc49043378e0a1ce218cc90904c231543b940bd8dfa02f218bc5990b3e384a0b2c77502ca1dca185c34f0676281217dc83510a10bce3d083e106561f6a176c0c1115d037e32d81d701bd0b8e0e087e4838f107c1e581c70f9d0b261648d2b1bf10b7e6c5845508ae07a427d42d987e224f41698e76859318ac41842bd8012266400088c8854f0f4419482de854b10741e483190f990a3661d828b8eda1ca456042878f861efc3cc8d488503271c3df4245898e134c38142318b123542117c5851aa107f62ae855b024a25ea0f3c343073d06767018b0f054a318c138849908061854720417f8f961f441888d4c82d701440b5415b880a32a20a5c4450736092c36982e2826f10fc21489ad0012257208dc4190396258a013c7c50002050c0f68027023623e447a88f110ee3aac46581f3026e0fcc08780eb0296056c47d817f11fa160422e8155067a0d444d885e113b2311c50284030f1e19ac36f819d1b8105fe3e28eab10f21e542ff85970cf226fc28a86fd1a4218ac6fc817f1565056e08d81ed004e000447c813707e6043c3e28eab119607cc02c814310ee23d42ab858916a21dcc47e86af08ba0cf41a889d9188e1ae420187ef11fe370441c86690e0a30fa0a5c00111f2113c0a188eb0782281c202814594f223ea09bc7951d021ef43df86fd0bee11ba08dc02703da046c6c781ed004e046c3e28eab0f2a113c0a185650296043c0a98c31026e07f45268e450b9618241c386c1028a056c2c080eb0476248c43f892708ba0cf41a881e70bc211620fec02703da046c3e28eab02861594227814b02a604dc618810f0f2a1b7437f86fd070e169c0a2815b01d6160411d892310fe249c22e8155067a0d442f089d9188e100c5028dc10f1e19ac0cec7050d9a0f144f18025033904de49781371b19056e6188af5119d0516496814511bd052e3e28eab0f2a0fcc59f8d191d021efc37e8c310bee29f445e88b917da)) (q (ReplayFast.packedGroup 6 0x3541dd820e80eb017c03a80eb01e2042203ac23f018a0eec47f805f0b9601d4471860d0c1e0fec4ca82dd0f7a160c2a086dd0e9e307a03ac1f5047e03141d8893100be172c1e68075132a160c60280dd0a8101d60fa823f018a0ec449883bb11fe113c02f85cb130a25b444f86090bee0b745cd825d1d121b040cf81a3050224641a1824f0dda079c03a807705d6071456a827717ee0b3c4158c8085030fe470f41c586d6016459a8cf91926016c13b8bdd038a10940ba89ca847f017c4ad8001132a183420e88e2818b017c06289a9047e0a044ca86090bee2e6c18b8776850308fc4718c23180908fe06289a900be172c306899501e23314611899c8213265430688e2818b377c4ca85990ef61afc107405f818a26a410780c51352017c46281091bbe37744ca420f8dd20a02084c05f118a0356165895a818b03144ca859901a9031602f88c5018a01644c2896d1142227c00080f112b610ac4a38c59041e14743db8e5518d624c44718c4f143e0fec35788ff0f7e1f0c39289c70dba186c5128108841f1b1c06ac05f118a031402c898512da227c06a8995000203c44ad842b19da251c49887770ee6323c62c83bb0d5e23fc3928adb100e09740a340d581aa18f429b8b2b0f8e15545e3854f14721d8410782ad1355083e004895b085633b44a38cc31261017e06a863d00b2017c4ca8b2b0b3a15545e3854f0ec214ac1078035047e26a4156ca510f7638a43678364847f017c4ca80d50b3a155424282ad077e08fa156c05f132a03542ce8555090a27ec35f823f855a23fa107c05f161a265202fc20f1352017c1de833d01aa0bcc56f83fb05ba1efa096c3bd0af22964214837d02620fac193812d04322afa107c5db00be031406a82ef11c62d8c1de88a1135608fc10c83f716962974235405f930a25b444f895b13e224c410789a91a1e017c1bb42ef81ea2e7a107c9f11262256c02c863d006a0254107842707fa251c3f488e2841f27c4498895b1232383455288e30ad6083c4a342a58bb628fa062c2a5018a2312152c0d50b06160451c40c58c7a016406286dd0dda1ba448c89a915c6293401a40c58af618f402c82a512b600d417789a9018a0a02177c773146e1abc47f834d1a350a962bd8a8a850323fc7448dbe83b30ff44f4416584ce00ea084cd8302fe1cda06ac0d5132a038402c898502ca231408480010b06065c4ad83b3135215ac1fd89470f7e1f0c140836d0f1a0b7436e84d70dfe246415281c718b209841778161166607fc64c866b03b10bbe17882ef06920b1c64c43b381aa26540b28ddf11890d76238846b06ba28aa0b2c0d5132a05946bb89a882cb28dc47f863d00b205944ce833d0b260ef43b9895b006a1abc1a68a4d012a2a9436e88e308760ff448c41658c7a01640b28afb0069059651b88ff01aa265428e857d01c2293404a86dd0766256c0b286af087624641fe8c2b11c510ee1a68bf9080630746e043b381aa26541fd82f39caa238a11fcda11231035606a810111c628dc47f8b0d01b2256a06ac2f30af603544a388c50b0226743b98529046212946b38ced047e256a179c2f3133a08c4294858901aa251c11f895b076633b43b9842d894a359a1d9c0d5128e08fc1cdcb0d12b508fe4ce8009135608fc08088e303f611741a688ff18fa0ecc202893085e70bcc4ad800913560e6c47f834d047e117408081fb11c508fe4628c35047d0bce06a894701c22c3446282f3130626a2179c59919da24c466189ab0e8a238c0fa842c859730d40e640d581aa246422889a90de210ec4628c250276256c471810501fa0fb454e87ad10d226ac165838305e5114621d88c501aa2464215895b04022b3c0e6443b81aa246408088e3027626a458588ff08563adc4ad442b8f360fbc3df40d581aa238c21380711351109e17383c307e6032220eccc70399105621483b11751035608280fd01a9101e1dc8126879b16442cc899d089a26521e2c36d07990e860a08df487370a74585823e86ef36140dc81831b510dd63c285cf0f5509661a1825886cf05d41bb434b893a25ec41d827706e90cf6577899c865b17cc5cd43198dfa2e6a16ec7990f2e2e6a165c7870f02251c21789aa8533177458b426585922e6a0e7c3f105b206da0e6c009004e26aa08fc1c502c607341bb853d0b6e270208dc8ff123226144b6889f02860ef41db895b12620cfc12b8e890dda2cd40f3824f05d60bc462e83a5015a009418a805d0fee1fd43ff882b0fce201403e82cf02ea047c0f4840f0236073a125c5db1b4108fe01388c4846b1ebc37d87ac822f15742ad811711ed07663c682c713b9064608b8a1082a701640a5c36d0f1a1d5209dc5e31b41049e2388469044628aa058c68718ba1ce433680b101f732c416740958f2a1efa031c39707260724093402f81be16540318d3517d61abc35f802f161a03ec04a860104422acc625869f0cca0f44081823f02a5040e2018a5d0032220443c815d014903ee2ca8529082a0b2c25280d30276077c0c8409581be018c5f58d350d7e052c357802f161a165402c836b01f6231c48089a904f62ff424c8dd1012a0e5a07dc059161a34d435f86af17d6165407d887911fe1ba445686691c6a1a1447484850206258c20181d90a9a1d8428d87590a5a08d43ee87db0696043c19583e883b337e42e585fd0f62) (ReplayFast.packedGroup 6 0x32ec2ba400f80221afc008805300220a7400c800f002e21b451d816b111500460088019001e005c02f80dd10d61dbc422802f111604741af827b165d00be00b800f00320044586886d108a017c0d5835e8023004403a809700aa013c00c800f002e014444585a5092e00ba028c019002e003c028886b012e004403a8055009e125c2c8802e80a3006400b800f012e028404f8a0f0022008456c805e805f146425a40118b3e0064007801700220a74017886d02d60354585888a805f0434008c10300a2013c505800f0032005c422807500aa00bc425811b052e0d7c008402f8032005c0078051009e040c505888b108a017c1c480550f8a0424435802f023a13a44dc827b052d040e0078055009e040c14b835f09d1040e0078019002e21b40818844825b1a3c096432b8d1e0caa01acb0900690ee6700803487672c1401a43ab9b6a00d21d3cb7f00690e6e6ec80348733218c01a4393981600d21bbc68f1d110d965a7803486c71a3c441435f97d600d219ec9d300690cb6667803485270a4c01a432798a600d218ccbbf00690bce607803485df2d1401a42e5948e00d216ec49f00690b2e38d803485931c5401a42b98cea00d2156c6a100690a6e35e8034852f1ae401a426d8d1e0a5a132c68f0e3d08fe347829a845f1ab401a420f8d5600d20e6c6a700690716354803482bb19cc01a411f8d1e1282086c11f021901d60ae807509da13c402a804f0b3e12d20aec07509da13c402f8055009e006400780170042057425a85990b2221d456c889882bb21cc03a84ed09e2015402785a5096901d600c800f002e01d443c815d10da05ac51b887282d7006400780170012009c425415d80ea21e435f805380a6013c1dd82bb06b20ae400c800f04d9047e2cb8bc2821b035470a888881ab006400b800f10ea013c028800110e60efc0b6816b0436043203ac05f071201540278019001e005c03a886d0012212c06a88730b4a047c0848513005e13a475286b70d7212146798034823f006400b800f10da035443985a5012e01540278a2d0d7200d4081c1ab00bd035600c800f002e017c050809f012e015402780510002283c2478599096a27e4275851311321554010811d0b0203844da407580ea21cc2d283bd161a013c0078051002e05b40b58219021901d602f8143023e1f1414e84c9098e0e24050809f012e01540288075141e2fac2cc89f90e3e00bc31b81030fbd01d635b811f0992013c03a889901aa15fc2cf85131d4a121452540d58992047c02f807511320064007801715b2008203ac29d00be028402a80530032003c02880170b222a642ba80350e3e1ddc3ac826b19c2035403a87da81ab10bc06a407588c2117c03a883c823f057408f86b91141057605084c90e42015402986ab006a047e454811b8a06017a084c05500a2371206fc5d3081502960d483de80bf220400c800f002e029408f888100a2014c052805f07620ea420183a70ebe1e3402c80550235029600c800f002e21b400481090032003c00b886d110205741db83b5014a21e406f8c350041037e04b80a1013e000406f8a0e82bb1dd40078019002e21b40ae86bf10f10576440805100a60e641d4411f909610d41d88e3082371f3438286ad184e00d2084c8a51306017a06ec05500a216244fc407585ca0c0a02fc8810142027c04b80530032003c0288017110a0df46ca88a9075610a4004886c806b01d44ad80351516017a06ac7a10fb500d602f80350b46268a067c3b907de049c235835f145501d603a89a9041e28dc02f4075806a268c03a80cf12320fcc00489ab1d02035418c8b3e81ab134c1644075928e01d4067c2e700be00d44d185a30eee0efc08d4075801226ac01a89a3123201d437e86ff04c901d601a89a3001226ac3ca89bf132a24641b6805f028601644c2896d113e2b9c57483bf149a19e449888ff0b9617cc3038405069a2e6c47186c101ea279c1c98adb08a609cc0f481f71d3e201c409882b16ce0b342a283c9078e1e440678a050912272a02fc8c5006a268c02f88ff039a38544ad405f853a042446280351346017c4ad80010012037c4ca405f80be00d44d189951cba17fc2cb877300ea155c3bb83bb11fe10ac4a38931118a037c20d815c80eb00d44d189950b2e267451c822f0a5210b202fc0351346167c70a8ced11fe24c406a899d199a01d4357825d05ba017c1fc865c81ab00d44d1859f19da24c470a88ff118a03c44c2889f0afe147466285cb0856157c4a34075806a268c70a859f19da24c447f87770ee63a2412e807500be0fe4140832d0f7d017e46280f118ba0dac01a8059130a25b444f891900be1bb40f38343090e122c4e88251055e1d243a7805b17ba047c64640758c0639fc2318a6480bf2bf448c403581aa037447f8075118a017c31e8059047e256c01a834d0f422a9447181c5135217ec30783f517361ef417e8b6e847f01d457d88c4838b037410740d581ba0354084c20f135103564a38075118a04244ad80d5089224c206ac075118a251c084895b077a0cf42ab80dd00be0e240e289951caa238c10c83fb0bf6183c235847105ba2e6c19187bd050203541b141c580ea23141cd810981ba23fc1a68109142624c2084c07513e2231206ec075146e231206ac05f0c7a220c71486cf17350316287834f0e7d01d606280751352))) (q (q (ReplayFast.packedGroup 6 0x355a1d5c59f00410d6e14b877486a70bec108434b868a009a17dc34b0af61dcc02c86af05f50d2e1a5897906a623d435f8a37117600044a883bb189e3854611892700422b644be435380b213fc20985010b220d4c4a8800111761ddc1db876d124d0d4e2c884fd19da2ff4493434b80b22c4c17dc66909fa140434a42d983b214fc5dd41659cfe1efc37e8cbe824f0d144d640b187d6049a010c02111fa0d14058410387d6040c18040d784ba19a4359834b0d11004616e832d00360042069c35b06a6017a010c2fb12b20eec01088e101621afc6c4877b132615ec2c880d680d70b746b3402181a60bec4ac8359032e0fdc1d5894500420eec03584668043034c06083f7079a0b640c481a702ca0082214c3bb08e10eae05889bd0dd202c217dc44911860efc35f8a211185035e4cd851d01ad0a6e2f48dec8527136424682fb0a21088e1118292839f0a5c3bc410b89de13ac25e40d781ea393a069c0b1122e1bc406988c304c2381454e89a701ae23f4013829b1682256206bc0b10de21882069c0d311fa02c448b86f104ae1882069c3bf122e09840588e070b4a0eaa035c0b1085e269c3c088e100ea08741f680850216172c03581b113761b743d5406b8216172c47080c1016210bc4d38075015610a449784030f4e3af454688c313262d5c03589e109e61c02035c36b01c202c43c0876912d2226c01e802101a6035c1ca8b1b169a1f343d581cb1336185403585730af616a2085c8e100ea0214060821d07da06ec0e78ebd151a042a228c5e90f65112600489a708770a74013442d83c611aa159c3ad0565101e24c869485071a9453b8283022a319a1eec07507c50f661f784068697122c05a433980ba01f43ff87f682730d0c19c40b18162264c09c8001118628dc47e80011186084412e88c31136260433486b304be02d42d28ec7125d08462d280348273256457d89a5016204e44d38959118608441a583d913fe0254740856507ba29d41b182f287bb23f412b889b130210f21ecc34b12b2226c4c083f9122e308c1dd88fd04ae10f21a5cdd3184508464d280b10272269c46189c712b2264c4cd8741125e374c3148c4f07ba23f41fc829708f2245a09cc95913262bec461821107de0fe4087891704c20d2c611899b0a3a0f6409c42119326256457d88c31136260410882610696308c4cd8dfd0a3a0f64497842d160623f21eccc2307b110b628e80f10abe331408785cb08550d2e4c9895915f6230c0788059113625a44c08dd307760dac47e843d133637f428e811d163614bc4dc815116b2108c13d805b069508464c9895915f6230c078889b1302245c10888fd04ba10b46e9843b087b0bcc08cc6b7023110ee4618993113626044cd8dfd0a3a10ea216c8c3122e084447e899301e2226c4c08c23133637f428e842d125e10ee2af8cc50b960322216cc23133614741eccc4f04de0a5c087866902a5084646183bb0d7e159459d8c4f1336100c53d4139925e106c53c40b1934a02c4004895907b223f40df8211117204e471a891687b300244ac8211117204e448b847906bd04e61fc8287180e2b8c3df80210dfe04e2108c00912b21e5c14089170b320d7c676892f19c22f0c47e41bf87760cf2058c9a5037e269c40688e10162230c07582e7138e226c4c0859906be1dcc35786bf11fa30ec12e86dd0dd629343de85cb07f225646188e9d1b5a068c22982af192609e40568cf4837f245c07dce3506bd02c64d38b0d0b3a2c2c4eb895911fa24bc1088917085a0f0c1ec88e10ee61abc44d898101f6100c207840d1b821c1412b833f0dda0a4405882f081f7095c19f889b13021bb44a78963049e0a444218c5d08a609dc0df80fa885b24bc1b586db159a0d7a108c9a713aa203447083bf11fa0edc4978b0d12b2226c4b48981042226941af842d0db62dda216c2e7084e18242fb8a75167d0846609840f081a055a0c9c6bf10b102d613d836b00b20e5c5bb81c915820aac18880b50f49046613d866900b226e45fe82a9023a046424d884117260aac02d87f2824f0d7409382110261033e00d82d70182064a007c00f019d04b6007812c86bb003c1ae4407801e101a0e7c00f039d0b6600782d8884b003c70c4041801e0102093c00f024d1076007843c8817003c6dc430d801e0c321eec00f12710f460078d28879b003c49e43c7801e1a42149c00f052506f600781bc82d7003c5d94131801e2c62094c00f08f9046e0078482821b003c2674109801e1202081c00f15fd037600784c481ab003c09840a9801e2d7a050c00f1501027e0078a54812f003c5554083801e2ada03ac00f1455017e00780a880ab003c1f884eb09e6022c0c281a916322ec418489bb05a60f741ed80830151014e48f8129119d01460758d1c8033003c29b84d110ba35e440e88f2802f003c00088750032223c0a1848108fa002442580170c1a041c027c5990aa100be2c480108033000443a8599001e0064004884b000221d40a184810906131423e84cf09a211fc2a883d101c2041c2e586010042080451f893f1646053c4378011023a21aa00cc00f0012212c00088750286120424184c508fa133c268847f0af615441e881070b961804010858110d628fc6b38b23127d005e00784c5099e134400b886d000221d42cc83d0802f003c5268095098a13441fc87028023) (ReplayFast.packedGroup 6 0x3221cdc80911d2056c43d843c865f056c0b7832f11d2202411d8915051a0bca197c3bb065e308c48a432f82b603ac5f8816f8c660eac0b78ced120a1ddc0b783bb11d209740ad887b02310c661d58776854f0d4c676416f82de24240ad823111d2091e1a2891a82df2424004815b028613b4489823111d2271c26d816f0c59056e1978905115e0a9c4898a3711d20e9c4848247073612bc48e831902b6025474087bd19062a9446685fb141a1b3c6e084030bc5056e123839b115e0a9c48983a7121212bc18c8a3711d214d43dd815b01b223320adc8af065e241451b88e9074e24241cd891d048e0fd4483860f0bf628340ad801a8a6b22bc1238a3702de23a21d3cafb115d0e6e1978319048e0a9c4578a3700122424482839b15e224541d38cc3120d0e9e215884909e618021cdc3bd120a23a41fd821908e20cd46dd8210865f27c44574319915e0a9c4898a3711d221ec32c890505fb035c10842ef886a1f743ef875b0f3a099419783a2848f22bc123891a854f22bc4eb8905146e23a4153891b161a24246418009123a2024177816f15823a0438182fd074d0bbe4e3891d0f7a29347228609141a3a3c00d42a7915e091e51b834511d1090e0b788e9115e08c45d289088463002421d891c82df1ee436e825d1a2a091c121844f07de241c10888af01d60a9c14b848510f61dcc628857b0d6e1a1c3a7816f0a2a244c1188914854f22bc227887b15921a2c3b98c510e9e15ec17985151229091e68a88cd07f6090e10884ed06be244a0b7cc2d0c65006e3dc879709a60e9c16483190fb2078c153824700360bbc121839b0ada08942248534807f00fc0b745a998d616a4313c52f0c4d196e0bc81730abd19662098ec68caf36244cb42258b721342109c2250426017a32ac52d0211193600484ae87ff0b9c1ff464b844a190625080208c7b1e841f880f919fe02842208443042e289a1c5c52d092604220e2cbff038a0e64138811113710d5e0ea805e85db1494091855c841f22cc45582ed149d08261ab830c817702ec28e81fc817702ec326419b84e20e340cd820e82a31d4c1c5855c817702ec324414f829e08240a8463b88261dea31cc7130e7103ce079848b1032097a31bc4870b8518ce1d580348c63160c2ed80f11642332a0b2c9ad02ca0fec1fc88e7123a03ac3178773181a313c1d589a117e224d2317ce35052d05964d689c70c621ef43df86dd0b96059448e862f133218cc3ba8bab052d18ce45383b1126a03c412b8cc5087a2682317c6310b320d7c6768ce1126905964d6863102ca18bc4cc46319206262c5a0462f935a12bc3de86dd04ba2bec464862f126a313c70282968c5f09744d688a70c5e26640788119095e1efc17985cb198a2682317c9ad02cb271c0b287bc8adf17ec2b7462d88921eea315c68d05261cfa311c6150a16132a2e3c5c71cc1184e03a83e08c23130c241890c8c0f120c3dd46058d7e0eac3bd46038d7e0a5c23c88f882eb05d40bc85c28c031c0c26984d8881310246864447888e125c3ee45ff89861efa2f7c2150452017a2a1c5ef0a8621521bfc2f3132109b61d4837f04d9153624787dc82fb2b0c345402984ba2b541b684f905d60bc46c983a500520b040b080ad081215340be83ca8bfb0fac1ae8469045201d211ec23d008117d60f785488be720fc42d45f1891a20d428945ed8dfa17b22f1c36b159a0842226c3530ee5105e02c836d191e1edc58d844d1bae105c104c0b3041117862418bef0b9b0ef417dc4130eed035e17d80d6887b0bec21e40b585f602d208cc2fb023108d617d8234899b0bec26645c985f6192a185c2fb061505fe17d817e85c70bec171415785f6055a16fc2fb05bd171e17d86e68b870bec4e0406f85f601ba158c2fb0561074617d81d082c30bec0b045c185f6353223dc2fb08f516ee17d871c8b6b0bec74f45a785f6207a2d1c2fb0e0d168617d8c208b3f0bec640459785f635722cac2fb1b51070e17d81c28b1f0bec673458d85f633d22c5c2fb19c5161617d880e84130bec104457985f62f722afc2fb1409156e17d8c6e828f0bec0a3454d85f62a8a2a4c2fb1931130617d84c08a870bec554453385f61fb2297c2fb1045148e17d87f287cb0bec1f2451985f6201a28bc2fb1009145617d855e8a270bec423451185f61fba283c2fb0b69140617d8bf689ff0bec40544fd85f62c7a27dc229015113c67638777077a2482083c197020d10ce2358471086604c2276c8af00022422273c4a104520082271c4cf018e132a216c4830f8504ae27087bf0256075c21644e18986127c216863a89b711243df4011852e00420fec76f03f9071e3c681c687031ad41c0436f8ed20dba116c63d0459136631e861289af18f430844d58c7a18e2268c63d0c6d00863318020899f197c01044cb8cb60082263c665004108961128020845308a401042138426008210ac215004113162fa8020898717cc0104227844e008225ec585004112b62c780208943145c010449f8cb2008224bc62f004112563158020891f18b401044898c0a0082241c60300411206289802088fb1804010421b8436008210fc21f0041116e303802088b3195401044498bfe0082209c5a300410f362c680208443088401043538b2a00820e2c2dd03890bee1a988bb05f613fc27e805906be25e4179897d0afe)) (q (ReplayFast.packedGroup 6 0x222a118c2310a9d0a063cb82808297118c0a5424585ce091217fc2e705fd135626a814a8bdb17b40a5463d8c7a052a282c505029517f62fe814a816302c40a540cf819e052a16cc2d9029507660ec814a8207040c0a540d381a6052a219c43302950d961b2814a85030a040a54427884e052a096c12d02950d761ae814a80ab01540a54287850e052a01dc03b029501fe03f814a83db0b9c0f6453f8a7e052a321c6430295159e2b3814a8c533aac0a546239762052a060c0c1029518766a4814a8c272e5c0a5436185ce0d82300cb3b02950f1e1e3814a8bc7301c0a545e1970e052a098c1310295035606a814a8b8f0b9c5a945c19712052a2c2cad3029515b6571814a810b02140a542d585aa052a168c2d102950bd617a814a86ab0d540a545598dfa052a29cc2e70e05022e045814a85af0b5c0a543fd87fa052a1acc35902950c1e183814a860b0c140a5408f811e052a28dc6ff029509a6173826886070c0c0a543098612052a1f9c3f30295099e133814a87ef0fdc0a543f187e2052a200c2e7080112c602d8c8488170cc413243f98f32398a1ecc42b021d003e4d08009001e255a169c2d30295003e00783d886030c7418f894e81df0c040a54037806e052c00d88b10f3622cc3ca88c9083638443bf8757174a22b423c87cd052e1c140e682710d4900de5f786ff006e22b41ac8ae317de1bfc1fc879b0f2e06342ac84f51722276c04d80a3065208b42364037831a1e54464879b1166006c45880371986230201bc79511921e6c459801b116232f4179401b8816006c14b8c4e803722d40c6840b0c5222b425880d9115a0d3400489c7119222dc45580ef1166006c36e80370ab21bf40a586b7005100de3d38095006e0ff40f28acf0295006e4e388c90f7a1eec1fe801b0ab112c61af840b8c522e142058e3d0295102e20583b1116a00244e38629115a0d340c68c3b0dba1ef41fe87c081b7036c518440b8eee18a445685910b3222fc28d840b116a193468a87bc881723040c6840b04de232425888b28a37230445f8629115a146c23c814a8a3706341fe8e551155138e1a18c4489531bb45ed40a9815211a21abc3730ea906362b688b5001223244e3858702960eac0c687bb0dfa1bfc73784950fba1f6426784e306620d5a0c6c56d116a00241d587730d5e1ddc2e088b306da01644e38871116e172c22d84490b0a22ac45f86c11afe12dc254818d0a8a122c31986bf0cd222b43aa834d09f233e461d879104ea17240ba87f90342067c057805c831b1d3c29c85210a3e063434444a9916a002446485410a3614744608565091e1534254839d078117062c3814b0ada22d400488c907e62cfc04a86fd0b09161e71a86328adb0eac31985870b821f0c3df8bef0dfe15b22e0c5850bc20a042b645878eee0fe40a58ced11620eec4568ce10c65161626184831cdd12ee72a88c08703157c2e88179033d0c4e39f83130e690ade35a870b0a1e14341d38381056e1f443e582790e921d2c3c485c10d2a14bc25d8d0287031ad4385850f0a1a186c30f85850cde236467883808aa701044b785530eb2184a262c7970d9e1ef217cc4c505f101ae2c3806a8b2b1564455446388c6119418244e9803e005400e847e846b250c11a42b98572046a11ac2350f0a171c2ca44d3918200044c844cb9986043a258c78d1c350e7e2c0811d0c360e7a11fca5b047d0ab601388ac82db104c0b6802109621dea085c4ef02160ab425a42f98996120c17c44cb9916116c46d44bb8c3a3b0a251c37308362a521d1c4491aa2123c33f84a309950bbe3d080a10fc109b633882751bc906f60de814a81b70ec421a82ef0fae09b426884d304ca341451483a301b604f2136c435014607841368c9e87d70fac0a544b98f021eac39a87cb0b96188a1cbc6dd0dda031e59f814a807f12ec27484b9018e00fa0a8c61b0b02047413d839702a21c5a191c2110579077e23584711702077c191805e8b8b0fe42b6ce35029514d61fc814a89ff19a424385a289db0d4c3bb44d58f7e0a0445e443d91920f463d38164874f186469f438b946e23ba104c2610d1905be62c85c2801f0824007406b8a5201ac3e3816e865f17140ee84d085cb14a425e854e848f103c1ca42038406194a097c12f01fe05aa121c1c909fd08f63c187850a2505be294858702dd08c61c58554831b0634289416f85ba0b94197867e82b7153c5e385550a5a08f41f0414b8462052c1dd82428297091c474814b1236056c0b78d89122630641e842478296246c123891319b20e6e2cc81ce865f078426a42318462242218bccd906bd091e0a5891b02de377c0ad423182b608c4121c8e9048e052e0ad81430296242427680090462244c48e88e9190627b446687470c1a090c526414b889e056c0a18059065e241462883b119da0c5c1fd840b123a308c2cc8297122a09bc4898669120e14740a54317919a0e6c0b7832f120a0ec42278c51062e1d6c6118d5f052d0c5e466839b065e241467683b1074e1ef43df8e7f062e1c0a1d3c15b02de07d40a182430f76172c611801312290e6e0ad80eb065e241467683b1028624744e3840b04861eec2e58c230b3224546628912865f0cbc466839b07760e9c1e8cd7d12290e9e1fd83bb07a2100c53c815a87370cbc46683fb02b605bc1cd891515b2244c30687471986) (q (ReplayFast.packedGroup 6 0x109410b812b0052077e05082888077099c01d41ad9b7624020b6c34511d504ae3e2800e814b06b405240bd801223ba007c00f042102c6260882c801f02c4147800f082600a471a80bd02560ef41138af102a214d427081df02d904ae3858009025502f6014828f001e38d4209870b001202f4095c777076e0efc1918920817b104c1de822715e214d409584ce81630a3c007802900120e5c7198427018e130c05e8089877a02c2007c0290012022414782ff0f1a043c3c4878b072e38d421385cb1c0a0974385838b07a2003c47d43d18eca1ac438584b30cd21a6c702825504c615f4342848703b6170a1d3c57d0fa50e2e2c98af115de13c41df83238eda23ba17fc0090e16334c17f888715e2225a17fc70b0eca1f3420187cb074e334c00482ff0dbe1bac1cb86ed021e0664191825d0c3e1c2c35886690d1211d41858c090e790c8e1c583bd15e2180447d42ff8e16334c35886691c0a14c4342826304aa1ac43348765161e13fc24d87551b2220ea147c0890052049c66b8029051e169435f800914322572147c029001225741de8a2100522404004895d052e1c2c2d2876d051d0036362800c85bf0d144774127805235c409342d98436036a093c029001217344ae4089824e02241af42bd8d6e138a044c029001202240938503057a275c49042bd961a049a147cced1265049e0448029001225545d385a5052e33b4385876d125502260448a7082030d6429a8470811300a40048b0d071501ae08080da8053049c4cc808900d626b401486af051e232415e8ddf12be0eac3be428f946e0222093cb130051027632a841c8113049c014406b80521abc2b380290d5e1dd404e895f011201ac51b81278d6e240a035c6af0eea02744af87a711920af410085990d6201aa04ec3bd0879022601486af0eea0d1c35b8903077e310c4644029813a26642cc802907120a3c093844f05be0a741a683c10ef234b414b406b935a2324014838905b201ac04489a085b3271c07080eb0f8e0b6406d42df93161dca093c28f12be23243bb83bb1206049c1e8895e851f0a3c04e899905be240c19180d905fe1712191cb0d12bd0b7e04e8b0b1331055e5ec850902ae103c16f428f813a26641a98773051e0d4c3b9832313150fde2ac8016864726b44e3865282ab0fdc06d409d813a05544648029114e28dc31980d712050a3e374898b18760a5a04ec155119202741a285e0813b26b40aa88c915f6257c35d809c82cb09dc206894e813b12bc29b80290eee0efc481834d154a036c2b7809d06450556000895f02aa377c0b2415582aa036c000895f051e26b425789b714bd0a3e000895f051e0a6e1dd8604851f0a3c48141558002257c0aa858307a226b437485e9158a39a412e82611296240c111c3bb04450556000895f01e20594374829a821b07fc49d8154805300a449a843112be17f44cc80011192262c08645fd8052240c6c78934886317f44d68431005224d44818a3711920eb46c48ddf133117f62fe88c907a200a42fe88c9120624d44af80011b1e26621dac3b50ee917f601485e1946e240a2b7c3fd0f7e1ef42ac856e8b5311f406d44318052240c49a83af876a1812014c3af0b5210c446485e1069a00044cc80db12ea1adc09386ed0c1a00a42b5894a8bc300042e2899888630ebc22784311269171606d8629024d0ebe2d480db126a049c4af83fb0e8e0eba2d4c935068a16a44af83b10eee059446484130b3a2bc44cc8e55134116a61a6844f13da10c446443af875e257c15e84318d763b1a1d7c7a715f6059446442ff84ba1adc376813905fe138c34382710e0a199c1c9407b8686095c03d42218442036a188c4830a090c3e098846c86030c0439b830f0622253a1b1c5e100310c363c78ab884df1d243c886370d1105461d78535037a0c34218835508d1036e2fe88cb06c616a447285c501b6239c00488d30c9a308c57d88df1156186c0a888cf04de3b2c087464d86c60c6206dc3630eee0eac2d488e50f2a0d8c3bb85c50bfa232c2d28599184622ac46e800111a6046406d88ce8b8b0d8c1ad45a98f4e16a21b1c36304220d8c2fe896b11960ef446983b71d1e233a1b1c8ab06c60ec4469800111ba19342e285fd119616a43ca86538c5a1b7431ecc3b06bd171645588d30bfa30d446545a98bfa18f4465436386c616a41af88dc8b5317f446586b706c6233c32687c511562354078896b05e6237c53c889118ba14742bf8ad902c616a21b1c8cf0c9a17f446583c10b8a194c47287950f7e39fc1b188db19c20a02329c5fd19b2232a2e2c5fd078217f446585c50cb91936473800911a60ec446786530c99197666c88e48ca71c2c2fe876d11951936473800911a60ec446788ab06be2374179863315b2237a31ec34511c917f658183bf077622ac469843b0012239a111c3590bf9035606a837d0445073e1de85a5039d16ee1408a7c8acf0eac3b9441781e2105a0a8c76502a2237a123c6f5090e17946cd868a8167253c22986b704ee13e40598518824b049412342358b7608d2086c3b70d761dea060c18b0c7a0fc40608567021909f613e827511d5153e00d88b08a83231c00089968a43063446342bb91f622b460c8900847f08fc15d411997fa013412e8118802f007c00b40e78a42039c2a04463891613fa173c1f50025005e00e8015002e) (ReplayFast.packedGroup 6 0x18e1b58059080a1e1c51f8a87137a0e542d586ef038501262f480f5147a11d40ab400380fe092c4518003126500ae1b58059158e000a013c44f0092018c0048029000201fc3ca862d00560914013829d04d21b7426d8449067e095c0a1835309da1dcc1e086af05520a4413882bf0746052403283ff1c4a3652032cabb0139018e1008009005201240158acf004d01260248009069600a2024c0090052009c14e800100fe050c22788a312e20d3461a825d0d6e0d4c27683c10092018c0708cf9055e324c62e805b06be19a4702827904ea1a24375848d0fc617c441983710a4e145c089817b01a1018e0048029004e0d34000807f028615544b9855108fa111c3b0852d0a52036c09e81f319f22cc42294049801200a401386b7090a00240148027000201fc12e857106bd00b624a80288057000403f81430f2a001e00380091c8a00ac36e80090052009c29b825d19420d3461a86b7192618aa015c0070bee06340048029012a006c1fe83f31162036c3f488b2800f001c00b851b0c121eea003c02b000e043c06d85590c5a00b400d87e9116100b60048029198e009a015c3f30032019400b40198c121412003c1d90a7e0fda002c1a1015e067a001c9af080a100c0048029021e1e841a38aa501b6000c6e083f5009239fc1fc84c50032005a001c34700fe034c22e840d081e263c11a8aa50a4614643ff810301b6043c0048001006200640018261081a103c4c78347154a117429185190ffe040c4158a69000a03dc03c802d0a8e1514323851f00560ac2002c519105629a40858597097e0b3a001c40d081e1444409836b068e2a9420180290f4201640008003000e094c08582bf04660b1411b83e91372018c5b385570afa1d5419780050fc202ec3828dfe82170bac17486f30b2d040e2ec85a10c8a00ae371873b0d9200aa069c009005226bc202810f068e2a9406d8001116e00644d784030092092c4b840498f420fd4248400b8092012c4dc887e800b002c00285af0f260f9429985d90405032e1f880da80ff032c71a807e819718cc065807f001200a445f8c3503d901fe03f88bf0197169451b80351d8e23e40d5892a818304842af407f801200a44b08893028610ec156834d0d6e09741a28c35132e1e5403f80db03e603ac6498b3519f23174229805b0636100c319854d0cd230ec13a89910d121bac2c5858f0fc617c41b8817701a102e624780288163096c33682c306f2094411c82a305d50296288855f0fd60b1c1bd8ae4814306ec06d40998bf6036a01dc03b01b502362fc80da810315044ae4069932e267c46388911265019e31088ac80c30f241e582cd02f202c202ac1d3028a0b9409f404588921842021c3c907960b0432d4031918e0d1c45b845508ba070437880091b0a1ecc0dc818308a214cc26085db104221941038093017238d43894019870a0e0c018812908fe0064592884480330d140188383070a0df40cb801910ea0114437814305f900ee0cb82f880673584480403181fe00ec0078055014a00cc1c2838306fa1d843ad87db0b8e018403483df0062166c0214031801e1f7407f84130a9a125424b814100be05a41448031002a12240d9404381fe003c3ee8067008603fc00787dd035e02340188099002a061c6ea814101010266007828900be0784040c5a502d1010e00780ff036616f426b84ef0085019e03383bf02ce2bbc6d2406980c2003c3ad80ff007601543ee803307a606140c5805f0512005404681bb091213bc1978aef077e010e0348269008501863ad800f01fe00ec02a87dd014a00cc1c2837d0ec202640308081024e03041e9818b065e06ec57880a081831d6c1be8385013203fc01d800f00aa049c04080610fba02940198761036206cc1f682250b7a028657783bf06c2032c27580c080ab02841e78054814b003c01d80ff0eb60fd40978a57002a1ef45b780a100ab0f54716403380aa00cc0ac80658ab2031a02ac7610b3500ce1f8808b01fe3ae401d81b107b602941be810300be034c0198385037616fc1ea875b0216049c26b862300aa0cd449088ef1b760a5c2d28064824f049c007410b801200a402f875b0216049e209854d0741042e04580ff037606c42df84d70992049c13284eb0b4a042a053c165068a1154451840f0a22029c59a4127801200a43ad87da8207034c0198383070a01041f8808b01fe00ec0dd81b10b7e0f6c75c809b02060054244862309d60c9400782ef044a164c2b481688207040c00740d387e2022c07f803b037606c42df83db0ec20c1c27980150b0a034c0608126825706b44994127824e040e04d81de81a703fc04583f11d72017c0308043007606c41ed80a506fa0e0c14a8307037616fc27980150d9e03bc19a81030ebe034c49088ef1b7608bc25281cc81a703fc04583f1007606c41ed8307037616fc279801507aa00245b780288183166c26b40a581a6099c077403b884a029401d82190182086c3b08d3312ba092c2cd8954818304ac73e856a814b04ac05281591a6603020acc75b0c8614fc00a40c1814a086409585b10ad5029610c80a505be2572052c217084a079411380a106660b4c05280c102b2089a105ce071201056610d84250416085c02c876101421d6c3ed87dd0e0a0b2c268837715de164c0ac8d430ae9089e004802880770fc4045803a8257))))) (q (q (q (ReplayFast.packedGroup 6 0x1e441378005018203420c6c00b0127024c49940b7912e1964496809381ae18ca02ec7f710c2017404980b70c7105360a6818d11de009c45641a1804e1482020c04100bd06360a681170342009c0c641a1822e009c1a288c6830714dc1a28080829b05340c0c41302fb18bc3b9403b84e21bb401d414d829a060448089c702f9060608b86b704ba050c0c0403b8d6e09743438c3b0cce00ec26384cf0a1602e439c8705045d00ee01d81a1072506061a682af0552304c22e831b05c505f610382170f7d05b60a2818a829b045c0a6807f0cb205b20bdc70504ad05b60bd816c829b104c16c814c82f70d1437488f110ee26f4476814501d223ec05c8257036602ec091c33102f6017a074c36b0a3a05f412a8263024a060c0dc8d850a66170c40d80e9024606020a0c403028105f628e86e906d60164562817d0d62121c33d8755024a1e143c1823d0f66189c41c853d093a355a0d2c14507d60a8415181de82d7032c06d83e309ea022c0b584d6815305541d880a880db16640364041828a184c169818707be0e140d481a7034a25bc02080ee83db05540f683bd08e211ac0bc813085630d641d68466843b061410e414d8b52053426384ab0ee5077e0ad81b308da06ac098402b8012271c0ef802a82bf057c26742ad869a271c6098403080a06bc08787050ff6031a0c5c3830315020e0418468854705942f742a182b606ba14cc3ab19d908be754822e852b05dc236429182b606ca11bc207046d0a3e21984fb04d9070e0e1808f014102a62198203040204c4054428d8402017a136c46908d60d542f74091828a05ec0484187828a061c1364091819606141f14039860a0c0c01c8090826712b40d58132851324cc20182750822051430942758dae2522136c2d307c109a674c838503120f8a04ec09d010a022c03a8613111e0e140c483dc83bf07840ef87be84af02e40dd425384c22b5a0bbc17902ee017a00bc01711ad092e0ac81b2847307340e087c2846f07343e1421f8a5212f405c857280af10ac02b41b7810a06da10ec1b705ea0f7a0e5c5cb0f65064612e8ad6811b023450e414d80d616a42aa4029829e00a419583e0822f05344778057022d062e06582d7019e062c1f34169865e0f8a014c145029e00a2097c70b06dd03de02c811d0c36160407b855d0e0a2ad207bc11d0c3629e409789b880af053447780f700fe015c1af415383c21efa0a6c0f71aca01fa02bc057187603dc03f81e10dba1bb410b87c280af097435880f700fe253444380570e0a1c2c4e381bb035e100c0f18b771242275c0a78169116a24dc02f80eb1c6a02ac61d86dd0dd61ca431687bb0552324c0fa85cb04ea272202bc25d00b219a435880f700fe1a5424c814d0e7a2cd428580570b3235ac25a414d81ee01fc3b6892113ae22d433480590d621a5c61d86eb0dbe1b7413c82bd0e620d3c150814d072e0164334894d110e24dc1b6878d184e1d54631841f0b5a0c2a0a6c0eb01ee01fc4a68887138e18b43dd80c703ea172c49b814d0c9e072c1c041418e0a06ba07bc0f7116a084410f88ef1ade03dc45a821f11de30ec1cb89370b4a3b1c490827b0eda2ddc35287050806271c0d74117868a2572085c25d051903de10f88ef0d6e01644a68887028603c408b86dd0dd21bac4ae8397126e03dc1d586330eee19a41e0825f0216271c0c887bb0a96255a085c153021605020c8c0b9138e06cc0dd839d0e0a101c2bb40f7843e23bc07881170dd2257437686dd0d6e25342c18c591496172433e8839046e087452087270e1603dc0c8421d81e239546628217043908de179849d12ae27cc72a8191938e085c3de4117843e23bc078825d0d6e01644a6888718762a843468c5d04a218cc179874f0916121c2c18957022e1c946628d7b0c7e0c4a06fc57f01e2097435b805901be30ec5508147032211ea11ac145036508b627e896302c604fa113c6ed1bd5087e10d86bf146e0ed460688b512422b644ab421d8b9613da10dc6bf0acd08660dd840b0365065e0cb822c8363065c26c4091832e024206dc1b101b506de0db80da836b06d406d421787fa036a106c21f01b5081e22d80da8407083406d4085810a036a045c08b01b503fe07f80da820b041406d41a5834a036a100c21d01b507ce10b80da83db086406d41e18c1a036a0efc3f501b507661f680da839b0fec06d40f981f2036a07ec0fd01b5023e04780da8387182c06d41c18c1e036a0c5c18b01b506a60d480da830b061406d41a7834e036a0c4c18901b500a63f0802883771f6401441b38fba00a20d7c7db005106b63ef80288357125c01441a1859200a20cdc7190051061e220802882f7110c0144179887200a20bbc437005105a6222802882cf18d40144165859600a20adc42f0051056621a8028829f10fc01441498f3a00a20a2c7a1005102d612e80b4822f158408b41418e9e168a09fcc4d029d04f63b282b6825f0e3c0cd412d8002105a036cd1702b500fe036803e8023164400840d78002035a093ca37025904963b78124824311d42f841138d6e12a2085c76504d9040e29a84d481ef160c14c40e197c201fa067c383019d034e3b782ec8177104c32540af87d60d72007c369001d027629a8e9080ff01fc4aa4095985e17b43034079877e0bea032cbd9004e0d1c4d782f108ba103c05782350b4d) (ReplayFast.packedGroup 6 0xd3402a810f0552304c4c78c17081209c420185190752051c0888a450c2e0e9a02ac3b7026e16ca001c00100fe02ec000807f022e304c0c180b9028a02e405d834d00062a9402a40bb9aee240202ac18b01960d141a6893300aa062444780231b4e029a05cc10f054a09d202ac40304ea0a2402a816b0369015607c80ff111e0d14422400180020c62002c1b718be0282000c00107620012024c7bd1cfe0152002c587000a00044e380490a6a1efc0d981ab093e0c3a02ac6cf0a71012600080050092271c22f87bd0f7e39fc29c86cf037611640be404988be056c4e385ff0502010e73f8386800b001414d8000805b08840aa846c804b1bb412d8ad5079201ec1638042800b00144808001004a0a9c499825d0c7a0a2c1af40058002009422686af000a012407586e900aa094c0164055800200940028049054e0c5c475836b0dd221dc02c844d0d5e0d4c58685370b96175c2f5805511f604744dc82970cd2082c13e868504c604843f187830a4a1d5202ac0b9043e0154267402d9cd21ec4087877f02b60fac01681a505420794195819f015b05c41ef404980022c3418b88ac804b00140128997009214845f9856680931734000402580920094002409386ee019e0e788ac804b0984012834511f2082c2f4805d831e016e17988fa804b1bdc1308001004a22b456283bd0d5e18ea012c6f704c2000461d8024809300140008049132e016c14c893280b7001407a88a31202000402d8119034a043c179899f0a3a15fc28a405b92021adc4518001118e073c334825f016901260008049068a23e447586e90bd205641d8826d07d6016a024c001009223e437485e900ba22b40c78e6911f6043c05c8145052101762f4808900b739a40874049800201241c4800b04ba016435b86e91c0e2b5c2988c5d056a06942eb810f0a5e2b6c64785190616016c59a404984ba00043748e07004b073c0334005804a11343178004807705940d7402580760014000802500ba23aa012c03b000a0004012805d12550096012803b000a0004024893300bb0ec41d5862f0ef5012613086f70186334412383ab052e1dec1d8887f05e60e4405d402580760014024805d01261adc0124093812622b202ec8bf0cb224aa024c5210cb224ca012c3430dee098459a8ad5193a0bc40568025067100ee00282610002088402489010d6e0d0c15483ab0075012602e800504c21bdc02488f918761adc1a18259052e0824258832705260cda024c0050dee09841b580c30002113c068820b05e623ec02488911636043c30a84030469034607886f704c21adc0f3825904a6082412884b104ee14f4116405d800a000402e89010a4233840e7405d84c21bdc06888ad116e22fc35b8191068633846c985d3166a122c0a386e500b9034637b82610002073c03cc66906ee1a1a002c005000208840aa85a906a6133c26381ab0262128414a4005800201e400280c7815224ca002c001000a01e40598155044202a4475887f124600b437486b7021e39a42f28d931876122c17980bb81be24b2059c0a9125501e6002800102aa08842278059005a043c03c8901132e046407882f3133e04742bf8c8f15b604fa03cc0010442055403c80b9079a139c0bb846d036606b41aa82f30292099203cc6e9000208840aa802d021e113c02488f913220eac35b819114f2172c201846d026206ac26740498dd2016407880491cd223ec4b288970ba6179412e86b71b262b6c647839104a2317429e813f022a170a024c0590d8604b2002c001000a07b405488b0800b00040aa822100b20dac02488ad170a231c43888bf0d6e1ba4016810f0f0e2b5c6c98c3b193a172c2e9853d091614ec186855b07560bcc2678005118101260f68000805b05140ef40058c2a034a000c0011aca0012000c117000a02ec03c83cd1c1201fc00085210dd20f3443880b9116226f4024810f016600b203cc079000902ee03c83af09a601fc00088b110e222dc29086e9137a01240744091819602440c3805e81670834320402d8172051412b81230365001600288ef005a009c0c088ac805b0014477814d004e22b420980b300fe13b44eb88eb017624044e384490c5a156428d846f005a057c3e340bb90ee23c40ab40b3800a23bc01388ad0826016443b88f1029a03d40598901138e1964475877306d61abc05d810f13ce031c0fb81e901a219a44d985b510262d9c3aa830d0f22157c2f384b681a3104c01a40c7804e22b432c88eb138e02ec060caf5021d02ee1f98427018e0c4426180b78ab211ba059c6e908a1024e32c88ea800b045c00283450341001608b86b7000a0d140a6809313ae0d3449989c70c5a1b7460981410e6d024e1a6825d07123a3c22a840d081e002c62e82f70a46214c433871309b9008607280d0800b045c03f800500020d14290400580fe00141a2811700b21adc049800b0041024e25680b9026a2e342b9839909321d64334817b0d29008605c80bb095a024c4e3825703660cc4109805f004204cc2538772800b01fc1a28117029a1adc32c80b704ba0d3415480050b9617542f380b3138e29ac31940b384ba31741a6800b0a3a01644b88933028e035c1b58125107602cc313849d071a158a002c25d069a0aa462e800b0a3a03d407984b70a8a11d40c686330cd230ec13e8279072e043c1708a2f02ea)) (q (ReplayFast.packedGroup 6 0x56c0aa820304020102019c15b02aa11b419a87370e0a003a011c72505b631642a484fd053e3172010c0ed0b061adc07980e305b611ec550401980420064001802306be042c6d18932804735944804019800e000c4e385350502040c00c8cc1002a00740118107138e0a0429a8cc10032007c00e8015025219540274023961a000a010c0030042008c57d89970002231c2ee800317e600cc6278901118e24cc08c818f17c900ce4638bf31681008e0118007000614d44e38021000201646bf803f006622fc4b081f5016e1adc36e851b0ab2038448685cb0b72092c0d9892b080605dc1b580ab1b2632242bc4033800e000c29a89c700660134001803304ba001c29a89c7000202dc36e851b0f7e06c42dc81b30806056c08782e11caa030c02482f31259012612e8059129e2b6c35b82731b261a1c56a84870cd60182019c001000e000c29a89c7016e146c2ac80330f7d00fe01f804900bb06fc47c404d82b20f1c125803b0762020a024c5dd037e01744564033806606c201fc535174a271c05b8559014e1efc019c5b9043100c62ee86b317fa013407980b4804b02644864021800e000c0008021004a265c06381ed118e046456c8be4804b0a74003800302aa00044e38031004a02dc054851b0ab21efc04c85ed1cde243430e801d002a2b64084811b00222fb2018c9c7000e000c012802b82aa0a043de8e7f0f7e026405485ed023239ba012c00703da000a010c003000e00940aa8021120100a62c186b10cd21edc16d8c5918ba29042894025938e055402a802186b20eec00b400f828a0a82003ce35000200ac003802100621adc1a186ed04c204ec4518971118e01ec178807706be265c12886e50b06003a010c9c7000e00ac13080591c6a000437683430d6e2b5403d884305e20bac03b8033021e0db416182c70582294c0f38aa100961d3c014802502ea133414281c9104a00843f340338006271c1f78049054100a6376826115421d3c0f382770d6e1b941a1824f06d60bc403b807b10862b540128175080610640d980a50c2a17442db4007805638d40018029006200cc087814502b6001c0d983b10c2a0d141af82f300d100ce71a802b005200c44c186b706861bb414e826100b2231c05882f105d60e9401981e704b212c4160816100fa323c34c40319c6a018a015c001005600fc018813b120100fe0158e35000600c4480803f000e2b2c0874063839e000a01fc00100060ef44568ddf06be23e2018ce35037e000a015ce35004600a41ad80031c6a06fc4568001076223ac11d805a805338d400189c70002073405b8049048a06ec0d7817905e61342013c3bb0005008e57d8002802f11a4238820102ed003e2ee80ed01ce05ba003c14502b6076415081b308d611a40eb80968007045c003800100060d1c5524003822e000c0038001004e008c00d88b1135e00ac3a14003822e001c0018027002e003c51b8d8f1161003e00380290802000c0008017022e009c03f8031077e018c007837d029e0ecc04f811f0d7e169401f402980060004003801700fe045c01380310052043c71a8acb077224ca014c3bf028a018c007837d029e00a41d940638dda35b4499401784c2045c01386ed0712002c06180650101001e08b80630006001c0138a370a9d001e08b8001002e018c4e38003010e001c03f8e550aca134a043c1170002005c001808d0d622f640438b0b00fd021e0fd83890bba03d422b8aa5080a103c1a8800b010e12dc28c858d102e122c1908544802f018c05680a3042e271c00b40a38006018c10b80010172271c1df82190f7e2bbc11280a303c609940d740b9842e156405bc9c70f7902b60318217138e023400bce7f0f7a1efc2ac8099002d023600183bf067900a60b4802880c7045c013800300c6020651b88c680c7045c001800101021ac40118d7700fe01c46c788b1116e018c2cc86e907860d9410781cb0461018e031810e8103000403880010dd22b1412a82630102008c4de810f041e05b42cc8871116e1ba41ba87b31b6636142e185cb019a1554249888a804728dc001c02311de009c01188ad000601ae71a82108007008c47780010006271c02a81fb115a01ac03f89d711d602341f980c0814f146c05b408d80321ef466080b680d7271c02a81fb01ea16941088ec711d6115c2018405035e23b4043832b07e602b202ac2170f7a1dc43df40238046045c035811700aa000412d833f0d6e1bb45fc845d02260af417881f10a1a0c7c0b084f880d703640004055822e000406c8117000601544f8801a80ab1adc10b89c70f7a1efc04c82ad0bd9000e0018023804e045a001c023000224043748195004624043748003115a045c02a826100d60edc71e839a80d721dc478806511d501560018023115a240437489bd11da032c2ce806b0dd205b402a8761070a1544249884480ab01ac02a8091010a072c0504023822e000c1a280010046231c06c834d0d6e0edc2ce825d00d6342c15740239266097446388a30b3a343c6d38c130d6e0d3406c8e8f18ba2f64291840304ea1174035808d10ce05140f28713057a029c065818b0386008c1b14003800602e205dcd77000102e60008901010335dc03f405583e60242001c00303ca2bb408b400380fe000c05d80008007000c08b807f0002016412e83450102228c4b883b70d6e) (ReplayFast.packedGroup 6 0x3240448594805b001429b800d0052000400481171266231c28181ce801f15e462e816300dd00366bb80058032000402e8009022e0014006899701c20a04022400d800a01740008009022e0d1414d88f8800b000400481170b9a000402e8009001e045c00c800d00662d0c11080af02aa00b42308075010a06dc00280a107ae00f4077402d8442005c01640339d1a003a00bc155043a04c2007c0190002002408b800d02aa003c05480c7040e08dc3df87990bd9003e29080190002002408b800d04420554007801700822402007c3590851003600084df0002002408b8019001a0fac00780671266015c3cd828109860252007c521001a003c00bc1190c65003e0008009022e006400782231202029c2618056801f000400481170032088c4248900801b043c0078345021e003c000878d0032148402c825d06da294c0068c3b0d6e364c3438251090e122c3a7866b002e00cc664401786da03b42ea853d09823134416817519560f12006c0190002002408b805906da1e3452980ed053a1b7400b85350f8610b435b85cb098603cc00680390a6a0f1c1408c2e8073000400481170032079410a85ef0452068c098803900e60b4416a8309002a09aa006c05906da00043c68a5300321a94563836715b6128c139800c802f0004004811700c22fcc1d58b00801f003c2f48a3e801f00043c68009022e006429080ed00b20db4529807700d601c42e58cc5001e1a942518ac7062a08cc03080170506098c245820480c31bac36f8060801f14d400783c7020223aa030c36d00021e3400c841b0d4a128c18a806080e30064000800900e2045a03bc0190002002408b80ed03ca08542f78229026201ac29a80770b96130c24181a300e601ec01c80ef0dba029c1268e05037d01ee0008009022e006429a82bf0652128c007826c80ef00040048117003201ac038c071083629e400b863280e314d43e185590a36003c1478d24802f000420d801680d70a6c480404d811e013202ec00100ba016a030c23300c101a63ac852b019d019e1d8828e80bb01741a28019054e019c02e810b0c65019e4998535089224cc032c56d00c733042f6405d8002086c02e80bc80ab2f1c0c5805480bb086c00c805d12021ba400083530c660164589870b0971017629a84491982029c3e1405b8012045a02ac0a10aaa06d404581890251013e05081c3009b37c404e404981fa0414447403f81fa0414437403b804e00a601d80010012045c00c803f11e221dc48088f9115a010472a88fb18460bcc007870b0051010614080550f32029c11c846e807f00040048117037e00040048117077600ec01f8997008239541204041918e045c00c8155077601044998049021e04dc7238a590562074c146404980021c2c000878d0776334c120404180020eec4bf8240804b0704012403f8002002408b83bb0032180408081d5080600fc0cb804105660922020c3bb0032040405f809b06b21afc11f403f8776006430084030a6a00041ac8003049100a607686b10b0600a412a85dd185a118c2a3403b804e00040048117003228dc48088f9039e0bfc0448e42803303ec00c84790dda0d0c35b82970e6e1c1412d83268033161c0008009022e38d400c805d1caa06fc02d40178cd2000438583730f1a1da400b83cb161e1f5428f8173093617cc31240198032009e6b880008033000400481170032009c1d580010012045c14d863312020d0c0008009022e33b40954027875608840e68207046e131c3df84810f2e14e200cc0fb0002002408b8019004e00ec4958603189d00ee0008e35052e0bcc07b8990804f009c00c858301e200fc01d8479149611d4020403b80320004013803f0012045c71a82970075003e1d8800e807f03c42c1826100021bb41c4822708ea002c01f404184c21bb462c813904a20af40a3831d1cf1008e2c18a4b091601641b582a904ee09cc01181ef0a0d00fe62c8687021a0c040a387490b3d009e0008009022e1adc358805d0002002435886b70d5e045c013803b837e313c4754027803203c400080090d6200cc35b86af0286045c37683890f6e002c16d844b004e185401d81bf11f500ee16e8591038900ce2bd8034804f160c02c802700661cac28787cb0fa21e24210842300dd00ce2c18c590e761944387870903fe17d2013c3490e661cb432881ef02fd00660008009022e00640138e3500ce01ac46388bf006a006c179857b1162230428e80010c360d0c13082a904ee0d040fe40278d6e024a00cc0010012045c71a81be802f1e341ab400388e211a410080748003006400080710005003e1dd88ea800f069c1ef4003800e000c00b8041001e006400380030002377c35b86e91306013408781450066080c100846500be00fc01d80b311260122007c0070006003c00bc155002e11ac101813108d1005e0aa81790262005a007c00700060554020814300321e9c00086e9009a013c087816d004e080c100846500be024401f82d3070a0f7c00781a70336052c077870101ba18c413388f8804f001c0b681450006055400c87a70002009c23681b3001e04c41aa816703ba09a415d83df108a23e417a810501b5013e4c18018809b056c115404180820d1400c404984f636ec4a78243137101060208049117e359445640498082000c51b8b0d11f1010605d8018807f))) (q (q (ReplayFast.packedGroup 5 0x2e0018009004e002a00bc3b10012195a008c0030012009c000800509ca1b7c2a1878b0c32318c004800b8046265a003c13702aa013400380a1002e012416b830480070004012800b004e24cc480835f000604bc0874003877600641ac81550005002e0068025001624cc0858001000a24cc008878d0836330c4cf858904fd0046499801902aa043c02680110042080c100813100ea017c16980ef07be06a40364011803224cc14e8143000a000408280fd00920ae40348297002203dc4cf4021803201340aa804f0386036c6bc8df1030a0574098846d08060f5453c8d1f133d002e0058024800f05541018201026201d402f82d3000e0c12005c01902aa260c087800b00a600fc6ba85cb0052080c100813100be01d416983df034e06242a980ee8017001400086e90d6e031412e836b03d635d42e785df00021e040058020805300642cc8054804b00240028001112624ac4cb803b0f021ba412e86b706d607ac0628d750b9e177c010c0050002167c62e852e801b008400680250052231c00280010f02006437487ab137a172c1078b2b1c362302014c00d161a00960048997000a336401d402387620e6a010c01902aa006c010803702a50086586801b8012006407082810049003e4cb8b0d118d003600481cf06be22fa004c0050a6e003401480010012045c35b80230bba03d400d8583149611d42458cc50e4a01440888cb70056043c0108415001d00ae02c81990a02076c0e84021800214dc002801b0b060034014802303ea09742ee80f51bce313408783970041006e0008009022e0064015802d02a2006a016c02b0046001400680010012045c4638e55133e000400c802d021e1e341d885a5033a073a016c12701a900ae01180050a6e003401486b704ba0164000802b021e1e3472a8b83005a31dc0a3857b1076126c5878034805b001429b800d0052097435b802301ea00ac0878c5d000201640cc82e1038e2e0c3c685dd14a60b6c0fc855f008e012c155402b800214dc00481170032008c002800d00520224458803105e612ea011c0010032002408b80a9000a14dc00680290d6e000412e8059005a050c2c180f1149611d4243800f0046002c0cc8a250e4a316462e855e80470004004811700320a040aa829d021e03243cd818b03820264015801d002a13a414b82b90659003e00285830a6e003401486b71496122c243847501e2097402c88a312660dac011833b069e003a016c039000200640048117005a00cc3c6800511620bfc10840398032000429b8009022e00b401983c305020554002800d005232f401c8211006d00e63df8099008500ce1408155021e) (ReplayFast.packedGroup 3 0x9c0038901133e0eec0c9400780020e7c00240038002016c00480190002000c23b89610016001c587800900462582005c15503c215b466082870bc60a0428d801d08e5001e491836b00b225dc0004003803202a4001801b0032055400580630006006c003800d025e0002006c00306be006a005c0030032006c0f0856c800f07841ec40038006009c00b890104ba002c03c800b0032000c0048027132e003400880171202000400283b111461b74003810f0b321e340108581033a267a010c6df0dd60014000813d00021c2c35b80050c9239ec39e400782aa04dc00385c11af1004600180270022005c480825d00f2)) (q (ReplayFast.packedGroup 2 0x240038003000200640028b37132e03842e582e706fd001e003800b004e24ca005c00100b6006429a85bb00c9001e1af810b0002016c5868019001614d46608281001a007c737801509d200740038655005e21aa006c00100b6006428d86090ad9002e000800500b6000c004800b166e003a005c00100b6) (q (ReplayFast.packedGroup 1 0x164445f85cb03ca004c4c84007800600046d1805a800700240028007007624ac00588bf0216000a005c00900020064002805b15e2022426589908007) (ReplayFast.packedGroup 0 0x100b6002400280190006001c1d88027132e1ddc0a880e1037a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2296182 : (runProg 6 (evenMask 217) (s2296182,get4 s2296182 0) p2296182).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2612 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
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
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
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
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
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
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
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
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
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
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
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
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h28 h30 h50 h56 h58 h64 h90 h100 h122 h123 h124 h128 h154
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u154 := posOk (f:=f) (i:=154) ((endpointIff z 25 (by decide)).mpr h154)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u114 := (R u50 Z2541 50)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u154 Z3563 154)
  have u207 := (R u154 Z3564 154)
  have u209 := (R u154 Z3566 154)
  have u215 := (R u154 Z3570 154)
  have u216 := (R u215 Z3620 215)
  have u170 := (R Z3715 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u176 := (R Z3764 u216 216)
  have u178 := (R Z3783 u216 216)
  have u179 := (R Z3792 u216 216)
  have u181 := (R Z3809 u216 216)
  have u184 := (R Z3832 u216 216)
  have u185 := (R Z3841 u216 216)
  have u210 := (R u209 Z3861 209)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u5 := Z3893
  have u69 := Z3894
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3454 u210 210)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3509 u208 208)
  have u150 := (R Z3530 u210 210)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have good : Claims4 f s2296182 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3375,(R u1 Z5 1),(R u1 Z5 1)⟩,Z777,(R Z1548 u90 90),Z2368⟩,⟨⟨Z284,Z3906,Z284,Z284⟩,Z938,(R u101 (R u65 Z1703 65) 101),(R u50 Z2557 50)⟩,⟨⟨Z479,Z3997,Z479,Z479⟩,Z1123,(R u37 (R u7 Z1974 7) 37),(R (R Z2800 u114 114) u120 120)⟩,⟨⟨(R Z623 u5 5),Z4118,(R Z623 u5 5),(R Z623 u5 5)⟩,(R u121 Z1277 121),Z2230,(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3472,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z800,Z1571,Z2394⟩,⟨⟨(R u71 Z328 71),Z3930,(R u71 Z328 71),(R u71 Z328 71)⟩,Z976,Z1817,Z2626⟩,⟨⟨Z506,Z4035,Z506,Z506⟩,(R u71 Z1158 71),(R u57 Z2074 57),(R Z2856 u120 120)⟩,⟨⟨(R (R Z677 u30 30) u142 142),Z4146,(R (R Z677 u30 30) u142 142),(R (R Z677 u30 30) u142 142)⟩,Z1388,(R u100 Z2267 100),(R u121 Z3144 121)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3651,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u65 Z847 65),Z1594,Z2439⟩,⟨⟨(R u71 Z366 71),Z3952,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1025,(R u37 (R Z1888 u5 5) 37),Z2700⟩,⟨⟨Z545,Z4056,Z545,Z545⟩,Z1194,(R (R Z2140 u58 58) u170 170),(R u57 Z2919 57)⟩,⟨(R u7 Z713 7),(R Z1441 u90 90),(R u101 Z2313 101),(R Z3209 u122 122)⟩⟩,⟨⟨⟨Z178,Z3820,Z178,Z178⟩,(R u50 (R u26 Z882 26) 50),Z1637,(R Z2485 u128 128)⟩,⟨⟨Z440,Z3973,Z440,Z440⟩,(R Z1072 u69 69),(R u37 Z1911 37),(R u56 Z2755 56)⟩,⟨⟨Z585,Z4085,Z585,Z585⟩,(R Z1230 u120 120),(R Z2195 u171 171),(R u121 Z2944 121)⟩,⟨(R u71 Z749 71),Z1495,Z2344,(R Z3263 u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3385,(R u1 Z16 1),(R u1 Z16 1)⟩,Z782,Z1556,Z2372⟩,⟨⟨Z289,Z3910,Z289,Z289⟩,Z947,Z1730,(R (R (R u50 Z2565 50) u58 58) u178 178)⟩,⟨⟨(R Z489 u90 90),Z4002,(R Z489 u90 90),(R Z489 u90 90)⟩,Z1128,(R u101 (R u71 Z2000 71) 101),(R u56 Z2808 56)⟩,⟨⟨Z631,Z4128,Z631,Z631⟩,Z1341,(R u124 Z2252 124),(R u57 Z3116 57)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3505,(R u1 Z39 1),(R u1 Z39 1)⟩,Z804,Z1580,Z2408⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3938,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R (R Z992 u28 28) u148 148),(R u100 Z1852 100),(R Z2644 u123 123)⟩,⟨⟨Z519,Z4040,Z519,Z519⟩,(R u71 Z1169 71),(R u121 Z2093 121),(R u56 Z2863 56)⟩,⟨⟨Z682,Z4160,Z682,Z682⟩,(R Z1392 u123 123),(R u37 Z2278 37),Z3166⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3666,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u65 Z856 65),Z1600,(R (R Z2456 u64 64) u176 176)⟩,⟨⟨(R u71 Z370 71),Z3959,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1041,(R u101 Z1892 101),(R u37 Z2716 37)⟩,⟨⟨Z553,Z4063,Z553,Z553⟩,(R u56 Z1198 56),Z2148,(R u57 Z2923 57)⟩,⟨(R u7 Z722 7),(R (R Z1469 u30 30) u157 157),Z2325,Z3231⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3854,(R u100 Z182 100),(R u100 Z182 100)⟩,(R (R Z912 u90 90) u114 114),(R Z1654 u128 128),(R u57 (R u50 Z2490 50) 57)⟩,⟨⟨(R u26 Z450 26),Z3980,(R u26 Z450 26),(R u26 Z450 26)⟩,(R (R Z1097 u30 30) u150 150),(R u101 Z1932 101),(R u56 (R u50 Z2764 50) 56)⟩,⟨⟨Z594,Z4089,Z594,Z594⟩,Z1235,Z2203,(R u57 Z3012 57)⟩,⟨Z761,Z1499,Z2348,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3424,(R u65 Z21 65),(R u65 Z21 65)⟩,Z790,Z1560,Z2376⟩,⟨⟨(R Z295 u69 69),Z3920,(R Z295 u69 69),(R Z295 u69 69)⟩,Z958,(R u100 Z1751 100),Z2607⟩,⟨⟨Z493,Z4007,Z493,Z493⟩,(R u7 Z1137 7),(R Z2033 u36 36),Z2817⟩,⟨⟨(R Z646 u69 69),Z4132,(R Z646 u69 69),(R Z646 u69 69)⟩,(R (R Z1362 u28 28) u155 155),(R u124 (R u100 Z2257 100) 124),(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3613,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u1 Z817 1),Z1584,Z2420⟩,⟨⟨(R u7 Z338 7),Z3943,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1001,(R u100 Z1863 100),(R u56 (R u50 Z2648 50) 56)⟩,⟨⟨Z525,Z4045,Z525,Z525⟩,(R u71 Z1175 71),(R u121 Z2106 121),(R u56 Z2875 56)⟩,⟨Z699,(R u124 Z1427 124),(R u37 Z2291 37),(R (R (R Z3183 u30 30) u58 58) u190 190)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3691,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u50 Z868 50),Z1614,(R (R Z2460 u64 64) u176 176)⟩,⟨⟨(R Z410 u137 137),Z3964,(R Z410 u137 137),(R Z410 u137 137)⟩,Z1050,(R u101 Z1899 101),(R u101 Z2732 101)⟩,⟨⟨(R (R Z570 u28 28) u140 140),Z4068,(R (R Z570 u28 28) u140 140),(R (R Z570 u28 28) u140 140)⟩,(R u56 Z1202 56),(R Z2167 u122 122),(R u57 Z2927 57)⟩,⟨(R u71 Z733 71),Z1475,Z2333,(R (R Z3235 u64 64) u191 191)⟩⟩,⟨⟨⟨Z188,Z3895,Z188,Z188⟩,Z917,(R Z1658 u128 128),(R u57 Z2503 57)⟩,⟨⟨(R u26 Z456 26),Z3985,(R u26 Z456 26),(R u26 Z456 26)⟩,(R (R Z1102 u30 30) u150 150),(R u101 Z1937 101),(R u56 Z2768 56)⟩,⟨⟨Z599,Z4099,Z599,Z599⟩,(R u57 (R u26 Z1245 26) 57),(R Z2217 u123 123),(R u124 Z3098 124)⟩,⟨Z768,Z1534,Z2356,Z3327⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3445,(R u65 Z26 65),(R u65 Z26 65)⟩,Z796,Z1565,Z2385⟩,⟨⟨(R u71 Z320 71),Z3924,(R u71 Z320 71),(R u71 Z320 71)⟩,Z968,Z1765,(R Z2617 u179 179)⟩,⟨⟨Z499,Z4012,Z499,Z499⟩,(R u7 Z1145 7),(R Z2061 u120 120),Z2847⟩,⟨⟨Z654,Z4139,Z654,Z654⟩,(R (R Z1366 u28 28) u155 155),(R u124 (R u100 Z2263 100) 124),(R u121 Z3137 121)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3642,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z833 u145 145),Z1589,Z2432⟩,⟨⟨(R u7 Z342 7),Z3947,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1020,(R u100 Z1868 100),(R u124 (R u100 Z2681 100) 124)⟩,⟨⟨Z538,Z4051,Z538,Z538⟩,Z1187,Z2119,(R (R u56 Z2882 56) u184 184)⟩,⟨Z703,Z1437,(R u101 Z2304 101),Z3204⟩⟩,⟨⟨⟨Z155,Z3752,Z155,Z155⟩,Z876,(R (R (R Z1630 u30 30) u64 64) u160 160),Z2465⟩,⟨⟨(R u65 Z424 65),Z3969,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1058,(R u37 Z1906 37),(R u101 Z2745 101)⟩,⟨⟨Z578,Z4072,Z578,Z578⟩,Z1219,Z2185,(R u121 Z2940 121)⟩,⟨(R u71 Z742 71),Z1489,Z2340,(R (R Z3258 u123 123) u128 128)⟩⟩,⟨⟨⟨Z266,Z3900,Z266,Z266⟩,Z924,(R u37 (R u1 Z1677 1) 37),(R Z2537 u114 114)⟩,⟨⟨Z467,Z3990,Z467,Z467⟩,Z1109,Z1957,(R u50 Z2772 50)⟩,⟨⟨Z609,Z4114,Z609,Z609⟩,(R u57 Z1253 57),(R Z2222 u123 123),(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩,⟨Z773,Z1541,Z2362,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3380,(R u1 Z6 1),(R u1 Z6 1)⟩,Z778,Z1553,Z2369⟩,⟨⟨Z285,Z3907,Z285,Z285⟩,Z940,(R u101 (R u65 Z1704 65) 101),(R u50 Z2560 50)⟩,⟨⟨Z481,Z3998,Z481,Z481⟩,Z1124,(R u101 (R u71 Z1988 71) 101),(R (R Z2802 u114 114) u120 120)⟩,⟨⟨(R Z625 u5 5),Z4119,(R Z625 u5 5),(R Z625 u5 5)⟩,(R u121 Z1279 121),Z2236,(R u57 Z3110 57)⟩⟩,⟨⟨⟨Z35,Z3498,Z35,Z35⟩,Z801,Z1572,Z2401⟩,⟨⟨(R u71 Z330 71),Z3935,(R u71 Z330 71),(R u71 Z330 71)⟩,Z977,(R u100 Z1845 100),Z2633⟩,⟨⟨Z509,Z4036,Z509,Z509⟩,(R u71 Z1163 71),(R u57 Z2076 57),(R Z2857 u120 120)⟩,⟨⟨(R (R Z678 u30 30) u142 142),Z4148,(R (R Z678 u30 30) u142 142),(R (R Z678 u30 30) u142 142)⟩,(R Z1389 u123 123),(R u124 Z2268 124),(R u121 Z3149 121)⟩⟩,⟨⟨⟨Z87,Z3661,Z87,Z87⟩,(R u65 Z849 65),Z1595,Z2442⟩,⟨⟨(R u71 Z367 71),Z3953,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1028,(R u101 Z1889 101),(R u37 Z2703 37)⟩,⟨⟨Z546,Z4057,Z546,Z546⟩,(R u56 Z1195 56),(R (R Z2141 u58 58) u170 170),(R u57 Z2920 57)⟩,⟨(R u7 Z716 7),Z1447,(R u101 Z2316 101),(R (R Z3210 u122 122) u128 128)⟩⟩,⟨⟨⟨Z179,Z3823,Z179,Z179⟩,(R u50 (R u26 Z884 26) 50),Z1644,(R Z2486 u128 128)⟩,⟨⟨Z444,Z3975,Z444,Z444⟩,(R Z1073 u69 69),(R u37 Z1912 37),(R u56 Z2757 56)⟩,⟨⟨Z586,Z4086,Z586,Z586⟩,(R Z1231 u120 120),(R Z2196 u171 171),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨(R u71 Z751 71),Z1496,Z2345,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3386,(R u1 Z17 1),(R u1 Z17 1)⟩,Z785,Z1557,Z2373⟩,⟨⟨Z290,Z3912,Z290,Z290⟩,Z948,(R u50 Z1732 50),(R (R (R u50 Z2566 50) u58 58) u178 178)⟩,⟨⟨(R Z490 u90 90),Z4003,(R Z490 u90 90),(R Z490 u90 90)⟩,Z1129,Z2011,(R u56 Z2811 56)⟩,⟨⟨Z635,Z4129,Z635,Z635⟩,Z1353,Z2253,(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3519,(R u1 Z41 1),(R u1 Z41 1)⟩,Z805,Z1581,Z2411⟩,⟨⟨Z334,Z3939,Z334,Z334⟩,(R (R Z994 u28 28) u148 148),(R u100 Z1856 100),(R Z2645 u123 123)⟩,⟨⟨Z520,Z4041,Z520,Z520⟩,(R u71 Z1171 71),(R u121 Z2096 121),(R u56 Z2865 56)⟩,⟨⟨Z690,Z4161,Z690,Z690⟩,(R Z1393 u123 123),(R u37 Z2285 37),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3668,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z859,Z1604,(R Z2457 u176 176)⟩,⟨⟨Z386,Z3960,Z386,Z386⟩,(R Z1044 u5 5),(R u101 Z1895 101),(R u37 Z2719 37)⟩,⟨⟨Z564,Z4064,Z564,Z564⟩,Z1199,Z2152,(R u57 Z2924 57)⟩,⟨(R u7 Z723 7),(R (R Z1470 u30 30) u157 157),Z2329,(R (R Z3232 u64 64) u191 191)⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3866,(R u100 Z183 100),(R u100 Z183 100)⟩,(R (R Z914 u90 90) u114 114),(R Z1655 u128 128),(R u57 (R u50 Z2493 50) 57)⟩,⟨⟨(R u26 Z452 26),Z3982,(R u26 Z452 26),(R u26 Z452 26)⟩,(R (R Z1098 u30 30) u150 150),(R u101 Z1933 101),(R u56 (R u50 Z2765 50) 56)⟩,⟨⟨Z596,Z4090,Z596,Z596⟩,(R u57 (R u26 Z1239 26) 57),Z2205,(R u57 Z3013 57)⟩,⟨Z762,Z1528,Z2349,Z3322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3425,(R u65 Z22 65),(R u65 Z22 65)⟩,Z791,Z1562,Z2377⟩,⟨⟨(R u7 Z305 7),Z3921,(R u7 Z305 7),(R u7 Z305 7)⟩,Z961,(R u100 Z1753 100),Z2612⟩,⟨⟨Z494,Z4008,Z494,Z494⟩,(R u7 Z1139 7),(R u100 Z2048 100),Z2832⟩,⟨⟨(R Z647 u69 69),Z4133,(R Z647 u69 69),(R Z647 u69 69)⟩,(R (R Z1363 u28 28) u155 155),(R u124 Z2259 124),Z3129⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3632,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u1 Z823 1),Z1585,Z2424⟩,⟨⟨(R u7 Z339 7),Z3944,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1003,(R u100 Z1865 100),(R u50 Z2651 50)⟩,⟨⟨Z526,Z4048,Z526,Z526⟩,Z1177,(R u121 Z2109 121),(R u56 Z2878 56)⟩,⟨Z700,Z1428,(R u37 Z2294 37),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3696,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u26 Z869 26),(R (R (R Z1627 u28 28) u30 30) u160 160),(R (R Z2461 u64 64) u176 176)⟩,⟨⟨(R u65 Z415 65),Z3965,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1051,(R u101 Z1901 101),(R u101 Z2736 101)⟩,⟨⟨(R (R Z571 u28 28) u140 140),Z4069,(R (R Z571 u28 28) u140 140),(R (R Z571 u28 28) u140 140)⟩,Z1209,(R Z2168 u122 122),(R u57 Z2928 57)⟩,⟨(R u71 Z736 71),Z1479,Z2335,(R (R Z3236 u64 64) u191 191)⟩⟩,⟨⟨⟨Z247,Z3896,Z247,Z247⟩,Z919,Z1659,(R u121 Z2525 121)⟩,⟨⟨Z458,Z3986,Z458,Z458⟩,Z1103,(R u101 Z1939 101),(R u56 Z2769 56)⟩,⟨⟨Z602,Z4100,Z602,Z602⟩,(R u57 Z1248 57),(R Z2219 u123 123),(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128)⟩,⟨Z770,Z1535,Z2358,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3446,(R u65 Z31 65),(R u65 Z31 65)⟩,Z797,Z1566,Z2388⟩,⟨⟨(R u71 Z321 71),Z3925,(R u71 Z321 71),(R u71 Z321 71)⟩,Z969,(R Z1787 u36 36),(R Z2618 u179 179)⟩,⟨⟨Z500,Z4015,Z500,Z500⟩,(R u7 Z1146 7),Z2064,Z2850⟩,⟨⟨Z667,Z4140,Z667,Z667⟩,Z1372,(R u100 Z2264 100),(R u121 Z3138 121)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3644,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u65 Z840 65),Z1590,Z2434⟩,⟨⟨(R u7 Z343 7),Z3949,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1021,(R u100 Z1869 100),(R u124 Z2682 124)⟩,⟨⟨Z540,Z4052,Z540,Z540⟩,(R u56 Z1189 56),Z2122,(R (R (R u56 Z2883 56) u64 64) u184 184)⟩,⟨Z704,(R u124 Z1438 124),(R u101 Z2307 101),(R (R Z3205 u122 122) u128 128)⟩⟩,⟨⟨⟨Z158,Z3754,Z158,Z158⟩,(R u50 Z877 50),(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z2482 u128 128)⟩,⟨⟨(R u65 Z427 65),Z3970,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1060,(R u37 Z1907 37),Z2748⟩,⟨⟨Z580,Z4074,Z580,Z580⟩,Z1220,(R Z2191 u171 171),(R u121 Z2941 121)⟩,⟨(R u71 Z745 71),Z1490,Z2341,(R (R Z3259 u123 123) u128 128)⟩⟩,⟨⟨⟨Z267,Z3901,Z267,Z267⟩,Z926,(R u37 (R u1 Z1678 1) 37),(R u50 Z2544 50)⟩,⟨⟨Z470,Z3991,Z470,Z470⟩,Z1112,(R u37 (R u7 Z1962 7) 37),Z2773⟩,⟨⟨Z612,Z4115,Z612,Z612⟩,(R u57 Z1254 57),Z2223,(R (R u124 (R Z3103 u123 123) 124) u128 128)⟩,⟨Z774,Z1542,Z2365,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3382,(R u1 Z10 1),(R u1 Z10 1)⟩,Z779,Z1554,Z2370⟩,⟨⟨Z287,Z3908,Z287,Z287⟩,Z943,Z1712,(R (R (R u50 Z2562 50) u58 58) u178 178)⟩,⟨⟨Z484,Z4000,Z484,Z484⟩,Z1126,(R u101 (R u71 Z1997 71) 101),Z2806⟩,⟨⟨Z628,Z4122,Z628,Z628⟩,(R u121 Z1280 121),Z2250,(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3500,(R u1 Z36 1),(R u1 Z36 1)⟩,Z802,Z1577,Z2404⟩,⟨⟨(R u71 Z331 71),Z3936,(R u71 Z331 71),(R u71 Z331 71)⟩,Z980,(R u100 Z1847 100),(R Z2641 u123 123)⟩,⟨⟨Z512,Z4037,Z512,Z512⟩,(R u71 Z1165 71),(R u57 Z2080 57),(R u56 Z2860 56)⟩,⟨⟨Z679,Z4151,Z679,Z679⟩,(R Z1390 u123 123),(R u124 (R u100 Z2269 100) 124),(R u121 Z3150 121)⟩⟩,⟨⟨⟨Z88,Z3663,Z88,Z88⟩,(R u65 Z853 65),Z1597,Z2450⟩,⟨⟨(R u71 Z368 71),Z3955,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1030,(R u101 Z1890 101),(R u37 Z2710 37)⟩,⟨⟨Z547,Z4058,Z547,Z547⟩,Z1196,(R (R Z2142 u58 58) u170 170),(R u57 Z2921 57)⟩,⟨(R u7 Z719 7),Z1461,(R u101 Z2317 101),Z3211⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3824,(R u100 Z180 100),(R u100 Z180 100)⟩,Z891,Z1649,(R Z2487 u128 128)⟩,⟨⟨(R u26 Z446 26),Z3978,(R u26 Z446 26),(R u26 Z446 26)⟩,(R Z1075 u69 69),(R u37 Z1913 37),(R u50 Z2760 50)⟩,⟨⟨Z588,Z4087,Z588,Z588⟩,(R Z1233 u120 120),Z2197,(R u57 Z3010 57)⟩,⟨Z758,Z1497,Z2346,Z3318⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3388,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z787,Z1558,Z2374⟩,⟨⟨Z291,Z3913,Z291,Z291⟩,Z952,(R Z1734 u36 36),(R (R (R u50 Z2567 50) u58 58) u178 178)⟩,⟨⟨(R Z491 u90 90),Z4004,(R Z491 u90 90),(R Z491 u90 90)⟩,(R u7 Z1132 7),(R u56 Z2025 56),(R u56 Z2813 56)⟩,⟨⟨Z637,Z4130,Z637,Z637⟩,Z1358,(R u124 Z2255 124),(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3524,(R u1 Z42 1),(R u1 Z42 1)⟩,Z806,Z1582,Z2414⟩,⟨⟨(R u7 Z335 7),Z3940,(R u7 Z335 7),(R u7 Z335 7)⟩,(R (R Z995 u28 28) u148 148),(R u100 Z1860 100),(R Z2646 u123 123)⟩,⟨⟨Z522,Z4042,Z522,Z522⟩,(R u71 Z1172 71),(R u121 Z2100 121),(R u56 Z2866 56)⟩,⟨⟨Z694,Z4167,Z694,Z694⟩,Z1425,(R u37 Z2287 37),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3670,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z864,Z1605,(R (R Z2458 u64 64) u176 176)⟩,⟨⟨Z387,Z3961,Z387,Z387⟩,(R Z1046 u5 5),(R u101 Z1896 101),(R Z2722 u181 181)⟩,⟨⟨(R (R Z567 u28 28) u140 140),Z4065,(R (R Z567 u28 28) u140 140),(R (R Z567 u28 28) u140 140)⟩,(R u56 Z1200 56),(R Z2164 u122 122),(R u57 Z2925 57)⟩,⟨(R u7 Z725 7),(R (R Z1472 u30 30) u157 157),Z2330,(R (R Z3233 u64 64) u191 191)⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3868,(R u100 Z185 100),(R u100 Z185 100)⟩,(R (R Z915 u90 90) u114 114),(R Z1656 u128 128),(R u57 (R u50 Z2497 50) 57)⟩,⟨⟨Z453,Z3983,Z453,Z453⟩,(R (R Z1100 u30 30) u150 150),(R u101 Z1934 101),(R u56 (R u50 Z2766 50) 56)⟩,⟨⟨Z597,Z4093,Z597,Z597⟩,(R u57 (R u26 Z1242 26) 57),Z2207,(R u57 Z3014 57)⟩,⟨Z764,Z1529,Z2353,Z3324⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3427,(R u65 Z23 65),(R u65 Z23 65)⟩,Z794,Z1563,Z2382⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3922,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z964,Z1756,(R Z2615 u179 179)⟩,⟨⟨Z496,Z4009,Z496,Z496⟩,(R u7 Z1141 7),(R u100 Z2050 100),Z2843⟩,⟨⟨(R Z651 u69 69),Z4135,(R Z651 u69 69),(R Z651 u69 69)⟩,(R (R Z1364 u28 28) u155 155),(R u100 Z2260 100),(R u121 Z3132 121)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3635,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u1 Z827 1),Z1586,Z2427⟩,⟨⟨(R u7 Z340 7),Z3945,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1005,(R u100 Z1866 100),(R u56 Z2654 56)⟩,⟨⟨Z529,Z4049,Z529,Z529⟩,Z1182,Z2112,(R (R (R u56 Z2880 56) u64 64) u184 184)⟩,⟨Z701,(R u124 Z1429 124),(R u37 Z2296 37),Z3192⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3742,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u50 (R u26 Z873 26) 50),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2462⟩,⟨⟨(R u65 Z418 65),Z3966,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1053,(R u101 (R Z1904 u69 69) 101),(R u101 Z2738 101)⟩,⟨⟨(R (R Z572 u28 28) u140 140),Z4070,(R (R Z572 u28 28) u140 140),(R (R Z572 u28 28) u140 140)⟩,Z1210,(R Z2169 u122 122),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨(R u71 Z739 71),Z1485,Z2336,(R Z3237 u191 191)⟩⟩,⟨⟨⟨Z261,Z3898,Z261,Z261⟩,Z921,(R u37 (R u1 Z1666 1) 37),(R u121 Z2529 121)⟩,⟨⟨(R u26 Z459 26),Z3988,(R u26 Z459 26),(R u26 Z459 26)⟩,Z1105,(R u101 Z1940 101),(R u50 Z2770 50)⟩,⟨⟨Z605,Z4101,Z605,Z605⟩,(R u57 Z1250 57),(R Z2220 u123 123),(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128)⟩,⟨Z771,Z1536,Z2359,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3449,(R u65 Z32 65),(R u65 Z32 65)⟩,Z798,Z1568,Z2389⟩,⟨⟨(R u71 Z322 71),Z3926,(R u71 Z322 71),(R u71 Z322 71)⟩,Z970,(R Z1788 u36 36),(R Z2619 u179 179)⟩,⟨⟨Z503,Z4016,Z503,Z503⟩,(R u7 Z1148 7),(R u57 Z2067 57),(R Z2853 u120 120)⟩,⟨⟨(R (R Z673 u30 30) u142 142),Z4142,(R (R Z673 u30 30) u142 142),(R (R Z673 u30 30) u142 142)⟩,Z1373,(R u124 Z2265 124),(R u121 Z3142 121)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3645,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u65 Z843 65),Z1591,Z2435⟩,⟨⟨(R u71 Z362 71),Z3950,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1022,(R u100 Z1870 100),(R u100 Z2683 100)⟩,⟨⟨Z541,Z4054,Z541,Z541⟩,(R u56 Z1191 56),Z2128,(R (R (R u56 Z2884 56) u64 64) u184 184)⟩,⟨Z705,(R u124 Z1439 124),(R u101 Z2310 101),(R (R Z3206 u122 122) u128 128)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3756,(R Z163 u36 36),(R Z163 u36 36)⟩,(R u50 (R u26 Z879 26) 50),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2483⟩,⟨⟨(R u65 Z431 65),Z3971,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1067,(R u37 Z1908 37),Z2753⟩,⟨⟨Z583,Z4077,Z583,Z583⟩,Z1222,(R Z2193 u171 171),(R u121 Z2942 121)⟩,⟨(R u71 Z746 71),Z1493,Z2342,(R (R Z3260 u123 123) u128 128)⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3902,(R Z269 u5 5),(R Z269 u5 5)⟩,Z932,(R u101 (R u65 Z1692 65) 101),(R u50 Z2547 50)⟩,⟨⟨Z473,Z3992,Z473,Z473⟩,Z1115,(R u37 (R u7 Z1971 7) 37),Z2788⟩,⟨⟨Z615,Z4116,Z615,Z615⟩,(R u121 Z1274 121),Z2224,(R (R u124 (R Z3104 u122 122) 124) u128 128)⟩,⟨Z775,Z1546,Z2366,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3384,(R u1 Z15 1),(R u1 Z15 1)⟩,Z780,Z1555,Z2371⟩,⟨⟨Z288,Z3909,Z288,Z288⟩,Z945,(R u50 Z1729 50),(R (R (R u50 Z2563 50) u58 58) u178 178)⟩,⟨⟨(R Z487 u90 90),Z4001,(R Z487 u90 90),(R Z487 u90 90)⟩,Z1127,(R u101 (R u71 Z1999 71) 101),(R u56 Z2807 56)⟩,⟨⟨Z629,Z4123,Z629,Z629⟩,(R Z1282 u90 90),(R u100 Z2251 100),(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3501,(R u1 Z38 1),(R u1 Z38 1)⟩,Z803,Z1579,Z2406⟩,⟨⟨(R u71 Z332 71),Z3937,(R u71 Z332 71),(R u71 Z332 71)⟩,(R (R Z991 u28 28) u148 148),(R u100 Z1850 100),(R Z2642 u123 123)⟩,⟨⟨Z515,Z4039,Z515,Z515⟩,(R u71 Z1167 71),(R u57 Z2083 57),(R u56 Z2862 56)⟩,⟨⟨Z680,Z4152,Z680,Z680⟩,(R Z1391 u123 123),Z2276,Z3158⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3665,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u65 Z854 65),Z1598,Z2453⟩,⟨⟨(R u71 Z369 71),Z3958,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1032,(R u101 Z1891 101),(R u37 Z2712 37)⟩,⟨⟨Z551,Z4060,Z551,Z551⟩,(R u56 Z1197 56),(R (R Z2143 u58 58) u170 170),(R u57 Z2922 57)⟩,⟨(R u7 Z720 7),(R (R Z1468 u30 30) u157 157),(R u101 Z2320 101),Z3226⟩⟩,⟨⟨⟨Z181,Z3825,Z181,Z181⟩,Z902,Z1653,Z2488⟩,⟨⟨Z447,Z3979,Z447,Z447⟩,Z1076,(R u37 Z1914 37),Z2762⟩,⟨⟨Z593,Z4088,Z593,Z593⟩,(R Z1234 u120 120),Z2198,(R u57 Z3011 57)⟩,⟨Z759,Z1498,Z2347,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3390,(R u65 Z19 65),(R u65 Z19 65)⟩,Z788,Z1559,Z2375⟩,⟨⟨Z293,Z3914,Z293,Z293⟩,Z956,(R u100 Z1749 100),Z2594⟩,⟨⟨(R Z492 u90 90),Z4006,(R Z492 u90 90),(R Z492 u90 90)⟩,(R u7 Z1135 7),(R u56 Z2031 56),(R u56 Z2815 56)⟩,⟨⟨Z644,Z4131,Z644,Z644⟩,Z1359,Z2256,(R u57 Z3123 57)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3610,(R u1 Z45 1),(R u1 Z45 1)⟩,Z809,Z1583,Z2418⟩,⟨⟨(R u7 Z336 7),Z3941,(R u7 Z336 7),(R u7 Z336 7)⟩,(R (R Z996 u28 28) u148 148),(R u100 Z1861 100),Z2647⟩,⟨⟨Z523,Z4043,Z523,Z523⟩,(R u71 Z1174 71),(R u121 Z2102 121),(R u56 Z2869 56)⟩,⟨Z698,Z1426,(R u37 Z2290 37),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3689,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z865,Z1606,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨(R u1 Z398 1),Z3963,(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1049 u5 5),(R u101 Z1898 101),(R u101 Z2729 101)⟩,⟨⟨(R (R Z569 u28 28) u140 140),Z4066,(R (R Z569 u28 28) u140 140),(R (R Z569 u28 28) u140 140)⟩,(R u56 Z1201 56),(R Z2166 u122 122),(R u57 Z2926 57)⟩,⟨(R Z728 u143 143),Z1474,Z2332,(R (R Z3234 u64 64) u191 191)⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3870,(R u100 Z187 100),(R u100 Z187 100)⟩,(R (R Z916 u90 90) u114 114),(R Z1657 u128 128),(R u57 Z2499 57)⟩,⟨⟨(R u26 Z454 26),Z3984,(R u26 Z454 26),(R u26 Z454 26)⟩,(R (R Z1101 u30 30) u150 150),(R u101 Z1936 101),(R u56 Z2767 56)⟩,⟨⟨Z598,Z4094,Z598,Z598⟩,(R u57 (R u26 Z1244 26) 57),Z2214,(R u57 Z3015 57)⟩,⟨Z765,Z1530,Z2354,Z3325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3443,(R u65 Z25 65),(R u65 Z25 65)⟩,Z795,Z1564,Z2383⟩,⟨⟨(R u71 Z319 71),Z3923,(R u71 Z319 71),(R u71 Z319 71)⟩,Z966,(R Z1763 u114 114),(R Z2616 u179 179)⟩,⟨⟨Z497,Z4010,Z497,Z497⟩,(R u7 Z1143 7),(R u100 Z2055 100),Z2845⟩,⟨⟨Z652,Z4138,Z652,Z652⟩,(R (R Z1365 u28 28) u155 155),(R u124 Z2261 124),(R u121 Z3136 121)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3639,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u1 Z830 1),Z1588,Z2430⟩,⟨⟨(R u7 Z341 7),Z3946,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1011,(R u100 Z1867 100),(R u56 (R u50 Z2660 50) 56)⟩,⟨⟨Z535,Z4050,Z535,Z535⟩,Z1184,Z2117,(R (R (R u56 Z2881 56) u64 64) u184 184)⟩,⟨Z702,(R u124 Z1430 124),(R Z2299 u173 173),Z3193⟩⟩,⟨⟨⟨Z141,Z3746,Z141,Z141⟩,(R u26 Z875 26),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2463⟩,⟨⟨(R u65 Z422 65),Z3967,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1054,Z1905,(R u101 Z2742 101)⟩,⟨⟨Z573,Z4071,Z573,Z573⟩,Z1213,Z2170,(R u121 Z2939 121)⟩,⟨(R u71 Z740 71),Z1487,Z2339,Z3251⟩⟩,⟨⟨⟨Z264,Z3899,Z264,Z264⟩,Z922,(R u37 (R u1 Z1672 1) 37),(R u121 Z2532 121)⟩,⟨⟨(R u26 Z460 26),Z3989,(R u26 Z460 26),(R u26 Z460 26)⟩,Z1107,(R u101 Z1941 101),(R u50 Z2771 50)⟩,⟨⟨Z606,Z4102,Z606,Z606⟩,(R u57 Z1251 57),(R Z2221 u123 123),(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128)⟩,⟨Z772,Z1540,Z2361,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3469,(R u65 Z33 65),(R u65 Z33 65)⟩,Z799,Z1569,Z2392⟩,⟨⟨(R u71 Z327 71),Z3929,(R u71 Z327 71),(R u71 Z327 71)⟩,Z973,(R u100 Z1799 100),(R Z2620 u179 179)⟩,⟨⟨Z505,Z4034,Z505,Z505⟩,(R u7 Z1149 7),(R u57 Z2070 57),(R Z2855 u120 120)⟩,⟨⟨(R (R Z675 u30 30) u142 142),Z4145,(R (R Z675 u30 30) u142 142),(R (R Z675 u30 30) u142 142)⟩,Z1375,(R u124 (R u100 Z2266 100) 124),(R u121 Z3143 121)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3647,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u65 Z845 65),Z1592,Z2437⟩,⟨⟨(R u71 Z365 71),Z3951,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1023,(R u37 Z1876 37),(R u124 (R u100 Z2693 100) 124)⟩,⟨⟨Z544,Z4055,Z544,Z544⟩,Z1193,(R (R Z2138 u58 58) u170 170),(R (R (R u56 Z2885 56) u64 64) u184 184)⟩,⟨(R u7 Z710 7),(R u124 Z1440 124),(R u101 Z2311 101),(R (R Z3207 u122 122) u128 128)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3757,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u50 Z880 50),Z1633,(R Z2484 u128 128)⟩,⟨⟨Z436,Z3972,Z436,Z436⟩,(R Z1070 u69 69),(R u37 Z1910 37),(R u56 (R u50 Z2754 50) 56)⟩,⟨⟨Z584,Z4078,Z584,Z584⟩,Z1225,(R Z2194 u171 171),(R u121 Z2943 121)⟩,⟨(R u71 Z748 71),Z1494,Z2343,(R (R Z3262 u123 123) u128 128)⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3905,(R Z270 u5 5),(R Z270 u5 5)⟩,Z935,(R u101 (R u65 Z1698 65) 101),(R u50 Z2553 50)⟩,⟨⟨Z477,Z3994,Z477,Z477⟩,Z1121,(R u37 (R u7 Z1973 7) 37),Z2799⟩,⟨⟨(R Z621 u5 5),Z4117,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u121 Z1276 121),Z2227,Z3105⟩,⟨Z776,(R Z1547 u90 90),Z2367,Z3373⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2296182 ok2296182)
