import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2442044 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 17047289928) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 125906229469349) (lf 119311039013061) (lf 17114710206)) (node (lf 1433745) (lf 130303739125925) (lf 5973401625) (lf 3375425)) (node (lf 47832447000599) (lf 169328347742228) (lf 1859683) (lf 11275395112)) (node (lf 12819095703) (lf 140200686117051) (lf 15906668716) (lf 102266124582956))) (node (node (node (lf 11074117765) (lf 17047404630) (lf 11074117765) (lf 11074117765)) (lf 127004935774371) (lf 6241755205) (lf 3449251)) (node (lf 11879587985) (lf 12819243183) (lf 977398781112287384) (lf 3178833)) (node (lf 1253401) (lf 105015642742935) (lf 130307497681093) (lf 16912539772)) (node (lf 88521223381137) (lf 1441187619047604256) (lf 1657395038999150640) (lf 117659824472116))) (node (node (lf 79790579942186610048679940) (lf 97318121824421) (lf 1728659) (lf 3375385)) (node (lf 46732801122323) (lf 35737416572945) (lf 16980386013) (lf 3457381)) (node (lf 32437539397651) (lf 106115557187765) (lf 131407143526599) (lf 125354526933016)) (node (lf 12013838499) (lf 811075) (lf 15168323762) (lf 138550679928886))) (node (node (lf 1155085) (lf 58827831894059) (lf 990910679573102740) (lf 3375413)) (node (lf 99516339658901) (lf 3959873587) (lf 123710025162911) (lf 3252619)) (node (lf 121508719763613) (lf 103915996946589) (lf 109412288176133265261609002) (lf 94569274638376)) (node (lf 29139809902597) (lf 1630279) (lf 8255266875) (lf 15033958464)))) (node (node (node (node (lf 1204359) (lf 16912449615) (lf 1204359) (lf 1204359)) (lf 125905692565637) (lf 119310502109321) (lf 1056893)) (node (lf 95668115996806) (lf 130304007577741) (lf 5973286937) (lf 3522881)) (node (lf 100615582834835) (lf 103915996881045) (lf 7181492323) (lf 12214919222)) (node (lf 1318945) (lf 140200686117039) (lf 7449927727) (lf 116559775957036))) (node (node (node (lf 13221798021) (lf 2080992) (lf 13221798021) (lf 13221798021)) (lf 100617059360931) (lf 909391) (lf 3178761)) (node (lf 1204243) (lf 16040452267) (lf 1810587) (lf 3391829)) (node (lf 10330573015638421454856) (lf 104465886920854) (lf 128108474179749) (lf 92369177608216)) (node (lf 123705863938193) (lf 11806492703664705503264) (lf 974931) (lf 138550545711156))) (node (node (lf 92918464454789) (lf 128104984289447) (lf 51133264076821) (lf 3490077)) (node (lf 29139004465157) (lf 106114751783085) (lf 16980353181) (lf 3457383)) (node (lf 10537361555) (lf 103916399665325) (lf 1071984270166999238) (lf 92369446043676)) (node (lf 15235080355) (lf 55530236715013) (lf 7986798679) (lf 12482895930))) (node (node (lf 9887797112474236461060) (lf 102266259734699) (lf 103367511405016791359471638) (lf 3506485)) (node (lf 117110136316053) (lf 12148170915) (lf 140202699579551) (lf 3375485)) (node (lf 8117288054694580748428) (lf 7084401006900703232156) (lf 68726792478821) (lf 105564391079976)) (node (lf 55528894341157) (lf 126457260597382) (lf 1711438235534573660) (lf 17047224384)))) (node (node (node (node (lf 872488965) (lf 125358553464916) (lf 872488965) (lf 872488965)) (lf 8412490009117514285188) (lf 8560262138234951729288) (lf 3162371)) (node (lf 2214731785) (lf 8707709976289488486540) (lf 123709622509769) (lf 3375433)) (node (lf 118209782161559) (lf 846776247694688404) (lf 126459139874978) (lf 14227767303)) (node (lf 10625473221738958618640) (lf 140200551866551) (lf 17047609518) (lf 138550008840236))) (node (node (node (lf 1122439) (lf 138553901154406) (lf 1122439) (lf 1122439)) (lf 8486285992611741450374) (lf 14027391120) (lf 3178765)) (node (lf 14161191059) (lf 1450033) (lf 122060556353690) (lf 3359063)) (node (lf 88520954929289) (lf 11585104751532957909018) (lf 1044961022799544484) (lf 102264782405656)) (node (lf 123708011454617) (lf 869299194305052832) (lf 1007667) (lf 12214362166))) (node (node (lf 110512261111941) (lf 1044931881915957412) (lf 12544200349672429617172) (lf 3408169)) (node (lf 83418980732527781374738436) (lf 106114751766673) (lf 139103053717661) (lf 3285391)) (node (lf 1286173) (lf 139100906021037) (lf 1071983720075411622) (lf 105563585773596)) (node (lf 24741763391523) (lf 97926681079912863791333380) (lf 8590901336) (lf 125356808634426))) (node (node (lf 94568470126724) (lf 11068532859376786292772) (lf 972895731106496662) (lf 3424567)) (node (lf 117110136283269) (lf 12282388627) (lf 123709890961617) (lf 3473789)) (node (lf 4228128799) (lf 35738356244535) (lf 7315693613) (lf 117659019165736)) (node (lf 125905424130211) (lf 48933703852101) (lf 16980476124) (lf 2080835)))) (node (node (node (node (lf 10000343173) (lf 15034138710) (lf 10000343173) (lf 10000343173)) (lf 30239321546787) (lf 876623) (lf 3252619)) (node (lf 11879456909) (lf 4228243495) (lf 123709622493337) (lf 3195211)) (node (lf 6715326495144419672198) (lf 11437512784544503578646) (lf 1603340847750594596) (lf 1835015)) (node (lf 123705863954589) (lf 140200551833759) (lf 1657395038999380048) (lf 105565196386356))) (node (node (lf 1122313) (lf 10920688686960707141640) (lf 1745107) (lf 3244303)) (node (lf 7748434236364146507923) (lf 35737416605737) (lf 68725718556701) (lf 3514795)) (node (lf 972861642219094152) (lf 855787295844221082) (lf 13208400242012121219110) (lf 10201194520)) (node (lf 8265006124671624741008) (lf 106115624206496) (lf 13651140118577370775602) (lf 117659958689846))) (node (node (lf 110512261243017) (lf 1400875) (lf 990910679573217476) (lf 3391789)) (node (lf 99516339626131) (lf 3691421747) (lf 15101321431) (lf 3457393)) (node (lf 88521223397517) (lf 139101174472885) (lf 128108474212521) (lf 15033663516)) (node (lf 55528357404707) (lf 125908377182341) (lf 8590901336) (lf 109964048269376))) (node (node (lf 647215) (lf 97318390292645) (lf 48934106603593) (lf 3391803)) (node (lf 7822230218758660702340) (lf 169328347856932) (lf 1013431976714764448) (lf 10200743943)) (node (lf 12819112095) (lf 11732412989545260630046) (lf 59930162339885) (lf 138549740404776)) (node (lf 99517413531813) (lf 12101460473106039095304) (lf 139104060407996) (lf 15034024008))))) (node (node (node (node (node (lf 1106053) (lf 14227767375) (lf 1106053) (lf 1106053)) (lf 125905424130181) (lf 128107132035269) (lf 17114579134)) (node (lf 1302663) (lf 130304812884139) (lf 5973385289) (lf 3408193)) (node (lf 47832446984211) (lf 103915996995749) (lf 6913040483) (lf 11543830572)) (node (lf 14966579351) (lf 106115691372719) (lf 16913375404) (lf 105564659515436))) (node (node (node (lf 13221601413) (lf 15302656100) (lf 13221601413) (lf 13221601413)) (lf 100617059377319) (lf 663631) (lf 3482023)) (node (lf 14027071633) (lf 16040468655) (lf 1008925627905540248) (lf 3244369)) (node (lf 48930482233353) (lf 104465887019174) (lf 130307497681061) (lf 2080775)) (node (lf 106113677893785) (lf 1441222253865320496) (lf 1657395038864932912) (lf 15033860148))) (node (node (lf 79791760533807327459983364) (lf 92919941079177) (lf 1744981) (lf 3408153)) (node (lf 29139004497941) (lf 4362477609) (lf 15101304989) (lf 3506533)) (node (lf 87421711769747) (lf 106115557187757) (lf 131407143526567) (lf 126454038577176)) (node (lf 15235063971) (lf 1613893) (lf 974951) (lf 17047142454))) (node (node (lf 24740957921293) (lf 102816082665643) (lf 1761367) (lf 3391797)) (node (lf 117108525703317) (lf 3959840787) (lf 140202833862815) (lf 3449251)) (node (lf 121508719730837) (lf 139100905971885) (lf 1941613) (lf 98967321215016)) (node (lf 55528894308389) (lf 56630687899719) (lf 2072701) (lf 125357211287616)))) (node (node (node (node (lf 1335431) (lf 2080847) (lf 1335431) (lf 1335431)) (lf 125906229436549) (lf 8560262142083443769540) (lf 8658067521)) (node (lf 1187857) (lf 130304812884133) (lf 123709622509781) (lf 3547567)) (node (lf 118207768879251) (lf 103366241173668) (lf 15504023779) (lf 12483354682)) (node (lf 35736342749213) (lf 140200686117023) (lf 13503516619794991923246) (lf 117659287601196))) (node (node (node (lf 7231862348606289805445) (lf 126459138850916) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 127005875298467) (lf 1712209) (lf 3211529)) (node (lf 1812111379) (lf 12819226791) (lf 1827027) (lf 3424597)) (node (lf 10330573015638421438472) (lf 855784546461073558) (lf 130307497435301) (lf 94568200896536)) (node (lf 123708011454621) (lf 1441222253865205792) (lf 974899) (lf 17047126068))) (node (node (lf 110510650499205) (lf 97318121808009) (lf 12544200349672429731908) (lf 3178785)) (node (lf 46731190509573) (lf 106114751783081) (lf 139103322218709) (lf 3539303)) (node (lf 12550643867) (lf 103916399665309) (lf 1071984270166999206) (lf 94568469331996)) (node (lf 15235113123) (lf 55531042086981) (lf 7986798647) (lf 116560715481146))) (node (node (lf 95118293082253) (lf 102266259726498) (lf 103367511432038939215052822) (lf 3522869)) (node (lf 99516339626117) (lf 12148170899) (lf 123710025212121) (lf 3391869)) (node (lf 8117414157133615939732) (lf 9298023808194401632412) (lf 59930565189677) (lf 109962437656616)) (node (lf 55528894275589) (lf 126458200121478) (lf 1711436586065690716) (lf 14362001475)))) (node (node (node (node (lf 2483101701) (lf 126458065109076) (lf 2483101701) (lf 2483101701)) (lf 8412526040113556504708) (lf 8560262142083443769480) (lf 3187075)) (node (lf 3288604689) (lf 8707709976289488437388) (lf 123709622509721) (lf 3408201)) (node (lf 100615985488019) (lf 103366241058964) (lf 1876069) (lf 14228185172)) (node (lf 10625612834976808763408) (lf 140200551866543) (lf 7449976913) (lf 17047060524))) (node (node (node (lf 1237127) (lf 17047535718) (lf 1237127) (lf 1237127)) (lf 8486322024707295297670) (lf 5839167571) (lf 3326221)) (node (lf 10403111059) (lf 35737416622121) (lf 1810525) (lf 3539287)) (node (lf 720660063086346376) (lf 105016045559987) (lf 1062975421309026468) (lf 105563317338136)) (node (lf 123708011454609) (lf 106115624304816) (lf 811091) (lf 109963377180726))) (node (node (lf 92919001391241) (lf 1044928033423917192) (lf 119311307530437) (lf 3424553)) (node (lf 86321931657363) (lf 106114751733905) (lf 1135030266232471708) (lf 3375473)) (node (lf 18143888236565) (lf 139100906021021) (lf 128108608659657) (lf 109961632350236)) (node (lf 29139809902627) (lf 125908377215173) (lf 1048694) (lf 126456320278586))) (node (node (lf 385041) (lf 11068532859376786292748) (lf 999917878962077846) (lf 3473719)) (node (lf 6641530511650192507012) (lf 12550824099) (lf 123709890896033) (lf 3506557)) (node (lf 6375596055) (lf 35738356244527) (lf 8389501005) (lf 15033761832)) (node (lf 99517413499043) (lf 48933703852041) (lf 16980476092) (lf 13422420040)))) (node (node (node (node (lf 11074084997) (lf 125358687682646) (lf 11074084997) (lf 11074084997)) (lf 30239724216359) (lf 1486246156383649858) (lf 3285391)) (node (lf 10805715081) (lf 7449468967) (lf 119311307448473) (lf 3244363)) (node (lf 7895918115861830975622) (lf 11437512780695877238806) (lf 1603336999258325028) (lf 1835143)) (node (lf 106113677910169) (lf 7084410014100092207262) (lf 1657395038999380016) (lf 109963242962996))) (node (node (lf 22541666164741) (lf 1333088032240467976) (lf 14295916691) (lf 3260687)) (node (lf 1220629) (lf 3288703017) (lf 68725718491165) (lf 3375461)) (node (lf 972865490711134344) (lf 855787295844155546) (lf 13208400238163494748198) (lf 116558433779736)) (node (lf 2885984291) (lf 106115489988768) (lf 1859795) (lf 15033876534))) (node (node (lf 6198790635083801870468) (lf 32438747504683) (lf 990910679573217428) (lf 3440941)) (node (lf 117108525670547) (lf 3959857203) (lf 17114603743) (lf 3482023)) (node (lf 103914654638235) (lf 106115557073053) (lf 128108541542600) (lf 126454307012636)) (node (lf 55528894275619) (lf 116561655931012) (lf 1048664) (lf 12885549120))) (node (node (lf 9961593105864873607174) (lf 97318390292621) (lf 5973401685) (lf 3440955)) (node (lf 7822230220957683957892) (lf 169328347856916) (lf 1013431976714698912) (lf 10201653272)) (node (lf 14966595743) (lf 106115691405495) (lf 68726792233005) (lf 17047027752)) (node (lf 95119098552453) (lf 114912455614661) (lf 139104060407996) (lf 125357748158536))))) (node (node (node (node (node (lf 1204357) (lf 14362001487) (lf 1204357) (lf 1204357)) (lf 99517413499013) (lf 114912455598217) (lf 140203706269886)) (node (lf 1433735) (lf 130303739125901) (lf 48933972287513) (lf 3440961)) (node (lf 47832447049751) (lf 103915996995733) (lf 7181475939) (lf 12080701492)) (node (lf 14966841503) (lf 106115691372703) (lf 1957999) (lf 109962706092076))) (node (node (node (lf 11074183301) (lf 15436873830) (lf 11074183301) (lf 11074183301)) (lf 127005338443943) (lf 647239) (lf 3514795)) (node (lf 14027202705) (lf 11745452199) (lf 1827037) (lf 3342673)) (node (lf 10330573015638421454868) (lf 104465887019158) (lf 125909316706469) (lf 2080903)) (node (lf 123705863938201) (lf 1441222253865320480) (lf 1007735) (lf 125356405981236))) (node (node (lf 79791760605864921497911300) (lf 128104447402149) (lf 48933972369477) (lf 3473689)) (node (lf 46731190542357) (lf 4362477585) (lf 16980353237) (lf 3539301)) (node (lf 102815008792731) (lf 106115557187741) (lf 127008828350631) (lf 138548666662936)) (node (lf 11476983971) (lf 55530505183301) (lf 974935) (lf 105565599039546))) (node (node (lf 24740957888517) (lf 102815948431523) (lf 103367511432038939215151174) (lf 3424565)) (node (lf 99516071190661) (lf 12282405043) (lf 17114587351) (lf 3187075)) (node (lf 121508719730829) (lf 139100905971869) (lf 8389501035) (lf 100066832859176)) (node (lf 55528088969221) (lf 127008023060679) (lf 14020102025499227553884) (lf 126456722931776)))) (node (node (node (node (lf 1335443) (lf 117661971955796) (lf 1335443) (lf 1335443)) (lf 6641602578041397330052) (lf 7969930299079227113608) (lf 8658067521)) (node (lf 1140957193) (lf 6936768500368374268044) (lf 119311441764553) (lf 3195205)) (node (lf 100615985504407) (lf 103366241173652) (lf 15369789603) (lf 12886007872)) (node (lf 35736342732825) (lf 105015911309487) (lf 140203773452463) (lf 15033794604))) (node (node (node (lf 73735) (lf 138553766936676) (lf 73735) (lf 73735)) (lf 127005875364007) (lf 12396576851988690042896) (lf 3227913)) (node (lf 10134659219) (lf 16040452263) (lf 1826971) (lf 3473749)) (node (lf 88520954929301) (lf 1531963) (lf 1062977070778040516) (lf 98966247473176)) (node (lf 106113677861009) (lf 106115691421873) (lf 1007715) (lf 102266795671606))) (node (node (lf 92919001325701) (lf 128104447385737) (lf 12544200349672429731860) (lf 3277089)) (node (lf 46732801187861) (lf 106114751766697) (lf 123709890928797) (lf 3441003)) (node (lf 12550627475) (lf 139100906021045) (lf 1044962122311188646) (lf 100066027552796)) (node (lf 8338730055520019054755) (lf 55531042021381) (lf 7986667575) (lf 117660227125306))) (node (node (lf 95118293049477) (lf 1417261) (lf 999917878962176198) (lf 3359031)) (node (lf 117108525670533) (lf 12550856883) (lf 123710025212113) (lf 3416479)) (node (lf 8117414157133615939724) (lf 9298010295745849426076) (lf 68726792478765) (lf 11274936360)) (node (lf 95119098552483) (lf 1646665) (lf 1711438235534458972) (lf 1835075)))) (node (node (node (node (lf 2483200005) (lf 138552693194836) (lf 2483200005) (lf 2483200005)) (lf 8412526040113757855876) (lf 8560262142083443753096) (lf 3195139)) (node (lf 5436088337) (lf 3288719399) (lf 119311441666201) (lf 3457353)) (node (lf 118209782145171) (lf 1499191) (lf 59930162274341) (lf 14362001415)) (node (lf 88521357631641) (lf 140200551866527) (lf 8657952849) (lf 100067638165556))) (node (node (node (lf 1368199) (lf 17047715964) (lf 1368199) (lf 1368199)) (lf 1384489) (lf 5704933395) (lf 3162383)) (node (lf 12013723795) (lf 3288719401) (lf 68725718556749) (lf 3277149)) (node (lf 7969714099905612644488) (lf 105016045559979) (lf 1892455) (lf 10201096216)) (node (lf 7084274890716363292816) (lf 106115624304800) (lf 811059) (lf 12214460470))) (node (node (lf 110511187435657) (lf 1044931881915957384) (lf 121510599237829) (lf 3457321)) (node (lf 99516071190675) (lf 797232803100295312) (lf 1826911) (lf 3408241)) (node (lf 51129237020685) (lf 106115557138605) (lf 128108608659625) (lf 116558702215196)) (node (lf 55528088969251) (lf 117111478853765) (lf 8590901336) (lf 138550948364346))) (node (node (lf 647185) (lf 11068532857727317475340) (lf 999917328870719638) (lf 3506487)) (node (lf 7822122132367603810436) (lf 12550824083) (lf 1013431976714764496) (lf 3539325)) (node (lf 10805829787) (lf 35738356244511) (lf 8389500973) (lf 125355600674856)) (node (lf 125905692565667) (lf 12101460473106039095364) (lf 16980345020) (lf 116561655005256)))) (node (node (node (node (lf 13221568645) (lf 126458199326806) (lf 13221568645) (lf 13221568645)) (lf 56628540153895) (lf 5436448837) (lf 3326211)) (node (lf 11879456905) (lf 7449600047) (lf 123709622395033) (lf 3260747)) (node (lf 7896026205551489900678) (lf 93696104730988573316399126) (lf 1603340847750348836) (lf 15301927012)) (node (lf 123705863954585) (lf 9371810785588751483038) (lf 1657385143260282928) (lf 12080242740))) (node (node (lf 22541666230281) (lf 1333091880732508168) (lf 1761491) (lf 3326223)) (node (lf 29139004465171) (lf 35737416605713) (lf 1567303803253391388) (lf 3391845)) (node (lf 972865490711117960) (lf 846779546229620890) (lf 13208400242012120989734) (lf 117657945423896)) (node (lf 11208532131) (lf 565315) (lf 1859763) (lf 125356540198966))) (node (node (lf 7379382255801213173892) (lf 32438613270563) (lf 972894631594852500) (lf 3457325)) (node (lf 117110136283283) (lf 3557187619) (lf 15101321375) (lf 3539313)) (node (lf 121508719730843) (lf 139101174472877) (lf 128108541542568) (lf 138548935098396)) (node (lf 29140078370853) (lf 125357748953220) (lf 8389615723) (lf 116561118134336))) (node (node (lf 1187975) (lf 130304007577771) (lf 48934106603545) (lf 3277119)) (node (lf 7822230220957885309060) (lf 1387137825643986964) (lf 1013431976446263456) (lf 10470088732)) (node (lf 10671579287) (lf 106115691405487) (lf 139104127590573) (lf 98967589650476)) (node (lf 125905692598437) (lf 119311039013063) (lf 140203773386943) (lf 126457259802696))))) (node (node (node (node (node (lf 1335429) (lf 1835087) (lf 1335429) (lf 1335429)) (lf 125906229502117) (lf 128107668906181) (lf 140203706269886)) (node (lf 1433759) (lf 130304812916909) (lf 5973385241) (lf 3473729)) (node (lf 87421443301523) (lf 99517816152213) (lf 6778806307) (lf 12214255623)) (node (lf 8191210140627843104918) (lf 140200686117047) (lf 7449960551) (lf 11543371820))) (node (node (node (lf 13221666949) (lf 16913268860) (lf 13221666949) (lf 13221666949)) (lf 127005875314855) (lf 778319) (lf 3547567)) (node (lf 7674638256168252833928) (lf 12819226795) (lf 1810643) (lf 3375445)) (node (lf 10330573011789929414664) (lf 100617260679318) (lf 130307766132901) (lf 85772107743256)) (node (lf 106113677893777) (lf 11806492703664705503264) (lf 974947) (lf 126455917625396))) (node (node (lf 84122371432581) (lf 97318121824393) (lf 46734814781461) (lf 3490073)) (node (lf 46732801155093) (lf 97318524526761) (lf 14832803997) (lf 3359079)) (node (lf 102814874558611) (lf 139101174472891) (lf 131407143297191) (lf 17046896664)) (node (lf 12013854883) (lf 55531042054213) (lf 974903) (lf 109963645616186))) (node (node (lf 42334217805837) (lf 95669055742114) (lf 103367511432038939215151126) (lf 3473717)) (node (lf 117108257235077) (lf 12550840499) (lf 17114587295) (lf 3219847)) (node (lf 6936696433977169445004) (lf 139100905906333) (lf 7315742765) (lf 102265856147496)) (node (lf 29140078338053) (lf 117661167575174) (lf 1711438235534573676) (lf 138551351017536)))) (node (node (node (node (lf 89070240841860) (lf 15034122324) (lf 89070240841860) (lf 89070240841860)) (lf 8412526040113757855906) (lf 8560226109437932765320) (lf 1056833)) (node (lf 2214731789) (lf 8707709976289488486564) (lf 119311441764505) (lf 3227973)) (node (lf 118208171548823) (lf 99517749035156) (lf 15504007331) (lf 13422878792)) (node (lf 35736342732817) (lf 105015911309471) (lf 16040902830) (lf 125355869110316))) (node (node (node (lf 319495) (lf 17047519332) (lf 319495) (lf 319495)) (lf 6715398561535624495238) (lf 123709085524113) (lf 3326217)) (node (lf 10403094675) (lf 16040583343) (lf 1728667) (lf 3490133)) (node (lf 119307280507029) (lf 11585104751532957909034) (lf 1062977070778040484) (lf 100065759117336)) (node (lf 123705863905425) (lf 106115691421857) (lf 1007699) (lf 105565330604086))) (node (node (lf 110511187370117) (lf 792726454291169416) (lf 12544182333624451366932) (lf 3375401)) (node (lf 46732801122309) (lf 97318390276241) (lf 139103322218653) (lf 3244399)) (node (lf 837756402579759250) (lf 103916399599773) (lf 1071984270166769830) (lf 102265050841116)) (node (lf 1351717) (lf 97926090784102505085681668) (lf 8658018393) (lf 15033909306))) (node (node (lf 94567664820356) (lf 59926403964965) (lf 999917878962176150) (lf 3408183)) (node (lf 117110136348821) (lf 12282388643) (lf 123710025212065) (lf 3441021)) (node (lf 8117414157133615890572) (lf 1564735) (lf 8389501029) (lf 116559507521576)) (node (lf 99517145063587) (lf 48933166964805) (lf 139104127525053) (lf 16912449603)))) (node (node (node (node (lf 4630814725) (lf 17047388244) (lf 4630814725) (lf 4630814725)) (lf 1368103) (lf 647245) (lf 3227907)) (node (lf 10805715085) (lf 4228259887) (lf 123709622493385) (lf 3490121)) (node (lf 118209782210711) (lf 11437512784544503578662) (lf 1603340847750594628) (lf 14362402902)) (node (lf 106113677910173) (lf 140200551833775) (lf 8657952817) (lf 102266661453876))) (node (node (lf 1630343) (lf 1333091880732508196) (lf 14430150867) (lf 3211535)) (node (lf 12013756563) (lf 4362477615) (lf 51132995575837) (lf 3342687)) (node (lf 972865490711134356) (lf 855787295844221098) (lf 13208400242012121219142) (lf 109961363914776)) (node (lf 8264866511433774596240) (lf 869299194305052832) (lf 679987) (lf 116560447045686))) (node (node (lf 110512261177481) (lf 1044931881915941000) (lf 121510330671253) (lf 3522857)) (node (lf 117108257235091) (lf 1466419) (lf 192420910841886) (lf 3441009)) (node (lf 10478164982626875768844) (lf 106115557138589) (lf 128108608430249) (lf 117658213859356)) (node (lf 29140078338083) (lf 125907571875973) (lf 966744) (lf 17047175226))) (node (node (lf 647199) (lf 11068532859376786243596) (lf 1777753) (lf 3359035)) (node (lf 7822230220957885309074) (lf 1482805) (lf 8302034753247350751392) (lf 3383707)) (node (lf 10805829783) (lf 34638576148527) (lf 68726792429613) (lf 126455112319016)) (node (lf 125906229436579) (lf 12101460469257547055112) (lf 139104060407996) (lf 117661166649416)))) (node (node (node (node (lf 10000375941) (lf 138552827412566) (lf 10000375941) (lf 10000375941)) (lf 100616656707747) (lf 5436448781) (lf 3350935)) (node (lf 14026940553) (lf 11879702695) (lf 1008925627905638600) (lf 3342667)) (node (lf 7896026205551422750854) (lf 105015642841255) (lf 130307766132963) (lf 16912449543)) (node (lf 123708011454623) (lf 1581121) (lf 13577380159482921353264) (lf 116560312827956))) (node (node (lf 40134926082057) (lf 1333091880732491784) (lf 14430134419) (lf 3178773)) (node (lf 46731190509587) (lf 4362477613) (lf 15101305045) (lf 3424613)) (node (lf 32437673631771) (lf 855786745484361882) (lf 131407277777063) (lf 15033630744)) (node (lf 11476967587) (lf 680003) (lf 1728691) (lf 126456051843126))) (node (node (lf 7379454313395251101828) (lf 58827831877675) (lf 990909030104334484) (lf 3522861)) (node (lf 86321931657349) (lf 3557187603) (lf 140202833862871) (lf 3424627)) (node (lf 103914654638229) (lf 139101174472861) (lf 7449960491) (lf 17046929436)) (node (lf 55528357437477) (lf 125358554259588) (lf 8389615675) (lf 117660629778496))) (node (node (lf 1302673) (lf 95119232770189) (lf 5973401673) (lf 3350935)) (node (lf 1237015) (lf 1387137825643986964) (lf 1013430876934635680) (lf 11274616839)) (node (lf 12819095707) (lf 106115691405471) (lf 16913375460) (lf 100067101294636)) (node (lf 99517145063557) (lf 114912455614601) (lf 17114710238) (lf 138551887888456))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x116241bc2bf0745 0xf4c3fc483987a6 0x2064407847f08b2 0x11fc3fc483b88ee) (w 0x7fc007483d9032 0x664044483f83de 0x1bb433148418352 0x21162ef85e69087)) (q (w 0x17c2423c6210cc9 0x1b8434d48498996 0x212e000841b0c2e 0x213603f80810735) (w 0x1a22354c6ed0d51 0xb6417d46898c4e 0x214621e8474909f 0x199c429c6db0d81))) (q (q (w 0x185a42bc51910ab 0x18da30bc0010c32 0x403d86150dce 0x216637186848c33) (w 0x216e002800d0421 0x1a0442ec6f70cd9 0x8741d083170d03 0x1b1a42fc5cb0572)) (q (w 0x11042e046c78dee 0x1bae37686ea90c3 0x21962f488638d06 0x1aba433c2db05f5) (w 0x211c37748698c4a 0x21b60f182f890d7 0x21be0cf81b30111 0xbe2438c0530e6d)))) (q (q (q (w 0x77417c487383d2 0x66c0d6808890eb 0x1ec30f863c90ef 0x18f603582928c3f) (w 0x17a243cc1af0111 0xf6c298487b8972 0x1fda43fc50d10fb 0x10ec22d488188f6)) (q (w 0x21a4334488381ae 0x221e37b86e8910b 0x190e33186ed0c85 0x19aa331c43708d9) (w 0x222617d86278c4e 0x1702445c4810fed 0xabc2c8488d8872 0x224621b846e911f))) (q (q (w 0x3a449c2f1001d 0x3a44ac0dd01e2 0xeaa44bc1f70416 0x2cc08c4899831a) (w 0x15542a5489b82fa 0x10ec2e0489d8a16 0x22860848324913f 0xc32451c0dd001d)) (q (w 0x1b52452c2eb01ba 0x10dc23848a78dd6 0x22ae43183aa9153 0x17d2456c4cb08b5) (w 0x13142fa48af89a2 0x22ce266845a9163 0xc8c19381810235 0x22de0c18602916b))))) (q (q (q (q (w 0x106c31b86e70d31 0x1bdc32048b980f6 0xa41ee46418cda 0x22f628685c09177) (w 0x217a327c85d0c9d 0x804129485f86e2 0x136c2ff48bf8ab2 0x12740d8813a9183)) (q (w 0x23161ac85f49187 0x1afa463c70b001d 0x10ec05c46bf8dc6 0x232e06b800e9193) (w 0x1752466c7130111 0x234630788cf88f6 0x1a0a2ecc60f0bb1 0x15f42f948d39086))) (q (q (w 0x17ee1ae85fa91ab 0x235e16681f9049d 0x236617580d50619 0x196246dc0dd1191) (w 0xf942a646598dda 0x237e25c85ec91bb 0x11ec470c433089d 0x1434465845c91c7)) (q (w 0xd742f948cb8b76 0x10e422d48e58afa 0x23a6174830a91cf 0xc2a475c3810671) (w 0x6f410948ed83de 0x1af2477c25704aa 0x23c636a86bd8dda 0x1972479c2cb0111)))) (q (q (q (w 0x23d6378865d8db6 0x95247bc6230ccd 0xc9a47cc2cb0446 0x22247dc21f05de) (w 0x23fe15088fd82f2 0xca2379c6b90de5 0x240e11189018706 0x1ab636086db0d59)) (q (w 0x146a1bfc37f0111 0x1802482c2fd10aa 0x140c28d4907870e 0x242e16c82fc9213) (w 0x1f8a486c3d30a61 0x1bc2484c7e51212 0x23d42f3490f8db6 0x151c30348f584ee))) (q (q (w 0x244e2ef85e89223 0x117248ac3710f9d 0xf9423849178876 0x246e1a888b09233) (w 0xc2a48ec17b0c05 0x89c129491f86c6 0x248e1cc83249243 0x1dc2492c1f3123d)) (q (w 0x170c2e2877707ca 0x249e0f983108eef 0xd742fa492986c6 0x188c33383009257) (w 0x174a496c51b0d82 0x137c239492f8b8e 0x24ce0f882529263 0x24d617a82f3001d)))))) (q (q (q (q (q (w 0x113a49bc4db09f1 0x88c0444939910a 0x24f61bd83249277 0x24fe12a81bd04ad) (w 0x25061c4838b0111 0x6943f04943876a 0x251e1af85f4928b 0x171440c494989a2)) (q (w 0x25361b285f49297 0xc924a7c4cf0be9 0xd4c2fa49518722 0x2556163808892a7) (w 0xcf21bfc37d06fd 0x137c27c495784ca 0x256e0f6824e92b3 0x224a4aec1450111))) (q (q (w 0x137c301489385de 0xe4c1ca808892bf 0x5e4301882892c3 0x17524b1c19d02f6) (w 0x80418749658b8e 0x25160d1894492cf 0x180a312c6250c91 0xe3419b464989c6)) (q (w 0x1a6634c841a92d3 0x14b24b5c1850961 0x98c4ae452d87a6 0x25a6131896892bb) (w 0x2240a2838f0671 0x13a4044496992d2 0x25be132833692db 0x256a4b8c1b10775)))) (q (q (q (w 0x1b8c355495b859a 0x9524b9c6ef0d57 0xbe24bac2ad0546 0x25e628d897790aa) (w 0x6560d081950111 0x1bba4bdc17f029d 0x155c1f3497d8dc6 0x140c28c497f87d6)) (q (w 0x260e16d82f89303 0x2224c2c1111231 0x198a4c3c0a10546 0x121c3a9875507ca) (w 0x1d4a4c4c4770912 0xf944c5c7550906 0x4442378473086e 0x262623b89890e4e))) (q (q (w 0x1d444c6c3870c05 0x137c4c485db0c1e 0x171c3ad87570e9a 0x26263af85c30b8a) (w 0x13e421784cb1315 0xe2c04481b309fa 0x1d742ff8603055e 0x137c30786090ea2)) (q (w 0x262e3ac84770dfa 0x1d424c7c4db0eb1 0x264627c81b10c1e 0x264426586090eb9) (w 0x1d643938755131e 0x262c3ab848108f6 0x1d7c2eb84770ba6 0x10424c4c7591312))))) (q (q (q (q (w 0x11724c5c04f07aa 0x10e422c498f81ce 0x221e44386769323 0x102a4c9c10d0111) (w 0x198c1e9845909da 0x10f42364995886e 0x11ba4ccc4d9132f 0x14c24cdc4e1021e)) (q (w 0x17024cec20307b2 0x154c298499f886e 0x117a4d0c50b07a6 0x269626289a38872) (w 0x34430886e50c7d 0x28404440d18002 0x94a0bdc17b0c7f 0x1b4433e49a78406))) (q (q (w 0xde603d83790c76 0x1a840c8803f0859 0x1ec31a86130c96 0x25411b823f0532) (w 0x19f6173830a8c27 0x26a60d682d30771 0x83e10780070429 0x856176837b0671)) (q (w 0xc02358c6f70d61 0x87411b49ab818e 0x14642d685e6935b 0x179c43183a2935f) (w 0x26c62ef837110c7 0x25924d9c55504a1 0x18344d849b58c12 0xc5a4d8c2bf0aea)))) (q (q (q (w 0x15324dbc5cb043a 0x26e628583e50aa6 0xc9a4ddc4890bb5 0x67443c49bd8222) (w 0x14c400e83da90f3 0x267410189bf84a6 0x270e16d88749383 0x1b042f585ad0a31)) (q (w 0x199c31086230dde 0xf5c29846218cca 0x191e35c8646938b 0x9ae15281c504d5) (w 0x86e10d8377062d 0xdde20d861b0d39 0x87c191461b8d6a 0x20cc4c287c28d3b))) (q (q (w 0x93a35ac5c30b8e 0x120c2eb49c78262 0x113a4e5c5c31393 0x155429749cd818e) (w 0x27460888324939f 0x23824e9c5c31065 0x15c428c48e1878e 0xf1c28e49d58a06)) (q (w 0x2766088847093af 0x19424edc5030a2d 0x183c2ed49dd8d7a 0x1a6e34d841a93bf) (w 0xc9a4f0c5c70f85 0x1ab422749e3822a 0x175c2d385a90a36 0x216642c865293cb))))))) (q (q (q (q (q (q (w 0x8744db864f0479 0xc42327c2e106e2 0x80418549e7840e 0x194e371865293d3) (w 0x175a42cc859047d 0x89c19149eb8b8a 0x1a84372863493db 0x188c32a46a180f6)) (q (w 0x27be077830c8c47 0xc324f8c85505fd 0x18dc03d49f381d2 0x27d62b785e68c6f) (w 0x1b024fbc3550615 0x179c28b86c1921e 0xb441648088921f 0x27ee1f1853a93f3))) (q (q (w 0x27f608085cd0631 0x168a45ac21f1169 0x28062f389ff914e 0x1132501c1e3105d) (w 0x19524b9c5eb12e6 0xf1c4ed465591ee 0x276e10b832691ef 0x2662502c2d905f1)) (q (w 0x1642084a0787ca 0x282e36085189413 0x28362d885b50bd6 0xc3c507c5bf08b9) (w 0x11742df83109423 0xc9415588fc9427 0x131425848fd864e 0x10dc246845a942b)))) (q (q (q (w 0x286616c831a942f 0x4ae095864305f5 0x140c4d689dd0a31 0x286e10b832a8c87) (w 0x106a50ec1e3047d 0x2214226441b8d3e 0xb341d9469f85f6 0x288621e8470943f)) (q (w 0x18b2511c50f0b81 0x17142e8462d8dc2 0x1a3e370868e944b 0x184637286110001) (w 0x1b8603581a102dd 0x17a24f2c48313c9 0x16944bec66512fa 0x18242e84a2785f6))) (q (q (w 0x1abc22685a91453 0x121c06386690d72 0x15d44b94a2b8966 0xbec2d885b7145b) (w 0x12cc24380c71456 0x25f64be82fa9457 0x289e2ea85ab144d 0x28be2d585a90d3d)) (q (w 0x269a518c609144d 0x129430149a780a2 0x127a51ac3871467 0x4dc09984e900b2) (w 0x233c40c4187830e 0x2243048187021e 0xed4165815d02c6 0x68c38d89a90772))))) (q (q (q (q (w 0x5762f1844309a6 0xcbc2f5826f1409 0x1bdc33d86ef0cc2 0xc64338866d0dc6) (w 0xeec0b1813301fe 0x2242ef82d300a6 0xe041c4838b0f9e 0x171c16c815d06de)) (q (w 0x1c6c2598a350f76 0x178c22184d30346 0x1bbc30485e882bb 0x177c4e186650dc6) (w 0xe04137c7cf030f 0xed41a2826e893f 0x178c22184d30346 0x12cc0ae8773093e))) (q (q (w 0x9be30485d282bb 0x57439f449f8b8e 0x152a0aeca2b0fc2 0x11a2332c2250b1a) (w 0x1bcc2f6466d8866 0x169c2e846718d5e 0xc4099467b8a32 0xdb404481630066)) (q (w 0xeec1c083890716 0x14c05346af8772 0xe041b681650d5e 0xbdc0d883b90776) (w 0x127c3d741658bc6 0x138c38b80888de7 0x11dc23d84fd09be 0xcc018813a940b)))) (q (q (q (w 0x28de27e84e30112 0x180a51cc9b50e11 0x13ac51c8a3b9282 0xb4c1658a05146e) (w 0x9b437981b102ca 0x6ac4c4416582ba 0x137c17d84fd019a 0x11ec345873d0cd6)) (q (w 0x17b451486f508ee 0x18242ba85c705b2 0x12cc0b287330e5e 0x28ea0b2c15d1456) (w 0x1bec39b8a05885e 0x43c0444a398e66 0xb2c02c88c30066 0x1abe27986af0862))) (q (q (w 0x4f41c0816306d9 0xb4c02989a90776 0x1abe27884f30d5e 0x19ac09a80bb05f5) (w 0x1bd4044868b021e 0x180c2ff85ed055e 0x15d416c8059085e 0x1c343d787d90c12)) (q (w 0x12cc2f182f70d5e 0x13b427884f304da 0x1c5c50287f689e7 0x11ec51c84f30fbe) (w 0x5742768a2b0906 0x26d43dc44f382ca 0x28ee2e28a289473 0x26d43d74a399472)))))) (q (q (q (q (q (w 0xbdc3578a38947b 0x1abe51e826d0bc6 0x13cc35789b50e5d 0x5960ae8a2b02ca) (w 0x23f2279c1110275 0x4ec23781af0b7e 0x1f7c02c84df0222 0x11dc241847b0fb2)) (q (w 0xe6404446af8e1a 0x1abc5144a39872e 0x11bc2df83268d5f 0x137c0888227147b) (w 0x1f7c3f28a3f8926 0x1abe35785c50b86 0x180c27684eb146d 0xe1c4d483b90596))) (q (q (w 0x23ca357c6af0362 0x138c1dc88f385a6 0x1bec1c3860309de 0x28ac0b286af0e66) (w 0x28d4399416582ba 0x1c13346af9456 0x12a407d82ed067e 0x4ec0b180ad06da)) (q (w 0xa8c51b809d027a 0x180c30084ed09d6 0xe1c0d883b50772 0x110c2f182f70547) (w 0x61c3e244ed84da 0x1da42598a330722 0x5940ae86af09da 0x174c2d5887482bb)))) (q (q (q (w 0x17b437a868b0cd6 0x188417c41878aea 0x18240c344ed941a 0x281427e41878eca) (w 0x127c0c346af89be 0x576259816502ba 0xc940ee837b0ecd 0x2ec44988670602)) (q (w 0x44409d8137009e 0x1a2c335849f030e 0x18242ba85ed0dea 0x59624e81b10966) (w 0x61e1c283830111 0x16446181110f85 0x16409e80bb109e 0x1a2c335815d02ca))) (q (q (w 0x18242ba85ed0dea 0x1c9424e81b10966 0x11ec514416582ba 0x59441088758b8a) (w 0x28ac3a387e902ba 0x1294236416582ba 0x5944144a05894e 0x604044416582ba)) (q (w 0x28ae30485da941b 0x28ce51584831001 0x3ea0aec15d02ca 0x6c42694165804a) (w 0x4240994a358346 0xc8c086893a946f 0x42c2374a41864a 0x16cc223851a9487))))) (q (q (q (q (w 0xbf432a8236888f 0x291e1f2846c948b 0x1aba524c5c70bad 0xe041db46af8922) (w 0x121c3a34a4b8686 0x171c3dc4a4d944e 0x12a419c4a4f8b8a 0x25764ae829094a3)) (q (w 0x1e3a529c47b1031 0x121c39f478f83c6 0x291a52bc5d514ab 0x170c52787bf092a) (w 0x129c252826f0b8e 0x291e4f085d2894f 0x1eea31dc6d10c75 0x296613786d18b8e))) (q (q (w 0x295a52dc35b0769 0x129e30484a70da2 0x28d421784a509f9 0xf9423944a5893a) (w 0x297635787cc94af 0x19ac4c480cd10cd 0x19ae48986f50d16 0x25f252ec70b14b9)) (q (w 0x1c24357497d819a 0x1abe2e38a4f13c2 0x178c2218a3504de 0x29861c0895e94bf) (w 0x1cf439380cd149a 0x121c398847b090e 0x12cc261866b0baa 0x25f40d5874c949b)))) (q (q (q (w 0x16ac2d285c70d5e 0x129c52f8a4d0966 0x192a253c6f30c12 0x1fe2325c6350dca) (w 0x192c03d46af8906 0x129c35785d48c97 0x1752368c6090da2 0x1f642e38a4d8906)) (q (w 0x200252fc4a70f5e 0x120c23d87f714c2 0x1f1c261866a94c3 0x12cc4b2848314c2) (w 0x297e52f86d1094e 0x1d34530c0cd144d 0x1ecc24184b30986 0x129e36884a714be))) (q (q (w 0x1702368c0c7144d 0x182425341c7838e 0x297e24189b4894f 0x25a2531c265001d) (w 0x17424b4c34f05da 0xbb45284a658b86 0x299e1c3882894a3 0x1f841ad84a70766)) (q (w 0x1ca40f1874094d3 0x61c0cb8a5a94d7 0x1c6c16882c90112 0x296e25387e114d2) (w 0x1fa2534c0590279 0x130c52d4a6d9472 0xe1c392818694b7 0x29c6088847294df)))))))) (q (q (q (q (q (q (q (w 0x129c539c3910fd1 0x177c304897c94eb 0x12cc53a87c505b6 0x28c253aca5b0ea2) (w 0xab42c74a31890e 0x181c239832b07ca 0x1f643ef84df0222 0x11dc241847b05da)) (q (w 0x18243358a270f8a 0x178c22184d30fd2 0x296c3a880cd14ea 0x1cca53ac4b3094e) (w 0x3342598a751462 0x181a518ca5b0ea2 0x120c2ed4a7589be 0x134c2528a3294ef))) (q (q (w 0x12961c385e30886 0xc01880fb0265 0x61a519c0090066 0x178c51a8a33094a) (w 0x1f5a252c2f70886 0x12941dc4a798cd6 0x12962f18443146a 0xe1c1bd860914f1)) (q (w 0xd0c5284a7b8966 0x121c5134a5194f6 0x19ac3a78731019a 0x12942598a510e9f) (w 0xd0c1da44a58c12 0x18242598a7894f7 0x28cc0448a7b0c92 0xb2451a82d114de)))) (q (q (q (w 0x110c2f184d3094a 0x45c19244a585ee 0x11ec243873c89a7 0x2944304874e8c93) (w 0x12cc52d8a31094a 0xa8c3c944a5894e 0x178c22182f70f1a 0x1cac24386d08547)) (q (w 0x1e0c30484b30546 0x5760ae84a7094a 0x5b2151c9350679 0x110405c433d8296) (w 0x3c0a280d3020e 0x98c13289350112 0xd3c149828f00da 0x41e1a7829300d6))) (q (q (w 0xa14132c935066d 0x37c531428580da 0x1ac370829101a6 0x25740b6428f869e) (w 0x9fc13244a5869e 0x41c14784a500da 0x10bc3ec4107869e 0x99623b848309fe)) (q (w 0xa120a3c1470671 0x52c19d427f869e 0xa3e49787ae850b 0xcf2252ca730de5) (w 0x574252810704fe 0x222083c34f0e1a 0x1c341c6838f04ca 0x1f7c08883250fc2))))) (q (q (q (q (w 0xbb40ae8a2708f6 0x41c3a884b9019a 0x29d43f441078de6 0x4441c6832b055a) (w 0x11ec3f087df10f2 0x1d4425c80cd144e 0x1bcc176870d128a 0x176a083c609020e)) (q (w 0x1c340ae8a6d04ca 0xcaa132c7e10de6 0x11cc2df827f9222 0x44424984df08de) (w 0x170c3f487df0fca 0x99419ec5d30b8a 0x19aa1c6c7e10de6 0xe3e4a287510972))) (q (q (w 0x182408387c5071a 0xe3624385da820f 0x41e08384a58e66 0x31c24384b9144d) (w 0x1b4608a8324894f 0xce2083c609020d 0x16d428c474f8296 0x257628681cc9223)) (q (w 0x1bcc3f0833d0949 0x25a43e2426584ca 0x284379870d071e 0x23fa19ec10704ca) (w 0xcf4252438f8142 0x44414f832a867b 0x1f843ef82ed10f2 0x289c335847b0f8a)))) (q (q (q (w 0x33425c870d071e 0xcf43a884a70e66 0x182408386f304ca 0x99637b8676820f) (w 0xcf6083835b0775 0x93a253c05312b5 0x185400046778092 0x1bce25c897c8c2b)) (q (w 0x16ac2d285c70e9a 0x18ee31d807a8def 0x9ba47fc3e51411 0x119a37bc33d0dee) (w 0x15224adc4330202 0x12e4530497d87ca 0x1bdc1bd83b69413 0xee21dbc1070686))) (q (q (w 0x1d343af86f7870e 0x1f5a504ca0912ca 0x19ac3e787cd12b2 0x11dc23d89890972) (w 0x140c29c466b9412 0x282621780888a73 0x57419e83b70cd5 0xcc44d4107820e)) (q (w 0xede1548266867b 0x8ca335ca53101d 0xd41174233806a 0x8c601a8230845f) (w 0x46208ec0330239 0xcc08f41198066 0x46e019811a823f 0x16a02ec03100b9)))))) (q (q (q (q (q (w 0xc402f405b8062 0x226e174892480bf 0x10b2492c3910c0d 0xb4020442d8846) (w 0x10e01680428083 0xf3a022c02d0089 0x109c26b43cf877a 0x162e214858a89af)) (q (w 0x22fa1e8c3bd07a1 0xba449448bf80b2 0x262e24d898a9253 0xc9250ac4391429) (w 0x17144684a3185da 0x11f623e895a91a3 0x265241dca531075 0x11ec4f5495b8922))) (q (q (w 0x184e2118612932b 0x1ea000c61d0001 0x18d403d461d8c72 0x1586366856080f7) (w 0x1a522dcc6df0b71 0x1b6c36446358db6 0x1a5636d86d88c73 0x19e234bc6b90d2d)) (q (w 0x1b8c2dc46798dda 0x197e345865e8b73 0x1ea32bc68b0cad 0x1b9c346407b8dca) (w 0x185637386148d17 0x18ba346c6e70d31 0x19fc319462f8cfe 0x633f80008c67)))) (q (q (q (w 0x3a33fc037001d 0x1c0c00746998e1e 0x1b26380800e8d73 0x3a366c725001d) (w 0x1bf400746d98e3a 0x1b7e38b800e8db7 0x3a371c713001d 0x1c3400746e58e0a)) (q (w 0x1bb6384800e8dcf 0x3a37ec6fb001d 0x1c6c00747018e42 0x11f62e6847c8e07) (w 0x1ad2389c2e110bd 0x5c430946b5892a 0x5360a6800e8c27 0xc6238ec2d9062d))) (q (q (w 0x16fc22f431985b2 0xa8e25482a290bf 0xdfc04481450675 0x28d61a182c905a2) (w 0x1b32528c049014d 0x185a529c9d30456 0xcfa16ec2dd05be 0x1fe252dc2ed0722)) (q (w 0x1cf2530c73f0912 0x1cda531c47f0912 0x2002445ca631116 0x1cba531c7470912) (w 0x19ba536c7b30912 0xb6418c82fb1086 0x2064240873e94e7 0x1bf424086de94eb))))) (q (q (q (q (w 0x29ee2bf829294f3 0x22e253ec0530111 0x186253fc2b70aca 0x18663f688070e32) (w 0x47a448c891149d 0xb52540c17d0166 0xaec2d14a8380fe 0x2a1e1f2840c950b)) (q (w 0x11b2544c2b90745 0xf942a48a8b8b76 0xbac06c830c951b 0x18d631a8644951f) (w 0xc2a548c2e90e01 0xe8a549c2e903e6 0x31c17d4a958586 0x2a6606182fa952f))) (q (q (w 0x25aa54dc03f047d 0xb444a1496b82fe 0x70c2e049438776 0x2a7e1e3851a953b) (w 0x15242a682ad0b21 0x2a8e172830a9543 0x166a552c2ab0461 0x1d62478c51911e2)) (q (w 0x2b408d4aa7831a 0x2aa619183270302 0x180a555c1df0a31 0x1af43494aad89b6) (w 0x1e3e0ee878e8d27 0x27e2557c8d30745 0x2ac61dd83b5070a 0x21a417e85b71399)))) (q (q (q (w 0x146c36286c30c4e 0xdbc2c286009567 0xbe255bc59b156b 0x1a543334ab991a6) (w 0x2af616d8a969577 0xc4a55fc35d1561 0xdcc1d14ac1840a 0x108422742b38566)) (q (w 0x14542cd4373889a 0xad414c829d046e 0x108c21485a0856b 0x10a6172830c8847) (w 0x14561ac83650ea1 0x2b0e3c682071045 0x2b1611b80130479 0x286e11b836f1435))) (q (q (w 0x1e0a0eac1d50a31 0x1e52563c2bb0586 0x136c27d4ac98b8e 0x8ec07f89da9597) (w 0x29544ac864893b7 0x2b363a385db08ee 0x48c2ed4acf871a 0x1a0c50e8ad18756)) (q (w 0x260c33388430c46 0x2032569c1e30586 0x120456ac4f909be 0x1f7440789df08ee) (w 0x2b4411f4ad786b2 0x199c42186230d06 0x15f43c489c303ba 0xb0c56988110be2))))))) (q (q (q (q (q (q (w 0x203c4af880c9387 0x176c3db8481070e 0x1e7c4e187dd125e 0x1cec2fa881715ae) (w 0x10b24e1cacf0f96 0x166c2d1829b0d42 0xb8e17186168537 0xc8a350c3870649)) (q (w 0x106a567c2e5070e 0x2b462d785e106e6 0x1d12569c1cf0625 0x270e4e18815071a) (w 0x8da56bc3870769 0x1ca20e8c1d10432 0x170256cc76f071a 0xafc3b04adb887a))) (q (q (w 0x2b7e1c3895e95bb 0x14ba4e1c9c315b1 0x75256cc50b0aa6 0xef422541d58a0e) (w 0xbac37643bf877e 0x12f630d84bc95c3 0x27da30dc4890fe9 0x8ac2a549f7840e)) (q (w 0x16cc29d4ae38a1e 0x86e170821a95cb 0x21ea573c5050a2d 0x137c40b487b8bbe) (w 0x1204407880d09f2 0x2ba61c685db08ee 0x13e2575c36f12bd 0x2b3439d4aed89b2)))) (q (q (q (w 0x2bbe497872e959b 0x203a566cae91599 0xb4431e4ad595aa 0x1fe41f288188c7b) (w 0x2bc62488a0695d3 0x2bce37786ab08a1 0x2bd622082eb0b81 0xc3a44cc2c31131)) (q (w 0x10fc48c4af785ca 0x2a3c35c4af9822a 0xd544a14a8f8e96 0x15d415d8a009287) (w 0x145c2d9844a95f7 0x8be156822e95fb 0xc3257fc54d0a92 0x15dc5554b0186ae))) (q (q (w 0x12e4579887a9607 0x21ac17c4af3818a 0x15bc0f1886b8bce 0x179c4538598960b) (w 0x214c37885e6960f 0x2c0e58185771613 0x166a585c4df0fad 0x22ac2f64b0d914e)) (q (w 0x2c462dd845c961f 0x1264589c4df0cc5 0xf4c5888530962b 0xaec2b886429623) (w 0x61c1dc464383be 0x22a258bc1b100aa 0xb941934b198222 0xc9411689929637))))) (q (q (q (q (w 0x2c760c389938646 0x282249bc4bf126d 0x282627c84ff09c6 0x230e0888b171185) (w 0x2c5e22d802707b9 0x16fc4cd4b1f88b2 0x1334071845a9337 0x2aca590c4990b7e)) (q (w 0x24e417e4ab383c6 0x78c55985b50b66 0x24f6176893c9567 0xc2a591c02501e9) (w 0x2c960fc82e70692 0x51a0e2c1c504cd 0xbcc4b7414785ea 0x71615281c492df))) (q (q (w 0xa9615582ad0c01 0x2af61d288d31579 0x1f02593c6950d0d 0x3a594c7ad0bbe) (w 0x126c22e4b2b87b2 0x117c29585f8965b 0x2cbe1ec89a48a57 0x116a598c4c508b5)) (q (w 0x21641d54b338b7e 0x2cd6285854c90b3 0x284417582e91655 0x12fc2304b2b861e) (w 0x2ce61ac89e8966f 0x166a59dc4391071 0x13142f84b3d964e 0x2ace0638ab2967f)))) (q (q (q (w 0x2d0636286571535 0x1ab628b86ad0895 0x180c2ff82af0b1d 0x19040934b4389b6) (w 0x13242fa431b8636 0x2d1616983ba8c83 0x1407e4b47834e 0xe5c2c740f781ee)) (q (w 0x21b616c886c81fb 0xbea5a4c5710b35 0x78c4c04b4b91a6 0x2d3e1ea898e969b) (w 0x39c22e801d0271 0x2d4e21b845896a3 0xea61d48b270b3d 0x2d5609e80ad023d))) (q (q (w 0x1ee03d863100d1 0x2bb2318c1f9123d 0x8ac195491f8996 0xd545514aed85de) (w 0x10341e1851696af 0x64012825296b3 0x2d762ee85e696b7 0xade15b8a7f1172)) (q (w 0x2c022b2c56516b9 0x78c11b4a7f85ca 0xf1c5594b018586 0x27fe4ff85ec9567) (w 0x116a5aec4cd09f1 0x145a5afc0bb0966 0x15bc28e4b618b5a 0x18862b7862096c7)))))) (q (q (q (q (q (w 0xfd628b869307e9 0x22ca349c1e90f01 0xbac4634b6581de 0x6043014b6785d2) (w 0x11b4239843f0232 0x2d42e04b6989be 0x2dae1e18458816b 0x2d7e17d8b5f0bd1)) (q (w 0x179a08cc1830231 0x174a0c1c5dd0ada 0xf9458c456d8b86 0x2db64dd87309633) (w 0x11bc1f281110f8e 0x10dc3e784df08da 0x17143e685db08ee 0x174c3eb85c70f5a))) (q (q (w 0xf94088893096df 0x121c3e387310f9e 0x1f5c5b787cb0906 0x171c23b87cd0f5a) (w 0x174c2ed87d30b8a 0x2d842f34b718ada 0xecc48e898696c3 0xeea5b9c387076a)) (q (w 0x13144624b758346 0x69c0cb808896ef 0x2de60f1851c834f 0x174a05ec0bd05f5) (w 0x174a5bdc60f0b4e 0x28fc3eb4b7d8c1e 0x17142e387cd0f5a 0x2dbe5b787ca947f)))) (q (q (q (w 0x174c4dd8a3f0e61 0x78c3b3860f0f9e 0x1f5a5bfc7c70fa6 0x1f343e78731162a) (w 0x170c2eb847f0912 0x175a58ac9cb0f96 0xfa458a4b818b86 0x1f1c3858b7f0a6a)) (q (w 0x182c42487d4962b 0x214c28c85d30ac6 0x2c2c2374b7f8cce 0xb64585c7ad0222) (w 0x2c545bd8b7f05f2 0x122439884770f9e 0x1f2c23f87cd086e 0x2c2a58ac7c70906))) (q (q (w 0x1cc421b8b150b8e 0x120c24487cd0f96 0x1f1c3e7847708fe 0xf0c4964b0b93be) (w 0x24b622d84590176 0x5dc09c4b158996 0x43409d4b7f827a 0x2e162e18b7c9707)) (q (w 0x1f5c589c3e51625 0x2e1e24b85c50f9a 0x2e143e98b0b16fa 0x24c43eb4b898f9e) (w 0x183c49787ad0222 0x1f3c3e6873107ca 0x277c23b847b090e 0x24c65c487cb1616))))) (q (q (q (q (w 0x183c498856d0fa5 0x11ec52e87d69263 0x24c43e281b10bae 0x10e458a4b0b8b86) (w 0x140c58587cb1713 0x18243ea849d03c6 0x1bdc04e813c9617 0x2ec3d682d7163a)) (q (w 0x1c2c180886d05f2 0x297237bc1b103c6 0x158c42487cb132a 0x18025c5c9310f8a) (w 0x28245c6c58d0712 0x297423d87cb0996 0x2e2c28c85a70bae 0x1f5c37b866710a6))) (q (q (w 0x1f140d881e30e16 0x18243ea849d1262 0x1f3c5b88b0b0fa6 0x27961e389e48def) (w 0x175a585c1e3019a 0x1f345c5c5c508fe 0x22b25c7c3250222 0x18243e787d50932)) (q (w 0xbbc17888c701ce 0x2e3e1c38b8f0b7e 0x1f343e781b1123d 0x1f54524847708fe) (w 0x1f5c5c787ad0c12 0x2c2c3e589310f8a 0x2dc43b386f70f8e 0x1f2a48fcb6d0def)))) (q (q (q (w 0x15b424387d3170e 0x247c3e385db0ba6 0x247e3e786f70e62 0x1f343d68adf0fad) (w 0x2462585c5c50b8e 0xf543e980f3015a 0x2c5422d84590a06 0x1f2c3e684cb086e)) (q (w 0x122424384810f8e 0x1f540a882f708ee 0x1cc448f87cf0c12 0x175c3b381e30dee) (w 0x24c43e287cf1616 0xd7416689708def 0x1bcc5b787d2923f 0x18242e985a50b86))) (q (q (w 0x1f5430485d30b56 0x1f1c23f87cc92e3 0x21bc23b8a0912b2 0x17bc1dd4b6d8e16) (w 0x1f5c5c6886f16da 0x2dbe58585d70e16 0x120c23d8a5d0f8d 0x29763eb88490f96)) (q (w 0x1cc424388490f95 0x175c5b78a5d0362 0x1a4c58a4a5d9616 0x1f3426584371256) (w 0x11dc24384810f96 0x1f144b88b0b0bae 0x11dc5c446939262 0x1eb407f8a72962b))))))))) (q (q (q (q (q (q (q (q (w 0x1f3402c88c30276 0x334241847b0f8e 0xdbc0f48b150f96 0x6c448f83b90f02) (w 0x1f4c28186930e62 0x11dc37b870b14ba 0x1f144b88b0b0bae 0x13045b646939262)) (q (w 0x175c34982cb0fae 0x24c43e289711616 0x123c45446938dee 0x43419446f78222) (w 0xb2c0c380890e17 0x85c127478185a6 0x1a4e34987ce8fa7 0x230e22785b30a2d))) (q (q (w 0x247e22080af0961 0x1b7c33f803310a1 0x7dc4744851801e 0x155c1f2854e91d3) (w 0x5d60ba863e9263 0x153231fc4cb163d 0x142c10181f10cfe 0x278e17889e292e3)) (q (w 0x2976128809d04a5 0x19fa559c4851565 0x6409d4b0b85de 0x17c09d4b15826e) (w 0xbbc115832696db 0x22b624588ac96df 0x98634d82610c39 0x95a0bec17d0235)))) (q (q (q (w 0xd841894b7180ae 0x2e262b78980970f 0x9525c7c37b0765 0x116a5c8c031006a) (w 0xafc3c448a39146 0xafc3c54b938fba 0x19c42264b958fbe 0xc32338c0c50972)) (q (w 0xba44764b978696 0x7bc0ff86cc91db 0x95a5cdc8a51733 0x2e7e0288b9d8406) (w 0xc8c12a8057030d 0x2cc0be4b919722 0x2e86113832682fb 0x14602883d7081d))) (q (q (w 0x1a72207cae508d1 0xbbc45a4ae585de 0x94400d8254916b 0x15bc5848b889747) (w 0x88c1cb8322974b 0x2ea628885c0974f 0x2eae17580d9061d 0x2eb60198035064d)) (q (w 0x17b25d7c3dd08b9 0xf0c25985170d82 0x11d2360c45d08b6 0xc3a23ac6070642) (w 0x2ec621d883f0b7e 0xfd436385950a6d 0xf1c28188f70d76 0x1aac35f8afc87eb))))) (q (q (q (q (w 0x46a29bc5eb0dde 0xd4194459585e2 0x27c44c045eb8066 0x17fa47bc57103d2) (w 0xd9c3c140fd81fa 0x1e643a882ff03d2 0xecc1c481a69303 0x97c2b049f18776)) (q (w 0x18343f045618b0e 0x2bf61c886008b0f 0x2ece19381810645 0x2ed61e283c91095) (w 0x2e2245ac00d1169 0x142c1194b89839e 0x9c12b8531053e 0x2ede003801916b6))) (q (q (w 0x69a5dcc2870b05 0x2eee1d983b50596 0x126169804904ad 0x275250fc35d143d) (w 0x2b400749d583d2 0x2ef622c845b004e 0x17652e805d04a5 0x2efe0c384d30111)) (q (w 0x2efa1f3c03707cd 0x15d44164bbf8b7a 0x2cd62aa8b349783 0x2d1e5dd8b47030d) (w 0x16f411385571721 0x269e2ac89a69723 0x89c2ab8b9111b9 0xb4c1658bbe91bb)))) (q (q (q (w 0x89c1f288dd0a9a 0x7ec33b48dd8aae 0x2e4617683228cef 0xb4c5b84bbb86f6) (w 0x2efe1138b3496e3 0x24e04a80930b3d 0x146a26bc6b709ad 0x4ea0f5c3c903d6)) (q (w 0xf2603f8053023e 0x4a22cfc09f00b5 0xc3a094c3f90c6a 0x4e231ac0e503fe) (w 0x113c07f80390176 0x1a5c434846907ee 0x146c35d86c30d62 0xf8c2198503078e))) (q (q (w 0x195417c43f788f2 0xfa601b83e888d3 0x25fa1f5c03707d5 0xb9c5b34655806e) (w 0x1ade249899a8d2f 0x18f235dca5313c1 0x15645cf463d86b6 0x1462ac805092ff)) (q (w 0x2a6233bc2cf0ced 0xe6448e499b85b6 0x22d600588b494a7 0x26124b8c55512e1) (w 0x269c4e04985892a 0x23f65d688fc934f 0x2ef243fc00710fd 0xef45da49c18b76)))))) (q (q (q (q (q (w 0xfde2e483f69533 0xa6a28ac5151301 0xb1415b429b8846 0xd401b854e856f) (w 0x22b621b88ac8a9f 0x163a467c5c5119d 0xbc14d49818102 0xade30682b68537)) (q (w 0x1c025b3c0530265 0x6425cfc1f3040a 0x124c27c464b8c96 0x74c30b4bb589be) (w 0x3845cb41d383c2 0x734153839c83c3 0x174a153cbb30646 0x10fc521439d8c16))) (q (q (w 0x28325cbc4df1487 0xeec1da82a1013a 0x98c14642a18062 0x15dc1e38536941b) (w 0x2b861748ae08a6f 0x2ef62bb81df11e9 0x230e1e384831185 0x2b2a5e1c3d910bd)) (q (w 0xdf419d4acb8986 0x2f161c0833686fb 0xed44a080a51595 0x1f0c38481ab13e2) (w 0x169c13749f18f76 0x1132565c6bf0a32 0x24d44ab4bc7818e 0xb724abc34f0296)))) (q (q (q (w 0x15f41b44bc98192 0x179a5e5c5f50be2 0x1c4ab4bcd8b4a 0xb0c3b949578016) (w 0x1f9c5e28834979f 0x2a1c4004bd18c1e 0x176c41084770906 0x8ac1914a8791a2)) (q (w 0x7941e68b6297a7 0x234e469884e83cb 0x25da5eac5810be5 0x260a4bbc9d503d2) (w 0x12042ea4bd790aa 0x2f6e0708a7e97b3 0xd645518b230851 0xa5614a823a9647))) (q (q (w 0xc4a53fc0ef14fd 0x101c1ee4bdd83f2 0x117c22d85290052 0x10c316861c8a53) (w 0x2f7e0ee83008c5b 0x270a5f0c109064d 0x3941894be38312 0x2f9e21d800e97cb)) (q (w 0x10a25f4c1f70416 0x2f241804beb81c2 0xec60d183b09793 0x17b25f6c5750bcd) (w 0x17b225dc5730976 0xf8c23245738ae6 0xdc61b883a288cb 0xdc25f5c36517d5))))) (q (q (q (q (w 0x2ce25f7c60f057e 0xf1c4e64b3985ca 0x206c2be878a97e3 0x16942d58b0497e7) (w 0x16ac55c83aa97eb 0x116c01388929573 0x30c5a5889897ef 0x11a411f4b4b8b56)) (q (w 0x15c455544698b56 0x276c0934aab8b4e 0x19a433386470c46 0x2a5a4edc5ab05fa) (w 0x215c17e4bf9910a 0x169c2d581e30ade 0x77415d846897f7 0x2ffe246883897fb))) (q (q (w 0x116c05d83c31209 0x24162d385ab08b2 0x300604f80a504a9 0x172601c4850ff1) (w 0x1762858971134e 0x301622c802708b5 0x2fc2603c353115d 0x155402e4c09910a)) (q (w 0x302e00e83dc80bb 0x2a5a4d9c9711365 0x1d62604c4851812 0x11ba606c4c10992) (w 0x31c5fd4c0f895a 0x1d943de87b717f7 0x304e27286029823 0x30560b384a902dd)))) (q (q (q (w 0xbe2511c2f31445 0x20bc42bc1e310ae 0x16ac2f988d50ac6 0x10dc5ff4c178b4e) (w 0x305a60cc4cd17ff 0x4642364c1786ba 0x306e17a87028233 0x2c7a60ec367115d)) (q (w 0xe8a60fc4cb0872 0x1a5434285a1156a 0x2d7a610c667108e 0x16942d588430dd6) (w 0x1bd405d888896bf 0x139423648898d82 0x257a612c4371847 0x28e207ec4df01fa))) (q (q (w 0x137c4af85ff1302 0x12145f84981806e 0x77415c8468890b 0x16ac3068b0497e3) (w 0x2dc2584b058b4a 0x142c0fe8530984f 0x20a4267875e9853 0x203c26787549857)) (q (w 0x203c2428822899f 0x16a42d5880f17f2 0x2dce5b9890697f3 0x28225fdcbfb102d) (w 0x18344fa4c2d9082 0xdc2384c2f8b4a 0x2bc44e94c318066 0x277a619c5c51042))))))) (q (q (q (q (q (q (w 0x142c5014c35890e 0x2ec44985c113b6 0x1c9426588ad180a 0x122c21b89d313c2) (w 0x176a4edc5c51042 0x276c41a8a038c16 0xfc0908a630fd2 0x276e4148c331002)) (q (w 0x1dec4ed8c35102d 0x131441c49db8fd2 0xf946124c338872 0x276c4a58c37891a) (w 0x26ea61cc5c3104a 0x1f843fc8c3b8c1e 0x170c4124c399872 0x73c2b1886a987b))) (q (q (w 0x154c28589a10a5a 0x289a296c5a50b56 0x3b422f486b8176 0xbbc178869907b2) (w 0x176a076c7b30ea6 0xf542304a2794c2 0x2c0610b8b00987f 0x31063f08c35101d)) (q (w 0x30643ad4c399872 0x1d542678c2c8eb7 0x198c5b48033072e 0x124426f83e514ae) (w 0x57c0794c1992be 0x30142fa84f9015a 0x122c26588ad08de 0x26ea0afc4df086e)))) (q (q (q (w 0x57c3f388ad8c12 0x122c33183e50fb2 0x170c3f2812105ee 0x30b62e287df09be) (w 0x15f42158ac70b39 0x1a542f884fb0ac6 0x4ac33384b30312 0x2acc3f18a97145e)) (q (w 0x161457887d9007e 0x170c3f285ab0bfe 0x31c2e287df09be 0x25422cecc2d0fba) (w 0x28ac3f3495185da 0x276c4ef859d185b 0x2c4c40f459d9872 0x2ae2418c8151062))) (q (q (w 0x1e2c0ee8bf10246 0x2fc64068757183a 0x2fc460c815f1025 0xbdc1618b4b1062) (w 0x11dc2e285c30242 0x1fda418c5cf090e 0x20c43fa87ff02be 0x121c2e2812105ee)) (q (w 0x2fd440d48318912 0x203440e852d17e3 0x20aa60cc5c50b86 0x2d2c50388130eb6) (w 0x11dc2e18c1917ea 0x167441885cf090e 0x17023adc9db1872 0x1d4c28584cd01da))))) (q (q (q (q (w 0x10dc5fa8b4b0ff6 0x1d6c3fa87f70ffa 0x170c61c89db1062 0x122424385c70b8a) (w 0x1f62076c59d0b9e 0x1f943ef87dd1626 0x11dc243848901da 0x170c61c89db0b3a)) (q (w 0x182c4dd40ed8b8a 0x4840af87790b3b 0x1ddc3b5876905ee 0x1dc426f848b0cc6) (w 0x3b461c89db0b8a 0x2af42598be28b9f 0xe443b3860f145e 0x1da4090895f06de))) (q (q (w 0x17143b885c70eca 0x121c0638c3913b6 0x280c07685cf0ede 0x1da42e7876f090e) (w 0xe1c60940ed81da 0x3b440c85cf8f76 0x1d4e41485c70b8a 0x17ea3adc35f0c81)) (q (w 0x12e434f45fb8ac6 0x1f961af894e8d3f 0x122c2e08bf716a5 0x2a823fec4cb086e) (w 0x1714410855307ca 0x1e4a409c9d30a16 0x200401f8c1717fa 0x2ab2415c8351026)))) (q (q (q (w 0x253e5278831870e 0x276e3e08adf103d 0x2b6c25880b7029d 0x1efc28584c1087a) (w 0x257c1c3838b0702 0x170c3f2894f09be 0x17144ed87e58b8e 0x2412415c82b0b8e)) (q (w 0x241626584370916 0x146425985fb0f25 0x21a44298bc71556 0x121c17e86690cce) (w 0x20844828817018e 0x20d441785c503c6 0x20ac2d485a70b56 0x2da22fdc0ed0ea6))) (q (q (w 0x124427e4aa187ca 0x21bc04487b3085e 0x1ef43db87091566 0x257c1c3838b0712) (w 0xbdc4a784df02be 0x171c4ed85c70242 0x3b441585fb0b8a 0x298c43545fb8ea6)) (q (w 0x3014296845d0966 0xbc417786cd07b2 0x48421b848b0b82 0x20844e9850b13c2) (w 0x222415c6090b8a 0x21ae4dc842f045a 0x57409086091599 0xe7c2fd882b102e)))))) (q (q (q (q (q (w 0x253e07687530356 0x1a7e2d485ab0d3d 0x121c34f894f0ebd 0x1d4c4158817018e) (w 0xf944ad469f8bf6 0x21bc49b482b8aa6 0x122c618895f0712 0xe1c52787b7086e)) (q (w 0x28aa4a7c5c7155a 0x1a7c4a7895b890e 0x1a7e2fd80ed0ea6 0x13d40c4842b0251) (w 0x2004531803f09f2 0x11bc1f083e501fe 0x10dc24584d91332 0x171441089d30242))) (q (q (w 0x20bc5fd85fa8253 0x12fc094494f8d3e 0x2ab4094c753129e 0x122c608494f8ea6) (w 0x1c2426f886f09f2 0xe1c1c485c7149e 0x4a434f85fb129e 0x1eda34fc0ed0ea6)) (q (w 0x5745568387097e 0x17ec094869f0b8e 0x4a6076839f0ea6 0x1d941c38aad0ea5) (w 0x3b4094877b0b8e 0x4a61788b0a81db 0x2ae22fdc43f0b81 0x2cd234fc1e9057e)))) (q (q (q (w 0x17023a9c2270252 0x26ec3fc494f8252 0x183c4148c3713b7 0x2ace2e1894b104a) (w 0x142c4ce87530b81 0x2acc3f04abd8aaa 0x14b41f38b349567 0xbc445b811a8a5b)) (q (w 0x89c1c383230652 0x20a40768121149e 0x2e8c09448b79566 0x2b362de82270a9a) (w 0x20a445b85c70b9d 0x171440e45cf9566 0x173c61e481d8b86 0x22de1af8b468b9f))) (q (q (w 0x2fe2559c5cf1881 0xcc46e87f900ba 0x89c1c3832913c6 0x3b409088190f76) (w 0x171c2e285cf1052 0x173e2e188251566 0x10dc2e0850f1381 0x1d7a4e0c4cb0916)) (q (w 0x191c092818d12a6 0x2a5c51786690966 0x270440b80c7090e 0x16ac176832b01fe) (w 0x1c9407682270b9e 0xcaa4a9c5c51042 0x27063fe85bd1382 0x10f425881491795))))) (q (q (q (q (w 0x142c298897109b2 0x2004242882f0aaa 0x21a44e683c315e2 0x2a5c51786690966) (w 0x270440b80c7090e 0xbdc2d485ab12a6 0x1c9407682270b9e 0x31e2e288210fd2)) (q (w 0x143c0078af9163d 0x10dc3fe8c05157a 0x173c07684cb0916 0x5262e288210e4a) (w 0x1554285888f0a95 0x2bc44008485105e 0x205c54b866910d2 0x16a42d580c70292))) (q (q (w 0x208407682270b9e 0x2ab42e740c78b8a 0x6d41b38b9492a7 0x624215842f0752) (w 0x16142fe84f909ea 0x1f7c1b784971182 0x21242b184cb0bea 0xea44dd87f68753)) (q (w 0xbdc0af87df0c1e 0x254c2e285cf0242 0x230661a880c8753 0x15324e0c5c50fbe) (w 0x12442ab83e51516 0x1f7461d87f4945f 0x25c43a985fa9517 0x155428585310406)))) (q (q (q (w 0x1f6424287e3044e 0x21a44e683c3186a 0x2a2c2438a970cd2 0xea44e084df145e) (w 0x16ac06389530732 0x3b411385cf0b52 0xea62458a06818f 0x4841d48a631455)) (q (w 0xea62e288210b9e 0x182c1d4838d102d 0xea606387e9106a 0x16ac617856f1111) (w 0x10e42fdc60b0b4e 0x182c296881b092e 0x222c515452d8b8a 0x14b62e2881f0a5a))) (q (q (w 0x2ec06188b30eb9 0x1d72444c4370916 0x4940c4818d16ba 0x222417d86690c8e) (w 0x3fc2d587ff0912 0x137c245843708de 0x17ec3fd48898b9e 0x10dc55e45fb9376)) (q (w 0x222430585fb1167 0x14b42458c37086e 0x3b411385cf0242 0x30dc45687d88a5b) (w 0x31c29687df0fce 0x152a296c5c50752 0x280a2fdc5510caa 0x48440f880d0c92)))))))) (q (q (q (q (q (q (q (w 0x121c30d46558b8a 0x137c51789df0c37 0x3b411385cf0caa 0x22264ad87e68cab) (w 0xea429686550fba 0x2d437640c7818e 0x28aa05ac437133a 0x1f0433183e514da)) (q (w 0x293c26f815f0916 0xbdc09085cf0b8e 0x2a821d4c0c713c2 0x20dc3bf452d8922) (w 0x27844a9836f1852 0x27341e188470d0a 0x16ac54b866910d2 0x183c07685550b52))) (q (q (w 0x171c3db84870f5e 0x1eca32ac0c70752 0x19543de848515e2 0x1edc54b866910d2) (w 0x31c1d485c7149e 0x31e2e785a90b56 0x173c4e980fd1039 0x31c2e185c70f7e)) (q (w 0xc8c2718594818f 0x89c1c3898d0652 0x278c46e805c81fb 0x16ac60443a9844e) (w 0xea441788010b52 0x1714410872511ba 0x31c4f089d30242 0x5244e943a981da)))) (q (q (q (w 0x5261d4881713c2 0x298c0a48a2b1069 0x27844e9882111ba 0x31c07681210e4a) (w 0x3f452741498b8a 0x1edc60487bc81fb 0x16a42d5815f0fca 0x263429687b305ee)) (q (w 0x171c0a480fd09be 0x48407685cf018e 0xea445687c08753 0x137c4c6852d0f66) (w 0x171c076812101fa 0x3b606385cf0292 0x3b440e8adf0f7d 0x31c2e185c70292))) (q (q (w 0x1b844b440c78b9e 0x3f6063873e81db 0x10c20a4c5a7153d 0x9412743a9813e) (w 0x13458a8139071e 0x14b62aa89a6890b 0x2b345ad838f0265 0x1341138329064e)) (q (w 0x1d1458287408b2b 0x179a2e7c0c70e52 0x68409e4655961a 0x254e02a80888dc3) (w 0x264a370c0550dc1 0x4f24b4cbad1472 0x16ac4bc4047808e 0x136c27e49798b4e))))) (q (q (q (q (w 0x24ce10f89329327 0x269e5d68a391481 0x3b24e0c49b1865 0xad431640ed869e) (w 0x2ae454a809102e2 0x199c34a8623018e 0x16ac17c88470d0a 0xad6161846912f2)) (q (w 0x124c234c43d08dd 0x2604239462d89be 0x2606088849309be 0x16f4536c58d0bf5) (w 0x2a2e11389a70112 0x50409f861704c1 0x16942d58331065e 0x9864ee8148827f))) (q (q (w 0x21924eec3510be5 0x24e417d48658966 0x29f249cc5a90b56 0x29f609b813d021e) (w 0x2ed254bc4e50bfd 0x24f254fc8790982 0x745d74aa18222 0x26604c81689567)) (q (w 0x2220b4ca0b0bcd 0x26e44be8055055a 0x25b2505c50b0aa6 0x25b61dc8603013a) (w 0x11ba56fc8551555 0x89c3c04af189ca 0x248e08689229617 0x2004586ca77102d)))) (q (q (q (w 0x1c944f088130ffa 0x1ff641485c51042 0xf5c027886b150d 0x295c007881709c2) (w 0x444392882b15f2 0x1d1c2e2882113c2 0x263a409c60f018e 0x1364237482b87b2)) (q (w 0x20045868111086e 0x1fa430788291026 0x1714410811115da 0x204e4f080c70e8e) (w 0x85c09a80bb1489 0x16fc007832b009e 0x120c40086b515f2 0x176c4148905102e))) (q (q (w 0x20bc5fa81e3106a 0x1c942d582c31026 0x44457687e90c1e 0x31c3a385c51042) (w 0x89c194481393c2 0x2a1e2498828931f 0x4444c7877b1026 0x1d1c2e2882113c2)) (q (w 0x4a41934813818e 0x89c58a8a21161b 0x10dc5af4a218ef6 0x17a42ed8449102e) (w 0x1a0c42186eb05f6 0x16ac3fe8835152a 0x183c2e288210b4a 0x2c3459a47fd8fd2)))))) (q (q (q (q (q (w 0x1dec1138b15161b 0x2784088850b0ffa 0x31c3a385c51042 0x1aea3fec81306de) (w 0x16ec4478551162a 0x200435a83e515f2 0x20d448288170906 0x4445fa81e30bb6)) (q (w 0x1d1c2e2882113c2 0x20bc414860f018e 0x278408887fd1442 0x31c3a385c51042) (w 0x1d1c54388130fd2 0x1ff62e28821018e 0x165611385951619 0x35c09486bb064d))) (q (q (w 0x20844f081110dee 0x1adc26948138b8a 0x182408346b7870a 0x2ff43c98abf106a) (w 0x4ec01c839f0e4a 0x2c5409b8813102e 0x27842e288210222 0x17c04e80c70e8e)) (q (w 0x8d409d87251416 0x44458a88290d6e 0x1d1c2e288210ffa 0x254a083c9e1018e) (w 0x52410b88011202 0x199c31188530476 0x41c41781e305fa 0x1c942d588290d6e)))) (q (q (q (w 0x205c05d813b0072 0x44458a81371026 0x27843fe85c51042 0x61a083c0c70e8e) (w 0x41c3bd898f00a6 0x208408887250276 0x31c3a387fd0b8a 0x17144108a8713c2)) (q (w 0x204a083c0c70e8e 0x3014409418781ce 0x10dc23784ef08b6 0x171441089e10222) (w 0xbf624189de8477 0x26e4400823b102e 0x8b43f485c51042 0x20a44f0872510f2))) (q (q (w 0x8ee0638747020e 0x11bc277818708c1 0x20844f08111086e 0xabc19541878b8a) (w 0xf942dd85bf0aa2 0x205c1e388010d6a 0x78c4bc83c3030e 0x21e4116823b105e)) (q (w 0x278408887251052 0x31c3a385c51042 0x8b44804187820e 0x2a1c0c3423b90ee) (w 0x208408881070476 0x31c3a387250b8a 0x7ec3c9418793c2 0x20bc026869f049e))))) (q (q (q (q (w 0xbbc4d9860f0d9a 0x263c4f18327071e 0x1fa40c3877b044e 0x44408381890476) (w 0x27843a387251042 0x2f4a083c5c5018e 0x30120c3c6fd0252 0x2a541b78187097e)) (q (w 0x137c23781150cc6 0x2d7c34185c70e5e 0x3f40af87450c16 0x1cf421b82f7020e) (w 0x1ccc39d80c70b8a 0x151c2ff4187818e 0x11bc23985bf064e 0x3f426f85c70e5e))) (q (q (w 0x31c2e2873d020e 0x22402586fc8657 0x21ac116822b0826 0xcc1f285531372) (w 0x1cda2a3c117022a 0x183c195854714ee 0x171c39785c50e7a 0x1ccc0c380fd018e)) (q (w 0x2c041914187818e 0x260c398839105da 0x1ccc08386270cae 0xcae06385c70e5e) (w 0xad61e6860f0569 0x1ccc37c87390292 0x29ac19586c50a36 0x169c0c38741046a)))) (q (q (q (w 0x57c2e74149818e 0x61c07e81490e76 0x31c17b87330e7a 0x52611a81070b8a) (w 0x20ac285894f0ded 0x171c3dd8187886e 0xcae4a5880f0292 0x277a28dc43d1309)) (q (w 0x252c0a4851b0d5e 0x1f842e387bb0656 0x203c21b8af08657 0x171c3dd81070222) (w 0x4fa2a3c94b0292 0xad209fc69306de 0xad60f18979078e 0xcac40387191046))) (q (q (w 0x2ae2195c7e10a8e 0x77449b860f0312 0x144c2be8bf3172a 0xcac08388490b8a) (w 0x151c42b881a8a8f 0x169c2d588490ac6 0x264a2a3c32b0b8a 0x2ae461081890856)) (q (w 0x183c08385ab05f2 0x120c49c45cf8586 0x1d5c3fb83c3019a 0x23541b38ad90a66) (w 0x73c0ee878b17e6 0x1714289850b0b9e 0x173c15a881a8b9f 0x1c544028547101a))))))) (q (q (q (q (q (q (w 0x11a215ac32b0b8a 0xcc54f454789be 0x137c2ff858d0a8e 0xcac0a48107056a) (w 0xbbc1788850856b 0x136c21c882b0b82 0x171452781070a16 0x151e30585c517e2)) (q (w 0x153c2a5822d1411 0x2ae430985a08a9f 0x1c542c282c3152a 0x199c34a86230b8a) (w 0x16ac17c88470d0a 0x142c2a9854e8b43 0x173e53b87f68a9f 0x12cc25a85a10a9e))) (q (q (w 0xbe442386ef0bd2 0x1bcc52781070b8a 0x153e2d285ab0c16 0x280421584db09ed) (w 0xb0c56c85a50ac6 0x173c26181a50c16 0x694083854f039e 0x151c40686f30eae)) (q (w 0x17142d285ab0c16 0x171440f860b17e2 0xb0c50d8a948a8f 0x199c42386230d0a) (w 0x153e30785ab05f2 0x158c06f83db0a65 0x10ac1d48a01026a 0x16862d281a509ee)))) (q (q (q (w 0x158c07d80270a65 0x10ac1d48a01026a 0xea62d085a509ee 0x16862c683970c0d) (w 0xb0c54a88650751 0x183c17b85a5102a 0x120c2f487fe8753 0x1bac17d85db0892)) (q (w 0x16942d586831086 0x9fc1b783a9152a 0x153c0e785a110f2 0x11cc2df80370c1e) (w 0x4440c3851b08de 0x41c2a38b9709be 0x12fc25841878a16 0x288c2e08b21029e))) (q (q (w 0x20ac08786ed04ff 0x2e5c26f84371122 0xea62e3850b020e 0xea4224ca770f6d) (w 0x1f043058a070f66 0xad41958547030e 0x1fea0c3c5c70292 0x153c0f1881105fa)) (q (w 0x11bc52b85bf086e 0x41c2a384df0222 0x1f0458287bc8753 0x171c15a81870752) (w 0x11a20c3c32b0292 0x1f7c3d784df0222 0x17140a4832b030e 0x1f7a0a4c1070b8e))))) (q (q (q (q (w 0x52423b85c513be 0xad623b85da830f 0xde2195c60f0292 0x182c41343a9853a) (w 0xcae19587e088d3 0xcac24989df0e65 0x31c0a48477030e 0xe1c2f58b728293)) (q (w 0xcae0138530830f 0x291407d81cf0f1e 0x85c29f80bb091e 0x4cc09d85bd05e2) (w 0x27408883250652 0x21dc1dc82b105aa 0x61c2f5835d06be 0xbdc2d58387120e))) (q (q (w 0x41c0a48b8d046a 0x31c39f894b0f76 0xd6c3ae42d58b8e 0x37c35c451b8f22) (w 0x27e4522836d03ba 0xac409984e90176 0xed41dc896d0c06 0x8ec1788217045a)) (q (w 0x2a841928aed0652 0x16ac1c385eb0222 0x1cfc0a4810705ee 0x171416a8819018e) (w 0x1e2a11dc5c70f76 0x17ac55f82f915be 0x1cf440d81b103c6 0x31c2d5838712be)))) (q (q (q (w 0x8ec08387e50b8a 0x130427c42d58292 0x1cbc26f84930362 0x171c06382d5149e) (w 0xb560a481070476 0x52408388310475 0x57449b87b689d3 0x1f0424981b112b2)) (q (w 0x171c0638a4f0e5e 0x524083823b073e 0x23c20a4c4e905aa 0x2e543c5857103d2) (w 0x14b433b85851036 0x16f436f8a8b0bf6 0xc8c5728109021a 0x41c2d3898f0bd6))) (q (q (w 0x17140a48771044e 0xac455789828477 0x155c4908255039e 0x1dca16ac22700b2) (w 0x252c0888149131e 0x5243b944e981fa 0x89c29687528a8f 0x2d4433f452d8b7a)) (q (w 0x153e088848f0dee 0x25e433b81e90f19 0x208c00183c71472 0x41c40787f90e06) (w 0x2614296854f044e 0x278c19385bf05de 0x4442748547044e 0x265a07ec0fd1296)))))) (q (q (q (q (q (w 0x12541f284e989ca 0x171c07e87ba8a5b 0x171411d873c81fb 0x444316423b818e) (w 0x171406387290ee2 0x151e07e8149020e 0xf9c59a8499183d 0xdbc1c88a3f05aa)) (q (w 0x183c063873d0476 0x17142a382270fbe 0x20322a7c10701fa 0xb543fb854f14ee) (w 0x3f40838391147e 0x31c39e823b06de 0x17142a387df0c1e 0x6ec0a980d08a9f))) (q (q (w 0x219c4c181eb0156 0x1afc198832f074a 0x120c13286890c4e 0x28ac37486f50dde) (w 0x206c2a7881f185e 0xb541f387f7166a 0x8ec1b78391147e 0x169c2d285ab0c1e)) (q (w 0x31c39e8547044e 0x17143ef87eb0e2a 0x2a2a055c10701fa 0x263c4d485eb021a) (w 0x31c39e80ab070e 0x2ae2a381070b8a 0x22cc068ca770e75 0x41c26f8a2f0e6e)))) (q (q (q (w 0x151c11380fd0156 0x54e06387330c1e 0x1cdc17b815f01a1 0x2ac08384df145e) (w 0x31c2a3822701fa 0x181c492813e81a3 0x133416285850e4e 0xfc42308a01160e)) (q (w 0x2ec0ed83c3078a 0xbec17c81eb0a2e 0x99431386bf0e76 0x1bd437784770906) (w 0x15bc6178a2b0dd2 0x54c3a080d10e8a 0x169c2d285ab0c1e 0x1cdc37c87350e72))) (q (q (w 0x2ac08384df145e 0x1ccc2a3822701fa 0x2ac26f898d018e 0x28f2068c10701fa) (w 0x137c06881110926 0x41c2a382270156 0x43c13f40ab81fa 0x171c21b8891016a)) (q (w 0x293c2498b9709be 0x3f4224850b0aaa 0x5243b2852d0f66 0x41c52780c70e5e) (w 0x171c05587af0c1e 0x2ec1e18b36816b 0x189c35f82fb0a2e 0x15bc61786f50dde))))) (q (w 0x16ac21b863f0f82 0x14b407e84930b4e 0x41c52780c70e5e 0x171c05a87bd0f5e) (w 0x1ecc30784490156 0x293c063872f0a5a 0x171c05587af020e 0x16b)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089733908562725355524),(32,9740061028098951421956),(33,9740205143287027277828),(34,9740205152083120300036),(35,7969714099905478402181),(36,8560158537849054044293),(40,8449545644995675234437),(45,756688309946753156),(46,69823915592343439161884818),(47,900812294115631236),(61,1582216129874555527191914881269764),(73,13577380159482920968209),(76,66497450946868960168149137),(85,127005874905141),(90,127006478884917),(94,1387137825643929619),(99,7986389017),(118,544750141319921844904694808710),(123,954862087519273109),(126,127008626368565),(131,139653479850037),(140,534855084482612888824553070738),(141,963857191877664914),(142,963870386419859607),(143,963870386419851410),(148,109413689352324),(149,26598323611591230288461832),(163,855787295844049043),(164,127001579397161),(166,842262201163104388),(174,995364242830393397),(178,7822230225905956069522),(180,38690238463185095924400164),(186,797232802361991302),(189,1004400035360940166),(190,117658147291287),(193,1711438235534450733),(195,140200686092471),(202,783714856385847430),(211,869290396399935622),(226,11544125607),(227,124258908168355),(232,10920720216006859235363),(233,119988322805682997972582406),(234,1603340847750127651),(240,842272648067260569),(242,13134644785965663854597),(263,1026919682631073957),(266,869298094726373530),(269,11437512782895236112425),(279,1076460377775333538),(280,1035923583082487970),(281,1035927981531652258),(304,10957901963670172803108),(306,3383611),(309,12483649703),(311,1024118),(322,855787295844155549),(327,105565331128384),(330,10920693193859070722056),(333,7464243679437673132342718285201424),(336,869298092914172041),(337,8154307660125314269316),(338,17114194087),(339,5152291646260583634121076054982819),(345,11806492703664504168489),(346,1777792),(347,7707625157974313791026465851293702),(366,14647012061241271173124),(369,119988322832710093093519364),(382,5704851521),(396,11437512784544503603222),(397,2393542227302386202213211216969736),(405,8560320698771720806533),(414,100065961246871),(440,11806492703664504234032),(441,12544182333624451440660),(443,1806001729926955074),(444,193137688850243785514731831302),(446,7121289991997915218074),(447,869299743993495686),(454,8590630937),(455,105015240040582),(462,8389574721),(468,274846265099387898051130687494),(472,7121298999746992775321),(475,131403183644834),(479,1531274456747122755),(484,534854781218009700555769921681),(487,11953868503918762827780),(488,11953940561512800755716),(499,14362935495),(500,15436677319),(501,15436792007),(506,2616723025365134448220190074806342),(507,534836342184368728903346888740),(519,7261949424761281316156492445171734),(525,1837526927318548546),(529,202318730092592),(532,103366375415956),(534,1513254010118275088),(547,13134536690778379681813),(562,846786653983331405525146026057),(564,138553498542145),(570,631421359313133768743383916711),(574,12617996332616766644249),(578,534847829414918055874192785541),(591,1024055),(594,864774699929477184),(595,58337054131054968615149713),(605,1711438235534204957),(606,32039965692530637859733532),(615,1139532215987372060),(617,968378385771675807),(619,27381194782),(628,140202229817542),(630,4612172462718655569956),(633,7969961814378463568008),(650,6247608613620005558655665041539092),(653,9298028311789867204636),(660,8597173647378755133588),(661,626466878999102131233380147348),(662,1148544913002537113),(667,309521885785499997353873580077),(668,13208400242012121243686),(688,1039906509222196338817910661165),(690,208915800236139),(694,1048679),(697,1711438235534327885),(707,123158188269693),(709,1648378493627318318),(714,574474002143932229797817794694),(718,68724376215577),(719,941344691298836612),(732,15532708014095745040434),(748,7919566913),(757,12752183431),(765,8781690634858845773990),(776,14351864145614343290884),(778,14499438098204019703812),(779,14647012050793696116740),(780,67701543152012896275398660),(781,116561655046169),(782,14610172612439680614406),(783,15089787958356128956422),(784,1391681011112968228),(785,3481897),(786,3514653),(787,3547445),(791,3350793),(792,1139510223473844393),(793,3350797),(794,815249400431583365),(795,14462598659850004201478),(796,3481959),(797,14794640053176776130566),(798,8707732492637753811089),(800,16980082845),(801,463926290647719977),(803,3514649),(804,117657945448533),(805,193132549993065123368197554182),(807,31132238197548901296578568),(809,3449129),(810,4722929499900658679856),(811,3547433),(812,3416365),(814,3481901),(815,3547437),(817,999917878962200774),(818,9408884439714182324393),(821,123159665344601),(822,103367511405016791560798230),(824,316950432973813390959104466969),(827,779215655408902277),(828,3416379),(829,13134658300613910790180),(830,103366643851428),(831,109412279795844),(832,2629943),(836,3547457),(837,3219781),(838,1769972932907991106),(839,3252549),(841,837725059920863261),(842,3481969),(843,99517815881786),(844,900808995714924616),(845,1783483731790102594),(846,855784546461098147),(848,1148524020133937302),(852,3416405),(853,3449173),(854,267425577478563626761878913092),(855,123158724812885),(856,3383639),(858,9371914378826547929207),(860,774708206148550700),(861,1144006124372000887),(862,3416421),(863,3449189),(864,4381527900319562726113042032795746),(867,3383655),(868,756693807639068712),(870,139648849559684),(872,968378385771675795),(876,1026909785281298532),(877,729668911339962396),(879,963859390498111574),(880,7969898749689559416977),(881,954852191243370580),(882,810737003167514676),(883,864780198695960640),(885,3416445),(886,819744202422255670),(891,968391031162069145),(894,729666712316706840),(896,1134996176338190460),(897,123156175143044),(901,855784545655709849),(905,31132238197548901095252000),(910,11437512784544503603238),(935,855787295844221085),(941,16980123805),(955,905332937783697448),(960,58337423101966889293914246),(1001,792726454156722215),(1038,15436791927),(1045,8449581680390569140357),(1048,140202833617079),(1051,1441222253865320493),(1052,8449599696438547857609),(1053,8449617713036147703897),(1054,123159665246297),(1055,815244452360765574),(1056,1013405584475791494),(1057,3416373),(1058,1711438235534458939),(1060,139104060448981),(1061,262466865186185459019685085188),(1062,864796144299327633),(1063,169328482099220),(1064,999888187517075542),(1065,3481957),(1066,2924853),(1068,38688024520593040350642184),(1069,1026915284316102803),(1070,3383607),(1071,990909029164671124),(1072,15168061587),(1073,38690238463185093508186160),(1076,3514709),(1078,1387164214258737193),(1079,1013416030708703366),(1080,7379458817544633778200),(1081,1387164214124494893),(1082,8389320789),(1083,869290396399902854),(1085,14020102025496744124445),(1086,70126147164364328548991108),(1087,8560320691077555454115),(1088,963880277393449032),(1089,990910679572750483),(1090,2793781),(1091,3121467),(1092,1135012664918409241),(1093,117661167190105),(1094,15168348338),(1097,100617327526020),(1098,959366237305086086),(1099,1031423831544316038),(1100,11806492703663296061465),(1101,139100369035427),(1102,1071983720276500646),(1103,124259109585043),(1104,855784546460967059),(1105,544758907139085341769740632196),(1106,117110606307475),(1107,3121521),(1108,972895731307823254),(1109,1715941831134806048),(1110,8389206041),(1111,139102516641949),(1112,16980287676),(1114,963870936913961112),(1115,9334921796641772249222),(1116,262466865186185465617560240134),(1117,125357748953253),(1118,125908175700131),(1119,8449514108801221181593),(1120,963886874261725209),(1121,107606942218116409842016276),(1122,139102986444981),(1123,837758600931737658),(1124,7859114700806403817619),(1125,567045152502920110435027959940),(1126,954858789118541908),(1127,8590647381),(1128,5839167553),(1129,176475307679764),(1131,7121258459103539544200),(1132,103366240968851),(1133,7859128224799693914259),(1134,69823399088026170202333318),(1135,14020102025498287841309),(1136,102762421305910970848714772),(1137,1531271707766587412),(1138,139103590424749),(1139,120960776315028),(1140,125906699329699),(1141,9408708775686597656730),(1142,103366241099939),(1143,574473093641755076055350182020),(1145,869292046204256390),(1146,316950433490412276672071237644),(1147,3800484171886946000916),(1148,8560158545546373832840),(1149,100616656674966),(1150,824256599149428880),(1151,574474001664461016664517189785),(1153,869295345141883030),(1155,140203706032311),(1156,107602884474902175663259684),(1157,1387138925356941332),(1158,8560320698775009566884),(1159,38690238463185095924400196),(1160,1603340847750209572),(1161,1711438235534327867),(1162,1008908575474966583),(1163,972894630654935187),(1164,8523368657784919367830),(1165,139102516633773),(1166,140200484544671),(1167,122060555853971),(1168,8560329682331811217544),(1169,1148518522240098457),(1171,6936791021115491508372),(1172,1139510223138218132),(1173,139102986444973),(1174,544758907139085297784979890212),(1175,1048631),(1176,8781690628810659405990),(1177,8560320675132556468360),(1178,102816350781572),(1179,1148541614534860960),(1181,6752269531134546804870),(1182,106115422937238),(1183,1044931881915932808),(1184,1148524020670529670),(1185,9408708771837367287942),(1186,88521223381056),(1187,139102986444957),(1188,139102516682909),(1190,139102986346653),(1192,140200283398294),(1193,7416374830838089588870),(1194,6530926617748053295238),(1195,102815948365981),(1196,9408852908468806017184),(1197,8389304345),(1198,8449410519962276364451),(1199,140202833797310),(1200,1148522920890466438),(1201,10805829785),(1202,8590655543),(1203,1031423832416919700),(1204,9408879909723054481552),(1205,120960373481631),(1207,855787295844180131),(1208,8523427179288354660498),(1209,309521886043754414385807376404),(1210,1076487866035806344),(1211,463926290513543213),(1213,860289793879400594),(1214,8781695141208057897161),(1215,1031434827398979717),(1216,9408875429215654568089),(1217,169328750534692),(1218,8523364151435908800665),(1219,1076457628526428294),(1220,1277980),(1221,8560248627436069265541),(1222,140202632290487),(1223,1040435979809530006),(1224,120960776315076),(1226,712789),(1228,123709555400902),(1229,1387141124380139545),(1230,8560320698775009304709),(1231,124259244089522),(1232,1040457422299799716),(1233,120960574849172),(1234,139102516707476),(1235,9408663734191557648528),(1236,869299193029795985),(1237,1387155418031357977),(1238,10920936392637465042980),(1239,114861087521699731826581540),(1240,562985691509088301),(1242,8389328951),(1243,11437445230550093021225),(1244,1040457422434017446),(1245,8590532633),(1246,968374537145335961),(1247,574473397570472579473670979748),(1248,1139536614101950617),(1249,544757697216952384430357348476),(1250,8560320698774203957381),(1251,53198971810228306418278551),(1252,7919542345),(1253,6912909385),(1254,102761941677051505598177305),(1255,8707903660214080315556),(1256,968378385771675801),(1257,17047535735),(1258,1603338098971156525),(1259,13134568224771998818340),(1260,7969961829224420925593),(1261,123158725132313),(1262,139104060137645),(1263,720961),(1264,17047142519),(1265,118209782268051),(1266,454910296507842580),(1267,8449455562006669402260),(1268,1031427680909017257),(1269,720983),(1270,1040435979809603753),(1271,959370086871089309),(1272,869298094390616118),(1273,959370086871089305),(1274,1711438235534573669),(1275,1031430429688086701),(1276,869292046472691846),(1277,108203214751035350118375462),(1278,11437373172956055093273),(1279,4722929492202869096496),(1281,8389328961),(1282,121510532145350),(1284,631417430230437543553942159494),(1286,56826413396900891879309452),(1287,972894630655189140),(1288,7969952814327443783828),(1289,65289853454974268908798100),(1290,139103120826522),(1291,990910129817329812),(1292,11437512780696078565398),(1294,10920927384338698674184),(1295,1139516821348917417),(1298,8590655575),(1299,123158725329024),(1300,8389574744),(1301,1024088),(1302,309521885453440587979123171348),(1304,104466155495574),(1305,7822230223157177032839),(1306,58337570675921678262050950),(1307,6752228991040648011912),(1308,1148522920622030982),(1309,8389328983),(1312,57430728741759516167766150),(1313,999917878961709203),(1315,17047142528),(1316,720951),(1317,9408708775136103604384),(1318,70376663720009),(1319,14362787959),(1320,62870636635070970534658181),(1321,140200014782623),(1322,123155503587413),(1323,8523395679932774949014),(1324,15033876605),(1325,1148520721598988442),(1326,1044928033423917201),(1327,68725181587511),(1328,123158725328985),(1329,139651399745625),(1330,8590778456),(1331,123158255886519),(1332,7969898756287098986644),(1334,77077544414125838975705254),(1335,106115691372688),(1336,8191327264457341984921),(1337,4353710854812477866004),(1338,123159664853081),(1339,8590630985),(1340,7895936130260004798553),(1341,76170739197792748142100620),(1342,534855083154316699033710788742),(1343,959372835784401053),(1344,117659959255191),(1345,797232803100295327),(1346,13577380158381530390569),(1348,11806492703664705478697),(1350,71939646596774211337511113),(1351,56826192017950459277180956),(1352,9297974263098257735804),(1353,103366241132707),(1354,1441222253865320489),(1355,17114710231),(1356,262473816583466763872196771846),(1357,10920801280799883427865),(1358,115460667646115),(1361,103366375415972),(1362,1035932928931324066),(1363,1008892082800304153),(1364,7896030720147173081237),(1365,1603346895064113193),(1366,17114603710),(1368,7121289989798757662854),(1369,564565947767651436615836008585),(1370,17113669695),(1371,13577952126531201916976),(1373,3023157),(1374,8523427203480563409065),(1375,9334921796642040709254),(1376,846776247359012997),(1377,1008905833407086636),(1378,1333091880732508165),(1379,105564659392553),(1380,100067638698036),(1381,1896084169848299556),(1382,8560329682332482404521),(1383,1148524020133961894),(1384,8276064954694311554513083642109972),(1385,103366240927781),(1386,77077138540719120572923988),(1387,1148524020469522592),(1388,1062976521022021796),(1389,15168364722),(1390,774711499246936104),(1392,819754649997312054),(1393,1071984270166646947),(1394,104465886945443),(1395,1603340848153272388),(1396,1040454672580264008),(1397,140202833797183),(1399,100065759723544),(1401,316950432235930107864447950873),(1402,15168086163),(1403,100617461989524),(1404,8523368657784315240595),(1405,4722929499898644897833),(1406,140203705983159),(1407,70126220951332925597876386),(1409,38690238463181247431942185),(1412,1607855444105052268),(1413,69822587350213336656715910),(1415,38690238400125902631862304),(1416,70126147119328882098208916),(1418,972865490711134341),(1419,68916889258320926755848389),(1420,69823436044575708728975513),(1421,100617462005910),(1422,69822587350213885338714246),(1424,1013427026160492697),(1425,626461740068109465145184551058),(1426,102816485318825),(1427,3023169),(1428,1135009372893569078),(1429,69218973125743600217522310),(1430,7859258841836089974932),(1431,1139536614101516421),(1432,1139529467276443796),(1433,990910679572963476),(1436,9335083931726855446697),(1437,1031445275444158665),(1438,1445725856512966704),(1439,16980476117),(1440,13171304057792448725017),(1441,17114644705),(1442,869298093518225553),(1443,7121289989798489202822),(1444,13577380159482451329069),(1446,13134568225872584024105),(1447,7969952822025367265413),(1449,990910679707459780),(1450,534854781217969167059612000392),(1451,869295345544568996),(1452,7221072671868525058069826462589026),(1453,1044928033423794309),(1456,114861087521699731826581572),(1457,1603350193599184932),(1458,8302007727800892956829),(1459,6235720156976914792593),(1461,990910679573217349),(1462,534850549461091679044652630148),(1463,127005875265686),(1464,8560194579840548241553),(1466,869298093987963033),(1467,139102516682933),(1468,13134568224770857803817),(1469,811073),(1470,966721),(1471,972864940955304072),(1472,843864),(1473,7969817686545936883848),(1474,843841),(1475,815246651317002388),(1476,1603372185442639973),(1477,712777),(1478,140203236270255),(1479,869298094726373552),(1480,104466155495590),(1481,954868685662224433),(1482,963875884916981809),(1483,9408852906269715144851),(1484,1144013822497169554),(1485,9371905359531323236517),(1486,8560320671284265549957),(1487,9297974259800998035580),(1488,1040432131183288470),(1490,4722929499900188860452),(1491,1148518522240229545),(1492,1035953272715100322),(1493,99516809453715),(1494,12282380423),(1495,68916741670855888258367620),(1496,7859263334438789087366),(1497,100617260679327),(1499,70126146966182303028650117),(1500,138554371449009),(1501,106115422937254),(1502,316950433490380751474679685132),(1503,1040457421293019305),(1504,1135032457738616877),(1505,8449599694786998206597),(1506,9408708775686597656746),(1508,983017480915911201266231123974),(1510,1711438235534549100),(1511,123156577132593),(1512,76169263453764351060615292),(1514,139103523274924),(1515,196266785415204),(1516,70376663736345),(1517,869295345544437913),(1518,846776247359185044),(1519,1387137825308483604),(1520,824256599484997779),(1522,846776246755074181),(1523,959382729979379844),(1524,8449568168490229342342),(1525,1139511323186667673),(1526,1711438235534573613),(1527,1441187618846335021),(1535,1031445275377049801),(1536,1044950023857815697),(1537,1008916273667153945),(1538,990910679573217413),(1539,139102516633757),(1541,125357748953225),(1542,16980353052),(1543,972895731106144406),(1545,17114521790),(1546,846764701413179532),(1549,1008909132882002052),(1550,139102516519069),(1553,1148536666665402566),(1554,1148536666665427142),(1555,999920077649633427),(1557,139654957080604),(1558,138551350722624),(1559,1711436585864306753),(1560,118761685926023),(1562,5704785945),(1565,4899479577),(1567,8117540287063193190533)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2442044,get4 s2442044 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2442044 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdb43768221094d 0x3460b184cb01ce 0x1edc0ae84c10f81 0x29f41dd838101a2) (w 0x10c404082d31352 0xe7c0d8895909fa 0x124c2968b97016a 0x1cbc3b2870909be)) (q (w 0x52407e80ab149e 0x171c06382f7020e 0x1efc4c088248157 0x2ac40e89d30e86) (w 0x2ae06385c30b8e 0x7bc15340b58f56 0x31e11382e50a1e 0x10fc08a8c0f0171))) (q (q (w 0x13240b540d185e2 0x41e06a86e281fb 0x4cc09fc01b00bd 0xbe20a4c07f02f2) (w 0x18720a9c1d31792 0xc3a0afc18b031e 0xae41d5416b8292 0x74e10287028377)) (q (w 0x76e06a80e50dcd 0x192a0f5c03112a5 0x2a9458d423b8122 0x82c0fb870284ff) (w 0x17ac49d8328858b 0x14c0d0813285ab 0x1126072830e878b 0x129e0f781ff0dbd)))) (q (q (q (w 0x13260f781ff0dc5 0x14b60f781ff0dcd 0x151e06f80d30e05 0x153e0f781ff0e05) (w 0x93c16382cf0111 0x4a44ec42c783da 0xb0430e41298b7e 0x4dc04d88fc8583)) (q (w 0x168608882cf8272 0x2f22e7c34d0615 0x23f205ec15305be 0x224c084813b0146) (w 0x104c20883d7001e 0x54e02c85591266 0x10422f4c0310271 0x164309c3d30ab2))) (q (q (w 0x15544b889208c5b 0x42409c463f844e 0xcd40e6464b81aa 0x87c572850d054e) (w 0xcc0f7800e854f 0x3a409c830f0c6a 0x8045f38bae866b 0xc4074830f03de)) (q (w 0xcd2018c059009a 0x1a7e17280310c96 0x1ade5d7802908b9 0x1bce10581f70d91) (w 0x15342a481bd045d 0x3f60a580fc845f 0x213a011c02307b9 0x234c1d24727819a))))) (q (q (q (q (w 0x14e610e85388e87 0x21820f0c2e703c1 0x43c23942f585ea 0x1d5e0728ac08ea7) (w 0x17023aec04f0055 0x74c189478f85e6 0x7bc0ff86ec83a7 0x7ec0f686ec8f7f)) (q (w 0x3f61a980fc8fcb 0x236437184c917c9 0x2c5c5a947fd91da 0xc601883349027) (w 0x14c219ac1610279 0x10e4598481d8aaa 0x215e46c8702908f 0x218617580d5061d))) (q (q (w 0x153c18948658e06 0x21ae2de830e90cf 0x189c1d580bd0581 0x39c46542c18d12) (w 0x223e5f4845c90f3 0x2682448c3d31426 0x1b32447c3d3111e 0x23b446c8b9917ca)) (q (w 0x22ce10583129127 0x3845c348d381ca 0xf4634583d091ab 0x1a2e0f781ff0df9) (w 0x1ea318c2e50c61 0x454237407b8022 0x81c18548f1887e 0xb9c2e749018692)))) (q (q (q (w 0x228617288a08b9f 0x1d8410281f30d91 0x7bc0ff86b8920b 0x1bca482c90503f2) (w 0xd2c3a446f38402 0xaf41d349218ece 0xf2c22542bd831e 0x2c245b14925896e)) (q (w 0x3a49cc3c70ade 0x64249dc50f0c6a 0xafc5a44191812a 0x44c0a180b89297) (w 0x44e05d85a08173 0x50e1de83c10a2d 0x11e4427888511c1 0x8ee016823a877b))) (q (q (w 0xeaa1e0c9e30f15 0x45c0444885831e 0xb0c11e48e18066 0xbe016802f0dfe) (w 0x30606082df05f5 0x2f7216fc2e515c1 0xd6447642fb86aa 0x253e055826e8dff)) (q (w 0xc6238ec0ab0e39 0x6b45b343198156 0x25b61ab89f092a7 0x2d3a4bcc48d1631) (w 0x142c40e49818936 0x2e617880b8903b 0x23fa4c9c60d1529 0x2c16348ff892a)))))) (q (q (q (q (q (w 0x265e05585d6858f 0x2eda4d9c0ab14e5 0x17842b049d98406 0x17863048bd08ac3) (w 0x12122cac5550b29 0x6040a444858006 0x1ee046807a8293 0x5aa4f8c5c517b1)) (q (w 0xbbc153416b8302 0x24061738900854f 0x23fa500c60f125d 0x172c29c48ff8aae) (w 0x15862b385608a73 0x2b2a016c02d00f5 0x7c4153407b8ade 0x1e6c0888a56854f))) (q (q (w 0x21f22b3c7a10f4e 0x72c288432b8656 0x226456e83aa8397 0x4443a24511831a) (w 0x11dc09b45cb903e 0x394105830e90fb 0x11e0738046940f 0xef2505c2ef0dc9)) (q (w 0xa400743bd819a 0xf6407384609427 0x28860738c3e9437 0x156448688791621) (w 0x3014451487987a6 0x216615c88589147 0x1d0e0c680c30e85 0x1c0a511c0c31365)))) (q (q (q (w 0x2162517c0f101ba 0xcf4258485983be 0x28f617089fc867b 0x260a51fc36513dd) (w 0xd843b04a4583c6 0x143c45147618e92 0x645884a6b8b76 0x102c04f805b0036)) (q (w 0x225200cc3d30822 0x8042988b110a1a 0x17e200dc3d30ab2 0xb944e8405b869a) (w 0x1e9c1f287a08bf3 0x29ce23f85d08f4f 0x185c16e81d705f1 0x33c0f3830083af))) (q (q (w 0x15ca0f3c1d7019f 0x12bc2e042dd896a 0x15ce2bd85ec895f 0x180a2bdc29d0b35) (w 0x71419f8617895a 0x18cc3524a878646 0x12d625a85728c67 0x15ce3f587151171)) (q (w 0xce238ac20b0621 0x12ac2e047eb8c2e 0x2a2e0ff8af68957 0x296a2b9c8050ae5) (w 0xaa42c744ad895a 0x245648a87ba8553 0x259252dc6d71295 0xb945d64a958c1e))))) (q (q (q (q (w 0xb940fc830a953f 0x2a964d887649543 0x180a557c3910645 0x5e41cd44e789ce) (w 0x2b06157839a9573 0x2c3a565c585152d 0x2c9c1d14add8ade 0x163a570c59b15bf)) (q (w 0x143456d458f8a6a 0x52e0a5816695db 0xe94340c6810631 0x252c5e0859a95e3) (w 0x1a0441b4b01857e 0x7a45eb89d48d03 0x2c1605181b4906f 0x255652e895504a1))) (q (q (w 0x28524acc48b12b1 0x1840ab4b0789ca 0x15bc40840618966 0x1b4617886d082af) (w 0x1eda584c8a51209 0x182c61a8b0d925e 0x304a588cc35102a 0xdbc4314b138722)) (q (w 0x137c3018b930aea 0x177c3c4860b073e 0x30d440a8b130f96 0x218e5888c35101e) (w 0x2c462e2860b17b1 0x30d440a8863101a 0x2c4e240896490c7 0x63458bcaeb0749)))) (q (q (q (w 0x2c6637a86891312 0x256427a81771609 0x122c26f843708de 0x10dc5b284bf160b) (w 0x62458b4b1f8916 0x133458c4b1792b2 0x2c5e37a8689162e 0x257c2ff82af1081)) (q (w 0x2c3c2598959160a 0x10dc61882bf0aea 0x257e1cf848b09be 0x12cc582c5750bd9) (w 0x2c5c4af818912b2 0x13344ac495f8242 0x1d0c578874b0312 0x137c21b846f01fe))) (q (q (w 0x1dfc3be8aeb0916 0xe7c0908b1f12be 0x1ee424085d88e87 0x218c3a18a4f1402) (w 0x1d2e52785d28e87 0x257e40f84811529 0x48458f8b13103d 0x1d0c3e08863073e)) (q (w 0x3fc5758680952b 0x10dc26f848b08de 0x1f0454a87a912be 0x183c43187430f22) (w 0x1a0423485d28d03 0x1a0634087bb0b8e 0xc8a3a1c47f1701 0x17144fd495f85ca))))))) (q (q (q (q (q (q (w 0x6f40e0832293f7 0x2bae1138ba8952b 0x28404d840704aa 0x2e408a81b90946) (w 0x116c22f800f1192 0x21045d881ff03de 0xc3c0ad8161032a 0xb942148ba7153e)) (q (w 0x19fa08ac0ef14fe 0x56e4d081f70416 0x3bc17288bb061d 0x114c370811a82c3) (w 0xe6451c8327086e 0x3454a81bd153a 0xb945d680ef061e 0x9540be8098832b))) (q (q (w 0x126c2048aeb064e 0x116c2948089091a 0x2e9c08a8bb10172 0x5840ca82111426) (w 0xc341b08bad098e 0x3bc172830f0052 0x149444f8a128053 0x3bc187802903ee)) (q (w 0x131c4d182e5175a 0x11a42ea402981de 0x182c3a54099949e 0x4561128a6c8173) (w 0x1f8c3c181df0ed1 0x65601985e882c3 0x21120dcc577135d 0x1e0c3e284078aee)))) (q (q (q (w 0x2bba204c7e30fce 0x1a043a244538d02 0xd9401484530c16 0x126424780988947) (w 0xa40778baf08ee 0xcd422d40998876 0x10ec04c849b00b2 0x26c4380409981de)) (q (w 0x26446386ed0d72 0x128c108834b0052 0xcd645286ec8133 0x114e014860b08a5) (w 0x236454789b1118d 0xcd40a8845303c2 0x1c0219ac0290132 0x26604c8335114a))) (q (q (w 0xa43408bab0df9 0x2c8438143358132 0x3bc19a8bab061e 0x34453a40998132) (w 0x2c2455140d188ee 0xb1e10f82c6866b 0x14b2229c489132d 0x2f342e944a381ba)) (q (w 0x1ec3778408898f 0x10263f187e70c12 0x2aac2e94525865a 0x1da437785298d7e) (w 0xc242fa85248a5b 0x37437381f703e6 0x1782292c1cf004a 0x14b426345e18bea))))) (q (q (q (q (w 0x16a296c5e10ae2 0x1f1429687e70b02 0x6fc3c187e30a4a 0x7cc184830703ee) (w 0x128c01280dd0dce 0xc1e38682a280b7 0x16c18384c50811 0x1b9c0fb81f3037e)) (q (w 0x940e7830901ba 0x17d426587e080b7 0x70444643078fce 0x10220e1c1c30813) (w 0x174a204c6e70a1a 0x182418344a38156 0xc1e02d87990946 0x1b9c54d81f5158d))) (q (q (w 0x73c07180db0e66 0x9bc3f340db804a 0x1e644a787e683eb 0x175a296c05b0a4b) (w 0x24643ef85e18902 0x125c22c83c31212 0x114c3ec87e10996 0x2c405680ab03fa)) (q (w 0x199c42980d70e66 0x1e6405d81cf0602 0x20e20fec52d00b6 0x17a63f084cb092e) (w 0x1f64340c4890bad 0x14b40fe82130bd2 0x35c39980b10156 0x16c3cc80250dce)))) (q (q (q (w 0x2cfc29241c38386 0x3cc006820d0516 0xc1c02d81c3004a 0x12045ff87de83fb) (w 0x2ac06d85d70fb2 0x1da418086670c46 0x16c3cc81cf0386 0x7f418381630176)) (q (w 0x35c20440db8e66 0x1f8206dc02501b6 0xa2c13787e71092 0xc1c0e180db041e) (w 0x16e02d87990156 0x15c4294865b04e1 0x34426588a281b7 0x259a068c43b08ee))) (q (q (w 0x98c1be41c385ca 0x21ca0fec34f034e 0xf5453c420d85b6 0x116c23084370876) (w 0xba4451421388ee 0x1802138c4370b82 0x1a8a145c3370552 0x15a42f243078d1e)) (q (w 0xb942d0437d8bba 0x149610388d48813 0x8da296c2e9124d 0xd4c3a8456983ba) (w 0xc0416d80c30f8a 0x183c25142f985f2 0x17763d587e90603 0x247c079819d029d)))))) (q (q (q (q (q (w 0x177426d8937142a 0xd8c1a88c1d06ba 0x301442485f50b02 0x132c24b84391072) (w 0x67642a8b4c81e7 0x83e10781bd0bf5 0x177605585c50f41 0x17a624b80f3108d)) (q (w 0x19fa32dc1011445 0x1564316899d03e2 0xadc442462d90f2 0xade2b284bb1172) (w 0xdfa347cb1516d9 0x1b861dd83b3035a 0xf64105886b0a65 0x1bf61c385f88ddb))) (q (q (w 0x1d2e21f810b08e1 0x2092024c2030091 0x20a23a8c6af1232 0x10f4236899909ca) (w 0x60c25a869a9083 0x212628589ce896b 0x215602c855704a5 0x10a2435c36f0631)) (q (w 0x1bac0dc487981de 0x77c0dd86830d7a 0x77c0dc48858c16 0x8ea44fc6eb0d7a) (w 0x8dc11f81710532 0x8ee32b86890746 0xa661a781fd02d9 0x221e19888870bcd)))) (q (q (q (w 0x269a45cc5c70739 0xf1608482f1078a 0x34084827f0649 0xf0c28e427f85ca) (w 0x20cc5a188249177 0x20ce06a8a36904b 0x99a464c57716c1 0x23cc572833714f6)) (q (w 0xe14479426789a6 0xc4a484c3bb076a 0x16f4195492781e2 0x2f62195c3130616) (w 0x2f122e6c5cd0c12 0x15d4542493785ce 0x236e17588da92cf 0x116a4ccc0e9108d))) (q (q (w 0xa424d1c437091e 0x69c0fe826302b2 0x7f60268b9c82b3 0xec61a2837b0761) (w 0x2dd24d7c347171d 0xd1c2fa49b186be 0xbcc1bd869c939f 0xed4168837e8d3b)) (q (w 0x12542794a238776 0xdec176833689e7 0x115422b813c946f 0x13cc481887688ab) (w 0x211a22bc0590222 0x2f434d4a6d8176 0x29ee2ef8bec8d37 0x159425d88430d35))))) (q (q (q (q (w 0xed4169837e8977 0x15b234dc3470dc2 0xe1c3924a7f8c12 0x1c2401a80330652) (w 0x2a6e30584a2951f 0x1c240198b1b0e0a 0x1c3254fc721006a 0x1b32547ca9f151e)) (q (w 0x2c00180091062 0x183c37348318e12 0xc0048831153f 0xc00487030016) (w 0xe1c2f548318016 0x11ec09487168bd7 0x30d437d85d508ee 0xb9438280ab0006))) (q (q (w 0x3cc3874aab8e12 0x29e423f81950e36 0x2423b88a90e2e 0xdc00580030066) (w 0x2ac55588cd0baa 0xcc19382e50e0a 0x214041807d006a 0x1b9c4188a8f0e12)) (q (w 0xd600580090006 0x1b32042c8a914f1 0xc00480350bd6 0x1c9201ac7090016) (w 0x1c5c38d847309be 0xcc00486e308f6 0x11dc01b800b0006 0x17ae251870481e7)))) (q (q (q (w 0x3cc2f580e90329 0xcc004808508ee 0x11dc01b800b0006 0x259401a403381e6) (w 0xde30780338066 0x3052042c6090065 0x214390835f00de 0x2454f807d0006)) (q (w 0x1be019800b0006 0x30542fb82890775 0x1bc01b870d06b6 0x1be3048720806f) (w 0x2a7a01bc033006e 0x2c00180090356 0x253407c40858066 0x182424b849d0e42))) (q (q (w 0x136c27c84fb0862 0x2404280370d9a 0xcc03e800b0006 0xc00487030986) (w 0x2ab438d40378016 0x196c51986fa80fb 0xd426d8851142a 0x2400580370db6)) (q (w 0xdbc1d787050006 0x17d41a3814f00fa 0x1c6c01b80830012 0xcc307870d118a) (w 0x130438140358e4a 0x2c0018009006a 0xb9c1a088ea8007 0xcc001806e8013)))))))) (q (q (q (q (q (q (q (w 0x2e29a83e88007 0x1572019c5350ab5 0x14d41f540358a6a 0x1be2858824806f) (w 0x209203ec5431049 0x152441240838a8a 0x3ce2a68824810b 0x209207cc54b1049)) (q (w 0x14d411941958aa2 0x8c629a82308467 0x2092144c5531049 0x155441243e98aae) (w 0x89e113882487d7 0x2092285c50f1049 0x1634412450f8a82 0x14fe29f88248a83))) (q (q (w 0x20921f2c3e51049 0x884412422b8456 0x89611288248443 0x2092116c22d1049) (w 0x26e441245439232 0x15264d088248a8b 0x20922a5c6651049 0x2b64412454d95c6)) (q (w 0x154e57488248aa3 0x20922aacaf91049 0x2bfc4124557963a 0x15764be88248ab7) (w 0x20922c6cb8d1049 0x24c441245eb92e2 0x19964c288248bef 0x209236dc8dd1049)))) (q (q (q (w 0x295c412405d80ba 0x17ee2fd88248df7 0x20922cac5951049 0x2af4412470591fe) (w 0x1c364c788248e13 0x2092387c53513a5 0x22744124717959a 0x1c864b488248e37)) (q (w 0x2092392cb0b1049 0x2dbc41240c7818e 0x21464bc88249063 0x2092117c22f1049) (w 0x2074412463f8c7e 0x223e4478824903b 0x209244ecbbf1049 0x2e8441248a993da))) (q (q (w 0x237649d8824919b 0x2092475ca8d1049 0x56c41248ff94d6 0x215642a882482b7) (w 0x2092145c5350515 0x83c41248499092 0x45608a8824841f 0x72a154c5350551)) (q (w 0x14d413f41cb8a6a 0x14d629a8b4284ff 0x25ca412c6091499 0x3a2d8c5b10b6e) (w 0x464238400f8006 0x11c6246846c8233 0x2c522dbc4870bad 0xcea48cc1290222))))) (q (q (q (q (w 0xc044433b8c2e 0x232e00188ca8113 0x21ba1bfc00306fd 0xc0bd486f8006) (w 0x24c6001898682f7 0x250249dc0031481 0xc4b049418006 0x25a60018a3892c3)) (q (w 0x28d21c7c003071d 0xc15149718006 0x24d600189348547 0x5324bcc00313f1) (w 0xc55f414d8006 0x26160018b2a92fb 0x28222abc0030aad 0xc4a149878006))) (q (q (w 0x263e0018ab09287 0x2d1a0d3c003034d 0xc41f49a18006 0x1e060018780907f) (w 0x23ca0bac00302e9 0xc36d48f38006 0x225600188948db7 0x29f22cac0030b29)) (q (w 0xc43b49b98006 0x3b600180ec90ef 0x54a392c0030e49 0xc5d841538006) (w 0x2246001889093a7 0x2372447c003111d 0xc45148dd8006 0x23fe00188fe9147)))) (q (q (q (w 0x255200dc0030035 0xc37049558006 0x18b6001862c8dc3 0x3424f6c0031425) (w 0xc13840d18006 0x225e001889684e3 0x99a14cc0030531 0xc0ac42678006)) (q (w 0x27e60018a2282b3 0x1a6a22bc00308ad 0xc45b469b8006 0xe0018908916f) (w 0xa7c0bb80a10111 0x1b1c20740a1876a 0x3a44d1429f8d62 0xb0405e815e881f))) (q (q (w 0xaec11f40bd8c4e 0x2f7c01f86670c46 0x434044415f83ba 0x6460c885a28583) (w 0x15a2179c2f31835 0x4344bc45698576 0x1d644a280fc9213 0x1eec48580bb019a)) (q (w 0x3f61cf8347030e 0x189c07e89830f9d 0x25164a0860281fb 0x14e64d685970a71) (w 0x1bec2dd85fd0329 0xc6410b80ff0ea2 0x11dc055836f062e 0x154c60982d90d5e)))))) (q (q (q (q (q (w 0x19ac2e986cb0a72 0x199c311866110ba 0x11ec3ac80cd1216 0x3f405585d70906) (w 0x8742a240fd901e 0x23943c68569042e 0x199c31180fd1046 0x1d6c3ac80cd1216)) (q (w 0x175c357866b0f76 0x3f640780ab0e7e 0xbbc15282310cc9 0x4444e883290b7e) (w 0x19ac35780fd070e 0x2ac41388290bae 0x3f611a873f101e 0x77441188e50f19))) (q (q (w 0x3f641380fd03c6 0xa9633584570d5d 0x1b8218bca6f0771 0x26344144539868e) (w 0x1984358846709aa 0x20640e7843305fe 0x3fc0888131049e 0x2ac43b89030446)) (q (w 0x119c53383b888cf 0x1d6440780cd054a 0x14e43e782db1362 0x4ec23b8996854b) (w 0xe244a0887700a6 0x119e1b789b301fe 0x1642ac89750c01 0x27544e588230ff2)))) (q (q (q (w 0xee43c688770b1a 0x214c4148467143e 0xa943dd87270cce 0x203c4d88759019a) (w 0x20a41c584e6854b 0x3f43b982a511e6 0x16da07ec8270e7e 0x3f440782a58156)) (q (w 0x3f418087e081fb 0x119e33589de81fb 0x15a61ba818b0749 0x536179814d0671) (w 0xc04262892b0fc1 0x17022cbc0fd104e 0x4ea365c50b05de 0x126c31646e190ee))) (q (q (w 0x1d46537893a8c5b 0x5d20e4c1c90645 0xdec10a83b50596 0x175a0bac347135e) (w 0x11dc2eb48e594c2 0x131405588391257 0x16042f849758872 0x2ac4728975135b)) (q (w 0x25ec30148e5898a 0x20ec44184e5160e 0x273c4a4899708ee 0x1f8447289ad1052) (w 0x2daa41dc439098a 0x23964cb851d08ee 0x3f418085971075 0x61c41440fd904e))))) (q (q (q (q (w 0x1e8c4138359030f 0xf54508459781fa 0x2294381854f01e2 0x16dc23b8a61101e) (w 0x153a41dc73f0bae 0xd64186831305d6 0x252607e87a3104e 0x165c3dd85c71075)) (q (w 0x1e8c41383590dfe 0x39442b459781fa 0x165c41dc0fd0f46 0x1e8c1ac86ff1292) (w 0x277a2cbc82701fa 0x1bfe2cb87e114ea 0x13145ff8a6113bd 0x30d440788270dfe))) (q (q (w 0x1bfe2cb87e10e7e 0x21e442bca010f75 0x209c07e87a306ca 0x1f8439f8c35101e) (w 0x89c2fb48798b2e 0x252c2e187bb0b0a 0x1a1c34a8b7d1402 0x277c5308a750756)) (q (w 0x1cfc15f8879154e 0x208c2cb87e10c1e 0x18c442b45f78dfe 0x1e8c41385f70f1a) (w 0x17de2cb87e101fa 0x23b446c883b10cd 0x215a37fc0fd0f46 0x1e8c2cb87e105ca)))) (q (q (q (w 0x215c3f0486781fa 0x44423348798b2e 0x3a4381887911f6 0x2184433830f0c6a) (w 0x1e8c2fb85970fc2 0x11dc2ec446781fa 0x20a44d380530c96 0x1f8408488cd0b86)) (q (w 0x1bfc181854f0b2e 0x3f43d184670bee 0x119e2cb87e110ae 0x183c5f785290d09) (w 0x17de23387730b2f 0x1e8c413834d17a9 0x1f3c289826d01fa 0x131447f45f78bee))) (q (q (w 0x11dc21b856d0b82 0xb944f885db1032 0x1eec41380fd0f46 0x183c61a880f0bee) (w 0x123e24785a08c6b 0x2064325c5c516f9 0xb94074848f0dff 0x3f43d186350e7e)) (q (w 0x175a433c5f70f76 0x85c3fc823704c2 0x16841938477092a 0xae437f82618222) (w 0xb94233877303be 0x3f43d186350e7e 0x219c40785f70f76 0x44433585d88dff))))))) (q (q (q (q (q (q (w 0x21e639f82171636 0xe840f5818909e5 0x27441b783970732 0x194c33586af0d0a) (w 0xae443c82370bae 0x203c39f82e503be 0x20c40888818846f 0x1c0c11b85c30b8a)) (q (w 0x219c37f80e501aa 0x1eec41486350e7e 0x1dcc07e87a30bee 0x1124007423788ce) (w 0x44421f8831112e 0x171403788190b82 0x3f43d182e50b86 0x225c22487028743))) (q (q (w 0x1bc41885c1087e 0x44407e87a305ca 0x17dc57682308bef 0x27440888397064e) (w 0x3f43d182e508ce 0x8dc4118c350e7e 0x18d61728a068bef 0x17dc33583a10bb1)) (q (w 0x208c4078c350e7e 0x1c521d0c857046e 0x13144d145f781ca 0xcbc2d689fa8d5f) (w 0x1864314825b0086 0x18e40e88ac50c22 0x19bc33986790c46 0x193c4db818b031e)))) (q (q (q (w 0x2454170821d0e26 0x1c643f6827f0f76 0x4843e787730572 0x1bc2e041d18152) (w 0x1abc40c81d1043b 0x208c23382eb0876 0x1e8c0748827046e 0x209a0e8c3a101fa)) (q (w 0x3f43d180e90d5e 0xf642f7885e84b7 0x209c17487030dda 0x209a13fc0fd0f46) (w 0x7dc1874467965e 0x1d640e8827f0e06 0x3a4233882706ca 0x208c1d080fd0f46))) (q (q (w 0x96c41e41d1846e 0x183c2ed84771122 0x3f43d180e903a2 0x7461d082371046) (w 0x2ffa12dc4c50a55 0x277c5308a75098a 0x8dc41181d104ff 0x9fa0e8c3a1104e)) (q (w 0x209c11b88230242 0x10ec12d427f8742 0x17dc18881f70e06 0xd3413f873f01d2) (w 0x1e8c1d081d105ce 0x8dc411882701fa 0x2a4c41d41d19052 0x1e8c41383630852))))) (q (q (q (q (w 0xf943a5423781fa 0x1e341b188b084b7 0x9fe07e87a3104e 0x7443c6823710ad) (w 0x30d413f880e846f 0x7460e882370e7e 0x209c0e88b770fc1 0x74a11bc0fd0f46)) (q (w 0x20ec45941d39076 0xd6446c88e90e06 0x9fe41380fd0f46 0xd641d0c26d17a9) (w 0x9fc41380fd0f46 0x74a13fc1d10fc2 0x236413f878d1136 0x1e8c0e887e106b2))) (q (q (w 0x16da0e9c82701fa 0x61c3dd427f8b8e 0x7443f0835904fe 0x1cfc11b880f104e) (w 0x3f607e87a303a6 0x223a0c3cb4113ad 0x22320adc15b01ba 0x12e429b41d18a16)) (q (w 0x6fc13c83b683a7 0xe0449b83b30c02 0x5ec30141bf8cfa 0x8de1b785f882f7) (w 0xa621dbc10d0d1d 0x25c44bc827b028a 0xa664a780fc84f7 0x3f2233c49f01f9)))) (q (q (q (w 0x29bc192452b94fe 0x20a22fbc2e512a6 0xa643d182e50d42 0xa645ed87a28c23) (w 0x12e42198a2c8c33 0x2ec074880f0cd6 0x44440c82990f46 0x3f430c87590c22)) (q (w 0x7ac09e46198f1a 0x17440408477107a 0x18a658185030aae 0x155a31cc60901f9) (w 0x2c0c3148503035a 0x1dcc16288230c72 0xb9430c830f0a9e 0x20642e2810d0212))) (q (q (w 0xa643d186110222 0x28da308c78d01fa 0x20a41a08aaf038a 0x3f430885df0f9e) (w 0x184614c87a305ca 0x20a43e78391150d 0x1e8c17280fd0bbe 0x8dc54446198532)) (q (w 0x17143448819046f 0x1e342f385d30dea 0x186407e85e308d2 0x18443f082990f46) (w 0x1dcc3c680fd0aea 0x18d410088648c53 0x19ac05184f28c73 0x11dc3fc869f081a)))))) (q (q (q (q (q (w 0x17441f083c307de 0x170c029853b0a2e 0x1bbc36386bf0a06 0x208c2bb85e70dd2) (w 0x89c4d3821f0c72 0x1e3417282170c52 0x178c30887e108d2 0x186414c87a301fa)) (q (w 0xa41b5830c87df 0x17142ea866b01d2 0xc9c55781111032 0x1f8423482e507de) (w 0x1e8c07e85e30c22 0x3f21f7c8290532 0xd0418644f3873a 0x179c2ef87cf05ce))) (q (q (w 0x9bc07e461181fa 0xfbc23387ba8c33 0x1f3c1a087e087df 0x18a62ac89c488cf) (w 0x30d457984670621 0xf0c40780f5090e 0x1cfc07e8531121a 0xba4003800d07de)) (q (w 0x143414c87a302a2 0x119c2b6828888cf 0x3f2233c0fd0c12 0x14ac1f446399456) (w 0x73611581cc8a57 0x142c1f282590232 0xd40ef82bb01b6 0x203c21b852b0ee6)))) (q (q (q (w 0x18e423b8a5514ea 0xba4006860907de 0x1e3407e82990f46 0x131a01ac4671046) (w 0x18242ba85290dde 0x8842a980f281b7 0x9bc2e185c50a16 0x208c01a80db0ee6)) (q (w 0xfb407e878d08ce 0x4661ab89a0806b 0x203c61a8acf0fc1 0x20a43dd80290456) (w 0x1d6430c85c30b8e 0x1cfc14c87a3006a 0x36c3b9403587de 0xd4162854f1046))) (q (q (w 0x1e8c00680fd0f1a 0x26ec39f40358532 0x1cfc01a89da88cf 0xd607e860907de) (w 0x1eea295c0291051 0x18241728553925e 0x186607e82990f46 0x2c3c53084b30425)) (q (w 0x193e15f818d13be 0x1e8c339ca2f061d 0x186630c80350532 0x1cfc30c838d101d) (w 0x186607e860907de 0xfbc39f84870c71 0xf3c183842c8c73 0xad422e4307883a))))) (q (q (q (q (w 0x208c16283d30876 0x18e44078a2f01b6 0x1e344dd87f9006a 0x18241f7873f0c32) (w 0x1dcc07e82990f46 0xb161ab89ee81b7 0xb143f080991051 0x203c01a80fd0bc6)) (q (w 0x153c17581ff0c72 0x1e8c30c80db0402 0x193c39f40998532 0x18243c6857507de) (w 0x18e44078a2f01fa 0x1d6414c87a3006a 0x11dc22e40998132 0x1afc5b1867b0786))) (q (q (w 0x2643f086110dde 0x153c100843b1046 0x18e44078a2f01b6 0x182401a8619039e) (w 0x1e8c3c680fd0aea 0x8ac56740358532 0x278c1c182308133 0x15c51340db8da2)) (q (w 0x19cc5d98969058e 0x48417282271152 0x1eea0ffc03503f2 0x30d440781ff1172) (w 0x7fe07e85e308d2 0x20a40ff85c309e5 0xb164a787a283ff 0x2f820ffc0fd03fe)))) (q (q (q (w 0x44446643cf85e2 0x1e8c40c87bb05ca 0x2ac2e185c50b8e 0x7fc39f8b7d07df) (w 0x1076084895083ff 0xa2e17683910515 0xcd2234c1771461 0xeca19ac26d06aa)) (q (w 0x174a2a7c2cd06aa 0xfbe07e860907de 0x3f430487f908ce 0x171c36d87ba88cf) (w 0x29fc13783ef14ea 0x7fc3f084671456 0x271c48141ff81fa 0xc5a1f7c8770446))) (q (q (w 0x29bc1d9446780a6 0xd41aa83bb035a 0xdfc3a746118fc2 0x3f21bfc03500d6) (w 0x98440c46199172 0x13cc41181cf0b8a 0xd4070852511aa 0x30d439f81ff0ee6)) (q (w 0x17e4335426185ca 0x1a244c985db06de 0x9843ac887b0dea 0x2f3c30c873f0f76) (w 0x3f4304880f186a 0x1842130c1ff0ee6 0x13ce3f080351212 0x1a842798a551455))))))))) (q (q (q (q (q (q (q (q (w 0x1f8407e880f05ca 0x3f4304855304c2 0x98414c87a284c3 0xbcc1bf42619052) (w 0xd41a1829300da 0x1f3c140828485e7 0x25c2142c03504c2 0x5640a5427984f2)) (q (w 0x9413c806d0686 0x51c3818285006a 0xd41a1838112de 0x52e13087cf1052) (w 0x65c0d389791419 0x25c414641598686 0x9f452541978686 0x1b40a5819702b2))) (q (q (w 0xe044b781470e06 0x1f3c01a88290686 0x5743d1415984c2 0x22413d81450012) (w 0x98c0ac863d05e6 0x1c0c036814b032e 0xe7c07e880f028e 0xd41a1838112de)) (q (w 0x51e13087cf1052 0x1f3c01a834313f1 0x20a41c0817b04c2 0x9843e7803504c6) (w 0xfc2d8812a8297 0x15fc1eb87f91806 0x178c01582930ac6 0x12e41a181ff0ee6)))) (q (q (q (w 0x52c01a82610f9e 0x1d6440780cd01fa 0x1884411402b828e 0xac0e782091356) (w 0x24740db809b012e 0x62443b873f01ee 0x12e441483811496 0x1f3c01a8263101e)) (q (w 0x1d643d1814b04c2 0x22015c0fd028e 0x20a41c0802b0c2e 0xd0c19d82610f9e) (w 0x1f3c4148381006a 0xdf4425400984c2 0x1af437581d503ca 0x240a6402b8ade))) (q (q (w 0xd41a1838112de 0x2613087cf1052 0xe8c49783a90b35 0x1bd437886890d2a) (w 0x2c3c2f680950316 0x24043d1409593fe 0x9843e78035129e 0x15bc41180f781fa)) (q (w 0x9844038719012a 0x1f845e780fd0b0e 0x1d7204ac1ff0012 0xac054870300da) (w 0xf0c1e383cb0ff2 0x16b428c8517039e 0x1c6435e86eb0bca 0x7fc3b988070fda))))) (q (q (q (q (w 0x1f3c4ab85470b0e 0x30d439f803504c2 0x15bc40780090fc2 0x2bf43dd402b81fa) (w 0x1b542cd892f0b0a 0x3dc411856f0056 0x9843e780950eb2 0x1f845e785871052)) (q (w 0xae07e800903fe 0x255c2a380ed0aa5 0xac25984b90eb2 0x161c13087cf006a) (w 0x1f8461a873f01fa 0x1faa004c80f0012 0x1e8c41483490722 0xbb401a80fd129e))) (q (q (w 0x12ea015c92f0f76 0x1bd415b40958dd6 0x1a0c1598569017a 0x17142e94095812a) (w 0x3a424788190153 0x2449787bb05ca 0x208c5618548817b 0x1bac53089f50ada)) (q (w 0x1cfc44c868313be 0x1d6404a87a3017a 0x9b440387ed0e32 0x240ff8773006a) (w 0x3f401587cf0bbe 0xb1429580088057 0x3f449787bb0056 0x2562148a588057)))) (q (q (q (w 0x28bc0f98aa314b1 0xac3f0803506aa 0x3f414c87a30012 0xa643d18355012a) (w 0xd407e802b0fc2 0x232a004c0fd0c12 0x1172015c3d30936 0x256201ac3fd07f6)) (q (w 0x14d440540958996 0x6c404a40bd8012 0x183c30487db1012 0x2ac2e9880b100a) (w 0x11fc24180091006 0x175c05586810e72 0xf9407940958156 0x3de260800881db))) (q (q (w 0x1fcc40185e90011 0x24ac4c340fd812a 0x202c2c6886f0982 0x2543f980090156) (w 0x125c004412b817a 0x52e0d58008828f 0x220a6c4cb0011 0x13ac00441598932)) (q (w 0x5ee0d4800882bb 0x220c4c1a50011 0x137c0044197899a 0x6a626d8008834b) (w 0x220d5c4dd0011 0x138400441b789c6 0x796277800883ab 0x220ffc42f0011)))))) (q (q (q (q (q (w 0x1274004420989e2 0x9e6248800884c3 0x2213dc4930011 0x6c4004427d8916) (w 0xa1625f80088363 0x2214cc4c30011 0x67c00442b789b2 0x6660cc8008833f)) (q (w 0x220d9c1b30011 0x13fc00441af835e 0xbce27a8008858b 0x2219dc4f90011) (w 0x13dc004434389f6 0x2627e800886fb 0x28821bfc14d099d 0x125412d43a98936))) (q (q (w 0xff60bc846884b7 0x221a217c5c908c9 0xa5c2bd44658bbe 0x9840d882c4852f) (w 0x122e07b88c488d3 0x17d2095c12b0f3a 0x17643ed449181ee 0x20142e284810256)) (q (w 0x1ce40a688ff04e2 0x124e0a38999028e 0x1d4467843d0ae5 0x106420b807900ee) (w 0x125e09587db0c1e 0x233c2b983e51845 0x105c03c807700ea 0x4ac3ed860f0832)))) (q (q (q (w 0x202c2498803092e 0x200c61a873904c2 0x124e09587db0926 0x210224bc1a514e1) (w 0x1ce42b983e5092a 0x1e7407e8c35119e 0x4ac3ed860f0926 0x105c03c807700ea)) (q (w 0x30ec3ed40fd8832 0x2543ce849106b2 0x11aa095c0fd0fe6 0x3fc40285c508fe) (w 0x109411388cd137a 0x2543ce82e5084e 0x11fc4e88572884b 0x1db454485db06de))) (q (q (w 0xdc43da82e5084a 0x1b4c36e86b10d12 0x1dc03a860f0846 0x1e7420c841700f2) (w 0xd8c3c382bf012a 0xd343e483590fb6 0x1fcc04a879d0922 0x256095873901fa)) (q (w 0x25207ec1a50ae5 0x183c5324095817a 0x108e157858e8257 0x28e19d80a305e5) (w 0x6041578089050a 0x10dc23786030bfe 0x167a212c80b04fa 0x102c100820b01d2))))) (q (q (q (q (w 0xf4c2a4888f0822 0x9ba0adc14702b6 0x1094402840b8b8a 0x56a208c0951012) (w 0x11dc2e8415b8512 0x109e21b8812884b 0x1d42e280fd1015 0x106420b807900ee)) (q (w 0x254137880881fb 0x218207ec41101fa 0x21d440444118402 0x11ae07e8803012a) (w 0x15cc1f2827909d1 0x1e403b841708d6 0x1d6405841900ea 0x22a411383ad04a1))) (q (q (w 0xb941f5820113d2 0x254515880880ef 0x1fcc07e88030906 0x9e4236407580ea) (w 0x1d605e807480f3 0x29bc4798057049d 0x7bc10f8ae51766 0x6cc004409585ca)) (q (w 0x43c47940bd83fe 0x1640d8813b0772 0x9840a940fd84f2 0x54e0cf8088821f) (w 0xb4c5b8887104ad 0x1cac61a8782882f 0x11ae272873c8833 0x2a8a249c0871505)))) (q (q (q (w 0x278c1f3449586b2 0x1e8224cc89d044e 0x1d41bc449d88f6 0x12ee03a861c86f3) (w 0x18ea25fc0750c6d 0x1d430f44c180ea 0x106e03a841a8987 0xdda265c0750d19)) (q (w 0x1d425e437780ea 0x133603a8ad0897b 0xb2267c0751531 0x1d4425402d80ea) (w 0x12d603a84b489b3 0x2c6a03ac0750475 0x11e4226423b8212 0x2fac39d44798866))) (q (q (w 0x1e7c3db88150902 0x23444c4839d0bb6 0x183c2e286671306 0x168c20f802c89b7) (w 0x197434a823f04ee 0xe8c1ba84db0c46 0x183c15c83710566 0x1a4319842c805b)) (q (w 0x234008841f08fe 0x9dc11f85db0b46 0x1a1c32c86530d2a 0xae401686830d0a) (w 0x23fc13840118c1e 0x1a61e989a4805b 0x57a046c2e50b81 0x1c3c2eb415f8186))))))) (q (q (q (q (q (q (w 0xf9415b847084e3 0x205c4108277886e 0x1204243812114c6 0x20e21b8ca7f0567) (w 0x28aa1bac439050a 0x8b44af437186e2 0x2c5406a86ba883f 0xb944de81110b42)) (q (w 0x2acc50844db93c2 0x137607486b7027a 0x4da26fc9e104dd 0x35c36644e181d2) (w 0x6c44188137162a 0x1eac074840889c7 0x138c3f4839d0156 0x205c08886f70016))) (q (q (w 0x200423f84831042 0x11dc26f83710e8e 0x214420588208813 0x102426f83710e8e) (w 0x138c387826e89c7 0x15453789d089c7 0x4440d8813b1232 0x136c0d788fc89d3)) (q (w 0x2ac35a87ab0b7e 0x44427487e9073a 0x138c40b847b1042 0xdc43a384770812) (w 0x9ec26d440989be 0x2ac2e287ab1042 0x1fa40d88a2909b7 0xdc43a384091406)))) (q (q (q (w 0xede03f83b686e3 0x6bc172811111f9 0x171426d87ab1042 0x16142ae44098156) (w 0xdfc2fa44db901a 0x13ae1b2875489c7 0x2052277c4811019 0x22fc4df44f193ba)) (q (w 0x13ce037820107d6 0x13d630582e51619 0x9ba27bc391102d 0x1ec37785e50b4a) (w 0x6cc04444f98ade 0x6a440b44fb833e 0x264c2b78b3c89fb 0x13fe408860d0586))) (q (q (w 0x13c42fa82810545 0x81410384ff102a 0x180c1b785ff0b0a 0x1f74592876f09fa) (w 0x20520dfc349037e 0x6fc18542818922 0x6fe40b82e70692 0x15fa151c3e51409)) (q (w 0x18a437144f18bc6 0x13f62de82eb05d2 0x264c40b8ab50ca9 0x179c37a86890586) (w 0x203227fc6090bbe 0x4ac23f852595b6 0x1dbc2ac83eb0fea 0x89a295c51f09fe))))) (q (q (q (q (w 0x2a84143825114fe 0x13fc3b74251840e 0x1f742958251050f 0x127c3db82e516ae) (w 0x6fc3e584f1040e 0x1464280808c84a3 0x13fe1b1849089e3 0x17ca128c251102a)) (q (w 0x14ae128850186c6 0x186c40689bd0e75 0xfa43fa8a2b08fe 0x7e41138bb312aa) (w 0x2444197453585ca 0x73c10382591022 0x205a12cc2930522 0x1afc12c80971282))) (q (q (w 0x179c37486ef04ca 0xd540df87cb0bbe 0x94429588150c12 0xd541d983bb06de) (w 0x263c529881684a3 0x9444bc892f0f6e 0x14ac40a860906aa 0x29fc29a828684a3)) (q (w 0x1f74305892f0f6e 0x1f2c295881504a2 0x182458641bf837e 0x9662e1839c84a3) (w 0x1bc29285c50739 0x94417281bf02ae 0x81c2a8425984b2 0x96612c87dc850f)))) (q (q (q (w 0xb9412c89f702ad 0x20520abc1bf04a2 0x6fc2b181570a02 0xe1c20f81a682af) (w 0x171c40b87b715ae 0xf143db41a78b86 0x38418984c9125e 0x1edc3428236837f)) (q (w 0x442cb8529101a 0x1d540df876f03be 0x2b2c40b41bf8ae2 0x203434386951296) (w 0x183c0c689f10756 0xdbc2fc880c846f 0x1a142e98a890b8a 0x1dbc2cb85290f6e))) (q (q (w 0x1e2411b873b0ffa 0x946307881102ae 0x183c40881bf102d 0x205c2718862837f) (w 0x9440df873b02ae 0x55c3c487dd1726 0x2c8c479885a837f 0xecc1da814b033e)) (q (w 0x67c47942519546 0x1bba12cc3b3076a 0xa043048a7b00f6 0x1e2412c876f03be) (w 0x50426c425982ae 0x1edc24f82808523 0x6fc12c8817070e 0x6cc00141bf9022)))))) (q (q (q (q (q (w 0xe1c586425994de 0xd6440a88170c12 0x8dc27588628503 0x203211bc1570f12) (w 0x17141728227137a 0x24bc2e987b70b86 0x183c40b82370e76 0xa0411bc7dd1726)) (q (w 0x1dbc0df881102ae 0x20440ab82368503 0x205a11bc76f037e 0x182432a8585120e) (w 0x2245d388168527 0xac41dc819f0366 0x127c3db82e50526 0x8dc1ac88150bbe))) (q (q (w 0x55c3c485710502 0x8de3b781bf1022 0x3fc18487d30639 0xebc1d6813b027a) (w 0xfc4183428186de 0x169c35f85d10a3a 0x2bec377806300ca 0x182453d8bbd1606)) (q (w 0xd643aa88150bbe 0xaec0ef857106ae 0x1b5c55b8a888527 0x183c29488170d0a) (w 0x8dc15d82930fba 0x55c3c48571037e 0xa741bc41bf9022 0x62c0c78a890b36)))) (q (q (q (w 0x227c44286830daa 0x12b211bc6090ae2 0x205c57e86030552 0x1dbc27b82e71152) (w 0x1d543ee8b93046e 0xd341a58341102a 0x20440ab87890e22 0x8de18a81bf0f96)) (q (w 0xb9c1c8828b1151 0x8dc0df87cb102e 0xa4e57e88168517 0x14a436b859b0b0a) (w 0x2e4c307828b0ede 0x55c3c485710fba 0xa2e0df87cb1022 0xed41fe89310525))) (q (q (w 0x8dc145837b171e 0x124211bc1bf0f96 0x182440a828b869a 0x6fc3e58237161a) (w 0x8de1728922837f 0xa4e46c88d30dc5 0xa4a154c5df15f5 0x102c406429391d2)) (q (w 0x161403782890aba 0x131a18ec2bb0b36 0xc7436a83798dd6 0xc760df81570f12) (w 0x7fc0d780f70589 0x2034240873b0e42 0x6fc03782e515b6 0x258c56043c588ee))))) (q (q (q (q (w 0xcec30185ff069a 0x3dc0d48491118a 0x28c0bc81b487e3 0x6a41f889c30c06) (w 0x12441ac834d01ee 0x205c23b8815078a 0xc7618e82350bb6 0x20541e2c0f70be1)) (q (w 0x1e2418e85630aea 0x122c3ee431d82ae 0x1824307881507fb 0x3c110895c883f) (w 0x12441a6844104d2 0x160c100806f0b82 0x18a427e81570a96 0x804424806f0512))) (q (q (w 0x6fc20f831d0ede 0x8ac083431d902e 0xb9431a89bd0b42 0x127c1f88814820f) (w 0x41c13d88170f6e 0x2b82083c1bf04f6 0x17fc301858506de 0x3dc2f885630352)) (q (w 0xd643ee8b930c1e 0xfc640b81570922 0x11fc1f88a291029 0x1fd4083880d0b8a) (w 0x22b439d4107863a 0x107e18e87f5020e 0x107c40a89df07f9 0x1fd4083873b0912)))) (q (q (q (w 0xdfc4a64107863a 0x69c2e8431d82a2 0xc7440a860906ae 0x22b440a41a7820e) (w 0x20321bfc107063a 0x225c3b7843f0022 0xc3c3e581cf0402 0x1f7427a85c103c2)) (q (w 0x1e242ba815100de 0xd5c149401181c2 0xdfc39d80118022 0x41c18e881502ae) (w 0x120456a41e1837e 0x1cec0a581a708ee 0x41c18e88150022 0x1952008c157037e))) (q (q (w 0x9bc2d285c509b6 0x15d403780111726 0x205430481570f12 0x1fd41448107063a) (w 0x222008c1bf03c2 0x4440b415782f6 0x29fc008c1070532 0x41c2458814820f)) (q (w 0xfc41ce8814820f 0x442e181070fba 0x44180879e8023 0x1654084863e820f) (w 0x147418385a282f7 0x1b320d3c69510a6 0x1b320dfc2ef05e2 0x79a069c0df01a6)))))))) (q (q (q (q (q (q (q (w 0x6fc3a841e18182 0x35408485f6837f 0xc1e0d8813c83cf 0xc763f489e116f9) (w 0xdfe07481591309 0x13621f8c2e9061d 0x10d4065844703b2 0x1aa435e844b08a2)) (q (w 0x208417289bc87fb 0x170c2e289e1044e 0x10d61ac8892883f 0x106a223c6091069) (w 0x2fc2258001096e 0x2b9c2d98507002a 0xf1c28b88c30a3a 0x183c3f440018906))) (q (q (w 0x20d421a87e8802b 0x174a20dc6090c1e 0x2d6220dc41b083e 0x20d220fc42b0b26) (w 0x1fa44da84358916 0x1f0c20d8747186a 0x114620d8747090e 0x12b61a68b9b0b9d)) (q (w 0x1b3225bc4371041 0x22944768b99124e 0x137c1ac88348993 0x114440b831d0992) (w 0x11461ac84c8863b 0x25ca26dc5770bd9 0x121c2b78a290b52 0x205c41780bb0972)))) (q (q (q (w 0x8d419a89f705f6 0xc74172841b0e8e 0x97c267880085f7 0xcbc28b86db0282) (w 0x169c0ec88210662 0x28a433d8a250b56 0x1dc454882f06de 0xc74172872314ca)) (q (w 0x1afc37482650aea 0xbec3c98a7b0dde 0x1b3203bc6090bbe 0x140c36080f101ba) (w 0x10dc36d882f012a 0x120440b88210036 0x1dc23b848714c6 0x182417d87930aea))) (q (q (w 0x177c18e841b0e8e 0x6e3f4875f0fae 0x2ce4318825904a1 0xc7420d845106b2) (w 0x7c18940778fd2 0x2cc5cc86cd04ce 0xc8c111893d02fa 0x27a420d82150d3a)) (q (w 0xc74172837b0682 0x1fa403b88350036 0x6e18e87e90232 0xe94341856f06f1) (w 0x6343058ae506de 0x37400780ef0ebe 0x30d440b8af701e2 0xc7400d841b0e8e))))) (q (q (q (q (w 0x7c153882e803f 0x2bdc07880dd001e 0x30d440b84c9073e 0xc7420d87470036) (w 0x278c5888820803f 0xc74305856d044e 0x2e6420d87470036 0x2894410401f803e)) (q (w 0x2a2c00789e301a2 0x205c18e801f106a 0x106c3a3801b186a 0xe7c0638227112a) (w 0xc7400f8835095a 0x1d1c00d8c35102e 0x1c3c2e9401f8836 0x51c1ee401f803e))) (q (q (w 0x374451807788be 0x6a04ac005001a 0x243200dc01f0c1e 0x2ac50c401f8ab2) (w 0x34643b813c818f 0x4663ca896d0e99 0x9640cf88f30765 0x1bc29741418006)) (q (w 0x856101862882fb 0x21da128c49b1071 0x98453442598596 0x5640a6888284cb) (w 0x142c11080ec84cf 0x10ec1ea800e854f 0x94421882f28597 0x7fc162425182b2)))) (q (q (q (w 0x6bc0ff800885f7 0x25841578ab8863b 0x17fc301832f92d2 0xcd60ff80888663) (w 0xcea1bcc1af0111 0x304c2ff80a3065e 0x78425a432f84f6 0x10ec00741e18dd6)) (q (w 0x6bc4b18088874b 0xdd60a3837487bb 0x160220dc27d1849 0xadc237445184da) (w 0x12d61f78466895b 0x6c41dc44c9849e 0xbfc37244cf8e4a 0x137e0e780bb004a))) (q (q (w 0x1642271ca6f099d 0x89c2fd84cf070e 0x133e2de84e30102 0x4440998025001d) (w 0x6b417882ef099e 0x2d42e844cf89c6 0x160410485f1088e 0x6b409e847702f6)) (q (w 0x9401081fb14a2 0x138c0d68725001e 0x22a41c383270212 0x83a010c227099e) (w 0x840f6850b0b22 0x133c45489bd070e 0x138c040817b044e 0x840f3883e8043)))))) (q (q (q (q (q (w 0x93438b85568043 0x1324392802100a6 0x1e02010c2270e4a 0x6fa05ac4b5048e) (w 0x23dc3c941ad85a6 0x9c29887ab105e 0xb5c2de8021035a 0x1e0412482cd05ca)) (q (w 0x2d408681330176 0x23ca0cdc8f30336 0x23cc1c2819b09ce 0x6b613080328337) (w 0x93c1f7831f0771 0x23ca0cdc0b50336 0xe1c4d441bf9706 0xee20f3c19b134e))) (q (q (w 0x9641f741bf837e 0xc844d4808883db 0xeb438541fb821a 0x7b400184c911e6) (w 0x82411181fa8413 0x164130813a83f7 0x91e2e485d0841f 0x5cc2c484c309ad)) (q (w 0x1b1c14f842f0a7a 0x5ce1f185c90d62 0x133428485b90ac1 0x104315862f0996) (w 0x12ac1a1842b07f2 0x5c25985f10a3e 0xbfc23c844f06e6 0x5cc33086910d4e)))) (q (q (q (w 0x91c223897d0f26 0x1eac3eb83e305b6 0x6c39187f11002 0x2ec10b8121046a) (w 0x29bc045837b0b92 0xc941d682570066 0x824099813b08ee 0xc010819b03ce)) (q (w 0x7b40fd820f016a 0x4ec0ac88170866 0x2d40f681e703f6 0x79c13d8820802f) (w 0x7b40fd80b50276 0x29bc1944017802e 0x6e00b824300a6 0x6fa020c1f10065))) (q (q (w 0x21dc09940b594de 0x240c37041739206 0x79e01980208337 0x7b608480d702e5) (w 0x79e00b81f103cd 0x7ee0d881590279 0x5c104c2030065 0x79c00742478042)) (q (w 0x205a0f3c1ed048e 0x7b617881090d42 0x5c01080410dc5 0x840f381ed0412) (w 0x6c41324041802e 0x269c40b41e7804a 0x103437181ff0382 0x6c410782610212))))) (q (q (q (q (w 0x10422b81e7006e 0x79c1ef8021002e 0x70600b80410ab2 0x6c40f3c4550589) (w 0x2d2104c49b0806 0x126c20681b103fe 0x8240108457006e 0x26a2020c0410382)) (q (w 0x23cc04482550642 0x21dc0cd8b83016b 0x1c2a0e0c15911f2 0x1e0449f4209870a) (w 0x2d2123c017037a 0x5c0128173021a 0xee205ac04111f2 0x7b437142498482))) (q (q (w 0x10412381c1016a 0x88c43b82488083 0x299401040b5802e 0x88c43b813b08ee) (w 0x21dc4be84468383 0x148c1e241ed8446 0x594058836d0b82 0x23bc06980170612)) (q (w 0x87c020844303da 0xe1c0128241048a 0xc2405a831f06f6 0xc0e0801702e6) (w 0xee205ac22310ee 0x90443b80b50642 0x6b205ac0170446 0x8400b800f0406)))) (q (q (q (w 0x2d410488f304aa 0x9540d6802081a7 0x7c405a820911e6 0xf3c0694173802e) (w 0x137a069c0b502e6 0x19b416d86b30c4e 0x1a641d883e3118e 0x8042ac86e502ca)) (q (w 0x95422180210b86 0x3fc05a820911e6 0x11ec00b80250212 0x7fc18b41738082) (w 0x1b641fb8699081a 0x73c4f686df02e6 0x2d410488f30082 0x66c0848021006e))) (q (q (w 0x34c0d8813d004a 0x58c17d4025802e 0x4f40df800314de 0x940f781650362) (w 0x66c08480410886 0x5c06981b1027a 0x8401281f10066 0x8244798255002e)) (q (w 0x9ec0cd4003816a 0x119a001c0030222 0xc125801b0262 0x88c0444003802e) (w 0x2dfc1bc813c802f 0x1b7c17789a68037 0x125a010c04d00a6 0x294028402584f6))))))) (q (q (q (q (q (w 0x2e143ef404192fe 0xf9c44e80518006 0x5ec01b810e814b 0x4ea052c0a500b2) (w 0xb1c36f40b5835e 0x844d38bb30cee 0x1c32010c821079e 0x19dc4b48089021a)) (q (w 0x16f417781150dbe 0x14411383cf0042 0x2aec4a540219042 0x1e843e68585041a) (w 0x16f417282ed0bf6 0x252a028c2270c1e 0x183c2fd858515be 0x17742e940d386de))) (q (q (w 0x14445480d311ba 0x29440d8227079e 0x2e543c587df0c1e 0x183c2b680030042) (w 0x243a010c0030fbe 0x140c306856f0bbe 0x29613d85a080a3 0x12140bc822306f1)) (q (w 0x7540d782d481a7 0x9ec094846f162a 0x8408889d10b7e 0x4440698b14821f) (w 0x34e010827b021e 0x29c208ac0530169 0x22410781850016 0x88c113811511fa)))) (q (q (q (w 0x9ec0698129137a 0x8608780210222 0x34e2e28a4d0f35 0x80c020801704a5) (w 0x5ec49980370dca 0x118c06980590ab2 0x5e08681090042 0x14c33b82c70dc9)) (q (w 0x181a020c10d0212 0x87c600410f92d2 0x126c4c584130dca 0x104134412980a6) (w 0x2e9c4d38aaf12ba 0x1b9417788fb03e2 0x4aa020c7ab079e 0x269c098c11508ee))) (q (q (w 0x89c37282f10212 0x1063d58041043e 0x163c3d581b7021d 0x94c111817b00fe) (w 0x596020804d0406 0x88c0b281310111 0x1340bd820304a6 0x34c3cf41318082)) (q (w 0x4c430785590042 0x564073813881a7 0x34e020804d01a6 0x5e069860f002d) (w 0x1e7c0ac84391055 0x24ea00bc041002e 0x43c3d540418b7e 0x24c40208c0503ca))))) (q (w 0x224111824f071e 0x5645bf813d035e 0x34e14284608083 0x424003804113da) (w 0x1eaa020c1590272 0x1b94177810f934e 0x4240d780410263 0x1060ac8139027a))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,7221379650771432484256134839115782),(1,106115154387097),(4,122060287901856),(5,13423403111),(7,10872832132),(8,14228562004),(10,17047224449),(11,69217755492009349875245108),(12,574473397201542202150809305240),(13,972873187292512392),(15,8449626716386238996644),(16,100616656592982),(17,125357748953229),(18,1148536115768516761),(20,1148535015250239645),(21,8449631219985866236036),(22,8117540288163510394982),(23,162738995732487),(24,65289853387414776134705298),(25,128108407095399),(26,7859258846234472407188),(27,14362927207),(32,527417771733408425386806673460),(33,9740205143287027277828),(34,9740205152083120300036),(35,7969952794534355280005),(36,8560320680630114459781),(40,4612149944718908203067),(45,959372284820365376),(46,69218382631766610765037670),(47,900812294115631236),(48,10478746006902391676948),(52,1139536614101950612),(55,15369789542),(58,8782600290678045991755712334888984),(59,68916889262824526382792836),(60,999917328870744262),(61,231455587082276),(62,131406874599526),(65,124807925784678),(66,1071984269831225446),(68,11678236816),(70,124258908299445),(73,13577380159482920968209),(74,8412706206641659748499),(76,9408708772937415811174),(80,7121298999747059966103),(81,122060556402833),(82,968374537145229460),(84,1048663),(85,974901),(90,972861642219069576),(92,117659959009345),(94,999917878022512785),(96,169330495365139),(99,1396146124611698710),(103,1387155418031431685),(104,7969862730238389289096),(105,118761551593620),(109,64986884071749871685754983),(118,8560307181928007909478),(121,1044959371652808806),(123,2072797),(124,1071984269830963302),(126,7933005281335832813721),(131,14227767361),(135,55314997876969472854720564),(137,7969961814379671527445),(138,972870438513459345),(140,869294787264938012),(141,963857191877664914),(142,963870386419859607),(143,963870386419851410),(148,315817431275273277383668301790198071697460),(149,6912933953),(152,453140462276020466856770961460),(159,900812295524974729),(160,106115490046121),(161,195720318328899),(163,14564368585),(164,60453338393663073563123860),(165,12953329821),(166,16980353237),(169,106114550341776),(171,95668317438109),(172,14564368537),(173,1031441426146566246),(174,14967087321),(175,2693463350283608498201),(176,8412580083309285474341),(180,38690238463185095924400164),(181,495233748600561796288919838868),(186,1139516821147672745),(189,8449433037409784758374),(190,1062977070777532518),(193,1711438235534450733),(195,267425576998862690459324809241),(196,10805813401),(200,7464639826296054035629911291691032),(202,1071980969417031782),(203,14832803997),(204,10805829789),(206,11400574282943886172201),(207,12953329823),(210,17114587351),(211,70617833691928500123793714037500542980),(212,2089183),(213,1826975),(215,10805780625),(216,12953329817),(217,12953329809),(219,17114587295),(220,114861087521699731356360740),(221,11806492703663564595232),(225,1031424932129874068),(226,11544125607),(227,124258908168355),(228,1022421581300121763),(229,125359560679527),(230,68311061118291729234288742),(232,117109935071334),(233,309521885785481981305291120669),(234,14967038111),(235,983017480915911197966488092676),(237,7084364964907732607040),(240,8458527414477184657564158392639494),(243,65289853509022410830192776),(245,905319193217540233),(250,138551350968384),(253,959372833770864776),(254,8560320671284265689221),(255,14027399313),(260,869295344537821337),(262,1387164214527172653),(263,905316444572688534),(265,66498779297092600622907481),(266,1031448572972048517),(269,11437512782895236112425),(270,125908175700070),(272,92919941062758),(274,96218610196582),(275,100616656707686),(277,100616522457190),(278,100617059360870),(279,70126036357782601903415398),(280,783718705347706983),(281,819750800901554279),(283,1148518522441425049),(285,824258248752439443),(296,69219194518215277396828304),(300,869292046204280985),(301,968384431072108646),(304,14564270233),(306,905316444572688532),(307,139102516355219),(309,12483649703),(311,1024118),(312,17046495320),(315,118211795820646),(316,14564384969),(317,14564384921),(318,14564384981),(319,5704704025),(320,3456909541808766084311906569676564648971132978),(322,1810645),(323,8707894637618642919526),(324,128108474212454),(325,16980074677),(327,105565331128384),(328,2150123604822501335320604474130436),(329,8449563652246218154068),(330,10920693193859070722056),(331,1657395038864793647),(332,1810589),(333,7464243679437673132342718285201424),(336,869298092914172041),(337,995414279334731878),(338,5704687641),(339,8560257634633377931366),(340,4722929476807491428393),(345,139644822560793),(346,1777792),(347,1827031),(350,96718788228421267281387537),(352,824254399589310608),(354,120960776274080),(355,6752287546632903573640),(357,959382732597141666),(359,7969817696441138856084),(366,1711438235534270541),(367,99517815881782),(369,119988322832710093093519364),(377,122060556402896),(378,15168135315),(380,762647535842285814455130685465),(381,990910678767501457),(382,5704851521),(384,532533),(387,972883632652976264),(396,1396149973036736534),(397,2393542227302386202213211216969736),(398,999917878022185105),(405,70126147101307335890870436),(407,9408839397669856608409),(408,1148539963656380560),(410,114912455409822),(413,122060556402848),(414,8191345276105998401687),(417,122060556337312),(440,2080893),(441,12544182333624451440660),(442,15369674953),(443,220459195531330),(446,999920078052524192),(447,1031441424804249753),(454,8590630937),(462,8389574721),(464,139103523274797),(466,117112149655684),(468,990909029500002437),(475,65289373781070560779034777),(478,30528587061584316315639837),(479,1531274456747122755),(480,6752283041382934429740),(482,2072812),(484,534854781218009700555769921681),(487,100616455266451),(488,14499591243684718878724),(494,11678261401),(498,118210990497894),(499,14362935495),(500,128106594902118),(501,128108473950310),(504,99516809502868),(506,2616723025365134448220190074806342),(510,4649849670400579049289943971875421244501499910),(515,14020102025497817866285),(516,139650258903159),(517,1024087),(519,990910129817165977),(520,1031423831812808851),(523,70124818742059450730348568),(524,864785696656367660),(525,140202162692294),(526,1148520721598849171),(527,7221072669752793914042861887438929),(529,16040583271),(530,14563672182),(531,8412706208291262996680),(532,103366375415956),(534,1513254010118275088),(538,139650930221180),(547,17047715969),(548,815249400096039045),(552,15906668589),(553,4899381273),(562,38690238400109409554808858),(564,990906280721260697),(565,1148540510727225368),(568,8191322759759008440518),(570,631421359313133768743383916711),(574,12617996332616766644249),(581,16980123829),(583,7933059319032997683348),(584,2072764),(585,97318323159199),(586,1139516820879220900),(588,8449509606301105283174),(590,963869282277171252),(591,1024055),(593,1048629),(594,864774699929477184),(595,7896021708000048857174),(597,15168430258),(598,118761685926038),(599,15168061595),(603,139652272644182),(605,1783450743219552262),(606,3911128624576359579676),(607,1765436344710070278),(608,1805968741356404742),(609,1841997538375368710),(611,208915800236140),(617,968378385771675807),(620,32039338422143145293692932),(621,14020102025497818136621),(622,564565947767651436614762365081),(624,7969952806079697199254),(628,7969961824276283056281),(630,4612172462718655569956),(631,963886874463207449),(632,107602146402471199420227620),(633,69218825407669225529745510),(636,576529478558908452),(637,12953436321),(639,16980025517),(645,15235047526),(647,131406874861670),(648,96720412005806800566984729),(650,6247608613620005558655665041539092),(653,9298028311789867204636),(660,1896085818645520425),(662,846776247359135892),(667,309521885785499997353873580077),(668,1139516821147615385),(671,131407277252710),(672,140203772993638),(673,7969961829224621981798),(674,1031442525658071142),(676,1031441426146426982),(678,1071984266945257574),(679,869299193835266217),(680,1062975419631042662),(682,7969961824275611672678),(683,7121267469050499432550),(685,70126036357782601903390822),(686,8781695138458540515430),(690,208915800236139),(691,4503229777422639882737690241204276),(694,1048679),(709,1648378493627318318),(710,140200685985894),(711,16040444007),(718,68724376215577),(720,7969961814379671527572),(731,7919542297),(732,15532708014095745040434),(741,9297983254902872915992),(742,68725315657753),(743,139100771754148),(748,7919566913),(750,14362771575),(752,7919558681),(757,8449369985366539518054),(764,968378385771700377),(765,8781668110260619231334),(777,69218973125754597615673480),(778,14499438098204019703812),(781,116561655046169),(785,3481897),(786,3514653),(787,3547445),(790,69219342060636069860417682),(794,1031424932129742981),(800,16980082845),(801,463926290647719977),(803,3514649),(804,117657945448533),(805,712769),(809,3449129),(810,4722929499900658679856),(811,3547433),(813,3210012722242485723161),(815,3547437),(817,999917878962200774),(818,7933045818130055766118),(824,316950432973813390959104466969),(831,109412279795844),(832,7919443993),(836,3547457),(837,6678482553739794333720),(841,837725059920863261),(842,3481969),(843,99517815881786),(844,900808995714924616),(845,9334921798840795529369),(852,3416405),(853,3449173),(854,267425577478563626761878913092),(856,3383639),(860,774708206148550700),(861,1144006124372000887),(862,3416421),(863,3449189),(867,3383655),(868,756693807639068712),(869,115461003173990),(870,139648849559684),(872,118210252169363),(876,1026909785281298532),(882,810737003167514676),(883,864780198695960640),(885,3416445),(889,1031423831544315944),(893,8191327264457543041126),(894,9408807857626910466201),(896,1134996176338190460),(898,7933005282983690838118),(900,8449568167940607778918),(909,1071982616738316390),(910,1396149973036736550),(915,1387155418165714973),(929,6912925769),(937,8191327264457341788313),(939,846776247359053957),(941,16980123805),(944,6973684503756694421532),(955,905332937783697448),(967,124258908332195),(979,7416487432919978786868),(991,6715430087282637553718),(1010,6715394058485618589750),(1038,1031432078150107238),(1042,68727396278345),(1045,8449581680390569140357),(1048,100616253915238),(1049,6752323570481449033864),(1051,463926290916220973),(1055,99517145063570),(1057,3416373),(1058,1711438235534458939),(1059,139102718173332),(1060,1062975417483559014),(1062,864796144299327633),(1063,169328482099220),(1065,3481957),(1066,7416352317238737576038),(1068,38689352762729740462456840),(1069,1026915284316102803),(1070,3383607),(1071,990909029164671124),(1072,99516809420947),(1076,3514709),(1077,1396220891536728086),(1078,1387164214258737193),(1081,1387164214124494893),(1082,8389320789),(1083,106114550341785),(1085,14020102025496744124445),(1086,720660063086346329),(1087,8560320691077555454115),(1088,963880277393449032),(1092,1135012664918409241),(1093,117661167190105),(1094,15168348338),(1098,117110136389781),(1099,125906229436562),(1100,11806492703663296061465),(1102,1031433178601300070),(1103,15385161086952324571177),(1104,855784546662293651),(1105,8117540287063797440674),(1107,3121521),(1108,855784546461098086),(1109,1715941831134806048),(1111,139102516641949),(1112,16980287676),(1114,963870936913961112),(1115,1139516820879122589),(1116,8389140535),(1117,1603389776487817252),(1118,125908175700131),(1120,963886874261725209),(1124,114861087521699731356549165),(1127,8590647381),(1128,5839167553),(1131,7121258459103539544200),(1132,103366240968851),(1133,959366236768223379),(1135,14020102025498287841309),(1136,968374536876777616),(1137,1531271707766587412),(1138,881479806750528351035208409124),(1139,120960776315028),(1140,125906699329699),(1141,71939646556238516089069670),(1142,103366241099939),(1144,999917878961954963),(1145,106114751733918),(1146,316950433490412276672071237644),(1150,824256599149428880),(1153,869295345141883030),(1154,815242252061605928),(1157,1387138925356941332),(1158,8560320698775009566884),(1161,1711438235534327867),(1163,972894630654935187),(1165,139102516633773),(1167,122060555853971),(1168,6973684503757633945628),(1170,102762421305909871135793181),(1172,1139510223138218132),(1173,1777782),(1174,544758907139085297784979890212),(1175,1048631),(1176,131403519107230),(1178,12550824068),(1180,38690238463181246559756324),(1182,106115422937238),(1184,140200686117008),(1185,1148524019999678624),(1186,140202632290448),(1187,139102986444957),(1189,13577380159482451468333),(1191,1024053),(1193,7121204404911619604625),(1194,8560068465856641007774),(1197,8389304345),(1199,104465887043750),(1200,140200551866512),(1201,10805829785),(1202,8590655543),(1203,13577380167727379226665),(1204,140200551833744),(1205,120960373481631),(1207,855787295844180131),(1211,463926290513543213),(1212,106114751766686),(1213,860289793879400594),(1214,1139516820879155360),(1216,959382182840967301),(1218,8449581680388623073428),(1220,1277980),(1222,140202632290487),(1224,120960776315076),(1225,1441220604597878825),(1226,712789),(1227,720949),(1228,1139529467276206233),(1229,1387141124380139545),(1230,8560320698775009304709),(1231,124259244089522),(1240,1139516820409262233),(1241,279253417023684628),(1244,65289927142860925175013524),(1245,8590532633),(1246,968374537145335961),(1248,1139536614101950617),(1250,8560320698774203957381),(1252,7919542345),(1254,102761941677051505598177305),(1255,139102986444987),(1256,968378385771675801),(1257,959382731254734996),(1260,8560320674582800539781),(1263,720961),(1266,454910296507842580),(1267,8449455562006669402260),(1269,720983),(1270,108312969625746),(1272,8590647321),(1273,959370086871089305),(1275,1031430429688086701),(1278,11437373172956055093273),(1279,4722929492202869096496),(1280,532535),(1281,8389328961),(1285,6752319077326712242228),(1287,972894630655189140),(1288,7969952814327443783828),(1290,139103120826522),(1291,990910129817329812),(1293,8449599696438547390597),(1294,10920927384338698674184),(1300,8389574744),(1301,1024088),(1309,8389328983),(1310,11437373172956323569689),(1311,1139527815861256349),(1313,999917878961709203),(1314,1387164214527172649),(1315,17047142528),(1316,720951),(1318,70376663720009),(1319,14362787959),(1325,15495841543148244836397),(1326,1044928033423917201),(1327,68725181587511),(1329,139651399745625),(1330,8590778456),(1334,139102718173205),(1336,8191327264457341984921),(1337,70376663736393),(1339,8590630985),(1341,1711438235534057517),(1343,1024103),(1344,117659959255191),(1346,13577380158381530390569),(1348,11806492703664705478697),(1349,824258248953725061),(1352,9297974263098257735804),(1353,103366241132707),(1354,104465886912675),(1355,17114710231),(1357,8389140533),(1358,115460667646115),(1362,55012323461460085367480360),(1364,7896030720147173081237),(1367,1148520721599053990),(1372,7084410014100092207265),(1379,105564659392553),(1380,100067638698036),(1383,1148524020133961894),(1385,103366240927781),(1389,15168364722),(1390,38690238368600705240268832),(1394,104465886945443),(1402,15168086163),(1403,100617461989524),(1408,111230473590450124854140973),(1410,1711438235534327853),(1418,972865490711134341),(1428,1135009372893569078),(1430,7859258841836089974932),(1433,990910679572963476),(1437,1031445275444158665),(1439,16980476117),(1442,869298093518225553),(1444,13577380159482451329069),(1449,990910679707459780),(1450,534854781217969167059612000392),(1453,1044928033423794309),(1467,139102516682933),(1468,13134568224770857803817),(1469,811073),(1470,966721),(1472,843864),(1476,1603372185442639973),(1477,712777),(1480,104466155495590),(1487,9297974259800998035580),(1490,4722929499900188860452),(1491,1148518522240229545),(1497,100617260679327),(1500,138554371449009),(1501,106115422937254),(1502,316950433490380751474679685132),(1505,8449599694786998206597),(1510,1711438235534549100),(1519,1387137825308483604),(1522,846776246755074181),(1535,1031445275377049801),(1538,990910679573217413),(1539,139102516633757),(1541,125357748953225),(1542,16980353052),(1545,17114521790),(1550,139102516519069),(1555,999920077649633427),(1557,139654957080604),(1558,138551350722624),(1559,1711436585864306753),(1562,5704785945),(1565,4899479577)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2442044 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x88c5d383cf1415 0x4e6020804d0f56 0x2240868963026d 0x56402080530272) (w 0xbbc029810e8083 0x10407380d70dca 0x45447e813a821f 0x35c37282ef02b2)) (q (w 0x4e6087804101ce 0x10407380d70261 0x10540e788ba8263 0x1e6c0ff83e910aa) (w 0x252c36a86bd14e6 0x16142e285710c1e 0x84231850b0bf6 0x87c0ac80170f4a))) (q (q (w 0x4e408682c70efa 0x10407380d70dca 0x4aa0b2c131021e 0x35c094879b08fe) (w 0x59401b81310082 0xca094c02108c6 0x79c206412b83fe 0x4ac01b81590066)) (q (w 0x4b409881650252 0x118c020810f0272 0x1e7a00bc0170042 0x5e010801711a2) (w 0x23f2019c109001d 0x98402f403780fe 0x35401b8133026e 0x43403f82e5000a)))) (q (q (q (w 0x39435d85d6800b 0x2ecc1db816b08ee 0xb94192807f11fa 0x2201bc237021a) (w 0x11ec4108a7107fe 0x3a4115881704e2 0x2c5409b813b001e 0xc940c2803704c2)) (q (w 0x1fc1728bb311fa 0x160028237021a 0x175a01bc2e5059d 0x7ac05a404188f6) (w 0x17e19082ab0112 0x211a052c2e50149 0xdc441a40b582b2 0x5344f68460821f))) (q (q (w 0x34a094c15904ce 0x10744f685d708ee 0xe7c40f836b0b8a 0xc3c4f9848f0052) (w 0x4a413682e501d2 0x34e17280e9061e 0x53409e809f0589 0x25a41b581af02b2)) (q (w 0x34c0de8a95155e 0x27cc014839f04da 0xa617280e9061e 0x2e7a069c64b0f15) (w 0xf3c069812b86c6 0xa4074830f091e 0x277a069c2e513e6 0xc8401b812d88ee))))) (q (q (q (q (w 0x4a43c8413181d2 0x4c419281090256 0x27cc074830f037a 0xa6069802905ca) (w 0x1e2405288d10f15 0x3dc1a140d38052 0x6bc09e41298352 0x4c613e802c8257)) (q (w 0xee209cc581167d 0x54c1dc41658366 0x13144c8415382ca 0x15542f0878a82cb) (w 0x1df405586810f0a 0x301435c80d70e56 0x534365845b1146 0x26f4002805e82d7))) (q (q (w 0x843c2817393a2 0x11dc23d84830f16 0x5ca0bcc2e50832 0x984172878b0042) (w 0x20c4005802482e7 0x1ae44ca878b0222 0x1064172844910c2 0xe7406940258f26)) (q (w 0x106401287930612 0x34e2e2877d0f06 0xc2406980a50f15 0x963be8419004a) (w 0x35435c81bd0615 0xb9405289bd01ca 0x34c4f5878a81a7 0x106401287850906)))) (q (q (q (w 0x27ac0b940258efa 0x17a069c41902f2 0x34c012417384c2 0xa43c940258efa) (w 0xe743c840298bc6 0x123c3c585c50052 0x34e3be82e501d2 0xaca0bcc48113bd)) (q (w 0xf9423889df034a 0x5e43c5843714fe 0x943c480d30e56 0x116a0c2c7830f22) (w 0x6b64e9819b850a 0xa9a00fc50d003d 0x170c45a81af87d2 0x3c406e800f16fa))) (q (q (w 0x171411383c0837b 0x53410941bf8b86 0x7bc48281bf0bae 0x6f611a81bd15ee) (w 0x374187806910b5 0x10dc54e88a280d3 0x11dc240814d0f16 0x1cac3c482e513be)) (q (w 0x25ec15b8a14837f 0x1e2c21b85c10392 0x3c400789df0902 0x1a40df830f0b9e) (w 0x6f439582e5147e 0x1e2406981850f12 0x1a63c1877d004a 0x51c45182cb08c1)))))) (q (q (q (q (q (w 0xb9444640d3829a 0x10dc13e816a830b 0x5ae2e185c50f16 0x5ac01486810e55) (w 0x943c480690f0a 0x2252014c7830efa 0xc3c074816b916a 0x10dc21d82e5107e)) (q (w 0x123c5c5878a837b 0x943c482e501d2 0x9603487850efa 0x1cac034859d0f09) (w 0x1e0c0148791004a 0xa60d48602804b 0x1e0c30784a30049 0x1a613e8b52804b))) (q (q (w 0x6fe055892b08b1 0x940e0c1a91319 0x5dc04440258f26 0x28605083b282ef) (w 0x726012849f0efd 0x1dfa0f2c2850675 0x9420f3c025125e 0x109c21b82b70146)) (q (w 0x12243c5872b050a 0x7b61f6847708fe 0x7be0128a490efd 0x14343c741ed83da) (w 0xc659980308407 0x25820f3c60f03cd 0x9f422d4213863a 0x7b43c24237886e)))) (q (q (q (w 0x7260e4879083db 0xcec16281b70669 0x4e40e441b789f6 0x117209cc1ed06ea) (w 0x3420e4c3d501e2 0xc1a068c0e900aa 0x2f44a041ed84c2 0x90613c81a51826)) (q (w 0x1e120f3c1e70f06 0x1e242e381e71392 0x1e4c012877f0272 0x1e2423d81ee804b) (w 0x96012878b0272 0x12b209cc2590d35 0x1e620f3c43704fa 0x22bc1af836508a6))) (q (q (w 0x1ccc07180b483df 0x2d6457835f03de 0x2d40f7c75b0fb9 0x91645781ee816b) (w 0x120447284370fbd 0x1ccc3338853132e 0x54405d80e30a2a 0xd4c3e282db09a2)) (q (w 0x1e640f48b3f0ac6 0x51c423835f06ca 0x91c1ba87e2848f 0x9141af87d906be) (w 0x2d601280b503de 0x7be47384771491 0x2d41b489350b81 0x170205ac4390886))))) (q (q (q (q (w 0x9c29080b5060a 0x17bc21c81ef0afa 0xc1445e86e6804f 0x10e40f780dd01e2) (w 0x6fc3cc40b58bde 0x10e42f78027016a 0x2ac4e44027967e 0x55e0cc8156816b)) (q (w 0x1aa41e383bf07f9 0x1dc20dfc5790ad6 0xd7401241ef84f6 0xd744bb8024848b) (w 0x92605e8944848f 0xc8a109c2130c05 0x10ac162424b92d2 0x3dc22885f0849b))) (q (q (w 0x94e61a872c84a3 0x89c02e42558f3e 0x25f4012405d8932 0x170c13787a884b3) (w 0x11dc0d286630f4e 0x12043d084890f36 0x9a63d584870f3e 0x198c138c3fb05e5)) (q (w 0xa7e0a68b53034a 0x1e7c3cd82690f56 0x120424384890f42 0x22e43cc426988ee) (w 0x9840a38254854f 0x18242ba859a84ab 0x18242ba86708557 0x1ca43bc87490866)))) (q (q (q (w 0x229c15542b38ee2 0xaca155c609160a 0x229c2f642b38c92 0x1cf2165c57512ce) (w 0x142c00742cf9182 0xb5661a874085a7 0x92124c1a90491 0x9e40044287850e)) (q (w 0xbb6136858285af 0x9ec0d8843709b9 0x1304326819285ff 0x5e00b87948327) (w 0x2f2182c1a5065d 0xc32183c279034a 0x7a02dc30b00b6 0x10ec1d283e70bd6))) (q (q (w 0x4b4236401f886e 0x304c2fe843d062f 0x1cf4567873307ca 0x2ac39687470b8a) (w 0x139418b431f8b86 0x1cb43a38acf0e66 0xc7c0ca85bb0156 0x170c2e2873d07ca)) (q (w 0x183c2948a5a832b 0xb4c1728ada863f 0x1cb42e2873d0aaa 0x1cf413c85c30156) (w 0xa244e242d38b8a 0x171423543278416 0x14fc20943298e8e 0x2384303804b03fe))))))) (q (q (q (q (q (q (w 0xf9413c86fb0642 0x171439e8329045a 0x170c16981950e8e 0x20c03e84748097) (w 0x16ec18b407d8b76 0xca403e8acf0e66 0x1cf43a380ab0e5a 0x17fa03ec5c30b8a)) (q (w 0x170c194807d0a1e 0x180c3a3407d8e8e 0x12c17e87368107 0x6563a383870e66) (w 0x1cf40ca899f0e75 0x2ac39682e50b8a 0x9203ec08300fa 0x69403e4083840e))) (q (q (w 0x1f62e2873d0e8e 0x65611383e914b9 0x92103c451167d 0x28c19842d389fe) (w 0x1d1c0d487470676 0x183c055842501ee 0x192439d43178e66 0xebc2188c131676)) (q (w 0x11dc19d82f30146 0x1d1c05581a90bae 0xca607b8491062e 0x6dc19d81a51115) (w 0x265c2c6847709f6 0xca43a041b7848e 0x1cc416d8747036e 0x3dc18b8491068e)))) (q (q (q (w 0xcec0cf814e836f 0xadc21e88f10962 0x6de0db872c848f 0xcea16dc1ff0941) (w 0x13fc0db4317856e 0x183c2b1859a8653 0x12441ac8733057e 0x16141948025036e)) (q (w 0x1cf40d285ff078a 0x1a1c34a874711a2 0x1ccc15f860f0746 0x940db849106b2) (w 0x2a439e43298652 0x534307856d0262 0xd6439983290e76 0xa41b781b70922))) (q (q (w 0x15c454241b78e8e 0x12fc14a8a1c8653 0x2d22021c62b0086 0xd8c01242958576) (w 0x10b426186a4865f 0xd1e0db8744866b 0xd8e408841b105d 0x186a1b4c5c70bc1)) (q (w 0x22c440688170482 0x1f721aec48706ba 0x1f7c3f487d9053e 0x121c244847706ba) (w 0x3a444b8a1086bb 0xe16008879e86f3 0xaa1c7c1591331 0x54a015c5bb1302))))) (q (q (q (q (w 0x21e043838b0926 0x2b609d80ad0279 0xeb63af8c2b128d 0x3a1d8c8d90e01) (w 0x2364474837907b2 0x9a439642938526 0x42c0fb89ec876f 0x11740d884e1130a)) (q (w 0x1da2085c0e9086e 0x921dfc7af0042 0x182427c428d851a 0x4e609c85388783) (w 0x11ba131c2630049 0x3dc18243d584fa 0xf7e13d833a860b 0xfbe330885d018d))) (q (q (w 0x6b607481590359 0x2821fbc2790a85 0xdec5dd893d0682 0xd561aa802486f7) (w 0x921b0c3610049 0xd6c012434f869e 0xb46168802486b7 0x920fcc1f90049)) (q (w 0x7cc0124205840a 0xd261a4802483e7 0xdb21a8c3510049 0x9b41b5436d84da) (w 0x846136821086d7 0x92166c2cd0049 0x1b4012436786ce 0xa0e141802480db)))) (q (q (q (w 0x92038c26d00e1 0x1ac01242c98592 0xfe646b802480d7 0x921fdc9290049) (w 0x9b456343fd92f2 0x100e4fb802487ff 0x712206c9430049 0x25bc01241c584da)) (q (w 0x10664f380248827 0x9220ecc1d0049 0x9b428844258fca 0x11264aa8024885f) (w 0x920b0c26d02c1 0xb1c012444f8a5a 0x1156136885a858f 0x9222bca930049))) (q (q (w 0x1d5c01244598a9e 0x119e48d802488bb 0x21a012c35d0049 0x1154430408784da) (w 0xd7619788b084db 0xe9216ac2d50fc5 0xb0c56e4205840a 0x113c102831088d7)) (q (w 0xc4642f845f040b 0x1b6216ac2d51021 0x117e22788d908ba 0x1ebc3db8c350e5d) (w 0x22540e78af688db 0x11c60de86cb09e2 0x11d630780290fd1 0xabc54b80410fbd)))))) (q (q (q (q (q (w 0xc5423a817f0736 0x11e630787e90b8e 0x10c414484010a61 0xabc094833b0b1e) (w 0x11042ff8331112e 0x3dc23c84b10b76 0x1fa40d486090fce 0x11d418a884d0c1e)) (q (w 0x1cdc61a87f48253 0x1d1461a88148663 0x11e6340880088eb 0x10620ddc60b0375) (w 0x5a206ec2eb01ba 0xabc1ee41698ade 0xe0c16483b2890b 0x966122825910ee))) (q (q (w 0x142fc81731379 0x225a0b9c2e50042 0x1254214808d0162 0x13409e408d80de) (w 0x96c007404d81ca 0x6c420640b1835e 0x5f6176817c84b7 0x12f20e8c2ef03a1)) (q (w 0x10e410e43838842 0x108617488bc881b 0x342203c60b080d 0x245c1bc40818102) (w 0x3461e9849b01d2 0x1a4a1bcc27d11e1 0x28f43ea448f948a 0x298a249c745103e)))) (q (q (q (w 0x174c24384090096 0xb2025c7c30bb6 0x17143d58821098a 0x174c08784770156) (w 0x12c2b688170bb6 0x2622025c60f1402 0xa8409b414b8296 0x10d2150c26103da)) (q (w 0x102602587e906e2 0x10d618684571129 0x125620484a30f55 0x10a24bc94f1069) (w 0x239441740438c2a 0x2cfc5ff84370ac6 0x120440b8821029a 0x77405585d70b6e))) (q (q (w 0x199c429815f1002 0x10243d580c317be 0x13a441040c3888e 0x11dc241847b1002) (w 0x774103881683bb 0x126620487ab132e 0x1b2c40087431041 0x1b3421c8375048e)) (q (w 0x5341338a1b139e 0x2ac0ee85d6848f 0x91a0eec4090f56 0x12640ee881702b2) (w 0x30c3a3844702a2 0x111a061c60f0fd2 0x30c30787e9075a 0x1d1c2db88168187))))) (q (q (q (q (w 0x2ac12282591162 0x30c22384090f56 0x1f0c24a860f0fd2 0x111c0ba80148187) (w 0x56061877b0f86 0x1d1c20482a50f55 0x30c3bd800302eb 0xdd423c41dd8f86)) (q (w 0x91e20487ab0156 0x265c4728481096d 0x158c123882f03d2 0x77440b814d167e) (w 0x1d1c4cd866710a6 0x5040018989048a 0x1eac30787e9116e 0x30c3bd87c30812))) (q (q (w 0x125422380150fae 0x30e0cb8988802b 0x7a0a0c47b132d 0x89c0378709133a) (w 0x262200fc89d07d6 0x83416689b10e4e 0x10243d581390fae 0x301c4c44139802a)) (q (w 0x14c02c8430832f 0x1fa40d882c5015a 0x17d41af80fa83bb 0x10243f481dd03da) (w 0x9840f689d900b2 0x272440080590ab2 0x205c24a860f0fd2 0x10243d583150156)))) (q (q (q (w 0x208207dc0f7002a 0x175c19d847f056e 0x128c30787e90362 0x3ec0ac83751002) (w 0x10243d580ab01ee 0x2cfc228824481f7 0x3ec02587e91162 0x3fc43580fc8097)) (q (w 0x200423d820f1042 0x198442e89c90bae 0x2ac3f481b10272 0x20bc00a84090f56) (w 0x2804025881701f6 0x10ec596404b802a 0x35e1e9862d01ae 0x3ee05883d70e09))) (q (q (w 0x20d2025c04b021d 0xc5a07ec3711382 0x53441087e90362 0x24bc23b847f0c1e) (w 0x1eac07e8801132e 0xdc441a80150812 0x4e612287e881fb 0x2cfc2b1843911c9)) (q (w 0x199c42981e3029a 0x20bc1b8883510da 0x54025877b01fa 0x20d2025c4090f56) (w 0x6c418b837101ee 0x11ec30788210fd2 0xc545248a4704c2 0x1eac00a80b51002)))))))) (q (q (q (q (q (q (q (w 0x12e02588170812 0x298c2eb40fd82ea 0x20bc07e881706ea 0x12c20487ab0156) (w 0x214c21b88e481fb 0x21cc24086671042 0x5416c814d132e 0x10243d581e9102e)) (q (w 0x12c3a380fd0ae2 0x5620487ab092e 0x43c30781391161 0x1eac2518015102e) (w 0x91424840158812 0x2ac2db801481fb 0x10243d5804b0e8e 0x12e1ad8988802b))) (q (q (w 0xf22071c0e31311 0x2622087c053015a 0x19044c441398312 0x224114824a82eb) (w 0x7bc23b89ea8313 0x7be2e2882483bb 0x1daa000c1bf0001 0x1d942e388250492)) (q (w 0x21d43b886fd04f6 0x1da400a83590ef2 0x15d432a41bf8e52 0x16140a982b10c12) (w 0xe1c5678605055a 0x297c3b24229834a 0x543b885df0452 0x1dc400a82410ed6)))) (q (q (q (w 0x90423182b28483 0x1de43b381bf0242 0xd641aa83570682 0x77408941bf8ed2) (w 0x16a43b2844d05ca 0x30d439485d512ca 0x24bc3b241138d56 0x44c241876b02e6)) (q (w 0xd243b3887b0dde 0x26543b88c350e52 0x77625c81bf0c16 0x120c0d282130ed5) (w 0x1dc461a872908ee 0x44c3778b048427 0x12e40ee836b0426 0x541cf87790c16))) (q (q (w 0x5444ca8771037e 0x30d4394839f060a 0x6fc00a89950ee2 0x3840528aa48227) (w 0xd943bc8c350e52 0x44c4c487611242 0x44e0df89950ee2 0x1dac08884890e51)) (q (w 0x69421b877707aa 0x543b887650836 0x1dbc13785c50b8e 0xa7c00a41bf8226) (w 0x103c39484890ed6 0x11dc0df8779029a 0x1ca20eec1130ede 0x7743b884811332))))) (q (q (q (q (w 0x1de423b81130ede 0x1dc20dfc9df037e 0x1dbc23b827d1476 0x1da41ac87790226) (w 0x42c17f41dd837e 0x11fc24487710e52 0x127c3b2410b8ed6 0x6fc3b483590ef2)) (q (w 0x2bdc5c487748427 0x120439480e901a2 0x155a068c60914ca 0x1ca2120c2e50102) (w 0x344120824793e2 0x92630484370ee2 0x155436480990029 0x182412082470ee2))) (q (q (w 0x21c18381888133 0x1b22043c771002a 0x3443b8808701b6 0xb9412481c90132) (w 0x774089876f0426 0x1d9c53d86ef0d7e 0x1de430483550682 0x21e0df876906b2)) (q (w 0x1dc411485c70ec9 0x42c2e885c5002a 0x177c0ee8609010e 0xd541a087790ece) (w 0x1dbc0df876906b2 0x3bc4c440878226 0x3460558ac88133 0x36e3ca82a70f51)))) (q (q (q (w 0x52014c0290029 0x180c00a40ef8352 0x44e42181e08217 0x237c1bb864d0321) (w 0x1b542ba856505ba 0x1a0c1d183ab02e2 0x183437c87350226 0x15b42c54189857e)) (q (w 0x24c04782730abe 0xeac36a857500e6 0x183415f81130d06 0x3040eb86cf0cbe) (w 0x189c06787350df2 0x12ea039c1890dea 0x1b542ba8073052e 0x1a0c1d183ab02e2))) (q (q (w 0x75c15f860d0226 0x33c39a86f90182 0x1d140c486f50c4e 0x23e16787de80e7) (w 0x1f62049c1070fb9 0x30d43b740c18662 0x12044cb40cf8ed2 0xf7413d89b88227)) (q (w 0x1aa435e800082e3 0x8b40bb40018906 0x13620bbc323064a 0x55413a825d04be) (w 0x249422580cb017e 0x1b0c32f886911c6 0xf1c241851d0d8a 0x12043dc40bf8866)))))) (q (q (q (q (q (w 0x55624384ee8197 0x1f9a0c4c2b707bd 0x28ac3d4419188ea 0x106c00a41a9876e) (w 0x3e611680f8837f 0x301434c82b706f1 0x222c30d843708ee 0x2c36541c98242)) (q (w 0x10dc0e480150836 0x726090888b0c36 0x10dc0d2833d07a9 0x4840e4888b0c36) (w 0x69630d8285002a 0x4f42ab801d141d 0xa3200ec0e7008e 0x11e1fc82cd04d6))) (q (q (w 0x20c2073c2991311 0x15409541c98222 0x4ae0b7898880ab 0x5202ac26100a9) (w 0x96c00a416f8722 0x10e40ac819a83af 0x2ccc102419b81d2 0x1bf43de41dd88b6)) (q (w 0x171c3d280151036 0x30ba0f0c0ab0b8a 0x22642e986830dd6 0x3fc05d89b2840b) (w 0x8a61a589888427 0x52120c34f1311 0x28419241c18382 0x1ffa050c2e512be)))) (q (q (q (w 0x30d40db42479876 0x10744c44249820e 0x45c0ea846e8497 0x30d41428106822f) (w 0x55e0ab898883ab 0x8444e846307cd 0xae01580d684b3 0x1f7a06bc3cb0669)) (q (w 0x692089c7990226 0x91428d41a58912 0x96e17288a8848b 0x2a2a12ec35508b9) (w 0x98418e425f81e2 0x9ce13084e884d7 0x25213ac06f064d 0x118c0b940958876))) (q (q (w 0x2361ac808c82e7 0x172146c5c71391 0xaec155405d84b2 0xa6618082f8852f) (w 0x11aa012c4810049 0xe1c00a429f8c1a 0xaae1c08014854f 0x52156c5410029)) (q (w 0xe5c00a42b38732 0xbe61c4801485bb 0x52182c38b0029 0xe4c00a4307872a) (w 0xc5e3028014862b 0x5218ec6010029 0x5144c440158bfe 0x3860708988828b))))) (q (q (q (q (w 0x262206cc0d91311 0xd7c4c4432786ae 0xcf61b28988866b 0x26221a0c3451311) (w 0x13444c4434586a6 0x68e0d189888697 0x26220d0c1a11311 0x3ac4c4416382c6)) (q (w 0x37e06f898881d7 0x2622036c06d1311 0x6644c4406b80d6 0xd3e1b389888333) (w 0x26221a9c3611311 0x59c4c4416d82da 0x53e0a8814e82cf 0x3d2038c15100e1))) (q (q (w 0x5441b640f582a2 0x6d60a881b486af 0x520a8c15106d5 0xd6e34a85990b0a) (w 0xcec05181990111 0x54211810a8333 0xdbc26a810a86bf 0x7fc053436188fa)) (q (w 0x13c06f813c86cb 0xd1410687c4809f 0x10e449640df869e 0x2de41e1816486cf) (w 0x30c23041658ac6 0xa14473436b81c6 0xd7e077835e86db 0xdc6427821707dd)))) (q (q (q (w 0x99c1d481d10dcd 0x11fc04987d9029a 0x253c2eb87e708f6 0x2d404941d18156) (w 0x11bc37d84370fb2 0x4442eb82b708ee 0x74605581d10fbe 0x1bec1b780ff1365)) (q (w 0x1f7c3ec82b70216 0xdde23b847b016a 0x22c401381650fc5 0x11dc1bb8093167e) (w 0x182442987e70bae 0x1ebc427892f0cce 0x29b40b2c0ab03a2 0x74605581f502b2))) (q (q (w 0x11ec19d82b70fbd 0x7d6606899708ee 0x33409c894f0fce 0x5960b281d10126) (w 0x120404982770fbd 0x1ccc4cb81a5090e 0xf9400c416582ca 0x120414480930fbe)) (q (w 0x1ccc23b81a5090e 0x7462db80928033 0x28aa0b6c06b02d9 0x142c0e343778906) (w 0xe06153810a838f 0x4f4099827b023d 0xc1417c80888267 0x52c19383ba870f))))))) (q (q (q (q (q (q (w 0x3c0fb83f08713 0xa343ff438b81ea 0x186c2418736851b 0x7a60f484ec8723) (w 0x1ab21c9c2b70029 0x16a40558385078e 0x28043f143958b4e 0x5943b443978f7a)) (q (w 0xe6615b800882cb 0x4aa1d4c8ed1129 0x30c0ee40238046 0x285a1d6c09906a6) (w 0x17d21e4c0990186 0x8c1b54345868a 0x104413a870087ab 0x2d6c0f8870087af))) (q (q (w 0x2ec07f837110aa 0x6c40f6820f015a 0x1640bd87c104c2 0x27341b983d0815b) (w 0x11440a862b0866 0x73c0098091121a 0x20b418d890b024a 0x1aa442182d90ffe)) (q (w 0x31c33a86470cde 0x4e2e384810202 0x1162a482430c25 0x24621f8215001d) (w 0x171c02285b71029 0x1f0407d874507ca 0x3ee4168279044e 0x2052080c27f0e89)))) (q (q (q (w 0x89c3e08101028e 0x23443f3412584c2 0xf5c40a87a9015a 0x2b611085590056) (w 0x1ea401a80bb0025 0x8041218415074a 0x15241e9899d008a 0x2b43a28101102a)) (q (w 0x1f0407d881f024a 0x156410b8221044e 0x20b403787790ffe 0x17142f087448027) (w 0x1ffc2ac80ed103e 0x205201ac06f0ef2 0x171401a802b0082 0x1bc00980ed103e))) (q (q (w 0x1de43ff882d0ab2 0xae13183368027 0x207a01ac2a70771 0x2d43ff86650282) (w 0xb943d488150b7e 0x56400e40418aae 0xbc438081b10082 0x277a00ec55705de)) (q (w 0x176a020c30104d2 0x2b6180804584d2 0x17c42fa8451065d 0x30d404988951786) (w 0xba4175800f073e 0x28043e040bb8082 0x11dc1728a2b01db 0xbac00785bf180a))))) (q (q (q (q (w 0xe7c61a809305d2 0x1ef205dc0bb0082 0x2ea07dc82d1172 0xadc08540bb83aa) (w 0x4961758a908203 0x1d4a0eac0e10625 0x1f020f6c27b0356 0x90e2e285c70042)) (q (w 0xc72131c995103d 0x51419c427f86de 0x26416a41458482 0xcbc22f424181c2) (w 0x34c3fd42eb905a 0xbac3a082d51876 0x34e416839f07f6 0x1b62175c35d1059))) (q (q (w 0xb5407280d508ae 0x20b419780d305d6 0x3561ce80d3873e 0x512015c3150055) (w 0x228436c4145860e 0x1ef40b7845d0826 0xe7c16a83491402 0x17e4467881a85d7)) (q (w 0xb54083860f060f 0x21d40104315873e 0xc6c4c987748637 0x12e448986f50d12) (w 0xdbc16a81070c1e 0x2cc43e431b873e 0x11740b386d913be 0xd4c120806b0342)))) (q (q (q (w 0xacc16e80890636 0x34c17587d1062a 0xc4a0b3c39f05aa 0xc1a120c3530482) (w 0x59c0f982410636 0xb5408380d30c1e 0x3ec17587d1073e 0xe62069c0d30bc6)) (q (w 0x66c06940fb84f6 0xf940d285da82cf 0xbae2e18241837e 0x183c06a85c51036) (w 0x34e0b3874101a6 0x225410f8bb30891 0x3560fc82e515ee 0x8440f582dd1529))) (q (q (w 0x5da027c04f027a 0x4f60d0808905ba 0xf3c419822d03d5 0xcdc0e2832282cf) (w 0xc8a0bbc22902de 0xd2c2fa41a185ba 0x5bc19241c5867a 0x8fc01c801a8423)) (q (w 0xb741d186850ca6 0x11844f68a9506de 0x2bdc13681cf02b2 0x6b43ba82b9072e) (w 0x183c069839f01d2 0x5e43a0401b850a 0x15b401641798036 0x1fec0bc881b091a)))))) (q (q (q (q (q (w 0x1d04142860f1376 0x2344083401b8036 0x394052402d8036 0x9b42b6822b0db2) (w 0xb440d8021137a 0xb54172860f01a6 0x1ef200dc39f0036 0x2d1200dc01b1402)) (q (w 0xb441c3402d8366 0x28615380a081a7 0x39615b840b1035 0x39400d83810fc5) (w 0xadc05e40e58f7a 0x121c1f28362820f 0x17342e8881b034a 0x3942e38a7f0c12))) (q (q (w 0xc440a3802281cb 0x8e04c83ad0186 0xaa0bcc1ab0215 0x126c040402b85ce) (w 0x87e0d882a08103 0x9ba04ec09d027d 0x1d0400d87e303c2 0x122c41640e581ca)) (q (w 0x6e00d87e301ca 0x3961e2845101f9 0x98409fc0ef0675 0x8a61c3810a83c3) (w 0x9b607b81b10311 0x4fa0bac34f02e9 0xc043f1413f81ee 0x39600d87a501ca)))) (q (q (q (w 0xa8619d8963029d 0xd4421c80ef0962 0x5340ac82671162 0x6c4a787a485ab) (w 0xf5200dc0e5105a 0x396061815901c6 0xed2173c8cf0041 0x12c0d183bb01a6)) (q (w 0xaac1a083b48097 0x5e447940d38296 0x68e15381798772 0xf72088c11103cd) (w 0x5bc5c84307855a 0xe0415b811a8623 0x88c481832305e2 0xa9c001819f09f6))) (q (q (w 0x46e0d583808007 0xeaa001c0030345 0x1b9a03ac68900ea 0x1174189810903e6) (w 0x1f64130828f006e 0x24c070860906ee 0x4e43cc83530046 0x9341944023929e)) (q (w 0x1f6425986d704c2 0x18241bb83c100f6 0x131a0d1c01b0272 0x1afc37785770c12) (w 0x5641b583c30a3a 0x15dc0b081a30126 0x8e00d87690046 0x1e6c0b0c4831405))))) (q (q (q (q (w 0x2220f9ca9b0347 0x5843e3802b028a 0x2114035806d0d2e 0x1ec25986ef0256) (w 0xd4c2b7860b0782 0x7cc070835315a6 0xadc2b3402b8036 0x29fc035c5c50bba)) (q (w 0x2a6c45c879504de 0x8c015826107da 0x9342d1406d8272 0xf0403d84b30dae) (w 0x2b4c2b782c30c16 0x98403680e106a6 0x6c01181390056 0x182c53b876a8057))) (q (q (w 0x1d8a036c02b0046 0x59c482412b929e 0x28043b280050626 0xd4c070860b0ada) (w 0xac03681390256 0x444068402b8046 0xeb4137806d8bba 0xae015809302b2)) (q (w 0x1d436286f50371 0xc4a0a2c1df0572 0x22e43b28005009e 0x128c3b1808701c2) (w 0x1dac130804f8c16 0xac0a2813906ee 0x6c09080230c16 0x56402780e482cf)))) (q (q (q (w 0x1d8c04381670126 0x182c01584a3028a 0x4e4090801b0046 0xae19e85f48047) (w 0xc04027c1750fcd 0xbf43ff40e58046 0x1f042e5813482cf 0x8fc50088cf0072)) (q (w 0x183c09086c50cae 0x2dec28c40398586 0x1f040b9881e826b 0x6e63078a01119e) (w 0x13c0ba87a902ce 0x1ea2027c0e50046 0x5d60ac83ad0496 0x3940ba804f0125))) (q (q (w 0xe409a404f8046 0x15c40ef816704c2 0x171440f40398036 0x24c2e980c3081e) (w 0xc043d480e10072 0x8c09c87e70c1e 0x4e40fa4039809e 0x396606802b0f32)) (q (w 0xc7c2c280ef0029 0x37a072c01b01ca 0x2df436287990c4e 0x22c403683c30a3a) (w 0x24c2b8815906d6 0xe4606802b01ca 0xe600d804f03be 0x303401583010ec5))))))))) (q (q (q (q (q (q (q (q (w 0x8c01c87690ef2 0xe630484a48047 0x30c04c82b503b9 0x1e641a980390126) (w 0x1f9c0118609129e 0x1e641528092809f 0xd3c01588b101bf 0x8c399804f181a)) (q (w 0x280403e846c809f 0x3ac00740e5873a 0x6dc072819081d7 0x4d622180e5986a) (w 0x2640ee84771405 0x5d654d872d06a6 0x7ce54d82691405 0x7cc0fac3530869))) (q (q (w 0x24c06181750176 0x5d6011804f026a 0x2640ee8147048d 0x24c06187a906a6) (w 0x92c0ba8301068e 0x8c02781350126 0x4d62e287de809f 0x256c04985d30792)) (q (w 0x18244dd87990fb2 0x51e0118733129e 0x42c13c82af0331 0x1a0415b83930fb2) (w 0xac3cc80ab0226 0x1ccc0a387e7181a 0x48c11f41478046 0x227c34186510376)))) (q (q (q (w 0x77c501860b028a 0x30ec3cd41238572 0x7143ff41458602 0x30d404981451876) (w 0x183c054881e828b 0x51402083c9038a 0x48c1a38c350126 0x51c011801b009e)) (q (w 0x2ec043830c809f 0xc043b180cf0132 0x13c3b480230e52 0x13e4a787988047) (w 0xe4c19d84850215 0x11ec3ef80a9856e 0x27943ec899704c2 0x33607b81e3019a))) (q (q (w 0x5640b2850306cd 0x78c07b80cd0126 0x33602787e70f32 0x158c14c819d02c9) (w 0xa940498b3f1162 0x13c3f380cd036e 0x2a066c79903c6 0x76c159822b00be)) (q (w 0x26f42d085f914e2 0x9ec24f87af05ca 0x6c01180cd056e 0x2c4ca87de8017) (w 0x8c066819b0126 0x9043ef400b8036 0x9bc02fc5c30b8a 0x2c399895b0126))))) (q (q (q (q (w 0x28c0da400b8c12 0x3dc05441238676 0x1f7c0a2c27b0153 0x16da0bac995028f) (w 0x604091419d8b8a 0x9e4085847301ee 0x6743ef82b707ca 0x121c0c38b810fb2)) (q (w 0xffc0ef8175036e 0x24a091c2d30ae2 0x17820bac123071e 0x61e3ef81818b8a) (w 0x9f40348271084d 0x6dc0c382b7037e 0x48c049814d02ea 0x8c066800b0fce))) (q (q (w 0x16b4356400b8036 0x1a62bb83c70a6e 0x2df2066c0f70675 0x342091c00b0bba) (w 0x1ae13785c300d6 0x24c54d860b14ee 0x2a43d4417584f6 0x48c13d81750602)) (q (w 0xa7406b40a98016 0x1afc4c9802f0a2e 0x1bbc32a86890cae 0x62c2d285a70dea) (w 0x174c2f689ff031e 0x29dc161856f053e 0x8c017c60b0972 0x35e00d80930016)))) (q (q (q (w 0xf7404480f705f5 0x1ffa091c261055a 0x5d63078a7705a6 0x5d60ba82d30371) (w 0x1614342827f1511 0x6c0ba831f0a52 0x24c00580d70c1e 0xbc1a340a98152)) (q (w 0x6c04980a9186a 0x2df2017c00b0046 0x2c017806d80da 0x28aa054c02f0336) (w 0x35e54d872d04d2 0x35e06b8041068d 0x27c42e982eb0f71 0x5d6500860b0e5e))) (q (q (w 0x8120c3c07d04dd 0x6c0ba81870c16 0x8c005802f0152 0xec0d3868682eb) (w 0x21641d5803d007e 0x183c2b882b903be 0x170c13b881e8077 0x277c2e989f1034a)) (q (w 0xbc06b835d0c1e 0x2a40ba83470016 0xd1c0c6803a807b 0x5d401e801b0886) (w 0x8c005802f0152 0x17140b987708017 0xddc3b5826f0256 0x1dc2017ca010eca)))))) (q (q (q (q (q (w 0x28043b281110816 0x2c3b4802f0126 0xee0438490805f 0x183c01d84a30ec5) (w 0x2c3b4802f0ef2 0x1d8c0438434805f 0x1ca405d80cf0602 0xbe0058769005e)) (q (w 0x1d9201dc2770349 0x171c3b5877102e6 0xe740b087630b8a 0x33c25c872903d2) (w 0x2c3b480230126 0xf600d802f0aee 0x444344842f0e51 0x171461787710dea))) (q (q (w 0x182c500839d0eca 0xbc00587690046 0xe82011c03d0036 0x1da41808763010e) (w 0xbc00580230ef2 0x4e407082648017 0x21d424f83be8047 0x24c0058039046a)) (q (w 0x17142e383be805f 0x2a611181a0807b 0x3a418782851665 0x17c2e940cf82b2) (w 0xbc06787330c12 0xbe005804f03f2 0x1f9c16981410f31 0xbc3f38147005e)))) (q (q (q (w 0x17c2db873280bf 0xb4c3cc80ab0126 0xa8202fc02f0fce 0x33e0a6815904ce) (w 0x33c39980250bad 0x92c23380ef142a 0xb4c3cc80ab00be 0x9ba012c02f0fce)) (q (w 0xbe0058235007a 0xbc01ec2510fcd 0x16bc034402f804a 0x24c202fc4b903a6) (w 0x23ac12b804d03da 0x9841f480b107ca 0x1742026c2b700b2 0x1a624183e307ea))) (q (q (w 0x1f9a058c1ad0015 0x1e62067c7af093e 0x74439940d7854a 0x4463d785c7005e) (w 0x4440128207019d 0xbc4448732819f 0x50615984d28223 0x35a088c1110125)) (q (w 0x24c0888c0d0056 0x30b206bc02f0e66 0xbc39987df0902 0x66416e810a8223) (w 0x33c08882b704fa 0x1f620a3c0d70186 0x114c41b811304ee 0x65c01587c50f32))))) (q (q (q (q (w 0x1ccc012801b028e 0xae06b80c3005e 0xbc04980390079 0x5bc572402f804a) (w 0xb9402d86e702a2 0xadc1bc804f04be 0x9400587e70222 0x81c017802b019e)) (q (w 0x9ba012c025005e 0xd4c0ea402b949e 0x234440f402f83f2 0x234401040398056) (w 0xb3a01cc0930072 0xe401ec34710ea 0x34201cc093186a 0x1ecc137856d009a))) (q (q (w 0x118c0108a01084a 0x182c15b827b1486 0xbc06885d6809f 0x12e41ca8a4c805f) (w 0x15bc0278483005e 0x182c23180210126 0x84076402f8072 0x9401c802f08c6)) (q (w 0xd1a017c01b0016 0xe661a872f1172 0x13e03e839d068d 0xbc01280e50125) (w 0x9845aa820e805f 0xb9c05c405b80b2 0x2e6012800b0c16 0x1762067c30101b5)))) (q (q (q (w 0x2e440f847b0486 0xa6a05cc0250016 0x14ec1d382bd0316 0x107c18b83e106de) (w 0x145c58083cb0b0a 0x1b1c34486bf0d2a 0x1ba437a86ef0de2 0xafc3068b0513fe)) (q (w 0x12e400d85030aee 0x118c01080ce81af 0x36e45c87b2819f 0x1efc02685c301ad) (w 0x36c02c80231402 0xadc52184630042 0x2c05c80cf04f6 0x84076802502c2))) (q (q (w 0x9400580b908c6 0xf2010c02f0126 0x940108093186a 0x16e417186a28047) (w 0xf34222842d03b2 0x27fc3778ba50796 0x101c2ef8a6500a2 0x5dc1be87310966)) (q (w 0x15dc37c873502ae 0x1f41a381610c16 0xafc28182e5186a 0x7fc0ca805701ae) (w 0x50434580890116 0x1f417288f10152 0x8c15b82790072 0xd1c39681610662))))))) (q (q (q (q (q (q (w 0x6c017802100e6 0x940498c350016 0x48c4b180cc8043 0x8e13080ef002a) (w 0x2df2017c0ef0685 0x6dc0a28025149e 0x840128093186a 0x30d40db860f05ce)) (q (w 0x2c01080250126 0x173c46c84a68043 0xe63d087cd069a 0x8201ec0b10041) (w 0xf6012803d00da 0x1cba026ca010049 0xf43a2804d030e 0x1464458a28807b))) (q (q (w 0x1ce061809908b5 0x2322044c3a90851 0x60c35e81430706 0x2c62bb86eb09b6) (w 0x7d405cc3b713bd 0x2ec18081210042 0xf2066c025007a 0x293a067c0250082)) (q (w 0x174c2b6836f04b6 0xafc05886830746 0x26411b860b0036 0x2c06180cd019e) (w 0x2c60108443004a 0xfa406a8277149d 0x28ac0d2826f0b86 0x33e0b58af6819b)))) (q (q (q (w 0x2f32066c0cd0081 0x182c5be82bf1156 0x2c40c680cd0aee 0xf400d80210016) (w 0x1dc03940b1804a 0x6f412f80c30132 0x27c04d800880e7 0x45c4708895058e)) (q (w 0x2bdc15b81e704fa 0x6f409081f9019e 0xcfa03bc0bb0152 0x2b940e5800f0166) (w 0x5bc10885c104b6 0x224039807702a2 0x1ea43e0825f037a 0xc0405d804d0162))) (q (q (w 0x84012800b007a 0x280400b80b8807b 0x136458833d0602 0xd7416a8041036d) (w 0x5c07480308083 0x53413381591402 0x11c43dc40178602 0x170c34181310d7a)) (q (w 0x27c42e983ab1402 0x5c0db80ad031a 0x183c0268041057e 0xf40a68b3f0ac6) (w 0x6c00580250042 0xff200bc04b0017 0x27409940218236 0x87c1da84550292))))) (q (q (q (q (w 0x52c07083130712 0x10146054025864e 0x38c1b582c503f6 0xc6061814b02b2) (w 0x1f02010c0210069 0xd5405040358382 0x20417f811e807b 0x6c40ac84e100fe)) (q (w 0x12e0ff84688083 0x564026c0ef03c9 0x1ffc083881e80e7 0x1de23b80b508f6) (w 0x3242348061014d 0x10c0c981ff03d6 0x11fc08281030ffe 0x1dc40a81e7103e))) (q (q (w 0x1c7418c821901fe 0x217431286230436 0x198433486671492 0x1f5424783fd0116) (w 0xaac182838705f2 0x1c7c2e3839f06de 0x1ea40f181b10fde 0x207a021c34703ae)) (q (w 0x292423d80618202 0x1dc039881480ef 0xd1c0d880170086 0x2c00d849f0ef2) (w 0x10e0d881e0802f 0x98402182a3103d 0xd1c40a828d132a 0x1de400d80170c86)))) (q (q (q (w 0x6c4039800b093e 0x5e24f83470016 0x1e52039c0d104dd 0x75c0d8894f0042) (w 0x253c39640218016 0x2c010872f007a 0xbbc1924021802e 0x7408682090462)) (q (w 0xee416883fd0592 0xd1c3e081b1054e 0x7600b800b0042 0x1eca010c2a700e5) (w 0x564130838500be 0xa44232407788ee 0x1414283806500ce 0xaec0b48bbd0b6a))) (q (q (w 0x1ec401080250c12 0xa9c3d68b290e0e 0x5c005836f0556 0x6c00e81df0aee) (w 0x9601287948043 0x169c139849d1451 0x177c49c81690f36 0xed41c283270f2e)) (q (w 0x1824012803101a6 0x2c0d88017129e 0x8400d801d03be 0xb141428010804b) (w 0x1e543dc807710ea 0xc5c15b81c10362 0x259c2cd842b0b0a 0x182415d889f0daa)))))) (q (q (q (q (q (w 0x840128577129e 0x2c00e80170036 0x840e087648043 0x1922010c0170016) (w 0xfcc18b81a7056e 0x8e42c2806500c6 0x194432a88f50de2 0x17442ef8a7b0552)) (q (w 0xc9c3988217113e 0x1cb4050837b12be 0x15dc4a786090576 0x1cbc03e82a703be) (w 0x2c00d80210e52 0x5c01a801d002e 0x2f40d240178016 0xec527401d88ee))) (q (q (w 0xe141378a2b0ada 0x182400b894f12b6 0xf44a780448043 0x5c00586090042) (w 0xa9c49787ac8043 0x1ec37788450556 0xc742bb860903be 0x1ec36b82950b0a)) (q (w 0x6c00581df0c12 0x21c05040218042 0x8424f87650256 0x742eb40218016) (w 0x42c2e38387003b 0xadc0c0881e804b 0x1f02018c0170042 0x840188381004a)))) (q (q (q (w 0x1c200bc00b002e 0x93c1f48233000e 0x67c4984007814e 0x12c2010c3b50766) (w 0x10e41b6891f029e 0xbec0d24025850a 0x11dc087403188ee 0xee0ac810e806b)) (q (w 0x21d439e80350ba1 0xea01ac609149e 0x1c20b403b8366 0x1a2c1f681ff00ae) (w 0xec08e88db00a2 0x6cc47980350022 0x24bc0654007949e 0x293c30480071452))) (q (q (w 0x662003c02d06ae 0xd613d817102c6 0xd401ec4a30351 0x1824015802d0712) (w 0xc1417c82a711e6 0x3bc0058387002e 0x17b41ad86f0808b 0x28c00484b30856)) (q (w 0x2413d803c8013 0x15bc015802d06aa 0xa9c00b801b0c12 0x3bc00583870366) (w 0xd0c4a982da8057 0x12a405780950676 0x6cc0038a81029e 0x1cda003c02d06ae))))) (q (q (q (q (w 0x9f4008838d00be 0x2423b827b04f2 0x18240168357000e 0xc1415382ab002e) (w 0x2c1c381b305f2 0xac00d857701de 0xb5a003c029008a 0x21740ff8493056e)) (q (w 0x83422986610ffe 0xd2004c7d50e8a 0x2423b810f056e 0xe2412287a91492) (w 0xbe4155836f0f82 0xb418288f30366 0xef440a4009870e 0xd1c02d803b0ffe))) (q (q (w 0x6cc3e0881f0cb6 0x5c410981148057 0x743a2403584f6 0xac15b8035007b) (w 0xdbc3e085c70f52 0x241c3830505f2 0x6c0058017000e 0x93c29f82568057)) (q (w 0x1a400a80bf039e 0x207c3f7871f0ae2 0xec3ff881501de 0xda41a3805300b6) (w 0x1f540d985c7103e 0xc1447987c10556 0xe1c01683550012 0x12cc0008814806b)))) (q (q (q (w 0xcec02087ff0cde 0x9ec521826b0502 0x1fbc38f801b00a6 0xd540d987c10b8e) (w 0xac01a82b7007a 0x1f5401682e10012 0x1f042e382ab070e 0x6c0058017000e)) (q (w 0x260d881788003 0x243a2836900c1 0x5c00387c10002 0x2c00b80030016) (w 0x1fd423f89968003 0x1e82001c385101a 0x1e4cb879506d2 0x2606881550bad))) (q (q (w 0xeec16883a10001 0x5e00583870366 0x2c00b80210639 0x265c05a8880802f) (w 0x864e4879a8037 0x3dc02580030036 0xe1ac81b701a2 0xb1408f809f0275)) (q (w 0xc0ac814d04ce 0xe0db826d036e 0x240a68031000d 0x1c15b801c800f) (w 0xe1c1d780d10006 0x5c1ac82a7060a 0x601480010016 0x1cba001c0d901d5)))))))) (q (q (q (q (q (q (q (w 0x10f41fb400780fa 0x25c04d80468013 0x11641dd82ab070e 0x2e0fc82cd06aa) (w 0x9741aa84570761 0x1e2e38006802f 0x2944de822b03b5 0x144c000401b85ca)) (q (w 0xae1ba8000803b 0x28aa016c2851785 0x4039815b034a 0xf6417685328063) (w 0x10640168700806b 0xb600080dd089e 0xee21c81250b81 0x1bc1aa802d01e2))) (q (q (w 0x2016c0010f52 0x1034000403d82fa 0x10401a81248083 0xea01ac00100de) (w 0x1bc01680350416 0x1ffa016c0010f52 0x1f9c307815b1376 0x401887a9005a)) (q (w 0x1e003826e805b 0xa4c1d283030b81 0xdfc0ac820b03ee 0xb40378443000e) (w 0x1d12003c00100e6 0xb400387a90336 0x1032016c1c1000f 0x43cc872d0176)))) (q (q (q (w 0xb6016879900da 0x2018c2010001 0x7c4000403583ee 0x10629380008077) (w 0x2022c5310001 0x23a4000404790fe 0x14641580008097 0x2029c6f30001)) (q (w 0x70c00040498092 0x17e44b800080b7 0x2030c81d0001 0xa2400040638a8a) (w 0x19e2a8800080cb 0x2034c32b0001 0x2124000406d80de 0x1de38d800080df))) (q (q (w 0x203dc3eb0001 0x7f4000407f8c6a 0x22610a80008103 0x2045c4f30001) (w 0xa1c000409582f6 0x2662088000812f 0x2013c0270001 0x80c000409b843a)) (q (w 0x27e13a8000813b 0x202ec05d0001 0x20c00040a78806 0x2a621080008107) (w 0x2046c08d0001 0x4a4000401f803e 0x2be12c8000815b 0x200cc0190001))))) (q (q (q (q (w 0x7400940b18716 0x604880008027 0x1c016806d0309 0x7605b814e800f) (w 0xb62f1894f000d 0x2922013c0270f5d 0x1d143e0802b034a 0x53c19a402d805a)) (q (w 0xccc0bf80b70f32 0x22340858a150176 0x9a048c8b101de 0x1b40488b7713be) (w 0xae01581a51162 0x42c50a817f0039 0x273c19a80ef111a 0x22c40158301004e))) (q (q (w 0x1b4016814d036e 0x72013c1c1003b 0xc040138165003e 0x7c0b24007800e) (w 0x1b40c28090803f 0x1e00e8007036e 0x1c18081c1003d 0x1b42ad4007803a)) (q (w 0x274028800e803b 0x1da00fc43905ea 0x71c00e4027844a 0x4e200ec06d01e6) (w 0x3bc00f8963004a 0x1c0368159009a 0xf941178066800f 0x1ba00fc06d00ca)))) (q (q (q (w 0x14c5f240258062 0x21c02588d90d92 0x9e15680268057 0x22009c2350025) (w 0x18c10b80c701fe 0x16142ae8a4e8013 0xb7c05382970ba2 0xb60368065013e)) (q (w 0x26a00fc2ed003d 0x10f400e404d887a 0x1e200ec06507ca 0x1b415b83e50002) (w 0x20544e480128003 0x14612987988027 0x1ea2033c9c90ffd 0x39c021406f80e6))) (q (q (w 0x253c40a85b70e8a 0x2d43ff4043800e 0x344021894f102a 0x1f9a021c06f000e) (w 0x1cc3e080779402 0x1c00940438086 0x207c00487fe8027 0x21742eb847b016a)) (q (w 0x1c40a87270cc2 0x10c037894f0f82 0xf4005400981a2 0x302005c07b0062) (w 0x10f40548001149a 0x23c00380930c12 0x182423685c7119e 0x1c004800b0126)))))) (q (q (q (q (q (w 0x2045dc80688017 0x264110800f013e 0xc4012800b0116 0x2e004800700f6) (w 0x1b404f8af5001d 0x39c0b68228804b 0x9417484af01de 0xc6193814b00da)) (q (w 0x293c01ec6490ba9 0x1824018801f0087 0x176a018c0070022 0x182401880698722) (w 0x113a018c0070022 0x27c012800d01ea 0x18241aa8069000e 0x1a2037c0070022))) (q (q (w 0xc40378043003e 0xc600386090022 0xd4c22b80030625 0x7c01e40038106) (w 0x11b42e380930c12 0x2400580310006 0x20940604003800e 0x171c0498003007b)) (q (w 0x24005803108da 0x340584003800e 0xf4003809f004a 0x1c049846d0b8e) (w 0x2c00480310006 0xbdc24f81188007 0xb423d87b8801b 0x182425c892f003e)))) (q (q (q (w 0x209407d8a4e804b 0x10ac49780250f66 0xac00684b90596 0x18240d881d70022) (w 0x29dc3d9400d800e 0x1f7a008c609093e 0x293c30488cf073a 0xc0068093003a)) (q (w 0x4400480070016 0xc00680070126 0xd1a001c00b0012 0x1c40a80170b6e) (w 0xc3e080090b8e 0x2600187c100ee 0x2e3e085c70025 0x1c40a801f04c5))) (q (q (w 0x171c40a80670016 0xc00487c1000e 0x303419a85f48007 0x2e01d80468013) (w 0x27f2000c1af0001 0x3642e86b106c2 0x224038805706c9 0x1104613809a8023)) (q (w 0x3dc0778049001e 0xe1c47980110016 0x9c27d8029060a 0x3f4003806d00f6) (w 0x3dc017400b8012 0xa41c381b303fe 0x843cf40118006 0x2032009c0d1000e))))) (q (q (q (q (w 0x57c23f834704da 0x1c3b787f5132e 0x3f4004800b0bc6 0x11ec13687f68013) (w 0x27242db85d70e6e 0x4406880130012 0x30341a240098006 0x14446880388017)) (q (w 0x4600380930f32 0x24c0db800d011d 0x341ee813e801b 0x24c00587270cc2) (w 0x984013800705b2 0xb643938661001a 0xcb400380930022 0x1ee2005c0010016))) (q (q (w 0x400587af11a2 0x1e6a000c0070126 0x1fda005c79905fa 0x23441ee80f70312) (w 0x24c4e487d90182 0x9c00380d10002 0x3c01d80608003 0x110421880890802)) (q (w 0x3dc4b583430676 0xe6c4268ab90356 0x1b401380010052 0x3445be87988003) (w 0x465be8164801b 0x24a006c0d1001a 0x4006400b8016 0x174a000c0030012)))) (q (q (q (w 0x1ebc2e3828b015a 0xcec18380148013 0xad4006c0f701de 0x30d41a380138c1e) (w 0x424580930012 0x600380030bc6 0xab407c40038382 0x253c0c8400980da)) (q (w 0x1c001809300a2 0x2bc02c8094802f 0xfb412a806a803b 0x24c3d487990346) (w 0x2ac008401f800e 0x74001801f0023 0x2aa200bc001002e 0x89c02e805b00c6))) (q (q (w 0xc9c050401f85ca 0x182400c85da8043 0x13a00cc001003e 0x6440498019186a) (w 0x1c00080170042 0x2416080368033 0x26032826100aa 0xc9c3ef81ef0fb1)) (q (w 0x1d437a8bcc8043 0x15d4004802116fa 0x48405283ff0c12 0x73c00e808706a6) (w 0x10a4193809315ee 0x5c000801901c2 0x4b409b4009800e 0x1c040028109027a))))))) (q (q (w 0xc9c01a80090fce 0x1fc070842915ee 0x5c1728019003a 0x1f42e940058002) (w 0x1c3048093071a 0x207a004c0010382 0x27c38086d113d6 0xb9415383230456)) (w 0x33 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1491046),(1,1581158),(2,16912269340),(3,1744998),(4,10201571430),(5,954873085051699252),(6,139102717681766),(7,10872832132),(8,105564391391285),(9,139098489405505),(10,1949918),(11,16912908390),(12,623982535443534764363007967320),(13,64986847178268870487883840),(14,100616656592998),(15,824258248953757798),(17,139101711048806),(25,824247802519543940),(27,7969817698090406297748),(32,15906709669),(34,127558517031076),(37,12617949347),(38,14429864038),(41,99516876472360),(47,12148056210),(49,118210990227558),(50,15638012006),(54,1859686),(63,100617461899397),(65,12148056108),(66,1071984269831225446),(67,103915996905512),(70,1139516820879220838),(71,963886881375977558),(73,14228652116),(75,1062960025125568556),(81,122060556402833),(111,954868686198931481),(123,2072797),(128,1761470),(154,117660630048832),(168,9298023808194400591901),(169,106115624206510),(174,14967087321),(179,1135017065582338113),(200,1135023667216056444),(219,16979787800),(228,968374536138596454),(230,68311061118291729234288742),(237,7084364964907732607040),(264,102816619577494),(277,100616522457190),(278,100617059360870),(285,824258248752439443),(292,139102449238081),(316,14564384969),(321,130304812867628),(331,563010432735223849),(339,12953575607),(347,1827031),(377,122060556402896),(392,12550856870),(431,103),(498,118210990497894),(597,15168430258),(671,131407277252710),(678,1071984266945257574),(785,3481897),(831,109412279795844),(844,900808995714924616),(896,1134996176338190460),(1048,100616253915238),(1072,99516809420947),(1132,103366240968851),(1199,104465887043750),(1281,8389328961),(1402,15168086163),(1403,100617461989524)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2442044 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (w 0x188c11e82b102a5 0x1ffc01f81270c8a 0x85c11680ff0032 0x121c0628323064a) (w 0x6443a28779054e 0x1c00f8009102a 0x14000801705ca 0xc9411580328013)) (q (w 0x1fc17282a712be 0xa0c0e6800e8033 0x20c04b88610616 0x3e03f82e500da) (w 0x21c46c80530615 0x23641088150803f 0x212010c2e50212 0xa5c2c2854d0cfe))) (q (q (w 0x1b4032800f0042 0xb9400e801f00fe 0x1c00c80930972 0x174400d8134803f) (w 0x7243fb401b9406 0x6c241847b0d32 0x20c430801b8c12 0x96003809300fe)) (q (w 0x7c01280210035 0x1c00c809300fe 0x12c18881508037 0x1fc01087010456) (w 0x7c0078166803f 0x64049801b0fce 0x1c00b80050012 0xc06f40058002)))) (q (q (q (w 0x1c0028249036e 0x2401180048013 0x1c008800a801f 0xc0008009003a) (w 0x2bd402f4003801e 0xc842394009808a 0xf9408082b704f2 0x175c2e2808f00c6)) (q (w 0x1c04981b7090e 0xdc084805e8017 0x8c005400f95ee 0x40018005011a) (w 0xc2c46c805e8017 0xbcc05184308023 0xb9402684ab0942 0xc00380010016))) (q (q (w 0x5e00280f700da 0x76c418812f0019 0x52006c08d15ee 0x3c2f8853f02ba) (w 0x17c18480410476 0x32007c2e50022 0xf6c004800f0026 0xc005801700fe)) (q (w 0x4003806d000a 0x6be 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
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
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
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
  intro h28 h30 h48 h52 h56 h58 h60 h63 h92 h109 h120 h122 h123 h125 h128 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u102 := (R u109 (R u101 Z1891 101) 109)
  have u103 := (R u109 (R u101 Z1895 101) 109)
  have u97 := (R u109 (R u101 Z1898 101) 109)
  have u117 := (R u109 (R u101 Z1901 101) 109)
  have u45 := (R u109 Z2276 109)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2442044 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4113 u63 63),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z905,Z1855,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨(R u71 Z321 71),Z1109,(R u60 Z2233 60),Z3614⟩,⟨Z503,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2488,Z3900⟩,⟨(R u71 Z748 71),Z1583,(R (R (R Z2802 u102 102) u117 117) u120 120),Z4001⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4146 u63 63),(R u65 Z67 65),(R u65 Z67 65)⟩,Z947,(R u37 Z1910 37),Z3333⟩,⟨(R u71 Z368 71),(R u71 Z1163 71),(R Z2273 u124 124),Z3689⟩,⟨Z546,Z1384,Z2573,Z3936⟩,⟨Z795,(R (R Z1627 u28 28) u30 30),(R u56 (R Z2884 u52 52) 56),Z4026⟩⟩,⟨⟨Z162,Z997,(R u121 (R u109 Z2109 109) 121),Z3432⟩,⟨Z450,Z1199,(R u109 Z2358 109),Z3780⟩,⟨Z605,Z1527,Z2632,Z3954⟩,⟨(R u65 Z845 65),(R u37 (R u1 Z1678 1) 37),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z4048⟩⟩,⟨⟨Z247,Z1038,(R Z2169 u122 122),Z3563⟩,⟨Z478,(R u57 Z1248 57),Z2415,Z3854⟩,⟨Z694,Z1543,Z2722,Z3980⟩,⟨Z878,Z1765,(R u57 Z3123 57),(R Z4072 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4128,(R u65 Z25 65),(R u65 Z25 65)⟩,Z909,Z1859,(R u60 (R u56 Z3275 56) 60)⟩,⟨(R (R u71 (R Z333 u69 69) 71) u103 103),Z1118,(R u60 Z2243 60),Z3619⟩,⟨Z522,Z1331,(R u57 Z2499 57),Z3906⟩,⟨Z758,Z1588,(R u56 Z2813 56),Z4008⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4152 u48 48) u63 63),(R u65 Z71 65),(R u65 Z71 65)⟩,Z954,(R u37 (R u7 Z1974 7) 37),Z3351⟩,⟨Z387,(R u71 Z1171 71),(R u109 (R u101 Z2311 101) 109),Z3708⟩,⟨(R Z571 u28 28),(R (R Z1392 u92 92) u123 123),Z2583,Z3940⟩,⟨Z799,(R Z1631 u28 28),(R u57 Z2921 57),Z4032⟩⟩,⟨⟨Z179,Z1003,Z2130,Z3456⟩,⟨Z457,Z1210,(R u109 Z2365 109),Z3789⟩,⟨(R u109 Z632 109),Z1531,(R Z2641 u123 123),Z3960⟩,⟨(R u65 Z853 65),Z1728,(R u57 Z3013 57),Z4054⟩⟩,⟨⟨(R Z269 u5 5),(R (R Z1073 u69 69) u117 117),Z2194,Z3569⟩,⟨Z482,(R u121 Z1270 121),Z2427,Z3873⟩,⟨Z700,Z1547,Z2758,Z3984⟩,⟨Z882,(R (R Z1814 u97 97) u103 103),(R (R Z3181 u30 30) u58 58),(R Z4078 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4134,(R u1 Z36 1),(R u1 Z36 1)⟩,Z913,Z1868,Z3317⟩,⟨(R u7 Z339 7),Z1126,Z2254,Z3652⟩,⟨Z529,(R Z1339 u122 122),(R (R Z2537 u97 97) u117 117),Z3921⟩,⟨(R Z780 u48 48),Z1592,(R (R (R Z2856 u103 103) u117 117) u120 120),Z4015⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4160,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z966,(R (R (R Z2060 u102 102) u103 103) u120 120),Z3372⟩,⟨(R u65 Z422 65),Z1182,(R (R u109 Z2325 109) u125 125),Z3716⟩,⟨Z577,(R Z1470 u30 30),(R Z2591 u122 122),Z3944⟩,⟨Z803,(R Z1653 u92 92),(R u57 Z2925 57),Z4036⟩⟩,⟨⟨Z183,(R Z1018 u92 92),(R Z2143 u58 58),Z3509⟩,⟨Z462,Z1222,Z2374,Z3823⟩,⟨Z652,Z1535,(R Z2646 u123 123),Z3965⟩,⟨Z865,Z1735,(R (R u60 (R (R Z3073 u52 52) u58 58) 60) u188 188),Z4059⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),(R Z1098 u30 30),(R Z2220 u123 123),Z3575⟩,⟨Z486,(R u121 Z1277 121),Z2472,Z3877⟩,⟨(R u7 Z713 7),Z1554,(R u56 Z2766 56),Z3991⟩,⟨Z894,Z1829,(R (R (R Z3205 u122 122) u125 125) u128 128),(R Z4101 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R Z4140 u48 48),(R u65 Z63 65),(R u65 Z63 65)⟩,Z919,(R u37 Z1880 37),Z3322⟩,⟨(R u71 Z363 71),(R u7 Z1146 7),Z2262,Z3663⟩,⟨Z540,(R Z1364 u28 28),(R (R Z2563 u52 52) u58 58),(R Z3925 u48 48)⟩,⟨Z788,Z1598,(R u56 (R Z2880 u52 52) 56),Z4019⟩⟩,⟨⟨Z141,(R Z993 u52 52),(R u121 (R u109 Z2096 109) 121),Z3385⟩,⟨Z436,Z1193,Z2348,Z3763⟩,⟨(R Z596 u92 92),(R Z1496 u125 125),(R Z2616 u52 52),Z3949⟩,⟨Z809,(R (R Z1657 u92 92) u128 128),(R (R u57 Z2929 57) u58 58),Z4042⟩⟩,⟨⟨Z187,Z1023,(R Z2164 u122 122),Z3528⟩,⟨Z472,(R u57 Z1239 57),(R u109 Z2409 109),Z3829⟩,⟨Z680,Z1539,Z2689,(R Z3973 u48 48)⟩,⟨Z871,Z1758,(R (R u60 (R (R Z3077 u28 28) u52 52) 60) u188 188),Z4067⟩⟩,⟨⟨(R u7 Z316 7),Z1103,Z2225,Z3591⟩,⟨Z490,(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z2484 u128 128),Z3895⟩,⟨(R u71 Z739 71),(R Z1579 u63 63),Z2772,Z3997⟩,⟨Z901,(R Z1843 u52 52),(R (R Z3209 u122 122) u125 125),(R Z4107 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4114,(R u65 Z19 65),(R u65 Z19 65)⟩,Z906,Z1856,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨(R u71 Z327 71),Z1111,(R u60 Z2237 60),Z3615⟩,⟨Z509,Z1319,(R u57 Z2490 57),Z3902⟩,⟨(R u71 Z749 71),Z1584,(R (R (R Z2803 u102 102) u117 117) u120 120),Z4002⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4147 u48 48),(R u65 Z68 65),(R u65 Z68 65)⟩,Z948,(R u37 (R u7 Z1962 7) 37),Z3335⟩,⟨(R u71 Z369 71),(R u71 Z1165 71),(R Z2274 u124 124),Z3691⟩,⟨Z564,(R (R Z1389 u92 92) u123 123),Z2574,(R Z3937 u63 63)⟩,⟨Z796,(R (R Z1628 u28 28) u30 30),(R u56 (R Z2885 u52 52) 56),(R Z4027 u48 48)⟩⟩,⟨⟨Z163,Z999,Z2117,Z3433⟩,⟨Z452,(R u56 Z1200 56),(R u109 Z2359 109),Z3782⟩,⟨Z626,Z1528,Z2633,Z3955⟩,⟨(R u65 Z847 65),Z1712,(R u60 (R u57 Z3001 57) 60),(R Z4049 u63 63)⟩⟩,⟨⟨Z261,Z1051,Z2170,Z3564⟩,⟨Z479,(R u57 Z1254 57),Z2418,Z3861⟩,⟨Z697,Z1544,Z2753,Z3981⟩,⟨Z879,Z1773,Z3158,Z4073⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4130 u63 63),(R u65 Z26 65),(R u65 Z26 65)⟩,Z910,Z1865,(R u60 Z3277 60)⟩,⟨Z334,Z1120,Z2250,Z3620⟩,⟨Z523,(R (R Z1336 u92 92) u122 122),(R u121 Z2516 121),Z3908⟩,⟨Z761,Z1589,(R Z2832 u63 63),Z4009⟩⟩,⟨⟨⟨Z87,Z4153,Z87,Z87⟩,Z958,Z2011,Z3352⟩,⟨(R u1 Z392 1),(R u71 Z1172 71),(R u109 (R u101 Z2313 101) 109),Z3710⟩,⟨(R Z572 u28 28),(R Z1393 u123 123),Z2586,Z3941⟩,⟨Z800,(R (R Z1632 u28 28) u30 30),(R u57 Z2922 57),(R Z4033 u63 63)⟩⟩,⟨⟨Z180,Z1008,(R Z2138 u58 58),Z3469⟩,⟨Z458,Z1213,Z2367,Z3792⟩,⟨(R u109 Z635 109),Z1532,(R Z2642 u123 123),Z3961⟩,⟨(R u65 Z856 65),Z1729,(R u57 Z3014 57),Z4056⟩⟩,⟨⟨Z287,(R (R Z1075 u69 69) u117 117),Z2195,Z3570⟩,⟨Z483,(R u121 Z1271 121),Z2462,Z3874⟩,⟨Z701,Z1550,Z2760,Z3987⟩,⟨Z884,(R (R Z1817 u97 97) u103 103),(R (R Z3183 u30 30) u58 58),Z4087⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4135,(R u1 Z38 1),(R u1 Z38 1)⟩,Z915,Z1869,Z3318⟩,⟨(R u7 Z342 7),Z1128,Z2256,Z3653⟩,⟨Z531,(R (R Z1340 u92 92) u122 122),Z2541,Z3922⟩,⟨(R Z783 u48 48),Z1594,(R u56 Z2862 56),(R Z4016 u63 63)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4161 u63 63),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z969,(R u57 Z2067 57),Z3380⟩,⟨(R u65 Z424 65),Z1187,Z2329,Z3724⟩,⟨(R Z593 u92 92),Z1474,(R Z2592 u122 122),Z3945⟩,⟨Z804,(R (R Z1654 u92 92) u128 128),(R u57 Z2926 57),Z4038⟩⟩,⟨⟨Z184,(R Z1020 u92 92),Z2145,Z3510⟩,⟨Z467,Z1225,(R Z2381 u102 102),Z3826⟩,⟨Z653,Z1536,Z2676,Z3968⟩,⟨Z866,Z1752,(R (R u60 (R (R (R Z3074 u28 28) u52 52) u58 58) 60) u188 188),Z4060⟩⟩,⟨⟨(R u7 Z305 7),(R Z1100 u30 30),(R Z2221 u123 123),Z3577⟩,⟨Z487,(R u121 Z1279 121),Z2476,Z3878⟩,⟨(R u7 Z723 7),Z1555,(R u56 Z2767 56),(R Z3992 u48 48)⟩,⟨Z895,Z1836,(R (R (R Z3206 u122 122) u125 125) u128 128),Z4103⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4141,(R u65 Z64 65),(R u65 Z64 65)⟩,Z922,(R (R u37 (R Z1888 u5 5) 37) u45 45),Z3324⟩,⟨(R u71 Z365 71),(R u7 Z1148 7),Z2264,Z3665⟩,⟨Z541,(R Z1365 u28 28),(R (R Z2565 u52 52) u58 58),(R Z3926 u48 48)⟩,⟨Z790,Z1600,(R u56 (R Z2881 u52 52) 56),Z4022⟩⟩,⟨⟨Z155,(R (R Z994 u28 28) u52 52),(R u121 Z2100 121),Z3386⟩,⟨Z440,(R u56 Z1195 56),Z2349,Z3775⟩,⟨(R Z597 u92 92),(R Z1497 u125 125),(R Z2618 u52 52),Z3951⟩,⟨(R u1 Z817 1),(R (R Z1658 u92 92) u128 128),(R u121 Z2942 121),(R Z4043 u48 48)⟩⟩,⟨⟨Z188,Z1025,(R Z2166 u122 122),Z3530⟩,⟨Z473,(R u57 Z1242 57),(R u109 Z2411 109),Z3830⟩,⟨Z681,Z1540,(R (R Z2694 u120 120) u124 124),Z3975⟩,⟨Z873,(R (R Z1760 u97 97) u102 102),(R (R u60 (R (R (R Z3078 u28 28) u52 52) u58 58) 60) u188 188),Z4068⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1105,(R u60 Z2226 60),Z3593⟩,⟨Z491,(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z2485 u128 128),Z3896⟩,⟨(R u71 Z740 71),Z1580,Z2773,(R Z3998 u63 63)⟩,⟨Z902,Z1845,(R (R Z3210 u122 122) u128 128),Z4108⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4116,(R u65 Z21 65),(R u65 Z21 65)⟩,Z907,Z1857,(R (R Z3262 u123 123) u128 128)⟩,⟨(R u71 Z328 71),Z1112,Z2238,Z3616⟩,⟨Z512,Z1320,(R u57 Z2493 57),Z3904⟩,⟨(R u71 Z751 71),Z1585,Z2806,Z4005⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4148 u48 48),(R u65 Z69 65),(R u65 Z69 65)⟩,Z950,(R u37 (R u7 Z1971 7) 37),Z3337⟩,⟨(R u71 Z370 71),(R u71 Z1167 71),(R u109 (R u101 Z2304 101) 109),Z3696⟩,⟨(R Z569 u28 28),(R (R Z1390 u92 92) u123 123),Z2577,(R Z3938 u63 63)⟩,⟨Z797,(R (R Z1629 u28 28) u30 30),(R u57 Z2919 57),Z4028⟩⟩,⟨⟨Z164,Z1000,Z2119,Z3436⟩,⟨Z453,(R u56 Z1202 56),(R u109 Z2361 109),Z3783⟩,⟨Z628,Z1529,Z2636,Z3958⟩,⟨(R u65 Z849 65),Z1724,(R u60 (R u57 Z3002 57) 60),Z4050⟩⟩,⟨⟨Z264,Z1054,Z2191,Z3566⟩,⟨Z480,(R u121 Z1265 121),(R u109 Z2420 109),Z3866⟩,⟨Z698,Z1545,(R u56 Z2755 56),Z3982⟩,⟨Z880,Z1799,(R Z3179 u58 58),Z4074⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4132,(R u65 Z31 65),(R u65 Z31 65)⟩,Z911,Z1866,(R u56 Z3279 56)⟩,⟨(R u7 Z335 7),Z1123,Z2251,Z3633⟩,⟨Z525,(R (R Z1337 u92 92) u122 122),(R u121 Z2523 121),Z3910⟩,⟨Z770,Z1590,Z2850,(R Z4010 u48 48)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4156,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z961,(R Z2033 u48 48),Z3353⟩,⟨(R u65 Z415 65),(R u71 Z1174 71),(R u109 (R u101 Z2317 101) 109),Z3712⟩,⟨Z573,Z1447,(R Z2588 u122 122),Z3942⟩,⟨Z801,Z1634,(R u57 Z2923 57),Z4034⟩⟩,⟨⟨Z181,Z1012,(R Z2140 u58 58),Z3472⟩,⟨Z459,Z1219,Z2368,Z3805⟩,⟨(R u109 Z644 109),Z1533,(R Z2644 u123 123),Z3963⟩,⟨Z859,Z1732,(R u57 Z3015 57),Z4057⟩⟩,⟨⟨Z290,Z1076,(R Z2217 u123 123),Z3572⟩,⟨Z484,(R u121 Z1274 121),Z2463,Z3875⟩,⟨Z702,Z1551,Z2762,Z3988⟩,⟨Z891,Z1818,(R (R Z3184 u30 30) u58 58),(R Z4089 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4138,(R u1 Z43 1),(R u1 Z43 1)⟩,Z916,Z1870,Z3319⟩,⟨(R u7 Z343 7),(R u7 Z1135 7),Z2258,Z3656⟩,⟨Z535,Z1341,Z2560,Z3923⟩,⟨Z785,Z1595,(R u56 Z2867 56),Z4017⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4167 u63 63),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z970,(R u57 Z2074 57),Z3382⟩,⟨(R u65 Z427 65),(R u56 Z1189 56),Z2346,Z3746⟩,⟨Z594,Z1475,Z2594,Z3946⟩,⟨Z805,(R (R Z1655 u92 92) u128 128),(R u57 Z2927 57),Z4039⟩⟩,⟨⟨Z185,(R Z1021 u92 92),Z2154,Z3512⟩,⟨Z469,(R Z1231 u120 120),Z2382,Z3827⟩,⟨Z670,Z1537,Z2677,Z3971⟩,⟨Z868,Z1753,(R (R u60 (R (R Z3075 u28 28) u58 58) 60) u188 188),Z4063⟩⟩,⟨⟨(R u7 Z306 7),(R Z1101 u30 30),(R Z2222 u123 123),Z3578⟩,⟨Z488,(R u121 Z1280 121),(R Z2482 u128 128),Z3879⟩,⟨(R u71 Z733 71),Z1556,(R u56 Z2768 56),Z3993⟩,⟨Z897,(R Z1839 u52 52),(R (R (R Z3207 u122 122) u125 125) u128 128),Z4105⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4142,(R u65 Z65 65),(R u65 Z65 65)⟩,Z926,(R u37 Z1906 37),Z3327⟩,⟨(R u71 Z366 71),(R u7 Z1149 7),Z2267,Z3666⟩,⟨Z544,Z1367,(R (R Z2567 u52 52) u58 58),Z3928⟩,⟨Z791,Z1603,(R u56 (R Z2882 u52 52) 56),Z4023⟩⟩,⟨⟨Z158,(R (R Z995 u28 28) u52 52),(R u121 (R u109 Z2102 109) 121),Z3390⟩,⟨Z446,Z1196,(R (R Z2351 u45 45) u48 48),Z3776⟩,⟨(R Z598 u92 92),(R Z1498 u125 125),(R Z2619 u52 52),Z3952⟩,⟨(R u65 Z840 65),(R u37 (R u1 Z1666 1) 37),(R u121 Z2943 121),Z4044⟩⟩,⟨⟨Z189,Z1028,(R Z2167 u122 122),Z3531⟩,⟨Z476,(R u57 Z1244 57),(R u109 Z2412 109),Z3832⟩,⟨Z688,Z1541,(R (R Z2695 u120 120) u124 124),Z3978⟩,⟨Z875,(R (R Z1761 u97 97) u102 102),(R u57 Z3110 57),Z4070⟩⟩,⟨⟨(R u71 Z319 71),Z1106,Z2227,Z3610⟩,⟨Z492,(R (R Z1312 u28 28) u58 58),(R Z2486 u128 128),Z3898⟩,⟨(R u71 Z742 71),Z1581,Z2797,Z3999⟩,⟨Z903,Z1849,Z3257,Z4109⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z4118 u48 48),(R u65 Z22 65),(R u65 Z22 65)⟩,Z908,Z1858,(R (R Z3263 u123 123) u125 125)⟩,⟨(R u71 Z330 71),Z1117,(R u60 Z2239 60),Z3617⟩,⟨Z520,Z1322,(R u57 Z2497 57),Z3905⟩,⟨Z754,Z1586,(R u56 Z2807 56),Z4006⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4151 u48 48),(R u65 Z70 65),(R u65 Z70 65)⟩,Z952,(R u37 (R u7 Z1973 7) 37),Z3339⟩,⟨Z386,(R u71 Z1169 71),(R u109 (R u101 Z2307 101) 109),Z3707⟩,⟨(R Z570 u28 28),(R (R Z1391 u92 92) u123 123),Z2580,Z3939⟩,⟨Z798,(R Z1630 u30 30),(R u57 Z2920 57),Z4029⟩⟩,⟨⟨Z178,Z1002,Z2126,Z3437⟩,⟨Z456,Z1209,(R u109 Z2362 109),Z3784⟩,⟨Z631,Z1530,Z2639,(R Z3959 u63 63)⟩,⟨(R u65 Z851 65),Z1726,(R u60 (R u57 Z3003 57) 60),Z4053⟩⟩,⟨⟨Z267,(R (R Z1072 u69 69) u117 117),Z2193,Z3568⟩,⟨Z481,(R u121 Z1268 121),(R u109 Z2424 109),Z3868⟩,⟨Z699,Z1546,(R u56 Z2757 56),Z3983⟩,⟨Z881,(R (R Z1813 u97 97) u103 103),(R (R Z3180 u30 30) u58 58),Z4077⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R Z4133 u48 48),(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,Z912,Z1867,(R u60 (R u56 Z3282 56) 60)⟩,⟨(R u7 Z336 7),Z1124,Z2253,Z3635⟩,⟨Z526,(R (R Z1338 u92 92) u122 122),(R u121 Z2529 121),Z3916⟩,⟨Z772,Z1591,(R (R (R Z2855 u103 103) u117 117) u120 120),Z4011⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4157 u63 63),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z964,Z2055,Z3359⟩,⟨(R u65 Z418 65),(R u71 Z1175 71),(R u109 (R u101 Z2320 101) 109),Z3713⟩,⟨Z576,(R Z1469 u30 30),(R Z2589 u122 122),Z3943⟩,⟨Z802,Z1635,(R u57 Z2924 57),Z4035⟩⟩,⟨⟨Z182,(R Z1017 u92 92),(R Z2141 u58 58),Z3508⟩,⟨Z460,Z1220,Z2371,Z3821⟩,⟨(R Z646 u69 69),Z1534,(R Z2645 u123 123),Z3964⟩,⟨Z864,Z1734,(R u60 Z3058 60),(R Z4058 u48 48)⟩⟩,⟨⟨(R (R Z296 u69 69) u102 102),Z1083,(R Z2219 u123 123),Z3574⟩,⟨Z485,(R u121 Z1276 121),Z2465,Z3876⟩,⟨Z704,Z1553,(R u56 Z2764 56),Z3990⟩,⟨Z892,Z1820,Z3204,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z4139 u63 63),(R u1 Z45 1),(R u1 Z45 1)⟩,Z917,(R u37 Z1873 37),Z3321⟩,⟨(R u71 Z362 71),(R u7 Z1137 7),Z2260,Z3658⟩,⟨Z538,(R Z1363 u28 28),(R (R Z2562 u52 52) u58 58),Z3924⟩,⟨Z787,Z1597,(R u56 Z2868 56),Z4018⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z992 u28 28) u52 52),(R u121 Z2093 121),Z3384⟩,⟨(R u65 Z430 65),(R u56 Z1191 56),Z2347,Z3757⟩,⟨(R Z595 u92 92),(R Z1495 u125 125),(R Z2615 u52 52),Z3948⟩,⟨Z806,(R Z1656 u128 128),(R u57 Z2928 57),Z4041⟩⟩,⟨⟨Z186,(R Z1022 u92 92),Z2161,Z3515⟩,⟨Z470,Z1235,(R (R (R Z2406 u45 45) u48 48) u63 63),Z3828⟩,⟨(R Z678 u30 30),Z1538,Z2683,Z3972⟩,⟨Z869,Z1754,(R (R u60 (R (R (R Z3076 u28 28) u52 52) u58 58) 60) u188 188),(R Z4064 u63 63)⟩⟩,⟨⟨(R u7 Z315 7),(R Z1102 u30 30),Z2223,Z3589⟩,⟨Z489,Z1288,Z2483,Z3881⟩,⟨(R u71 Z736 71),Z1564,Z2771,Z3994⟩,⟨Z899,(R Z1842 u52 52),(R (R Z3208 u125 125) u128 128),Z4106⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z4145,(R u65 Z66 65),(R u65 Z66 65)⟩,Z945,(R u37 Z1909 37),Z3328⟩,⟨(R u71 Z367 71),(R u71 Z1161 71),(R Z2270 u124 124),Z3670⟩,⟨Z545,Z1378,Z2568,Z3935⟩,⟨Z794,Z1606,(R u56 Z2883 56),Z4025⟩⟩,⟨⟨Z161,(R (R Z996 u28 28) u52 52),(R u121 Z2106 121),Z3412⟩,⟨Z447,(R u56 Z1197 56),(R u109 Z2356 109),Z3778⟩,⟨Z602,(R Z1499 u125 125),Z2627,(R Z3953 u48 48)⟩,⟨(R u65 Z843 65),(R u37 (R u1 Z1677 1) 37),(R u121 Z2944 121),Z4045⟩⟩,⟨⟨Z190,Z1032,(R Z2168 u122 122),Z3534⟩,⟨Z477,(R u57 Z1245 57),Z2414,Z3837⟩,⟨Z690,Z1542,(R u37 Z2716 37),(R Z3979 u63 63)⟩,⟨Z877,(R (R Z1763 u97 97) u102 102),(R u57 Z3112 57),Z4071⟩⟩,⟨⟨(R u71 Z320 71),Z1108,(R u60 Z2231 60),Z3613⟩,⟨Z493,(R (R Z1313 u30 30) u58 58),(R Z2487 u128 128),Z3899⟩,⟨(R u71 Z745 71),Z1582,(R (R (R Z2800 u102 102) u117 117) u120 120),Z4000⟩,⟨Z904,Z1851,(R (R (R Z3258 u123 123) u125 125) u128 128),Z4112⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
