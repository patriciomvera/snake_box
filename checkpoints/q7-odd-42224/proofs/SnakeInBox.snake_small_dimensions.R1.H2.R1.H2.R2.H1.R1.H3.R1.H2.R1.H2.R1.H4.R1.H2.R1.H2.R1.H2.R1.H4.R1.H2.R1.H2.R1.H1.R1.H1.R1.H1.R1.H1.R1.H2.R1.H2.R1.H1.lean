import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2299177 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 10469531676) (lf 57349) (lf 57349)) (lf 16040583343) (lf 14698569883) (lf 141304358887647)) (node (node (lf 11879587985) (lf 125356808634426) (lf 11879587985) (lf 11879587985)) (lf 69823350956091) (lf 13134604257418583777348) (lf 3244315)) (node (node (lf 1286173) (lf 139652339056726) (lf 1286173) (lf 1286173)) (lf 14295867589) (lf 139104396091565) (lf 3391829)) (node (lf 1417379) (lf 62127843418129) (lf 811059) (lf 3383707))) (node (node (node (lf 4630585349) (lf 11274838056) (lf 4630585349) (lf 4630585349)) (lf 132503030833297) (lf 139103053766813) (lf 141304224751809)) (node (node (lf 1286297) (lf 138551351017536) (lf 1286297) (lf 1286297)) (lf 106115691405471) (lf 1071984270166999206) (lf 3424553)) (node (lf 6375858207) (lf 1044953874094915720) (lf 110620845065368920025317422) (lf 3277151)) (node (lf 100616656707747) (lf 14430134419) (lf 141303956185305) (lf 12482723847))) (node (node (node (lf 11342651529) (lf 1597612) (lf 11342651529) (lf 11342651529)) (lf 93696104730989123407855654) (lf 69825364418591) (lf 3482023)) (node (node (lf 100615582834835) (lf 16912449603) (lf 100615582834835) (lf 100615582834835)) (lf 1581121) (lf 136905372803301) (lf 3359035)) (node (lf 2214846489) (lf 1925315) (lf 62129722499121) (lf 3359079)) (node (lf 58827026554915) (lf 12618104419007622332438) (lf 16980599003) (lf 15436144742))) (node (node (node (lf 1302663) (lf 13893025846) (lf 1302663) (lf 1302663)) (lf 94905178124557991190806554) (lf 6778806307) (lf 3260687)) (node (node (lf 14563942553) (lf 16912449615) (lf 14563942553) (lf 14563942553)) (lf 140750441922720) (lf 16846250155) (lf 3195205)) (node (lf 106113677861009) (lf 14832738501) (lf 8892402629997261095088) (lf 3506545)) (node (lf 3288719399) (lf 16711885013) (lf 141304224768221) (lf 13087473688)))) (node (node (node (node (lf 286727) (lf 116558702215196) (lf 286727) (lf 286727)) (lf 62126769446959) (lf 8389369947) (lf 1153061709118554334)) (node (node (lf 1812127763) (lf 138550948364346) (lf 1812127763) (lf 1812127763)) (lf 69823350956079) (lf 61029808136231) (lf 3440925)) (node (node (lf 10805813403) (lf 138553766936676) (lf 10805813403) (lf 10805813403)) (lf 1630279) (lf 139104127393965) (lf 3539285)) (node (lf 1876137) (lf 132505178579089) (lf 2056403) (lf 3506559))) (node (node (node (lf 73735) (lf 116559507521576) (lf 73735) (lf 73735)) (lf 8855234388183685070992) (lf 1135028616763703500) (lf 1157564759124345024)) (node (node (lf 116558702772370) (lf 14227767363) (lf 116558702772370) (lf 116558702772370)) (lf 140200686117047) (lf 1908841) (lf 3195179)) (node (lf 12819112095) (lf 630851) (lf 140203907735783) (lf 3408225)) (node (lf 6715398561535624495238) (lf 12544308438262509879364) (lf 16712007896) (lf 1597447))) (node (node (node (lf 95118293082253) (lf 14362706006) (lf 95118293082253) (lf 95118293082253)) (lf 104465886920854) (lf 1144036915530023070) (lf 3383707)) (node (node (lf 118209782145171) (lf 14227767375) (lf 118209782145171) (lf 118209782145171)) (lf 35738356162593) (lf 16712081641) (lf 3277117)) (node (lf 2214830105) (lf 5436448837) (lf 13577312605488510795824) (lf 3506535)) (node (lf 1342130966965370923) (lf 122610110881943) (lf 17114816699) (lf 2031751))) (node (node (node (lf 1695919) (lf 126456051843126) (lf 1695919) (lf 1695919)) (lf 137451504222362) (lf 15504023779) (lf 3211543)) (node (node (lf 32437673631771) (lf 117661971955796) (lf 32437673631771) (lf 32437673631771)) (lf 565315) (lf 68726792478821) (lf 3260743)) (node (lf 864779649611399312) (lf 15906480269) (lf 974965) (lf 3252619)) (node (lf 7449468971) (lf 1117012018962530456) (lf 140754468831452) (lf 117657945423896)))) (node (node (node (node (lf 9518817198302440767492) (lf 131951865233436) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 62126769446929) (lf 8389369941) (lf 1148555359906676926)) (node (node (lf 1728659) (lf 12885549120) (lf 1728659) (lf 1728659)) (lf 69823216705567) (lf 108203214782563297027211302) (lf 3359011)) (node (node (lf 2214846487) (lf 138553901154406) (lf 2214846487) (lf 2214846487)) (lf 8486466157489704943750) (lf 69826572574827) (lf 3473751)) (node (lf 30239321546787) (lf 5839167571) (lf 8389566549) (lf 10469212167))) (node (node (node (lf 1122439) (lf 131952670539816) (lf 1122439) (lf 1122439)) (lf 3691405347) (lf 1135028616360984732) (lf 3195139)) (node (node (lf 30238650343447) (lf 15301640259) (lf 30238650343447) (lf 30238650343447)) (lf 140200551866551) (lf 62129454227497) (lf 3178801)) (node (lf 14966579355) (lf 12175328519692063703106) (lf 9372022478413690945710) (lf 3514795)) (node (lf 26940786663433) (lf 12544308438262509879364) (lf 8389615723) (lf 1695879))) (node (node (node (lf 647185) (lf 2031788) (lf 647185) (lf 647185)) (lf 104465886920854) (lf 193520355475536) (lf 3326217)) (node (node (lf 1253401) (lf 15301640271) (lf 1253401) (lf 1253401)) (lf 11806208975238779568160) (lf 7449976939) (lf 3375425)) (node (lf 35736342700049) (lf 6241755205) (lf 141303419363565) (lf 3211631)) (node (lf 129205167022243) (lf 972895731106496662) (lf 2072701) (lf 17046757502))) (node (node (node (lf 5435957261) (lf 139650191573046) (lf 5435957261) (lf 5435957261)) (lf 68723839311901) (lf 15772442787) (lf 3375385)) (node (node (lf 10404224882845128286226) (lf 16644735060) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1614019) (lf 68726792429645) (lf 3244363)) (node (lf 1368227) (lf 778319) (lf 1007735) (lf 3375485)) (node (lf 11879702695) (lf 104576584825608357357961242) (lf 69826975096895) (lf 16644243480)))) (node (node (node (node (lf 1597587) (lf 11544100904) (lf 1597587) (lf 1597587)) (lf 106114751766697) (lf 8389369885) (lf 141304358969585)) (node (node (lf 1253523) (lf 125357211287616) (lf 1253523) (lf 1253523)) (lf 96114251527134608856825886) (lf 128108608413863) (lf 3522851)) (node (node (lf 4228112411) (lf 139654083887216) (lf 4228112411) (lf 4228112411)) (lf 15637995657) (lf 69826572574767) (lf 3490139)) (node (lf 56628540153895) (lf 5839151123) (lf 8523800631) (lf 1409031))) (node (node (node (lf 1122313) (lf 12215222326) (lf 1122313) (lf 1122313)) (lf 1499191) (lf 8523604055) (lf 3326211)) (node (node (lf 47832447049751) (lf 16107044931) (lf 47832447049751) (lf 47832447049751)) (lf 140200551833759) (lf 16175145191) (lf 3424567)) (node (lf 1318945) (lf 1925325) (lf 62129856913489) (lf 3424613)) (node (lf 89464347826477860678582280) (lf 1761367) (lf 8523833435) (lf 14362402902))) (node (node (node (lf 1187975) (lf 105565330604086) (lf 1187975) (lf 1187975)) (lf 35737953443865) (lf 193520221159456) (lf 3326221)) (node (node (lf 1261038683667218440) (lf 16107044943) (lf 1261038683667218440) (lf 1261038683667218440)) (lf 141300197744817) (lf 16040960235) (lf 3506497)) (node (lf 106113677910173) (lf 7315496973) (lf 132507057856689) (lf 3408241)) (node (lf 15906218155) (lf 136903762043093) (lf 14020088513050138345532) (lf 100065759117336))) (node (node (node (lf 5436088337) (lf 12482895930) (lf 5436088337) (lf 5436088337)) (lf 1564735) (lf 107598678076773038304280644) (lf 3490073)) (node (node (lf 102814874558611) (lf 126458199326806) (lf 102814874558611) (lf 102814874558611)) (lf 1613893) (lf 139104127639781) (lf 3178833)) (node (lf 15235080355) (lf 1827023) (lf 1007715) (lf 3473789)) (node (lf 12819226795) (lf 14832853147) (lf 14093884496544902398014) (lf 11544002588))))) (node (node (node (node (node (lf 155653) (lf 13087506460) (lf 155653) (lf 155653)) (lf 1450033) (lf 9224371956933029675162) (lf 141304358887615)) (node (node (lf 14027071633) (lf 126456320278586) (lf 14027071633) (lf 14027071633)) (lf 35738356211759) (lf 15906709733) (lf 3277083)) (node (node (lf 10478164982626875817996) (lf 126459138850916) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 15369609413) (lf 132507057627309) (lf 3424597)) (node (lf 1876131) (lf 7583965201) (lf 679987) (lf 3408255))) (node (node (node (lf 4630618117) (lf 13087604776) (lf 4630618117) (lf 4630618117)) (lf 132504104607913) (lf 139103053717709) (lf 141304224686273)) (node (node (lf 14295474329) (lf 139650862661696) (lf 14295474329) (lf 14295474329)) (lf 140200686117051) (lf 1044962122311188646) (lf 3457321)) (node (lf 86441664369572614550798358) (lf 1044953874766020744) (lf 110621361578709332567638062) (lf 3318163)) (node (lf 127005875314855) (lf 14698569875) (lf 140754200363224) (lf 12483354682))) (node (node (node (lf 756688309946753158) (lf 1409103) (lf 756688309946753158) (lf 756688309946753158)) (lf 93696104730989123407855638) (lf 105785658223678075989245982) (lf 3514795)) (node (node (lf 118207768879251) (lf 16913031292) (lf 118207768879251) (lf 118207768879251)) (lf 35738356260921) (lf 16712016101) (lf 3391803)) (node (lf 4362346527) (lf 1925339) (lf 62129454063665) (lf 3408231)) (node (lf 58827831894059) (lf 12618104422856248573974) (lf 16980598971) (lf 16107044871))) (node (node (node (lf 1433735) (lf 116560447045686) (lf 1433735) (lf 1433735)) (lf 104466155389082) (lf 7181492323) (lf 3293455)) (node (node (lf 14563877001) (lf 16913129596) (lf 14563877001) (lf 14563877001)) (lf 1153027620231053472) (lf 1941613) (lf 3227973)) (node (lf 725166411895472272) (lf 15906480325) (lf 9445818464107209818288) (lf 3539313)) (node (lf 4228259887) (lf 14564368537) (lf 140754468946156) (lf 10201194520)))) (node (node (node (node (lf 286739) (lf 117658213859356) (lf 286739) (lf 286739)) (lf 35737416572945) (lf 6241869853) (lf 1153061709118554302)) (node (node (lf 10109185075051814371347) (lf 139650460008506) (lf 10109185075051814371347) (lf 10109185075051814371347)) (lf 69823350956063) (lf 108203214782563847118798918) (lf 3490077)) (node (node (lf 14832378013) (lf 139653278580836) (lf 14832378013) (lf 14832378013)) (lf 12027664488512300269574) (lf 8855504637150434525356) (lf 3359063)) (node (lf 1876141) (lf 16174948497) (lf 1859795) (lf 3539327))) (node (node (node (lf 188423) (lf 117659019165736) (lf 188423) (lf 188423)) (lf 8855301943827497320592) (lf 995415378645057692) (lf 1157564758855909568)) (node (node (lf 1237015) (lf 14228676692) (lf 1237015) (lf 1237015)) (lf 140200686117039) (lf 62129454243941) (lf 3309867)) (node (lf 14966595743) (lf 745549) (lf 140203907735727) (lf 3440993)) (node (lf 8486285992611741450374) (lf 1531274456545771588) (lf 140754200363224) (lf 1105987))) (node (node (node (lf 112711552868493) (lf 15302230116) (lf 112711552868493) (lf 112711552868493)) (lf 12752183462) (lf 6376104017) (lf 3178761)) (node (node (lf 118209782210711) (lf 14228774996) (lf 118209782210711) (lf 118209782210711)) (lf 35738222010401) (lf 136905372803241) (lf 3326269)) (node (lf 35736342732817) (lf 6241787981) (lf 13577312605488242360368) (lf 3539303)) (node (lf 102816082665643) (lf 119311441649815) (lf 16846250171) (lf 16912449543))) (node (node (node (lf 927837191354318982) (lf 131953610063926) (lf 927837191354318982) (lf 927837191354318982)) (lf 35738222026781) (lf 15772459235) (lf 3227927)) (node (node (lf 32437539397651) (lf 125358553464916) (lf 32437539397651) (lf 32437539397651)) (lf 581699) (lf 68727060930661) (lf 3342663)) (node (lf 1335331) (lf 8707854109071898083468) (lf 1007733) (lf 3449251)) (node (lf 7449468967) (lf 8255152219) (lf 2089087) (lf 125354526933016)))) (node (node (node (node (lf 1204359) (lf 16644276252) (lf 1204359) (lf 1204359)) (lf 11216124826914795094032) (lf 6241820701) (lf 141304359002361)) (node (node (lf 10403111059) (lf 13893107776) (lf 10403111059) (lf 10403111059)) (lf 69823216672815) (lf 131407277777123) (lf 3391779)) (node (node (lf 4228128799) (lf 139653412798566) (lf 4228128799) (lf 4228128799)) (lf 14564253893) (lf 62129856929839) (lf 3490135)) (node (lf 56627600613411) (lf 6107603027) (lf 7852564565) (lf 10470088732))) (node (node (node (lf 1237127) (lf 16644374568) (lf 1237127) (lf 1237127)) (lf 3691405331) (lf 1826911) (lf 3227907)) (node (node (lf 47830836387863) (lf 15302418532) (lf 47830836387863) (lf 47830836387863)) (lf 140200551866543) (lf 136904835916005) (lf 3309873)) (node (lf 12819095703) (lf 1695949) (lf 1974385) (lf 3539297)) (node (lf 57727649128457) (lf 1531287651155091524) (lf 8389615707) (lf 14227767303))) (node (node (node (lf 647199) (lf 16912842876) (lf 647199) (lf 647199)) (lf 35737953558569) (lf 1585318752055590944) (lf 3178765)) (node (node (lf 31338296188951) (lf 15302516836) (lf 31338296188951) (lf 31338296188951)) (lf 11806208975238779502624) (lf 7449960547) (lf 3408193)) (node (lf 2214797329) (lf 7315497029) (lf 141303419363561) (lf 3285391)) (node (lf 1053937981860438178) (lf 999917878962077846) (lf 14020088513050675347548) (lf 85772107743256))) (node (node (node (lf 2214731785) (lf 105565599039546) (lf 2214731785) (lf 2214731785)) (lf 1423205656265465914) (lf 8634112179769926238370) (lf 3408153)) (node (node (lf 10404368998033204142098) (lf 138552693194836) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1630403) (lf 13429734148749317144652) (lf 3260747)) (node (lf 1400995) (lf 909391) (lf 974947) (lf 3391869)) (node (lf 12819243183) (lf 14967087323) (lf 69826438225983) (lf 138548666662936)))) (node (node (node (node (lf 1597603) (lf 100066832859176) (lf 1597603) (lf 1597603)) (lf 132503030833321) (lf 68725718556749) (lf 141304358969537)) (node (node (lf 1286291) (lf 126456722931776) (lf 1286291) (lf 1286291)) (lf 96114251522628260181950494) (lf 127008828350631) (lf 3326247)) (node (node (lf 6375596059) (lf 16913465468) (lf 6375596059) (lf 6375596059)) (lf 1044953874766020804) (lf 69826438324327) (lf 3162463)) (node (lf 30239724199971) (lf 14430150867) (lf 7986798679) (lf 1409159))) (node (node (node (lf 22541666164741) (lf 12483657786) (lf 22541666164741) (lf 22541666164741)) (lf 34638307581975) (lf 6376054815) (lf 3350935)) (node (node (lf 84022336846697872777953286) (lf 16107724912) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 7084410014100092207262) (lf 16712016103) (lf 3473719)) (node (lf 18144022470681) (lf 1794255) (lf 62129856913457) (lf 3457381)) (node (lf 10920940896786848227336) (lf 52232641470487) (lf 8523833403) (lf 15301640199))) (node (node (node (lf 1302673) (lf 12214362166) (lf 1302673) (lf 1302673)) (lf 1531963) (lf 1859683) (lf 3162383)) (node (node (lf 10330428900450345598984) (lf 16107823216) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 141300197744801) (lf 15906726059) (lf 3522881)) (node (lf 106113677910169) (lf 14027432133) (lf 141303419347121) (lf 3441009)) (node (lf 15906250925) (lf 16711885015) (lf 114852565098911132447113276) (lf 102264782405656))) (node (node (node (lf 5436219409) (lf 13893058618) (lf 5436219409) (lf 5436219409)) (lf 35738356244535) (lf 13134604257418583777378) (lf 3522841)) (node (node (lf 120409073885339) (lf 131955757547606) (lf 120409073885339) (lf 120409073885339)) (lf 55531042086981) (lf 139104127639725) (lf 3211601)) (node (lf 15235113123) (lf 1958095) (lf 1007699) (lf 3506557)) (node (lf 16040452267) (lf 14967070931) (lf 14093884496544365527102) (lf 100066027552796))))) (node (node (node (node (node (lf 286725) (lf 10469629980) (lf 286725) (lf 286725)) (lf 35737416622121) (lf 1810525) (lf 141304358756543)) (node (node (lf 7674638256168252833928) (lf 131953878499386) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 35738356211743) (lf 1062977070778040516) (lf 3326235)) (node (node (lf 10478164998020239958042) (lf 131956697071716) (lf 10478164998020239958042) (lf 10478164998020239958042)) (lf 15369674949) (lf 139104127590605) (lf 3473749)) (node (lf 1417385) (lf 12396716465226540220432) (lf 111830139851395718072385586) (lf 3441023))) (node (node (node (lf 1170973287317045253) (lf 11274936360) (lf 1170973287317045253) (lf 1170973287317045253)) (lf 7084346957107568115856) (lf 139103053717661) (lf 141303956250817)) (node (node (lf 1745049) (lf 1597519) (lf 1745049) (lf 1745049)) (lf 106115691372719) (lf 1071984270166769830) (lf 3506473)) (node (lf 10805829787) (lf 1044953874766004360) (lf 140203907735787) (lf 3342687)) (node (lf 127005875298467) (lf 8043744303020015894674) (lf 17181909224) (lf 12885426183))) (node (node (node (lf 1155085) (lf 1695916) (lf 1155085) (lf 1155085)) (lf 93696104703966975552176150) (lf 140202699612375) (lf 3522821)) (node (node (lf 118209782161559) (lf 17046683715) (lf 118209782161559) (lf 118209782161559)) (lf 35738356260913) (lf 136904835899561) (lf 3178813)) (node (lf 18143888220177) (lf 1053962173398220994) (lf 13577312605488510992464) (lf 3424615)) (node (lf 58827831861283) (lf 103367511432038389123694614) (lf 17114816747) (lf 16107233392))) (node (node (node (lf 1433759) (lf 117659958689846) (lf 1433759) (lf 1433759)) (lf 137451705688234) (lf 6913024035) (lf 3326223)) (node (node (lf 972865490711134344) (lf 17046683727) (lf 972865490711134344) (lf 972865490711134344)) (lf 140750441808032) (lf 62129722712165) (lf 3211591)) (node (lf 864779649745649816) (lf 15906611405) (lf 9445818464106941382832) (lf 3391859)) (node (lf 7449485359) (lf 136903762026649) (lf 140754468946140) (lf 13892780056)))) (node (node (node (node (lf 548883) (lf 125354795368476) (lf 548883) (lf 548883)) (lf 62126769446953) (lf 68725718605909) (lf 1153061709118423230)) (node (node (lf 1237139) (lf 12885450816) (lf 1237139) (lf 1237139)) (lf 69823216705591) (lf 108203214782563847118798886) (lf 3522845)) (node (node (lf 990879889489084556) (lf 131956831289446) (lf 990879889489084556) (lf 990879889489084556)) (lf 12027736546106338197510) (lf 1957999) (lf 3408215)) (node (lf 125355869667490) (lf 1080978823360118928) (lf 16779067602) (lf 10200743943))) (node (node (node (lf 319495) (lf 125355600674856) (lf 319495) (lf 319495)) (lf 8855301943827363070096) (lf 1135028616763703452) (lf 1157563659344281792)) (node (node (lf 30238247673875) (lf 14362001475) (lf 30238247673875) (lf 30238247673875)) (lf 140200686117023) (lf 57731273498665) (lf 3326251)) (node (lf 10671579287) (lf 745551) (lf 8855513644349823500462) (lf 3473761)) (node (lf 1384489) (lf 1531287651155091538) (lf 2056315) (lf 1597575))) (node (node (node (lf 112711552966797) (lf 15436447846) (lf 112711552966797) (lf 112711552966797)) (lf 12752183446) (lf 6376005665) (lf 3211529)) (node (node (lf 6715326495144419672198) (lf 14362001487) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 96716463925156082222497824) (lf 16175145129) (lf 3277119)) (node (lf 2214830097) (lf 7315529805) (lf 13577312604388730732592) (lf 3391851)) (node (lf 102815948431523) (lf 999917878962176198) (lf 16846119099) (lf 16912539772))) (node (node (node (lf 1187857) (lf 16644489270) (lf 1187857) (lf 1187857)) (lf 68723839311931) (lf 15772475619) (lf 3277079)) (node (node (lf 50029725442067) (lf 126458065109076) (lf 50029725442067) (lf 50029725442067)) (lf 680003) (lf 62129722662989) (lf 3162443)) (node (lf 3422871587) (lf 663631) (lf 958547) (lf 3187075)) (node (lf 7449600047) (lf 6376087635) (lf 69827243663455) (lf 126454038577176)))) (node (node (node (node (lf 1335431) (lf 138548935098396) (lf 1335431) (lf 1335431)) (lf 11216124835161333678096) (lf 8389369933) (lf 141304359002353)) (node (node (lf 14161207443) (lf 116561118134336) (lf 14161207443) (lf 14161207443)) (lf 69823216672799) (lf 128108608643239) (lf 3457315)) (node (node (lf 6375612447) (lf 16644964464) (lf 6375612447) (lf 6375612447)) (lf 14564335815) (lf 69826572574823) (lf 3539287)) (node (lf 30239724216359) (lf 5704933395) (lf 8523800679) (lf 11274616839))) (node (node (node (lf 1368199) (lf 138549740404776) (lf 1368199) (lf 1368199)) (lf 3959840803) (lf 6376087639) (lf 3252619)) (node (node (lf 47832447000599) (lf 15435874371) (lf 47832447000599) (lf 47832447000599)) (lf 140200551866527) (lf 15638257893) (lf 3359031)) (node (lf 14966579351) (lf 1679555) (lf 62129856946257) (lf 3375461)) (node (lf 10920940896786848227366) (lf 14832836821) (lf 8389615675) (lf 14228185172))) (node (node (node (lf 647215) (lf 17047060606) (lf 647215) (lf 647215)) (lf 35737953558553) (lf 193520355475488) (lf 3195149)) (node (node (lf 1261025489527685128) (lf 15435874383) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 11806208975238511067168) (lf 7449960491) (lf 3440961)) (node (lf 4362346521) (lf 5167947789) (lf 141303419363537) (lf 3309935)) (node (lf 1053944579064422562) (lf 999917328870719638) (lf 14020088513050675347516) (lf 92369177608216))) (node (node (node (lf 3288473609) (lf 12482797626) (lf 3288473609) (lf 3288473609)) (lf 1423205656064114716) (lf 1876069) (lf 3424537)) (node (node (lf 10404369013426501148690) (lf 139652204838996) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 1728707) (lf 139104396091627) (lf 3293515)) (node (lf 1859747) (lf 1712335) (lf 974931) (lf 3416479)) (node (lf 16040468655) (lf 14832853203) (lf 14093884496544902529118) (lf 139648178307096)))) (node (node (node (node (lf 106663500726406) (lf 102265856147496) (lf 106663500726406) (lf 106663500726406)) (lf 106114751766673) (lf 68725718556701) (lf 141304358904001)) (node (node (lf 14295474323) (lf 131954281152576) (lf 14295474323) (lf 14295474323)) (lf 106115691405495) (lf 131407143297191) (lf 3375401)) (node (node (lf 4228112407) (lf 17047683198) (lf 4228112407) (lf 4228112407)) (lf 972891882010476680) (lf 69826438324271) (lf 3211615)) (node (lf 56628540203047) (lf 14295916691) (lf 7986798647) (lf 12214255623))) (node (node (node (lf 22541666230281) (lf 12886310976) (lf 22541666230281) (lf 22541666230281)) (lf 65425170161687) (lf 8523603999) (lf 3416479)) (node (node (lf 84023517438318590189256710) (lf 2031683) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 9371810785588751483038) (lf 136904835915945) (lf 3506487)) (node (lf 35736342749213) (lf 1925327) (lf 62129856716849) (lf 3506533)) (node (lf 15637749927) (lf 12618104422856248672326) (lf 17114833147) (lf 15301927012))) (node (node (node (lf 1433745) (lf 13087719478) (lf 1433745) (lf 1433745)) (lf 94905178124558541550665770) (lf 6913040483) (lf 3211535)) (node (node (lf 1261038684137005064) (lf 2031695) (lf 1261038684137005064) (lf 1261038684137005064)) (lf 106115624206496) (lf 16040943787) (lf 3547567)) (node (lf 106113677893785) (lf 14832771277) (lf 9445818464107210014928) (lf 3457393)) (node (lf 1062946280693907596) (lf 14564384921) (lf 14020088509751603462204) (lf 105563317338136))) (node (node (node (lf 10805715085) (lf 116560715481146) (lf 10805715085) (lf 10805715085)) (lf 35738356244527) (lf 13134604255219359170628) (lf 3162395)) (node (node (lf 981871590655615122) (lf 16644751446) (lf 981871590655615122) (lf 981871590655615122)) (lf 55531042021381) (lf 132507057823917) (lf 3342673)) (node (lf 1384611) (lf 1712209) (lf 1007667) (lf 3539325)) (node (lf 12819226791) (lf 16846151899) (lf 14093884494345342271550) (lf 102265050841116))))) (node (node (node (node (node (lf 155655) (lf 13892812828) (lf 155655) (lf 155655)) (lf 62125695688745) (lf 6241869909) (lf 140203773386943)) (node (node (lf 1204243) (lf 16644522042) (lf 1204243) (lf 1204243)) (lf 69823350956087) (lf 1892455) (lf 3391773)) (node (node (lf 10478164998020239958028) (lf 16644866148) (lf 10478164998020239958028) (lf 10478164998020239958028)) (lf 1026937276964839618) (lf 139104127590573) (lf 3490133)) (node (lf 15369347241) (lf 16174948557) (lf 2056419) (lf 3473791))) (node (node (node (lf 1105927) (lf 13892911144) (lf 1105927) (lf 1105927)) (lf 8855301943827497320616) (lf 139103053652125) (lf 1157564759124410608)) (node (node (lf 1745053) (lf 1695939) (lf 1745053) (lf 1745053)) (lf 106115691372703) (lf 1071983720075411622) (lf 3522857)) (node (lf 10805829783) (lf 647245) (lf 132507192090799) (lf 3375457)) (node (lf 127005875364007) (lf 1744981) (lf 17181909208) (lf 12886007872))) (node (node (node (lf 1207006482650996740) (lf 14228488276) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 93696104730989123407757334) (lf 1004422578034032798) (lf 3547567)) (node (node (lf 100615985488019) (lf 17047249022) (lf 100615985488019) (lf 100615985488019)) (lf 35738356260897) (lf 15638241449) (lf 3195197)) (node (lf 35736342732825) (lf 1679437) (lf 13577312605488510992432) (lf 3457383)) (node (lf 1342130966160039970) (lf 119311441748119) (lf 17114816731) (lf 2031623))) (node (node (node (lf 1695903) (lf 125356540198966) (lf 1695903) (lf 1695903)) (lf 137451705688218) (lf 7181459491) (lf 3358995)) (node (node (lf 1269787) (lf 17047347326) (lf 1269787) (lf 1269787)) (lf 1597507) (lf 68727060930667) (lf 3227975)) (node (lf 864779649745649808) (lf 14832738445) (lf 9445818463007429755056) (lf 3539315)) (node (lf 4228243499) (lf 16711884953) (lf 139105000063196) (lf 116558433779736)))) (node (node (node (node (lf 548899) (lf 126454307012636) (lf 548899) (lf 548899)) (lf 62125695639569) (lf 6241820749) (lf 1153061708313116862)) (node (node (lf 1269907) (lf 13087801408) (lf 1269907) (lf 1269907)) (lf 69823216705583) (lf 108203214755541699262988326) (lf 3522847)) (node (node (lf 1302559) (lf 16644882534) (lf 1302559) (lf 1302559)) (lf 15503909063) (lf 62129856929895) (lf 3424599)) (node (lf 1368103) (lf 1728595) (lf 8389566565) (lf 10201653272))) (node (node (node (lf 581639) (lf 126455112319016) (lf 581639) (lf 581639)) (lf 3959873587) (lf 1135028616763637916) (lf 3187075)) (node (node (lf 47830433718291) (lf 14362894422) (lf 47830433718291) (lf 47830433718291)) (lf 105015911309487) (lf 62129454243881) (lf 3359023)) (node (lf 12819095707) (lf 876623) (lf 9372026984762365821102) (lf 3490145)) (node (lf 31339370061863) (lf 1531287650685304900) (lf 8523849851) (lf 1105999))) (node (node (node (lf 112161729937549) (lf 16107536496) (lf 112161729937549) (lf 112161729937549)) (lf 12282282134) (lf 6241787937) (lf 3227913)) (node (node (lf 7895918115861830975622) (lf 14362992726) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 11806208975238779568176) (lf 16712016041) (lf 3350935)) (node (lf 4362346525) (lf 5436448781) (lf 132507192107241) (lf 3309933)) (node (lf 129205167038635) (lf 999917878962176150) (lf 9372081034554964132026) (lf 17046683655))) (node (node (node (lf 1140957193) (lf 138550679928886) (lf 1140957193) (lf 1140957193)) (lf 68723570860061) (lf 15504007331) (lf 3326231)) (node (node (lf 50031738724379) (lf 131955623329876) (lf 50031738724379) (lf 50031738724379)) (lf 811075) (lf 68727060930637) (lf 3195211)) (node (lf 10699552943005631823907) (lf 647239) (lf 958515) (lf 3219847)) (node (lf 91277957943850287122169894) (lf 6376087579) (lf 69826975227967) (lf 131951596797976)))) (node (node (node (node (lf 1335443) (lf 139648446742556) (lf 1335443) (lf 1335443)) (lf 106114751783085) (lf 6241755165) (lf 141304359002305)) (node (node (lf 14161240211) (lf 117660629778496) (lf 14161240211) (lf 14161240211)) (lf 96111964126363120197550110) (lf 131407277777063) (lf 3506467)) (node (node (lf 2080595991) (lf 138554572243056) (lf 2080595991) (lf 2080595991)) (lf 14564253833) (lf 62129856897071) (lf 3359067)) (node (lf 56628003282983) (lf 6107619411) (lf 8523800663) (lf 11275395112))) (node (node (node (lf 1630343) (lf 139649252048936) (lf 1630343) (lf 1630343)) (lf 3959840787) (lf 8523604059) (lf 3285391)) (node (node (lf 47832446984211) (lf 15436636262) (lf 47832446984211) (lf 47832446984211)) (lf 140200551833775) (lf 136905372803303) (lf 3408183)) (node (lf 14966841503) (lf 1794253) (lf 62129856946225) (lf 3391845)) (node (lf 10920940896786378440712) (lf 990910679573217476) (lf 8523833451) (lf 14362001415))) (node (node (node (lf 9961593105864873607174) (lf 102266795671606) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 31339772715033) (lf 193520355377184) (lf 3244301)) (node (node (lf 1261038684137005078) (lf 15436734566) (lf 1261038684137005078) (lf 1261038684137005078)) (lf 11806208974138999439392) (lf 109412288176133265261609002) (lf 3473729)) (node (lf 4362346513) (lf 7315628109) (lf 141303419363505) (lf 3375473)) (node (lf 11879686315) (lf 14564384981) (lf 14020088513050675216444) (lf 11543969816))) (node (node (node (lf 5435957257) (lf 13087752250) (lf 5435957257) (lf 5435957257)) (lf 1423205656265465884) (lf 59930430971973) (lf 3473689)) (node (node (lf 102815008792731) (lf 125358687682646) (lf 102815008792731) (lf 102815008792731)) (lf 1859779) (lf 132507057873069) (lf 3342667)) (node (lf 11476983971) (lf 1695943) (lf 974899) (lf 3441021)) (node (lf 11745452199) (lf 16846135515) (lf 14093884496544902529086) (lf 92369446043676)))) (node (node (node (node (lf 872488965) (lf 105564391079976) (lf 872488965) (lf 872488965)) (lf 132504104607917) (lf 139103053766869) (lf 141304224751857)) (node (node (lf 1745043) (lf 16644571200) (lf 1745043) (lf 1745043)) (lf 106115691405487) (lf 1071984270166999238) (lf 3408169)) (node (node (lf 6375596055) (lf 139654889193596) (lf 6375596055) (lf 6375596055)) (lf 1044949476048404616) (lf 69826438291503) (lf 3244383)) (node (lf 88858040197222780681601030) (lf 14698602707) (lf 7986667575) (lf 12214919222))) (node (node (node (lf 9740061023700435124228) (lf 1409091) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 93694038668630720082395158) (lf 69825364451415) (lf 3449251)) (node (node (lf 84023517546408279781031942) (lf 2031811) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 9371806279240076607646) (lf 15638257833) (lf 3522871)) (node (lf 35736342749209) (lf 1794243) (lf 62129722695761) (lf 3539301)) (node (lf 1044931881915957384) (lf 12618104422856248672278) (lf 16980599019) (lf 15435874311))) (node (node (node (lf 1695889) (lf 12214460470) (lf 1695889) (lf 1695889)) (lf 94905178124558541550665754) (lf 7181475939) (lf 3244303)) (node (node (lf 14563877015) (lf 2031823) (lf 14563877015) (lf 14563877015)) (lf 140750441922736) (lf 15772442795) (lf 3178821)) (node (lf 106113677893777) (lf 15906513101) (lf 9445818464107210014896) (lf 3482023)) (node (lf 1433647) (lf 136903762043033) (lf 141304224768237) (lf 10201096216))) (node (node (node (lf 14026940553) (lf 117660227125306) (lf 14026940553) (lf 14026940553)) (lf 35738356244511) (lf 13134604257418382426180) (lf 3195163)) (node (node (lf 981886983952621714) (lf 138552827412566) (lf 981886983952621714) (lf 981886983952621714)) (lf 11953940561512599404548) (lf 139104396091597) (lf 3375445)) (node (lf 15369314467) (lf 7583965261) (lf 811091) (lf 3359103)) (node (lf 16040452263) (lf 14967070875) (lf 141304358985919) (lf 105563585773596))))))
set_option maxRecDepth 524288 in
private def p2299177 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x53c2e1888b04d60e9c3e888c70b4e16a430f84c3097628bc05489191216244c49e86d5041a21c431f86a11419296e2de8a598fa2231c04c8a4e94af015c37c876d0cb524b62de8901102e231c3e8892d149f00740c08854925b16f446388e713c2161c4968a4f121524b62de80990fea18f4451814714aa20dc12c80170722231c47389e108ea164c0c68509123a16f431e88a30b86222c1358a55106e295c2d285e9080a24b45174a578c3e24641068413125a0b5a52ac5bd1499294e36d82d28c7b16f431e8a51906e29360c288548c7b16f43e888c7035a18f448e86210b4a169c25d83db07ce1fd412b8871127a0074515c171132d24f600b808d127a093c0fe824c9247164c0a48a4c8c7b16f4515863d12462472526c41308b20eb42a0857f08f5248e10185bd118e239c4f085c30b7e18842d382df05ca0f9c09488550a12289c491836702c601740ea4a2b8b7a12a448e87018c42169231ec5bd123a16f4528890b0c7a06d40c787d10c4216942d384bb07b60f9c4898a4d141a265c438463d8b2616f442a869f0c7a1c042de891d0b7a231c47389e10a12188451385a7080a0f6c5154a518b7a231c47389e10b0e293e2828303090a130c48e4a4d831e066449d887094971dac3504a4993121162523c61f126924ce49986a0948b03241274a4384d6290a378c6f10661290e0a382d0948303744adc95b0e0128fe2848854947b1cdc34f4a258b7e16f42c385a5093e128c30f8a24947703141e84a39899e28de1f385a8946712a425d8a3308f528d60aa80d69443024c5104a3388ba244a518c47d0afe0eba515ca2b075928be26484cf123220dc10682d69247248c2f44a2d818a0932515c391120128a626185a2944f18842f44a2583fe14ba379c1a1049518de19886370de5288e2c4830107ae0eda510c12d01fd287e3988678943b093c12580ab04f2035c1668a1b926619d250cc5db0af211ea50bc0c5049d2856234830f096a128a492c4bb1249284e2ce8199048128462da827b0baa252c1674a0f805600b41224a0d895a06640da470b8f021c2a14dc05705361b3633087530d99282e095808100d5282614382ce940f24fc3b849d78b7a275a376c301076d18be31786ed0661281628a84390bf5280e10883830a9928062d785d4924b0c3c4e9858b094505a62cc82870a2a12bc492416582ca016c0b4407380ea01cc16a413182620ffc22449ff87220efa2fec45d0b2a12322fdc5fd0ae217ea4fec5bb04b927ee2bb857d0bf127e63bb87038ed61c0a4fbc599051a090a4fac57d0bad0abe0e582ae93e7185c4c949f1861e0f52345c6ef06610abe15782648c87190c34549ef8c26179215ac2b3056a01aa4f6c28d114527ae2e185c9123d19be33783310c7718ec37b42a1853e0a824f4c4390bf1279e158824c93cb13242d149e384f20b4a4f0c5bf0b820d124efc2ab055a01aa4d0c41108b11d064d0874093bb0a7412649db8c26168a4ecc3e70b551a1e3ba868693af14a430549d5937e0c84191830307191ba63a986e893a70c3c1e849d18b6a175a24ec49d0c21272e4e5835a939f1d7c3bc49cd8342093a4e5c32306420c041c649c9803a271e17882f306410a86150806a938b1cc43bd49c383e62706094806a937f0dd41bb83228d1b191c34649bd8eb21cde3ba873693770a8c13349b98a02178a1adc32306420d6c18349b78c7e1caa497c5e30bd216fc49749b587220eba33fc76f0cfd260e4c187009367141c2f149b1898616a2354c6690ede1aa2455c8ab003926be1f383e311e126b63da88cb00d51ce63b5873890ef21dc3d1801c8447088c0df49ab87ce0f7447e49a98efe0b4a4d3c5f5134b25dc393499d8156267412249a3826203f24d0c7810ead267e14685f8933b035c35ac6b50f0219c24cdc5170a1e266602b83310cba1dbc37749978496093c09980ce932b10942f249938b7a178a4c8c4c10b49263e25985a4931b252c16b498b88aa262636c872f8e621cba4c3c3e50b51261622a87738ee6260e3ba872893030e6c1e8497f92921d624bec5470bea257e4bb87568eff257c3bf47458ed61d1235fc6470d7d25ee209814f08a925e639a89778f021dfa4bac7450ed61e124b9c5c30b1925c6096809301991926324870b077d25be21c845492db051c16b496b886617d24b4c7850d731dac35c446d8346092c25184a508da08042974967877e25963c289638ed61c3a4b0c54709c6178a4afc7810da1257625485a492b71dd43394959883a175a325c057007e196c3b6864a92af1674246858104892556375866580ae18ec332495388321152496c92d07592546321870683ab07740b981d4929b05544a6494f92960b424a6c2d10bae252e36989498eea1dca4a3c3e50b4d251639a89438f021d024a0c6d1127f1e0435a493d803a06ac49dc08d049d24e600b818c926f05d4239493589961692499c76b0da9195e00880570c621dbc32e4635820e041402380eb0cae18ce00886350c6524c63af873a8db7191c36d492f883e108c1a2492d8da624ae3ba87009253004419886330ed21bc2493c0fb04d11ac632d876d0d610d061a0801c924b0664129848d0b0209021d9c59f016a0f021d5c3ab0ada0eca491c421084e0d120cec19d0a2e123205cc0b908760a141df85830485105e1bf841708b12486205843508a9) (q (ReplayFast.packedGroup 6 0x217645b885d016a225a45fc6ff0e4e0eac22c82f906fa0c9245dc19114cd21761468599045e22dc06e80ab0ce224fc509824110ba226a45bc0d90d6a27da459c6210b4d22be33a8a72914f20e445388ab84a609543ea48a5914a1fe2453c7f910321f5c0a38851107608bc13d8a430da21b5449f8675149e284c06b8849109a02ac4e98925074205c417a48a584d620ea15fc6210bd2179438082e105ca16f42ac81f3057e016c114488f815621760c789249083166412048238832053c0824803904a208432b47e189ce26623d6c6650e491b8617386e10cad1eae2e482648f5317244dd479387f21734134478180321d9a3bac0190e8d1dbe4ea89c68edb004c49e47698b3e2b1200ec7c500391d963e687648ebf1e3c3af475d8f921d723a6c79f0e991d1e3d387468ecf1ed445547318f721cc2391c7c10e451c6e3c9871a8e331ef438c47178fa21c5a389c7970e251bd63cd86f4868b1ec41a246e18f5e1b82367c0270d9d0bce01b82f285cf1eac17346e78402272a188c37706210c363d886e685d70dbc175430b86de0c2a175c2eb06190c2e175830a868b1eb41a2401b80360d1200cc0190689007645d801c8ecb230c00e475f8fc200723aec8bf00391d3642e801c8e8f223c00e4731915e0072391c8b700391c6e401801c8e3322cc00e4717918e0072389c82300391bd6420801c8dcf229c00e46e1914a0072367c7a900390cfe19f801c85e70bcc00e42e785ce007217ac2f500390cd619a801c85e30bc400e42f785ee0072008c6cf00211b2e36786ca8d5b1b3c356469b8d9e1a6a342c6cf0d09196636786588ca31b3c32843318e460cc202bc72300ad19ae3b4866a8dbb1da4373468b8ede1a2a318c76f0c611b1e3b786e08d871dbc36346558ede1952322c76d0c8919f63b6867c8d5f1db438d416f8dba05ba091c6dd0245009636e80248d4f1b7435346918eea1a4226bc77509ad196e3ba865a8d331dd4361468f8e621a3a34bc7310e25197e3af865e8d2b1d7c3ae46938ebe1d1a1f8c78107e107be3c081ee8cc71e04331408b8f02022a2c2c7670b091a463b2858489af1d3426b43f18e2e0fc2347c71907e10cc637a833083df1abc0f7416f8d3205ba333c69702dd198e348816e8cbf1a540b7465b8d2605ba091c68f0245022e333808a80af198c02b46458cb6015a31cc65f00ad00963228024802318e400849cb8c0613642a8852e938f271c4e5493d803224f2533c02b14cd28c62c98a308173167c05c46ef86e61bba537c2ef14dd0d6e4e3835a8c9700a4325419d8b3a0672492c3db124927de11789f6833f00b40cf40bb805602ea291c3730a450e161b6838485ff0ba417f452186e61482221c371088500fe014803e861b00bc186430b805e0c2a05fc02b017d02f601580bc8d9b0ac43664a0b86f2282a021c03100850e361ba838c819f00cc06740cd806603320d5c035035514b61bd852c835300d40d4444986f211221d2c2f5074914be1bd852e926f0bdc49b447385ee11ca223c379088d0c4617983108a630dec2984a9183f62a4233dc5bd0cf504c61bc813092e300cc4b84acf8a2a2b3622e848c95970f544674ac994d2175a563c30f093d2b161c880b5077d198633080568d9b172430842978bee151c10385f50a8e048410786cd052d18c63188010958715142a68511041e2662360c7810d81270e04089c295830324126449d893a094255fc1cd04c91d462e582648ddf0cc429086ef0ede1d4231dc1c7066218ec3564abd88660f3255dc0f30016071a55cc0cb04992ade1fb83f30c192ad61b2836703b90926019803504912a5643d8a949567172c0e7826495630d741b28562955f0a8c3074aad80ba016c15f4aab8b5e175a3a9c30f07a50a6614c86cd8d9a015a330c7530cc12aa61fb83f904cd2a9e445843910fd2a962818562860f0bc41834aa3897214a42b240c381860f3a550c39107592a7e1bd837709490d861b0835d06352a7615382a500d52a6e17c831a95330adc15c806a938b031407247078e0e27142ee4a978bae15ec1d444318aea0eb21e0c391078110b6218833708592a563d1806a952702ac21983ce952313740e94a8f8eee174a546c5af0bf11b8e3b486e28c9f1da432749b7816a05241df870f88aa26dc3874a8b87a20f4c1cf84489513244c2ce8870950f24042cf8870950b12f42d24a838b6a2a0620c85d68def1bdc1984a7f87c202a24fac56f13e929f62d485a714f713243144a3d81b6286c16b4a0d88ba12b45068a3d08f529e627185e69383093c12681fd138129de53689f90bad29d62c584a694e71cac22c4a718a1e24a2537c46308ca24a2536c59108220eb2535c941149d296e19184a50072296a534c57b0759299e05880ad0cad28461368a1094cb063c1274a6388660f52530c5910bb6297e4fc83ac94bb189449a4a5b831e06e252ac1a1132d293e05a859f048528be10e821700d51ac63588056939f052422c473b939e1cea4f0c3e1136119e64e286788ed7163c27585d48cf71f44463863d11ea027c52746758ed619d2323c6470cf5197632e8056925f16f447388c713c228fc2de88c711ce18f449788f4925b117424546a38976168a31ec63d0b7a1a8646387d10136293a320c3e70b4d18fe32086a28c7b16f431e88a314aa20dc40b892d123a0f6c52d87f504b2) (ReplayFast.packedGroup 6 0xe0c20784588d8705240a0815304ee1b0c32e4adb8b32065428c824112d217da31dc2390fba188415f87e515b503fe07f885101fe237c31d8adf83022b5604d875c93ab21ec56a40ff81fe22244ea88528c030f4c1e8860115bd2bce25d8af187b6168a4eac9d511e514862dd85f704c207a426a80570eaa14824eac27b045e1fcc47088c111561e6c40a814714861b4436986d5127e24ac33a8a4f142623fc48884bb07b627523cdc09b094306043b240ff915603fc3cd84a110f61f6c56a86130c3e222c44281550b320a1c10682d50da224fc4a1897702d2220c57384bb0afa27ec2fb8433154e14341ed8aea95bf162c24f44a189422b2e0c089cb81361d7a250c8ab1396187c13d84a102aa2b7410682d50da224fc13d822f149e2b2a56ec181141d2b2e1ed818101361cc2250c61f0c2609ec1178acb149e1284467837906ee239c1e980ab13ed2b2e13d86b70d7a24fc35c8699143e1b443c28acb15be2462565c27b045e04042cc85bb0bee17e41b98155087a10dc16a820b040a08343e180570cc21aac3418a0304c213540e3816b141f026c00e4a0381e602b406b44a18c3e184c13d822f149e284c25088f51202244c48c863d02aa08342f382d509c6141c36a86d71216292c34a84b10a8e1534286837d061e12ec52d44a184f608bc5098a4f0c3e16642dd89f70482283c05580b1031e0654250815505aa083456544a18c3e1b4436b89770d2a17dc2fc850d086610dc50185e70b0e16241e788f909761282501c37309c613ec2848507159608342888add115a23dc258854d14062bbe1bf899895bb0f4c1e78037073e0e8400d82f4959723ec492890c939722ac2f285e90b0e16242de85bf0b8224bc2848501139609ec117837906ee236c106815505aa1b4449f89f7149e02ac56549cb84f6006400d801d041a272c1798599045e27dc5278a13048202ac3988723031e0f54253844900ca14ba4e5c93f0da2229e0aa82d48f3703fc3cd887b0c751e6e07f879b0fca18ea3cdc0ff115618ec46589cb100d03fe453879b0666017c033833b009e043404d80fe8f3720ec3eb879b11562b72576c61f15c712dc2d24add84f608bc56e86130c3e2b84368893f149e2b8c1ed890095bb09ec2f285e90b7e170456e893f0da22b9427f8ae095cb006400d86f495bb09ec1178a4f07b621223cdc7d70f3622ac56e86130c3e2b9441d4aeb861e127c574c58b07992b9e52782410486223c43f4ae5845e09ec57086d10da61b5449f892b0cea293c5098ae311ea24044728913118a055425d89d495c709ec1178a13149e16644fb82410156063c424892510992b864278adf82aa083416a4add8bca17a42c485bd0b7e17042d18a29099212ec285836306be0da4086809b144203fc09883cf00b60c44021831c914f08e43cd88a6918f188430988a30b32104c1ed88c6938f17942f485bf0b82142446146a9851a1664117825713ee22ec120463b91561aa431d88f10fe2221c409822f04f6051c0c08a430eba1b4436c893f0e5e293c5098091011a23f4487830f07aa104c49e463b8c761fcc3ed87e70fbe1e343f187d3045e09ec1358adb0c26187c0c087f50fde1d7c209814f0b3216ec1068a09010e1b4436986d9127e1b04343892b0e5e090412f8107075611640ca819101d201c401186568c7718ec4e38815111209ac0a3822f04f60b44368893f149e2b461ed88fe938f271c3fe814715aa184c30f888b110a104c143820d05aa1b64397845514e70f6c55349c7845e09ec4e3861f139620440aa820d05aa1b4449f8a4f07b6202a4e3c9cb15a118ee43e88a9119223cc404822f04f609ac0a38a4313761b4436c86130c3e24fc36089770e5e23d447784170b3216ec4fe824104be17dc0f484d5032203bc31d46a99156271c35487f1110e204c117827b0302290c3ae86d1127e293c5098091011a23f44e9890e8d5322ac53987f30fb61f4c117827b04d62b6c309861f0fea1fbc2cc85bb041a2824368893f0d8225dc4fb824104be09742fb85f9032a064407580e909aa071c21c86a901792b6e2f285e90b7e17042848ad9803600643af4a73915629cc3fe8889028e2b54309861f111622142098287041a0b5436886d30daa1b6449f8943125619d439781690756037422c845511060be401c837d154e2b5e187831c95ab17942f485bf0b821424569c01b003221da539c8ab045e09ec539881515a2184c30f8817102205542cc820d05aa1b4449f8a4f142627dc120880b111e203a568c5e50bd216fc2e08509158b006c00c871a94e722ac4e549d5861e037406b8039007600f405583211176274c17c8241071e15a41d749cb828e09ec52186d50cea08bc368893f0db21cbc369892b0863037406b803b007a104c22c83ab06da0ba445d84310481271e43e87e711e623c4404822f04f6290c368893f149e284c47488ed1376184c47a859913ee223c12049bb8bca17a42df85c10a121e0600d8780914f229c4dd881d10361fdc41a8833138e0afc40f49c78faa08bc455827b14861b4449f8a4f07b620aa4ddc8a710a2214c3eb883913760afc41e49bb84ae1fe441d827b14860f6c36a88490cea02d451a48bb832a22ea49ec43308a9231e44b8391087226da45bc873057e2222218c5690861229e45388b69187006c00c875c916f214442988b31079))) (q (q (ReplayFast.packedGroup 6 0xe4451a83bf16371c2c338404f8c4221cc0aa804f0306062c50f88770db2026c45282d6962f18ec51980c9019721dc04ac1811075016e31080ff00b6216450185bb012a226c2ca85150196225c21c85f50f121a5c4ff8b15815628ce126824f03fa1ba2065c621113612bc51980cb113126f64de85468197280c28a862101962c3c13c824d049603240b88746819711742c98a030b2a184c3c187870e6e1a4c23d848b091a138c184818f0bce093c1ed85890b82032c22483cc946718845194a5b8e5e1d82519c1830e8e28960648b10812b280c310863b112e025444c8593144a27a413c824d049606940468746944b280c21c8597072218843c1878912561a5c4ff80ab049e069418986e78ffe1a9604d87468627104c1d640959406188444b84390b2e11a425985a90d4a27a42fa82790a1a0934125849f034a0c4c24285df0e8e02542c646a5896611a450184390b2e0e4431088930f121a5c1de89ff061202ac512849f049a1b9c2f3405b8176296c519805b0d492c46126824f03fa06aa352c20d04b2184c58882790502093412589130156063c25786a49623083430988a716221b44257897711f22c64489405b841a28cc12c861300b62c5413c8281049a092c48580ab031e12c4352c1b50d4a287c51a4b15841a184c12c88a70da21b544bb8a4b162e2c643e88b1512152c662dd89e8962f1ee447b8b15896206d40c78b139276265a02dc61308d2016c13c8281049a092c31e87d1034a163404a82f480b7096445386d50cea013e3098621096616a42348183031628d4055824d049e07f401a82bd00ce016c097804f015202442c685df144a0c4c242404f8136043419a804e94670f6c5868a330b5129e600b80a8946712a412c820d0c262c4413c8281049618f4485818f0b2606d434f873714f228ca588c259041a2c2658488a6961f16ec13b4b0d89862c2e1ed85a896131b5433a8a4b036a063c1278b07815628d2453c259114d296e12c820d0c2621c40aa85bb05020b5436886d50dae25dc525869504ee21a452d89e910c9296e25d861f0c260f6c1878a1510ce12c452d84e30bce161c2df8b05893e128c0ff852e94b7151c2a6850d06fa296a50ac30f08d2285457ec49f03fe05c40d4410f8bea25941de40bb8176043a515c5e90906063400b8a2a821f169425484c90976130c3f787ed0fd62bf42c9845d021e11ec39b87590a8e14545804b0387b6169a580c63d0bc92bf6106885d0fad043e27185e881771f643ed86210c261f743fa85bb05022bf43f483910b2e10e42fc87890d2e27fc1de80ab049a093c0fe82bd021e02ec57fc4870dd305c40d540bb8fb21fb40d28aff017619b437482ea95ff021c3af4afd95fa121c3eb81810eda1d7a57ec63b0fd928a6288868a93d3165c4f4463b87b610c625d85a884ef165428a85f681ff03fc31d88f30fe6222448d843104ed231e31c86dd05d522de2ce8199095a1174247488f87b628a213bc8a104ee247c3e688e305ca0b844ef821d10a51b160ba858c84ef09dc48b86c38992169213bc889051a08bc12b88e111821f2c13b8a4f15a2169a218c91b1142186c48f828d0b32189448b822f04ae238446087cb04ee293c50989f7048223fc447891084ef08bc12b828d0b762b6c2cc86bd127e1ae450f84310f0a29d42fc843d0c8a015c33086c50d561a0c13b88c68c7703fc11c863b10e6221c31089d5116d18ee07f863b113e1b0c146891d0c2e271a361c6c3138d2bee28085e8938f2144130c8df138d071e02b86610d561a0c0e380f304c11b0e47886c30fe12be621b843d133129d601e815301b91b0e44f8617123a16ec2cc8623122a095c46e87c7117a08bc42886c30bce162456f8813086224fc4bb8a4f142627dc2fc88fd121e02ac21989f08863104c0a4825715b6166433886ff0e4e10c420b845508b21ae421b87850bee144421e838313311b0e428889f0c2e24742dd85990c46245412b88dd0f8e22f411784e30a0e241c361893f12ee293c50989f7048217e42fb88fd121e02ac0c784330a1a0c3c53a83d495eb214456f88129587095c06e80d7007a299a361c7570e6a1bfc34e84b10b2608bc12b85bb15b6166457a848108f61ae417d857f0f0a0eb42fc8407087a112c561463b81fe1b0c31d41b7807606da045c395015a022a4ddc8cb13752bde422884f09fe2b92218c257029210c257ac2570962120417482fd0d5200f410781ba95770e541d64a038c42184c45146c38d8608e415f86c3107927b6310883c8d87217436186210c2627b2361c85d0c421b0c44a485d8bd21dd40ed82e48eeb17942e085e90a1213ec449801b0ee91b0e12b86210c26187c4468891114622742cc85bb0d862aec42e822f04ae16ec56d8599112222343d28af70b76166411786b70d7a1ae457a8699143e1e14341825f0bf2046c1f78a02957708bc12b85bb15b6166444887a5029205040a9866100ae1a0c3558af7118f16ec35b86b90d321e1412f89fd0bf217dc1f784d515751b0e11782570c42184c451861f113a16ec56d8599112222343d286c315f209dc42ec8c70826217401c803b007a1aa449f86b9117e1e1425d85f70a2a226a57cc22f04ae16ec56d8599112222343d286c915ea2bde5278a1313ee090444b888f11352bd635e86b90e5e1e142fc85f7087a10dc28886610c6e) (ReplayFast.packedGroup 6 0x1dd63ba883c96fb09e43054b7b841a20f25bcc295052619725bbc09b10ed2dd601e815101b92b663f285bf0b822b620a6c14d08b128a62a68a29070619725b9c26b029e0b425b8c6310c66197428986f096df101c22a4b6d88ca123a5b5c02b0052036a5b4c36d06e6152a5b3c34b06920eaa5b2c2f505ee16325b1c36d06e2115a5b0c03b03750ebe1bf840f08a10d461d68351075d2d7e509852096bb09e413b4a1585da0ba41d744b5896a28525adc20b02a20b521f8c393080e10dc1f84b418c8a197436f8631072a0eb41d7835105fd045608981150bf12c061b983710be90a462dd843d052128a62a6854706fe28a2147c5bb051e07ae28c85f6821b2ce424082fb0d15013e027881d105220d4419810d103607ac2f485e50b7e170411b8509103108de413823683d71f544108795104a1884309861f103e20dc41888ab03d61a6a4fec9f70d6a28d20f5c5bb0b32055413d822f04d6104c52186d10da61b6449f86c112ee1a1c397824113fa17e42fb8107082e11640f584d500e22be20efc1df103105b62cc80b508722c72086c827021a20c430f85a5098217a42f2850109ea13fc2e0801b0319043640e88290faa05b408687d51052169c1ed882b02aa2d04580416d903a1884309881f106e05545a0816c96b309ac34dc8190fee077e04d819f83021c4a0b6c82b103a20dc2dd881f04722084412863b161a20bc41684ab01fe14542ca859308ba1e0c3c387370d26122c246830b031e1bac36e824b049e1a6c09982bd03be067c0b6869108f62ce41c98b5789da1bc25a0c391164610e42cb87890d2e1cbc1df84550156104c12787f702e2026c38942378036006438940ff85022c3a027c0ff009e1fcc444891b046e245c49188a104b22d4c26485a50b5218641ed8155123e23fc1408b230efe0b42491c6250d8508de43788890fe623cc49185a5046e130c5a08908846f23cc4918237123e0aa417042378b4e169411b8b558986242252dca5b0a952d1e13c85f6846f164c2dd84a911c223043e584bb07b6244447f85150b2a11741c88439168e17d437f87350f060ebc59b8b390d220bec17e8235046e24a2491c7f31246247c30d8b41169724240c58852968322841068b5304b2055416b86d5149612c450e818f0369248e3f98b4b0406083442988a105ba062c0c0827912121d94258809b102a2d043c1878912561cdc397892296a709ac5a7c8530f3620525a5c7f3169e24245a588150292104c58688ff08722d1c3938454969f12c42c987cd169e23fc5898391168e1bfc189881516a305c45a44b4f8b76238446087cb07b616a425d89110a2a165422e8b4f031e12343a189430d261cdc3ab8787167211ec2a58b410bea13b41c1828f15f12d3e12780c9169b1d940c088529697060c5a4c09b0ec92d1e21c85970e1625dc4ff8b41168b02ac5a1c27904992d062dd8b0f13d224440d3c63b11fd013e07f804f034d2cfe28a85950be92cf622b8b3b8a7a17ea59cc4e508be11ea59bc393080e0eb259ac54b089a17ea599c51109ca151a148c2910bf12cbe46f85e90bca13d427f85c11185069e4e3886d0fe223c4597889f034e21424bec303096a121216cc4af0a2a25f20d3c623122a1f2446f818115be062c3ae8813120e02340a484130b2612c459985bf0b82177c3b6824f049a230c0d382d9153a012e02581d4966706043ae808f0122062c48388df0bce138c27d85091186100c21984550e52163439b845b08f52cbe44387f111e2096459789150c2a2474140885102aa221c46f85010bce16fc2e088c315be204c135841314861b4c36c868712561cbc08383ab08b2011417c837d06d52cbe4288b29120e14cc3f882c1110e23c456f8813165e16f43154b318b2e23f2597c20d04b209ac0a382d70db21cbc369892b0d0e164c46f85e709f6142446184130626041422a838f01ce10cc201495f92be151a596c27905a92ca60c58850809f013c5944b2b8502290a594c7e710fa2ca44dd884696531884309861f112a23d4477825902aa0a0410682d50da225dc5918b27961e2c26474863b11d92b8617282e1054e28ba42ec85d11f1288625388d690bb0e441894559805600a406c42bf8da225dc2fd40bb85120a2c31c404f809e02ec15f4369870a18bc37c410d8b4a21742f485e5021a156427a84ff0b82120c172818d1126006a15fc5e90bca16fc2e08af70a022b7428488db003202a205dc04f01fe02ec15f853310ba04362d285e90bca16fc2e084830a1606341b4801702e202a41278a2102190afe42c885d057d02ee05d8857160628ae2d287a313aa28aa05dc0bb16122b82591c5bb050227a258fc24b049e04cc58bc08d019d2c2610685e5125e0a0412c85a509522c22570c5e90bca16fc2e0805b0a1220e202dc861003600643a6404f81fe02ec31086130c3e013c442889d123216ec1408ae111f627a43c586db00b52b8644e89190c762c34486890508ba164c2ca84ad050216ec12c87c311b222e402d86d10da61b544bb892b0e6e19d42fc85f7146211ec53a851b0a3e0d4c57c405b84b2290c5708add1021013e309862101fe02ec02d885710e6222c1068259162e21fc5538597164622040278883095e2c7a592c72f08a92c8e10684b1163d2c864958312963f055412c8b1d015609341278279031e0b5449981b4963b)) (q (ReplayFast.packedGroup 6 0x2a9c21c843d07b630445aa874897eb16945fa8c638c821f6a5fac9d510e6083406584c309762204441845d1456151c2868515111624bc3058279114e27cc3694a2b81961d644f9c73708f527563108bf513a91d063a0848a93ab1c0462c870109862204380862118aa318c25d888308ba21fc2cd887d110a12a40658a2b10ae066441d89d5080a27cc246874318bf24ac55049f393aa21ec2868515111618f44f9860909f614241f98ad294572204380862118aa317c25d888308ba06b443e887f0952032c515840515421c144988c5b09c631043b680a898c713243804c61855614b262fc3e7116531762bd8be898b7032c23d4c59899e2072620c87b0bd2178c21084271881315e0c18b7698ab18845814c5390fa31461f287da989f0e441d683bd189b24ac3864c4b93aa20ea624c147188f0eb44ad80d68197032c43e85931801311626184849887130c2d24c418b7e2b4a04ac095013221da61fc61f132130f604f8876987730742a34bf5907630e44ea84fb17e930e62f185e90b7e2fd258dc3bf1636035a61bc61f0b4930d60ce8a668197027c0654bf590f6107c5fa4c338b7a1632618c14901ad30be509894105a930b630985a49857184c3054c2989b2178a4afc95f17d1309e0c2883a984b184c2d34c2389ea178a499c933037130864a1848e97eb108c5694bf384da2fca529c87d103a22144408593041a10445fa84eb0fb61774072877d0272294a60fc4cf0b51307634a86d694bf164420e8a5f1769306e439826f0ffe30665e4883c982f07f40ff860a982715d41c88395091e18c4372830a86d70e1c1b541e783ee079a5f0cad1157e1d92568c0f904cd26765278be10ed1079e0bb81d2832f065c16a41af849a093c13c818f05aa12340cbc6930dad046608281070232011c32a865c82df2b444ce816f122e132c41a8259114218942d3416f82de12ec488416f969626745688413029212a447088c10f96164c22e84cf106a096445085a70c36247c28a8595035e0dfc1c18a7108aa10dc21e843918221d2c3a1874512561cdc5d4878506262ce42c1857b072a1bdc57c82770022065c0f3816e982312342458197182d29c62c984130e4e1ca44a1892b0e6e0eac1898b3715420e5453841af89521164393872d12861a5424681af0a95267660884a915a2267443784c31212164c2648917097624440a4841318320c4c381872b0e12191c06b80ab08b2037438289310dfe250c0d683a7020210b40688c131836165448f861b02ca279c0274c1b86fa00e422e8c1b05f20c741848a65091d306e22e847c983311742c988e111821f2c1c7857507260e541c888ff16aa1d2439e847d14e311742c982fd05f629c4185810d0dc929c6247848b032629c2609cad10b4d2d5650f872f01ae2a4c22a499d96aa05242098ad1182612a447087cb0b26133c41a84c90976245c488845d0b3a066460c831315420e3c2c188ff133a06642ce845d07a20f3c1848433091e2c943a44c198332167437f87091286191c0ce848f01ae051405a80b1182f25541854ad1899e20d426489170826052425488e111821f2c25d84c307b6244448488ff08ba164c568859b0dfe1c14381894312621cac23e8b3908f6116417d853507061154490848d0876065c4cc4c1583fe14b2609c2571823133c41a4ad18b262a845684c0f8d261aea606c03b01b9302e2be85f6981308c41198630954b08841c48aa4980f174c2d885b30ded1c3e3878768980b26342ee4c0389d6300641d818b11012ffe2c8861b111610445fec5af0952130c25d8881110613ac22e85d30eee1ce423d4bfb94022fe64bf854697ef19d43954bf582aa104410682590b220b5c36984c31292220427585dc97e709c45f8c83b0ffa06045bb4bef83022eda5f6c62517c92fae49887790ba92fa62cb84390be92f9e12b8bcc977f164420e8bbf17692f9610f82e497c71ddc3818bce97c31a5c35e4bdf879a2f761c78a6c934f269c2284bdb81920e844e94bd98b2210445ebcbbf0ba525b6106896c97ab095c12c885897a70e0c0a989a097a303a409d8104933715342a3838306fe266a5e0c2590b2210445e04bcf872229b25e6c28d045e2c644b48a4e9797186c2d24bc78b2210442e987770e061ce45e34bc983021a925e3c59108f615fc5364bc58e7212024a6c591082225325e1c22f051a284c4b48b0e978316d41368155041a26342eb4bbf8eee1c0c1d54bbd901e026c3914bbb82aa104422c83a906920e124efc2e105ca08744ef4bb98222047c22a4bb781361d9a5dac5b504de25625d9c1e50ddd2e261038b88976314942e28608975f1bc42308632975b08ec0dc41eb8d162de40f589989757081414482ce97531cdc4958a3185fa28c23a7c22f14250856359821489e713cc198874e8a3b14742fb41518416054416b4ba7855209325d2c18b1747060c5d0c6f501361fe25cfc36d06e211425cec2ed05d20ea25cdcb6105fd2e6606e83ab00760bfa5cbc36d06e615125cac46108f52e4e2ac8a15133122c64218799107e26623ddc8d111621eec4cc4b9182e2092a5c7c50f09152e3612088bb04852e2e185848e9713144c2a3410d96720434276868a970f0aa41254b8591c6006c00c8764958f14345634b8382aa0b423c0c8cb0f01051601e814501b92e06280850916ff236c00d80190039) (ReplayFast.packedGroup 6 0x15f42e94761812a2224396c411083221f42fec0a70ff9113e21c843b05350fae106845d18b61cd439c870b0a9a166c06587a110ea21e436a877717e617742ea844b07d6113c2bd83bf1336047416944e584720254444859b09862204275845d099e20741f384a90f4221e44398c5b0e6a1ce44bb875b09ca1526445853b8c36169a272c5150b5e0a5a236c095111212a4065815d10fe166c26183e71102169c22e84eb0c36222c55385150b5e17d44f9878282bb0f7c04a8889019621ec2d3861b0266222c18c80e502ba2ff420c87fc875f0f441e68135011a03321abc53d15de16dc2fb43518daa1cac3ad878505aa17ec4f4814302ae146428885b9133228a4577835708a1068635e86b90d2e1e1463241879312115a099c3d3151604dc55c40958266061c4ea8873099e0252099c5a90ec2184c44581331106165430f88850a2a061c4ea887301960f9c1ed83e10fb621fc553887d02aa096412a8391103a215c0f981a116ee1ff418bc4130626260c22a41f38496093c13c80ab12ce17ea0cbc3db062104ce0c387610c26187c4ea8873097616a41f387db04b209540cb881d10ae0c5c0d181bf0496093c0f981330579065e43d825904aa20742368856812b207412c80950fb5061e3b086131116187c44289d510e6065c0c3854906a21394145843d02860ebc22b85430e5a1b4416a43af8e4e1ccc4bb86db0bf614ec16a43518ec2065c3098a730ec2187c442837f032e27544398351075e115c43e815518a10d460cb835107c221f21a8c7291256065c06583db10fe0e441a845498ec2065c4ea88730c3e184c4458885086e152452d87270bfa0f6c43f4a5b88ae11440aa840718a517f61cb8597086e16e43858977077e27a40558279050e093442b4549886e1cb439383e707c21f6c43e815516dd13960c3819713aa21cc3b0861f0c26222c44283e707b60f843ed887f154e21f40aa859709ca14542a485b717d21e2c3c486db0d2e1cbc4ff876908ae02ac42b8543165a09322a4c59702aa1e8443a88790a9227fc3b480ab10ae17f422b872712ee28165a18a048bfb1e8443a88790e5a2bbc36882c889cb0f8443e83db10fe0e441f387db02aa1e8443a887909ca1bc436e82eb0bfa152638a870b0db61c9c1648aef08ad13962cb85b70a222fa4087878b0f120bac36d872f0dba0b2422b83830c710b6616a8c1d0a91061e3b081970b422754439861f0c26222c44282d9030e05541f387da88c7260c1d441878f4221d443c818707060dfc1f383db07c21f6c43f887d07221cb4368872705921154203846312aa258c3c284e505162cec16a44e58b2e13944cc82eb0b6e1444087495587b621fc2cb83e110fa0f9c3ed87a110f217f44ff82eb01662552231c5970f4221d443c851514b61e243c386970d261da44ff8857015602cc4cc846314ca123252dc515140a2fa414585b713311cb61ed887f0b2e0f8443e83e70fb60dfc1c187a110ea21e438589770bfa27fc05984e505d614545028be9051211362db844c89cb1bac36e8665017614642fd418788ae1c9c399893f0e1625dc35381870a1a1454441872d031e139440e8a2b841a06d2396c4a5061217f61ed83e110fe21f42cb854b87220ef2272c18f0346215c2cc828713f609020c3c4570e661cb434a86470e4e25dc4a185fb0a9609e41438203041a215c40e883b030e00e41f387db01b61316055824c830f06fc0c781a3030e220c2fe888085b31d840cb861314e50b26144820905a9065e4ea88730ec2187c309888b110a1e8443a88790b5212a40cb84c30976133c4408883103a117428a8595041a0b2421c843705b20e0c5fa854b061628ac36e84e516ad0b6610685950a2a1174144828b0176304436e894306161d5c5fa8b3315dd0b264ea88730ec2187c44286130b52133c40e820d111612ec44185950a2a130c440845d032e0a241458279098a215c25487a110ea21e41648a5b15de16dc27282d894b716542dc85f50f0e1a4c246818f04950b264ea88730ec2187c4428a5b041a184c445828905161e8443a88790a960b243ac85f50e6e16dc2dc8c6f18b5296e1c18a5a97e3031443f4a5b82ae084452d845685931e243c3872f0d2a115c164854a832f16a462c85a9032e130c440419793aa21cc3b0861f110a184c2d4888b17e2065c28a8c718976220a226c5b91331065e44585fb087a10e410684a90f4221e425d88830b2a11740cb854b0eae1d8c4a186db1822055c16a4197841a0e0c226819718212fc6106878b0db60b540a78bf0898b16a425d84c498df13b44cc44c58ec2184c44589d510e60a1c2cc861f0b5212a444288830a2a1314267881d033212343a587450d7e1e14509857d04ed1316143857908ba09dc440878b0f0e131435f869302d22072577c38315dd31b605a8c6b949e160c1df47618ec21b0c4424c698afe11fa0fac5670aba07d42984c6789922bc2632c3bf0af627a2631c5830aea2e32620c4c913b11d863b0881d1873133c2d24bf58e82152a538c98905a91a8e1f086a292bb256c51a476192ba318c5fa84e313aa21cc0aa825914e21d8439785e90bc610142c485bd08aa2a9c1ed8b5494e32754439825902aa2fd4271820d0f4221d443c8c390bd2178c620887d080a162431e85bd0ffa169426184bb1102220c28a859514e211742a584550706)))) (q (q (ReplayFast.packedGroup 6 0x21fc1ed876311162a345458a56951b027442b8599012a22242d7854904ae1adc3c185f7151a143421983cd07a6162c055849f048e06644414a57925621f404e88570ec6222c2cc8095111216bc2a48a57086617e43c48bcf8e5e2dc60aa843a94af04fc43f887d012a22241ed8bde8ec7027409f887f130615241ed85a310ae095c04a8889019618644428155041a0b5436986d912561cbc3b1887d0822268421d837d08660c6c1e682f9071e0ea23b1c09d0a920344545443b8822115209fc549013a215c12b80951112032c3d0887916e2222c09f86b70d7a24fc49586970e5e1b445ad88a7041a081444286190a7221f41c88769177610ec52b413f96e2222c04e88570a9202d42cf898304ae025444487a110ea21e45278247031e06640ca888309461294234850d0a52220444284eb096208342a387630db61a9c5ad82d516c204fc5d6cc090cb92dc604e88570a92095c5a2c095111216bc2f5809d10ae152405a859f07722a9c4f4878b0f121afc34b8c6a959f05544f480db0c8e1e2a4d2c5f9134a1152545c39b07b20eba4c1c98318e128a612b86470d4e2eb406d498393060faa4d3cc09048926260aa82d69307083404e88570a92095c04a88890196130c44084eb141925e625d8a36928f18642d145498fb61524440881d898628da2a4c5490fb6025444484eb103915263ed8549103b22142648a368a931f6c51b84c30976220444180cb013a215c4a3881d0a9221cc129820d141915263ed83e70a92025444480cb12f2132444287618ec22ff24bcca370fb5251e51c87da926b18642d249318c3224d2396c4bd0b5112ce25985a88e0b082c0ab82d68bff186c4a3409d813a1694264809d0b4a12a42d380951112032c4428a8b07c2130c25d83db10fa2204441887f0822117455087051262316a29cc3e113c910d6093824c852f22bc06e415d8af2174a057c41107550276057809d052e0ee40ae87db012a222420a8acf110a13bc1bf85390ef61cbc2288459154e055421a4539812a222406585d30bba16bc5f9888b086b186c43940af852e05743ed80951112032c20485b3086a02bc4398bf302aa2612057c095111210245678885052e0e5c21a85b30c36222c2cb80af0a722fa43c1892b14da2f8a29cc88b012a222406585150a6a220c2e984bb13061dc2057c88b08a2269c39385151312220a04eca29013a20740d18883015e21f4227c4cf16590eee27385b10ba902be14b859b077205743ed809511120e442088a6d159e1bfc3848703110a25dc36d872b17a602bc439861b11162a9c2d785150be902be56788850e5a0a5c0ae87db0472025444487a110f22fcc0aa82d105ae1154104844e813b28a40c7872d052e05743ed809511121e8443c89791116186430d888510e608345f9815505ae1b4436986d5128624ac33a8a4b16ea037406b803b015602cc057809d0776220c25d81b509622204234824d0b5217fc1f0858d17ba21f21ddc59b095e29bc246409d841a0b5c36c872f0daa292c369892b012a222406587a110ea21e45b8816b0a720eec536887d013a301429a8458813b106404e87fc8a73115c29c81b492f30a5c04a8889019621d443c859708722d144398625110a2f3c28a85110de21b744bc887d08220bac6274979968a21cc3128885052e10e42cb8978979f189444282970872165c04a88890b5e17d43c1892b179e2f8e43e897992f22cb25bbc5190a2226625abc391082229da5a2c095111217ac1608629159e104443e8b3b89922cb61f085a8959f0a5c1dc815d0fb6025444480cb0c4a1864439888b154e2fcc0aa85af130b26142eb4a29852e05741dc87a3162525e604a88890b5e12a426184bb110225e4441472d852e0ee40ae87a30e5a2c4a04ec09d10ed1cb604a8889145221cc30d888b0b5e0a5c312888501962a2c567872d0ba52b3e44585af0ee22f8c4bb887d17d2145444181a518792ae60a48952951702546018888945305743ed82590ee7309c40e4297852e221443f83db13a90a5e14b8a2910f90a5e43f877310e6186c44583d90b5212a404a88890b5e08e43d08879161a296c25d8881103a220c275845d0a2a165462d87350e7225dc3ad8296945321fc3b98873012a28a44444a5b87b6307a529c095111221fc514cbff16151dce585809511122fcc0ae87db0952055425d8883099e207412c820d05ae1b4c2618737110213ac514415d87ce16a40ae83eb899222120aec5a907d61dcc0ae8873018a0254299862914b613942618319099e025444485331686294a272c0c509ca0f4a0aec0c502b91dce062809511122fcc439815d8c4a057444243eb8b520fac638446d8ba61dcc22843eb90fe16a404a888913aa22141f58bf308d90fae44285a90952025444480cb151616bc445861b10e6130c2678881103a13ac1f5875912921cb42ee4a8b910a16a425480951112032c23684c3099e220440e84eb0baa25fc1f54a73896e16a2496c4ab0b2a14544964a6589562b3a52dc0c507360f3c272c605049911b643984bb110611b42728bf09453117462d49f382aa083412c82d693ab13242d4497988ba13ac28a8c5b12f217d24c4c4bb13070254444888b0b5e25dc38585a907b60f8443f8aa710fa0e444f48597168a0efa4b3c39109d6166c20880cb04ae066405a8a6d0dfe1c0c49f8777048a) (q (ReplayFast.packedGroup 6 0x10644d247a3968626923d0c59117691d862e985950ec11dce1bd83790c111d8e20989b68ec314543b889430e491cee21c85150e4a1d243a286970f0a31741df472588ba12ac24646c786660dd41bb8307063504b609680ce8d7b1bc40e186388caf069412745fd883a2a822edc419130912f62d78a80879712f42d481a3049e00cc2ed85fd0796128c2c3846f16c917f60d1824f006612f451b89968bb7068c49d45a3900e2b122a4c8df09fe13d4461453f8b8617345c244f394d2174a205c40b086e115222fc45f175d118e30a89d6882b109c27f85e687db057c0ac806a87d70fcc55b8c610c110e5e04a8886847b284c0cc8581091908ee2bc85da832f186c61c4095812a1dca09fc73b140103664a4892b08222b22065c92b12922b2204ec77f170502560cb88830976027442b854904760ee409f8873012a22242d48bcb154e032c1f0815310fa104438740cb813a215c2a48257027e21cc11d8bcb11162d1414a82930f4221e431c86dd047a16a42cf80d9012a222406583e110fa10441f6423d813a215c2a48257027e21cc0cb85a504762f2c4458b45052a0a4c312888507722a9c2d480b50b3e025444487a110ea21e435e823d0d2e00f44aa4315832a064432b423d8b5e1af435c8a1f0d2e1cbc3c280db077e2fa40a983970a222ddc577841508a1033609a80cc847721fc0cb863b1105036604e81971106036443f854901a208ec43e830f151508ee09f8873032e220c06c887f15e61894529888481b3027442b8549016a0ee42c1857704ae1e8443a8879047621f411e888b154e0efc5a287150c8e036401d803d18122de211ec13f10e6065c441861b0d4508ee2a4809d10ae02d41dc813f10e6160c2bb8197110602544448411047a1bfc38583bf154e12ec5e54197827e21cc2a4809d10ae095c04a88890b3a06640cb83e107b621f443f8391082202d411d824704f208f437f870b12860efc2198aa70c362f2c30784a90a1a255a11ec0cb075908ee09f8873012a222404e88570a9216740cb83e110fa0f6c43f80b50722032c35b86bd12561a5c18983bf0ffa2a9c62b8bcb110213244b38884832f04fc439853b111616a41f580951112032c3b0413f930604fc596887c827f152404e898310ae04fc1438155050a0a0c12b80951112032c3d0887908220c5433281970aea167c2ce823d10fe220c1ed830f0a7e036c01c832306420df417c84631341065e3d08879013a215c09f828505060c5433286eb10ea0254444854913060a1c44581550cba13cc0cb841101960fb443f823b07b6251c44243ed84ae02d4122819905d60f046268aa084771e8443c809d10ae04fc1428283062a19943758875012a22242a48983050e222c0aa841104ae032c43f830b07b6168c29f83ed007200ec51a8ac3117e02ac11d8943078a220c2578b6c8a7f1c94339867512561cac5b884e7966e110a1f6c549013a215c12b80dc878b0c3c30043158a9202744c18857027e0a1c445815504ae0254444820b007a0c544428bd30e66191c51480db095e02ac05a888310fe0f6c187860115e50c562a4803d012a222404e898310ae04fc143888b0822055412b80cb0c32168c1ed887f016a036c62f8672832f152404e898310ae04fc143888b02aa0a141418257012a222406587a110ea21e435e8a1f0e5e065c01e8bd301b6221405a861915e221fa0cbc15508221af4397845916e21aec31f86b7129224ac32e86650d8e1bf40cb820d06fe301c27584e70a7e1a2c5cd83ed0751065e0aa84110d7a1cbc22c86b7129224ac5dd83850af60d342e9413f8a92027442b8257012a222406587a110ea21e409f8309078a21f43b18197111616bc2cc8b4502aa104443f89a5061e10f4441831516b60b54102865d0cca1bf427985fd0d6e1af44a4872f0ba611641a6838489e7095c2c18c09007629045364315813a215c0cc8095111216bc2cc89a5086e032c43a88790da21b4c36c893f128625dc4a4872f0bfa17dc2e984590b02146c1a6848f095a13ca0cbc763110a0f1443e87a3027e0c244c18549013a215c30c85a307b6065c18a887f1546167c05a820314ae0f023b1c3c510fa04fc1848549013a215c10688a70ec61b441ed870b10fe0e441d945fd8a92027442b82570bf91d8e106876293eb095c63147638a92229c369892b078a21f404a888917ba0f1443e8549013a215c12b80951112032c0aa8411114e1b4c36c892b16aa2a8443f43c59306152404e885704ae025444480cb07c2168c1e2888b0c3222140aa820d05aa1b44369893f1292029c3fe841904e2175c4fa85710bfb284c5738882878b17ac1e28aa7013a215c2cc809511122a342a4813f07c2095c187839b11060f3c0cc80ab048e24fc3688b8304e217f21e2c09d10ae166404a88890b5e04fc184854904ae17e43c587890d7e1a5c1e2887f061e1d8c44143c5816a293c2c183c4951b10cc04e8549027e0f844c185a310ae095c3b18883061e21fc5468b4511152a3604e88570a9202d42cf813f06121864442820d0786295e45386db0e291d8e04e813f130615241f085a30612215c12b859d03321d8c4458619110a055410684af185e229c2c08c210da11d8e04e8857033216742a4813f0612095c04a88890b5e17e43c587870d7e1a4c5098581091e12b4600413f93061524068809d027e) (ReplayFast.packedGroup 6 0x1d925a0c6b504851e6e3cd88528f6b09e413d860d0b920e5a3b1c9fb142513de28184f717090d5e1b6835683d716640f542ed85da2f12228c5930f690fae2cf8762877b171c1f5422d8b9217142e38ad283db00d401b84a480f310442c885af0bae1dc44bb8be90e160e442cb8439077a1ddc38183a90ef61cbc4f481ed13fe04741b9802b08aa114403c86390dba0bac1a486450df214541c24227844e0174116435188720d4250aca15168107ae58081ea93372da44cd4bc58afe304a5c6c25717192eb62c88c488e77166c39d4b778b262f12086c593021900a60148bac89e7164427943eb86860faa577c37316ed0c561b68aee805b00b418a49f585da27d2630c59f18d908f62ce823c985f094c61749fd84aa27f2087c597021d1b8636786e095f30dc457c476f937e1dba4c1c58f130529562c88a548ec3163c3b040d98b2203624efc61b13bd306e0d6804e82db09540b648038f2a200a4e0ca0713812a0e1378a8297e70ae421a415184b205425bac25916e9022e119808a904709c44114bb781a214da4becbf318350fc62dc83f088d311a44be4b5384da2d4a57bcb8115ed2e3e0538bb6939702844e54b8189f62e0257dc62315f52b964228ae495a721ec56948c391be230a29fc5cb0a7d0c4601b8310872b0e4c1ca8011171d317e0bb81aa971f1bac37b830b171d28ae2578a2a975b00f401d8bac98bb293c62dc6bf0b09312620e8c4898b3187c4dc4c57839e09a2629c4fb0bc530c605a8c3098a3286c06b4c4f91ce006c00c8716988f0e4405a8c46989b1b5416a4a538136294a4b6c25912d930f6478839b11f930a609b83fb0891267621c899c984f0a741254997940e265a601c4270bd12fc61d080c907a917d62d785f497d71724158860a97bf0b9416f82ab07d929861c8841d14c12f76431825511291d062de860d0c1208043a04b5b874a16323a0cc290a5915163a08544958b182c3048137088d2a5e0be82f494ab24ac4a48a96940f00cc01a824e93af09bc3ff498389d62fac4ab45dd811a09322ecc5dd0ad617624bfca070ba5257e0d1824e90e70be4096c37d00720c7a049c09302591ed627584110a8e1e8e4bf85d28e0f12ac28a895e8a3f1654144851f0bed0c5e0a783168dcf0e445f886a58822164421c85af0eee1cac3c285d308a214d45f445378a6e1c1c4c186a5089e1c1c4398a5b0f6a225c44a87a302fa0524373487587222f723dac4cf0d4a1c042d485a5089e21cc52d8189030a1ed41e580a900260234562824d13ae09e443a8411180623e23dac7b514aa309c069c59701a51a9635287071307260c526c4cf17962932529c17d0e2d1a9652d86a514a621942cb80d317bd294e5ad8a52900f20240a4880696b71a9452d859901a62d6a613c09b02fa1cc2069c43901a51a963838a5b099e113c2d286a514811d8e1c8876298430a3458c47078e0e294a5fdc58f09d62fea09fc58f027d30765488610982306144234c0797de211a383ca5b0e0e2d6a601c189154e23da5adc18510911c1e5ad84cf0b4a184c58988730e0e13ac0c2818910951c1e1c88c0104e21c1a600c18517ff05f45d04bf58eee2fc63818a6c8e0f164420e870707592f7620e8a7696b72934439815516b61e8e0be81890f462d140f983cb17792d1638c809b10191e8e21c8597074e040420980a9168a02342b587a296b7165c21c8bf102aa09544378b5b08262d1422a856b0e662694346827905860a04082809501ce2ed62e1826696b71fec04d817d0e9921ce26788730b492a2e20285e490e72ed45ad88791546165c21c8bf50c4a1f74069844f10e5034e1c88bdd01a62a2c5364b5b96b62fd60c2884e96b72d6c4988a4c96b72fd45ad87ef0c3e1fca5adc4cf0b522fd40aa8bb508720f845648bff0c3e05f40c4801d16b624125ffcbff0b2606244844a558f9a026c52a876497ff055421c8b45082620545fec17d16912fd65da843914a614dc5f8c15517b92f8e20c87d297bf113c4314bdd8b2210445a24a778b2229da3dac7b5013629545db4bbb94b621925dac185175f296c4244b9b922e184c48c4b5b8b262d142098b57813620425a2c45518be1ca2589c18510a52b9e2b0831f06c60c1a564c8f30c3e23ba0f9c39103e52816429861310a907ce2cd8439140a14540c781f2958b186c3108b13123e242447f8911031e2812561c411154f163c27589570e7a1ce44a8877709e504fe275813f12ad281628a85970e4a1cec3a280ab0f0a2812551caa30c4a188448b4aa3913a187c450487990f2228c30c889c951b2434312889a951731344ff4a57912e189447d4a53830a28a62678a289483225431088f2945316a44ebc3e1108d26de3a386250039259e1db809f05e11a961d389670c421a9444b49679142186c4b346a58722188450188590872165c35287630ffd268626f81f903a5260e0c2883c8d4b05f43524967923e23fc479886f072210e43b4870d02fa062449587651212164c189809b1029255e2c784eb127525562cc8b790cba251e21e85f892771174255847a8a6f06143eb446d8b5e10e449d8be90a7a14dc236493b8f061e244a4872f0ba6150422848bf8b222d5a3b0c4eb0b5e1d82443c59514c9220652d87e890f3186c312891890eb16442d7841113d2317c3c14873912a189447748078b2e23cc40484390ffb))) (q (q (ReplayFast.packedGroup 6 0x238e497899491bf179427d84210f01236e29985e30bca153c27a8af707e6182246bc42109f608da375c6eb0c362a22469c9130b362402467c8f50c2623ca465c9110b3a21ba43dc87b1195061e0aa818705a121ee2ce887a919721a42cf88f8912721ac2cf88fa90f7166c43240cd819a0f3243ac5710ad22a0202fc05f1911218602f8bde8267017c09943ed80be0fb2422c05f13bd209e02f8ae08033017c00c47e580be28ba00dc05f00351ec602f8a9c8ee7017c4e1475b80be2a6215ac05f05691c9602f89c08543017c150406b80be01aa375c8590b3a226a366c7fb0b3a203a363c42109f6313a352c86f0b3e23fa331c05f155200641a28b648ac7107c21188c28ac3309c1cb455d86ea29b22adc4eb0c42244229fc2db049913de2df85c1118513be258847a898316fc62944258a1a30ea1c0c61f10210dee4788813084a246a1a5c4550696115a1bcc3db0ea50dde33580be867b246c42889150b8614042f341a18872068219dcb17049908ae0df818504550cce31085e2861b008432542cf82ae084416b414d87060532008c0110dd50b2e3148a8480bf017c569423f89de176202fc05f11bd08b61c0854c844b0834167421b805a0912034c27112d9019e0cc8a6480bf2114034889300be0ddc19d833d06f20ccc10d88e30c26239c033830d0316027c5f8809b11a6232c46785a30b26038e1c88439062d019e02f821b11c6184c47380e300d2224c106886104a60a1c2cc806711ae12bc0cc85150316234c39287450f0a1d6a033c1ad00cd086e0c580691126086c430825301c6083446982cb0b1e038c275833b067a0ccc50088e714120b3c36989490bb2106420885a3014e232a10dc37706760cf41bc83330d9a0b2c186809f17e2026c46588cf10ea168a034c84500be186c473862111c616bc071818b061a234c04f84b109d626fa033c4bb0459017e02f889300ce218410d828701c608341128b03119e10e408584c080cf2c0c32085a5035a01a40338b17049e08a625d86e88217229c368893f0e16318202fc6410fca13dc430822501c60de41bd85a707c20f6c46588cf016a017c473860f155e1dcc5e5827910f616b42de855b098608bc471823f11a610442c884eb12fd017e0d680e30a660cec034805f067a0ccc21c8be707d61da41cb85a312c6026c352830d11c614fc11485e502160b9227bc4f711ce169c2d280e307b60f8425d88cf1196235c0f984c311a50896112886104ae130632087e486eb27e42e9422586ee0de411288cf17e20c3442242258b4e089447384f7112609641f387e4844b169c2d280e307c2130c25d822511950aee2308662835305dc0d4422591a607cc46b421b8576239a071c8db11be0dec1ba80e30436224c3128563043e211210dc8df01c6236c1ba837b0436132c510421b91be236c1bd837501c6086c471861f0981086e46f88db044a21842ae861911ce0a1c2d7821b11be236c42282cb09922cb451b88cb129a1f922aec8df11b60dec1ba80e3098313242ae42bb80d2019c1bc837b0c1e1dcc2e482ba844b237c36684c111a6163c16080e311b601a402f837506f6132459686c70ac228dc49a88cb07b608943f288e70822233c165815508722612165c33b067a0ccc13887b10b45086e46d88df0992237c46d837b06ea038c2ae861911ce187c47185610596086c41342cb8b5e09643f285a9130e0f7c46588cf082201e42cb843905960b0c4d244c180be038c46d837506f6237c260856100d215743128a9f0316089254fc8db11be0dec1ba80e3098228862b0821b84362112504c37906660dec504484195d2129a3d8c09b06191db60cc82468ab7161c1bb837b031e066451044fd845e2102186c1810619038e07188de89ef0de41bd8c8a81c7236c07188d309fa2112071c0e3108908b61bb806906f6127c54f846f0351038e23a8ad3035a236c3d883770676017c1ba837b170213dc11688d7096e127c23785a50ab616a417b80e3013e2b9a116c4e3095a08b42d781ad099228dc3b689bf978e232a3b6c05f07c2010c4df422d8b1e1db411688d68edb239c30c87730b0e0ddc1bd84b7093d08b647383330c321dcc11685c906f20dec3078279035a01a40338487095a11743b68861057606642ce822f17da14ec23d80e10e6a1f9449f825704811db60c0876d06192b4e413818510891b3619d833d06f20ccc1bd85b50b5e2b4c36688e699170aa43074a0984f209ec1168610940328244a58a0081c7038c0214aaf86f20dec5574c89884e108400d4c87823a035a642c5910b1e23aa4dec9bd127531e6258858f05fa31e2123c2470aee08fa641c6db114d2cfe2c0857304812cd64a18977125a2cfc1848abc95af0f6c56b475b8daa1d6c59a82d49903241c48a84eb123531fe2d789e898f731ec63e8903095e241263ec4ad0962243263dc82d106212ac4174c7989d6120263bc6130b7a1d562f183650bc9148e1b980570eaa06d4106852290830a3442047ab85461eaa4dec515137931d6434863b10c931ce2b2835f0abd31c60a9803d01b531be495894909e531b604d81810e9903ee2e680fb04cd1d4626d875098d7178c20a842109ea016a061c3a10185319623b81ba8cdb198433680be98c7242c1438866989318a42d349e591de2b244f24c13887226922e7cb6506820cfc2e74bc582e2) (ReplayFast.packedGroup 6 0x834097809504d60c8c2dd885b0f3a0b4c36886d912ee1cbc2fb828f0a220c5422c412f8b8632940ba81730b1a0994134839f01fb04bc07e497580820f8c4ba886f0b5e1644654497592ea09e419185c304ca02640b9874c92eb25d4218886892eb25d4377886a92eb1e7c0a7820d0a2a17ec3c586db05a609ac04a88390302329215fc20d0a2a0afc16a45ed8bda25d42be8a1294f70284538c7f90132060438d49758a2a12bc13b85ed12ea08f23b1c5bb09fa25a42fc46ef8c3e169a2f6c6b90f0a1aec3498199095e17b413b46b3920a31644254169850e14542fd878b0f0e1afc34981688cd3187c63585e4817b02f444f436188b201c4081435783322b3205ec0bd10650bae0f081e50483302c120414b80f6015c1ab86b3042502f6334814f00820bac3b18287117a23c4594890703e602f421c89450dde29c205ecb2903e6241c334804105d60f8c3b180d111fa23c414387c7117a052c36886d9127e1cbc4bd8433087a02f43a9890e829723f44788413050e053c4d5891b0f8e22f446e810116e6052c16a839710a208342e18915193a1bbc219843d194229ec487830f09720f341b0839f085529ee36e8199095a117405e86bb0d262e2a377c20d040a104c143814f12f6269439387290af616dc2dc8977098e24ac2fd83a905f61bba4a2c43912f519a60508812817b117425681990772284c3b68233015602f41e9866906123024247894509991d4e4bb893f061e1d4c420c0ab048e090c0c7857d13f617dc219850d108104f63a989d3026204f242bc07708b10f8e1f188569283250427e414b8416052c16a485790ae32da4e6c83d013227260c0874690af0f9c42b49ab8b22253e138894e9353053c5b982d5012a08342e1884718b223ba4a7c94f1555215e0508763050e23c44098413029e0f7447e8439072226942b583168ec7010443642eb913e094c436401180220baa251cafd0945120e24185e2899b0bf423e44c7927e25dc3b14323850e0a0442b41f3996623c2041c1830eb9010652c89ab1352307c44f89a9008226ac0528083014a2eaa041c9ab1352026450383230622020c26388fd121e241c47881f31229131e04184cd06b50c8e0628cbb139a0bca0bfc16701c903062f285e30ea2277a041c041098e05fc19189c901820394041872493532dbc4d585a90b4e29ec5b789ab0b4e16a42e880a1014a11bc4d48aa3112a12ec2618ca7113622640f9889693532dbc4d585a70c3e02842e885a908de02542dd82810976130c65389a9087227a43c587890db61cbc657814f04d60b4c4bd8829041a2b22657c809101e32f440849a9935220aa653c5a9018a32ec12682bd86320af40724a9d84d62e924d4c28111f223ec40580ff041a053c13589a888df11bc65385c3153a005c0ba8173195d32fe4a88788997b07cc4064cbb818a04ca65cc5c30302281c5b24c7f818a04cc32b809905e52eae0d288fd087223c40508813029e104c1c884550e4e1c2c4bb83bf164602ac1cb824d08de09e463f891a834b03140d2446f994e170c00b846f02e62eac657c58d04d230a620083a497570314099865705e504f6614826681772eac09e82d101760b5a5b7ccaf19352a760628a3293ff10dc5b749ab87ce24741f389aa857b04a454e82bc9357227c4ff89ab135e164c0c4890693570f8c4d58439014205f404c871b0ece0e4418b451b8bee147c28d8af88bdb15e42f6848c93ff0f9c48e89ff196f0f9c44f49ff87ce27fa658c3df0132037c658873093ff27fc65ac0a511e132c60b8824e93ff27fc0508813196210e41c88c9b062e060c659c593120d32c647e80c5049e09340fe81ab195f06044284cad81be093c0b88ca6950313d45404c5f84ca092c0fb8c5e82ef09440bb82649957094413281f7035532a60a782710bb5329e5038ca58b8602645b240bb841602ea09ec13d029618e2651c4390a95231e1b788c6878300ac01783c10f6d328631c80bb040a0b5264ecc9d0bc9327e4248b23107532762f385010c55050e0a1845493ff0f9c44f891d0142204c0a789ab135e10e420984550e4e1c2c4ff80ab034b093c0d28c9b81321d7264cc5c30bc51dfe5b9877f1645325e3688b72992b16a42d384b70c51324e0aa85710ad210444a685f1130932460be875c953f11bc54f4c8f91ea165c4744963802e258a646c8170b2e202a645c09b184d322604f8b649857225c12c882a984f1c5c2cb873096632cc448e4bf98846263600d898c97db17142e3801a97cf171c222861097bf17245684ae99232165c47d4ae7923e16544884ae1923e165c47f4ad393be204a557c0230231263600c875e91af13e45724875829e263443a45778032006c38c425f8fee235c40c40eb8b7a30aa074c5710aee097c12e80eb01de03a431986bc953f069425146af8d5e194a54ec05d02cd2a665fc85d495132a24543c5950b3221a2540c421189d299654385990b2e219251dc7f50b321f6250bca17093228ea517c7f50b2e1fa2510c8a30b2e225a363c5e50eaa178c40b86c710a9234e46985950b2e23e2504c7f50b2a1fb2500cac10eb927e6210842700b5277e21084271185270e47e859b121d270630a85e4937f10842f24403873e100a4cac01900361cc24c3c01900361c8a4bfc5e50eaa107c4614963834a265a2aec4110ab9239e019803707a1)) (q (ReplayFast.packedGroup 6 0x5f40c28b65011a023c048824f04d225cc26f81e684eb05541aa87270e661ca44bb86db0c8e24ac4a08b8301ba0eac28f8021134a27a42fb843304ea079432543558b8605545b189ff08aa1164219843913be2e0c13a8819104231640c58831105a11342a1859306a909d612d85d1040a083433086c904ea04040548017011a02441278b1112e62bb424d8bf111f5277e22c89ff0da21b4c36a8977125619d416449b5903625161068652925b055416a86d10da61b5436c8977125619d4397814308b224b403b80dc925b11644ff82c996d625041d5851f16ce0ba416446fb8ca60d84340c81918b220c2329c92d10710d866048b8c8367038c0d9827905020d8412c839710662ed40478c9086c306cc1408361080a0e5c63488508ca317942e18c4a86c3038c0aa87c703660a24145828104f223741cb88511566170c5da8c9d01ce0fe44ef842b10260d1c3aa862b0a6606144198651028a19cc33a86870e560d82328c6650c8a1bf4329838518d6191c3468c0d008e040a2b5c6650dfa0e120d9c0e30366134612c84918b6e20ca164c9b5093106ce1ea88130826038c46e815503662454248878b0f061e2436d864712561cbc16a82c901ba0eac0a18b73041a0c32248c1b3122a21441ea88130826038c3e388bd02aa124436986d50db224ac33a872f0a3e03744ff814308b211342fb807715dd12460aa82d5041a061441941b387aa204c20980e30f8e23740aa853303661e2c3c187890db6191c495872f05aa03741d5814308b22dcc0108b67070a194437c82050c8906ce29983d51026104c07187c7117a23740aa81b30da61b5436c892b0cea1cbc06e89ff0286116403b8b67093106ce299885107aa204c20980e30f8e23740aa82d516560e5c2e18c9d09221ccc394864712561cdc06e83ab00e6147c4d285f7087a079410981b309a20bec269c18b120d134621b85f70a661f1c45e851b1766062c26884d303e611ec483451f8ad629a2248c8131656055416a84130f8e23744ff897b128a050c22c8b73086623f437d8347069e2d9c21586ff0e120fd44a186470d1a035c08180ab011203d44f886810d06243c36e86610a3e0c2c0f281e10af2124237dc155082611645b9814313fe14cc3e388bd11ba1262365c8510983098426089de8b73026c64845b7830a214228ec143171617dc2dd85b70b7209d436586f689ff0d241a68a9689330e1437d86f90d1619142db851c87ab2b7c428435585aa0b241aa821113321e0c39b8b3886ab0b541088b3c86a30d5408c40e38082038c3f883510a6e1f521a8c04101c6094c3ec87f1035a0d442e881af02ca1f4c0548acd002e023404884330872093412787e903fa0f540d5849b093225cc2c685a50bc2306a0d7ccbb1395038e02081af0fde329c27f87d30c3e30fc3f5859301c6319c3f444ff8c3e326c56c842709fe17a20d7c04106a206bc20987d31396010465dc1810fad0d4613c82870fb20934125808d02e21d7a0d7cca7008206bc3ea83510fa62b3421c888086a305f44e541af994e01043c687df0fc6083465d87eb0b2612c41a887e909620834020863b0fda05a428a845d0fb21f5c0c089cb0ebe1f4c046814f035d0d461c883510e060eb265dc04103161f5a653c0410fe1009601d8024942b14142f3465188b2037403b8b67070a00fc32886fc936b17dc65385f88697285400580bf087226d41a582fe996f17943aa86b08703101420983810bc91ac6554842a84271ac41094cb385f60eaa226c40f06fe1162225caef089a131c104844b05b12cf616482d5089a10f459e4caf8bee329e21e8aee994b109c210898c9937187c20a85e50bc6108427a898c992f109c28485e698d71ccc22c4c698b8632725d5c5b9086e17e2020c04114b1253e04c87168083010405e894f07ca307a587c3df0b4e16a42658628952f1ce43818c690751274e0be80990e6101060208b0f0179010602089d301790f3652d880a80830104143894f017a05f404c82f301421c6c566843308721cc41ef83d3079a00cc54b4143887a050a5c5c2d508b207940a54b7382ae0b5403d8458961f05f457ec0990ecd274e0be80990e8d253e05e817d193525061b983710bf5010605e80410bdb061441c416984a60a1c2f6816881fb099407e8268925b31644354841829e09c416846ef829e10644a7469193a60c3c42043e390a609b441d4315846600b205ec0a5017a2732097c9c91079030e0978017194902f605e83e300820c5440d894114fa20a408082870dde20c457e8433087220ac06185a916e6025411785bb09762c34417882d161e164c22e87830f0e1a44349838f125a0c241e64b73825e00543894afd90520a1c566c413029e26942b5857b062d1136577844d0bed250618a80a10fed131e2fd85f90b722bba18ac0bd07c629ec18a8a7d098e1bbc4a084390b522b3425d88f8959b16a421980c309762b2642689a983021c8a4a0c4390866094c1438101033217b447d80c313520f4c01b812f012a25045b949a984a6040405580330eda04bc49f8c970129131e1298287159226a436884c7086223b2564c6ef15922b34218890c959b104c1298287029e08344c582d4959305a44bac84f10b7060404c801c862b29ec05e83e30082218c4ba8433086e10f421c8865018629f4209879f029e04042d3861f10d6) (ReplayFast.packedGroup 6 0x1e440c0809b0dc10ba641f818102d90b9e425818116890b666418708859325944fd418d82aa1c9c399893f12ee1b6c32388a7181a082c102818c852f1b5433a86d312561b444bb815502120b22147c00d00821fcc1478279050e1f64126824b035e01e43f480c9015205c44e541af84e206ba147c041001a1fcc2c886ef035f06bc3e940bb851e02ea148c6f314010a3e2688ca6817716dc05d42118d0e19ca05dc041001a08443f8883302aa1f1c144828b050e2bd448d859104e212f406c877711ba1b4c33987290e0602ec382896d181a28d4371866b04ea0d2a078c591082216bc32e867f04ea1c9c394892b12922aec2e980f109e213a41f8899884eb199437e84110b5e11641c2859109e213fc54742138b2210442d784eb0962174c228877b0be62f3a108c041001a1fc40aa8af5082626ac48d41e5812a00862e18bb5004209920f0cab506ce2ac40fd81d48367109c50a40e398a20b52006c0e3008206cc006825504b2071c0f0810101520234126824f04f207f45668439002e14dc0d5863b1855078612c8236838f2edc40d4021811e00820e2c6d90e5e05540a189de831b25045c683610afa2552006c1b3001a09e4143828100e6025209ec08f015101ce2e18265176a023c0108839157e1d32010ca07001f05cc5b2400d8366038c0208021082600340078073021207840c28a47109d04260aa8a75041603fe33a8c4c80e716ec209815504220b5436886d512ee19d458c80ff0bf210cc06b8a750156071441783791055003e20280950ca2170c30f85e700e610142e185e709c6104c0aa821107060b5416c86d10daa1b6428a86750e5e115c21984390426035c53a80ab038a20bc40d882b07b61d4a006c04101c606cc0108407081e104c202813d001a30042dd825b0ba2010402781650212026c00786d112ee2c640c6400f808205940f085bb04b605545c182d5001e07945e6818d0f16191c35f80dd036213f20c6c5f9086606340e385c1170217a40c0861f0039071e2f38c591702100c47d418d909e079c64f400f953a281c1a685c10b7e2bdc2f4818d0c3e2b72006c5bb02aa09d436886d30daa1b044bb892b0cea250414885f7051e2dac2888aef1726003400781c684eb055413a82d482db200404d82e6827b101404a86510b86187c2f38073080a02542e185e709c6104c0aa8213052e0b5436886d512ee19d45b580d7046e02ac4a08407081e104c0aa82e902da02c40b4844b116a22b41ed813c85d320e43fd879f0302026c5b24297882609d6106823798021a6a109cc01174a084c10682d50daa19d452580d70156093c0c78171036a12c45a242138fee206404d8cb880e7170c1c0884f03b2249c5c0402182aa00841048073061a2dca104c6d50db219d4397885701b9079613a865283c31fdc40c88310c3e316428085e90b8216fc2138236804b08441c18a4905a90086012809502aa0d54595802101e71e643c8818101361b3a010c025012a05541aa8b2b05aa2e0c2dd89a5087210f41b880f30e4e1ccc394893f12ee191c49585f701ba035c1d581e500420ba431c864f0cd6078410482130d52251413ac5c10b7e2bdc14b42098042083401f41e1815608e454e80bf049e021c55d81710b261c62079c025012a05541aa8b2b180203ca0e2c17d079a026c179873107b60f4a079c15508b2009404a835505aa16ec4d2843d06e217441e381c501e6206c10981e503c217dc4b484fc81e705541aa8b2b05aa16ec4d2843d086e0dc410286650cc21bf434182090b8216fc57b8297045e27f405680f304ea119c0aa85bb134a0d241948384841310f41b8815505aa08143308683165610dc4da822f13fa02b4079820908cf00ec06e8671127e1b044bb8b5e838b2cac0aa82d5170616ec4d2843706e20834226881b104214744fe878b0f0602b4323892b038a037401083aa878f05541aa8b2b05aa2e0c2dd89a5087210f421b837104722d645038a9d041a3284335834d0b8216fc57b83c7017e28d4338867312ee24ac1d58b6705d212621e3c087015206340c08add0e62079e30f8c66831b0634427805f03cd0d361a6801702e206040ba8997049e213c2c6861f078e169a1a6c18d16ca31645ab4349845e10f41b885bb0d521adc35c86990e6e1e14290851b068e0d241a685770b2612b424042098d02119c0aa82d5136a2cac21e843706e2081465086610cba1a0c079820888cf20fc62c88b884131b741178439087a0dc437d802d0c661adc35d86b90d321a4c3c2852108ca0c2c24784ad04ea1aca0e2c45905aa16ec4d2843d086e0dc4104820d089a14f42a086651006208428e86f708ce1e0c0e284d686ab16ec4d2843d0db21cbc4ef42978ff621ac4fc81e78c3e17a20e3c56f038d00960aa892d0286079c012807b00ea0a5a186cbf701b9079e2e18799030a31643ca820d0f85050e21e8143134a1ca40a5c92b0a3d009649685c303ce00940be81850dea023c0488bb504d226844b9402582aa26d401287270e661ca449f89770c8e24ac4a080dd0756147c1748354804b05545b189ff08b2009440c882118b220c4104814b0f161e0c323892b01ba0c341d54355804217dc0f286390cba193c1b0803e804b081410686650cba1bf41c2832916ce0d241a786ff0e12009449f86fa84eb30fc0c5884e83cf24b42e18a0704ea))))) (q (q (q (ReplayFast.packedGroup 6 0x794061834d90da166400043258b7220ca15ec599127e25dc6058a4e8187030c00085970b322eec40d41e583ca030c24841e5818617ac00085950b2e0af40f24323905e05f45de42bd8c760f3441741e590560f2c46941a784f20a040f2407384f20a1c03940c3857a030c12c820d035a17ac00085690ae616645448a6510da069c45386d30daa12ec25a83db061e1cdc5258867096211f425882f9064200e40dd41a7834e0af4000859904f201ce0398322857b08340d380c30a6617ac16082bd000215a42ba83250c56229c369892b06261b2c4094325857a17ac0d38533074e0b0413c8281072e170c31580c1196d0b664618c9710a1025e04b8c288597006c5b242bd8186069c2f580010b2a0af41cb8281059618ec2f580c3034e00042ca82bd072e0a0416585750ad209640688963191632345218b210da50b2e2ba8569041a229c369892b06260d2a15ec259041a06b415e863b0aea15a40688963184e322c0468c8d049a0c4c13c82d8857b170c62f827902aa2c5407141a7800216640d3886d0bd611ba0d3c0010b2a17ac0d38b31121e0af441981a38346291464842bd834e0004061857112360c9457a41a78a6600042cb85eb0582069c15e82cb0c7620aa15ec1a7000216542f588d314b620ba0d3c1a7018600042cb85eb0c7615c406888ff12c60c946458c8c834f030c00085950ae217ac1a68ae6818700042cc85eb01862a24532863b10d904ce41c8c6d0ff5030e15e8b6f00020af42f58a07034e165c2ca83a7018604ca0d3c2bd000216642cb85950bd6069c598890f10da03141278a2d034609e42668832834f00042f581a708df2a2431d8a64834f0af400085970b2a17ac16085cf057a00042cb85950a6617ac160820d08de17e40d3820d0b2e09e42f78a2d11fe23dc0d784b117f511be29982c10be50af600085eb0481030e050846f0186274a099c2c10142150c06283df145a16a415e81328a8723e425d854288df32b423745dd87ce1cb22e7c5dd0796173c41545dd91a62c3c41744cd841a14cc2ee81a7858217cc50381a7014213322fcc629131d17ce46983df1891177659881a5121d1336646880f051703141ef86570b520a2c26641a7834e09c410541a78ae2053c16986d3129209d40d345cf87be32522a1ca3711f909065048a2f0c761fc2088c111022a15f4121419592ee24fc28c8195048114f64bb893f0236045c4fd8242872b0e4c347415787220e52012c157004913fe2de84fe88bf166422f41698b2a05a21abc59d06ad0e562ba83948a4316643a9451d8b3e3172085c2550215146e25589bc82130964084420982a60822060c5c3018113fe30a88da89b70a4c56d445f851a1d8a177c2ef08bd135e1388874899b0f7c50b44bd85021dfa250c59309990d5e25683568937165c651425f86ca097a033c59500cd071e5ea81c6805f00bc46344998b7a2702199ca870dd507de2e18332835307dc0d443b18afe0ec2240c023008d119e0a380d688af09c457a444b9956024c13341af84e229ec0d744078a023262201c14701c50f360c2884c878f142c26d8269011e03f21c0c50515c9043e466839106de0dcc1b8810e86ab051c1aa827486f32d2440a43619206062c42643558cf2035a1a6c32506972ef40c0884c86932044194cadd109d0c96138896d061b252c13a42e98136265a173c30706390b164348253105d0a5e428828f83021d72145c09905e909d62c8827112b1082e42980990941081620685d6838b0234054419f992220ca05dc0bb031b06140be86f48177067c40c407787b61324192400d95aa204a000c5eb05820e9c0068001017601da0a1c09b0302173a05dc5eb05820e9c00680010176104c5a740bb8bd60b041d3800d0176000402087f3038a0a2c0aa88e111821f2c13a87270e661ca40c689770db6191c49582d50416081442981810eca050c51a851f010e27a407842758bd60b041d3800d0176000402087f302aa09d2145c279050e21bc126824b01562d4440a8413146a2fdc0aa85eb058209d622a8439042623fa0e2c7f304b201de5898834800317ac16083a7017600340208001035e01e410987e8800300042f582c1074e02ec006804104b2034c03b40f1805619b205fc271046d01de29b8213105500062f582c1074e0a3c2f582c1074e02ec000828b050e09e4208800d02aa02fc5b88459087203c403d8077038a0a2413a41c5858209d40c58181038a03743398677125631bc31f8c65075503c65b88439050e09e40788289175e2062144c1851056206c0c0824d01921c4a078cb71087217ac16080f104eb2124109c3db14f903c62f5818b030207140aa8b6305160a24078820d058a09d406c86730ab103c62f5818b0302071410980f0838b09e463185dd0e3103c60c0818b02aa2d8c145828904f203c4126808d0d9e09d438c40bf882216bc2c887270e661ca44bb8647125625245808b9d15762aac2e98271174a2cdc5508a3507560b9c05f835309d219ba078c28710720a1c42f879d02aa0a2c14485eb04ea062c6314007811e099a000c5eb05820e9c14785910dde10442d78155129a26941368371087a2e9417382e918021a6c0848001038a1ccc4538647040a08342ac80f0800310440aa84590b221bbc2d789a5086e10f41b88109052e229c102820d04ea000400380090f32) (q (ReplayFast.packedGroup 6 0x164413c80d101e6107403a825504b2078c11482050eed08a620e859104ea16b413380e7020a1a24102c70315420a220f1c851023314dc40c407584f203cc08c86d300ea078c16b407580ea03ca08cc41d0d0e2524082827501ce16b41334075883a01d416b86d31256252428f827480eb079c015841d02321df43bb86470d1a1c0c06e8107075601d400f83508233079c015841d04ea176428f87090c8e1a3406e810700ea007c1ac811883cf0d542bd8bac81e709e400080f304b2068660081a081e703cc0f182d70243036436940f381e604840d8c0d90e5210ea0bac5b3081a0e52079c00104f230040d0825b034e05d4079829a82eb05d45b580d90ce505d60008279180206840ba81a70cc2191439086f9034e000420880d90ce61ca406b8b7108b202d4221832b070905d60d38591041a0b5c36986d51256252433a80b3077605d45c941a796ea286c0a841a3929202cc49585910bae176452a8b9d0b620d4c31b41a18fee20dc5ef80ba816716440594175883608fa059c5b30409027658085af11c101ce2e58c56809b004c3af404182e22c7a000c10b00020e9c2e880730bd60b04020881306f621442608c9d0c56177c27b8301009a0daa020c073008204040858001074e1f242f582c102ea21442fc81a10166108c20f856309ee068c1cb826b013a30f42c684711911068e42881cf013e03f2059c0b319390686039810b0bf214cc00085d107ae23f425e8397076a0cf20bac10b000201cc2f582c10c56214413084230ac613dc62941698a022142061c20d092102ce2c486ed09ed000603988f1069a01cc05980011026026c041400180e623c405985eb000215a42ba859516620c5c487843301060c3c5f840b380e623c40598073069902ce0b4807311e2030c48a80010bd6165459880b3121d05a603988f103e6030c48a804101a200041f485750b2a243c25c830f153e003418b843317e21d72085c10b00e6045e428809f051d042e03988f11236000408580730b3221b408b81a31065045e03980410b2209643778af4821701cc0008595121e166443680c3122a12e42f58b31061e2a7c2c885af0be232a400640b3861e2f6c25c8a9f0eb901ce0398a5b01660f8460f8072816717ac0598a650002010406880730a6e218c08b88e881a702d421c82c8816701cc1e58073089e17ac469852080e702cc03980d30c76042c1f085a7013e05d4389410b81660f844d880d3016601cc1cd810b07c2239c0f380410b4e027c12083970b7605d40b4854282eb0e6c0ba858d0b7e17042f08a23003505a610688a70da225dc13b8ac8821709e414083970b8625cc25a826480e702cc1f0804101a2042c2b98169086201ca0b4c5eb14ca20ac40d8117887217ca039c0b301a61334039407f89ea2bda039c04101a202cc18880430bd60f840858a650ae60554039811700fe23ec48680b503421db203fc20d02d2229c46a88f9116a1efc03f8902822f2194435886908720afa021c3e1008501ce03980d2821716a458f833b045102ce08580d30166079c1ed80410bba09642e881b10bde218c4f284bb050e166410688a70da224fc4bb846e821702cc1ed80d3008203442d3861f0c7604240548c07018600042ca890c8213005c51240b38082034c2ee82590bd602cc532800111d2218c21c8287179a042c1cb820d0b86173c62c8846816705542ee825901a2069c58f833b021205c40d58aed022e173c000820d11d21ecc4548b8f114e038c21c88090da21b6405989770e5e105c26343058caa1202069c0d30bd60af61608212845b0c3c1d741a5803a060442740d38bd6034c1f085fa80ff12c436886d50dae24fc4bb82bd032a292c34a8a4f0a222d8411889fb046618cc21f84410c721bc4276822c8087130c1828321063601fc02140d3808217ac31f85af01a615cc532800111d220a44318287016a10e40d240d38c7e16bc02080d1163e05c4069850311d22e3c3b38807011a2d0a281c5eb0002140c2cb8c2704e2026c40540d38582096461580d310510cee58f806503fa0cea2f7c1b10bdd17762ee88288c931924393463f8bd623cc57080008bf70b0453e409d850202722fcc4d1008117ce14380b50593068452782c918c117be47688ef02d2218a2eec0c3000220c42ca8aed105d027604e8b228b9f045c00088ee891f10341c98a76834717ac00085951662068c4874465891e11943194573858209540e34503992600020d8c0c30002166443540ff8a06159a06dc0ff01b506960d281a1021606c41234543813e0072290c0011821069614380b5159d045e2f58c8f01862ba205ec45d18b6284a020c1a5014a045c0d280bd0bd60b044318599008110c61f08430899b187c145c3e10b4d02f608b81a5196a045c0d280bd014a17ac16088290bba0a2c47640bd834a2dbc0d281ad022e17ac16084cd017a02944768c8f07be31fa266c5eb05820a2e2ca8040848325cc2e181751911069608b87e7013e32ec3af41178bd600042ca8599022e1fc4598890f034a21b208bc0010b32165c2ca80c30bd6045c503828b099a12dc2d48cb10481133650488d307be2752145c7ef11f60a2c4864117947621b45448a6510d60f7c53940f1822e022407844b589be05ec239447d880a2a82237c5210d2210cc2c58ac70bf50c96192881283cb09545a084668187) (ReplayFast.packedGroup 6 0x21bc352827b050602d40c6805f122e0554014808b902a119c20986730cea1a1c49586d50e56041c1d582cf082e2aba014c155009209ec444828505062304470827917fa20d4133820d01ce262451e81a70da200ec014893f0116086a02fc04904f622240c680b5077209e41d389310c3220d4306860b08661434294876912221c5438886470d26119c1ab88151212062c102405b80be09ec13c800101a2030431e805b10ca23f409ac613049a183409a8b1683671854140405b8182017c13c827b04fa016a0d8c393075903c630a84150932182c55b852501070064165405b800218f40f3805b0362030c46e898902aa1b4c36a86870cea090441980831026104c2338105028a03c2041c0010c7a06c406189890daa19d412081551496020c05580d6810706c42998251031e020c1a1844517ce0e7c4f88c14810720cc0418907096206d2041c1b3118611ac2c683a10105096e306843315161152120c24d015616e4233881280b7000431e886d0c2603ac306844518ee178c26c805a83cf000431e81e70362245430a860d088a15242f141b18c2606c20f3c0010c7a21ac436861901d61834292844518ee016a0d4c165085a013a060c04900be09ec47f827910de092c12680c91789017e1cb805f009209e406880c1035223fc1208bb483530554024818d035209e40f3861304f22ed40738049031a030c4c486d30d0e096c110881284b7030c4c486d50cea09e45ef824901ae02ac0bb8b648353012413c8265049a03240b98764818301240c68279018223fc13288fd0c2603ac63b85e509ba2aa44ca40c180be030413c8049031a079c3098265176a023c0b9875c818301240c6804902aa21bc1428283118223843e5827901a2099413380e712e2246c58981a9106a08340d389890c72249436886d50dba232c4888943011619d418584af03323034232405f84f201240c6805f0182245c47d888503ce184c48a4221882604120f3c2650c1a182c3aa85e5088a137414440c18092063413c81e7072e030430c81b0818301240c68279074e096c110405f84f201240c68001074e030448b886b11f622141328915173603ac63b87b50bca1374331844500bd030613c804903ce0304148c61918cd0a2600d866284b71854306860b0bca1d5412d41e7831a23fc43f861509321d542f18aa909ea2652060c049031a0e5c0248279074e079c48d8615165e030435841e783ce246a12dc4450a4a198c02fc05f08550886024891a83cf18543aa418d8b7a172444440ff8712088407f41438226321a03ac8cd04b5012600080750092050a0bcc7f710560e4452f415190d624c440d404980ea0e5c13f827d009216b40c68151178209b42c88001104a1e540aa8411130a175c3bb877b0e061cbc5e986610e4205e445f882a82f316441dc84e682a306340bc827902a20934055828903be09644278add03cd0a2641881df899224d20a8c18d00ea0e5c13f827d04da01242e285c70b5a16443e388dd118620cc1a381550822175c3be877b0db61cbc0a8856b08b10636024827902f201d41cb826d0b5a034412680ab031a0a2429b81de851322fc47e418d849a03240c641df81b219cc51a417980ea0e5c13d827f04fa09b402485c50b8e16b42c880f300b6217c3ce834702aa10442eb877d0ef61b6c39782d708b201ec32286f902f2206c5e0838482f309ec2f6404980ea01240008143923a1f441cb85d102f224041c8814282f3174415e414394be205c0a18854818f005c0bc8b5a809301d41cb827b04fe09f413c8049018e093405581df04b20a4414482808523096412680ab03620a2630c828905222f040f3c1e710210a465e08adc85132f0442741df849609341cb85b504da077c0468171050f22fc398428184960934306860b0b4a305c09a8497088e13241a1852c83bf09341d380d1019202a412680c903be09243798b648363093430683c90b4d031e13c827b0b6a09b42c8815508222614219860d0c3221ac5e08839030a206a024c39704da164400087c711ba012440981470f4210743be87770ef61a34381872f020e041455080ef0362116422180710f59012643687c911ba1f1c45e83970b6a09b42c885d1058203440aa8411130a175c219877d0eee183430886db0c8e1c0c3168abb0aaa154c2a885570a5214ac2928281106609643828c0d0c722144319816b03aa06ac02482510eba031c0354281874e0a4447e83e906220e4454d83a880eb09e403a837102aa0a04402827103610a0600088e50b921ebc197832d064e0154029805115a222c455f8b6482db0ffc4d14075800201d4138816d0b92215440b818104c3026c38b416d80ea09c413c800102da215440b8abf15a21c5a0b6c07502da09e4133808f04e21fe413c8abf0e3505b613c826102da09d655f8ad103431d341248b6482db09e403a826704720a14141826504c2072c0e78abf15a203ec13882c7058630040d480010342034411c8971082216440b68adf0d9e2d940188345068e09d41408c470e610a0617983a703160f6c492835b099214b213ac4110b22184430584330c322dc450787330e52191c4958c6f16ea2cdc3f0426184f209940b98ad10de9096e45687b7133101d60aa80748483024c126423f82e21c5a102c5c901f62b443058265074a2a440bd858c81e709542b9886c80eb))) (q (q (ReplayFast.packedGroup 6 0x24ac33a872f00422454233897b082e104c61882090442022408f810707560fbc22180230335008630a802081271344160805b020203440b28147001a00043e48413038a18f405681690a660b4436986d50dae1b6434386750d2a1cbc083846701ba25ec22c80450186096c055803908660df43ad86090e820214286895f1066089c0498960833f1954023416980b607140b48914815b016c0e28413117a23743e38147001a000443681a70772067c48a802505a21b4436986d50db21a1c49586750e5e088408383ab08ce037422a8bb9082e007c05683ef0886066e38f871d0e421b8c3198c090d16198417f81c103360aea0cfc05b038a05a60b4805b038a00040cf41c5801a246c01086d3108106ce1d68abb07260ddc35e41a7800218f4006886d11fa068e05a859f03ca119c2b7867312562a2c55041a1861a0b4202dc05b04b203440d085370d35068602d8259064904c615880c080ff103c659405b8262016c40986130002204c098863d074e01fc2d285e50eaa10ac1f984bb0e8101fe27f85a480b704c402d8131000218f403f85e50bc6101421084e30d96068461c81a304be0834258815513121b5c36c86950e5e151c286893d0c11068e5c0884e8343000431e85e5084210143aa85e3001a06842bb815509b20b4430486d908662c920d0c0010c7a179421087550bc626cc46b407f8a66185424c85e3084201fa0c3ca6f091a135432f4097896e24d2024c097009104c60638b4e817302d452780b9048e31c418a410389760f6c578830f0c0202ac4b8824704ce063c30184a481f708340068001033212bc3b6823d01e202c42878517007a148a078c9330599003e50385c905620994568800e81b30cec0d54049801a01241b68371030d03265098c0f116d031e006815502420b4204bc00d02aa2534168857d14d50126006800102aa10444a682d10afa15c42d986d10da61b6449f81a30e5e090c3908b710162110a010c0d91235003607880010092003448f863d04f2031c135888b10aa09940ec80f1058603240638001001a012448f8279034e09ac445802110e202d423386750e5619cc4958687050a0a0c31e885518b224640c28837176a039c16388e50f9e179c202844d0756025c08183050cb903c6000800d01a2069c07882590a6e20da078c0c70202003413c8001074e0344078888b04f621c40e2824c81e3031c06480010092003448f8279176a00840738871016a03c2063c00d0002205c06483b90092247c31e80c7102e09e406880fb111609ec438813105d1031e000800d0092247c06483b90c7a1f4413c83a701a2179c21381b30842222c627827b10e20ba404d80c7068104c604d8171034103ee07d8751147e313a064c00d0002240413c80c900920004006891f034e09e431e89010fa20344438827b11162ed44b8813110aa2afc1ed83cf07420bd2064c24d0496032411f41b3923e09945548427189e073c42a41a7801a000448e419f8c7a178a045c26b0d8d003600080d10092003412c80290c7a03cc13c824d00bf0304046819e8053246c29b8834801b00a4000863d001a09e4060805f102609ac1cb885101162ed2060c613018103de4bd84330c2214b41878bf116c9025e0a28383115d024e25884d28117023c147405f8052000431e82790116016e30983d480530034024805b0092246c01483910772012400682c704f20e9c0688b531112099413380f701ce024c04b8815049a1634209886f09be214c618870f05060a1402f81cb0ce219cc33a84330e161a1c39586110766040c22c852d00e2121c01740f784ca2f7c13380fb17c20e9407b858d088e05ec60e415188e61632014c00d009200a402dcb53031900a6024891b11fe00a440a816f161500a613c810100522e441bc402984f221bc13d888917c2214a006c05b001a00a208ec4cf1859030630585e5156e020e3aa80830bc5022e30585e50eaa178c210808389b2020a015c4dd03f614b2006c0010c7a0ee413c80d10056003409a80c302aa262436a867501ae09e4262800d800218f413c80c10116184c436827b072e2ed413280e701e2204c07d811d03a2003208ec2d9102503c60aa846704220882045c0c1000218f41c882790c1a182c21980f1072e09ec04587fb028e119c58d86730ad22c82078cbb504ca0ffc3aa84dd01070d1404140c1800218f41c88279016a21b430980eb0c1a10cc04587fb062e164c43389b31071022e2f285e309b227e2015c0010c7a0ee413c80d100560934055808b026a2452045c001049218f41c883b90c2a118c0d980f10c1a270c4098433018100ae01582790772022c000863d0092055408e8915173618342198b1c823b000431e839104f218543068433163503060a38b1a811721ec23188928057000431e82790056047405a885f10da054443586130c1a10cc54586690ff6022c2c9899110cd022e0aa839104f20c4c38487030c8e1a343958a750442041c22980e7069e0e145da86f9072e09f43224029809223843e5805b077209e448d8029049a02ac04585c70b8a06345c2827d068e077c48b815503ce205423384130ce619d4343892b0daa041c1d582cf155d022e0688049123609e41268093015623843e580c1122e05540d3888904fa022c0f3c0490f35069e13c8266818309e430c82808053012447087cb0772) (ReplayFast.packedGroup 6 0x178c2f28c77074e0304159842b06860fd41fc897304d205ec0ec81d28107003c01280010c7a184c2f284210202178c20280bf001a097c0aa805b041a0b5436c872f08aa10cc041860880b72e0457b84f5109d009605f8001001e18f4010800d01a220cc1ea8813028e09ac1cb885100b62454209820d004a100c16a80ab0da21b4c36a86d9127e24ac33a872f0756303406e897b08b20be401c843306fa031c15880cf02ee03a422540cf85622acc15787c902ee03da063c83311ba0e9c43689f5031607cc1d640bf801e04742db409582022ffa02dc615137100ee0ae847a801f00841d380d100762d4c1cb89e7011a003c054403b8076246c02d891700420034437809507c60e5c1178185106a083405f88ff149e24fc36888a6817f245c41a820d10de00340aa82d5185e1b5448883db0cea2bcc25d8b070789025643789171182238400680d10b9205545898835041a229c36886d5127e1c2c4a186751496303404480b91222040c47f4089841a06642578c2f0eda2cfc0dc8231007a30d201dc021074e034413683970b9200ec0078073856204f4133403b8b22016c0068073011200ec41c886b0822062c1068867114e13ac36987371292030a01dc02104e2164404a803b1015025600681550822025405f40c38ba615e427740bf95ba1644424803b882202d401d4089817e0082039c05b004209b41cb84570112172413883db0d36030c3cf87fb107209d40c0818b16ca01cc57984bb018d030e2e4802104e2003406880c31022200440281550822083401288a70da21b5449f89430cea040c60686cd101e2e34257876d0b0208c461a40c3818600340aa841115ba02561068025114e1b4436986d50db224fc49586750e5e30345b18094818f18143018aea80e7060407c83a100e60542061c00d109e210c0aa8411041a009445386d10da61b5449f892b0cea303404ac9f514d902260d680be80b7016c0ef891a80b700840ef84568077257455040218002008401d803f84b2294201dc021000200ec48c803f106e08340aa800d05a21b64397844d0daa19d4369892b0d0e1b4448e88c50fa223943e780d1018e247c31e805b01ba00f404289010722024c40b8413044225ec23389210626287408d80890b26063c5cc86df0cfa191431780f50386144c0f7409381360ba40b88b64810b18ec42a818102121c5a02dc001004200ec48c803f106e055400682d10daa19d46068a4b0da2250c385893f123a231447287cf01a221c407d80b90093244c48084bb061e0f6c116858b094500fe0008021007624640d6803f14a6205a01fc155001a0b4436c872f089a1b5433a86d30d0e104c08380dd004a007c01f819f0c9900ee0108001123a00840008155001a1b0c30f803a808b187c109403b85a2048448f402181a2008401d8259009201140d0802880930084068803b0a6e096402d8101000203cc02481df074e0b040b28045005218f430981350e8204c415c844707e6013a022c02101a200ec29b825900b60404079804910560e4412a8179008a0ac404a4049804218ec01080d1007614dc12c805b01e60a44418882f01860124014861302d501262098b0d154e20b201dc00d00b6051c0cd8085007600840808001074e0b0406880cf0796064c3098b9b0352024c02489e6819f008401d819b01e2000402d80d10622068c31e8613026a047461687410572030c2618447019e0d0c1fd801708e630ca0d1c413001a051c042816f05a21b4c36a86d9125619d439783ab01ba21cc22c419b83be0082078c0210c7600ec02d8147001a066c06180ab01e228d20b5c5a707921d020b4c4eb180900ee0b4803b0042016c0a3800d010a05ac0d0c613032712ec2d241698076008402d8147001a00040c9808503360f6c57984bb0c262e6c1e28093009302ac10684028077003402d8147009200ec0428021082605a40b5c14710de23fc61880f194360b4201dc0490042016c0a3800d007603c40b541698c261d0421980ac8077066c024802100b6051c006803b01e3184c0b4403b801a051c042809310de23844608917095e08340cc8413004a262420180f1185e1b4401d85810462250c61a419b94b600820b4c7410866104c056c98b05a101260c9802100b624c40248021000218f462c805b1072000431e8c590c3202b4424404982d6051c0068169001a012447f8835016a30c435a876c83270a44010416b90d201244884169810a21ba0a5c6731256047e2c885fc8187093412782b70dd102b6000863d001a068a049c835010b107416881a102961b4a010c05b012613440104045883a164412c814701a20eb452f8703072e1ddc11481e2804302b411c88bd11ba1f243e381470202003400083a70582034416886d10da61b5436c86c10d0e24ac01086750e5e24540b281c508ce03744bd841708260824110863d0156022408f80390866041c22c83ab0a3e039c1f78045003e0df417c80c312be03a4158875b072e0214113818b0c6a07cc11a8aa103660972074c2510c22127424b831e8187245406182d10da61a1c083801f0dae1a5436a8a4b0da2250c36088bd11ba1f1c4878a6f092206b4257899b0a6a03a415883970c6a064c51540e984a218445da818f03fe0e5c24681ab02d603a2056c8bd11ba1f1c0a3800d000203cc43682d10da21b4c36a86d90d0e)) (q (ReplayFast.packedGroup 6 0x4489817911da00343f687c101be03f401240df81be02940bd40df909a037c43480ed11361fb412a80011226243c4418193122216d4136817b04f62e0c3698949011224343b5818b1205064e42680ed1136000448985bd121e184c0bd85e50bc631dc20f819a82f723b40bd890f01da226c0008913001a1fb448883e7184905ee476817b121e03b444d800d0fda037c434888304f609b42da85910baa064c3be890d0db628e441782c5044905ee271817b1222064c48684eb06c1064e076889b121e0004489800d0fda1864620417b921e03b444d80011226184c4c941778b6610242e94175852606520b5c5bb133d04861518120827702c409d80d682cb0f8429d40ed86c22134487816b01da09e416080df116a1efc0b2817b11da064c4888177083a05d4546861b066613ac4898c6f17b20524394878305f626945e9840b195d05d60bd88ed02ca05ac2c98175121d064e487816b02f623b42c981650c4205d658180df10d223e40c9885d04ae1bfc417870b032e05d43b4419b89f6261a0bdc09f135105de2da85af11060a8c48940ed86c20f3442680ed0fda02644d440ed921e21340b2882f01be21a412b817911da164c07681390582235445a87bf082605dc0c986730d3e1ca41ed8c0d14ea035c2d385a90a7622ec54686210952244c0da8459122215040bd41778b260b04495873702ee0c4c2bf85a70b522a34254855b08f5064e47c885d12b630c20bdc4110b2616bc2e9877d0eee1dec32387030e722ddc3978c0d157613bc17d89ff05dd05d621c891281db05e41b088ed05c20b740bd89110696243c10182c101be21a43128a8d0c36244c076882f04322132076c4eb0b2210742d785d30ef21a543bb87390ee225dc3bd88d5116a1efc63e8c79172a1144599854d0a320e0c1bf895515f218c434580ed02e9063620989ce82f71884487412f8e0604ba06fc90f02f223b406f889b001a05ae0b587ec81bf037c30d817b1225037e0bc85a50b4e037c0c681010152023412781bd146506362d380df101e2ef404d817107b6265a0bdc2c102f223b43108625151a24442d7817b06462ef40d68183120631ec2758bc682f705ac0808179015202341e68a3282f3027c564417787b6217206fc09901be1c8c0be8a3282d70264564416583022ef20b0c7371292286203dc153007a116403d81ba80432cbc01085bf0ac5057617282df02c20a820abc5bd13dd05461a2801b00320bc417a83b68297083c0dc40c5818a279a098c45d033204c20a3c41d17ad04f61c880b5186219c4339893f125609142b78312826b0e1c0fa41318b0a1afc122412f8e5625ba022c89d0992011206ac9cd01aa1f72022c0450b49046e0a58c3080071ffc1378002808b2a8c43c889d0c3227343ee811b10b203c444a80f5008a225a08dc89d154621e441e86190c3e27343ee85af179203c40c287ff030210640a480a9011a09345888279192a0f6c44b8a21182503d621c83910ed21c344958a6c81ab2edc5ea881e816701e443c40778c9225ba01ccb7d0ed9008e2d884e90ba5000e0a4841d0b22224444680cb0e5211644a980230e121c0c34687770442041c3d080b30bae046c038834f0b621bdc32c868501ea000c0234023883a0eac0a485910a3e175c3be868d020e008c065872908b21ddc189811f16ce227c39c82f90afe225c0a4872912a610cc20e845906fa19cc3a185910f4a2244446812f0156035401c863b161a296c03b889b18f6226444e815709d62e52097c897071e0f6c1e740cb8b22032a07ec5c902e62d94047809104ce163415984df03a6062c49b40c18b92121c16080a1013200940b98b65006600c402c806102ce0f9c0724025813202842e4826901fa0cdc1a184010b1a030449b8b6503160092090c5c904ca00ac305411d895e1b4436a893f1286292c3b68b3f033a08f4058850f0a45040e1c5856481f710e41e140f7883e2fe206cc0d9163d03ce00088f5001a1fd2078c09f025d03a64a18977110e09dc0c782790495033e00089ed10a1031e13d874e81832fb436240bf83060bca05cc44707fa0d0c0a8409382e2265a045cc9711be178a044c6190a7100a6014809f017500a600680291051021627588ea80bf314c4bf4029830a00a2024c27b1506252c420403f81ae2a4c55c4029801e2062010cc2312fd003e4288a29001b0004007803f0002003c0108029111609b448f863d04d6205c3e880d1123a294c0498001001e0084014888b04da247c135881714a620dc31e808b02aa003402f8b9b041a0b5436a8675181a292c36889430e1624fc46288e501a221c405c8089009100a60078001123a003c0008029102e104c010885504e227ac48f8147001a31640c28919106e083416a84030da61b5436c892b0cea1cbc1d58c0d01ba116417c803906fa02fc4388085031624044858593154102fe006820d05aa1b5452586d1128624fc000800f118a239405a808912022b5c4894093810a024a02fc61f082a179454085e28053003c00086a0801f0084068800f04b203cc11b826b04e20e5c014818d13ce0ac402f4083871e298a012c013002a1bd2007c0c101060004007863d0042009430985e309c6179463b80bf001a0e5c452826b18b226cc27d87f7102220342d18155041a12c41f982d5084a1822060c0830002003c31e80250c26) (ReplayFast.packedGroup 6 0x4c1a040db80260bd2066c013066902e600987b08147004c3b9408580261d6a035c0130569018e0098a0a80c3004c035405987be13942d3403786162db201ac08511dd00ce21e811508a900c60098b64805f004c017876505ea0bdc0008c330e2d00be00687670eba0f8400982f5001a1d9c2e88335067e259c5c7842e804f039c13c8bb4802b03341e84013804e1f242678015002600bc0138035006206fc10c86f4805f009c0d08166804f1f2402c803700620054009802f07c2009c0008747006606f40e786250edd00ce00a8013004e00043a3802f00661cc421c87c907c2067c2cf871300b200dc018819900c2028c31086250a2a1d943b785f509861e1c38c8693110d018600a80130e26067c0cc8027005e1f241f080330e6200dc05285ab0ebe010c26480b50e321cec00e4027805e1f2400a80130e2e009c0b28746804f004c00a802f0f921c5c07281cf006e03ec0218033033e018401387b5088e0fec05c40278026005401787c901ca14e400e8713041a018c0cf81cf033200cc39880fb0ebe02d412b8027114e036c01e811c81cb005400980370f9200bc07d80430e321d7c0cf871304ae1c5c051861b0c2618643a3876501ca08342c784eb141a06f207dc013002a1f2401787170bfe05fa051c7c9002a004c00e89b70c32000438b40338f9200dc01983d91301018e00a8013029e055438d80a30ebd00be07d805900c601844d6801500261f240cf81f50e8e186c31086250e2e1d9401783db07ce1cc407a875e805f00bc02c838d0f9200dc01881530edd07d602c806300c226b43e4802f006e00c400a80130002003438b875f0c320f9c072838d02a7130c17340fb802a004c07d875f0f9200bc1f389d903ea130c18340fb802a004c07d873102a6223c3e44153805e0c1c3e483db03e903ee3e48c43002a004c02c806300c226b438987c90e3216943e48013002a067c2c98391016a167c0068257095213240de801d0332117439d80fb0dfe1c2449f89430c8e0914123819d045e050c0a941f58f9200bc02c8037006216ac18e84c90719066e243819a83df121c25a402b890e00aa012cae3004902e624380b883db25e401240fd890e03f206cc48701b1025e04b80248213121c08441e7890e31ea0f2c9f10049078e24383bc83a72c1401241d18c7600920e7c6a30049072e5428024838b12cc01241c395e600920e0c30f004906f625d8024837712e401241ab890e06aa0dcc4870a5906ce25380248353127c01241a78a5200920d1c493004904d624a80248243121c49b40e3890e11ca026c487062100be017835f06c60ce419b87c9033e018c030803700620054009804d063a0c7c1f083db0b42133c26484bb09861d9c3dc84470f2e1f1407180250a5a1ef405a839104ae066422e85930e761c5c09086090c1e21dc2d68279045e1472026c78f005e0d7c1b187c9006e00c41f3831c805f1f2409a802f0f2e0134267816682ff1f240308059006200cc1f280a302fd059e0318059006a00c411540e58f92016401b8031002a004c3b783e10365013600a8013005e1e5c09a87c9033e018c0308059006e00c407287b9099e1dbc1f083e70ece013429b81670fa203d45e681a682cf2f2c3e440e5805e1e5c09a87c900b200dc01884cf07b61dba017c135005e038e3e4801500261d1c0cf82530f8a0834071878f07ce018402c803100660392071c7c900020054009871706720cdc0cf806300c2016401b8031006600344d6830107c20c74190898106ba12ec3dc83b7088e14b405a858902aa184413c80e281cb03944e58166805f1f2401781a90f1e0f9c0d141a98f9200bc30d813506720cdc03181a90f7a11a42618303111e14b42428587158906a63e4802f00c6018402c81a902ca26b20d4c339026a00bc0cf82570b2606a43dc8391016a167c3e4861b066e018c00a80130b4a12ec012852d158a04842d68877045e04c20d4c7c907b614ea0d1c53b0f9100be09a87c5066e1f2401781a309761f020d1c19f0fa216643e4806300c2016401b80330a2a06640d1878f0892130c1f387bd07a6221c3dc874508721e140b585f5034d068e3e887c9033e095c0d184c30f79069e54a81f70f9900be0318135067214bc01b8035094a00943e887c50f92067c018802f0f7a068c12b878f014a0f9c1ad41a3833e066444387430e6e1d2c35f87c900c6018402c84fd152a07dc4ab87cc805f067c0318135067214bc01b8035094a00940cc87d10f8a14540d185990f9200c400a8303090a0c8422d83db07ce12343dc804d0e961d243a282570c8e1afc34b8785005d068e01b8035095212bc25287c08343005400981a3034e1d1c00087d0826b06a43e88001002614cc3e48015136e06843e481a9002614cc00a87d1000226dc2438339099204d20d9c76707ce003402641a98f92132449a87c8834f24c43e441a38f92132c01a80310445068657187c081f700341d68a6d0f4e10143e6801500261c5c31e81a0805f067c05a843901a603ec1df8293052a160c2bd824517d2122428687c1005e07b463884bf0f2d054e3d780270532054c06b41a18c2e17920cfca070f3d066e1008530832f0e0c107854c81871dec39e80c2832b10444e84193882213ac279417b87ba27120bcc2e505c2087415040ed8b66123a06fc5c30c421792012c0ed1136)))) (q (q (ReplayFast.packedGroup 6 0x2e408e8863178603e205cc0a3024e09344318bcd01fd022e03188f5000222544788181124623bc042801310fa0b9409c818b0ece026c404808b11e617a42f1840507ee16fc2d387810096023c431408b91d616ec137898301f1018e4788085002621f44c988f30b6a022c44a892302a62f2c47784a9188623ac642806302fe202413780d280c716d4101821700c6028c0b3860f101214341378a98812f0aa45f9811505bd022e47885a501161324477408b810a264c009887d17de202413588f3012e10642ec404b86720b7c152804b0171021604288f3018e03f428484fb0f0217042f283f507e6022c283801303021d9c0c281db011a04842f58001112a0b9416f812902c60174556824f0b1a2bfc09a412191ea182461981210345023e2dd828d0b32269421c808e81fb169447840c783022bf2042c8f1188606043b380c7112a23c404288ef11d6004c43e85b50136202413780d311ea04fc07cc1bd0b49034e5e589830379031e642801310fa09b42da808511de175404bc77d0db623c4009887d04da16942d388f1135e133c3f389f310510216642801310fa16d404b886311e2248c5f785a5112a20242a7800111ea02142198ca8812f004c43e80d3105232144788923112a000447a825304da16d42ea8771127e031c04b40d391e2248c498823480d7102c026401381f222540ad87e7002609e4478806b11ea03e444a80fd10c60614414825701a603fe58188e8802703e444a801305be075c08a812504c503f614e801305be086c08a40f980d608c2047c3db11d101ae4788173112a0614414808f0b921834158886304a609e4304850d0bd6062c0c0806b01f223cc0b6817902ae07643c940f991d623bc07c8271171e2022035c18b03021d9c04785c911e2183403581bf1762038c2c683a30f02132407f40f9841a089427584b11875023e11e812b011e08d407c8beb10c61724133827904d2073444a818b11d623c40c285a5105212a45c780fd04a62024012884104e2106401a81610da504ae04787a9047a08dc13385cd089204ac009423d91e605b41f989ba846f023c3d488f5053a218c2cc8279086616bc009815902721ff44044235912a08c600088f482db23cc2e1816c81f3181c2e48267011f060407c808e82db23cc2f1875509f61e0207cc0f90ecd023e047816c810b183c042860917622a942e3878082f323cc4678c98803f007c1a78046813b060c04e40fb84ae2f0a04ecb29013a17042df8587098605e4242801901f505e6594809d0b0e05e2026c04d06d1002e026800a845b01344944229809a0bba113c04d12a900b6026802c844701344fa4213809a2de2108c04d13310436026810c841f01341984209809a18da0e2c04d0d15062602686f6830f013432e4057809a015a0b2c04d1175043e026863882170134533409d8b8216fc282850715c902260808053174a212c310862510a60ca403ac4eb09622f1a029c09b0142014402989c880ab16442ae405381420144050800d159501463eb800d1079013646e804d1192061c470805100a6015404e8a370fc501560298051009a23242b88a370b521f8c1ed800d021e0842029c04d1192061c47084110b2212a426484c3037a2364468818909d615c43d18b9680a32c0c46685a50952132426181bd11b223442cd8188809b013405287e2809b23741f0832f065a0c9c02a805300a2034404480750f760714227804d008501d646e83e1040a01d446e83e10b522cec254818911b1022603a88dd07c2307c412808902162344256818916762362085cb0d11b902260e888dc80eb23741f0818711c20cbc196832700aa014c0288c1f104a082403a81651122042c12c88e50112236410684d7014e2012104c59b040b06f42d4416591ba0594472859503a106260c388e106e60dbc1b6820e830f061c46e818918aa22420c4c8dd000223943098b03030f061c11384cf11b9061e0c38189119a166c11488d108ba08144a1875704462364412820904262242104c8cd030e166c0c4822911a2117410287490d2e082446488dd04570f844594229844e130c46e422791ba30b447280010e022242111c8dd099230dc46e420986e20dbc2a5418991ba12a40c48c3711b106260c3832f065a0c9c02a805300a212ac25787bb031220920c3c1871122237400081bd11ca28dc4ed87e307c208220c3c8dd026306f4380400b8016061a01fc149007d044e2ce8130817b167405e40c389d6030a088c113022105d62cc817482c3163c0b0413d8b3e04f2069c59f01a508862cc853c82e7186c0b9421b825210d20b5c59902d5008e2c78022842708345b4421191ca186c448409d8ba200342088891173e186c39388e512ee0272107c4eb08ba1512104c00d119108161b783730915050e0a1894682b3004c0ac8167022a0a7c16f41ff83820eba0d9c50d036507ee129822482e70a8c3d585c902e507d62d685b5072e0a8c3d5817385be182c0b981d71521047e2c8841d06ea047a05fc09f017d07c60d68028839f133c38041bf834e18220d0c52700c105e61818c4482bb0f6c59a81d081030b840f88127010201820adc01302ba056c08a4013802605e207ec01301f90576009815c833f004c4b3417f802621820b3c01307d9054e0098844823b004c413411580261f9207dc01305e1039e009833e81cb) (q (ReplayFast.packedGroup 6 0x52450f86430e5e0374083810508aa1164037801f069e0fbc04a411192ee24fc21e8295177208840888122824312c41ed8a56823b248c47741199232000402240b19216000444c401b8b5e052421c85da8023166424d80b10021006600d801905e5033e067800e819700343f5403d896202d44568257007a06dc08581b5041a225c47e8461026223fc2c784eb09de1cf439c89510eee032c0c988e8822b06642588257036e00f42c784eb172a042c10385170a8d043e0ac800e81ff059c10b800e81fb02744d940eb89d6043a074c0e914ba1fba074c6e71101038e0c5800e805300a43ea40d3939a1f72017c0a5013e1d7c0178746819f033c053809f03020ed406940cf830210b404d80cd01ce10a2060c4110b22174a05fc599052a084c01689a6815b087c00740958cb20622049c4e3193100e62ec894b03f500de22e84af0332167435b87430d3e0d5c0ce803d036e143401b803880fb1044495873712922aec0bb807c810306140074079966e08b203bc6090c160ab422340698832273a028c0230ba613c40c4404381020b7a007c8510182034405680770c360144423800f014e1fe2007c0c1015a214403b861b107a003c40c80d100a2211c071884f0126214c138841900d21b4c4a485d909d6212c05f804280ef214403c88390182034403b8257023101de049885300ee1fe404a8411014e211a04ac09310a602b4071884f00ee2e8c42584eb0b1e1fe403c883910aa16642d780c1107e1e642e987710efa1ddc3bd89770c8e1c0c39c872f174205f40538819108e12c403f81b117a62ce40a181ea80ef01e441c88550b32024c42980c10832052406780950ada163c42580e9109202d421c807681d32c3442840cf8182052404988530832214405680e310aa01e441c884f0ee21dec4a1872f12de212452d81d1161a2064033884a812b024c429841910a202b407188550b5e01e441c884f0182174c275884b0306025442380f501fd032e1f08204811329d45fb8bd280f3024c42980ad10a2030406880cb108e014430d88550b5e01e4044809b017501e606080d10196211c02880790126214c3fc80a904de02344ee8396819701e40498853014e02543fc817104e209bc2b0883c80f3032c425807901820344028884713c22142065c079107a0304007881904b202b4071884f16f60344028884702aa024c429858f09d6301405384190ff101e64288079108e02b430d885510a202b4071884f0126214c1f08b2d040a130c09f884a80f3024c42980ad10a2186c42a85af01c6213c2c8841100f2175c4248771161a0744074884a815b02b4427885109920472056c851015a212c261811c815b032c41e885101d6212406780fd0159043e2d7846d0e0d03f6049885309d621441c8811f14be16bc1cb817310a903ae5818850819f21440568849019e2064065883d0182214408e81bd01fa20e412b80ea81fb1fe406080d1174205c417440eb8722024c429858f0182214405a80f510aa07d40b98113045e20ea067c851099e0472065c0c110a20034056c28b108d024e2e880cf012620f400080c101a2014442388e3001e206412c892f10a221540aa815718ee178c202841f01fa2b9427a84d9078e182407588a5086609e4056409390a2024c0e78818812b027c37a409390a20304068810f012606b4459893914fd024e04a8819018217440678851160621240498839016a043c4258701099206f442781990e76215449780ca8127026c08080c101a2024c5d0410f90a2174406785a5013a120a07ec4f9070103063eb8851018203f207fcb0d1091030608a80cf10a2030441e861b10aa16bc3eb810f108e10442c880e3109e031627585d30eee0f9c39c8957040903063eb8851018220e408a80cf0ba2038c1608629109e03fc40c810f108e1f5c106881d10960314424839109d610440d78bf50bb103161f385a90582164402c80c5063220ec4be817b032a04e43be86db13c628b2060c1210fae03fc40c8253022a033c2e880e3058218a4427820d021e211c2c8885109d628441cb80c103d9032e0ab8c770bc6108457284d901d6182409b80ca8097037c0fb83650095048642587d70132060c37a411d8b4a214208ac7d710a20f9c2d38850821f02943eb40cf90a2214c0678a0481c7038c42840ff9472214207ec81d1095038e30c862510aa000441e40e180022962069c0e501ce0334217815081970fcc22340c7883a032a05cc39d01b502de000863c81630e6405b83be81470a4c2fb408f81c2054a012c625004900de05a80b1021e042c36e803681170bf41d884a080fb008c5ca85d30af211e425082fb0459018e42a891f125e179462989b30eaa313c1fa8701030206f4071858c807b00f40a540138026211a025c50b068610aa009c8f10d86018c271801311ea264c025401380c6004c025c8f3031600d2009c001112a06045c7880915fa1f9c03184e3002621f42f485e30b7e170420287810b4e0524047876710c6023408e804b043a1c92031c8f100c601f444a85a50b4e022c4148259135e1f9a045c4cf11e101f603e8185105101f6478818115fa1f9c0428013035a095c43185a5023a1d9c048808d049a093c39280a3054a2bfc09a807d0b1a077427081d480c723c4009887d00c623d40008895124606044778afd0fce022c10c81151052) (ReplayFast.packedGroup 6 0x48c00b80d30fe61fd407180e90b5e1fac03a87d4800f0054008802f0c36184c30c801d00720204001803f0fce1fcc02981af14f21f4c01e83970b920ac40038030807b053c3ea820d0b221f7c3c685b5032a22fc3be87790fd21b6c346869505a6208c13f80ef161a07443f581e7007900fe017800d02aa23cc4148c0704b2202420c8271026e038c4754003805e034c44a88a11832000c1cb85c900e500e642c8863001a1f6200ac0d1002a188430980e101a5005604c8b4d00220264068801501a6038401c806f0e9900f6275899a80730264068802f035e01bc3b382f3006201642d68286802b026401782c10c36038c054806f129e00f457e4011805e005404080e300de272c01c80d30c361894310801d0022253c04c8afd0eca00f638c85af018900463f3878d0fbe1fd43f987d50fd61d7c09c85910b5e12c427580910186174c34b87710eee250c0ae873900ce1fa463c8b950872004201cc015007a0e5c03789cb01c6020401782c1013e184c30c85c9003a00c404c80070fe61f5405d81390fa609e413884eb007100f600a802f007a034c04f8613007e1f9c3f980530b2201243e9403f805e026401f806f0ecd00fe04c80a1002a00f4069809f0c2600bc30c801d04f6082c2c88109032a1df436d81fb00de28e4389403d802a00bc30d86250c4201bc00e89cb007a2bf44a780990b761d9417980db0e3609bc3d088bf0ee21cc44bb83df157a05aa01ec06f139600bc3af87e70fea1fcc3e980910b5e09bc3d080e3117e1dc43f5815d0fd1005e09187ef015218640794015802e0052001c00d000500a62da84eb00a9005e11c802f0136005c40480e311d600a4160861b0c4a047452088f5006a020464284190b5e174c414877104ae250c09e8067161100a60a480d1112a04045ee800103e2184c30c8029119e007420c8271026d005e068803d002e00fc3108b4a802f00f40688017007f038c0654017805e00342e880a9082200f4048808d002e186c07180a7168a242c12b81490b5e166407a88f707b607445aa83cf0a2a1e244b5403d801a026c0488087047200bc06685d1082202a42758c6f0d6e1c34339869f0e521d643c1803f0c36020455381d114ca0f0401e881701ea202a01ec411029200f408d896f04ae20da01ec149089a08e45328bd309d610444568901105616bc4ff803304ae12c460681eb01be00b45c4803c807f003411c80d50ffe046c44b83db007d0336006809b012208e455180cd01aa1ffc45084130292280c040813d103e225c1ed81d116aa1d2403340cd802e034430d8621123e0de40938081082620d412b813d161623fa054c0450c4a007200ac0d1047200bc054806f171e0bcc06d80530c36188438b876501ea1cc41ed8014818b10442c980c48177032c47540a781c6020441640a598760b5204fc001023200be017813507c214ec078402f805e08ac09a80e300de02e401780cf014a027c0cf8b4d01761c6438b80e7019a03943af80a707b2163c2d785a30e62309c0a48419087225bc4d2872f04f2030c4db8543015a0b7a09ec14912de2fdc618413997c61fca05cc06f0171044e16088ab022504de2c7820d02d101260248537115504d6160802f80de00ba08ac1150489032e0658898824f1fcc0b78378820b16fc082411f89d6047a08cca5901e5044e0e387d8821309b44eb410181e6225202dc10100b62042080c3a7122a0204080810910d6169432080a914f20234127824d03fa06ac0de4109874e24542f58119020203f40258885045e0a3409a80811062095c4ce812681ef095c0cc813c801f03dc0074097812e003a042c085001d02d6203800e80bf017c00740b397ca003a047c4fb001d007648a88ef122e023c48c811901c624540008081016a21ac00e8397016606f4007885b0302036408481a4803b0a744ee8b91011a0072059c5a90b4a0f6c47d80b304de0d2205ac915047224142088081106202d408985a1001e0ca40d2885b102202443f7814901ea095c47d8b55075e1d2418488b70379044e007885b0fde03d458588fa816b003c42d87ef01ea049a047c8ef122e164448a81370c3607d409c886b027e003c48a8bcb0a76023c3f78173072e08bc0de80811062095c48283db11f60e4405a8112827f24542618bca8273186c1548b8700862e9a09bc8ef113a003409ac9750fdd04c60a9800e8257088c18940df98e200b405f8246813b08040dc40658c2e17940f1806480b7037c02d809c824f2c0c47d40df8b8226fa04ecc030bc616fc2e08b7e80af015c10a405d8b4a13243f781bd09861fac02e807798721f5202ec5330fce164c02087d900ba178c27185e5160624ec39a894300ce0d5c3fa850d03c601da032c5e50eaa10aa025c04b03ee037c28481d90f2610aa02ec00f0b862b642df850901ee1fbc04e87d50432017451387f080bb2b6428485c30b7e17846528367156a075402e806503f2058c17140f78a12188c10f81e115f502762de87f50a662b6428485c30fb602743f585bf0b0e01043ec81270fd230843f887890f0e289c34b869301ee019c3f381bd09360c240e941278fe2048c5814125927e25dc27e85f7031e06ca020c7f10246010407c41238c2618843fa80010fb903f607e800e80831fc42d3808107b6010406c410598a6003a04ac501001d01be0c0800e803f))) (q (q (ReplayFast.packedGroup 6 0x2f435b86bb17521a4c17640118022003202ec41118de1ca455c858f04de16d45418bbf01da29843be82fd0d1a2f4401b84430d5e011a008c06b015a004201dc9490e6e163c01d4045801a018c2568018801f000c48d80150cf6003403287550bca0414030800f0bc6000c031805f118600f4043891510da01140f983f304ae12c4049808f04f2017403680730ce219cc49f892b175204aa039c1491862035c47e80ab00f900560408014803301cc0568018810f041456985e480230b7c172801100b901e62098abb00f101f61cf807d03c9017e001805e810b000c436406980b60992006c01b026a006c01a800d007b00fc01e401980d606ec04d8c730031015e0a0843d1349014e029805680c301d401c400f80d2003a00cc07300ba006403040638006241a030c07300d6022a00bc003002e00f202ec087010a018200cc58700c6017400c81a8813706ec0814099886602ac0f2409381260274047401182be004204bc5eb0c4d02562f584488027184400940938c12004a047c60d0025022e3058012810f0ab400940858556004a03ec445002501de151801280eb0aa40094073834e004a035c61d002501a630a801280cb185c00940638b8e004a02ec5c50025016e2e480128017164403e40098012002a02cc5990221014e14982ea80a3163c028404f8b26022a003c591000d012e2c780c2806f104c01b40498006045a022c4e30109010e0018af48083000c14b403f80062dba01ec0030fe100e61258043049900de0a48106806b000c478402f805a06d2014c477015e1c2438186470e5605140358068804b05240a38c6f05f219cc39480dd025a01a2010c623001d00762c585bb0249006e001889e802f003444f4015800620ca007c0b5001d004e001891c8023000c409400f812a178c0088013016e16fc001889f001e13da008c0030041001e27882fb083608ec23f4003800e19040088003005e001c00a80130b4a017426481bd0fe62b0c3f740158022001c2d2801709861faa008c06f000e03445818011002a038c040886701b203e200ac01100de00bc003801304721694267801a802311d40088003000e00bc0128029002a16ec1cb810f00950056014802f000e0044012801d002a004c2c98003006a06f449d851b0e6a080c4bb8b5d05bd00d63808002805300bc0038011004a00740098b0301a201bc2d28593037a133c09380d9082203ac3b08865033220aa00ec01d0025009600386c2802b004401780070026138c00a8025003b016c00e4025802217ac0018007004a02b405984c905be159c2af8129071606840cd401589c600bc00380130b26034403784eb002a00a409385a48053000c0038b0300220344037802f0026289c3808405010206f406c886502660524018401589d6138c01780070026164c008800300de005421c83eb0ed20de43868a27125611f200ac4eb0006001c581801111fe024c1cb8701010206f407d882a8023001c2d28011002a130c48540158022005400380030b4a01bc01780130262025c00dcb03037a130c5a288f7105a03dc433401180220054003800300de00bc009801b026205cc1cb802901fe05fa014c01301a2006c2d281bd099200dc00e812700520e4401a880a806f24bc03240358ba207d413789830039006e06885a5037a0364031883704c221c4480881704ae046a00aca4d000500460038b02800700bc003801300a600444e680d3008a22343d287ff002a22842c88081103e00d400d88a30006035401c811b112e223c57881c3113212a4275807d006d006e0088015114200bc00380810b5e006a01ac011002a22840178007010216b400dc01b01c6226200dc81f008a01d400940158022034c01780070026014c3ff8149082603f444c8593002a006c4974015805e001c009801101a603f444c859300a61ffc0a48413002a006e0188b03112d00560038011008a00bc009877500a61d5421583f30bc6023c29988a3156e182410081b901f1004601780070026003400880170fde077c0794011800200bc003801300a6004400a820b14b20264017806f18ee055c073842a802b0044299802f000e004c006805301e61f4c3f98993029e03f40208c770b7a055c271808f0fd600e44c683f3156e18243da850d040206e40e587d50226083425880a4802300bc003801300a6005400885a5002e29e458181bd0a6e03640894017800e190200ac02f000e004c0068a710fa500460178007002600540718010802b09c40a78411001a04dc32080768023003432087ea800f00bc0088015000e03cc00b801b0072228c0808c1914f21ffc04080e30826052405887470b260234126824f03fa2bfc0e88897006304bc550401b802e0054017800701e60044312862100de007400d8863148223d460380810b5e20240718829029210644758035190a1d9c06185d3011a1cbc3b8824d13ba25bc4bb8279164e0e5a00dc621005e189400e80070022006c438886f026610442d780e310ce2a9c08f8c74803718840178625003a01bc0678017002a001c079808101c6006c3b2808d13ba14fc027401b8b2200c438c890b168a023412689dd049e0a941cb8aff04de074400d88f68063164420884eb154e074410280310e0625443bb80c30ba616bc41b40318b22104428f8aa1178e04844154017802a00bc00380f30fce) (ReplayFast.packedGroup 5 0x12c42c98b3904ae104c00580050002013c55d807f075a01e41148209041e160c0c886c90d56136c13981c9003e199a004c0630b26001459b80090dfd004e0108914801b00142cc85bb051a015c12b822f09b6018c25885930d3a1bfc393873500f62aec5188187005a043421b845e8017000c01f8017007e104400285af00c6164c3f880430032002c299800d0bae031c3be87770e521a34381818d006e0eac03883850dfa196417e8046801b003401f87f1000a010c20880630b26052401888fd04de0e5c14e8ac10081002e00280430822018c00680190f8e22f400a85af0ba2245404b8c8109620154005857507261ca43c18033029a00e45778b46801b00fc3f88005008610440318593029200c447e87c7117a00544368257001a14cc0118025002609bc00e402580c6005400c8149082200142d78593095212b40e0802509d200a2011c063002a006420885930f161e0c3c48647125625243978145166e008c026818c803b00142cc8019002a10442d780630b260074495894917522aec1898b37004601441148583045a1ab40c8865b039207a4051401d802a095c00285990292000435b86730d3e051409d80d7181a014c0b281b4801b00142d785d11902003406040138a66104400285af00c6164c2eb877d0ee21dec397801504ae01643bb8703157625dc4a4800107560bf4009400d8efa1dc401f87f1000a1dec397801504ae104402c859900c6164c3bb870315761de434a8739127e1f1c45e85d1122a3204258817518f2065c5ca802d0216003200cc0050b5e018c27882fb17b1004e34f86b704ae00142cc807b00a600ba008c29d05b6306a007c1450ab205d409d8210801b09141238233017d00264bb83f1004e2eaa003c977127e0a340b589f7003a0262002c00d000600144368075049a02340204005807a010c007800500c6000c00a800d0012001c12b8239083212c427580d1002230c401d8672802323c447e8c3d07ae07fa003c00300c60034007803d002a0014021800911e222f4003839700b602e403b806903de1632003c2570b1e08bc0038a828013095c0a48419096213ac29980030f8e22f42c7811b0112002c47e86730e52035c4a98417015610cc02e839700b601dc0348013005607941c7804b12a20c4a003c1990b3a1dc43be87770ef224fc35387390d2a0452002c003000a012447840058022005401e800d000624540358061010a011405687c7117a003c031801905be06642ce82570236163c13c8077072e09bc2da822f142602f4064805f0d6e1aec1c9830b000a1cdc4a486930dca001c00481c48023000c008891480bf095c2c781991426)) (q (ReplayFast.packedGroup 3 0xc447e80d1074e000400d800b123600540d6804100de02440468a45158207f40d582a703ca02541f98011138d001e005891b000a000400d801315ea00f4031801510da095c00285990292104c2c9803111fa1f1c45e800917860704003800c8013002c00a803d15ea104c0a4800500c6164c01888fd002e16643e388bd12360e5c004800e802f095c0318593000a1cd44a1806703820072007c00f003232fc00b400f80c612c42c98b3904ae104c00285790a3e13bc37f870909da191c007401d8e7e1cf432389510e5e035c1d684550156020a00cc0630962095c002810d002e1bfc38481750c8e29d4113401780c6) (ReplayFast.packedGroup 0 0xe30002012401a40018006001c01e8af50292104c00280630b26))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2299177 : (runProg 6 (evenMask 217) (s2299177,get4 s2299177 0) p2299177).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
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
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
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
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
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
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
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
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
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
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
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
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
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
  intro h22 h44 h48 h60 h64 h89 h90 h92 h94 h100 h122 h123
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u82 := (R (R (R (R u90 (R Z1336 u89 89) 90) u92 92) u94 94) u122 122)
  have u74 := (R (R (R (R u90 (R Z1337 u89 89) 90) u92 92) u94 94) u122 122)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u10 := (R u74 Z440 74)
  have u18 := (R u82 Z864 82)
  have good : Claims4 f s2299177 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3966,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u71 Z1175 71),(R u101 Z2320 101),Z3245⟩,⟨⟨(R u71 Z368 71),Z4059,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1557,(R Z2567 u18 18),Z3445⟩,⟨⟨Z652,Z4146,Z652,Z652⟩,(R u100 Z1749 100),Z2794,Z3708⟩,⟨(R u90 (R u82 Z895 82) 90),Z2027,(R u57 Z2927 57),Z3881⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3985,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1224,Z2365,Z3303⟩,⟨⟨(R u90 (R u74 Z478 74) 90),Z4077,(R u90 (R u74 Z478 74) 90),(R u90 (R u74 Z478 74) 90)⟩,Z1582,(R Z2642 u123 123),Z3510⟩,⟨(R u7 Z725 7),(R u100 Z1868 100),Z2829,Z3754⟩,⟨Z945,(R u121 Z2106 121),Z3095,Z3907⟩⟩,⟨⟨⟨(R u100 Z187 100),(R Z4004 u22 22),(R u100 Z187 100),(R u100 Z187 100)⟩,Z1363,Z2401,Z3335⟩,⟨⟨Z522,Z4099,Z522,Z522⟩,Z1606,Z2684,Z3589⟩,⟨(R u48 Z765 48),(R u101 Z1899 101),Z2875,Z3784⟩,⟨Z1036,(R Z2194 u44 44),(R u121 Z3137 121),Z3930⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4040,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1473,(R u57 Z2497 57),Z3386⟩,⟨⟨(R u74 Z585 74),Z4128,(R u74 Z585 74),(R u74 Z585 74)⟩,(R (R Z1655 u92 92) u94 94),(R u101 Z2746 101),Z3633⟩,⟨Z801,(R u101 Z1936 101),Z2908,Z3831⟩,⟨(R u7 Z1135 7),(R u100 Z2263 100),Z3187,Z3947⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3971,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1191,(R u48 Z2332 48),(R Z3258 u123 123)⟩,⟨⟨(R u1 Z398 1),Z4063,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1562,Z2613,Z3454⟩,⟨⟨(R u74 Z679 74),Z4156,(R u74 Z679 74),(R u74 Z679 74)⟩,Z1765,Z2799,Z3715⟩,⟨(R u90 (R u82 Z905 82) 90),Z2053,(R u121 Z2940 121),Z3885⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3990,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1231,(R Z2376 u112 112),(R Z3314 u112 112)⟩,⟨⟨(R u74 (R Z488 u66 66) 74),Z4085,(R u74 (R Z488 u66 66) 74),(R u74 (R Z488 u66 66) 74)⟩,Z1586,Z2647,Z3519⟩,⟨(R u71 Z739 71),(R u37 Z1874 37),Z2837,Z3759⟩,⟨Z964,(R Z2138 u44 44),(R (R (R Z3102 u92 92) u122 122) u123 123),Z3912⟩⟩,⟨⟨⟨Z287,(R Z4009 u22 22),Z287,Z287⟩,(R (R Z1388 u89 89) u92 92),(R Z2432 u112 112),Z3341⟩,⟨⟨Z535,Z4114,Z535,Z535⟩,Z1614,(R u100 Z2690 100),Z3602⟩,⟨(R u48 Z771 48),(R u37 Z1906 37),(R Z2883 u64 64),Z3791⟩,⟨(R (R Z1047 u5 5) u22 22),Z2203,(R u121 Z3144 121),(R Z3934 u60 60)⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4045,(R u71 Z332 71),(R u71 Z332 71)⟩,(R (R Z1498 u89 89) u94 94),(R u121 Z2516 121),Z3424⟩,⟨⟨Z602,Z4132,Z602,Z602⟩,(R u37 (R u1 Z1666 1) 37),Z2758,Z3647⟩,⟨(R Z810 u112 112),(R u101 Z1941 101),(R u57 Z2914 57),Z3854⟩,⟨(R u7 Z1145 7),(R Z2272 u112 112),(R (R Z3210 u94 94) u122 122),Z3952⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3976,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1202,(R u48 Z2341 48),(R Z3263 u123 123)⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z4068,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,Z1569,Z2620,Z3477⟩,⟨⟨(R u7 Z710 7),Z4160,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1817,Z2808,Z3721⟩,⟨Z919,(R u57 Z2067 57),(R u57 Z2952 57),Z3897⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3995,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u57 Z1250 57),(R Z2381 u112 112),Z3319⟩,⟨⟨Z499,Z4091,Z499,Z499⟩,Z1592,Z2660,Z3545⟩,⟨(R u71 Z746 71),(R u37 (R Z1888 u5 5) 37),Z2858,Z3763⟩,⟨Z976,(R Z2142 u10 10),(R u57 Z3110 57),Z3920⟩⟩,⟨⟨⟨(R u7 Z306 7),(R (R Z4014 u22 22) u60 60),(R u7 Z306 7),(R u7 Z306 7)⟩,(R (R Z1393 u89 89) u123 123),(R (R u48 (R Z2456 u44 44) 48) u64 64),Z3359⟩,⟨⟨Z546,Z4120,Z546,Z546⟩,(R Z1629 u64 64),(R u37 Z2703 37),Z3614⟩,⟨Z775,(R u37 Z1910 37),Z2887,Z3820⟩,⟨Z1067,(R Z2220 u123 123),Z3158,Z3938⟩⟩,⟨⟨⟨(R u7 Z338 7),Z4049,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1516,(R u121 Z2532 121),Z3432⟩,⟨⟨(R Z620 u5 5),(R Z4137 u60 60),(R Z620 u5 5),(R Z620 u5 5)⟩,(R u101 (R u65 Z1692 65) 101),Z2770,Z3665⟩,⟨(R u82 (R u65 Z840 65) 82),(R u37 (R u7 Z1973 7) 37),(R u57 Z2919 57),Z3873⟩,⟨(R u71 Z1161 71),Z2299,Z3230,(R Z3957 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3980 u22 22),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1219,(R u48 Z2345 48),Z3295⟩,⟨⟨(R u90 (R u74 Z469 74) 90),Z4073,(R u90 (R u74 Z469 74) 90),(R u90 (R u74 Z469 74) 90)⟩,Z1577,Z2630,Z3486⟩,⟨⟨(R u7 Z719 7),Z4164,(R u7 Z719 7),(R u7 Z719 7)⟩,(R u100 Z1854 100),Z2815,Z3739⟩,⟨Z926,(R u57 Z2080 57),(R u57 Z3012 57),(R Z3901 u22 22)⟩⟩,⟨⟨⟨Z141,(R Z4000 u22 22),Z141,Z141⟩,Z1341,(R u48 Z2388 48),Z3327⟩,⟨⟨Z512,Z4095,Z512,Z512⟩,Z1598,(R u100 Z2679 100),Z3575⟩,⟨Z758,(R u101 Z1892 101),Z2865,Z3778⟩,⟨Z995,Z2170,(R u57 Z3117 57),Z3924⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4035,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1411,(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3380⟩,⟨⟨(R (R Z570 u10 10) u44 44),Z4124,(R (R Z570 u10 10) u44 44),(R (R Z570 u10 10) u44 44)⟩,Z1641,(R u101 Z2729 101),Z3618⟩,⟨Z787,(R u37 Z1915 37),Z2898,Z3827⟩,⟨(R u82 Z1109 82),Z2252,(R Z3182 u64 64),Z3943⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4054,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1553,Z2562,Z3437⟩,⟨⟨Z631,Z4142,Z631,Z631⟩,Z1712,Z2784,Z3689⟩,⟨(R u65 Z853 65),(R u101 (R u71 Z1999 71) 101),(R u57 Z2923 57),Z3877⟩,⟨(R u71 Z1169 71),(R u101 Z2311 101),(R Z3234 u64 64),(R Z3961 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3967,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1182,Z2325,Z3246⟩,⟨⟨(R u71 Z369 71),Z4060,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1558,(R u82 Z2580 82),Z3446⟩,⟨⟨(R Z674 u10 10),Z4153,(R Z674 u10 10),(R Z674 u10 10)⟩,(R u100 Z1750 100),Z2795,Z3710⟩,⟨(R u90 (R u82 Z899 82) 90),(R u48 Z2031 48),(R u57 Z2928 57),Z3882⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3986,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1226,Z2372,Z3305⟩,⟨⟨(R u74 Z479 74),Z4078,(R u74 Z479 74),(R u74 Z479 74)⟩,Z1583,(R Z2644 u123 123),Z3512⟩,⟨Z728,(R u100 Z1869 100),Z2830,Z3756⟩,⟨Z952,(R u121 Z2109 121),(R (R Z3099 u122 122) u123 123),Z3908⟩⟩,⟨⟨⟨(R Z188 u66 66),(R Z4006 u22 22),(R Z188 u66 66),(R Z188 u66 66)⟩,Z1364,Z2408,Z3337⟩,⟨⟨Z523,Z4100,Z523,Z523⟩,Z1607,(R u100 Z2687 100),Z3591⟩,⟨(R u48 Z768 48),(R u101 Z1901 101),Z2878,Z3786⟩,⟨Z1038,(R Z2195 u44 44),(R u121 Z3138 121),Z3931⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4041,(R u71 Z328 71),(R u71 Z328 71)⟩,(R (R Z1494 u89 89) u94 94),(R u57 Z2499 57),Z3388⟩,⟨⟨(R u74 Z587 74),Z4129,(R u74 Z587 74),(R u74 Z587 74)⟩,(R Z1656 u94 94),Z2753,Z3635⟩,⟨(R Z806 u112 112),(R u101 Z1937 101),Z2909,Z3832⟩,⟨(R u7 Z1137 7),(R u100 Z2264 100),(R (R Z3206 u94 94) u122 122),Z3949⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3972,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1199,(R u48 Z2333 48),(R Z3259 u123 123)⟩,⟨⟨(R Z410 u10 10),Z4064,(R Z410 u10 10),(R Z410 u10 10)⟩,Z1563,Z2615,Z3456⟩,⟨⟨(R u74 Z691 74),Z4157,(R u74 Z691 74),(R u74 Z691 74)⟩,(R Z1787 u36 36),Z2802,Z3716⟩,⟨(R u90 (R u82 Z908 82) 90),(R u100 Z2056 100),(R u121 Z2942 121),Z3886⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3991,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1232,(R Z2377 u112 112),(R Z3315 u112 112)⟩,⟨⟨Z493,Z4086,Z493,Z493⟩,Z1588,Z2648,Z3524⟩,⟨(R u71 Z740 71),(R u37 Z1875 37),Z2841,Z3760⟩,⟨Z966,(R (R Z2139 u10 10) u44 44),(R (R Z3104 u92 92) u122 122),Z3913⟩⟩,⟨⟨⟨Z289,(R Z4011 u22 22),Z289,Z289⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),(R u48 Z2437 48),Z3351⟩,⟨⟨Z538,Z4115,Z538,Z538⟩,Z1618,Z2691,Z3604⟩,⟨Z772,(R u37 Z1907 37),(R Z2884 u64 64),Z3792⟩,⟨Z1051,Z2205,(R u121 Z3149 121),Z3935⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4046,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1503,(R u121 Z2519 121),Z3425⟩,⟨⟨Z605,Z4134,Z605,Z605⟩,(R u37 (R u1 Z1672 1) 37),Z2764,Z3651⟩,⟨Z811,Z1957,(R u57 Z2915 57),Z3861⟩,⟨(R u7 Z1148 7),(R u37 Z2284 37),Z3211,Z3954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3977 u60 60),(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1205 u22 22),(R u48 Z2342 48),Z3291⟩,⟨⟨(R u65 Z424 65),Z4069,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1571,Z2621,Z3479⟩,⟨⟨(R u7 Z713 7),Z4161,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u100 Z1846 100),Z2810,Z3722⟩,⟨Z921,(R u57 Z2070 57),(R u57 Z2954 57),Z3898⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3996 u60 60),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u57 Z1251 57),Z2382,Z3321⟩,⟨⟨Z500,Z4092,Z500,Z500⟩,Z1594,Z2675,Z3550⟩,⟨(R u71 Z748 71),(R u101 Z1889 101),Z2859,Z3764⟩,⟨Z989,(R (R Z2143 u10 10) u44 44),(R u57 Z3111 57),Z3921⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z4015 u22 22),(R u7 Z315 7),(R u7 Z315 7)⟩,Z1399,(R u48 (R Z2457 u44 44) 48),Z3372⟩,⟨⟨Z552,Z4121,Z552,Z552⟩,(R Z1630 u64 64),(R u37 Z2712 37),Z3615⟩,⟨(R u48 Z776 48),(R u37 Z1911 37),Z2890,Z3823⟩,⟨(R Z1072 u69 69),(R Z2221 u123 123),(R Z3179 u64 64),Z3939⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4050,(R u7 Z339 7),(R u7 Z339 7)⟩,(R (R Z1522 u22 22) u26 26),Z2537,Z3433⟩,⟨⟨(R Z621 u5 5),Z4138,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u101 (R u65 Z1698 65) 101),(R Z2776 u22 22),Z3666⟩,⟨(R u82 (R u65 Z843 65) 82),(R u37 (R u7 Z1974 7) 37),(R u57 Z2920 57),Z3874⟩,⟨(R u71 Z1163 71),(R u101 Z2304 101),Z3231,Z3958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3982,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1221,Z2346,Z3297⟩,⟨⟨(R u90 (R u74 Z472 74) 90),Z4074,(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,Z1579,Z2636,Z3506⟩,⟨⟨(R u7 Z720 7),(R Z4165 u60 60),(R u7 Z720 7),(R u7 Z720 7)⟩,(R u100 Z1865 100),Z2817,Z3750⟩,⟨Z928,(R u121 Z2093 121),(R u57 Z3013 57),(R Z3902 u22 22)⟩⟩,⟨⟨⟨Z155,(R Z4001 u22 22),Z155,Z155⟩,Z1358,(R u48 Z2389 48),Z3328⟩,⟨⟨Z514,Z4096,Z514,Z514⟩,Z1600,(R u100 Z2681 100),Z3577⟩,⟨Z759,(R u101 Z1895 101),Z2866,Z3780⟩,⟨(R Z996 u18 18),Z2183,(R u57 Z3118 57),Z3927⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4036,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1447,Z2488,Z3382⟩,⟨⟨(R Z571 u44 44),Z4125,(R Z571 u44 44),(R Z571 u44 44)⟩,Z1642,(R u101 Z2736 101),Z3619⟩,⟨Z790,(R u101 Z1932 101),Z2900,Z3828⟩,⟨(R u82 Z1115 82),(R u100 Z2257 100),Z3183,Z3944⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4055,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1554,(R Z2563 u18 18),Z3439⟩,⟨⟨Z635,Z4143,Z635,Z635⟩,Z1729,Z2788,Z3690⟩,⟨(R u65 Z856 65),(R u101 (R u71 Z2000 71) 101),(R u57 Z2924 57),Z3878⟩,⟨(R u71 Z1171 71),(R u101 Z2313 101),(R Z3235 u64 64),Z3963⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3969,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1187,Z2329,Z3247⟩,⟨⟨Z386,Z4061,Z386,Z386⟩,Z1559,(R Z2588 u122 122),Z3449⟩,⟨⟨(R Z675 u10 10),Z4154,(R Z675 u10 10),(R Z675 u10 10)⟩,(R u100 Z1752 100),Z2796,Z3712⟩,⟨(R u90 (R u82 Z901 82) 90),(R Z2034 u36 36),(R u57 Z2929 57),Z3883⟩⟩,⟨⟨⟨(R (R Z61 u10 10) u18 18),Z3988,(R (R Z61 u10 10) u18 18),(R (R Z61 u10 10) u18 18)⟩,Z1229,Z2374,Z3308⟩,⟨⟨(R u90 (R u74 Z482 74) 90),Z4083,(R u90 (R u74 Z482 74) 90),(R u90 (R u74 Z482 74) 90)⟩,Z1584,(R Z2645 u123 123),Z3514⟩,⟨(R u71 Z733 71),(R u100 Z1870 100),Z2834,Z3757⟩,⟨Z958,Z2112,(R (R (R Z3100 u92 92) u122 122) u123 123),Z3909⟩⟩,⟨⟨⟨Z247,(R Z4007 u22 22),Z247,Z247⟩,Z1365,Z2420,Z3338⟩,⟨⟨Z529,Z4101,Z529,Z529⟩,Z1608,Z2688,Z3598⟩,⟨Z769,(R u101 (R Z1904 u69 69) 101),(R Z2880 u64 64),Z3787⟩,⟨Z1041,Z2196,(R u121 Z3142 121),Z3932⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4042,(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R Z1495 u89 89) u94 94),(R u57 Z2503 57),Z3390⟩,⟨⟨(R Z597 u92 92),Z4130,(R Z597 u92 92),(R Z597 u92 92)⟩,(R (R Z1658 u92 92) u94 94),Z2754,Z3644⟩,⟨(R Z807 u112 112),(R u101 Z1939 101),Z2910,Z3835⟩,⟨(R u7 Z1139 7),Z2265,(R (R Z3207 u94 94) u122 122),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3974,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1200,Z2335,(R Z3260 u123 123)⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z4065,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,Z1566,Z2616,Z3458⟩,⟨⟨(R Z702 u94 94),Z4158,(R Z702 u94 94),(R Z702 u94 94)⟩,(R Z1788 u36 36),Z2806,Z3718⟩,⟨(R u82 (R Z913 u66 66) 82),(R Z2061 u112 112),(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123),Z3895⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3993,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1234,(R Z2378 u112 112),(R Z3316 u112 112)⟩,⟨⟨Z496,Z4087,Z496,Z496⟩,Z1589,Z2651,Z3525⟩,⟨(R u71 Z742 71),(R u37 Z1879 37),Z2855,Z3761⟩,⟨Z970,(R (R Z2140 u10 10) u44 44),Z3105,Z3914⟩⟩,⟨⟨⟨Z293,(R Z4012 u22 22),Z293,Z293⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),(R u48 Z2444 48),Z3352⟩,⟨⟨Z540,Z4116,Z540,Z540⟩,Z1627,(R u100 Z2692 100),Z3610⟩,⟨(R u48 Z773 48),(R u37 Z1908 37),(R Z2885 u64 64),Z3803⟩,⟨Z1054,(R Z2217 u123 123),(R u121 Z3150 121),Z3936⟩⟩,⟨⟨⟨Z334,(R Z4047 u60 60),Z334,Z334⟩,Z1504,(R u121 Z2525 121),Z3427⟩,⟨⟨Z606,Z4135,Z606,Z606⟩,(R u37 (R u1 Z1677 1) 37),Z2765,Z3661⟩,⟨(R u1 Z825 1),(R u37 (R u7 Z1962 7) 37),(R u57 Z2917 57),Z3866⟩,⟨(R u7 Z1149 7),(R u37 Z2287 37),Z3225,Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3978,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1206 u22 22),(R u48 Z2343 48),Z3292⟩,⟨⟨(R u65 Z428 65),Z4070,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1572,Z2624,Z3483⟩,⟨⟨(R u7 Z714 7),(R Z4162 u60 60),(R u7 Z714 7),(R u7 Z714 7)⟩,(R u100 Z1849 100),Z2811,Z3724⟩,⟨Z922,(R u57 Z2074 57),(R u57 Z3010 57),Z3899⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3997,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u57 Z1253 57),(R u48 Z2383 48),Z3322⟩,⟨⟨Z503,Z4093,Z503,Z503⟩,Z1595,(R u100 Z2676 100),Z3572⟩,⟨(R u71 Z749 71),(R u101 Z1890 101),Z2862,Z3775⟩,⟨(R Z992 u18 18),(R u74 Z2156 74),(R u57 Z3112 57),Z3922⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z4016 u22 22),(R u7 Z316 7),(R u7 Z316 7)⟩,Z1400,(R (R u48 (R Z2458 u44 44) 48) u64 64),Z3373⟩,⟨⟨(R (R Z568 u10 10) u44 44),Z4122,(R (R Z568 u10 10) u44 44),(R (R Z568 u10 10) u44 44)⟩,(R Z1631 u64 64),(R u37 Z2716 37),Z3616⟩,⟨(R u48 Z777 48),(R u37 Z1912 37),Z2893,Z3824⟩,⟨(R Z1075 u69 69),(R Z2222 u123 123),(R Z3180 u64 64),Z3940⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4051,(R u7 Z340 7),(R u7 Z340 7)⟩,(R (R Z1525 u22 22) u26 26),Z2541,Z3434⟩,⟨⟨(R Z625 u5 5),Z4139,(R Z625 u5 5),(R Z625 u5 5)⟩,(R u101 (R u65 Z1703 65) 101),Z2781,Z3668⟩,⟨(R u82 (R u65 Z847 65) 82),(R u101 (R u71 Z1988 71) 101),(R u57 Z2921 57),Z3875⟩,⟨(R u71 Z1165 71),(R u101 Z2307 101),(R Z3232 u64 64),Z3959⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z3983,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,Z1222,Z2348,Z3299⟩,⟨⟨(R u74 Z473 74),Z4075,(R u74 Z473 74),(R u74 Z473 74)⟩,Z1580,Z2639,Z3508⟩,⟨⟨(R u7 Z722 7),(R Z4166 u60 60),(R u7 Z722 7),(R u7 Z722 7)⟩,(R u100 Z1866 100),Z2821,Z3752⟩,⟨Z935,(R u121 Z2100 121),(R u57 Z3014 57),Z3905⟩⟩,⟨⟨⟨Z158,(R Z4002 u22 22),Z158,Z158⟩,Z1360,(R u48 Z2392 48),Z3331⟩,⟨⟨Z515,(R Z4097 u60 60),Z515,Z515⟩,Z1603,Z2682,Z3578⟩,⟨Z761,(R u101 Z1896 101),Z2869,Z3782⟩,⟨(R u82 Z1000 82),(R Z2191 u44 44),(R u121 Z3132 121),Z3928⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4037,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1469,(R u57 Z2490 57),Z3384⟩,⟨⟨(R (R Z572 u10 10) u44 44),(R Z4126 u60 60),(R (R Z572 u10 10) u44 44),(R (R Z572 u10 10) u44 44)⟩,(R (R Z1653 u92 92) u94 94),(R u101 Z2742 101),Z3620⟩,⟨Z796,(R u101 Z1933 101),Z2906,Z3829⟩,⟨(R Z1126 u94 94),(R u100 Z2258 100),(R Z3184 u64 64),Z3945⟩⟩,⟨⟨⟨(R u71 Z362 71),Z4056,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1555,(R Z2565 u18 18),Z3441⟩,⟨⟨(R Z647 u69 69),(R Z4144 u60 60),(R Z647 u69 69),(R Z647 u69 69)⟩,Z1732,Z2792,Z3696⟩,⟨(R u90 (R u82 Z892 82) 90),Z2011,(R u57 Z2925 57),Z3879⟩,⟨(R u71 Z1172 71),(R u101 Z2316 101),(R Z3236 u64 64),Z3964⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3970,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1189,(R u48 Z2330 48),Z3257⟩,⟨⟨Z387,(R Z4062 u60 60),Z387,Z387⟩,Z1560,Z2594,Z3452⟩,⟨⟨(R Z678 u10 10),(R Z4155 u60 60),(R Z678 u10 10),(R Z678 u10 10)⟩,(R Z1763 u66 66),Z2797,Z3713⟩,⟨(R u82 Z903 82),(R u100 Z2049 100),(R u121 Z2939 121),Z3884⟩⟩,⟨⟨⟨Z88,Z3989,Z88,Z88⟩,Z1230,Z2375,(R Z3311 u112 112)⟩,⟨⟨(R u90 (R u74 Z485 74) 90),Z4084,(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,Z1585,(R Z2646 u123 123),Z3515⟩,⟨(R u71 Z736 71),(R u37 Z1873 37),Z2836,Z3758⟩,⟨Z961,Z2117,(R (R (R Z3101 u92 92) u122 122) u123 123),Z3910⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u22 22),(R Z4008 u22 22),(R (R Z270 u5 5) u22 22),(R (R Z270 u5 5) u22 22)⟩,Z1366,(R Z2430 u112 112),Z3339⟩,⟨⟨Z531,Z4102,Z531,Z531⟩,Z1609,(R u100 Z2689 100),Z3599⟩,⟨Z770,Z1905,(R Z2881 u64 64),Z3789⟩,⟨(R (R Z1046 u5 5) u22 22),Z2200,(R u121 Z3143 121),(R Z3933 u60 60)⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4044,(R u71 Z331 71),(R u71 Z331 71)⟩,(R (R Z1496 u89 89) u94 94),(R u57 Z2506 57),Z3401⟩,⟨⟨Z599,Z4131,Z599,Z599⟩,Z1659,Z2755,Z3645⟩,⟨(R Z808 u112 112),(R u101 Z1940 101),Z2911,Z3841⟩,⟨(R u7 Z1143 7),(R u100 Z2269 100),(R (R Z3209 u94 94) u122 122),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3975,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1201,(R u48 Z2340 48),(R Z3262 u123 123)⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z4066,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,Z1568,Z2618,Z3467⟩,⟨⟨Z705,(R Z4159 u60 60),Z705,Z705⟩,(R u100 Z1799 100),Z2807,Z3719⟩,⟨Z917,Z2064,(R u57 Z2951 57),Z3896⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3994,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u57 Z1248 57),(R Z2379 u112 112),Z3318⟩,⟨⟨Z497,Z4088,Z497,Z497⟩,Z1590,Z2654,Z3536⟩,⟨(R u71 Z745 71),(R u37 Z1880 37),Z2856,Z3762⟩,⟨Z975,(R (R Z2141 u10 10) u44 44),(R u57 Z3106 57),Z3919⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R Z4013 u22 22),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),(R u48 Z2450 48),Z3353⟩,⟨⟨Z541,Z4117,Z541,Z541⟩,(R Z1628 u64 64),(R u100 Z2693 100),Z3613⟩,⟨(R u48 Z774 48),(R u37 Z1909 37),Z2886,Z3816⟩,⟨Z1058,(R Z2219 u123 123),Z3155,Z3937⟩⟩,⟨⟨⟨(R u7 Z335 7),Z4048,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1510,(R u121 Z2529 121),Z3430⟩,⟨⟨Z609,Z4136,Z609,Z609⟩,(R u37 (R u1 Z1678 1) 37),Z2767,Z3663⟩,⟨(R Z833 u18 18),(R u37 (R u7 Z1971 7) 37),(R u57 Z2918 57),Z3868⟩,⟨Z1151,(R u37 Z2291 37),Z3229,Z3956⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3979,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1210,(R u48 Z2344 48),Z3294⟩,⟨⟨(R u65 Z431 65),Z4071,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1574,Z2627,Z3485⟩,⟨⟨(R u7 Z716 7),Z4163,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u100 Z1853 100),Z2813,Z3733⟩,⟨Z924,(R u57 Z2076 57),(R u57 Z3011 57),Z3900⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3998,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u57 Z1254 57),(R u48 Z2385 48),Z3324⟩,⟨⟨Z509,Z4094,Z509,Z509⟩,Z1597,Z2678,Z3574⟩,⟨(R u71 Z751 71),(R u101 Z1891 101),Z2863,Z3776⟩,⟨(R Z994 u18 18),(R Z2164 u122 122),(R u57 Z3116 57),Z3923⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4034,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1402,(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3375⟩,⟨⟨(R (R Z569 u10 10) u44 44),Z4123,(R (R Z569 u10 10) u44 44),(R (R Z569 u10 10) u44 44)⟩,(R Z1632 u64 64),Z2722,Z3617⟩,⟨(R u48 Z778 48),(R u37 Z1913 37),Z2894,Z3826⟩,⟨(R u82 Z1103 82),(R u100 Z2251 100),(R Z3181 u64 64),(R Z3941 u22 22)⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4052,(R u7 Z341 7),(R u7 Z341 7)⟩,(R (R Z1526 u22 22) u26 26),Z2553,Z3436⟩,⟨⟨Z628,Z4141,Z628,Z628⟩,(R u101 (R u65 Z1704 65) 101),Z2783,Z3670⟩,⟨(R u65 Z849 65),(R u101 (R u71 Z1997 71) 101),(R u57 Z2922 57),Z3876⟩,⟨(R u71 Z1167 71),(R u101 Z2310 101),(R Z3233 u64 64),Z3960⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3984,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1223,Z2361,Z3301⟩,⟨⟨(R u90 (R u74 Z476 74) 90),(R Z4076 u60 60),(R u90 (R u74 Z476 74) 90),(R u90 (R u74 Z476 74) 90)⟩,Z1581,(R Z2641 u123 123),Z3509⟩,⟨⟨(R u7 Z723 7),Z4167,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u100 Z1867 100),Z2824,Z3753⟩,⟨Z938,(R u121 Z2102 121),(R u57 Z3015 57),Z3906⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4003 u22 22),(R Z164 u36 36),(R Z164 u36 36)⟩,Z1362,Z2394,Z3333⟩,⟨⟨Z519,(R Z4098 u60 60),Z519,Z519⟩,Z1605,(R u100 Z2683 100),Z3579⟩,⟨Z764,(R u101 Z1898 101),Z2871,Z3783⟩,⟨(R Z1021 u92 92),(R Z2193 u44 44),(R u121 Z3136 121),Z3929⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4039,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1470,(R u57 Z2493 57),Z3385⟩,⟨⟨(R u74 Z576 74),(R Z4127 u60 60),(R u74 Z576 74),(R u74 Z576 74)⟩,(R (R Z1654 u92 92) u94 94),(R u101 Z2745 101),Z3632⟩,⟨Z798,(R u101 Z1934 101),Z2907,Z3830⟩,⟨Z1129,Z2259,Z3186,Z3946⟩⟩,⟨⟨⟨(R u71 Z367 71),Z4057,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1556,(R Z2566 u18 18),Z3443⟩,⟨⟨(R Z651 u69 69),Z4145,(R Z651 u69 69),(R Z651 u69 69)⟩,(R Z1735 u36 36),Z2793,Z3707⟩,⟨(R u82 Z894 82),(R u48 Z2025 48),(R u57 Z2926 57),Z3880⟩,⟨(R u71 Z1174 71),(R u101 Z2317 101),Z3241,Z3965⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2299177 ok2299177)
