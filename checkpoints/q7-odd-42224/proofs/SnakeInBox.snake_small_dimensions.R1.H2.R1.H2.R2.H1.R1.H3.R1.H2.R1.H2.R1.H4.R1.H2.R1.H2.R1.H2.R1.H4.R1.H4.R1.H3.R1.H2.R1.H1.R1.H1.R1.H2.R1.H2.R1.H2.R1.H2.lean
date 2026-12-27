import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2477558 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3260715) (lf 155653) (lf 155653)) (lf 88521223381137) (lf 450591) (lf 53332622835744)) (node (node (lf 112710479126669) (lf 138548666662936) (lf 112710479126669) (lf 112710479126669)) (lf 127005875298467) (lf 114912455614601) (lf 7047274569)) (node (lf 954848892909928580) (lf 130303739125901) (lf 5839167571) (lf 132507057823917)) (node (lf 981886983952629915) (lf 11289668611578869858322) (lf 1810525) (lf 17249050813))) (node (node (node (lf 4630814725) (lf 3350935) (lf 4630814725) (lf 4630814725)) (lf 2886000675) (lf 1153027620096901296) (lf 7181475939)) (node (node (lf 1140957193) (lf 1409068) (lf 1140957193) (lf 1140957193)) (lf 128104447402149) (lf 1794253) (lf 132506789404873)) (node (lf 100615985504407) (lf 11879702699) (lf 120960776315076) (lf 7449960551)) (node (lf 121506572230805) (lf 101717040758936) (lf 68725718491165) (lf 3162371))) (node (node (node (lf 22541666164741) (lf 3342667) (lf 22541666164741) (lf 22541666164741)) (lf 55528357404677) (lf 125907840344261) (lf 130307766132933)) (node (node (lf 1543675923) (lf 1884262) (lf 1543675923) (lf 1543675923)) (lf 10994520702001000833058) (lf 15906513101) (lf 7449960491)) (node (lf 17593863946248) (lf 35737416605713) (lf 122060287959190) (lf 508967238281003056)) (node (lf 10805829783) (lf 35738221912093) (lf 139103053717709) (lf 3326221))) (node (node (node (lf 110511187435657) (lf 3309923) (lf 110511187435657) (lf 110511187435657)) (lf 56627600613411) (lf 179227241136199) (lf 131407277777063)) (node (node (lf 46731190509587) (lf 117661971955796) (lf 46731190509587) (lf 46731190509587)) (lf 33538124898341) (lf 62127843385361) (lf 62129722466349)) (node (lf 7969822190145161576584) (lf 132504104607919) (lf 1008925627905540248) (lf 811059)) (node (lf 35736342732817) (lf 864795044787617948) (lf 6376087583) (lf 3326235)))) (node (node (node (node (lf 1204357) (lf 3309873) (lf 1204357) (lf 1204357)) (lf 123705863938193) (lf 4362575905) (lf 123710025113761)) (node (node (lf 774704907479523460) (lf 117658213859356) (lf 774704907479523460) (lf 774704907479523460)) (lf 1384489) (lf 119310502109321) (lf 62129454227529)) (node (lf 47830433718291) (lf 8707709976289488486564) (lf 5839151123) (lf 139104127590605)) (node (lf 33537319477275) (lf 3691307031) (lf 68725718605909) (lf 139104127525053))) (node (node (node (lf 11074084997) (lf 3342661) (lf 11074084997) (lf 11074084997)) (lf 3615787041520735256611) (lf 9445602263833815416992) (lf 7181459491)) (node (node (lf 3288604689) (lf 109962706092076) (lf 3288604689) (lf 3288604689)) (lf 128105521160329) (lf 1679437) (lf 132506789388457)) (node (lf 118209782145171) (lf 16040452267) (lf 120960574849172) (lf 132507192090855)) (node (lf 8117414157133615939732) (lf 4094124075) (lf 123709890978005) (lf 3252619))) (node (node (node (lf 40133852274697) (lf 3342673) (lf 40133852274697) (lf 40133852274697)) (lf 125905424130211) (lf 125907571875973) (lf 1062977070777794724)) (node (node (lf 1812127763) (lf 117659958689846) (lf 1812127763) (lf 1812127763)) (lf 102816082665643) (lf 13758931085) (lf 1941613)) (node (lf 101715094462613) (lf 62126769446953) (lf 119311441764553) (lf 132507192107185)) (node (lf 14966579351) (lf 11658630518499585654812) (lf 9298167940976811344076) (lf 3260687))) (node (node (node (lf 900803498022609028) (lf 3211631) (lf 900803498022609028) (lf 900803498022609028)) (lf 56628540203047) (lf 15436792007) (lf 130857454854310)) (node (node (lf 46731190509573) (lf 131955757547606) (lf 46731190509573) (lf 46731190509573)) (lf 33538393350157) (lf 12396716473473078755344) (lf 68726792233005)) (node (lf 10404224882845128286226) (lf 106114751766673) (lf 6241869907) (lf 2072795)) (node (lf 53328528744465) (lf 532539) (lf 123710025195679) (lf 3326241)))) (node (node (node (node (lf 1089541) (lf 3178813) (lf 1089541) (lf 1089541)) (lf 123708011454617) (lf 106115557171377) (lf 141302345441441)) (node (node (lf 385041) (lf 100066832859176) (lf 385041) (lf 385041)) (lf 26940786647049) (lf 8560226109437932765320) (lf 57731139051561)) (node (lf 30238650327059) (lf 1433647) (lf 46734814781461) (lf 9298240007368016167116)) (node (lf 33537319477269) (lf 12349530262) (lf 68725987057749) (lf 141304224686305))) (node (node (node (lf 13221601413) (lf 3260743) (lf 13221601413) (lf 13221601413)) (lf 93469629776035) (lf 46734143692805) (lf 59930162520101)) (node (node (lf 14026940557) (lf 1490998) (lf 14026940557) (lf 14026940557)) (lf 8560118005452542083208) (lf 6241755205) (lf 1049465172316979368)) (node (lf 1253401) (lf 26941189365801) (lf 51682885648454) (lf 131957436268774)) (node (lf 1302559) (lf 103366643761306) (lf 121510733455517) (lf 3326211))) (node (node (node (lf 9740205143287027277828) (lf 3277149) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 125905424130181) (lf 125908377182341) (lf 1892455)) (node (node (lf 3025491222364862709779) (lf 131954281152576) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 129205167038635) (lf 8707854109071898083468) (lf 68726792478821)) (node (lf 119307280507017) (lf 91882494649641645491191848) (lf 119311441666201) (lf 141303419314353)) (node (lf 35736342749213) (lf 106115557187741) (lf 1826911) (lf 3195157))) (node (node (node (lf 24740957888517) (lf 3342703) (lf 24740957888517) (lf 24740957888517)) (lf 96218610196643) (lf 44535120453641) (lf 1908841)) (node (node (lf 117108257235091) (lf 131956831289446) (lf 117108257235091) (lf 117108257235091)) (lf 59927477723149) (lf 132505178579089) (lf 132507057873125)) (node (lf 87421711769747) (lf 132504104607913) (lf 6107586587) (lf 138554170359994)) (node (lf 87046200935750735069642768) (lf 532527) (lf 122610177982622) (lf 3260709)))) (node (node (node (node (lf 1409392645) (lf 3309885) (lf 1409392645) (lf 1409392645)) (lf 2617548835) (lf 106115288670369) (lf 9445746397716005126304)) (node (node (lf 1433745) (lf 125355600674856) (lf 1433745) (lf 1433745)) (lf 468400752277372936) (lf 745549) (lf 7047028777)) (node (lf 10256777031044749778962) (lf 385067) (lf 46734747664404) (lf 62129856929839)) (node (lf 51131384569877) (lf 106115288719529) (lf 68725987057693) (lf 141304157569248))) (node (node (node (lf 7231862348606289805445) (lf 3195211) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 55528357404707) (lf 11953868503918762827780) (lf 486445941139456036)) (node (node (lf 11879587985) (lf 1736788) (lf 11879587985) (lf 11879587985)) (lf 32438747504683) (lf 7315496973) (lf 7449976939)) (node (lf 18143619751945) (lf 62126769446959) (lf 122610110881991) (lf 62129856946257)) (node (lf 253975) (lf 68723839311931) (lf 123709890928797) (lf 3227913))) (node (node (node (lf 92919001325701) (lf 3318163) (lf 92919001325701) (lf 92919001325701)) (lf 1026913085091496068) (lf 1630279) (lf 495453140528414758)) (node (node (lf 84672462880915) (lf 125357748158536) (lf 84672462880915) (lf 84672462880915)) (lf 1053944579064430763) (lf 62128917192781) (lf 62129722662989)) (node (lf 6789122479188201341064) (lf 106114751783085) (lf 123709622395033) (lf 9445818464107209818288)) (node (lf 53330676293663) (lf 106115557073053) (lf 6510338135) (lf 3277079))) (node (node (node (lf 9887797121271134789636) (lf 94568200896536) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 127005338443943) (lf 468414498119122952) (lf 57731273498665)) (node (lf 117108257235077) (lf 3984766962290204639244) (lf 132506252353681) (lf 130307900350637)) (node (lf 120407060603027) (lf 3691405347) (lf 14832853147) (lf 8389492796)) (node (lf 123705863954589) (lf 483383) (lf 53332689952801) (lf 3227943))))) (node (node (node (node (node (lf 286725) (lf 3309867) (lf 286725) (lf 286725)) (lf 106113677893785) (lf 11732417493144888000542) (lf 53332488618016)) (node (node (lf 95118293049477) (lf 1277980) (lf 95118293049477) (lf 95118293049477)) (lf 127005875364007) (lf 128107668906183) (lf 7047274537)) (node (lf 1237015) (lf 97318390243469) (lf 6107603027) (lf 139104396091597)) (node (lf 981886983952621714) (lf 1499191) (lf 53332555817045) (lf 16980484285))) (node (node (node (lf 2508919334607006007301) (lf 3178821) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 3422871587) (lf 1153027620096901280) (lf 6778806307)) (node (node (lf 2214731785) (lf 100067101294636) (lf 2214731785) (lf 2214731785)) (lf 97318121824393) (lf 1925325) (lf 132506789404841)) (node (lf 118208171548823) (lf 11879702695) (lf 990910679573102740) (lf 7449960495)) (node (lf 103914654638229) (lf 105565532782744) (lf 105180088500219139439820828) (lf 3187075))) (node (node (node (lf 40133852209157) (lf 3178833) (lf 40133852209157) (lf 40133852209157)) (lf 10773096719422698307588) (lf 112713432342661) (lf 130307766132901)) (node (node (lf 1812111379) (lf 1966192) (lf 1812111379) (lf 1812111379)) (lf 10994736874783114616866) (lf 14027432077) (lf 495455339820105770)) (node (lf 17593863929864) (lf 62126769446957) (lf 118761685827734) (lf 508967238012370992)) (node (lf 14966595743) (lf 68723839311917) (lf 121510330736797) (lf 3162383))) (node (node (node (lf 110512261177481) (lf 3178861) (lf 110512261177481) (lf 110512261177481)) (lf 30239724216359) (lf 127008023060679) (lf 128108608413863)) (node (node (lf 15944596496389) (lf 131955623329876) (lf 15944596496389) (lf 15944596496389)) (lf 59926403964965) (lf 62128917192721) (lf 68726792429645)) (node (lf 7969822190145161560200) (lf 106114751766697) (lf 1008925627771322520) (lf 679987)) (node (lf 53328528777233) (lf 4362559543) (lf 6376054815) (lf 3178785)))) (node (node (node (node (lf 1335429) (lf 3326257) (lf 1335429) (lf 1335429)) (lf 123708011454621) (lf 4362477601) (lf 141302345490593)) (node (node (lf 918820095555379332) (lf 131951865233436) (lf 918820095555379332) (lf 918820095555379332)) (lf 26940786663461) (lf 128107668971721) (lf 62129454227497)) (node (lf 30238650343447) (lf 8707709976289488486540) (lf 12470404365078758055954) (lf 139104127590573)) (node (lf 33537051025429) (lf 30239925518358) (lf 51133398294557) (lf 1153060608667254972))) (node (node (node (lf 13221568645) (lf 3162439) (lf 13221568645) (lf 13221568645)) (lf 11208532131) (lf 1613893) (lf 13060772241828668530722)) (node (node (lf 5436088337) (lf 117659287601196) (lf 5436088337) (lf 5436088337)) (lf 6789194545579406164104) (lf 5436448837) (lf 128108474212521)) (node (lf 118209782210711) (lf 16040452263) (lf 1761367) (lf 132507192090799)) (node (lf 8117414157133615939724) (lf 4094124059) (lf 139103322218715) (lf 3260675))) (node (node (node (lf 40134926016521) (lf 3227987) (lf 40134926016521) (lf 40134926016521)) (lf 125905692565667) (lf 125908377247941) (lf 127558718357668)) (node (node (lf 3422740499) (lf 138550679928886) (lf 3422740499) (lf 3422740499)) (lf 129204361732267) (lf 15906611405) (lf 62129722712165)) (node (lf 119307280507029) (lf 62125695639569) (lf 119311441764505) (lf 141303419363537)) (node (lf 999887088878043286) (lf 11658900736126696767516) (lf 8265136760400524181660) (lf 3293455))) (node (node (node (lf 900812294115631236) (lf 3244399) (lf 900812294115631236) (lf 900812294115631236)) (lf 10846928735012546469922) (lf 1646665) (lf 1071984270166769830)) (node (node (lf 10182728842672787832836) (lf 138552827412566) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 59927477755949) (lf 123709085556937) (lf 110016382146554406048989228)) (node (lf 10404368998033204142098) (lf 132504104607917) (lf 6241869851) (lf 2072763)) (node (lf 53330676293657) (lf 4362526767) (lf 123710025162911) (lf 3178789)))) (node (node (node (node (lf 1409359877) (lf 3195197) (lf 1409359877) (lf 1409359877)) (lf 123708011454609) (lf 106115557171361) (lf 9445746397716005191888)) (node (node (lf 385055) (lf 105564391079976) (lf 385055) (lf 385055)) (lf 468400752277372964) (lf 8560262138234951729288) (lf 7584161865)) (node (lf 47832446984211) (lf 3288719399) (lf 51132995510293) (lf 1957999)) (node (lf 51129505521685) (lf 101167352037526) (lf 53332555767837) (lf 141304224686273))) (node (node (node (lf 11074183301) (lf 3293511) (lf 11074183301) (lf 11074183301)) (lf 1351717) (lf 55530236715013) (lf 55531981545509)) (node (node (lf 10805715081) (lf 1523770) (lf 10805715081) (lf 10805715081)) (lf 8560118009301034123400) (lf 7315497029) (lf 1080992019110232232)) (node (lf 18143619768341) (lf 35737416622125) (lf 51682885648406) (lf 131957436268718)) (node (lf 2214846487) (lf 1548349) (lf 139103053766813) (lf 3350935))) (node (node (node (lf 9740205152083120300036) (lf 3162463) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 125905692565637) (lf 954875284611965060) (lf 61029808365639)) (node (node (lf 10134659219) (lf 138551351017536) (lf 10134659219) (lf 10134659219)) (lf 102816082649251) (lf 1712209) (lf 59930565189677)) (node (lf 119309428007061) (lf 91882494582086001678942224) (lf 123709622493385) (lf 9445818464107210014928)) (node (lf 53328528793629) (lf 139101174472891) (lf 53332690034775) (lf 3277077))) (node (node (node (lf 42334217805837) (lf 3252619) (lf 42334217805837) (lf 42334217805837)) (lf 100616656707747) (lf 44535120437257) (lf 62129454243941)) (node (node (lf 117108525670547) (lf 138553901154406) (lf 117108525670547) (lf 117108525670547)) (lf 2213825486369090469900) (lf 132506252353737) (lf 139104396091627)) (node (lf 102815008792731) (lf 132503030800529) (lf 423388948615282714) (lf 2072701)) (node (lf 87046201075363972919820304) (lf 532511) (lf 1843297) (lf 3309861)))) (node (node (node (node (lf 4630618117) (lf 3326269) (lf 4630618117) (lf 4630618117)) (lf 2885984291) (lf 141300197695665) (lf 9445746397715736690848)) (node (node (lf 1433759) (lf 126455112319016) (lf 1433759) (lf 1433759)) (lf 468400752277356552) (lf 876621) (lf 132506789404901)) (node (lf 10256777044239291965458) (lf 385063) (lf 414377900465750036) (lf 7584211047)) (node (lf 3394345040695296950284) (lf 106115288719513) (lf 68725718556749) (lf 141304157569216))) (node (node (node (lf 1122313) (lf 3244363) (lf 1122313) (lf 1122313)) (lf 24741763391493) (lf 11953940561512800755716) (lf 468429893160960036)) (node (node (lf 14027202705) (lf 1753174) (lf 14027202705) (lf 14027202705)) (lf 32438613270563) (lf 3984911095072614285324) (lf 7315742819)) (node (lf 144128933447761928) (lf 35737416605737) (lf 119311441649815) (lf 62129856946225)) (node (lf 6375596055) (lf 33539064438813) (lf 139103322218701) (lf 3326217))) (node (node (node (lf 110511187370117) (lf 3342687) (lf 110511187370117) (lf 110511187370117)) (lf 1026915284316102788) (lf 56630687899719) (lf 468430992672604198)) (node (node (lf 1220629) (lf 126457259802696) (lf 1220629) (lf 1220629)) (lf 1053944579064422562) (lf 53331750395921) (lf 62129722662957)) (node (lf 7969714099905612644488) (lf 132503030849709) (lf 1008925627905638600) (lf 9445818464106941382832)) (node (lf 18143888220177) (lf 139101174472877) (lf 53332690001951) (lf 3326231))) (node (node (node (lf 86321394720901) (lf 1245208) (lf 86321394720901) (lf 86321394720901)) (lf 127005875314855) (lf 468418346611163144) (lf 7584161895)) (node (lf 117108525670533) (lf 97318390292645) (lf 1008921229187940496) (lf 139104127639725)) (node (lf 120409073885339) (lf 3691405331) (lf 1827035) (lf 8389361724)) (node (lf 106113677910169) (lf 483375) (lf 53332555735073) (lf 3309863))))) (node (node (node (node (node (lf 286739) (lf 3178801) (lf 286739) (lf 286739)) (lf 123705863938201) (lf 1581121) (lf 123710025212113)) (node (node (lf 112710479093893) (lf 100066027552796) (lf 112710479093893) (lf 112710479093893)) (lf 819750800968704162) (lf 128106595147913) (lf 57731273269289)) (node (lf 17044108140563) (lf 103915460010125) (lf 5704933395) (lf 139104396091565)) (node (lf 1286173) (lf 3691405335) (lf 68725987057755) (lf 16980353213))) (node (node (node (lf 9463472261) (lf 3195205) (lf 9463472261) (lf 9463472261)) (lf 6644097059) (lf 1153027620096835744) (lf 7181492323)) (node (node (lf 3288473609) (lf 102266124582956) (lf 3288473609) (lf 3288473609)) (lf 128104984289445) (lf 1925339) (lf 128108608430249)) (node (lf 118209782161559) (lf 16040468655) (lf 120960776315028) (lf 7449927727)) (node (lf 103914386137229) (lf 1531963) (lf 105181121531399715726917660) (lf 3195139))) (node (node (node (lf 40134925950981) (lf 3211601) (lf 40134925950981) (lf 40134925950981)) (lf 10773348923200854310916) (lf 125908377215173) (lf 129757943210180)) (node (node (lf 3422724115) (lf 2064508) (lf 3422724115) (lf 3422724115)) (lf 10994736881380318601250) (lf 14832738501) (lf 16040960235)) (node (lf 88520954929301) (lf 62125695672337) (lf 122060220711062) (lf 508966138500743216)) (node (lf 10671579287) (lf 68723839311901) (lf 139103053717661) (lf 3211535))) (node (node (node (lf 110512261243017) (lf 3195245) (lf 110512261243017) (lf 110512261243017)) (lf 56628003282983) (lf 14362935495) (lf 131407143297191)) (node (node (lf 46731190542357) (lf 138552693194836) (lf 46731190542357) (lf 46731190542357)) (lf 33538393350181) (lf 12396644407632368042000) (lf 68726792429613)) (node (lf 1269787) (lf 97318390276241) (lf 1794139) (lf 6577340466)) (node (lf 53330676293661) (lf 4362559535) (lf 12913153249393756520478) (lf 3211553)))) (node (node (node (node (lf 1335443) (lf 3195187) (lf 1335443) (lf 1335443)) (lf 106113677861009) (lf 35738221944865) (lf 141302345474257)) (node (node (lf 918828891648401540) (lf 138548935098396) (lf 918828891648401540) (lf 918828891648401540)) (lf 22542605918217) (lf 8560262142083443769540) (lf 7047258185)) (node (lf 47830836387863) (lf 8707709974640019669132) (lf 1744981) (lf 130307497500845)) (node (lf 51129237069845) (lf 101167352037526) (lf 68725718605853) (lf 909407))) (node (node (node (lf 10000375941) (lf 3211591) (lf 10000375941) (lf 10000375941)) (lf 11476967587) (lf 55530505183301) (lf 1876069)) (node (node (lf 5436219409) (lf 126455380754476) (lf 5436219409) (lf 5436219409)) (lf 8560118009301034123428) (lf 6241787981) (lf 132506789159081)) (node (lf 819742003801809042) (lf 1071953480082866342) (lf 47834326425623) (lf 132507192058031)) (node (lf 8117414155484147122316) (lf 270248416591036442) (lf 123709890977949) (lf 3285391))) (node (node (node (lf 40134926082057) (lf 3277139) (lf 40134926082057) (lf 40134926082057)) (lf 95119098552453) (lf 117111747289221) (lf 129757741613220)) (node (node (lf 5570224147) (lf 117660227125306) (lf 5570224147) (lf 5570224147)) (lf 102815948431523) (lf 14832738445) (lf 68727060930667)) (node (lf 101715631349911) (lf 62126769446929) (lf 123709622509769) (lf 132507191877809)) (node (lf 1318945) (lf 11658900736126696652828) (lf 9298167940976811278492) (lf 3326223))) (node (node (node (lf 1155085) (lf 3285391) (lf 1155085) (lf 1155085)) (lf 10847144907794660253730) (lf 44535120453701) (lf 127558852591782)) (node (node (lf 10182981046450943836164) (lf 126459138850916) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 33538124849165) (lf 132505178579145) (lf 110016824881924623630434348)) (node (lf 10404369013426501156891) (lf 132503030833297) (lf 6376087635) (lf 1925307)) (node (lf 53330676293649) (lf 4362526751) (lf 123160269373654) (lf 3195173)))) (node (node (node (node (lf 2483101701) (lf 3244349) (lf 2483101701) (lf 2483101701)) (lf 7084274890716363292816) (lf 106115557105825) (lf 8302034753247350751392)) (node (node (lf 148437157003280) (lf 109962437656616) (lf 148437157003280) (lf 148437157003280)) (lf 3837138962656239321096) (lf 8560262142083443769480) (lf 7584161833)) (node (lf 47832447049751) (lf 401455) (lf 50583239802948) (lf 62129856929895)) (node (lf 51131384602653) (lf 101167352037526) (lf 68725987057741) (lf 141304224555201))) (node (node (node (lf 13221666949) (lf 3342663) (lf 13221666949) (lf 13221666949)) (lf 24741763391523) (lf 55531042086981) (lf 59930162274341)) (node (node (lf 11879456905) (lf 1572928) (lf 11879456905) (lf 11879456905)) (lf 8560118009301034107016) (lf 5167947789) (lf 1080992018976014504)) (node (lf 13745439023113) (lf 62125695688749) (lf 47834259308566) (lf 131407344877742)) (node (lf 270367) (lf 35738222026797) (lf 123709890928845) (lf 3178761))) (node (node (node (lf 84122371432581) (lf 3211615) (lf 84122371432581) (lf 84122371432581)) (lf 774711505958748292) (lf 1026932878649892996) (lf 61029808136231)) (node (node (lf 10403094675) (lf 116561655005256) (lf 10403094675) (lf 10403094675)) (lf 129205167022243) (lf 53331750395977) (lf 68726792478765)) (node (lf 119309428072601) (lf 91882494649641645491191824) (lf 123709622493337) (lf 9445818464107210014896)) (node (lf 35736342749209) (lf 103916399599773) (lf 6510338139) (lf 3211543))) (node (node (node (lf 9887797112474236461060) (lf 3187075) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 127004935774371) (lf 468418346611163204) (lf 7047274597)) (node (node (lf 86321931657349) (lf 138554572243056) (lf 86321931657349) (lf 86321931657349)) (lf 3984766962290204688420) (lf 123709085524113) (lf 132507057873069)) (node (lf 120407194837147) (lf 132504104607889) (lf 14967087323) (lf 68726792364093)) (node (lf 88521357631641) (lf 3959873583) (lf 53332690051153) (lf 3326245)))) (node (node (node (node (lf 2483200005) (lf 3162431) (lf 2483200005) (lf 2483200005)) (lf 3422855203) (lf 141300197695649) (lf 9445746396616225063072)) (node (node (lf 11678236816) (lf 131952670539816) (lf 11678236816) (lf 11678236816)) (lf 97318121824421) (lf 876635) (lf 128108608659657)) (node (lf 100615582834835) (lf 7449468967) (lf 50583239688212) (lf 62129856897071)) (node (lf 88521223397525) (lf 101717107875993) (lf 51132995575837) (lf 141304157438144))) (node (node (node (lf 13745036271621) (lf 3260747) (lf 13745036271621) (lf 13745036271621)) (lf 55528357437477) (lf 11953940565911115702276) (lf 486444291670442020)) (node (node (lf 7674638256168252833928) (lf 1835104) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 58827831877675) (lf 14027432133) (lf 7315742763)) (node (lf 17593863946260) (lf 26941055115281) (lf 122060287959238) (lf 62129722499121)) (node (lf 778271) (lf 68723570860077) (lf 123709890863261) (lf 3178765))) (node (node (node (lf 110512261111941) (lf 3195235) (lf 110512261111941) (lf 110512261111941)) (lf 1368103) (lf 179226167279687) (lf 495453140528185382)) (node (node (lf 15944596496403) (lf 131954818023496) (lf 15944596496403) (lf 15944596496403)) (lf 1417261) (lf 62128917192777) (lf 68727060930637)) (node (lf 7969822190145161576596) (lf 106114751783081) (lf 1008925627905638552) (lf 9445818463007429755056)) (node (lf 35736342732825) (lf 139101174472861) (lf 6510338079) (lf 3195163))) (node (node (node (lf 95117487743109) (lf 116558433779736) (lf 95117487743109) (lf 95117487743109)) (lf 100617059360931) (lf 468418346611146760) (lf 62129454243913)) (node (lf 702645114753925252) (lf 97318390292621) (lf 1080978823225868432) (lf 139104396091621)) (node (lf 102815008776339) (lf 3959840803) (lf 14967070875) (lf 68726725247036)) (node (lf 123705863954585) (lf 483359) (lf 53332622934096) (lf 3326247))))) (node (node (node (node (node (lf 141839281831940) (lf 3211569) (lf 141839281831940) (lf 141839281831940)) (lf 106113677893777) (lf 4362575921) (lf 141302345490641)) (node (node (lf 112711552966797) (lf 109961632350236) (lf 112711552966797) (lf 112711552966797)) (lf 1035923583082487970) (lf 128107668906181) (lf 7584161893)) (node (lf 30238247673875) (lf 6936768500368374268044) (lf 6107619411) (lf 132507057627309)) (node (lf 18143888236565) (lf 30239992635415) (lf 53332555816989) (lf 141304224653501))) (node (node (node (lf 10000343173) (lf 3227973) (lf 10000343173) (lf 10000343173)) (lf 6644129827) (lf 1153027619828400288) (lf 6913024035)) (node (node (lf 5435957257) (lf 105564659515436) (lf 5435957257) (lf 5435957257)) (lf 128105521160357) (lf 15705260236) (lf 132506789388489)) (node (lf 100615985488019) (lf 11745452199) (lf 118761551593620) (lf 13503521126143666995246)) (node (lf 6936696433977169445004) (lf 4094124083) (lf 105181121517887267174711324) (lf 3227907))) (node (node (node (lf 22541666230281) (lf 3244369) (lf 22541666230281) (lf 22541666230281)) (lf 95119098552483) (lf 117111478853765) (lf 129757943210148)) (node (node (lf 5570207763) (lf 102266795671606) (lf 5570207763) (lf 5570207763)) (lf 96218878664867) (lf 15906480325) (lf 1941739)) (node (lf 84122774184073) (lf 35737416572945) (lf 123709622509781) (lf 132507192107217)) (node (lf 14966579355) (lf 68723570745373) (lf 139103053652125) (lf 3244303))) (node (node (node (lf 756688309946753156) (lf 3309933) (lf 756688309946753156) (lf 756688309946753156)) (lf 56628540153895) (lf 15436677319) (lf 130857454854342)) (node (node (lf 46730922074117) (lf 125358687682646) (lf 46730922074117) (lf 46730922074117)) (lf 59926672416805) (lf 12396716465226405969936) (lf 59930162339885)) (node (lf 50031738724379) (lf 132503030833321) (lf 6376104027) (lf 2072811)) (node (lf 35736342700049) (lf 4362559519) (lf 123710025195735) (lf 3293473)))) (node (node (node (node (lf 10872832132) (lf 3309875) (lf 10872832132) (lf 10872832132)) (lf 123705863905425) (lf 35738154827808) (lf 123709622460577)) (node (node (lf 918828892453707908) (lf 1376296) (lf 918828892453707908) (lf 918828892453707908)) (lf 26940786663433) (lf 7969930299079227113608) (lf 7047258153)) (node (lf 47832447000599) (lf 8707709976289488437388) (lf 51132995624981) (lf 139104127393965)) (node (lf 51131384569883) (lf 12349530278) (lf 53332555767885) (lf 901214))) (node (node (node (lf 11074117765) (lf 3227975) (lf 11074117765) (lf 11074117765)) (lf 11476983971) (lf 55531042054213) (lf 59930162520133)) (node (node (lf 2951695242168969035784) (lf 131952938975276) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 8560081976655523119240) (lf 7315529805) (lf 1080992019110461640)) (node (lf 963857191877664914) (lf 1450033) (lf 52232641372183) (lf 131407411994799)) (node (lf 8117414157133615890572) (lf 12550758555) (lf 139103053766869) (lf 3293443))) (node (node (node (lf 9740061028098951421956) (lf 3342675) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 125905692598437) (lf 125907840311429) (lf 1062977070777794724)) (node (node (lf 5570256915) (lf 131953878499386) (lf 5570256915) (lf 5570256915)) (lf 129204227498147) (lf 15906480269) (lf 62129722712109)) (node (lf 119307817394327) (lf 91880723694654925561987088) (lf 123709622509721) (lf 141303419314385)) (node (lf 18144022470681) (lf 106115557187757) (lf 9298154428528259072156) (lf 3178773))) (node (node (node (lf 24740957921293) (lf 3309935) (lf 24740957921293) (lf 24740957921293)) (lf 10847144912193109418018) (lf 40136939708425) (lf 130857387475110)) (node (node (lf 86321931657363) (lf 131956697071716) (lf 86321931657363) (lf 86321931657363)) (lf 59927477723173) (lf 132506252353741) (lf 110016824868412175078228012)) (node (lf 10404369013426501148690) (lf 106114751733905) (lf 6376087579) (lf 1794235)) (node (lf 87045020344130017658339344) (lf 532535) (lf 123160269373598) (lf 3227941)))) (node (node (node (node (lf 4630585349) (lf 3277117) (lf 4630585349) (lf 4630585349)) (lf 1335331) (lf 141300197728433) (lf 9445746397716005191840)) (node (node (lf 1302673) (lf 117659019165736) (lf 1302673) (lf 1302673)) (lf 468396903785332744) (lf 8560262142083443753096) (lf 62129453998121)) (node (lf 10256632915856673923090) (lf 7449485359) (lf 50583239802900) (lf 7584211051)) (node (lf 33537050976269) (lf 12282282134) (lf 53332555702301) (lf 141303419248833))) (node (node (node (lf 13221798021) (lf 3162443) (lf 13221798021) (lf 13221798021)) (lf 55528088969251) (lf 55531042021381) (lf 486445941139456068)) (node (node (lf 14026940553) (lf 1638472) (lf 14026940553) (lf 14026940553)) (lf 1400875) (lf 7315628109) (lf 1925227)) (node (lf 18143619768329) (lf 62125695688745) (lf 51682885550102) (lf 1974385)) (node (lf 253979) (lf 35738222026781) (lf 139103322218709) (lf 3211529))) (node (node (node (lf 92918464454789) (lf 3277151) (lf 92918464454789) (lf 92918464454789)) (lf 1026915284316102818) (lf 1026937276964839556) (lf 495453140528414790)) (node (node (lf 10403111059) (lf 117661166649416) (lf 10403111059) (lf 10403111059)) (lf 1053937981860438178) (lf 62127843418185) (lf 68727060930661)) (node (lf 119309428007049) (lf 97318524526761) (lf 119311307448473) (lf 8892402629997261095088)) (node (lf 53328528793625) (lf 139100906021021) (lf 53332690034719) (lf 3227927))) (node (node (node (lf 9887797121270329483268) (lf 3219847) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 100617059377319) (lf 360328107062231048) (lf 57731273498697)) (node (lf 117108525703317) (lf 3984712917445207425036) (lf 132505178546321) (lf 139104127639781)) (node (lf 102814874558611) (lf 3959873587) (lf 1810651) (lf 8389492828)) (node (lf 106113677910173) (lf 3959873567) (lf 53332690051105) (lf 3211559)))) (node (node (node (node (lf 4630683653) (lf 3277119) (lf 4630683653) (lf 4630683653)) (lf 6644080675) (lf 869298094524989600) (lf 6913040483)) (node (node (lf 1187857) (lf 138549740404776) (lf 1187857) (lf 1187857)) (lf 101716168335525) (lf 181426532859980) (lf 128108608659625)) (node (lf 118207768879251) (lf 909359) (lf 119311307415701) (lf 7584210991)) (node (lf 88521223397517) (lf 106115288604825) (lf 68725718556701) (lf 141303352131776))) (node (node (node (lf 22541129293829) (lf 3293515) (lf 22541129293829) (lf 22541129293829)) (lf 55528088969221) (lf 117111747322053) (lf 486445941139210276)) (node (node (lf 1204243) (lf 1867876) (lf 1204243) (lf 1204243)) (lf 58827831861283) (lf 14832771277) (lf 7449960547)) (node (lf 13745371906056) (lf 62125695672361) (lf 999917878962077846) (lf 508967238281003088)) (node (lf 10805829787) (lf 68723570860061) (lf 139103322218653) (lf 3195149))) (node (node (node (lf 92919001391241) (lf 3228003) (lf 92919001391241) (lf 92919001391241)) (lf 30239321546787) (lf 179227241021511) (lf 495452590436827174)) (node (node (lf 46730922074131) (lf 138551887888456) (lf 46730922074131) (lf 46730922074131)) (lf 26941055131685) (lf 53331750363153) (lf 68727060930605)) (node (lf 7969822186296669536392) (lf 132503030849705) (lf 977398781112287384) (lf 811091)) (node (lf 53328528777241) (lf 139100905906333) (lf 6376087639) (lf 3277083))) (node (node (node (lf 95118293082253) (lf 117657945423896) (lf 95118293082253) (lf 95118293082253)) (lf 127005338427555) (lf 128107132035271) (lf 62129454243881)) (node (lf 954846693886673028) (lf 95119232770189) (lf 1080987069898653840) (lf 132507057823949)) (node (lf 981871590655615122) (lf 3959840787) (lf 1794203) (lf 17249050845)) (node (lf 123708011454623) (lf 450607) (lf 53332622934048) (lf 3195179))))))
set_option maxRecDepth 524288 in
private def p2477558 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1f4643b87d08f7f21dc3df47c390ea1f0a40ec8751039212e43a8852905721d4415462b90c218aa41fc85f0c55203e42e862a8a17212c285480d909e142a3e5c84d0a15127e41f849e8703203c1c047c7901a0e0204ac7cb01291f0e3e180948f5f1f1c04a40078f5e001a3d5c7ab000d29461ce8a50921b19e448646498d3e19224c9c5571325263633a898c92b31aa44ac49458732251249ec6a7127903560d080d495471c6c550c61f0cb12a7e2318666953b14040878532943b118c50e47c98f9202524c5c00713161f5254cc741066e2a6254dc5050ec92a663c78741037a0d2c40fc81f08052a5e087838a952b09e41964925893e249442a47a58f4a001a549c05705552a463648a86951f099c14b4a8d8d1e1a544774a8b814e0a6a544c73f0e8a1c5c1a58926859f0b3c1844a878b221dda542c42f0c7d2a0e1d1838e95031d8431c4a7f82520e421b6c36d06b6027253ec16b075921a616782309073127c393883910ee21a253dc55909e6185253cc05f147e058c266802d011d29de2e8853c94eb04ac1c84a73899613341854a71824a14fa537c06502c529b6380864e88530e842144a6b8bc6177c4934a6994ae14523f1c7e30129299e08189b694cb02540f787e38f8621d43f14a638e0219223f6c7f710ee1fb2530c7a31045207e40f80948f9321b43e44a5f8742107a52ec1cd0849173e0c285ce94b70e7c2144a598a02145252bc75f0a2218ea324c24f0c9129562c0877a94a7040c4bf4a5187220e3c090895a949f09dc1c74a4d8eb61d7426586c5094d292e2ba853c9493131425f848c948f1c4c48e4a4593221d6246dc8db0d321a0444d48db91b622524a1c36f1285290e09281609483140422d8534947f017c05e4a3d88b228ee2808534947313743a24a378d4e191251ac103146717442a04a31848e0b341834a2f859a08c22e9c5070ba614c23d0c8750f42001a413c873104d28b6087813e945701941594a29820e04fa3dcc8730f71289e1cc8948944b0d8c2104a238b321dea420c841093d288612e8396943f137c23d4a1d80ca124a50dc6250c4e241250cc5910a2d285e01d8a0e942b042c08387a893cb10bc4f24a1389ba11f2508c2610cb5283e12e8298941b116c32d4a0b86d20d6404e4805869e201404a4a0983be180a3e2c7c50129281e25e875c940b116c501c61f0cad280619d840e93ff14840a9852893fb071c0c149fb810e0c324fcc095108621d43e149f7823e03624fac27b071d27ce0f2840e93e3140428b49ef899219324f6c69b0c8d27ae07289d693d3137430149e782520e4a41dc83b093d279630f863693c704942a149e1885e1a2431f49b981ae26e24efc59313b5277631d875f0a31276e217851c93b304941c849d783be2756026814293a71aac32349d1824a273e1ce8390939b1a7c32349cb86e21d724e4c6ad0eb925962ac8964938f110c01684d0938b09cc1c749c3889619324e0c23b053520f642887ad893e1eb441e49bf84ba196a4dec087061d26ee21f85490a4126e60e28182936f013409f49998d3e26624dac69709ba11ea4d9c125072526c6231869d0cd926be33c8267052526b61338685052d20de4c2825b898a258a12bc4d909c6127c03a883710ea1ef20bfc2570016096a06ac0d50af205fa4d5c20d06de0e7c213481f8f9221b440f49a98dae1de24d3c44b0a412696222869d0c95268e12884510c9526863798752933f1ca4333499d824202724cdc6c90eed2666124864686bf0d7c04e49978de219124cac0f90a4d264e02d8447092526461ba8361013902e605c832501391e8e3d18837093d263e0928950931b187c31c498b90ee1e924c4c4e30e89261e23486a508c926163c589838de61c0c4b0428d851a08641354981838e15f42f7497f8a0214ca4bec479014e11d24bdc7630a3125e61958325056525ae1b1896a92ef0d7420f49758e361cfa4b9c17701b125c641c849e92df05cc0e5496d8ed61e624b5c247055525a62c8851c92cf0d5c04e496589d618724b1c76712c31da4253495f856608ac15a495d8b22180a4adc277013925661b3824f0569255e12482b092ab09ec158483190da20c24a9c92f117525462318542929f1b943bc494d888a192a4a5c2730555252613b838c928f09cc1c6494586ba09dc159494386ba02724a0c6db0e8924fe24a8493097a115a49ec70106d613cc3cb875c91a3118c33647dd90ee1f72453c8a706c60d9c46848a7914e0dc4457493b8aae03c40af49398b2614723ffc8770ffd24de1cf88b4926b13cc24a49338c3e19d431d4931888a1912497c5010a3120064368800925b0dc43aa492b917e1a9c461492986e21d6a493c095093e1f14492c8771071248e2c981e50bfd24862ec85fe923f0774207491d8ba21e3a48dc2670cb124660788524922f167c3bd48db8d06236a3dac09500a61f0c43a87b4922b19643b0838a922701fc18747cd906a1ece04a87b30f9924462cc85fe921f10ac28c42db861e0c2c11682da921b187c485c23d0c711ea600380950f4a21dc3e247a7800e1ea43d349098b5e170425349078b76129a482c007093e1e9c439883a8f63001c3d987b086a702541a988058f8621d44024903841207e404e490187b2082c21248ff8d4609ec15948fd845a003a47dc2690e3a196247cc4d90b2e180a47bc4450a41) (q (ReplayFast.packedGroup 6 0x18e421a842f0c422cfa1ddc33d05350ae615c83b311862d6c44183e9116a0f6c4508b3b117e2bac4b18a37116e27ac45e84ef0c3218742e8855f0f1e17ac3898a4485731e2c36488c30e0a2bac45082b907762cee5b28b1b07fa08f44ee83fb086a1f1459d8b6296cb011c0ed814296c708f431c806f0c422d864278b5f87f61f12435c709094d0dde56588ee85730ff411e89dd131a18e421a84370ebe188c310851705720ddc3c783f907f61c9c43588710ff21ecc137833d05250ae62c18adb109e21043e287c106620ae403a82f695d7230c37e88be8123024406d80e511062bac5adc3dd16430fa445a4aeb8f1606bc267896281231a541fd809107fa1f1457583e916b622d41ed83dd1142220c19f8b2096b71e2c36488b516be2c5e197842495d71a541fd83fd01221f145868b1703d6077c5758b5b11052bae3c586c915d60cbc21288b496432c6c5908b5f8f6621243e287450e822d04272871713aa213c58d8b2496b70ecc1ee8b5b11692d76081839096b70d245acc1eb081d2b1e56388a0963f2c7c4594b5788020ffc3e24b5584be0de41c5813505312d4e11b863896a306e409e4b4f808e079c0a14b1f963e21ea5a6c1e30c052c8e3a28aeb09c61f121bbcb230a2e16941bb4b4b8526005414c4b498f4a1e9c3e2871910752d1e0268296968b160c2ff4b438c4e196a2ebc5d70bfd2d0625684ab0a392cfe42087a30f62208c428c37d10ba10ea426c4b30a39203e19b804d09ba0a6418e87428ddf0104010829a8b4b145c258851886ef1eb442885a48123011c0a180ab015204fc04886950e8a0a643a1829b0d721c6c10c86ef0ec60ddc1bf851904de00843d287f68ddf08644078b3d109a18cc3d280210476147425b86ee967b1fdc1fc826e901f086428281070a321d941378635101e1fda59dc6d3109d2c6e28181670b162c8c2b94b199646179258bc143008227543e188230f8a1a5458d83f9163227c458b892e96730cbc1494b378f861f2441187d908760004020811b027d2c7e58f8b308f2b1e5445e4b3390aa1792598c3f911612c7e1f48b1e96531d9c2534b238a06159c28b4b1b961a2c6a58fc383163e22d43ca8793117a230c1fe869507f62ccc06d80e511060f740d7806d16461f140f48b28964722f406d83dd0352059459a8b231662228259ac5030b0617542b94b3387f61a5445e83fd161a2b6c3e28b2311422cc444189eb03be164c4f88b18966322f41ee87670ed2129c2548087109e06ac38b898113721e3c2a08b2f8bb222ea4c5c98b02352cb63e187c510461e9428285170a3212c421d4b258fc607ca58fc383164a22d43ca8793117a158c2ae88c307fa11ac295869507f62c6406d80e501be039c44183dd035e01b459487c50f4a2c9c45f8b1f11420cfc11a829304ba0984595c9b111812ca6023834b09c602ba593c37d164d2c6609e8143161a2b6c02087c50f92209458d87d91632046a592c8b50f2a1e4c45e85631186077c0eb81e90d2a220c1fd87c5164a037c07381390f4a0df459388bf163e228419f823505352c9e11b862314ae1d92592cb0d163622fc58f88a116470cfc5758b218d9e1b844274aeb8e8a1d0426c8aea96372c6c3b1837d06fe146421b87a4963f1d9c3858769094e110404386450916134258dc633161e2c6c4ee4633846e08fc3d285050eca18cc28c4b1d961e18fc58dc435109d2c6628285170a322c5e2c7843a962b1b6441d4b1387b6108a588c71b0f1d2c3e36586210c712c3628185830a2d2c2e38b86cb0e8128de2208a369613110434e8644960f00ec0a14b0583ae04f2581c25d1603040c1cb4aff88b21c4c3334afd87e20fcc3d74afb89ce1e8c42146f78e121bdc2534af981ca164c28b4af78cce19b457ac32b0e652bce1ee81ae95e30cfc36d8a3895df10bc31d4aed89be135456e4aeb8e2e213a574c45908e92b9e3d7882f08bd2b96133867915c7187c32d4ae187b62b7e382878a95bb17542ee892695b7011c56cc1e902852b5e0f480ae95ab013434b829a95a7050c09e804714292b4615d862704512b3e0208296959b141408380d080df0cf403782f895971c0c2534ac98a0a145a563c70f0df6129a562c6db13c12b0e04a886f0e4d2b0626c8926936b01344da4abf81d201c421880450476008a55ec4310a392aee19f874495732854131833105312ade12f8235052d2ad63e6846095670d0c3a24ab18c96191c2638452955f01bc26f80ae955b08f414d433986721b34493496786ca259a555c2cd048e2aa61398230954f017c04e4aa5879e0e6c20f8a0b02420e424fbc363073e107a4b8c36b0f2e109243bc76d094d21d607889f690e721b4539830b099214a2436c4cb098e14a2432c281001d015e02b80bc90b30f3c1ac836910b12186310876490bf17542ec88410f5a1f2c3d8885d8c461d9242cc09d10a705cc1d848218dea129a40dc8211035202e410880a8ffb20843fe47f590421fd23f4c8210fd11f8641087e08fb720843ed47c190421f023ddc8210f75127e42c849e812b216404a400790b2001a3f3c8590fcd20ce42c88328f5721b43d547f190da1fc241fc873107d142e439850a8ff321cc3fc47ef90e61fba3ebc8730fad20be439882e8f8f21dc3e3480f90ee203a427c87712e11e9643b87a4909b21dc432482590ee2092409c8771025) (ReplayFast.packedGroup 6 0x1dea1fac6df0ef10f9e44183d911410f9627181e912b90eae2c885010bb2286429981330bfd05d638d87410516196203ac8b300ea2ddc45c887b0d2a1a6433888c302ea0ecc5aa83e5164105d634a86830d321a3c3388b2102ea22fc1d583e58ef222dc45e86c909e61e5c3a98a470c310eae1de88a1116e24f445e4175916e23045aa88bf150e1f944418591077a22841b5817507561bac25984af0a3a29642fe80db117617440d781a907f226c423185450106035c43288b082cf059c59a42e38f661ba436a858910810b2e1de877a83e71c4c3c7407580ea22ca0d8c369122505ae310890a80eb21ec45c8b7702d610143f281b10ef6220c2c888bd0596230c03a88a107b225c203ac77b0b3616242c887790fca1b9436a81f301be039c03a42cb8ef6166c2c487790d9a1e620d8cb77059605ac1d983bd114206c4461836b084906c65c483bd11420ecc17187750d9a1b5c0d88424860700cc00741b187f60cbc50581b10606140c28a8517003e037c3e087e9009a1f144128b8086070fec319892701be039c3f442e387660ef445087e511060b8c45e8b890eee162418187171512210406d80df01ce1ec40d781a9042e020c007817114162402181cb170e810b8e5c488a10b221ddc36686d7101e036c06f80e7035e06a40418425065e282c17e830302e2003c10b87a104621fac12e8245052505ae45c8b970fca1dec3bc88b50b12166c5c683e507ce1f1449387dd0d761af453e80df01ce05ac5b587a4837706cc0dd85fe836f0df442e4075907601d4023833d16dd01d60db807483e720ec1fa81f30152011c5b6829b027e0b8c11d8b670f4d2e8e1bf8a9a863b0c7418b82928fcb0efc48b41f3909e0fd43f281b503e52e863108636973f26dc0d989d4973b1d7c32d47e9808e0d2c3e0cb6d0e330a6c17ac7a105e90aee19b8718836f20ec3e080df01ce1e9c1be82bb036e0eb23e0c1b507e901d642087e90f8220ec3d981f306620fd406f80e700ea1e9a1fac143027a27541fa4b9b85262e6612e838e972b20ec5bdc6230f4d2dae1be83ac94fb1ebc3e487df14fa14643b2837d06fe1e9c02086ef0816050a53ec7630a0a29f2165c2cb11652d562c8877a967b0e2414c4b37909e2d5a4e0c2810cd10b2e165887a893710dc11f89dc852b09bc14a42cb96ee22e4165849b0ef6230c2c888bd0f2e2c8224dc2cb07720ef45cb88a111861e5c1b588bd0b220ff43bb83ab02ea126c25984af0a3a180c06f80e703d204e4404c3fb0f8a02543d2880906aa2db224dc6eb1082126c06f80e71729126e1fe8adb16c105d636483fd0b220efc44183bd11420ecc35b849b0d721aec36883fb0f1e22fc2ec83f9074e1d9428289c101b606bc0d4807f0106021c253817902ea003c04e824b058e0c224e0c51d15b62cda165cb8905961de43bd86cd0b121e66420863301be039c5b5463387f6213c59e89c085972dec2028b890ee60ecc1df88830c660b2c36b87750f320fec5aa80db01be039c0d4816516d620d441488410a0615cc28a85e10bbe10ec0268b99069613843a1847b0e3611825ccc3f90f922c943ec8b7f823605025b5c3fb0f620ff43d9804706962db25aac5170a3a0ff45bf85030a0a249c0548841008e1bbc5b687b08f331cdc397c5f30f310b2e31983bf11060ef445083b316f62e243bb858910762a2406d80df01ce143c0d781a90f4e01fc0418087042e0df45aa800f0eca22c40bc81711436129c505809d11820b2c3978b6a95131ddc2c48591171227045c28a888c670efc5bd840517121b343bb859107f61c5c3a0878f069606f41fc83a90f5e18cc36180df01ce18a43d34b7b96f622d25cbc3b911692e5659387b0972720241aa46eb8dd6219e24f886687570eac59a4b378f5e2cdc3eb811b136d2d9e1bf8b66972302a40a14b8f8a0614524e0c3fd16c118ce59287c50f5e275409e8143104a1f5c0208633165a10ec00289c08c6718843198638971b0d1c0f3840e97170cbc3a045a383ae042c0a043f7907a168a1fac04110821e8c3ed882308761464497850507ea06e408d43f5808e0fdc1fa8926967b011c1a5814316da0a6405587430e362cf25c1c04d08f52a263bb858917122a22407cadb1706075c4074b898b362e1e36e8776970b0d2c0558744901f147458689270f460cdc407882317012d5612f8b5507160cdc1a581b9124d2dfe28b8b7f0a0629825c1cb0d14c22dfa5c0c6ef08752dfe4ea81430a3a010421d4a8987f627540a183fd008e0ae45444b538c462d4a5bec69d0c8d2dee1dc834907ce103c0f383e50ef21dec36e86cd16f31624493490f81b6243a5bbc091111d2dd638a8656938324bc08d44b98082270217ac7eb04890bce0f387ae846b117432d4075846a0aec17a82f3097201d25b9c041047e0a6a5b8c08300712dbe3d38b6d8536086414c4b6b85060cb258fc26f053118ce11b8b1f0c65024604888c496d3021c26847198e321d0258ecb0f163a1b644274b6781920eb25b1c0df020a04f25adca2105312cee36c86cb0c6a21043d8850501be146258fc37f0f4d29163a08745063a0ae64fc84e4812322e443d8b1f1166024415c868f0d321a0c57588bf116e2304584896286ef21ac1bb42b9857203945228b5b1105291607380df0f161b244618aeb0de61c0c38284a71142159411e863f14ae))) (q (q (ReplayFast.packedGroup 6 0x5d2679c30b060e1b2452fc2330c7125b616683d5076205cc5058a5f059a0f541d881730ede21dc0438a0b084a0c2c1838cdf12da131c1158cf3072e151c0e24c659182230c63288be99f3092c44c830c99ef230c1a4888e99eb0db466f49c384961c344e148f190f6230c45b8ad5111d226637c889891db1dbc44dc08710ed226638684a68ce719cc44c88ed0cfe23ba44cc6790d1623c2339c899113a19cc44d4cf38a4206842934cf18dae18fa677c43f0b86148250fc04b143d33b6342826708b6196c32e875f0f1a14c2675c0e709352b2606f8ac899d30d2c19b8adc99cf1ce438f86030bfa07a456e4ce58baa1e3c39c85fc99c7107403a4ce18f4a1fdc137425784ae0bda545c0ad1515337e410830a99bb1a3466dc42f18813366041830e99af0c7c3c74cd5808e0502669c6f10c8d33461648306999f03040a04ccd8de6129a665c14102863326060811a998f310c3bc877b0dc616144934cc5809a0502661c05119831eec41a47e387360e420f8c7e303e128be1238a2e955b1a44556412d8a7a2f340e48c7d001204b2410c707104132fe3438742997b011c6044cbb8092287a549c0df15252fa61a68be882eb19fc0ba4af18d2e2bc265cc399192d2abe0f18aae996f15444c74029873200a260ec3bf14452f7619b8bdc940b19cc5024c178e0e3072568c69d182d2b361be8ad095270dec56642cf8df20b3a1b2c3651525279633b89e498ef1aac63b4c6d8d5631b251bc6ff146d06c61ec81b098431a846104c238dfa308a570c79315c132d63b68c46859f092c1674b758a0614143d88b74845f08bc1434b75906a210422e8b74996719fc1a4829295df187c33b8aee816702cc0354cb1888a149a657cc6f117532b633e845b178b2f1429a4cab84f601a2549c24d1525120e2a284830a81234613d86a511a12dae2ec85d516d532a636d83350e81329e2228ca58d561912651c0f3001d328636b86db19362312034c69f0cd900a64a2827706ba01a401482ac80d302640348944993f29d404e4c9d87ba171c3c54c9b87b6228264cc6db18c928961ed8a24992f1084211835d1835325607289de992709d43344ae38cee2b8a648c1290a89323e26f81ed0c05323626f860099170f540bb81ac941b19dc30f8a0c991310b42198904990f040c51d4c858e2a320e15e86c2990322241ec88aa98ff170c2d884a698fb149c29284c508a931ee0ef85990c0531e612682b4973b2e7429a4c7780ba11242484c75918a0ef445041c581ae0712639c6d70e8131c62318a9f148e14f2637c71b10c931b602e8c6b84a20ad2634c3c3129d15be2b7816e98cf1b5c632c61f0ce618e2631c6d7150d318662d809c98bf0ecc3bc4c5d8c3e19cc32c4c5b824e0e4262cc0650569315e03182b4906f1bf441b864c838b07140974c558cd2120c3374c5381ee155c2914c5185020e4a627c06b02c131360ae802702c1115e01584569897167c4f840b5855a02d41584c4984a209240074c478ede129a4f7c4cf13dd31163438b730dae2c3c31f829b0eee12c421c8047104620943d188450b0a1392621c6d10ef1310628c875f0c6d30fe2c385d50bfd30f626e85fc972b18845ca4c3b8e36196261cc36f06ba02741cac121072930de08e893a986b04942a58542986716343bd4c31832206643014c2f8b0e17542fe4c2d8f42208c21c4955873a255209dc03b027530ae07c800e98530e740908160984f058c0e0815e984b1fe43d74c238d36191260dc207183530863948a9e983f1ca43344c1d86ce26f260dc1f7013930662a4853c982f26c43e08a9e982b029405387449827029c051860098232e742984c0f86ce1d52606c6d50ef10ce61a686dd0671302e22d8536981307a40a04c0784c6097c3d44c05820611642a14c038da208dc4824c01821e29025ffc13f17fb037c07387a4967b2cf40a04bfb92260e2a5fcc5850ef52fde3bd8779096e161441d4bf5839a107a5f9c1ed124d2fc61a381ed081d197e12e865e97df0fc45f6c3f3124d2f7633f8bdc97d71b343bc4be986721de25f3c71f0e2e249a5f2c4dd0cfa25d25f1c0f301f6003a5f0c1df12212f7e12e865c97b7012c2708bda97bb1c743a141178182045a5edc67d08b611ea5ecc50917af1f5c08b4bd58ce61c6c5014aa38ce62a8a502c71b14092f4e215863697a30a041cb4bcf89ba18025e6c5430a7a0724069812c9797116c32e4bbf977e19125e4c5010a612c563658b148197032c08b4bc7820614fa5e2c75f0cad2f0e07c85270056057a2d7c5af0a492b062718ac0864b1d743a983250e692f0622c8536977f00dc2294bbd88b6195a5ddc4dd0d2e1d0a5dac6db0e81260e4c18bb497730cfc56a4bb7838617c2483c78b0ed21d9c4834bb58f162ece3b3890897631bf441b8644975f0d2456a4bad809a11f25d5c38b0f5606e43ec811897530ee44594ba78f4a2e96416845c96df13b4268435f86e60d7a5b5c45d16cf20bc41d4b218cb2195c1328b20946b04f451a85fe96431f3422e4b178a42149401a845495ff149c262852495130104071814294fb0e6c1c78391050626720b5c6d302d525c6283850912090b5616a8230927b043408487a892270de41bd87a4920317642fe48658bb21e3a42ec53115fe1e3a407c33d14291fa6372890a8f830cac14247998c6e1d7c28a46338b12) (ReplayFast.packedGroup 6 0xac45a483383c63232015c02b1179032e41987fa805719441c18131005611ac2a88557117622e42ec8501167225fc22f882d106a1f6c0658d6f03b207b41f88ae69adf17fc6918583109d032e43286bf07e6032c3b24b398bb22f22015c02b02f227ce4628883089b16641ebc3c50ef50d361e0833b13e500ae0aa81790056194446288b90a9622ec2ec886519ae0fcc1d7877b0ef216142ca86b9124e0d346bc43af807210246b780b981ee35dc05c876d0ede14a4007844d094d05e63b58154805700ac0bc83b31afd05e61eb815587d222ca0a9c5ef0a8902160bb800e805714342ad81250056054c07780f518a2003a015cd7d02aa055c0bc8d830a1a156c0928bd1005500e646283c3114100ae6bf850d1aee156c092888f0eda1dbc45b800f118a129c34c83c3010a22840d781a7098a0ebc01c8397005608cc12e8b3882f314342ad812517a235f40aa850d0ab604946c4876701b205e40b884a70b8e06bc0408d7501390ed645983b5114136266be8155001e1da43b384a70b8e02140d74d87885e29a44ed4d8583b217fa6c1cd7f1b032ea44624d7f96aa23126bec50d1af727642ad47cf8f421f3a6bcccd710721e3a6afc0ef1abd35de08e89729aeb0a0c1cb430782520c1c06c4d7388f225f40274bc3824a152c5e1800e9ae3118423c4d6f8b0217fa6b6c0f500aa08040ad499588a226526b5c3750eb935a622882530c99359e10681fb01393596269847c981f1a8c6074b7181ea2dc2553c15d02c6048c5534d63840202726b0c5b11a8923fe1af88fe9abf03d40074d5d850219b24abc27312ad356e02a81629aaf01846ab4d5980c202726abc20102c535561a48bba9aa70e7413d8392930f19bc4c386689a9f353c477868d11b9354625884749a9f1a4c34388d89a4314344848d209a9b35143254cef8a9233ba6a5c6990d1e23626a4c4b30b2a1dda6a3c4e70bf9351622584a69a87077c0a1470d88961c343274d4181a603f269fc281071d34f608181409a77111c2914d398e0613b43a94d378372050269ac24f0c9534ce12e838c9a6310ac23e412d825a150a539c349081d26063808930860f26042a0402b810e0c1c5398033035d009e12682af0056009c2914d2f88861232696c521006a149257bc76715ed02de05b80bb056534ae20e83909a53152447b4d278d1618e2692c4450a45348e2ff84ad0c0134864728c7f1119347e38b86c29a3b029c3a1434d83da0d342074d1b89c62d3268cc25d1a2f040c1c64d158f6220d23f9c5810eed001e00387f30485344e22d85309a231b742d0877c8fa71f4c0764d0f833206442ff4d0d89c6078c3004d0b984a09ba684c6230451341e08185369a0b1664681c3c70ef533fe08e839299fb07b43d94cf98dca2632296c7650a5a196a5fac5d917ea17fa679c1030a8932de1de8778992f03041c54c678682249a632c37b020e0e2a5a4c3d1192d23b6527809c912322fc347888e90a705240978cff090d052662283d5059a23b465a885311261dbc67c8891059a0f543b788ed19f2214c6798cb5112619cc0a4832f11860f54119830d0d92230438d87409123230c45f8c67118105261ea82cd11da32d444888531126128c3988c4501720c1c539822b071e0e5c1968149035e240c166830b0d921ddc45e859111710526005800d029203fa449c36d0e0e0c2a448ccb507aa1dbc16688ed19f2224442c830b060e1b24383823318c922465a483d5059a23b41d8817319e6224c1f78890969332dc5a48cb507aa0b344768cfd061532de5a48cb507aa0b344768cb7061a33f638388c2996f0cbc1ea876f059a23b467c8233196d2d2616688ed19fa2d24680c3ef116133f61ea876f059a23b467c88b5069232de45f88c1135e22c25a4c3d504660c1c42c88b495071a2c11f843719e125961ea876f059a23b467c88be829b16245a4412f829a0f541668853025e0db405c876f11da33e41408cff145e31143b988bf118622e436b879b0eee2a1c43b838f0b0222f41d1820512c905361ea82cd10a604bc1b68281046202e43b788ed19f208cc62288bf19fa230a097c28119fe28bc097814d08ca2f441c781250745053609782cd11da0f543b78281145e337c67c86b50cd904be1408a2f19fe04bc65b8a82825f340416683d510a60a040068bd1071e05340974d01859a0f543b78d0114e621da680c3d5001623b405c800d035e03fc1408bd102920e3a67fca2f111e33fc16688ed07aa1dbc67c80b9188a2164183823306161b2420282dd074a061445f88b90d161ddc3bc85890b360f2440b8b0f0f5933fe1ea876f059a21644768cdf118533f645c86d713c222da53bcbd51622116453b4cfb8eda1cca622c76b118925b630c88bc91e322fc0bac6d70eed02e60ba88ed07aa0b3405c822b05020c1c42c8487916206761f788b481731dac46282cd02ea08c411983d507621dbc43b8a2f11da223c2868cf9117e1a3c05c830b19be21cc36488c301ee067443d896d116a0d2456a8c450e8902e645f868f02e6170c1ea832f06da02e446181af0dae03dc3a088f10e26315467740b98172067433485250a52121c35a4a2f84ea28ba0bac2cd0ede0f5443b83b1010e05cc0ba888f19e7259c518417591821dbc43b89c3117e0f543b788770ed6021c16683b102e6231430f868319e60db44618c670dae)) (q (ReplayFast.packedGroup 6 0x4a41b68cd9001d00c601884529b931db460b8c469b5310146d44daf81ce36ba6e3c2c919bd0c9e12983269b8b1c043ae4dc3825215026d4c17900561e746d44dc1809a1a6414d4dbf8d9a2b026d4c87b118a07ac2c88b55150e11fc36483ab0c0622ec2698da905122d0446183670eba1ab435488b71b0e22fa6d4c87b03d6180c26986c9111e0e8c1f788b114ea36a4338869511860db43ae4dbd86520b6a23bc47708fa1a042304dbb84c22ff25a0c3f307de07ac1f885ff0c062b244f485d909c62bf43eb811b028204f400987b48eff164c49c8143002e2d02048c77f0121351e5f3873e90931ecc56e88491a8d36e618d86589b6f1c4c3ab4b418a3a180c0a180a7168211cc27380531b6b1eec4244c67981a319a6d9cc13028136c601d82ae9b5f01040a14dad886a14724f9c4b113e536ae2ea8d929b53101c5cd4d078ede1db46834da59b4a28ea6d3c04b180d3696416845e9b471ec44064ab38d121b6c26e8ab29b3b1c843614a038cea280a6c3c68d1b0d36162ee8d849b331da437b4d7f8ed622ca668c35719a130ae0788c2a98231a1422d8c109adf176461e48718a0e15ca26dcac10e4e20e443884db0f6535b6224864e9aaf1404282811895bf0f7c56f4bc784ce1a0c32e891508b22f1a550c267154134ce22c865a892724fc01b8492840308fc10048679696014205cc05b01711bb643386ec92e703bc4b94d158c4a196267ec1d919f9341e6a2852898ff00c422a402b916a00ac6804973823e25ca624cd1508bd2dc65c48be693e712dc31f47c18cda199c11587c091db02ac0f841f5815207d2100c4370c75052663e80370a4d02e6224825316e100ae45e88b5017235bc6c789f31b1e312405c839d005605244e781210402017c4764201939e048407b839d02c608044764149873a22ec2ec88c1117223140f28b55116e2ea401c8065149e052463f8d5f0242355c04e4c7f873a251c6af815e9893274405c493b927630aa4aac69f1892255262ec065088a1aac2494bf38d5a230a491c6ad12452f46032839d0d56255c2498449001e04741c841e58d02116c68381e497331c6c5cc8c5c924713dc24a4863878a245a05cc8bd017222d2240c1b90a65056e6098298817302e40bc815b1b0212046bf888301ee22e20adc48102b60c1e07b888282b7120444180f501de22e4007885308fd04be5e888c08173223c0aa8863110604bc2ec876b118a34cc66b88b907e6056c3b68c7f0171056e462803911421de45f9877a825f220c0ad802b118222ec09283070ed623140978b550ef6248c45c412f9aea0ecc01c812f001e020c6b6809d1b1705cc6c54bf38b0a12dc5f9415b82b622f21dbc3b7116528ce22286a709192886511888882b7056c45a43af8d4e24c20adc15502b622e41d780f71106218e3b58481889a23121d7c15b1172218c09288bb0bb21dac4628481078a0ebc4414863911e1a0c0ad88b900561dac4628863117617642408d931247160429248638ca2150c22c8467072e097432d861f196222fa240c5d90ef616542c283f10f1e0fcc390892703da103c0fac0ad0c01056e45a815502b607d432880f501de003c0a4876b08ff231401c8b5482b7056c45a41f582f236720adc15b1a6605fe1f48c451165056e45d802b024a056c4418a331245056e0158125111e1a0c3288d9902fe07d40ad803b08fe278c22c84811b46230c1cb825d0532196c32e832f0676187c3898757090b228438088be88ff12144f1417f805619446cc8125111e1a0c183854308b2368c0bf847f040202741cb825d04fa196c007861f125622fc224864a88ff056c6ac805b08fd05fe0158125111e1a0c2a184591b4619446cc83070466218c0ad81cd04022d140bf809d1b4a11fe1cb827d001d05fe4618459111e1a0c23f892b0d4e187c32b87130e4205fa431c03b14420a5a0bfc23302fe24cc4c682dd06da10d436487a30eb2218c3ce87730dd92d162ea8b449b4b00dc24b84d3146618026d1c71b144219726ccc46713c5365628480c10a6935ee10c865a9aef091c4b382aa9a6717646ca4c0b995e230a5f6c277055500ae45e802b11690796298875f1a66196a08bc05901ea36840ac81f5013900ae6bd802b1b4a045c0818125165e230445b8c0b1175045e6bd81170056368c2ad8bed02aa079407b8d77073a36844a38d9b03ea36620f2c1e5118136962ab88b89a47152c45d4bed8bb2368c45d41e5916e220c45d845b03ca219439087250ba620cc6918bec9b47152c45c4da180be08040ac4d6383ea358a6cec883118a0f142c9877a9af736740818d7b0aa2367e6be88ba9b3b273c08b4d9b92b60e326bdc50d022e0e746bd4d9982b201640074d978e422bb26cacb550b22364a193c70106da0c3a117c327045d045e08b88b497af17f40da80ab14c9045e45e8d8f00560e0c09888c1111e23143418d95117617641f981171172155c45b845b0a62287c29b850917ae2bf208bc591022d365646281250a96154445c846716aa16446c985d10a89364e20485fe9b230c7c32e4bf3981a2fcc5004d8f82f222d26c6c8650ca61d926c5c1f5034d362605181f09b071ecc6918840910f116c443411787e617644f8897f0bfe045c0f687d715f91c2e385864c878322841e088829afb17644bf402b805635be1ce89f4991b230c34388be8057) (ReplayFast.packedGroup 6 0x1b24323429f87de21ec01581f1116230343bd859b0b12160443183f107e602145a085f3111e0a7c19d8a01166622ec6c48683024a2d6a14fc3f107e62d042f9888f11060cec50082051b1229ec2e88bc90f1e35e432a8683053107c6042887d10f600ac1f483ef053e38240f888c7119622920f8c02b10f602141f7829f1c1221f43548b4103e2228c380824f06ce29b432f8863110a0f5460b830f0106114a32fc24f0e02274a0f8c935073a27d4316877b0b12166c3bc88cb0cbe07c2465c39d12b222b602f8a508cbf22a445686eb0d76197a14fc8cb073a274449a89f511d6237c14f88f29c130fbc43d802b11620a24042839d13a224d44fa83f107de1dec2c48779117622dc4608deb0cbe29d43fe822504d5241e37e8791120d36de6db878e87bf230c3c8888307be2282703c8c108c622ea702c2dd007138061b388a09ba70f144624b8f8b122e3a43ec3e911661dac43d802b1c021604462877b1ba600e2015c405005611fc43e4e03929e2312700c8bf117237f41f4887b116623144318dfe9667213c5998d789bff2284441820510a6357c5464dfd98d223126fdc5211bf310fc2534df7910637d61ea88a0834b351426881a50a5137ce024847a99671d9c3b48cb29be315946a24def8b0a37aa6f6c7790ef6303425b83f69bd71ba436a88409bd31cc42944de78f86210c2744de58dfe19126f1c76f1a89378635c8ddf8c4a195a33ec67d0cfe22526eec25d1545328e65185249bb71cc42914dab8722040c6d54ca39a5a328a6ecc78d0cb1374628385329b931b8c5f74da78ace141c2984d5b8c6a11e25b4c4ef0e0e2da269dc6ab129934d607c8d3a99c711446714ce7868e0782671c0f90a45336634d89ed0c8a3574668c037001d24d62ac839d00ca27444fa89348cbf116c51d8cd902061e3432f838c87bf1c141ef4ccd8eda1dbc659cd450a4132160228da698ff1c0c6664c7d81f2356a633c06500b231f25bcc6e30c6d2206475812511012dd613d839696831cdc19c4aab8432001a550c9250bc927ee2808b7486670ccc4fd402381c6008a50ec6cf1909260635289808e17092c38544c1897e13043c549fb8786319a4d8c71719cd008e2198022931f0a246714075851201d233cc679154126062a88a1c9247018c49149658a92263a455c39b13b121e634f8d348fdb1a6c4c04731899231fa28dc75f0a3519ce34a82988c331d043a184af09c90ce61f488b30ed60212179c12b013907860f0840e810b231404288c2853f2d0468c8a7483e321e44e888aa810b0fa445982f307de021433d86870d2622c446088bf116e09ec65589b1072e116464388ba810b0bcc0f88d8510c60fbc202879b08fe220c45088b110a61db43b784a70b7a021c19c8407081219cc042829f049a003c64580d3072d02163b683d50ede129c04385bd0c32230413d8397020604f406d808519a2240a30cc5bd07aa1c6c58887430e82174426986c90c3237444fd46738eda1dbc25385bd13ea2304398871b16221d0c2e884d30c3207e4481896704ee0b24196433997120fcc3bd8beb0672162420781e717dd07c617983ef07e20fcc431847f1b0a22c40f883b31b0221ec44188a1040a1dbc555876d1abe37620f8c77b0b122e245f4847f0be6103c0f8809f14a221ea19cc7790c660ce2179c8c51186223c179867308fe17cc4b28d850d2a18b41a483ef07e20fcc5bc84091b5e32cc14c829b16da09143f6826e99672e241a48047009a372457e87450e86209c3ba8b810a2a140c5b84b03960605025bcc3f307e22e243bd8beb171a2de2546c3d5010925965c488bf0d2a0d2465942f3911e19cc23f8a8d0d2a3614431862d0be60fa46ed83b310f622cc450888312ca0bca6eccdd90109376e1f983f107de2e244318349081e1dec5f585891b120a645b6826f1b9f213c3fb4a8d869219cc5468b89117e32ce58583f107de0d2436b877716a61d142c488410ffa09bc14c80a71b9d19ce3398ddb118a230c447871b0c5a11fc2f9867f069236141f883f317121d0c3a08dc919661b345b68ddd08121dd46d78ac905e937765c68b790ef5376e46284050f36230c447871b08fe19fc1a483e91622218c3a185d109a621ec45988830eda08143b786191bb316f42534c738b361b8c3bb4673918a230c32886730e3622fc67b8c729baf18dc06f80e7172937563b78087094d1f1e0288db509c90f7e2df83df0f15015602a80bc84472e341f887c50f8e087411182969ba70ecc1e28ba91106214c179c2051abe36fc04241d583aa0bca58fcb6d163d37461648902810b214c0d781a9010602126e7c34916162fba6e6c04d0531372e42d85e4996719fc1a48cb3053609946e4c047009a0ae26dfc5ad0b7a21da6d5c409028101c636f88a8804701c412080430045315e356835f18ae09dc1564c578d5a0d7c62b809c926b11a449a4da989ae29aa5dac05f02c50d0e1a18bb4926b1ab449a4d8587860fd266cc5011a252d060f2868108b61e345e24a7583ca1a0422d878d0cb915c611e8c9882df15c4282816e88ff22f40bf8a75080a00ac43d85910ee636a411983e911660e8c3bd886308fe0a241d98883168237244614a75880a00ac43d81eb0b221dcc6d482330ef61ddc431847f07662ea444183ab1b0a36ac30188bb10a61b241f783f1116236fc1c88a751186)))) (q (q (ReplayFast.packedGroup 6 0x25464a888c084ff09fc46042838506230213cc2791181199633288c08cc7198c460427584ea2302140c2811181118e23188c08e5b1cb446046618cc22302394c729118109ee13d88c08d471a8c460469f8d3e2302352c6a511811ac632886b08d3b1a7446046a18d422302143c651050d19be33788c08cd319a446046678cce2302234c65108d11cd632887348d5f194435744678ca2119a34dc69b11811ace32886b29c231bc43a94e0f884a108c1b183a089fb16241ef419383260502261c4c309f9383640b83c89c170a4c0528296951f013454740cb88be032c1364db383d236ca704c98d004218da6ffc1e90c052c160858b04805700e40154def877e1de26f2c39f07a6108a521c065024a290c5138d669bc7138c1a5874483a713746178d6f0bb2165c300883303a6377a4a5c2491295053e6b3814f144d31762ab8c5c9bc301941cf82b48643164c1904ddf97ce1e3a521c551148537561cf842098d7016463548ed84e623b26e6c54b0a490fb61e283ec9b9316143bb4abb8dbe2aea25cc33f09710fd61de83f489b71e3438b85ff0c02161426d4cd583b633520e7c10b039e04f2599cc0d1665371e1df877a96d32f9c65442fb81ca050c09e893905f611cc053810b002e12ac21d882307fe1f0a0bac59f02e9282604f84e48643074c2ff42fb8b262822048c77301210b5e17d832105ad0f561ea8b6903552bce07b8af295732adc55c4dc58ef637bc3bc4dbf8dae1a2431b4c498a6614c40848c489b5b0bac1778dc09adb07a40238603015a0a6a608c5c3087e314a5f4c69904ce116c6088a1b0ba619742ed87610c4e18941c5831f02262fa268fc8990c9924ee032854b073a04944a3893b02bd27f63558d6c857b0af468f457d8afa27f26d5c3dd171d362619b834b0f91313e08f854297d3287c49387c509aa1e94022847a92e3313462744b58a12141c4b88c8916f1006600c80c10f4d04661c581b902310fb61f583ed03c32fac6198d11124e2fa40f042f98dce0be425a863e8e3b1c74132865c9aef012c6b0c34b053130260248c088a7314e42324abd81ce2af26adc6851b9934de3b68de299170d2c19b892698b71b443bb4c17904e211a601c5d90a6d2efe3bc877b096e37843754b8f8f2620da38ac7151bbd2da61ea8c1b05920ec23f4c68719e10e0619f83808d231a443f44b5b84e635da5a8c6a91b892cb609e8141002603b406380c5818a1d9257ec3c519ce30cc6e4877894f710245324a1b88b61a0432d4a0f836a34da258c4b10c6d25ee02480ae926b149c6b08524920f1be432349038d5a093c2228a6c91e7351432648ef9a8a3792476c2490559232e2c785830a260a7a463c4611ab522964ed88be914715ec2f8489b81ca312a442c5450906119a1bbc6f706ee1bcc47746c194361964360822880c7018c2484863846e1e9235ec67b0cb11aee1d183908cdb19b4460447f8e820bbc14943438d0e0d0a1efc5030a2d0e06345823d05250bfe2c78dac852306d45a84225922607543b242238cf222fa0eac225071505e6371877c807305540bf886307e60fc40bf80390ef616242c08779074a0bfc0bc81cd03ce07541c087b31bd507560f383f307e205fc01c877b0b3616243bc847f0be6249c3e4809518861aec35c88570f1e2c64280892f0eca0754447417982fe0bfc01c877b0b0205e4042847f04460a4406d88831bee22843b7889b118d0bfe1f883f300721dec2c4859b05fe30341ef81e7124d0f7e01c877b0b361624199840e85ff00e43bc86c902f2021423f8df711420bfc441438181b6220c171ca8d1141088e1f883f302f200e42078a010682227c3bd82e30ef107561f881d5104e088c4db813f002e10ea111c3f103aa209c1f983ef026e042411183810d32000c21d429f972a18ea148c0390ef6166c3bc840f028602941f883f316820d4c57e8daf13aa0a4414788270c66249c62186bb0d7a2cb421d897b045109c6138823084b32e3c5ca863b180618da01cc039076e1dac6e9403988fe2d0414f876b04b211fc042888f0072220c44283b305ff214c1b3876d0ede129c2de8b69182e021c01b830b001e0b240bb890305fd096623f8b4104b20a7e6c083b505ba0f7a12cc76b00720a7c0428289076611fc4418853114622dc45282590066020c6df88c7951a06b40fc890302f60db46e348a590a610140988289074611fc1f788b10eda1dbc25385bd16d21c1c4de844306da316c00748858dea1c1c62342ff9b7e37540d5429f8a1a0a7c0428d810072374c17f826f111e093c44242ff853e021401c8d8105fe221445b88a3809a228a335c66b1181228e202813105120e8c1f78dab116122163538a6d088232d217fc29f007236044418853080a04c414483a308fe094c0078dbf02ee0ecc44283b101b60bfc645488587de1024458865f96ba04f219dca3719690a7e23f8b4111860ecc483426f8766223c01c86a90e02093c1b3830f14da00c62648030805705543b5802a83e32efc323402b918a218c0f8887b00561dec2c08dff02a907c6431802b10f607c414f888f067617cc1f783f307e209bc45d88b11402362409288b7072e1a64507426f805617cc14f81f1111e0fc41f983ef06761dec20785891b121de447688b70d3237ac23d829916da1ff422d826e853f218c0aa829f14aa21ec6ff802a88a7) (q (ReplayFast.packedGroup 6 0x39521dbc3fd15690ed623a847d08b201342a1854f10f506961fd83fd09ba11d423e804b156901ae45c87690ece129c262842b0ed624bc06d806b034a220a035c0db116e1da43b384a7098a12f445c876b03a603943ca887b0f1608441ed806a86731da43b384a70dee193422088b701fa22e4323844f098a12f4215876b1166052c15087930d522e3c6d5888f11060fe44588339117614044978d130bb203942e8887b042225b219cc2d90ca217443c78713072210443ac42d98206049443d80e5136d0a8645b88c30d660fe44588399138a0e444e6800f025222ea0d2c3dd193a06b40d789b91a5501ae1cd87e30242049408e88a3001e25b42ad8163034a01ac118809905b1069614086b31322109a0a9c9b30cc6054a0a5c8b501fa1da43b3876b02961bf432388b900560ecc1db83b5106e220c3a889bd094d052e19c88b881fb1da43b38d4510d60a844478e610c86258c2e081a50f161d9c3b48d451cce14a406d80fd1b1e1e540a5800f17c603c444189d710f5052e3b387691a8a258c2e085290542363c7308643034a1e2c3c988c30a1a38cc3b588b3196608cc07e870b11420cfc56a887b13fe052c6288b30834b1dac0d2830582aa22d20d2c7670ed235144b185c10a5232cc73382a10ed60f741ed88b304aa08ac71c89ff0296399207ec7670ed235147318d99116e1d9c3b48d450c9a399c150850d0d3a1a9c7148305001a129c2e08cb30a52155c24580fd034a1e7a733c7690ece00cc25385c10a510c163b487671c521a9c34e8d450c9a0a8428689630b8232cc24584d104aa0c143cfc78b1c661e7a730c7670ed2351473042a18ece1da46a282a11cc124260c280fc85431d9c3b48d45054221ae435864c8543094412482a1054e1d9c48487670ed235143b585291166003c0698e6587262cc2731c7691cc31d9c43586449c671da43b384a7117217043c587950f26230c359871b1a52219445d4e219c6638821c3c761070e196a72fc4f5091d29c62a78a709cbb118c2a6848c9cb715442f5809d1ab213d424a4e5989e6154c2f38463184237e42464e578422057272ac21102c1394e27785b50c25394634e89309c9f118c60c4e4d8b761e2a725c4f30eb9070e309861d0386084c722c09d13221cb43ad4a8f8ab2084430e46c1800a1b0217dc1df05f506962e181a494f706d453d46858d0a2a3a477c4a111dd38ce1cd8e329c53154c7144af384062bca38ec67f0e3935de34b8d769c7b1ab471e420d873e0832718c5511c61290e1cd8a429a6b0e642114a638aa6391245ec6a914c51e762ab8d348be717cc3ce455b8be6156a2b1c5f30ac515762f9855c8b9b17cc2e645cb8be6172a2e4c5f30b911e7e2f9879e89f717cc27d44ff8be613fa2f7c5f30bdd17b62f985ec8c37186c45e46158c2a22f230bc6171179184e30988bc8c3b187445e420f841e22f2109c213117907e60fc88bc83fb07f445e41ff83fe22f22f3c5e7117916b62d688bc8b5716ac45e45a98b5222f2108c2111179151e2a388bc8c23184445e454f8a9e22f22a6c54d117915662ac88bc8c1b183445e460f8c1e22f227cc4f91179182630488bc89eb13d445e44f389e622f2302c605117917ae2f588bc8c17182c45e46078c0e22f22f4c5e9117913be27788bc8b6b16d445e45bd8b7a22f22ddc5bb117913ae27588bc8b7316e445e4205840a22f2104c209117916fe2df88bc8f2f1e5c45e45558aaa22f22dbc5b711791e463c888bc8417082c45e45538aa622f24d0c72913411c263848b089c930f4c3c983711ba9391e1b884249c8b1d9c3b48e289c87118c3364e41849e22125c1c699170538fe08785369c7b0dc442c4e3b89aa1654301497b89be25ea199c77b0b0a16541f98332935b24cc4d6846f15c938e6006800b01f938de22c866c9c6b09844168234979b118c5e64c598d5a316260bc2d10df20c325dac4ab0872305c272420d841a2ed2638c6a518e128ae1068a7c93eb0e644fa4859873e28aa1eac85914160bf40b983d492e304844b84e33884207ec4c84e3188c6313a717c6a30cd538b62a489509c570bac31f4e29921237ea713c6a30f260dc437987290ea9389649d84671869388e1e98dd49c430e6c2114e1f85de0b943a04bdf873e30e24e6c71b0cf6116c5ef89cc9c3b0e744fa42d3821204fa138c2d304e1386e14b82e5053138662358ae68ac317642f9810f07fe100429b8db315ce11ac2b085209c2f0c8c1424b4388ba2d0a55ccb65009a2ae409f4e158bba06d42ff4e13867e1d020a9c9e3024a153c0a940638d5a13dc03149cd8e36345c65648c18d4609ec3364885939a2302328c6511109267e4cf88c096eb2dd44604cd999b22302649cc93118127d64fa88c0995732ac460495592aa23023e0c7c1118125964b288c09aeb35d44604c5198a2230269fcd3f1181303e60788c091ff23fc460487990f223026aecd5d118126064c088c09aa7354c4604987930e2302117c651045d2bde57b88c08fdb1fb446048d191a22302517ca2f118131c663888c098ab3154460406980d22302192c65106492a7e54f88c095a32b444604c219842230260fcc1f118127b64f688c09847308c460485d90ba230253eca7d11812c2658488c096fb2df446049c19382230254aca951181236e32888da8c9319244604999933223024d2c9a51181) (ReplayFast.packedGroup 6 0x2ab40ad88bf0d3619aa1c2c713070a0ffc20083f907de2d5c53289271026043c35f87210d720e2c3bc866b07921a8c34d888f0d2222fa2b0c3ff08020fbc2ec87770bfe35842fe86b914ca13540878dd1124d06262ec85991222288c41987770bfa062435c84d510e2249a1aec35d1acd14b65e088c508d62ce445c8561117e0ffc20083ef0bb221946c685810b3216142ca88831c52346429686530dae1a1c591465387fe230c71988388a5b17641c286530cea14b41c486550a6d38ce1fc88b30e260e1435b87210d4219ac1c5810f10f6314c3b78df89c5317643e187b317ce249c42188350e42139c22f86011806043c5324d8d98b61ddc6b086d70dc6212259cc3ff080217642808591070a2ce46c68bc91ac22b9a5a4c937169236f620f83710e5d1586316846b178223142868dbd0d3a15844988e118b02266a6dec5d90a5611a46de8e111b5536f62ec8dbc8ac311145e088c50a561a7449886c90eee16644418c530ac221ea6b0cd610bfd2f061fc8d7e8cd709741c48bc10cd51c9e35c8726913b1a7c34d889c9c23043c1c28537071619544324dbd84ce1a0c329852d070b1d8c1c285328a5b14b41c546538bb21d7c32985309b3f367c45946538ca621926cfc87b111e367c45a4dab917221ec44788b718ba22fa6cfce4911853666032855702c5358605585fc82b7176468c815a9a9b1e5c695c211084d34662ec81f49a2b0e643ca8d3503fe250c2104cb387320dc43cb8420993b0e9403a40fd827a03f409f492d8f2e24b25a1c10f02161ebc50a882f16853126060811b0faa1f44076451b81d210dc28d8200959f08fc5674bff942a2ffc3e24c23808e358254ac72d15292ef63a182eb0e7d2e6e5278c9e96bf2e5431b4af78d0e1b5c6204ad78d1a10bc31b8cdb0c7e2e843af8623003a038428a87b10b1616744204ad58b3e147255fc6a304f6307a55cc5150a3a140c28280e914ae08e44824a4d8e362f1468c865c942f0a4c12e8668807f0d2c01f829a92ab354c08e8954940f1a045de49ff8ba2134c30949ef841202724e4c66b142e12524decafb0c0526e60ff85eb0c3526ce35683711499263e30b84bf0c3525c62ec81e491470904219863a90d70cfc11e86870db620f43a2829b0c7e137426c84e3002e10e44128b56816b187c04f86870db6263431b8745046609045da846d08d62b8c357825d016920f634386db047a0cfc14d863f0e8a305400b8473176920de2328666901f0d9c4e4479f877e30ca3c2cdbd06151e062a686128ea30db43ac470b83fe084c04e45a7907a169a37ec4f309290cc6133804d0d0a356c55b823b0662203a37bc6ad1c95198e1e78420896f12dc35c86ea8ca316ac321c5bb094d17062ac81251656118c29f82831cb5120e04b8970889f1e5c10981ff1c890ed66698d4c86eb16a447b41a5888a34a44cb81a48673118c60c86a11cb10c8e3948e10857f084c1ba84248543298421c401b8bb218e431f8cd705221d7c311853118922b9c00b801b068a138c56b4229904a10e20d2c5b5030716a425341678dbe1dda0a9c7130ccd03f60518b24812300ac45c406b9b1e00363b48767094e3664006814b01fa1dac45988b907f222c403587e3020604946cf406b9b3200340a580fd00d622e40d2876b11660fe4458887b0122220c2c989eb01ca077c49c89f10bfe22dc09e842b1176174408184830c89024643d868309520a243b985c7193a263c5bb87931a56306c461838f02060c4438d8b1104ba32f468a8adc80d700340d2828901fa36643b4876b0ee60a1c4b184a902962c2445b806b1106171c64e815310f6024402681cd1a7a34aa0a9ca7d040602040c181ae80d71dac45980fd11720ff46cc806b04661da44f5816710f60e6c53e809f012e054c07080e904520df43d28b5e84530fec3e289270f4a0afc31483b50451054e2c9893913e210ac0a988ba8307025c1038b77035603bc0c142878ed6095659888b282a7054c322400d8ece1da403581a505120f6c25383dd0f0a1e0407e8d9904661dac3b988b311722284441800d0e12110451b868311860cfc1fc88b104aa2ddc2098b9a84ab0e6c19c822b050e0954191802f13b2109c26888bb0422134c2c98900801b00340d2428784560a1a006c76b11662cc43b3876900d60a241ed84a704661dac45980fd117222841ee8883116e1a6455f800d0b8221ec22787851b320e6c150822b04aa33440178c2309a2276427788bb08b62ce22e0c04d01ca04fc14b8ab9020609741cb88b0854322dc1c989b30206119415088ba889f22dc34c88c317720cfc43d8293076b097419cc3f911620e6c1c742d989de18720d2c1a5111d0a865208cd8801b00240068254834b258c0d28d990542110465242a18f020b6403582510492003c3b588b31662230c45b83990542273453f88ba85b336643548371140e1912150ccab04f6279c23241a5911e01ac1288249001e1dac45981a50d3e1aac35482a0834b1dac4598d990296191421584c508821e2c45b879311861a4c26e847508b22bdc6058b1107f2174464888b082971e54726406b81fa1da43b384a70dee19342208647089e27bc3b588b302960ce434d869f11862cc43b588b3116e22e433883fb111e10ac3b48767094e01ac45d81a50f2a327444182d9076a13841db84790076013443d839b0a9e))) (q (q (ReplayFast.packedGroup 6 0x1bf2158c79117610a9605b839d0262017c1b28555117200ac18183d9054902de1ab852b139e047409084bf016e222c2328cab05621aa460542b186ae14ac2328cab18160a761ce835f07b231ac00740b786ae273c0908103053a027415880b704f619b422c8c0285630d5c1ce82b0853b0d5c45f89cf024204741ce829d0563219470e89710e362fcc45b429d86ae14ac1ce829d00ca016423288b7001e25c46ae429d84ee0d5c295839d12f20ac4159823306be259c46188a11932261a05bc05f117e0d5c25f89cf023a14ac1ce8469016e22dc506825d053a0acc45083731566230a05bc05f073a155c4c98495001e09cc05b429d824204741ce805f053912fe45c89cf026221f405dc121023a040c1ab852b073a12fc03286ab12aa255c234800f04a202ec4ad82b0897f14ac23288b7148232aa1b7c24d1141045e1ce83c11292045a1b2c05f041e05821abc9d111750c0e0c283c1117221f45a0895911850a964418d5f1b410a761b28b5b001d02ee63680bb18ed08ae1ce8a4e82fb03640be8d9a82b30d5c5f6415180b231e2016c8ad0059018e22d88b6805b00b41ce806302a204944f38159128e0c0a0a8c063073a0f6467f8150841b13e43574151801e018c1068e1d005a08cc1ce82510066093445d88bf02b2228408181211482250c45b82b30d5a32644614063841a143401682331c3a0e7413b8273053a054408e8121024a334404e84690456018c0078251049a230c45f8c99114108ae016827702a209cc08e83031151018e6a680630ab5054601682771ace0e7414e841f0766109c1068e1d13b222ec11580571a9a1e540a888b684572d5463788c50f26230a106c20d117208ac0168e1d073a3894152836f00660564081812112860acc12e88bb143622da115c02d073a08ac61c895e86df0dbc00742a59c3a3894234836f128a359c1ce8557132630a4007894312bd083670e802d073a0a9452186ad041a22e461b800f07b30e744e2420d88d200dc01988b90aae1e741ec820d091e12fc27f42a591721d3c70e8467186a22dc45d836f0f0e003c01682a51c3a0e741248d4d0d5d1e1e70e839d12e11d3e70e8467186a22dc016839d00660f6420bc97111750f66108855502c50dbe08e80f102b30e745138d6702b10a8e1b8842680e3230c35488be805b0e74016839080af01942ac8160805b221c13b802d024226ac04e402d9c3a01c44438277115209741ce802d00ae040c090814712860ad433882a308b62e72151c88704ee015c03888a9023a09cc00780f900e2221c13b88a900ae051c1ce812112860ad43388d67013a047470e802d0a5611a4139825d054623540078bd118b20f62151c11d0206036c0988b9d12fe35f44f885d10f2a160430a84f5001e220407a841680af01c444382771ace0e740b08065116e221c13b8d67073a01c40b082a3083e01940168e1d115209cc1b789710f2e05444e68c2b11c500b60168071110e09dc4548d6704e6097470e839d00ae0584614811d024a027423488d7001e248c5e883d9806a123c1ec84f480af0e74032805f1736235a016c071110e09dc6b3839d005a058402f8b9b117500b670e846b00e2221c13b88a91ace09cc12e839d026204740908125028e250c04e800f1abe107c15a80f9006a00b444483b311c2015c3a786af122e22043c3864c9153359c1ce820d133a0572443c39d17be22b4155436f92e21e520a7c5d1192101c60a7839d00e20dbc20f44179896221a1b7c36f14a101c670e839d082e276403880650ab2378462c86ab055609741ecc07b11d22a8c473407b8bb22c444614071873a276420b83b31c3a01ec286855b1a9a1e540a888dd11be235c33d877b149a167c443877907b201c20a8c39d13b20ecc70e8a6f0ef21dec2cf815111d21b7c64041519c3a0e7422d8b5d147501ee1ce89d9082e0ecc70e814f0262233c4e7811d0242054415582b504ba09dc139893b0d5e02743c9874f147e003c03d807d110228844b888d9129e22a2467c417073a233c45682b4919f0e741c88b2d073a276420b8e1d023a0544155894b04ba2a34467800e9103040c44088df1437116c50d875f0a692cb635483b30d921e1c596872f0aa92cb63bc88e4951b235453a88e094df23d446f89cd11d524ee6a685590d5d233e12884510c9922be10781fd0139222e032893b18ba11a44aa487180721434035887c87c30b741f0483984ea390a35fcc2b0a4d1ae62e886168d2317c44b6466b8aa613cc30e46538f2e391a2b0c44f12d914b62ac8a6e89b7174442e43d5911622bc1ea88ce870b0e7c0c4c371083d056e5e083ff08020fe41f7852b118a22cc45a852d116e056c3978c0b11861a4c6b785810b3216142ca888307a2219426d8be7039a34642128b2307aa1b7c450415b8a5a22dc5e088c507de22d41fc88b307fe1004432818911060f445e088c50a5a22dc432840107fe06242b08591117216542c2858111061c4c1fc88b307de17640ad860109a6137c5ab89270fa2204c35f87210d721de41e4838510f6043c59643858d6e22d410180f7169206bc0d4888f02f605cc34c816b094e264445f84cf0d361d5a0adcbc1118a14b445b886508020ffc0c485610b2222e42ca85850b02220c38985d907de22d41fc88b3039a0e146098d1903d221ec07b8b49151a223c4508ced0d32) (ReplayFast.packedGroup 6 0x2dac38e4a218bba287c3d94a1d821e2ff46d243cf86d60f3c2124a1b80d623124ffc4f30ab2113c4ec85750c3527be1b583db084127662798a8e93a31e5c227875d12da17a44c849cf8496228249ac0f71269271612788a092df25bc04e49ab850602724cec6df0e8126263128a1c92ff1a4c51c45db91420f3c45944818bb61202498c6c90dca1b7c45f892b126125e62ac855311fd256e45f868d116d03ae4f88a59003e03aa4acc6d90d961a5426e804d08fa18d46e0873b19d21e3a4abc58519ca37224aac595170d245e26e884f124e20b4230897d08f6029400b80a3122e257421e492589fa249458c494b8a8e29da4a4cdd314aa2312418ccd71ac21f1211ac11b13161f643138261106208d24a3c62704c230ea4a2ca6d1141250658988a0927710045ab8c0717f5248e57f84a69237099c48d89150c4e285248bc6d71471243e36e892691ff22e401c887a91d30dac45048e3865e0cfc21288e1879e22821c4c38918462b3c50a48dd8eee1cfc3c7858113fd235e10d824291ab16042cc8c531105233e5f18882915b358466b88489153040c6d948a7905e2c52451cd9f118910f6530843c9117012423d80ab0281043622d8d130a6e141c08689269113151c29e48878da61b9c42748818d1a228a2b6c56d0ad217f243ec5d50f1d07b60ec81ed0f8921b617582e51319219e2c18514863f1454282850312090aae18f8db883f30c6c13541658dce1b4c346842f1571057e0fc89ee81670574059815e80370aac0b288b70036258a42cc34513111c263b387691bf214a2260c2491a75006e45c8165116a33bc53184c10f26302c00d46e1917e2434447453b82b622c200dc8a10982298c21f8c1119de171438485290f26036c07d80f3001e22ec43d88bf1186056c34386db1162006c69f823d0732223a260ccef14c610fc2e2878b0e0621b429080fb01e6003c60588bb02b6219445887130502315220ec71b08ba20d420e89750e8202b420087b2883b1b3c3708b6b0f1d0e4e19f894082cb059445c42df9162056c45d416582ca0aae1ee88b482cb22d40b2806b08d603dc2e28de915e5059645a84c1114201ac42c816510f622fc447823d1771059642c84dd08d60aac2e2887b117e353c36d8be50e7e1d14389871f065e0d14433839308561cc423e863f0c6e00ec11982e505be1d8420e81af0356036c0b2829117820eb440f441d9836107413c43938b8a0e4c5f18528872709d45e088b107320e4c33789870a761482433c76b1972095242cc8c3055717143c9898484f309e415544c1898222d2426c4e10e8913063ca820b0ed61d9c3b484a70b8a1e2c260886d099e25b4079857d035520e6586890486bb0d746f2478783be28d23a7c27910b11bf60ef89e88d5f2a2456946778e6e229c3568754896b1d7c25a46738a8e14921bac55306e9190643386728bcb10e400f80170285175e01c887c8ab71e543c5450b87fe2b7227fc1d70bad13d62fb89270e421e3a25fcc5b0eee1b8c420448f8332065409e41538d9219040a9873e87b31d7c28283c196f20962009c013003a0a5a145c37b192d09be3a0826f0e7d04563ea834b05161f1408c811507150e76341891a86e70dec54d436789de129a1b2c78f080217921abc59b10990d0e4c8842483ff1a645a340618f2e108c0ff842080bf14042ac809900c2017c48781628607084421142b3838202720ffc1ff13210ac63cb86f6854b12cc257847c853b1ad441b426f815a2012126c61f0e362f5431b846d0e7d08ae2a38520841f1a9441c420d8baa2d1466b8bd683fb308c59241bf85161d020c0c50102fb176442e41598aaa395a0a3c0cd021e142a08bc7970e16109a07cc1290177151c2a140b79a5a350429240b586ce3162047c4650cdd017e04e8d59041e397c0b08459190d01660df80d8805700ac098887d005602dc1ab852b073a016407c80f101ee003c02f89cf024205145ad8a51017602d408b88bf0cea187c23488a10aaa023c1b988c30d5e1b6c5e9848e811f02f453c808f0c2a12842f8411789ea083205ac02b0176294402f839d00b203e4078800f139e04845ad88a104e6143445f80b705660cbc1b980b5118502ee02f839d00b203e4078800f139e04845ad88a104e600ac45f83570a5623fc4c388c30e260d0a02fc05901f203c40078217005622fc1ab839d07060a2401d8065028e22dc628861f0cee116c0f285df15c6195c23c87250e4210b46e7826a80b302dc2aa839d00b2017c115809d024207f40ae4059816e155401588bf073a057c6138163023a081402c800f16b602ea02cc39d016e15540b1820502be047401588bf0016045c668824d0a4622841e08058822f0e7405b8555184e058c107809d040a00ac45f8159017722841e0852500b316dc701402b816e00ac02c88b90aaa265202cc0bb0056016405b839d022e155407c815e822f045c5a088b8822f00ac02c80090c5a02dc1ce88c300e2256414e812103fa313408b8555012100ae316802b023a04840be88c300e20a720bec3570a560e745a088b91116119445b89cd195500ae31683570a560e7409882891aa611a40158b41139a36aa015c2a506ae14ac6a984690c5a02dc1ce8289118601c41ec800f060600ac2aa80f101b20574292817d040a07f42d48180805722e401583b3056209ba181c0650ab2)) (q (ReplayFast.packedGroup 6 0x241c45047c9917a2282387c90311411c3656f88a0864f0c9c45040b981722282383c70d11411c1644988a08e03214c4504027804e228237dc82111411be644c88a08deb337c45042cf859e2282342c9c31141192e51288a08c8327dc450461994162282297cae11141126643988a088ff2a944504471946222821b6c36d1141114e4b588a080ff01fc450407d80fa2282180c30111410b1e16388a085fb0bf4450435b86b622821acc35911410b4616888a088171bec45043eb8df22282041c08311410b3616688a086c70d8c450408985ba0222046c2dd01190b6e16d88a0861b0c34450430b86162282043c08711410f6e38788a086130c24450430f861e22821e5c6f511410e7638388a086d71c144504247848e2282129c25311410da61b488a086bb164453489688663011c1dd42e7809a07fc14c8e1b05ce1de2164c0df145109163bd858111ed088e4a1841e83f70e7c04d81fb154d061e2a5818683730b244504187923234b4007416986ba388a0b0ce3108c61a941078993001d030e28185d509321e3c38f8b351c2a20c45868867187a35842ff87af104a1f7400f818701861e9c428816882671c6c00841158f2e17ac1a140a387ba220a031ca65014602a414c40518a06355c3ed88408023004402880630a9e04ca089c16101a6058a031c05100c619e4111868304ce091414c833f06920cc40dc88a1066e0a5c119801102620e7448a87610c4e044c08a87a50026008449788b506d622fc1ed82e911bd09161118051002204c4133868307961974122874308e219046da86188797088c1a488b504460cfc450806306d60f6c462436b802201441088063065e10943ca88c4866323ac03588e68373099c3418bca80c7088c13386830cba018c0dc845b117506e61338683122a06e4122865d002204c40288331066e1ecc41a845d0a5e2c42198c2450e821d0c36e847109ca36d4320424586963472031c0110d06099c0988223122a06e41ce86270ec219e414b8299067e0d2c6c483370f5e1f643f780630232000412240638d06099c1118299066e24540dc834b0f5e0cfc450829704660e74313867900a2044c3d38013004224bc45f806305d322e422283751a3d088e0ce88bb08d2014400882670d06088c31688c30f2e018c495855909e627642468a330b0210ac52c88b8849713cc353875c847722bc16c41b18ece1942031c8bb00c61972099c2670d062454602865c81ef347c450405187de0e74312868304ce24540dc865d01ee06c470d80510526382c18a82eb05d21f243d98817106a056c43e83f90f1e11744208aed08de12ec2cb859507950146341826701ee06c470d839d0c4e245432e8011026208ec0998be9022614bc3d287b718260142099c1b104760e74313876104ce00440988bab04ce1a0c48a80c1036208cc07b824b05ba0ecc111839d0ebe004446188b511762e3c0998c7514320f1c45988b911061db42a5893484970cfc23f41b184460e743b0868304ce24540dc8011026222840d882330496094c14983311b121f640ad8119017e003a0d8c1b104461a0c13389150372197400881311186056c341828906d60c541a587b3106a117423584dd0d66114c39f436b97761d0c22e84e3106a1eec32041b18d06099c48a81b90e6e0cc411981b086630a4c70583150b4906c607b8133116a088c450870107661a0c1338915020600441b5830907d6080c0d883f90f1e22cc2e8833087d71cdc1ce86250ebe19e400888830b321ddc0ad887d0f1e22ec37585d1178e12cc2a5851511710cc6164896e81ef088c00880f70267286c11140f796aa288c3bd85811172220c07b8dcd11762fa445b844511a900461338683122a21ec1f580110cba3194085839d0c4e294418a8a6d08ba0cc4342804d044618b4099864b1426008448d43eb84ce1a0c0878914802321ec00883eb044618b4133868318ca24541ce865d0c4e04ce341826714a20c54085813308ba20b441a87a50f6601040098b9082670c5408582670d061a14198864b0266169420589d48c9702a44ea801305e9169604a8b9287d7099c34183eb122a0e7461187cd0216189c312804d1ab61a140998143066e2c9448d802108fa135c39e89270b1a1dda008c5a50d0621ec1338c230e6e088c14487cd073a2454235804d1ab61a14312810b06621acc19b82330f5e228448d882f0022008423b84d71562192c4838df1124d1f363418267184631941ce865d122a189c528845d02160cdc3e645a5844601ac11185a514de23ac23584670a8e099c34189150206150a2d2c68304ce21ec144838314f2239447a803911a60e743cb875f0c4e189463289150cba042c528832f062a1694446820b0742109a2d2c0e516ca145c2d2858b124d29e6035822294df01ac46f88eb11ea1a9c0d24a6d905a20d43d287b300262b6a1f5c34904ce0fac6118b4b123529466ad8b4b174d04ce09a813300262cf418a8a14949b0bbc1758292883b187c38d8bd511f621f422e841d106a20bc4058b150e7e1d04271834e914f229c2304a438d1a10bc55c8165174129062f38616947f0d14426444f89e61a842274a3594aa01d2199c3f10666371467e840e91ef154c47b4a278e02228218bc745062e1cfa33fc02b1161093e355824f1bc11366588867f0e36137427184d90bb21774590862515ba) (ReplayFast.packedGroup 6 0xb76700882083ab1d840ea4029805a00a216bc39b0729094612889fc816302c4261422d845a0b5a0d3c7590ea60d7c35840b381e202ca0afc15f110503ae09585eb0a8102e625188ee812f189c35e4039807222e443888c480fb22c4015888e80ab025c446807d06de0c3a01cc773117200e44d383b317520f141e1888310f61c046af80eb001e020c05c8d8b064e069c2b280850e02357c0418d8b05ba358c02a82e2864f164462d8a87117e1b3419388c281d721ec441859112e603ac45d87d11c2a176441840b9934e22e463988bf078a220c01c887b17520f0c3808d5f0766020c05c8d8b116e0c9c71d88c3081a1b744bf41a7934e0f1444188b917520f0c2c88705108103ae43d8883017e25cc07588ba80ab358c0418d8b034e02741b6817b09e20152382c8b9007221ec3808d5f076610243b7876d0c0617fc25381bd010e362c1f887b31582027c461809d03721c124d3cb55117123ae4e282cd1551236670086a302a1224625584af0c7d21fe1b8879714b5030e2c180c28f23166c37487768f031c5c4ce42bf8f2e0afa386c5550d7716a429246898d12001c31f8b0f191106be0d788828d231b4c64144f789ee35aa2f4c3eb1131147e094857f0af6036428f8dc2824f1e5c32286470e5a1ca43858d450b52274427c809d0bd2185c2a3851f08ca1f0466c81270afe0362338c76f116519864f888ea8ca315fc06c811d025221fa2d9c5b3110517c646185d7801a23122d8c5b1110516ee1cd8c7d14f916e62f5809c87af16042dc83d7110514e61cc8b9a88ab16d44d343e1850619a21b3c1b90e162142192c6271af50ace3968754847722fc66d88b6842b179c3c0414581ca22e2006c7690019008e1bf837d00461e9a08bcb750d75006e2eb88b8801b1e440068c7f022e16dc0a2801b039a0cbc3c583b3081e22d20d1c38f07220a0c159401b801a1e4408b876b0b6e258c2778a63003618744b685550a8e14e42f881c90346230435d41458f22003463f81170b6e1dac4b184ef00361d743ac86a30cc21cb40a283a3071e068e45888b507c622ca0a2c5550475045e006806b016d006e035801b001a298c05bc1171171006e3c883670ca216ec3b580b70e1a055400d40b78f22119c0068367094e1944381878b0b7622e405b876b09de0c9435883e11c021d6439a80990136085205bc5470ce6150c16c81a3028a02da10ac00d0f2211542aa82150d2116ee006850d022d0dde2ef857286cf128c4b141178bae22d2006c00d06ce224408b4367822e1e4439b806b06ce1a0433a83770b7623621b3c79106e2045c3388e2715960d9c3ae41178ece045a546c51d117e10bc45b4a5b8422296a321c42f086a10dc59f45bb86e21bda1eec6210da618e208bc79118fe2a3414481170b76190c035878b07a60f742088413094e22fc44188b3095213bc16c8a8f047a25b43ae875910f60e84198816b07f60ff44938a9b1172154c2a386b10be219840e483969537039458d45bb8c8614ba08bca8d18fe129c2dd84ef029601ac1e9852f117e22cc11e879116620e3c12e8293065e1d641958116951f1e442dd84ef04220b644b6854f0be207243f18254951b31fc3c884a709de052c1e988b3111e0dc43ae87590d461cd41958b3107320e3a53dca011a9929e643d88b9007222d2537c6c914db2314534ca8711710b766fa81b905b9299621582330fd1294626f850a86670f0c1994a33877a2d52059c11d016528c62a48cb0945f26446a6416582ca2b5a102c205110528ae15581bd04dd28a62c08599060e148a512cca31105286e60a87b494331ed409f4a0b83d230540a145ab8b56290234bc5b9110509f613e82c704610f6619f86df0d2d0d762c8835d0a2a08fc1ec420b8416220a34bc697147128061cf888e93ef1e5c38583ce93df08441d0415388562ba40a949ed9a6e19324ecc3f115b912b66d383f7095a35424e1ca2713d9093e1b1824e841f083c718800e93271b34543496f8dca1dda4b5c21108fd017e04b805e8ddb1e5c4ec46c19716107a259c61f040206dc5938b5306fa098411b850313ba12cc56686c10dd925061cd8c9b1282359c1ac8420851f19d438d8aa309b221f41328cbf12ea0d2c14786cb0db2283c493431389be07fc6e083130b49259e515847e86ab07d42d2431d8d06099c18e82971c160a4c020835516862fec40344e987f222ca169c0dd05a503de4e780f68457151c115861d08563592055c0ab09d1042608480dd027924d61e18a008d530dc435483990052045a250c1b9061106962a984f30d4e11145198375034a265c25384690dfe2c2222ac5211a5a115425084ef1ca62edc30e491b944e191248ac5910bb22d542ff8d6119ae0f1c53d4907873a129a278c4f10b91240e06387ca91cf1aa466948e58d1e10bc12c48df837608d246ac50501c2145a465cb0f0c7e277431d86d91196188c18f48a18bbe2172265c6f90c8d131e26384cb0a410ba617488a0849f093c45043cf879e228245ec9ef11410b7667a88a082a30544450401b85ba006a05ac0b5114122be16e8c748ea31d4445046638cc62282407c80f11411e163c288a0913335a44504893982e2282446c967114121e672088a090e721e445046498c922282434ca2f11411fb63f688a090a7303c45048519c1e2282412c869114120865a888a08f9b))))) (q (q (q (ReplayFast.packedGroup 6 0x1b24264820b0c1e1de41e38a27162d132662f8424857f22c471f887a811b1de41d9820b0ca6109415f888f065e264447483bd116605cc0d481ab076203cc18380fb11fa21ec046855d0992133c32688be8c37048438242e99172111417489cf0d7d12c62f185df14d61ecc37184b1097d0a2e10887970c35004e34182670516004c379845d0cb61d843138baa8de720b441a89130fb60462332ce15115918365c185fd08c217545b345f989a617e46db40959c2a150c2a085d10f1e335c6b08095109221bc23584670e4d17361fe86830556212419e81e30536029c30144a5894a128c3b385cc86c326341b08932864b046c3d3845b04c20c9414b407389aa01ca2ebc45d1405171e0bd84a6813f027404f83528b2f01341ea455d809a2ab227bc08301ea06ba276c15d189a1d4224bc74f1acd125634b8547041612466ed81ae89130f6c4b14411882221c208bc40507de045c4584483897615ec7274457820638b2221c3070a490b6e3b382da83930b9471541618a9205840e444118e6206ba1b0c6e70bc90ace13a82d4850b05dc0d4425b890628ba0c1c39b05ae28ba09dc1010eaa18343ab4123878a0242080c6c90b021ddc2eb40e187861df2044c1831171019e35684f30f2e24a2012c79301c21a840128d3912c5009601280e109da1ca44b0402580121e0c39489610f26038435080091936028c02d872909ee272c12d875d082a1044396809d07a600343b9813b050a00940448b6f00ce12542a88b7680cf12240338c4f024604040ae4025888613440128490850b0b7c53e8c611aba1574697800e8277118c332813a84b71da43848df9094e13444e38088830b0d84159405b976622e4070805b001a1a8400480a308c606142a8825b10f506165258a490309096e006800901c2016c231858101461a840ef81451272180c21584d3160e124202dc8bb001a002407086a10f261e2427b85810146016c53e887b02af077c490413b871e0b7a02dc2df001900263b480088017123422b84948013038435087930016016c004813b0ece129c27687031a7213dc3c589cb0e5a131424880671c420a14336413b81c21a843c98767094e13b438185c70f161d4c262876b0275002e00580e10f261a843b58767094e13b438185c709ee096c4e5875d0ea60d8409d848d0922019c6b38157084504ee38980e1001a118c332813a80b712a407087930d420034007805b0b2e1d9c25384ed0e06171c22187530e261dac09dc13b10ca23241fc88cc827703843c984a90d420034710887b072e15740ef8145020604ec24b45978b2e13b459445978d4200343c989a1094e1c0c22189cb0eba1d4c70b86651c421574246405b81c21e4c25486a1001a308423184a709da1c0c2e38443092200ec02d887b028a350a25dce2d1062393a254c793130503863c980e113060034035873707a6326c05188b3116e256c45f83fd0952223c0b585b30baa0fec5768073124e012c19e8aae80e71b9c2cb8073085a12ea2d9c78f19ae20cc56144a987f20e4e4fa88b081c3038400688b70f2622e4254806b117e277c37986c919b9038645c80e1116e12a403587930726028c2d9898487270034202859301ca223c45f887b02ca24dc1c940e1916e12a4035800d1a9622e44ff8593114a03a407280e1117222fc0068793085e361c52c8515047a08dc64d8e1510f61ec43d28e21106a1f5445884611aae287c49d49ff8f261cdc2d986f30a5e1b24575823d1509229600688b90b262292379c0a30b661e2a254c8b7117201ac45f8793001a12a437984a30e521f347138d870466223c11e852f193623a418781850eb201fc27d49cb8d46272a254c06b0951171e05185c70f151f362c0859301461e2a254c00d1172129c45b88bf18fe12a42668c9b0146164c52144cd89521e4c3c58581099a171c6c38a43046623a41874707938a1c1c3e68c4693fb3614622484790d21dac6fe4231859a08c21c0c23d0d1e0cc467586db158a0cfc1c0836f16a622442728a45108e06d45b187a693f70ff434786db067e0fec0618b2285fb06ac17e83b093a3155418386970a4925ce1838dcc91df116c23c48bd8d921b7c4e28646910716c42924871860e1a5c29145af887a249c021801f15b107267168e4f179a07242d785ee90cf150c418c1c90bdd20860bb800e8fa3016c07a81628d5f0ffc357475181de003a382c17303951c062de84a68b970f2c3a84185830a172a2e6c1850b9904060c28100811706140454089830a02220d5c1ab110506b60d68882835306a444142098412220a2dfc5bf110516f62de88828b5b16b444141f783ee220a03fc07f1105020e04188828343068444140f581ea220a07dc0fb1105081e10388828407080c44145c58b8a220a1e8c3d1110503be077888281e703cc44140818102220a043c0871105170e2e188828b8f171c441417b82f6220a0b9c173110505c60b88882833f067c441417782ee220a367c5490a81096e12d878a8d53385441841e1878a0782345c75f13f5170630f8e088167002405945618f2e1582278c02d0d51132e3cb89fe89871a5470943d58d26284a1cac9cf13d90e4e3c988bc86df1a2c1c9436d939e132a1afc50310cd0c0e1cd830280b3070402c43278d3a1702191c8e907a90af636782bc84fb273c13e42b186e20ac2171c69b0645) (q (ReplayFast.packedGroup 6 0x6ec3568233056a0ab462b803b00ba09cc0a1800f084e036c02c42b7978223120ddc8bf02fe22d446280250cea26341ee81bb06c21b9c5304297917e05fc45a88c3118a009433a861f0f26032414b88b1005a0e6c710888f07a608f4486816b116624cc37382b708d605944b8846711720b8661a88ba856f0ff415585cd0b0e164c1508927002e0eea14bc131117e05fc45a88c3118a009433a815b056e223c11e826715ca26bc49989ad052e117419e801719850ade098817f05120fe445141898ef20ecc03040c98192139c45f86e511861ddc65b858111661de463483b3116a082c3cb88330686194c19781ab0762223c03682b7047a0bda064c58f10f6139c45f86e5150e1ddc2c28595019208f4347890d02d635e441d85d90bee17d441788fd08c22e0a064c4e70b0622fc3728cb711660f44461888f03120e640644279949e104a0c4c8bf09ce1b942c7887b0ef232dc45987770b2a161454388b91162056c20088bb04f2175c0c488b70f7e08e412082e505da0b8436987dd0c421b0c39187cd0f511f760f4897a8f9b3194083826d18123092369cd790da624123dfc8bf0c720f7431f86231af23224369c50b020e30222ebc8bf0dca1de43bb85950b0a2a1c30f8cf90b8218dc11c82e11b3a213c1508905020e30245ab42799162056c45d88bf0cea06244ad4037917e19d44ad820f04f200dc4c0458f89ce160c45f86e511862a1c45c83070b1e08f4347898d0eee16042c2859502d618fc6bc842b0bb2348c291458f8406223c65b88b307a20e122c1c3331169139e46188bf02fe231445a80a3001a1e4c01289830c3e19d445c856f09ce223c11e816b12162bbc36487cd0b0621ec1988e150cca21242ec87251641160e45a8793001a028c4c188b9117e009433a861f12161b243e6823d15de04c40cd820d1162221c0ad8ba515c9139e0bf88b5118623143c980a3117e00340128675130622e42b781bb046608e41208583116e139c4588d35073207dc62b4583848208e421789e50d921b4c3e6831e8adf163c373896089cf05fc45a88c3118a00340518793130622e4273849d0baa160c33244e7918a00340ad88bf02fe22d401280a30f26260c45c861f06e61e94482882d0e42175a0ddc371117e009433a800d0f26263457783dd0d921b9c45b87cd0d5a1d743aa84d30e2617f45b58a028337028c3c98e2083131dbc25d40c9949e104c0c4407798f6077c48885991b8e2a244eb8adb027a06ec3bb86e309ce21143df87dd00ee066c064856e942b10bc1ae4229924e1f141148ba0833f067c1d84a13983a22ca3a8cb950c7109e63528de083f7021c268409784c2025c39d829282c70f9c3a841498a96052463381fb02c6250c13c8d66892f0194352849702c527fe46289cb878e253a4dec103021e38b445d45fb937a1b9442c8dc907ba23f42fd8955109e075c18b87c4938f1b9439f85fb1c3e26a22fdc7770bf623f2209c1f70825125e6138943092d26f62c8896e9073164c07288d510711ede1838d9882cb164c0b245a3942a168a3dac7b517fd168e4de8bfd0f6e1f1402985a2937b2c1450c46f78dee22d21e0c42f06be1e642c783c09343012449349858d0e10bc26e835f07aa11d40248461156a20bc58a831692c310d43cc493b84f619a2494c68f047a03944ee84350b2627ac0ef8b65161a0f744de4907809a2c0c0ff48fd9b921ddc31f86390b2a188453085e4919b16640ef860318b603944f5817518e613f45b28afa919300e445a432b8c3e099c5728373065522b6563878a914b0d8c3f044c7898e2c5a437c3c71351216e45983bf135120ce10583d1084920c62e589068fd7226c45c47e382421f8a3f0c20b07ce10923c4c8c311d21c0a3c1ccb711650b662da82d88efb22e43adc7e51165064e0878193145910a647484288ea30e6c210474f916a1d1e63488be80ab015400746f78056121a309c4f30c261bda395c5ad0e011ca634386d71bae2bda0bcc5a102f11c9e4618baf116d0f06217868d19ba18fc31b8ba1003a188c3d187eb048508063af850504020f0238cc39911c21bcc527870a8e0b1b2415846139c22184a381c39b1a991bce1b18399083d0bf60b982fc88231a5c2aa830708211b163b484ba8cbb1b1454f430182f606ac18083b08caf321414d462787fe1692312c5850baa19921a1c17304160d0a307c0db087915762e18087035d121612f8904887b03f40da813c88471ecc5b8885b06c9076e611834b04be1c62050c7e5014105be33d871b133902862cf80e50eee1b3436e81cf09fa145c59b884103b61f840a1816f0142066a20acd17028107ce27985530cd6184c20a85d103e61d62210c42303ee18642104413840e0272195c6f308b904ee458876f09d1022645b868108b61e3c2f185df178a280c32b865d021e22fc312831b116213c4447804d170623bc255843d124e02b4377402988d604ec389800d118a1434385820b0e5a1cac044878f0ba200a4309875d0a8e1b2445d877908b60f1c501848480530034462871304221e3c0de870b0e56129c2b2887b06520cac188820b0426134c3a3860f0aba1de40148deb0f66012469885208053084443d820b04261c2c0e6846b005e104c47088b307f222c4014838d111e040c662455d87660f1c017c30b061200bc045413b801a23143ad87550276) (ReplayFast.packedGroup 6 0x40c2a085eb044502f601188bf0db61cdc646800b00ae1ddc09c804f13520f1c0518405021e10f405e875f0a12220431c80ed04721f3a05ec8bf00461cdc646800b13521b6c29a85330f1a1d0439f846d0391020600588bf004626a41e380a30db61cdc64680570eee01cc4fa88b101820ecc065887b0272082c027858108d6101404088bb021e10f406d84908103002c45f802313520f1c05186db0e6e323402b877700e60fd445989f5116203041d980cb10f604e4105804f08d6101424a80db01e603ec21e800f020609d42a085d10bce17ac3c789430e2619a4419876d05520a9c30384a704e2027404080bc827316142ca885909ba10046a340cb80ae11ac051800b0ee622fc01186db0e6e080c208872f12fe0cbc6ea40c180ae028c00580230e6e323445f86db0eee26a403988b913c22e24217858913ea0b945d088b10e8a213c058c4e116ad015e02b80a30162223c28688b70182052c06540b18162223a065c4050016008c39b8c8d117e154c09c83b3078e0ef443d820b0d2e22cc4fa88b1137a013c21e80db0a4606a4215843f088e05ec0bb8cf1094e003c11982b28183002c0118737191a22fc36d813910f61ddc2fd89c70b0a0b9438f871b164627d420088b0816304e445f80230e6e323400580570182028c20286db078e0ef443d88b90eee16242cd8729086e144c058804f13ea22c4065843d04720b940858b0b00b104e60b2800a81831b6c5344057814622dc02b80c1111d015e02b888e8183002c01188bf10de0e7c06040579172028c45f80230db6002c5348211073e10143bb859f116e02c42ac806500ae1f443528035020624fc51e88ba826f0f1c3bc40b1801622fc01189a910da05ba051c74f0015013e0118737191a013c45f407380461cdc64688bf0db60932027c71f1951002e0bf8023117e002c46288b5009e01cc447823d158a20f2039c17f001622d4462804f00461cdc64688bf0db601cc45c85b70ed622cc15b88b1005a0e6468a80a3056a0fec05888bb140a09ec4c387130e821cfc3c783451b5102c601188bf0a8e2e64339827b1a5a279c48440738f2a11ac0118737191a22fc36d842f0f3216046208ad701b6028c10581af035202c44b681c712861092027c023117e1b6c26e8be506de223c1c980230e6e323426e88bf0db61cfc38b831710b22f940ad88bb009e21ec2008ab50f8a1ebc23a847b085a10cc56e8927122618042fe856d0ad604e409b876501a22dea027c04f117222fc01186db17ca13741b7888f0e6e323439f885908d628040a48307185e01cc3b58be707fa22ca027c0230e6e323426e88bf0db61cfc38b836f10b22a14061856f085e337411c82411076241423e87b901be013a0b0c521097a2c5a037cc2f124d002e0bf8023117e058446288b5001620f402988b100460cfc45f823d0f2a1cdc64686db070221ec18183b301460f4c45983fb05f201bc1b784e510860ff43e1405380460cfc45f823d0e6e323436d886b07020dbc14d863f1122083a005c8b702c2002c02988b8829722fc0118737191a1b6c38d861f131a1d040b6873e80a7298c462400b911e05fc45a88b7118a05840118737191a22fc36d800b11620e643b5802d1a2a22cc43d80a301ca0ad458d8c41086a20ec41787f900a6234413d845f1176321c1c64053804622fc36d898d154608e40fc400b8a1a223c0bf88b5116e23140b080230e6e323445f86db02d221ec12b86a5019608e4120800b1176043c50e8a3b145a117c60a8cc100a5002e0118737191a22fc36d854d08c60fe445983d3153e0324389814b0e7e134c00540cb84ae008c45f888f116e1cdc64686db150218e4311829711762a5c08783ff019628ea14bc54d18e1095e01188bf0e6e323436d871b0c3e26342e088fb0e8208e41a284010f6905a644788b50f2a05a4274420f982a005c3e34161804622fc0b08571118a22dc12b88b9041e09ae36288ba841f22fc0118571047a1cdc64686db0bb21e3c38f820f1a4d095e011833f117e08f439b8c8d0db6030c2b789fb16a605ac31f849f098621641b7843710061c7c5f38add058a0c8412b417d917e08f4011829710d5058645b81610376008c39b8c8d117e1b6c44788c511621dac01688b310f60ff41fd88590f5e1fe40be8239048209ac55188d115ce22ec49e8c0282fb008c39b8c8d117e1b6c4c686390d4a23443af817d11750ad601188bf0c420af2107c8590ebe14c42408ae682c322dc0ad8383037605fc0118737191a22fc10788b9111e231445d841d02c1083e0ad80230e6e323445f86db0ade216444788bb083a030c14b8239048200d443d840116d2168a01ac937130215441078035092d0a5e45f80230db61cdc64680c310b215bc5878b36837705fc45a416d8c6e09041a28bb482cb008c4d488be81932a7c32e8af51c85030610187b680bb03940ef877e80b31eb448287df02da2a4a011c8bf0192008c461800d13fd008e06488bf139622fc0bf88b511862314012867501920a5c43d81df187e0adc4588023111e1b8411e892902d62a243738887126620ec15087d5009a275c3b58141018222cc1fe8324804722fc0bf88b5118a00940ef8c3f0c3e0e643b588b300b20594039897100461c8434840238c3e20ec3d680230eca1f2c48180cd027901660bf88b507320dc44628793116e))) (q (q (ReplayFast.packedGroup 6 0x2c1f38405074222c408380db03520fe4459841f02e61862083c023117e1a3c1ff86d716a60e2421e40c18292008c45f86d70ef21ddc0ca819910f6275445b40b58016148426387310619008e011888e809303c408e8158804f1dbc6fd4023804e012405a86f704220e7c2968065001622fc61580231bba114a05ac0b50092009c08380c082a32e5c45941078e6e1dcc3cd88bf0dae1a1c2a988dd0e261c6c352893b090d03060dd80b5880a009c0a4810704aa002c4708719004e22fc0a486d7080a01243bc87770b0221ec45880b5137a21a424780c08093012437b8027009222fc0a486d70422002c3bc83b30c810126013800b117e01240bf86d70ef21ddc1d983c507721604459809f10d2233c1f788b1017a057c33980ca8297020c0074049809222d40a4c00b025b231464d87950b6e1da44564107917e002c45a8719135222cc1d983bf04161bca065c1b91aea07141d840b5917e1a1c36b800b0c3e1c6c5158b108093009c45f86d70eee16044d483b3001621ec45a88b7013e02d4459871910d222c402480c18416233c05ec1af0352020c4104049917e1b5c34387771352002c0ca81990b42163409e8143039e041c02480430d121d445f38b37172a086c36140b58766002c1df820b07f21bcc458409f916e22fc502894b1175020639682830169009e013888e80bb1dec48f84ac804f009c05e83ef0cfd009e02e848711860204356855309e6017443d800b1c0217c40068383004e02f445d809f07d222cc1eb8869144a002c6e981dd123e0fc408b83f306a6040c0528140817b017445a409f917e187c33a8469091a10ac49986370d921b4437187570e2619643c782190bbe373c0fc4027917e0ce433a861f0d5a154c279800b1c0222d41eb83050eda027c22c865b04ba0e5c0138129001e091c118409f8aa6306424685e71bf1020602e848700ba17c400588c31c020034040809f01da002c3518e010a8e09ec00588b507d222cc43480c0813f21ec286809f014722ec45f86750c3e22d445b845b140e1c8405184ad0eee1dec371878d117e187c503872108b619d41f88d13021a10242848507009225f43d6814308661f4a04fc09f08ce151c2a1853d020617442f3878f19ae1c84182887b001622fc45a88b707e602f46fb876d094e021c2ae8471119d02f60ee8dd302f2050461989a0813f119c308860b0a7a02f2040c05d0be2230c0408abf013e032c076c4651181032e2a382d9094e16a4520409f918617c402e808104f6002c43d800d116a032c2328e2f0e5a057c1f8811707e6374c48f81c1013d032e2a3808104f6002c3518e01117e22d4182884701830f5c013800f0252045a040c87b0016380428684670102030445f86750c3e003445d88b5116e0fc422d8a070e261c8405184ad0eee1b24371875909a611ec02484b10219028e0ee80a28183002c2a382d901d614f42e885e70f1e129c38985cb0c0a0582040c467001638040068081017b0c1443d88bb039a22fc30f800b116a22dc22d8a0d140e097438987210146057c05ac1b90659028e45f86751ba605e4619840f17de02b46f940818016151c075853d0ba218242f3878f0e2620c43ac405d918601743cb839f0016380469540678e4212d202ec8c30f2e002c70085f100ba154c0338a470c2501762f888c310f6002c45b8e010a1a0204659839913ea0ecc3bc86c900ba22ec044878d03c9017623387970a8e14f407585d10f1e1c4c02e40819162143445b808108ce028c45d810f08b602243c685368147151c09640818f2e002c70083f9116623844fb8367152901760d38609084d00de44788c3001602dc47480170b2222fc00d803700ba11ac2178d870ef6158c543823307661b2436886e3061e276c1af8a59003a12fc42787f5103621ec45d82430d52325410b85d10792020c2a083f9001e04a4458405d8036005c05b80371186017445b800b11d21ab443d83930b2222fc54386c90da21b8c3328b6b14061c4c392875715ba134c6ff405d90f6017445f85910eee1b446398b550016189425f881b00e70fe41e44037816e005c2c888c3117e002c098802d006e22dc346842f1b0e2a1c31886d10dc622c452c89db06be0dcc00e84bf109e001c3dd882d0d5208646b98dd908c100de016839f001623a445f86ad00ca38f405a88b102a2257c12e815b001e22ec7188551006e187c6998492802f005c45c40579496014e433853c802f006c44788c3002e22d44628025917e002c64d836b099a258a00bc00b1186005c45a88c5001622fc64d836b0a5e1e4c01285810c3e19d443d88b70cee203c38984d314061964480860308ba07340f481d7105e34d43d782691161005e49b88b5002e2312027c09d03720ec2011c27508a5005e3c9864a801722fc011800b00ae08f44a783c70fd210ac029801700e621ec2aa8870802f014c28688bf00ae008c027800b12de08f439b8c8d13e61fa40b586db16a615c419f817d15e2255c150884f002e1fdc14a4073917e008c02b83811079014e02b800b00461cdc64688bf157625bc11e89f30db61d1c2b888b51172318c54283810b12014c43d8b1d116221145048a7c80af223c02b846b0146101400580230e6e323445f86db018214343bb89a900e60ecc1e3804f13ea22c4065887b0272082c05e88bb0a8e125404080db087a) (ReplayFast.packedGroup 6 0x2fc0a581ae80bf0e6c10588ab1176017c53e40d58046006c014809f117e1a3c0518c730dae26a45a987770b122cc405bc00b1c1a002c45f88010f5a188438b86c305760b02051c02900160f9c46285bf0912156a04fc03f013e223c014820b00160f9c379409f8052082c00583e701ae22fc04f86d70eee166c2c488bf0dae1a1c4d480290046006c00588b10137026c039409f911e00a400588c50f2a229204dc8bf0016205440b87ef0f5a18845878ba10e2e1b0c01088d68053008c45c88bf01d61a3c014859f016e00fc04f80a301aa1ddc23586d10dc6146c43d88c311aa0394227861f013503ae01f80b70052027c461859f01461ddc382888e8147167c0a440298be222fc05b887b025a1a3c07280290a3a10bc21a83df159227c4675803f0016231445b88bb19361e542a680a3116203ac53b861912a2040c52e813c81472d9445f868f01462cdc3658b52805317c42c0811108d616742c580b710f6039445f812d0d1e2d9401f810700522f9c39f874109ca0cdc4fc412d816e21ec072803f001604b40aa8151118600343cb84f3113e203c08086fb042a19820a8c00b007e231464d815f117e055405b887b01ca147421b8687007e04b446289f108d6073c45d854d03621e540058c9b117e156c0838ac702a216aa0aac5f1025a02dc43d803f0016231464d803f02aa057e4588d15111d055645f868701ca00fc2c0855b0d92310421b879508d602dc0058383039e21440a8c1cd0e16050c1888a1a825b04b405b814990f60394546412d8b0204462f880b710f6039401f88bf116e3374083c6c9118a32842ad40b7807e084405b80d5807e002c04f87e5118622cc068c797079d02de01f88c50f2a002c4a08286816b03a424d40a3917e24143d28b0b06962d5a04fc175117d026e4f884fd120a213c71a403f804602da014c0e50521008e04d8697007e008a013c5550a49008e011802901a20a2404d8773004e1434005887b013e151c2a983a3014604446808d3f01a9027e04d80d10016027c6fb8154813f027c013809b0016230c011802901a221ec34b811102a2041c45b80b50a461244398815f035a0d6c0dc817b0de902d600580db119e2754166840d016a08cc6e041078d2e041a088c8bf0046026c01480d10a1a027c461887b0d1e1a5c005877907e21dec6218b8d0d921b8c1fb83e90aca22cc1f9876d1bce129c04384ef09a210ac6fc8bad116d034601388b4813700a40118027117e026c45a87790da22bf445f409f8052008c45f80270512002c39b86d7013e03442a385550aa626a435a8465027e121c6ae80d587661a5c5cb88cf116602f4065815e81a3027c34b802700521dcc39b879b117e1b5c011868f051222d41a4813f0e8a134c30e820504120e8c1f781a31161027e01488bf0dae009c3bc809b878a22d2014c1bb004f009c4e88028807f15542214027807e009c0058789005100fe01388b1007e230a045c76d116500fe3cb800b005208441e784e8804f22fc0a486d701a2002c04f8a63029200a42aa802312d622fc36b87f3117e1b5c23587370d1e14343ce88b10eee16842c6803f046608fc0138c2b001e148c05f842b16bd009e013808a807f22fc34787e9161e213c150803f16ad009e25180268117002c16688e101360c340458308813f027c45f800b10b604b2068cdef1165027e45f800b025a1b5c3f9800b005225ac45f812d0dae008c3478555116e22c43bc8777031e16842c6819907fe2d4c0b0809f0a4610ac3f48dbf174208fc3b0875f124e241408880d0813f002c014812d0aaa238461582cd117e148453280b481170da4045409b8eda1c42017c20b07ce1a5c0d481730742186420f40298292027c08280290aa6002c461887b11d21e5c279809b01aa22cc1df8def14aa1b24291866b03e61d6421f870b04260ca401740d58eda1aec491409b804622fc3cb800b01b62d9404d88b3077e1e7c1fe817918862954493866b06221c2a04dc55311c21db44fb809b03720ec406a802681830e8406088b0820b002c1f3820b01af230c040c8e90f2e1092014c09f0292035c43d8023117e1a3c46188b7020a036c06e80e3005222cc1df879f1b8e05e46218905031a08dc1be83ad044207fa014c797001623a445b8023051223844fb83cf010206e435884990051041601189d5136e2d940e681b30f2e002c47488bf079e132445986d10dc61e7c5b040d78046027c144800b11860e8445888e90f2e030633184e8813f052401188bf080a002c36b809f0aa603041f38697041621ec08288b1020e22cc1fd813f02ca040c21e80db0352071406b857d1c9d0596105869707ce04bc46781a9035e020c03f8158827f22fc347871b131a06fc55141078eda009a082c0230d2e154c09983ff137a10f406d852481831014060838308d622fc36b850d0ef21ddc1df85a10b1a21ec45f868f16a606640ca8a99091e2a245b2871f0e2e24140828228818321ec45f86d70d1e2d4c3bc87770332065435788b0813f052445f86d70e6e008c347828900161ad406083e70d2e082c43d88b7013e041c09f80db092a06a40d78465038a020c03f8d5d02b3003c1cb8171135504fe0b0804d080a04fc4ea81030366056459283fb116505861a5884c82b30e0c20283a515320e5c38f825d03f9041e0118149018221ec144820b0d2e)) (q (ReplayFast.packedGroup 6 0x8c2ca8585117e187c0ad80070f5a20ec4278827105e03ac04d876506f20dec3d380150866010c00c8932802b22fc33a802302b6001c22e85e5070e24cc00a8140800710140048025007e008c45f800b00b616042c2859507f2000c346803d0d921b446bc85f7020a036c09e89bd116d041645983e70eda02dc2ae85c70351026e0a38903027900f645f80030d1a008c02d858507f216540ad800700161de41e48815102e204c40d88270fde1eb4310809b01d6179401e863c81d7008c0f48b56813722fc003800b087218f41218005043a20343b24003807e008c02d858507f2165445f815b000e026c36887751af220ec2fa85f7104e20bc23080030bca32ec28540039082202c3fe87f5107622fc6bc80eb00061d8431d803d802a006600e814280070ffc0018023117e10040058cc704da0d4401e838b015e00640a140eb804622fc003800b01d6090c002821d10bd03ae45f863b053e188c63283ff04d9026e011815b00161de41e4881510260084417846119762d5a010c007117e205440b88270f5a18845d08639004210e201fc023117e002c34386d71352255c4aa809a804b22c41fc88b3080a002409880250512002c01f858100b500fe1f38323007e07dc10380b7013a230c1ce83cb0372171c1d8403f874200fa06bc007117e2e546168636816f0f9c0fb82070c3202740dc819f0615028e45d854b00ae1492004c007001221ec05188b88013002443d800b07ce008c0b1820307361cbc05ac8e9083d0026004801b10f6028e2e2800b07ce080c18381af1bd20c1c2e2870880e7008c26e88bf08f60f54230842d16cd0026004887a807f0f9c20f4009918a0024458801b007e13a202dc3f9006d00fe1838405074a00dc2c08d230a4900de011800b117e1dec3bb8c5b07921b8c40b881300e61eb2012c8bf00461a3c36b89a912aa2d4c6e483f9016d006e00388b8801314ec01140078a1a006c45a88bf0046143401b8007002e1a3c005805b0706028c2c988d5016a230c01f8c9b00121e4c710887b004a077c07281570bfe04f42ee82348147002c1f3805b070622fc011850d006e001c00b868f007e028c67588c31afe0024297802507fa187c259858117461ec43d286a9106a17644c5845d197a196c13287c48147028c0cd887a8147001c461405b807e002c2868007118623a445f8023006e005c144852f00b60dac3c988b100222b940ad871308b222ec3ac875500ae122c35840518fae035c3d340078a1a006c45a8105070603ac45f80230d0e143400d80c3000e164c0ef80e515f224e468d88f90ec610dc70a80a317ce207c18d831506322c2c3a088390c6a3422003c8bf00461a1c08281111afe0ff4061838301d6001c17f81190146138c0f48a0b0c0204f458a86310bb21f5c02840a3917e008c34383fd07f6030c051850d0036002c4028b0b124d046645f80230d0e0bfc1fe83fb018604141c180eb161e2c744ee892715821f540f48a0b0c0204f431785d900a32e8c08d40078146223c45f8023001604140888d7f07fa03ac07380df00a2001c10c81b7154614044c288bb11a222da028c0eb01be039c01188bf0d0e030c028411180160f9c08280a30e6e00dc011872f113e0e6421040a3814622fc011868701d60a3c0618ceb07f60ff41fc8047163a044411b8b3b0a0a037c1bf8de310c20bfc49340478fee1f14023834b163d03ae43d850d003622d408c80eb005a223a08cc12d007e1dac45988bf00461a1c1fe83fb016a164c68d88d501861f14088c863163903ae43d850d003622d407580231162056c0888023117e04b42c980c311aa002c26e89df0232361c074861f0e362aac35e40eb804622fc343812d0b26030c05a8d1b11aa22c40ad80eb08020ffc3d4412d8a1a006c45a887b117e002c082839b04060f9c20f83690c320b5c12e8aa314f9046645f80230d0e002c21783c1114e11d2088c02302b622fc343850d0036107401ac88f117600d445b41078116129a082c8b107f2028a075c68701ae08dc58e87d481af097c1bc8118814735fc01f4051961e295c32188ca807f231401bc051006e008c45f803f119a21ea01fc87b006e008c2c888bf0d1e1ddc37186d10ef6318c286801b0016285401f86250cca35b425f8add10360fec1e440738baa1aa2028c0370a1a006c02888b4806f143401188bf18c600da028c1310046164445f8c630ef60ecc0518073118638840118591117e2354347851b1c2a1ddc37186d10ef6318c4588a15007e031402840738262002c0b180728147008c2c8877b07661dcc005872f11d2028c1cd8bf501ab22ac45d40a3826201cc45880230b2222fc347851b02b6008c45f8131014628541954051961a145c3b18051090a0e2a062c0231a1e30c42ea8a8b15f5028e01188bf117628541ae88b70856381c3508551091a1d2c54f4073804622fc2c88e150ef61ddc37186d10a1a006c00588b100e6008c2c8850d0036205c40c87ad0fce17545a28d6103dd027e1f382fd0c3101662a68bcc8053100402c4023804600a445c403f8d1e08fc3188635040209640628518805300fc04f80290209027e05188bf013e1a3c63980290416008c00d86d713521ddc5a985810b1202dc64e88bf013e1a3c05186d70eee160409f8a8318e600a4105800b07ce03541cd805f116e08ec69f88e501b6) (ReplayFast.packedGroup 6 0x6c01188bf000e22e401080170cea00dc015888f131a1ddc11f82370b02110c2ab854b116e22ec2ec886500ce344a01bc01700020064010887b004607ac00187770b0a165445f86750b82187c31b803700761e3c300872109be2fba01dc46b08ce22fc01185d10bb21e3445d8a030a8a11bc69e4037917e008c00382a10bca1c844118a0310ca20ac22e40178046000400c8017000e22e400d80210056223c00188bf0d1e2d4c1c187790eee16042c2859507e60fc420484071646110c2ab854b116e22ec2ec8d790c022e8426f84731a160a6200bc0210006000400c80071172005c43d802303d600dc02681410206045a01bc87b117e008c3478b5303d61ddc2ca8585000e23f411f83f307e2045c01e88a90451005e00188bf00020064011801b004221ec3bc83b303d61ddc2ca85850b020fa400388b90016223c13d88b3002e21a446780bd006e0fcc1f88117080e040c0e08a391812050444688c3124e00ec351862114be0aba01bc87b117e008c0f58007001623f445b82330d4a045c08181c1028222346d84017991a002c3b688bf0d1a008c00085f3002e0e746234003800200640108003006e008c45f803f0eea1b8c36886d70082323c4ec8d928083008c45f866516d61e3450140378042006c1c1807d0002006445f86d71186008436886c9004617cc00d8383001621ec0f583f1006e17fc30184d315da223c40788b6806f22fc01181eb0dc61b442c2877510762d641f98cc70fae029468c8cca800700840008019117e1b8c36886d700360e0c0118007117200dc001887b007e1dd420480411176152c0928094808324840114003804607ac01f8775124217fc2ea83f1000500fe45f802307e22fc41f98cc6806f008400d838300fa008c010887b117e000400c86d711861b8c36886c90be6002c4478853002e1c4c43e8bef022e040c6044021800222d200dc001090d00660bf88d2802f001c45c80230016214c38988650f1e00262e880248003001c45c8009004622fc000800b0b8a14bc00b8019051e230a00cc8bf0016006400085c50a5e32340048023002e0e0c00d83fd00422d4c46183fb1bc6011c3d98d0b106a2b3c3d280370bb224f42848532806f008c23088bb136a1b1445b40218036002c00c80010b8a14bc6468009002e0e0c3b98405118622fc36586d900460fec1fe800b008e1ffc409884f10fa339439d85690ad62dcc0db87a505860f341bf83ac802f22fc00480230002002c2e2852f191a1dcc2028007002e006c1fd83fd00421c6c5018b1110fa09bc36c86cb16d62b742d381e913d100860118001001617142978c8d00360ff400b83fb080a008429588650e2600dc01f8ac70aca2c8c68c8804807f0064000800b0b8a14bc3b3876913ea129c14e8087087e1c24268852101f603cc24589c1001d00de00080170036008c45f800900161714297802110ca1c5c38985d90a5600641fe83fb0ee6001c36c8739136218042d381e913ea174c70c829c8043008c000800b0b8a14bc646801b07fa005c1fd83a5080a00843648037158e225c13785650d8a1c5c5918895100a305403940378002002c00d83a50042102c1ed86c90032002401185c50a5e32341fe801707f610141cc827b006e008c005880516461594253403783d2305420a4021803227d4000800b07ce17143b487670f1614bc00c84a7112e021c4dd86b500420da41ac841b193d00863b3878507c20b6a00dc8b30ed6000200cc2870001005e3b980230016005c46185c50a5d000600088c4800722fc01187770dc6385462d84bf124e1f6c65e8cc915b5000600388b90006006c0058009117e008c1448383080a00fc14788c311d200643bb8c5b006e1b2437183fb000219942ff85fd08d61ac42fc40018706008c2ea8add03d2000200cc00b0012008c45f8405070600fc14788c311d20f9c00385850b2a00643d187bd0042335c020807900860a840268a0f124e07d43ee4043804616542c2849f100622fc30f868f001624cc1198237120a0b0c31b80bf0d921dd418783090106003c16688b306fe0eb40678764808322fc011868f001601045b98a0f06a900861c180230bee000200cc0230b2a161445f861f0da2310c00c8d9d06320082000c0230bba176400387ad0f46127c3ec88230ff60004021804d13aa31240a040438046176445d85d1117e187c347800716d622dc21c865b0d9e24cc132828d1a7900fe45f8023007e23c43bb8c5b1c2a1b8c021878f19ae35845614043917e008c347800b0ba217642ea802510760134306882f118e0c4a01fc8bf00461a3c00385850b2a00fc368862118862d4c31c823f007a335c01083fd074e2184021804d00b633843d28da3053234643e2405b819a031c4db4043917e1a3c0118b53000e035c11480cd1979008645f868f00160f244088021103a01345078402807b008c2e885d90bee00f4012882d009a275466787a4807f008c2ca8585117e1a3c00587ad1076213c40b882f007a335c6bc89a9008e0ff41e4403d804617442ec85f508c22e0c012c8bb1c9e22da000c00100822dfa00dc003111e002c00a4019917e187c3688c430752367200ac39907ce09e43794003803623144588009004a10140018019002a016a00cc8bf0cea187c00586d118861c846ce898d0b8219641fc822104860f243f88816802b)))) (q (q (ReplayFast.packedGroup 6 0xdc2aa8211006a01242dd8465001e273c140827d104a1ccc33740378e5e30740b1402f80021a6c05c87ed144e119466c899f01e2047406c857f094d002e43d89f5006e230c4478695005e0cfc1fa8167133a22cc2c08713001622dc17383d904ba00f4047402f90f627d401b88c3111e1a541c1802f006a22dc01f88b30086011c02a80db119e26dc1408b00808f0fec6e38def0f3e1684366884f07fa011a02ac67307ce082c0d481af038a020c03f812f02b1010e2c08dc70d2d00fe0008035116e21ec4fa888f11c21db401f846501961ccc337825d03fe08cc3b786f911e500fe000876f0a8e1154253402f800621ec4fa80371186223c34a850d12ae255401788b70b2e137463d803f11660ff41fd85af0e2e1b3439f403f800221ec4fa888f116e165c215876d007e233c4e78281046100fe3b785290b86129a017c0010d2a394401786c90df222ec6f1876f0bb222cc1fe8dde806f27d4010c0010d3602e439b887b111e00dc01f88b7009a1a64173825d183e19b4253845908ca15943b78b8308f214ac45983fd077a12ac0108b32807f000434d80b9088a39444cb86c9094e32dc338403780021a6c43d87ed144e270c45b86450466013434c842b03fe11e412e8e36800f2314003887b090e00dc458803f0aaa08444e883c70ef21ba436f86d511861dec61987970b021ae46bc403f9a0a056c45d854b060e25cc44185810b86129c165808a806f22c401b89d1007e00042aa89cf18561aec22a85250b0201066e38106807f00044588555007e16a429083f91a6e22ca01fc00111621be43268d450eda13a201bc00102b622ec2a583f911661dbc69b80f70d7d00be0008e510d3a1fb40644007918a001c2434025800221e43b786f8804300043bc8c0d0d922fdc322882f085635c2003c0070041008e36f8136801700044d2869d0466285a003c8b1000e002c4618023004a22dc0268037005e22ea01bc10f032628b40a081910ef500be000854707f200dc22a88b30b5221da012c001006a0f1c1224023916216645f086fd0ba2056c012400b800222c4144800b034a22dc0268023078e1dec2c08193006e22ea011c001034a1e5c34d8a2711d2049c3aa400b80021a6c05c8c1d0011001e00588c3000e1a5c458869502620a2420283ff004622dc026803711760fe40878a2d1166050406d81b5005e2c9436f8b84806f0fe401e88b28047000434b8553137a183c692400791621a544ab83ff02b610044aa88bb000e22dc4da8917156a1b340b0400b9162000434d800a80430084011803f000222c444780370d3e22f42c087791bde22cc247810f007a22ea01fc599006f0004447869f117a1dda011c0211162101401180370dbe32dc0008697116600f445d810f07fe10f406d8d06807b00042a38ccc807723dc000403784161a5c00083e7111e21e41fc86f9060222ca01ac00106ea1be4728402382b6008c36f87771176001c45b86930271008e0118001111e22dc43c88730d2613740a94023800e22ea010c8b10002230c44e800b81720fe4004ccb51165001e00084bb0b6234a2001c62d0003000c0118001089a05fa001c007117222d400480030016008c01a88c5193612a44618021195e22fc61a845917a900860058035118a326c25488c300021dac4598023003222ec01081d3116d00d645f839b004600042cc8035115622ec2ec89710eee31bc36886e30cc900d600080230016259c509402180460ff41c18131000211ac46188bb07f6176468680230bb22b9c3d78c0317b214c200cc02d0736152c4b28125016631445e14009916a0a1c0058003118a0004011859911e222fc00482890eee316c70a86c90dc622c4461801911d22b9433c8725006a11ac01086b103c617e4037403580462dac3324019917e000401185990eee1b8c70a8c5b0d1e22c40ad88bb0a96006445b85b30ba2175429e884f08b2006e50f8b568033120c01140098006000401188b1118a00242cc88f1117e000401185990eee1b8c3bd83b3140230744598c5b02b622ec44788c30032006c01081cd0709008645f8001004616643bb86e318b630fc301884f09be2d5a00dc8bf0c3e008c45b86651c7a2dac4df40198a96008c00588d910d2003c08f8094801322fc3468675004614ec01a4003800e22e445a800910f6000c01188bf0002077c544868f187e002c64d84a9118623e4147801916a6006c5e7803d13d1006e011800103be22dc06b80dd021204f422b88ba803322fc011800103be0a3c4ac88b70032176443287390c01006613580228007002c00188bf0012326c44784a90732230c5cc89f4801321ec00188c5003222fc01180010b3231ec3bb8c5b095e002200cc0230002077c00588c5111e166451183990eee24841d9838f0d9222ec139853914fe0152001c287118a001c45c80010046166445f80030eee1b443718019116221ec45f8675004600042cc88f103be180c4888c3f14a212fc3fa883b104e008c00081df117e187c003800b16d62bec2f2865b014e18ec10c814301c6090a00cc00910f5005e0228478801322fc011800114461a3c2cc88f10016077c03b8a890c0630fc70a80dd120a08dc18980c4800700040118599117e21ec0ef80030c061ddc26a86d117c2294445840038002008c2cc81df17c2248400440018002363c00180010032) (q (ReplayFast.packedGroup 6 0x1c45c88c5111e024c2ac80bf11861b7c34a833f0eee16044ce87450e26134c54f89c90c2a22ec22c85d1179102fe09b87970dda13cc26581510e01024e458800711721014235805900360e8443d8255017e0f4445d8061019203ea036c059003601b445888c5012613a2056c79709e623a4012875c8127223c00388b90416101423583a5025a22ec06888c30d2a2e2404983c9102a205c40d882f08be2f242ef85e31082362436687170e81024e00388b9171204dc23587790c662fac364883b105e117c51d8103027e00f40b58cd102ee03bc06c406d8036101402c846b000e22e4458887b04aa02fc09688ba80b3016424340699b02024202cc2550036016403683d110fe230c079820b000e22e445888c5116e1b7c34987770b02162451f809308ca02b407780f5001e09d403440ad873e0f440d481730445024e00388b90a561004056406d8036016407983d1074a082c00388b91162231445b887b0ca6230c34986df0eee1de42c0806d0a562a742af85d10f1a18542698bbc80db1a4c36f8a3f0eee16243c8820b080a044c03680ad0126042c21e40ad87fe108a036c58101b6144c2878117035e1d94113862903aa01b410f884f026a0bdc4168b37015a11da089c76306f2045c28c84310052244c089411781ce2ff4014811390aa03f638b836481e70f44097803080cb208c0244059890e0954458805900360f440e1820b0ca6032445d814904160f44329840508d602fc43d839f0ab201943e8811312ee003c67d8c92817f14040878a9d1476178c1ff845f01fa20b407382251439016600d80f30386231400d82b111861b7c1e8820b00b2045c1cf855900ca044c007806700f101663bb8581022e050c05f800f085605dc0d480db00b2254a079c0f3025f04641e885ad009d035e0b580d6825b04dc0978a9f025a05ac13f819919f507265488036838f23140e2c59102cd006e035801a8387001c45c401b803605ee00388c880370b7c0bd801a82eb0f4454386df038a230a00dc1c3003604ec46281310a56101400388b9116216445aa8a871a0a0ecc17586d50dd21b7c17788c3041a05d46f58d79107622dc4178461038a223c34c829304c628820e2c2030709070e00d813b118a001c45c85910f222d5454382eb0daa1b7c178887b1162230c08f8175116e36b43ee888f06e206de59b85d5036e2d120bacc21018702cc253401b8276046416f82550a56070c46288e1074a00c42028007117222c445b888f0b222a1c70a801b11aa05d446180c30d9a0ffc68d890e82eb1a640188405000e1cdc08f88e9038208cc3e08459143e189c32b82928063001c0be8363006205d20e1c0f301f505ee0038a6e8037001c45c88c5116222dc4478b550d320f2440a8813105e118400d404f82f60c0410381f7009d032609b80c88383022c018c031061d051e45c887b116e27ac44740fb826e118c3e0813e81e705f40a3400780d6001a010c0f30252324401080d8807f00fc07d8528837f13743bb86dd0d9a1832079c00f0b6203cc28f85288377223c43d88b70b2e230a0dcc699009a11e20dbc5f90bf906ce3cb811f0386185c27c85b88007000c0ed400185d200020d8c0030b5d06b63838000817302e400041a78bd200020d2c1a50001068e4758000833f0e54000419b91ce00020ccc9c30001065648d8000832728c4000418f89e200020c6c27d000105fe129800082fb27140004179849e00020bac649000105c6125800082db0db4000416b939e00020b4ccb10001059600182f482bf1304000415986ea00020abc3270001055600184b682a70ed4000415185c60002038c00300e1052e449800082931a7c0004147910a00020a1c999000104fe5be800080d301a4000413980060bea09bc69d000104be5688000825b2cac000412791da000208fc69b000103de07b8000823b341c00041198df2000208bc251000104460018bbe82130b7400041078f920002082c70f000103c60f8800081db0cec00040eb99c60002071c3af0001035e5588000819f265400040cd9a520002065cca70001031e1678000818b1a1400040bf994a000205ec94d000101ae0358000816728dc00040a780062e0204dc0030dd50256001883e811f000c315408b928a000203ec9a3000101e64e9800080ef000c49540738de20002037c3eb0001019e124800080b71a9c000405588920002024c0030875011e37f80008087112c000403f88a2000201ec645000100de3238000806b1934000402b8c9e0002012ca270001006622080008017111400040098d560002003c8c50016001c00088b51b0a230c34d80b907d20022003c0070016231400088b5003200ac4478025118633dc1f488b30ede1be47288899116e00bc2aa83d71232003c4e782810d0a0b54253402f92aa25fc6aa86cd12ae1c7c42781ed13d21dd45394025800204c451389c3005e22644e7852b024a152c0078c2b030e1504328887507ae00860e385ee8033000400c88b507d20ccc6c288b307ae230c01e8021034a03b200cc001116a21ec1f488b3004a1dbc44780210df23944393823313d9002e4628007001600d41cd80190aaa084402485bb1a7e003a00cc001003227d44478037088a39442ab8a29133500de00088bb0bb222dc232878f0e26199c1ec869b118500d60008019005e259c459839b118a) (ReplayFast.packedGroup 6 0xe842358405116221ec4478011009e018411981330639013e1e880b7023215dc02740618a1a1dbc08c80610b92131401a405982fa00240e44029805222e2022c72f0e3613644718742805300a44628059008901ee00184d912e90166001888f00b224c43c1876f0eda129c05980659186017e19f816e80b3000c005816b01ee02f42d88077019a32ba022c033001611ac4678193117614a42c085c30b62129c35b85d902ce1ddc37486648067000c00588cf032614a445d85b10232038c03d402982be00a40af88cf000e16044cd80ca8053233c0038d210d8e032a003c00b0a51000e0358029000e000c00bc8c5024622d2001c003002e00a400388b9118a22d40bd8091010a01a402282050766047c3b6872b09ee00cc049800f01de0a12019c11f12f2055c27988bb0c2a140426d40298052005c0018007117223142cf8d03000e22e44b3875a805300a400b820300060e6c01680071172231444788b70d32017c02c88c31712019445d8033067e267436f8a3f0f021c7c5358a53072100ce1cd820307ce00cc20f4065824a153c62884ec80b3001c45c839b0e6e047c3cb8e2102c60ecc3c881890ef618cc6068d790d9216042e881850ac21c0c02c874d106d017e01488b7118a005c001802d111e017c461872f07b2058a02fc0071172047c0c080d480ab059c461403386d229f2014c0170006001c45c809500bd005e00388ff116a00a400b8003006623144fa8383000e22e4003859f0ef60ecc1e3887b116e223c0a28abd0d3201344db89d5173e226c46a81cd1316046c0408b6d0fb2362446140338052000c4628007117221ec2cf87770d92226c0474029800e23fc45a8017000600a4019820b000e22e4462887b116622dc4fa888f0d32013403a85810b5a16f43bd877705962b2455e84a707660a9404086b711860fec02a80651b821cf439d834b17061e3c53583b680cb01340b2821d043e2db43b2834b0a0614445cf892680ab0a9423e831f0e7a2db2019c00713ea22e41d288ff0706231443d888f116e1a64026803105ce1e4412e8397020626dc0a080df01ce06d4019811f11861b7c19f8167153228fc5b6814c806706d412e866d08b2222c18d8b2480631dbc1e8820b02321db425385bd010e027c0d781ab061e00cc0bb80fe8053005c001820b13ea00a40e1813708d6001c462887b111e22cc03a85810b5a16f456487770596129c36480ad0d6e00ac46180551712140445089f114b2007c59f4029838623143b783d113ea04dc235820b10f6223c014879100621b243b68777094e16042c4801909d6011c2678e5d118606bc45d8695067e1e0406d84b90f460194497403187a21dbc014879113ea223c09b846b011e140442e85e3027e08cc01888c30d2a1b7c19f8331148a0a4a014c76d0232129c2de801909d607ea00bc007000605ec04a801713ea051a00bc17b012a005c0bd8095000627d40e188c507a20e9400385911c2a2a1c5aa88ff10f6223c45b83ab1b5a1a6402681bf0792230c40a8029105e08cc230831308f5005e0e188c500da0f9c00385911c2a01b400b88ff10f6223c45988b707561a640df88c3005208cc6e083fb1ada169204ac0950005015609b88bb1c0e2a7c6ae8713001e053c3c7402b80aa05fc01540958386231409b8a8703021b24047c1371176381c54f8d5d0e261e3c2e88c91001e015401e406d8b220b2c459406191c2027c20f40598e16153c0d9400380d6000a022c3c3012100c63cb84f302a20d0c419822d076100a6003811f11d2007601281c080370e7c002c3711a99000e0018007117223142cf88b1024622d4002888f005222dc3bd877707660f1c46a801b11860ffc36686dd014200c42808a5913e210c40c58377109e007448240318b3e00c40748191032e062c028883b0a0615cc2f087af00960d2c27080ae806313f428e883b0862014200dc01b00c227bc0404029826e001c45c859f0eee1b2407d88bb14b210ac01e40058006231400388b90b3e340c0a48007024622d445c859f0036001400bc7770ef61b241d98030800b22c40bc80ad10f602844614003890e01b402c8007003622e445888c5116e223c34c80030262001412a8791002e230c36f833f02ce05843c08589166d005e08f8797002e119401488330e921f0401b4029823e199a00bc797023e0f4410580070a9e045430b898f020203c2002c0071172082c20283e70102230c1fc8699000a140402283c9102a205c409801d002e00a43b280950d9a023a00bc699002e023e0b08b56808b2e243bc8beb0c66213c24f8841002e00743d8808f06e5007612f8d7716ad005e34c8431008a24bc23e801d0e7a0a6a002c69901620f2440a8811105e212c230801700a200141b98095093a03f2058c69917121de45f586331076213c417885508c20d9439c847b00962d5a049c00701ad00a61bc837b0f55005e218801680070164462888f00da22dc34c8007117222c400d83a110f60134001825507f21e4455b83d100c2230c19f816709721e042c48028800722c4447869910f6001c45c804d0592082c20283e70126230c1ff80b1021e2a7451681410bc6039c0018b2481630fe405f83c9102a204c417846101622e0a05fcb890ef22fac319883b0f5a20bc42b846106ca1ce45c140938f2e10a2036c48700da006c105813700b2))) (q (q (ReplayFast.packedGroup 6 0x99402a858100ae10ac03080db0a51018600185950b0a2b6c4ea829109e9015e001804d037211f432a85f50f1d01563bb8dad0ef500fe462887b00aa23a4012803e80ab000c000846717c2077c02a85d119e6050201fc003000222dc462887b00ae22cc1fd803f1176116c47788650bb232ec6a48721021900fe02b83e7000200840b580c7031a0c3c3b8841300fe15fc2bd809d05e6072a010c00308ce233c01f85c30b62129c0d3802080b305ac01b403f919e000c233803f00430084007405787ce1db43b7819f016e129c467855c806b015c01a88b880af005401683990e6e1cbc027c0030002231445b887b09ba2f9463d86df07ce108201ac015000601c41cc88c306e2049c00088b712e222ec53f807d001d00560358015006a231445c82df04aa1664511854b0eee0f1c06786c9033e30ac00781870a4e21d425280430af2129a01ac0150006000423388b905be152c02b8972802b005401a80010006231444788b1116e21ec0088c7b17c21c946cb4035808e00ae1d080030002236c462888f116222dc43d88c304aa099c1e882e711d2013c20f4015802a22e200ec17d118601c400e401580060a240008405118a22c445b8681002a1cdc38d84dd12ae0fe44aa8be50e5e1d0c20083ff11661b3436f832f100a02944708dd507aa06c443d40159162230c03883f9116602e465a401389b21d0a000c06b118a00ac0098211002a00d4000802302f2011c23f877c808f000c44781331161000628680350026156400a8023000100d60018013008e00d423488c30026156400a86ed09e6016c524828b0aea173a01ac0130ab2230c37684f30f2e00d2023c1a5118501063858419094100ee001859f16221ddc0de86cd0dba039444d8924806b26e40808034805700ac00a8047008200ec0158013002a14ac00187770d9a1b7458881bd10f622e40a28924808f21ec3f588ba808300ec00980151186340c023403b805600542cf88b8806b26440b8402b8026056400a803b0b0216d4020401380262312005c00b0069004e009802b002a016403089a7078e0efc45d88b308fe07342ec891080c3002c2ab8a23078e0efc459847f1ace063435f405985be004e00988c4806b016c0ca40138056005401a8131002a0184455852b08d6223c00185990ef61ddc45888b9078e04cc008872100262c3402c4061802a34140bc40358326002c2cc877b0eee30ac1e386c902d600d2015c8c50056005443d8055965e2f82015c8c50a5600542358055070600ac03080030b3221ec45c888f01ca077c3418a89027a2b2446f40618056015400a88b9073221ec0ef80e50cbd015600a802b009321ec45c8139116100ae0c980db0a9200542cc878710f50056462801500560154024806100ca000a030c5590dda13cc3cb805b05160404523875280ab000c00a802b00921a0c2ac804700aa000c1cd83e70416230c38d8b11083e174419786190e860484269815d0396068430a405591620054023802b009201dc001404980aa012446183f511660154024820b07a2000c461871b0dbe19ec50086c080ab05e444740498dda13cc3cb85ad1366223a015c8c5002a00ac024820b00aa230c0d280ed116622bc51a405580be000a024c46b008a011c105887b1172230c01880750b021cac35b8b8900062b243418b11128e06f402a892501ce1ec4024831e80ab177c4f880e71209011e02d80ac808b002c2a986970a4100ae001801504161014447802b008a22e4023838300aa230c36f816f16221ddc1a28335037a207c2c4859b1312249a02ac3990f2e0a8a023c003002a223c02288b9005611ac4588047118619ec36f871b02de2e2439f83ff08020d1415c4047856201cc023813b094d011634b800702be233a015c003111e002420280ad008a05f446188b10e3619ec1ff840104de1b2403c4015802a00ac03088c502620154455891511750156001859100aa22c4040c26700db000c341877b149a1dda02ac59100aa02041e8806c8103080c1c2888e80c3005404080611189020600a816301021cba042c41f0fc61862040c39b07ce080c05a4061800611ac098802b02f2018444788b100ef04cc46140618006164444784050e6e22c4008872102b61ddc106801300b30d5c04d403d8736080c455876f0bda107c30d8990805722e4014c557060e05a200ac8c5005200ac00a88b3115e2d52015c03d002a00a446280030b220114235840510f6223c4598683150e1b2402c88c3005608cc6b683fb07fa01842d287b312d20d5c377804990520122030c0030b221a0c6b683fb07fa16943e28dbb052501660018a870d06164456483e5171201641af8b0d09fe039c02488230f861e8404b821f05550166001868313261e8c4278823105a016402480a71b5e075c645405980061a0c2c8896914b21454073845d0ebe2844345402b800601141f388e900b6022c184830f005610ac117807f14b222ec1cb812905e60b1c007404587ce00241b1817d07320ab413b84130de500f612a8015802a00a4462876f038a230c3b680c280330f441cc8a4f082636f469a4015800600a402c876f002a006408c889f016e1a0c076804511e9006600185910eda00543b78383074a11ac202887b111e04642538b551c2a0eac00c83c9102a00f4417807708ba0f9438e881e80b32314001802900b2) (ReplayFast.packedGroup 6 0x453c800300020014461800907462c442e88013008a119c45b80471112273445d40138002000c461871b0cf622d467b8013111d002600080090d2e00441f783051162068c467811c8013000c000800511861c6c43288bb00220fbc18288b1035a00240104005800229e401180010006001439b887b0032069423388b70d0200541d1801107ae0fc4447804d003622ec22d81e511de2e0c2f184ab1bce2d3c1a381e71b2a007c14d8b6d126a059200dc0bb00ae19ca00ac00310f600640d288b70d021dcc2868005002a00441eb8e0507e230343bc86e9003622ec22d805d068229ac086401b80061cdc03881a508ce22242a380f91a5a179c00e800e803300043b980050be6006c00c83a300221134182802b00c200863b68021018a311a015c02500b60164019401b8666004200cc0030e6e01c40128109020e05f470081050086066c3aa84fb01321cd200ac73700e200940be80368023000445a4005890e000600880050032005400185f10512000423388b7008e0e6c00189cd162222ec2e88a70802b000c00c8005002200ac02f802b0512000445b8047073625ac4598015077e000c4e6801a802b0a2400a80468057000c01582110d060a2400088b7118600b41e38779186630343bd86e9109e167c45c8555006222c41cd825a8063000c1338b57067a012c14c402d8006000445b802d073600c445d8a7504ba060a018c0030002119c2a789e2805b000c00088b7116200b467688ba805b000c458826704aa0f443cb82110a9e045430b858100d900ae10888c311d21c0c3cb83cf04a9006600c802380d6231200cc003000a000400c80231622177c2f180030d0622dc43d845b17b62e0c38a871d0f8a135c42740238006000400c80050d06004445b887b1186116c0268b830372134c255802305ce01541308da700560f1c1698c0d120a213c5448845015500ae0018001003214ac00288b708b621ec0088b8309a6008c02a8da70b021e5c105861d0abe14340468dad1bd9008e00187970002009447487e10eb2226c38980888033000c002828900322c442e880010e6e1acc3b9801108ce22ec01580351112082c01880750b7a1cac03780f08033000c00286830022000445b88bb10f6230c026879700320b9c02a825d04ce099413085811162283c01188b3077a00b40e6820b151227540a080dd131500b60018683045628d2011c797080a0e9440f8397020604ac66a899110650066001801111861e5c43d8001116e0014144846711d203043f080231166006433140238fca371c6f7879f1172055448e8888803300943cb83cf11c207340208233120d001600c8005111e00b414388c4800b004400c888f000a00ec108839f00060fd40b788b3065e107c01183d0800b230c4478a01000900ee108803b111d006601e803f003100f600c88c3111e004401e8003000222dc43d88b108b6300415f878d011100fe001871b000222dc447887b195a043c45883991399006e0018b1118662fac688801a807b00040c7401b837a2a8200cc0111176006400d801100d600ae01588c48037004400d88bb0032223c01a8211007700b445883f90bb6190201ac003002201ac462800108ce21ec588803b0ba2222445c401b9176006403588c5003600ae00186df02de2c443bb8335068a06f42b387b31b95006e105800307ce223c1b1817d0e36000445b8681080a2c440de86f311620fe41ff88b304de1b24184830f05a2021c6234019800600044478467118601c400688c5003200ac00d83c70ef616042cf88b90a8e19cc3bc8d2d12121b24069892d148e14fa015c371000200ac0c788b080571e5c1fc88331165007603381528033000c44788c306e20034038800108ce0094083892d08561c4c00c8a7b118a21ec3c785d1111222e40a28ad480331e5c452401584060e6c1f38084802301ac00a8011038e004400a80030e3621f433d8001080a231445b85911712264c26e8e15109e1d0c4ae8807062a322c054834e8023006400a8003118a230c2c8877b002228cc1e388b3007a22c40ba8081111d00464628591000222dc3bd83b30a1a04c4202801d00220e6c45580608023000c44785910d0238543bb88b102b6004413387250e4200ac46a803509be2d3201ac00300221c9413386270f5e2d2c028402b8b22385410680631c76026a00cc0150056006439b872f000619ec38d8001118a22dc43d804f17121e3c4c983e509ba0e6456e8743066e223a00cc02b002a000446288b710f616443bd8777006a0f1c5198dad1166006444740358006005400088b710f623142c88681007e0eac45d8abd159238543bd83b30a1a158c202801d111e00d40268809116500fe26f8dfe806b000c00084670ede014a015c0150056000c38d887d118a22c443d8b8907ca264c59b401d8002230c1b8801c805700542868001118a230c45888b710f629b42c88b550d920ecc015807106e200743c882eb0daa0bc43ee81b68057005428680490055005603588b9002a00fc01a80030002119c61a8cae806b00d4000803f000619f439b88c5116e21ec44781bb09ba255c58885dd12aa01ec5ee86cd036100fe00a8065007d00f61e8803c80cb000c000839b08ce30d4030c003082e22da01fc035007e005202bc0db14cd00fe0018001118a22dc43d888f1186236c026803f05ce)) (q (ReplayFast.packedGroup 4 0x2e464800c801300240bf800e801300040018005001200440348091002e003c1d98205010613dc0a5872a8013000400188c8800f22e4001c06b000a001c00a801100060d241838dd3118a103c0e883f103c1000e0028003000e0c1c0088009118600346e981a508ce005434185f1116e339c619800b116230d445d845b002630343bd85a117dd004e0028003060e30cc088400b80020672003c06b000e004400489490d2d001e008801500161cdc14480071b0a2312005c00b001200441eb85f0801700140048026800f001400180090e1a1554003891901d61acc0b6800e8013008c0028009060e113400840098012002c0088349002600bc45b4013800a155c0b4400b8022000c0028009111e19fc1f183ed116632bc002854b1b9a220c2e18876801300140008009060e113445a400980020054004800b069a22d2005c0050002000c3418029116a119c1e1893500262fc45fc8c0d03b222dc005892708b609946c8400b8002001417084868013005400580030d06002422d8a1f0022000c34185d310ca0fc42ec81110e420fcc2048d828017230c00180050016119c0514015911e000437b800480271ba42ca80e08013230c00588b6800b0014461800900220fa41f888b30ed623141f981e080130014461800900220fa44fe88b28013) (ReplayFast.packedGroup 2 0x700222d0400180011186002c008800d0006002400880390002000c0028069002e37dc0bb876d040a03bc39581a88013000c00088c300160024008800d80063814048400980060004461800b0022002446180250002000c0b580690122005c16683b30ede1db41868087094d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2477558 : (runProg 6 (evenMask 217) (s2477558,get4 s2477558 0) p2477558).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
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
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h26 h28 h31 h44 h58 h60 h63 h64 h90 h125 h188
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u95 := (R u31 Z1553 31)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u59 := (R u63 (R u60 (R u57 Z3000 57) 60) 63)
  have u124 := (R u60 Z3052 60)
  have u61 := (R u125 Z3105 125)
  have u127 := (R u63 Z3211 63)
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
  have u3 := (R (R Z3903 u26 26) u90 90)
  have u67 := (R (R Z3904 u26 26) u90 90)
  have u33 := (R (R Z4020 u26 26) u90 90)
  have u97 := (R (R Z4021 u26 26) u90 90)
  have u39 := (R (R Z4023 u26 26) u90 90)
  have u103 := (R (R Z4024 u26 26) u90 90)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u155 := (R Z3572 u205 205)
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
  have good : Claims4 f s2477558 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3522,(R u1 Z5 1),(R u1 Z5 1)⟩,Z795,(R u63 (R u31 Z1572 31) 63),(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨Z288,Z3958,Z288,Z288⟩,Z958,Z1851,(R u60 Z2655 60)⟩,⟨(R Z491 u90 90),Z1112,(R u57 Z2067 57),Z2792⟩,⟨(R Z649 u69 69),(R Z1256 u26 26),Z2329,(R u125 Z3188 125)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3613,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u1 Z823 1),(R Z1654 u95 95),(R u57 Z2493 57)⟩,⟨⟨(R u7 Z335 7),(R (R Z3999 u26 26) u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,Z1000,(R u101 Z1891 101),Z2679⟩,⟨Z525,(R u71 Z1158 71),(R (R Z2164 u105 105) u122 122),(R u63 Z2817 63)⟩,⟨Z685,(R (R Z1444 u90 90) u124 124),Z2349,Z3317⟩⟩,⟨⟨⟨Z155,Z3670,Z155,Z155⟩,Z883,Z1750,Z2579⟩,⟨⟨(R u1 Z389 1),(R (R Z4029 u26 26) u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1044 u5 5),(R u101 Z1934 101),(R u37 Z2716 37)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1196,(R (R Z2219 u105 105) u123 123),(R (R Z2881 u64 64) u184 184)⟩,⟨(R u71 Z736 71),Z1514,Z2372,Z3380⟩⟩,⟨⟨⟨Z185,Z3773,Z185,Z185⟩,Z921,(R (R (R Z1791 u3 3) u33 33) u39 39),Z2627⟩,⟨⟨Z447,Z4132,Z447,Z447⟩,Z1081,Z2030,Z2769⟩,⟨Z597,Z1217,(R Z2274 u124 124),(R u57 Z2927 57)⟩,⟨Z772,(R Z1547 u90 90),(R u63 Z2398 63),Z3449⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3550,(R u65 Z21 65),(R u65 Z21 65)⟩,Z799,(R u31 Z1609 31),Z2470⟩,⟨⟨(R Z294 u69 69),Z3972,(R Z294 u69 69),(R Z294 u69 69)⟩,Z970,Z1859,Z2659⟩,⟨Z497,Z1124,(R u57 Z2080 57),Z2796⟩,⟨Z655,(R u31 Z1358 31),Z2335,Z3204⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3641,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z833 u145 145),Z1658,(R u57 Z2506 57)⟩,⟨⟨(R u7 Z342 7),Z4005,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1016,Z1905,Z2686⟩,⟨Z535,(R u71 Z1171 71),(R (R Z2168 u105 105) u122 122),Z2833⟩,⟨Z701,(R u31 Z1449 31),Z2356,Z3322⟩⟩,⟨⟨⟨Z159,Z3696,Z159,Z159⟩,Z894,Z1754,(R Z2590 u113 113)⟩,⟨⟨(R u1 Z398 1),Z4042,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1051,(R u101 Z1938 101),Z2753⟩,⟨Z575,Z1200,Z2251,Z2889⟩,⟨(R u71 Z749 71),(R Z1521 u26 26),Z2376,Z3386⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3820,(R Z189 u67 67),(R Z189 u67 67)⟩,Z935,(R (R (R Z1817 u67 67) u97 97) u103 103),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z458,Z4143,Z458,Z458⟩,Z1090,(R Z2035 u39 39),Z2773⟩,⟨(R Z620 u5 5),Z1222,(R u37 Z2281 37),(R u125 (R u121 Z3137 121) 125)⟩,⟨Z776,(R u63 (R u31 Z1557 31) 63),Z2412,Z3475⟩⟩⟩,⟨⟨⟨⟨Z35,Z3598,Z35,Z35⟩,Z803,Z1643,Z2480⟩,⟨⟨(R u7 Z305 7),Z3982,(R u7 Z305 7),(R u7 Z305 7)⟩,Z982,Z1867,Z2663⟩,⟨Z505,Z1129,Z2126,Z2800⟩,⟨Z664,(R (R (R Z1390 u89 89) u95 95) u123 123),Z2341,Z3304⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3647,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R Z859 u89 89) u113 113),Z1727,Z2548⟩,⟨⟨(R u71 Z364 71),(R (R Z4017 u26 26) u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,Z1020,(R u37 Z1910 37),(R Z2697 u124 124)⟩,⟨Z546,Z1183,(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R Z2853 u103 103) u127 127)⟩,⟨Z705,(R (R Z1494 u89 89) u95 95),Z2362,Z3327⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3746,(R Z163 u3 3),(R Z163 u3 3)⟩,Z906,Z1758,Z2594⟩,⟨⟨(R Z410 u137 137),Z4075,(R Z410 u137 137),(R Z410 u137 137)⟩,Z1058,Z1957,Z2758⟩,⟨Z581,Z1204,Z2258,Z2903⟩,⟨Z761,Z1529,Z2382,Z3413⟩⟩,⟨⟨⟨Z264,Z3825,Z264,Z264⟩,Z944,Z1825,Z2647⟩,⟨⟨Z470,Z4158,Z470,Z470⟩,Z1096,Z2053,Z2780⟩,⟨Z626,Z1226,(R u37 Z2294 37),(R (R u125 Z3155 125) u127 127)⟩,⟨Z780,(R u63 (R u31 Z1562 31) 63),(R (R Z2434 u103 103) u127 127),Z3493⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3603,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u1 Z814 1),Z1649,Z2485⟩,⟨⟨(R u71 Z321 71),Z3993,(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R Z995 u28 28) u148 148),(R u37 Z1875 37),(R u60 Z2667 60)⟩,⟨(R Z515 u3 3),(R u31 (R u7 Z1143 7) 31),(R (R (R Z2141 u44 44) u58 58) u170 170),Z2810⟩,⟨Z671,Z1425,Z2345,(R (R Z3311 u124 124) u127 127)⟩⟩,⟨⟨⟨Z87,Z3663,Z87,Z87⟩,Z871,(R Z1734 u33 33),(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R u71 Z368 71),(R (R Z4025 u26 26) u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1025,(R u37 Z1915 37),(R u37 Z2703 37)⟩,⟨Z557,Z1191,Z2201,Z2862⟩,⟨(R u31 (R u7 Z722 7) 31),Z1504,Z2368,Z3353⟩⟩,⟨⟨⟨Z181,Z3756,Z181,Z181⟩,(R Z914 u90 90),Z1765,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z4108,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,(R Z1073 u69 69),Z2025,Z2765⟩,⟨Z593,Z1210,Z2267,Z2909⟩,⟨Z768,Z1540,(R u63 Z2388 63),Z3427⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3941,(R Z272 u5 5),(R Z272 u5 5)⟩,Z950,(R (R Z1842 u44 44) u164 164),Z2651⟩,⟨Z481,(R Z1102 u150 150),Z2057,Z2786⟩,⟨Z632,(R u57 Z1250 57),(R u101 Z2311 101),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z788,(R u63 (R u31 Z1566 31) 63),Z2444,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3524,(R u1 Z6 1),(R u1 Z6 1)⟩,Z796,(R u31 Z1574 31),(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨Z290,(R (R Z3962 u26 26) u90 90),Z290,Z290⟩,Z961,Z1852,(R u60 Z2656 60)⟩,⟨Z493,Z1114,(R u57 Z2070 57),Z2793⟩,⟨(R Z651 u69 69),Z1341,Z2330,(R u125 Z3193 125)⟩⟩,⟨⟨⟨(R Z61 u130 130),Z3632,(R Z61 u130 130),(R Z61 u130 130)⟩,(R u1 Z825 1),(R Z1655 u95 95),(R u57 Z2497 57)⟩,⟨⟨(R u7 Z339 7),Z4000,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1002,(R u101 Z1892 101),Z2680⟩,⟨Z526,(R u71 Z1161 71),(R Z2165 u105 105),(R u63 Z2821 63)⟩,⟨Z690,(R (R Z1446 u90 90) u124 124),Z2351,Z3318⟩⟩,⟨⟨⟨Z156,Z3689,Z156,Z156⟩,(R Z885 u26 26),Z1751,Z2580⟩,⟨⟨(R u1 Z392 1),(R (R Z4030 u26 26) u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,(R Z1046 u5 5),(R u101 Z1935 101),(R (R Z2722 u61 61) u181 181)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1197,(R (R Z2220 u105 105) u123 123),(R (R Z2884 u64 64) u184 184)⟩,⟨(R u71 Z740 71),Z1515,Z2373,Z3382⟩⟩,⟨⟨⟨Z186,Z3810,Z186,Z186⟩,Z922,Z1799,Z2630⟩,⟨⟨Z451,Z4136,Z451,Z451⟩,Z1083,Z2031,Z2770⟩,⟨Z598,Z1219,(R Z2275 u124 124),(R u57 Z2928 57)⟩,⟨Z773,(R u31 Z1554 31),(R u63 Z2401 63),Z3469⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3551,(R u65 Z22 65),(R u65 Z22 65)⟩,Z800,(R u31 Z1614 31),Z2471⟩,⟨⟨(R Z295 u69 69),Z3976,(R Z295 u69 69),(R Z295 u69 69)⟩,Z971,Z1861,Z2660⟩,⟨Z499,Z1126,(R Z2086 u33 33),Z2797⟩,⟨Z658,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2336,(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3642,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u65 Z840 65),Z1712,(R Z2511 u33 33)⟩,⟨⟨(R u7 Z343 7),Z4009,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1017,(R u37 Z1906 37),Z2689⟩,⟨Z538,(R u71 Z1174 71),Z2170,Z2836⟩,⟨Z702,(R u31 Z1450 31),Z2358,Z3323⟩⟩,⟨⟨⟨Z160,Z3701,Z160,Z160⟩,Z897,Z1755,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u1 Z401 1),Z4048,(R u1 Z401 1),(R u1 Z401 1)⟩,Z1053,(R u101 Z1939 101),Z2754⟩,⟨Z576,Z1201,Z2253,Z2893⟩,⟨(R Z754 u95 95),(R Z1523 u26 26),Z2377,Z3388⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3821,(R Z190 u67 67),(R Z190 u67 67)⟩,(R Z938 u3 3),Z1818,(R Z2643 u113 113)⟩,⟨⟨(R Z461 u26 26),Z4145,(R Z461 u26 26),(R Z461 u26 26)⟩,Z1091,Z2048,Z2776⟩,⟨(R Z621 u5 5),Z1223,(R u37 Z2285 37),(R u125 (R u121 Z3138 121) 125)⟩,⟨Z777,(R u31 Z1558 31),Z2415,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3599,(R u1 Z37 1),(R u1 Z37 1)⟩,Z804,Z1644,Z2482⟩,⟨⟨(R u7 Z314 7),Z3984,(R u7 Z314 7),(R u7 Z314 7)⟩,(R (R Z992 u28 28) u148 148),Z1868,(R u60 Z2664 60)⟩,⟨Z509,(R u7 Z1135 7),Z2135,Z2806⟩,⟨Z665,(R (R Z1391 u89 89) u123 123),Z2342,Z3305⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3649,(R u65 Z69 65),(R u65 Z69 65)⟩,Z864,Z1728,Z2551⟩,⟨⟨(R u71 Z365 71),(R (R Z4018 u26 26) u90 90),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1021,(R u37 Z1911 37),(R Z2698 u124 124)⟩,⟨Z547,Z1184,(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R Z2856 u103 103) u127 127)⟩,⟨(R u7 Z710 7),Z1500,Z2365,Z3328⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3750,(R Z164 u3 3),(R Z164 u3 3)⟩,Z909,(R Z1760 u97 97),Z2606⟩,⟨⟨(R u65 Z415 65),Z4077,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1060,Z2011,Z2760⟩,⟨Z588,Z1205,Z2260,Z2906⟩,⟨Z762,Z1530,Z2383,Z3417⟩⟩,⟨⟨⟨Z267,Z3854,Z267,Z267⟩,Z945,Z1831,Z2648⟩,⟨⟨Z473,Z4160,Z473,Z473⟩,(R Z1097 u150 150),Z2054,Z2781⟩,⟨Z628,Z1227,(R (R Z2299 u61 61) u173 173),Z3158⟩,⟨Z782,(R u63 (R u31 Z1563 31) 63),Z2435,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3604,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u1 Z817 1),Z1650,Z2486⟩,⟨⟨(R u71 Z330 71),Z3994,(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R Z996 u28 28) u148 148),(R u37 Z1876 37),Z2674⟩,⟨(R Z519 u3 3),(R u31 (R u7 Z1146 7) 31),(R (R Z2142 u58 58) u170 170),(R u63 Z2811 63)⟩,⟨(R Z674 u142 142),Z1426,Z2346,(R (R Z3312 u124 124) u127 127)⟩⟩,⟨⟨⟨Z141,Z3665,Z141,Z141⟩,Z876,(R Z1735 u33 33),(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R u71 Z370 71),(R (R Z4026 u26 26) u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1028,(R Z1931 u166 166),(R u37 Z2706 37)⟩,⟨(R (R Z567 u28 28) u140 140),Z1193,Z2205,Z2863⟩,⟨(R u7 Z723 7),Z1508,Z2369,Z3359⟩⟩,⟨⟨⟨Z182,Z3757,Z182,Z182⟩,(R Z916 u90 90),Z1773,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨Z440,Z4109,Z440,Z440⟩,(R Z1075 u69 69),Z2026,Z2766⟩,⟨Z594,Z1212,(R Z2270 u124 124),Z2910⟩,⟨Z769,Z1541,Z2389,Z3430⟩⟩,⟨⟨⟨Z284,(R (R Z3942 u26 26) u90 90),Z284,Z284⟩,Z952,(R (R Z1843 u44 44) u164 164),(R u60 Z2652 60)⟩,⟨Z484,Z1103,(R Z2059 u103 103),Z2788⟩,⟨Z635,(R u57 Z1251 57),(R u125 (R u101 Z2316 101) 125),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z790,(R u63 (R u31 Z1568 31) 63),Z2450,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3545,(R u1 Z15 1),(R u1 Z15 1)⟩,Z797,Z1606,Z2463⟩,⟨⟨Z291,Z3963,Z291,Z291⟩,(R Z964 u67 67),Z1854,Z2657⟩,⟨Z494,Z1119,(R u57 Z2074 57),Z2794⟩,⟨Z652,(R u31 Z1353 31),Z2332,(R u125 Z3194 125)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3633,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u1 Z827 1),(R Z1656 u95 95),(R u57 Z2499 57)⟩,⟨⟨(R u7 Z340 7),Z4001,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1009,(R u101 Z1901 101),Z2683⟩,⟨Z529,(R u71 Z1165 71),(R (R Z2166 u105 105) u122 122),(R u63 Z2824 63)⟩,⟨Z695,Z1447,Z2353,Z3319⟩⟩,⟨⟨⟨Z157,Z3690,Z157,Z157⟩,(R Z889 u26 26),Z1752,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u1 Z395 1),(R (R Z4032 u26 26) u90 90),(R u1 Z395 1),(R u1 Z395 1)⟩,(R Z1049 u5 5),(R u101 Z1936 101),(R u101 Z2729 101)⟩,⟨Z573,Z1198,(R (R Z2222 u105 105) u123 123),(R (R Z2885 u64 64) u184 184)⟩,⟨(R u71 Z742 71),Z1516,Z2374,Z3384⟩⟩,⟨⟨⟨Z187,Z3811,Z187,Z187⟩,Z924,(R (R (R Z1813 u67 67) u97 97) u103 103),Z2639⟩,⟨⟨Z453,Z4138,Z453,Z453⟩,Z1087,(R Z2033 u39 39),Z2771⟩,⟨Z599,Z1220,Z2276,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨Z774,(R u31 Z1555 31),(R Z2404 u39 39),Z3470⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3555,(R u65 Z31 65),(R u65 Z31 65)⟩,Z801,Z1620,Z2475⟩,⟨⟨(R Z296 u69 69),Z3978,(R Z296 u69 69),(R Z296 u69 69)⟩,Z973,Z1865,(R u60 Z2661 60)⟩,⟨Z500,Z1127,Z2117,Z2798⟩,⟨Z659,(R (R Z1388 u89 89) u95 95),Z2339,(R u63 (R u31 Z3231 31) 63)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3644,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u65 Z843 65),Z1724,Z2541⟩,⟨⟨(R u7 Z344 7),Z4012,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1018,(R u37 Z1907 37),Z2692⟩,⟨(R Z540 u67 67),(R Z1177 u95 95),Z2185,Z2839⟩,⟨Z703,(R (R Z1472 u61 61) u157 157),Z2359,Z3324⟩⟩,⟨⟨⟨Z161,Z3703,Z161,Z161⟩,Z902,Z1756,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u1 Z402 1),Z4057,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1054,(R u101 Z1940 101),Z2755⟩,⟨Z578,Z1202,Z2254,Z2895⟩,⟨Z758,(R Z1526 u26 26),Z2379,Z3390⟩⟩,⟨⟨⟨Z247,Z3823,Z247,Z247⟩,(R Z940 u3 3),Z1819,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R Z465 u26 26),Z4153,(R Z465 u26 26),(R Z465 u26 26)⟩,Z1093,Z2049,Z2777⟩,⟨(R Z623 u5 5),Z1224,(R u37 Z2287 37),(R u125 (R u121 Z3149 121) 125)⟩,⟨Z778,(R u31 Z1559 31),(R (R Z2429 u103 103) u127 127),Z3489⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3601,(R u1 Z38 1),(R u1 Z38 1)⟩,Z805,Z1646,Z2483⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3987,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,(R Z993 u148 148),Z1869,(R u60 Z2665 60)⟩,⟨Z512,(R u31 (R u7 Z1137 7) 31),(R (R (R Z2138 u44 44) u58 58) u170 170),Z2807⟩,⟨Z668,(R (R Z1392 u95 95) u123 123),Z2343,Z3306⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3651,(R u65 Z70 65),(R u65 Z70 65)⟩,Z865,Z1729,Z2560⟩,⟨⟨(R u71 Z366 71),(R (R Z4019 u26 26) u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1022,(R u37 Z1912 37),(R Z2699 u124 124)⟩,⟨Z548,Z1186,(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R Z2858 u103 103) u127 127)⟩,⟨(R u31 (R u7 Z713 7) 31),Z1502,Z2366,Z3351⟩⟩,⟨⟨⟨Z178,Z3752,Z178,Z178⟩,(R Z911 u90 90),(R Z1761 u97 97),Z2613⟩,⟨⟨(R u65 Z418 65),Z4105,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1067,Z2022,Z2762⟩,⟨Z591,Z1206,Z2262,Z2907⟩,⟨Z764,Z1534,(R u63 Z2385 63),Z3424⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3866,(R Z269 u5 5),(R Z269 u5 5)⟩,Z947,(R (R Z1839 u44 44) u164 164),(R u60 Z2649 60)⟩,⟨⟨Z477,Z4163,Z477,Z477⟩,(R Z1098 u150 150),Z2055,Z2783⟩,⟨Z629,Z1228,(R u101 Z2304 101),Z3178⟩,⟨Z785,(R u31 Z1564 31),Z2437,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3606,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u1 Z819 1),Z1651,Z2487⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3995,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,Z997,(R u37 Z1885 37),Z2676⟩,⟨Z522,(R u7 Z1148 7),(R (R (R Z2143 u44 44) u58 58) u170 170),Z2813⟩,⟨Z679,Z1428,Z2347,(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨⟨Z152,Z3666,Z152,Z152⟩,Z877,(R Z1737 u33 33),(R (R Z2566 u58 58) u178 178)⟩,⟨⟨Z386,(R (R Z4027 u26 26) u90 90),Z386,Z386⟩,Z1032,(R u101 Z1932 101),(R u37 Z2710 37)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1194,(R (R Z2217 u105 105) u123 123),Z2875⟩,⟨(R u31 (R u7 Z725 7) 31),Z1509,Z2370,Z3372⟩⟩,⟨⟨⟨Z183,Z3767,Z183,Z183⟩,Z917,(R (R (R Z1787 u3 3) u33 33) u39 39),(R (R Z2619 u59 59) u179 179)⟩,⟨⟨Z441,Z4110,Z441,Z441⟩,Z1076,Z2028,Z2767⟩,⟨Z595,Z1213,(R Z2272 u124 124),Z2911⟩,⟨Z770,Z1542,(R u63 Z2392 63),Z3443⟩⟩,⟨⟨⟨Z285,Z3951,Z285,Z285⟩,Z954,(R (R Z1844 u44 44) u164 164),Z2653⟩,⟨(R Z487 u90 90),Z1105,(R Z2060 u103 103),Z2790⟩,⟨Z637,(R u57 Z1253 57),(R u101 Z2317 101),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z791,(R u63 (R u31 Z1569 31) 63),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3506⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3546,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z798,(R u31 Z1608 31),Z2469⟩,⟨⟨Z293,Z3968,Z293,Z293⟩,(R Z966 u67 67),Z1858,(R u60 Z2658 60)⟩,⟨Z496,Z1123,(R u57 Z2076 57),Z2795⟩,⟨Z653,Z1355,Z2333,Z3199⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3635,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u1 Z830 1),(R Z1657 u95 95),(R u57 Z2503 57)⟩,⟨⟨(R u7 Z341 7),Z4002,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1011,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2685⟩,⟨Z531,(R u71 Z1167 71),(R (R Z2167 u105 105) u122 122),(R Z2829 u39 39)⟩,⟨Z699,(R u31 Z1448 31),Z2354,Z3321⟩⟩,⟨⟨⟨Z158,Z3691,Z158,Z158⟩,Z891,Z1753,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u1 Z396 1),Z4034,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1050,(R u101 Z1937 101),(R u125 (R u101 Z2734 101) 125)⟩,⟨Z574,Z1199,Z2250,Z2888⟩,⟨(R u71 Z746 71),Z1520,Z2375,Z3385⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3816,(R Z188 u67 67),(R Z188 u67 67)⟩,Z926,(R (R (R Z1814 u67 67) u97 97) u103 103),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z455,Z4141,Z455,Z455⟩,Z1089,(R Z2034 u39 39),Z2772⟩,⟨Z609,Z1221,(R u37 Z2278 37),(R u125 (R u121 Z3136 121) 125)⟩,⟨Z775,(R u31 Z1556 31),Z2409,Z3473⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3560,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z802,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2479⟩,⟨⟨(R Z298 u69 69),(R (R Z3981 u26 26) u90 90),(R Z298 u69 69),(R Z298 u69 69)⟩,Z976,Z1866,(R u60 Z2662 60)⟩,⟨Z503,Z1128,Z2124,Z2799⟩,⟨Z662,(R (R (R Z1389 u89 89) u95 95) u123 123),Z2340,(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3645,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u65 Z849 65),Z1726,Z2547⟩,⟨⟨(R Z360 u136 136),Z4013,(R Z360 u136 136),(R Z360 u136 136)⟩,Z1019,(R u37 Z1908 37),(R Z2694 u124 124)⟩,⟨(R Z541 u67 67),Z1182,Z2188,Z2845⟩,⟨Z704,(R u125 Z1493 125),Z2361,Z3325⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3706,(R Z162 u3 3),(R Z162 u3 3)⟩,Z903,Z1757,(R Z2593 u122 122)⟩,⟨⟨(R u1 Z405 1),Z4061,(R u1 Z405 1),(R u1 Z405 1)⟩,Z1056,(R u101 Z1941 101),Z2757⟩,⟨Z579,Z1203,Z2256,Z2902⟩,⟨Z759,Z1528,Z2380,Z3412⟩⟩,⟨⟨⟨Z261,Z3824,Z261,Z261⟩,(R Z943 u3 3),Z1822,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z467,Z4154,Z467,Z467⟩,Z1094,Z2051,Z2778⟩,⟨(R Z625 u5 5),Z1225,(R u37 Z2291 37),(R u125 (R u121 Z3150 121) 125)⟩,⟨Z779,(R u63 (R u31 Z1560 31) 63),(R (R Z2432 u103 103) u127 127),Z3491⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3602,(R u1 Z39 1),(R u1 Z39 1)⟩,Z811,Z1647,Z2484⟩,⟨⟨(R u71 Z320 71),Z3991,(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R Z994 u28 28) u148 148),Z1870,Z2666⟩,⟨(R Z514 u3 3),(R u7 Z1139 7),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u63 Z2808 63)⟩,⟨Z669,(R (R (R Z1393 u89 89) u95 95) u123 123),Z2344,Z3310⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3661,(R u65 Z71 65),(R u65 Z71 65)⟩,Z868,Z1732,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R u71 Z367 71),(R (R Z4022 u26 26) u90 90),(R u71 Z367 71),(R u71 Z367 71)⟩,Z1023,(R u37 Z1913 37),Z2700⟩,⟨Z551,Z1189,(R (R (R Z2195 u44 44) u59 59) u171 171),Z2859⟩,⟨(R u31 (R u7 Z719 7) 31),Z1503,Z2367,Z3352⟩⟩,⟨⟨⟨Z179,Z3754,Z179,Z179⟩,(R Z912 u90 90),(R Z1763 u97 97),(R (R Z2615 u59 59) u179 179)⟩,⟨⟨(R u65 Z424 65),Z4106,(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1072 u69 69),Z2023,Z2764⟩,⟨Z592,Z1209,Z2264,Z2908⟩,⟨Z765,Z1536,Z2386,Z3425⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3868,(R Z270 u5 5),(R Z270 u5 5)⟩,Z948,(R (R Z1840 u44 44) u164 164),Z2650⟩,⟨Z479,(R Z1099 u150 150),Z2056,Z2784⟩,⟨Z631,(R u57 Z1248 57),(R u125 (R u101 Z2310 101) 125),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z787,(R u31 Z1565 31),Z2439,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3610,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u1 Z821 1),(R Z1653 u95 95),(R u57 Z2490 57)⟩,⟨⟨Z334,Z3997,Z334,Z334⟩,Z998,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2677⟩,⟨Z523,(R u31 (R u7 Z1149 7) 31),Z2158,(R u63 Z2815 63)⟩,⟨Z680,Z1437,Z2348,(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨⟨Z153,Z3668,Z153,Z153⟩,Z880,Z1749,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z387,(R (R Z4028 u26 26) u90 90),Z387,Z387⟩,Z1041,(R u101 Z1933 101),(R u37 Z2712 37)⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1195,(R Z2218 u105 105),(R (R Z2880 u64 64) u184 184)⟩,⟨(R u71 Z733 71),Z1510,Z2371,Z3373⟩⟩,⟨⟨⟨Z184,Z3769,Z184,Z184⟩,Z919,(R (R (R Z1788 u3 3) u33 33) u39 39),(R (R Z2620 u59 59) u179 179)⟩,⟨⟨Z444,Z4112,Z444,Z444⟩,Z1077,Z2029,Z2768⟩,⟨Z596,Z1215,(R Z2273 u124 124),(R u57 Z2926 57)⟩,⟨Z771,Z1546,(R u63 Z2394 63),Z3446⟩⟩,⟨⟨⟨Z287,Z3952,Z287,Z287⟩,Z956,Z1850,Z2654⟩,⟨(R Z490 u90 90),Z1108,(R Z2061 u103 103),Z2791⟩,⟨(R Z647 u69 69),(R u57 Z1254 57),(R u125 (R u101 Z2322 101) 125),(R u125 Z3187 125)⟩,⟨Z794,(R u63 (R u31 Z1571 31) 63),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3519⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2477558 ok2477558)
