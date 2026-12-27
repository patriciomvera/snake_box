import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2481023 : Store4 := (node (node (node (node (node (lf 1161947396767268868) (lf 29140078338083) (lf 647239) (lf 3318163)) (node (lf 918828892453707908) (lf 1044931881915957412) (lf 119311374549144) (lf 109961632350236)) (node (lf 30238247673875) (lf 106114751766673) (lf 57731273498697) (lf 15302344804)) (node (lf 1302559) (lf 1614019) (lf 17249067233) (lf 1302559))) (node (node (lf 10000343173) (lf 125905692565667) (lf 123709085524113) (lf 11543830572)) (node (lf 3288473609) (lf 1053944579064422562) (lf 140202833862871) (lf 13892911144)) (node (lf 1253401) (lf 12550824083) (lf 15638012073) (lf 15436636262)) (node (lf 35736342749209) (lf 1026932878448541828) (lf 3326217) (lf 35736342749209))) (node (node (lf 1368199) (lf 30239321546787) (lf 48384350666774) (lf 14362001415)) (node (lf 10134659219) (lf 3288719399) (lf 141302345490593) (lf 126455380754476)) (node (lf 7969714099905612644488) (lf 4161200150) (lf 16040927409) (lf 123159664394326)) (node (lf 123705863954589) (lf 3837319128084159971336) (lf 3178785) (lf 123705863954589))) (node (node (lf 110512261177481) (lf 8486285992611741450374) (lf 6510288969) (lf 105563317338136)) (node (lf 29139004465157) (lf 35737416622121) (lf 1044961022799544484) (lf 13087719478)) (node (lf 981886983952621714) (lf 102816283967642) (lf 1859795) (lf 981886983952621714)) (node (lf 8265006124671624773776) (lf 1925315) (lf 3342661) (lf 8265006124671624773776)))) (node (node (node (lf 1597573) (lf 55528357437477) (lf 1695943) (lf 3285391)) (node (lf 253959) (lf 1044931881915941000) (lf 14967070875) (lf 123155772080156)) (node (lf 84022336846697872777953286) (lf 12953460905) (lf 57731273269289) (lf 109964048269376)) (node (lf 4228112411) (lf 1613893) (lf 141304291655872) (lf 4228112411))) (node (node (lf 13221601413) (lf 125905692598437) (lf 14698602707) (lf 12214919222)) (node (lf 5436219409) (lf 216197523944275980) (lf 140202699579551) (lf 126455112319016)) (node (lf 18143619751945) (lf 3557064724) (lf 827469) (lf 123158724870216)) (node (lf 35736342732825) (lf 12027736546106405347334) (lf 3211535) (lf 35736342732825))) (node (node (lf 22541666230281) (lf 56628540153895) (lf 9076798002144061571222) (lf 15301640199)) (node (lf 7748434236364146507923) (lf 4228243495) (lf 9445746397715736690848) (lf 105565196386356)) (node (lf 972865490711117960) (lf 135801968320663) (lf 140753462165680) (lf 125359358771296)) (node (lf 88521223381137) (lf 7969930299079227113608) (lf 3309867) (lf 88521223381137))) (node (node (lf 1155085) (lf 26940786663433) (lf 5973286937) (lf 117657945423896)) (node (lf 83417800140907063963435012) (lf 35737416572945) (lf 1892455) (lf 117659958689846)) (node (lf 88521223397525) (lf 1432179319744348190) (lf 16443547829) (lf 88521223397525)) (node (lf 2617548835) (lf 5436448837) (lf 3162443) (lf 2617548835)))) (node (node (node (lf 1597587) (lf 29140078338053) (lf 53331750395977) (lf 3219847)) (node (lf 1302673) (lf 102816082665643) (lf 123160135155868) (lf 94569274638376)) (node (lf 118207768879251) (lf 12282405043) (lf 128108608659657) (lf 123158187999296)) (node (lf 10805829787) (lf 6778626117) (lf 3227907) (lf 10805829787))) (node (node (lf 7231862348606289805445) (lf 99517413499013) (lf 720964) (lf 12886007872)) (node (lf 11879456905) (lf 97318390243469) (lf 53332622901328) (lf 12483657772)) (node (lf 396334361072533512) (lf 134152566751396) (lf 1957999) (lf 14362001487)) (node (lf 35736342700049) (lf 8486466157489704943750) (lf 3326223) (lf 35736342700049))) (node (node (lf 84122371432581) (lf 127004935774371) (lf 1777753) (lf 2080775)) (node (lf 29139004465171) (lf 11879702695) (lf 15369789603) (lf 13893009460)) (node (lf 102815008792731) (lf 1107986125593821334) (lf 140753059315888) (lf 17047519332)) (node (lf 123705863938193) (lf 8560262142083443753096) (lf 3309873) (lf 123705863938193))) (node (node (lf 95117487743109) (lf 468396903785332744) (lf 6510288921) (lf 17046896664)) (node (lf 86321931657349) (lf 106114751783085) (lf 9076870068535266394310) (lf 17047142454)) (node (lf 88521223348365) (lf 4362584096) (lf 16577781975) (lf 88521223348365)) (node (lf 12013838499) (lf 14027432133) (lf 3293515) (lf 12013838499)))) (node (node (node (lf 2483101701) (lf 95119098552483) (lf 14027432137) (lf 10470088732)) (node (lf 1433759) (lf 102816082649251) (lf 53332690001951) (lf 105564391079976)) (node (lf 118209782210711) (lf 12550856883) (lf 128108608430249) (lf 13423370312)) (node (lf 14966579355) (lf 112713432342661) (lf 3326211) (lf 14966579355))) (node (node (lf 319495) (lf 6641602578041397330052) (lf 5906137108) (lf 13422878792)) (node (lf 7674638256168252833928) (lf 95119165653132) (lf 123710025212113) (lf 13892943916)) (node (lf 119307817394327) (lf 134152566636692) (lf 17114718439) (lf 15435874383)) (node (lf 87045020344130017658339344) (lf 44535120437257) (lf 3211543) (lf 87045020344130017658339344))) (node (node (lf 110511187370117) (lf 100617059360931) (lf 5973401625) (lf 94568200896536)) (node (lf 1946361877) (lf 16040452263) (lf 6778560549) (lf 126455917625396)) (node (lf 102815008776339) (lf 12550815914) (lf 2007219) (lf 102815008776339)) (node (lf 123708011454617) (lf 1794253) (lf 3309887) (lf 123708011454617))) (node (node (lf 95118293049477) (lf 92919941079177) (lf 119311441666201) (lf 100066027552796)) (node (lf 702645114753925252) (lf 12953460911) (lf 9076870068535266164902) (lf 1523791)) (node (lf 990879889489084564) (lf 17181450416) (lf 140754603131118) (lf 990879889489084564)) (node (lf 1351717) (lf 14832738445) (lf 3293521) (lf 1351717))))) (node (node (node (node (lf 1106053) (lf 55528894275619) (lf 778319) (lf 3342687)) (node (lf 139271) (lf 8560081976655523119240) (lf 123159866572952) (lf 10469629980)) (node (lf 30238650343447) (lf 12953460909) (lf 57731273498665) (lf 15436562534)) (node (lf 2214846487) (lf 1630403) (lf 17249067201) (lf 2214846487))) (node (node (lf 11074084997) (lf 125906229436579) (lf 14027399313) (lf 12080021511)) (node (lf 5435957257) (lf 1417261) (lf 123710025162911) (lf 117659019165736)) (node (lf 18143619768341) (lf 1482805) (lf 1049465172316979368) (lf 2080963)) (node (lf 53328528793625) (lf 1630279) (lf 3178765) (lf 53328528793625))) (node (node (lf 1630343) (lf 56627600613411) (lf 423386749323493398) (lf 14362402902)) (node (lf 10403094675) (lf 4228259887) (lf 141302345441441) (lf 17047060524)) (node (lf 972865490711134356) (lf 3691298838) (lf 17248936145) (lf 125358687682646)) (node (lf 106113677910169) (lf 114912455614661) (lf 3244321) (lf 106113677910169))) (node (node (lf 110512261243017) (lf 8486322024707295297670) (lf 794713) (lf 13087473688)) (node (lf 1946329093) (lf 35737416605737) (lf 9003056068993060733092) (lf 109963377180726)) (node (lf 1286173) (lf 35738356211759) (lf 1859763) (lf 1286173)) (node (lf 8265006124671624741008) (lf 1925339) (lf 3211591) (lf 8265006124671624741008)))) (node (node (node (lf 1204359) (lf 29139809902597) (lf 1827023) (lf 3309935)) (node (lf 385031) (lf 1400875) (lf 123709890977949) (lf 125354795368476)) (node (lf 84023517438318590189256710) (lf 11879653521) (lf 7047258153) (lf 12885549120)) (node (lf 4228112407) (lf 5167980613) (lf 3162371) (lf 4228112407))) (node (node (lf 11074183301) (lf 99517145063557) (lf 14430134419) (lf 1523719)) (node (lf 11879456909) (lf 97318390292645) (lf 8265145767599913156766) (lf 17047027752)) (node (lf 396334361072549908) (lf 3557064724) (lf 827437) (lf 125357748158536)) (node (lf 53328528777241) (lf 127008023060679) (lf 3244303) (lf 53328528777241))) (node (node (lf 40134926082057) (lf 88859811120685952419553286) (lf 9076770979996205891734) (lf 15301927012)) (node (lf 1220629) (lf 7449468967) (lf 9445746396616225063072) (lf 13087703092)) (node (lf 1269787) (lf 100617260679318) (lf 130857454665904) (lf 126458870415456)) (node (lf 106113677893785) (lf 8560226109437932765320) (lf 3326251) (lf 106113677893785))) (node (node (lf 9887797112474236461060) (lf 26940786647049) (lf 729113) (lf 123155503644696)) (node (lf 86321931657363) (lf 11215841098488869093392) (lf 60480119693382) (lf 123157516910646)) (node (lf 88521223397517) (lf 1581121) (lf 17114783975) (lf 88521223397517)) (node (lf 23092294615075) (lf 663629) (lf 3195211) (lf 23092294615075)))) (node (node (node (lf 1597603) (lf 55528894341157) (lf 53331750363153) (lf 10200743943)) (node (lf 1433745) (lf 129204361732267) (lf 121510666272924) (lf 98967321215016)) (node (lf 100615985504407) (lf 12550840499) (lf 128108608659625) (lf 125357211287616)) (node (lf 10805829783) (lf 6778560517) (lf 3252619) (lf 10805829783))) (node (node (lf 1105927) (lf 125906229502117) (lf 720916) (lf 1597447)) (node (lf 14026940553) (lf 792728653582860428) (lf 53332622901280) (lf 105564659515436)) (node (lf 84122774184073) (lf 134152566751380) (lf 201218077605934) (lf 15033172047)) (node (lf 53328528744465) (lf 1646665) (lf 3195157) (lf 53328528744465))) (node (node (lf 92918464454789) (lf 100617059377319) (lf 6510288983) (lf 2080903)) (node (lf 1946329107) (lf 16040468655) (lf 15772475619) (lf 117659824472116)) (node (lf 102814874558611) (lf 135252212498582) (lf 2023669) (lf 17047535718)) (node (lf 123708011454621) (lf 22146564172) (lf 3211583) (lf 123708011454621))) (node (node (lf 95118293082253) (lf 468400752277372936) (lf 5973286937) (lf 92369446043676)) (node (lf 99516339658901) (lf 11879702701) (lf 9076870068535266394278) (lf 12886425664)) (node (lf 121506840682637) (lf 35738289045536) (lf 16577781943) (lf 121506840682637)) (node (lf 11476983971) (lf 14832771277) (lf 3342667) (lf 11476983971)))) (node (node (node (lf 4630585349) (lf 99517145063587) (lf 15101206733) (lf 11274616839)) (node (lf 927837191354318982) (lf 129205167055019) (lf 1576312652513787934) (lf 13087604776)) (node (lf 6715326495144419672198) (lf 12282388643) (lf 15638241481) (lf 14362894422)) (node (lf 999887088878043286) (lf 125907571875973) (lf 3350935) (lf 999887088878043286))) (node (node (lf 581639) (lf 8412490009117514285188) (lf 1761367) (lf 1695751)) (node (lf 1204243) (lf 96768634421388) (lf 141302345490653) (lf 117659287601196)) (node (lf 119307280507017) (lf 1499191) (lf 17114718383) (lf 15436734566)) (node (lf 87046200935750735069642768) (lf 57729259970569) (lf 3277079) (lf 87046200935750735069642768))) (node (node (lf 110512261111941) (lf 127005875298467) (lf 6510288983) (lf 98966247473176)) (node (lf 29138736029701) (lf 1450033) (lf 57181383196708) (lf 17047126068)) (node (lf 120409073901723) (lf 12550815898) (lf 2023651) (lf 120409073901723)) (node (lf 123708011454609) (lf 1925325) (lf 3350935) (lf 123708011454609))) (node (node (lf 112711552966797) (lf 128104447402149) (lf 123709622395033) (lf 12483526684)) (node (lf 810731505810817156) (lf 106114751766697) (lf 9076870067985174806694) (lf 1695930)) (node (lf 990879889489084556) (lf 17181450400) (lf 140754603131102) (lf 990879889489084556)) (node (lf 24741763391523) (lf 990906280989720716) (lf 3342673) (lf 24741763391523))))) (node (node (node (node (lf 1204357) (lf 29140078370853) (lf 909391) (lf 3178861)) (node (lf 253969) (lf 1044928033423917192) (lf 14967087323) (lf 13892812828)) (node (lf 47832447000599) (lf 11879686289) (lf 7047274569) (lf 2080954)) (node (lf 4228128799) (lf 1728707) (lf 141304358772929) (lf 4228128799))) (node (node (lf 13221568645) (lf 99517413531813) (lf 15101206673) (lf 12080701492)) (node (lf 3288604689) (lf 3288703019) (lf 140202833862815) (lf 123156577386536)) (node (lf 13745439023113) (lf 434212) (lf 16040943787) (lf 13893173320)) (node (lf 53330676293663) (lf 56630687899719) (lf 3326221) (lf 53330676293663))) (node (node (lf 1122313) (lf 30239724216359) (lf 9076798002144061571270) (lf 15033171975)) (node (lf 12013707411) (lf 7449485359) (lf 9445746397716005191840) (lf 100067638165556)) (node (lf 972861642219094152) (lf 34088551759894) (lf 17248886961) (lf 126458199326806)) (node (lf 123705863954585) (lf 119310502125705) (lf 3178789) (lf 123705863954585))) (node (node (lf 6198790635083801870468) (lf 1384489) (lf 6510288921) (lf 109961363914776)) (node (lf 3557007381) (lf 26941055115281) (lf 1099004218327990436) (lf 12214460470)) (node (lf 17594132414476) (lf 35738356211743) (lf 1728691) (lf 17594132414476)) (node (lf 8265006124671490523280) (lf 1053962173398220994) (lf 3227975) (lf 8265006124671490523280)))) (node (node (node (lf 1335431) (lf 55528894308389) (lf 1958095) (lf 3252619)) (node (lf 9961593105864873607174) (lf 163830319906859) (lf 123709890863261) (lf 126454307012636)) (node (lf 87421443301523) (lf 12953460881) (lf 7047028777) (lf 13893107776)) (node (lf 6375596055) (lf 6778593349) (lf 3187075) (lf 6375596055))) (node (node (lf 13221666949) (lf 125906229469349) (lf 14698569875) (lf 1523847)) (node (lf 14026940557) (lf 97318390292621) (lf 9371954918371161129118) (lf 98967589650476)) (node (lf 396330512580509704) (lf 134702322458773) (lf 630829) (lf 126457259802696)) (node (lf 35736342732817) (lf 7896134315035445444742) (lf 3260687) (lf 35736342732817))) (node (node (lf 79791760533807327459983364) (lf 96218610196643) (lf 9076798002144061472918) (lf 15435874311)) (node (lf 29138736029715) (lf 7449600047) (lf 15504023779) (lf 109963242962996)) (node (lf 155033153011739) (lf 135252212596902) (lf 140753461969072) (lf 17047486560)) (node (lf 123705863938201) (lf 8560262138234951729288) (lf 3178801) (lf 123705863938201))) (node (node (lf 9887797121270329483268) (lf 216195324652584968) (lf 6510288969) (lf 125354526933016)) (node (lf 99516071190675) (lf 11215908654132681342992) (lf 60480119693350) (lf 125356540198966)) (node (lf 121506840682651) (lf 35738356162593) (lf 17114783959) (lf 121506840682651)) (node (lf 11208532131) (lf 5436448781) (lf 3244363) (lf 11208532131)))) (node (node (node (lf 873787397950718084) (lf 55528894275589) (lf 12396576851988690042896) (lf 10201653272)) (node (lf 1302663) (lf 102815948431523) (lf 123160135041180) (lf 100066832859176)) (node (lf 118209782161559) (lf 12148170915) (lf 15638257865) (lf 126456722931776)) (node (lf 14966595743) (lf 11953940561512800755716) (lf 3260675) (lf 14966595743))) (node (node (lf 73735) (lf 125905692565637) (lf 5906137108) (lf 1597575)) (node (lf 11879587985) (lf 96768634470564) (lf 436900846807679008) (lf 13087637548)) (node (lf 119307280507029) (lf 1098977826827436180) (lf 16040943847) (lf 15034081376)) (node (lf 53330676293657) (lf 44535120453701) (lf 3227925) (lf 53330676293657))) (node (node (lf 110510650499205) (lf 127005338443943) (lf 5973401673) (lf 85772107743256)) (node (lf 3556941843) (lf 11745452199) (lf 15504007331) (lf 123157382692916)) (node (lf 120407060603027) (lf 1107986125593821334) (lf 2007267) (lf 120407060603027)) (node (lf 106113677861009) (lf 1695949) (lf 3244351) (lf 106113677861009))) (node (node (lf 112710479126669) (lf 468400752277356552) (lf 123709622509769) (lf 94568469331996)) (node (lf 99516071190661) (lf 106114751783081) (lf 8781695141208057757862) (lf 1597626)) (node (lf 121506572181645) (lf 4362469408) (lf 16577650871) (lf 121506572181645)) (node (lf 15235113123) (lf 14832738501) (lf 3178833) (lf 15235113123)))) (node (node (node (lf 2483200005) (lf 125905424130211) (lf 14027432081) (lf 11275395112)) (node (lf 1187857) (lf 129205167022243) (lf 1576312102153994270) (lf 109962437656616)) (node (lf 7895918115861830975622) (lf 12282388627) (lf 15638241449) (lf 15033983072)) (node (lf 1318945) (lf 125907840311429) (lf 3211529) (lf 1318945))) (node (node (lf 1122439) (lf 1368103) (lf 51682952798278) (lf 1105999)) (node (lf 1543675923) (lf 1433647) (lf 123710025212065) (lf 123156845821996)) (node (lf 88520954912905) (lf 34638307581975) (lf 140203773485287) (lf 2080847)) (node (lf 88521357631641) (lf 3837319128084159971396) (lf 3326231) (lf 88521357631641))) (node (node (lf 92919001391241) (lf 127005875364007) (lf 5973401673) (lf 100065759117336)) (node (lf 1677893637) (lf 26941189365801) (lf 1099005867797004484) (lf 12483739702)) (node (lf 120409073868947) (lf 12550750362) (lf 2023635) (lf 120409073868947)) (node (lf 8264866511433774596240) (lf 1794255) (lf 3178821) (lf 8264866511433774596240))) (node (node (lf 918820095555379332) (lf 128104447402121) (lf 123159866687688) (lf 105563585773596)) (node (lf 1237015) (lf 97318390276241) (lf 1908841) (lf 14362820694)) (node (lf 990878240020267148) (lf 140750441808032) (lf 140754603065566) (lf 990878240020267148)) (node (lf 29139809902627) (lf 1695823) (lf 3211615) (lf 29139809902627))))) (node (node (node (node (lf 1335429) (lf 24741763391493) (lf 1712335) (lf 3244399)) (node (lf 385041) (lf 1044931881915957384) (lf 14832853147) (lf 117658213859356)) (node (lf 47832447049751) (lf 106114751733905) (lf 7047274537) (lf 13087801408)) (node (lf 6375612447) (lf 1859779) (lf 17248821441) (lf 6375612447))) (node (node (lf 10000375941) (lf 95119098552453) (lf 8265082710607389065360) (lf 12214255623)) (node (lf 5436088337) (lf 3288703013) (lf 140202699612375) (lf 125355600674856)) (node (lf 18143619768329) (lf 434196) (lf 130857656139946) (lf 117661166649416)) (node (lf 18143888220177) (lf 12027664488512367419398) (lf 3162383) (lf 18143888220177))) (node (node (lf 22541666164741) (lf 56628003282983) (lf 8191327264458147414166) (lf 15033491552)) (node (lf 10403111059) (lf 4228243499) (lf 9445746397716005126304) (lf 12483723316)) (node (lf 972865490711134344) (lf 100617327796375) (lf 140753462165712) (lf 17047404630)) (node (lf 123708011454623) (lf 8560262142083443769540) (lf 3309863) (lf 123708011454623))) (node (node (lf 7379382255801213173892) (lf 26940786663461) (lf 729161) (lf 13892780056)) (node (lf 3556941829) (lf 35737416605713) (lf 1099005867796758692) (lf 13893025846)) (node (lf 17594132365324) (lf 1432179870104141854) (lf 1108019663920054450) (lf 17594132365324)) (node (lf 1335331) (lf 1679437) (lf 3342663) (lf 1335331)))) (node (node (node (lf 1335443) (lf 55528088969221) (lf 1712209) (lf 3187075)) (node (lf 1187975) (lf 96218878664867) (lf 123160135155916) (lf 17046929436)) (node (lf 100615582834835) (lf 7084346957107568115856) (lf 15638257893) (lf 117660629778496)) (node (lf 6375858207) (lf 4899512325) (lf 3195139) (lf 6375858207))) (node (node (lf 13221798021) (lf 125905424130181) (lf 981902380672499858) (lf 12885426183)) (node (lf 10805715081) (lf 95119232770189) (lf 1843297) (lf 100067101294636)) (node (lf 396334361072549896) (lf 99517749035156) (lf 200117827764268) (lf 17047289928)) (node (lf 53330676293661) (lf 8486430125394151096454) (lf 3293455) (lf 53330676293661))) (node (node (lf 79791760605864921497911300) (lf 100616656707747) (lf 9076798001593970114710) (lf 15436144742)) (node (lf 1677893651) (lf 11879702699) (lf 15772459235) (lf 12080242740)) (node (lf 87421711769747) (lf 135252212596886) (lf 1153052362061512880) (lf 126459138850916)) (node (lf 106113677893777) (lf 8560262142083443769480) (lf 3211569) (lf 106113677893777))) (node (node (lf 86321394720901) (lf 468400752277372964) (lf 53332287234073) (lf 126454038577176)) (node (lf 99516339626131) (lf 97318524526761) (lf 57181517430822) (lf 126456051843126)) (node (lf 121506572230797) (lf 4362584112) (lf 17114783927) (lf 121506572230797)) (node (lf 11476967587) (lf 630853) (lf 3260747) (lf 11476967587)))) (node (node (node (lf 1409359877) (lf 88255274378863047984037892) (lf 123709085556937) (lf 10469212167)) (node (lf 1433735) (lf 129205167038635) (lf 1826911) (lf 12483625000)) (node (lf 118209782145171) (lf 12148170899) (lf 15638257833) (lf 17047224384)) (node (lf 10671579287) (lf 125907840344261) (lf 3285391) (lf 10671579287))) (node (node (lf 188423) (lf 125906229436549) (lf 557076) (lf 13422362631)) (node (lf 14027202705) (lf 96768634470540) (lf 53332220182560) (lf 109962706092076)) (node (lf 88520954929289) (lf 1098977826827436180) (lf 17114718443) (lf 15302516836)) (node (lf 53330676293649) (lf 40136939708425) (lf 3277077) (lf 53330676293649))) (node (node (lf 92919001325701) (lf 127005875314855) (lf 729175) (lf 92369177608216)) (node (lf 29139004497941) (lf 16040452267) (lf 1876069) (lf 125356405981236)) (node (lf 120409073885339) (lf 102816351084699) (lf 2007251) (lf 120409073885339)) (node (lf 123705863905425) (lf 1679555) (lf 3277119) (lf 123705863905425))) (node (node (lf 112711552868493) (lf 97318121824421) (lf 123709622509721) (lf 98966515908636)) (node (lf 99516339626117) (lf 11879702697) (lf 9076843046387410583718) (lf 13423296584)) (node (lf 720662262378037388) (lf 12953452704) (lf 1153061708850118878) (lf 720662262378037388)) (node (lf 8338730055520019054755) (lf 13758931085) (lf 3211601) (lf 8338730055520019054755)))) (node (node (node (lf 4630683653) (lf 99517413499043) (lf 15101206729) (lf 11543085063)) (node (lf 2214731785) (lf 1053937981860438178) (lf 140202833862875) (lf 11274936360)) (node (lf 7896026205551422750854) (lf 12550824099) (lf 128108474212521) (lf 15302418532)) (node (lf 35736342749213) (lf 918844288368394372) (lf 3227913) (lf 35736342749213))) (node (node (lf 1237127) (lf 25841275035683) (lf 51682952798230) (lf 1695879)) (node (lf 14295127719955) (lf 3288719403) (lf 123710025113761) (lf 125355869110316)) (node (lf 720660063086346376) (lf 4161200166) (lf 140203773452463) (lf 2080975)) (node (lf 106113677910173) (lf 3837319124235667931144) (lf 3326235) (lf 106113677910173))) (node (node (lf 110511187435657) (lf 6715398561535624495238) (lf 48934106505241) (lf 12483493912)) (node (lf 3556974613) (lf 35737416622125) (lf 1099005867797004452) (lf 105565330604086)) (node (lf 981871590655615122) (lf 102816283967642) (lf 2023603) (lf 981871590655615122)) (node (lf 8265006124671624773784) (lf 1794243) (lf 3227973) (lf 8265006124671624773784))) (node (node (lf 918828891648401540) (lf 792726454291169416) (lf 123159866687640) (lf 13087506460)) (node (lf 17044108140563) (lf 11879686313) (lf 7047274597) (lf 15033909344)) (node (lf 990879889489035404) (lf 140750441808032) (lf 140204243271902) (lf 990879889489035404)) (node (lf 55528088969251) (lf 663631) (lf 3277151) (lf 55528088969251))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d5622d84710cd1 0x523abc24909d9 0x7bc14f83e187c2 0x145c12b82868eb3) (w 0x86c11580148eb7 0x1d7e0e9837c8ebb 0x1d860e881c10135 0x1d8e11282330a45)) (q (w 0x183c2e647658576 0x1d9e04682eb0b4e 0x1da6000859b0b31 0x17b23b5c2db06dd) (w 0x41e985910c1a 0x1dbe214844e8edb 0x164600085930b21 0x2342c786110b51))) (q (q (w 0x3c11d45938002 0x2cc2a84771800a 0x2ce28e830b0512 0xdc23b9c1af06e1) (w 0x7bc1504775836a 0xc923bbc2bb056e 0x1741434779841a 0x8cc26f477b8616)) (q (w 0x1dfe1c484348efb 0x26a3c0c249067d 0xdf23c1c1c703b6 0x7cc13147858606) (w 0x1e2610983248f0f 0xc923c5c0730171 0x7e4192478d840a 0x2342cd85b08f1f)))) (q (q (q (w 0xaea3c8c5e70b37 0x1474395479380e6 0x1e5e11e84ec8f2b 0x10ca3ccc15106b5) (w 0x1e76065879b88ae 0x141c396479f866a 0x1e8e0eb809a8f43 0xf923d2c22d09bd)) (q (w 0x15423d3c48d0916 0x1ea618282bb015a 0x523d5c1a906e9 0x12ca3d6c317062a) (w 0x18442f547af835e 0x2341e985a90f63 0x1ed60cc815e8f67 0x1b5a3cac7950d39))) (q (q (w 0x118c21c47b78a36 0x1eee0ec81468f73 0x1ef637a862d0029 0x1efe38c86390eb9) (w 0x9fa3e0c4ff09b5 0x147c14147c385f6 0xc2435947c58452 0x89413f47c785fe)) (q (w 0x3b419947c985f6 0x115c21a47cb862e 0xf341f883a08f9b 0xc5419847cf879e) (w 0x1d7419680c88fa3 0x86c19847d38aae 0x1f5e17a809a8fab 0x1f66127831b0695))))) (q (q (q (q (w 0x1f6e1a5855f06a5 0xe0c1e647dd84a6 0x15bc2bc47df8702 0x93c18d83508fc3) (w 0x1f9611282888fc7 0x1f9e1d585710895 0xd3a3f4c2570509 0xbfc14447eb8ade)) (q (w 0x133426e47ed844a 0x1fc610e82848fdf 0x1fce190831f0029 0x1fd617f82290511) (w 0x26a3fbc2950569 0x7b414447f984a6 0x105c26547fb850e 0x1ff6129834a882f))) (q (q (w 0x5023ffc19106b5 0x54404d4801839a 0x20162b6857a9007 0xa7c1ae48078942) (w 0x202e11683349013 0x137a2f5c5eb07a5 0xa4404d480d89a2 0x20462ba834e901f)) (q (w 0xd62401c2911005 0x1e6404d48138522 0x11ec40047999026 0x72c0e687109003) (w 0xefc05183bc902b 0x66424484ac877f 0x77c04881e4902f 0xec428c83ac83bf)))) (q (q (q (w 0x16342f483d283cb 0x2d4169809a8b1b 0xc3417c809a85a7 0x14e412b84f29033) (w 0x207626784dc9037 0x5240fc2f70135 0x175a410c2350442 0xda4411c5ad0c12)) (q (w 0xc4c1984825811a 0x20a618c835a904f 0x9c2415c0df0655 0x9ba416c2490a12) (w 0xd0a417c5030492 0xce2418c0370072 0x13da197c32f0ab2 0x13342b883ab0a22))) (q (q (w 0x144608a83508673 0x137a3d1c1c50f45 0xe6c2714833845e 0x12c239812c906b) (w 0x20e603d82ba906f 0x165e1e985970bdd 0xd322f7c20704e9 0x4dc13f483b849e)) (q (w 0x20f606f8434826f 0x5fa41fc07b02fd 0x4541a748418196 0x211602581309087) (w 0x6ac422484788d2 0x21261c68438908b 0xf4a425c1150895 0x36442245ed8bda)))))) (q (q (q (q (q (w 0x213e28784de909b 0xcda428c2e304e9 0x8b419848538466 0x215e0d7837490ab) (w 0xdd242cc2570699 0x16a4046485b85c6 0x11be23788448b53 0x211618082f10135)) (q (w 0xd0242ec3a509dd 0x8f4139485f820a 0x40c080859290c3 0x21562b4885490c7) (w 0x2122430c04510c1 0x3ac00a484988aa 0x37c098486581e2 0x21a606b813090cf))) (q (q (w 0x67419788670db5 0x21b62a9834c90d7 0x19c435c02310d5 0x194c05780450ce2) (w 0x1484435806490df 0x2bc022867110de 0x32c098486b8ca6 0x114338886b10df)) (q (w 0x21bc338486b833a 0xcd2438c19d008a 0xd2c1a782790aa6 0x11241e2844e90e7) (w 0x3221e2c5530aae 0xf1419a875d0856 0x153a3aec1950322 0x14c419e837305b6)))) (q (q (q (w 0x1d4c27f84eb09de 0x1d4426084bf0746 0x15a41e2844b0fce 0x11d419985530aae) (w 0x1d740ce871703c6 0x21cc37881050e8e 0x2bc39180fd0ce2 0x205c3e941e38ca6)) (q (w 0x364347832f03a6 0x194c391873f078a 0x4143a381e30666 0x3f433888730de2) (w 0x1943d68131025e 0x19c4329872300ce 0x21ac057819d008a 0x8c197406590e2))) (q (q (w 0xcda032c87100ca 0x11c409841e38626 0x11ac434437381ae 0x10521e2c19d008a) (w 0x12dc2ed83eb0bf6 0xba4170808d0b62 0x1d3438b846306ea 0x18c3d181c30d56)) (q (w 0x194c39f83c50ce2 0x2640ce86510e7a 0x219a1e2c3b30302 0x1d34238819d008a) (w 0x1a3c0de86710382 0x1921e2c6db078a 0xf1633883c508d6 0xfac25fc5f307a5))))) (q (q (q (q (w 0x2342d884b70bb6 0x118c1ba82e905c2 0x70c355874d0e2e 0x1cfc1e280630f46) (w 0x674328873d0ca6 0x1d321e2c1810132 0x11cc23686710f46 0x1b6a260c6530e7e)) (q (w 0x674022806510d2 0x1a3c39784c10ce2 0x71439f80990ec2 0xdca2d8c3c50ca6) (w 0x19436d4373808a 0x70c347867106e6 0x1cbc260819d037e 0x16c43a68099078a))) (q (q (w 0xdce072832680cb 0xb0c20884130f65 0x1c5c1ba8371096e 0x13042d8874d00ca) (w 0x2640ce86510e7a 0x1961e2872f0302 0x2bc010813d00cd 0x113421484ac8303)) (q (w 0x14e427843c58896 0x18342cf44118ad6 0x130603182868853 0x22cfc60d0bbd) (w 0x13ca2c5c60f0b16 0x154c2aa85390a2a 0x177e292829e8b63 0x26a3aec0df064d)))) (q (q (q (w 0xc241bf47a38c5a 0x1f4e26684108f5b 0x124624a83d90921 0xdea24ac51b09b9) (w 0x12440e587e78b06 0x146c1f9842690d3 0x26c29d85490a9a 0x1c44434866a884f)) (q (w 0xf8c24748698eba 0xf5c1ef848e90d7 0x139c2aa84e090e3 0x139e3c4871289c3) (w 0x72c29587ad0d4d 0x21ce2c1878d0922 0x139c43987890cd9 0xc2421344e78eba))) (q (q (w 0x72c32b86150cce 0x160c24881cf037e 0x21ce2c187ac884f 0x17ce2f9852d07a5) (w 0x80400085990bb6 0xc9c19280e701aa 0x1e3430d869f10eb 0x1e3421388730d3f)) (q (w 0x7e41c484e0884f 0x1474192843110e7 0x1e3427384270d32 0x109e3ae886908c6) (w 0x137c25c85530aed 0x1c4c28e84cf0a8e 0x1604192878903f2 0x123424583e50a6e))))))) (q (q (q (q (q (q (w 0x139e213870d0e0e 0x139c434c3730cf9 0x14ec3c1837c89cf 0x16042be83090b02) (w 0x21dc25e837e90ef 0x199c30a83090b02 0x21de02e80b88ccf 0xc2433381d906fd)) (q (w 0x109c3ae858109ce 0x199e1d2844089cf 0x10ca43cc115028d 0xc1c3eb487b8196) (w 0x1034205857c8faf 0x139c3c6869890fb 0x2064252857c90ff 0x1e863d0869c9103))) (q (q (w 0x1e8428685050d51 0x1a6c3d386728f43 0x103429b83730f1a 0x129440c854c9107) (w 0x12e62be85850972 0x16143c686a10c3a 0x109c43f84e71106 0xfd41f983c6884f)) (q (w 0x110407e813e89cf 0x72c0ec849090ff 0x2216129834c9107 0xd3c1a681130ff1) (w 0x221e18483768ff3 0x19c43c686ab1106 0x9601284e29113 0x1d7421388890e2d)))) (q (q (q (w 0x138e1c48430884f 0xc92444c22909c2 0x222e231843109b2 0x118c44588890e25) (w 0x222621386b30e22 0xf94446c29706b1 0x1c1c072867d0916 0x1fcc1af488f8e1a)) (q (w 0xae20b7c07902de 0xa5c3f98079044e 0x123424583e5111e 0x222419380e50cfa) (w 0x1acc318870d0e0e 0x222629086f3084e 0x16641ca85db0bc1 0x7f4218800107de))) (q (q (w 0xecc19280d501ce 0x1c4423183270c5e 0xa5c3f983588b33 0x16431887070de6) (w 0x734447c3e50292 0x1664246848b08f6 0x109c359870d0e0e 0x1984072867d0196)) (q (w 0x223a2ccc32701be 0x2054246848b08f6 0x19842cc888b0e22 0x32c07280df0cfa) (w 0x1acc3868707064e 0x16664448699084e 0x15f2444c4570861 0x12f625e87830a76))))) (q (q (q (q (w 0x1a12447c5370a99 0x124a342c3030ebe 0xf74342849382c6 0x6741be468587aa) (w 0x14dc440854c8ebf 0x1ae431086b50f4e 0x14e42a74881883e 0x200430a48918a2a)) (q (w 0x200601f803d0c32 0x1bd637a87a70cf5 0x37c40084bd06f9 0x161c18180cb01ca) (w 0x12f62c38685064e 0x2204342c3730ce9 0x12f63618587097a 0x19521d0c3810741))) (q (q (w 0xa22440c0e501be 0x220c1be4893844e 0xdfa44ac3030b0e 0xc9a44bc3030b0e) (w 0x220644b81d31102 0x5da25ec4bd112a 0x108c3c5489780e6 0xf541ee848e8f17)) (q (w 0xf76243835a87ab 0xf740bb80790fe5 0x200c15b43dd890e 0xf7424783f902ee) (w 0xf761ea88710922 0x200e441830306ed 0x226623184570e81 0x226e1be85830d85)))) (q (q (q (w 0x123c00383e31011 0x5440bb83f900fe 0xc3440c82f90196 0x118c358889b0866) (w 0x124440186210d7a 0x200e44184bd07aa 0xdda404c5830e09 0x11ac335489b9106)) (q (w 0x73c3c5489d88c6 0xa441ae489f8606 0x5b40df809b1143 0x228e24883d507ba) (w 0x197c452c0df0865 0x227443d88a3114f 0xde42c186530606 0x200c2488303113e))) (q (q (w 0x229432c489f897a 0xdda455c89d1153 0x160c1bc48ad839e 0x21ec4518705115f) (w 0xf44568303113a 0x200c4558303113e 0x16b225ec4bd0922 0x208c04645ad8c12)) (q (w 0x21940bb480386ce 0x5441ae8295055a 0x219602281409047 0x113244fc0fd0285) (w 0x2222223c4470aba 0x12f42cc444d8712 0x203c15b44bd884e 0x5ce0b981c9037a)))))) (q (q (q (q (q (w 0x20822ccc22909c1 0x1cc0bb82bb02a6 0x1244318887107ba 0x21ec445871302e6) (w 0x119c379863107aa 0x208a0b9c4910e22 0xc14179809b037a 0x18c41ea887102e6)) (q (w 0x17020b9c4910de6 0x19821eec5a70c1e 0x1c242338173114a 0x9040f54173897a) (w 0x119c2318728901f 0x222e44d817290e3 0x124443d88ad1145 0x226c45286149137))) (q (q (w 0x12f443881731116 0x190c24b84469137 0x5cc181889a9147 0xf761ee808c9137) (w 0x12f4438888b114d 0x5ce0b983031136 0x222e2c185390a91 0xdf244dc4270d85)) (q (w 0x1acc44188a78b06 0x177c2bc4883884e 0xd741ad855f063e 0xbe42c1881902a2) (w 0xf5444d88831157 0x109c35986b10c42 0x21c445443d58922 0x12f4213817307aa)))) (q (q (q (w 0xf561c6843082e7 0x5dc0a988210e26 0x1c1c0fc83290196 0x5bc15c84670c62) (w 0x1e9c0e686f3052e 0x18c438483730cfa 0x5cc25e87070e1a 0x5bc44a817282df)) (q (w 0x12463ae866082df 0x5bc0b9888102de 0x12f6455837c82df 0x161c36185370971) (w 0x1ad43d386210d66 0x5cc213816f0d72 0x5be213816f0d0a 0x5ce01f80410695))) (q (q (w 0xd2e2c1853b0af1 0x2232213c5370af1 0x18c0a444b98632 0x1e8e37d87a28d0b) (w 0xada3d3c115088d 0x4641a7482187f2 0x11ac33448818aea 0x9c040488388ae)) (q (w 0x17443b814907f2 0x1e2e02f878a8103 0x3ac086842d0191 0x26c00a83e502a2) (w 0xa4414a82970fe6 0xaec15a883900f2 0x1c1c3c782bb00e6 0xd62216c6310e1a))))) (q (q (q (q (w 0x10b437947f3852a 0xc14179809a885b 0x10b4383882310ef 0x21da411c70d0c62) (w 0x18c42168823037a 0x208e379842d8e1a 0x124244ac15306b5 0x14ba248c8691046)) (q (w 0xf4c2f4860f0c0a 0x17a608b834e8a5f 0x1e62302c4d103ed 0xddc24847998632) (w 0x208e24b857e8923 0x9c2434c53109d9 0x163c000489b8492 0xf4c3d885fc8b1f))) (q (q (w 0x156c2a984e48f63 0x22ae2b7857e9153 0x10fa2d6c5ad0119 0xeac27848ad820a) (w 0x102c40b48b18ae2 0x60601e8180902f 0xeba2efc2d70bbd 0xe0c1d643af8706)) (q (w 0xec61c183b0875b 0x10ba255c40b0955 0x102c256442f870a 0x98e0208262895b) (w 0x98212fc04104bd 0xb543c342618082 0x46e01f811a8f0f 0x47208fc03f023d)))) (q (q (q (w 0xf4033411d807e 0xe7e1c0839e80cf 0x1df2169c40d05a5 0xdc085477d8ad2) (w 0xe9e01d83a68217 0x1321d4c03b0751 0xd4027404d806a 0x126e201849a809f)) (q (w 0x105224ec4030939 0x1014299441587fe 0x92e01c824a8a67 0x1fd2084c0370211) (w 0xc643fe47f58a3a 0x22ce18c88128ffb 0x1bd20f2c38303c9 0xc0c45346f58df6))) (q (q (w 0x219e2358866916b 0x1f3a456c4591159 0x118442647cf8fbe 0x213601b88628fbf) (w 0x225ec8b50979 0x16ac04640018b2a 0x169e2d3808c8b2b 0xf4a046c5af0119)) (q (w 0x183c2d343d38be2 0x16ae30885b28b4f 0x17aa2c7c6110b1d 0x18342f245af8c22) (w 0x16d630685b48b67 0x17e2000c6090001 0x180404645e58c02 0xf4e30083d2811b)))))))) (q (q (q (q (q (q (q (w 0x16922d0c5db0b41 0x176c2de45a58bb6 0x16fe2ed85be8b7b 0x522e5c5db0b95) (w 0xe0400a4387870e 0xf5e1eb80148703 0x521c2c3850029 0xf7c00a43838706)) (q (w 0x176e319801487bf 0x522f5c7190029 0x1a6c00a45f18d6a 0x180639180148bf3) (w 0x52304c71f0029 0x1c8400a460d8cfe 0x184638d80148c1f 0x52319c6cb0029))) (q (q (w 0x1b8400a467f8e0e 0x198e33180148d37 0xf9200ac71d0029 0x241f240118022) (w 0x4e00983e48013 0xe9a1f2c63507c9 0x10041d443a78802 0xebe20483ae8753)) (q (w 0xec21d6c4090759 0x1043c343b18812 0xe0e02183828c6b 0xf922edc0330bb5) (w 0x10240f243e58c7e 0x17ae31c85ea83cb 0x17e22f8c6210be1 0x194c30045f98c3a)))) (q (q (q (w 0x182632586088c03 0x183a306c6190c19 0x190c308460f8c9e 0x186631286328c23) (w 0x1a6a319c6310cfd 0x1854331463f8c52 0x5632380148cc7 0x18ca25ec5830979)) (q (w 0x1c3414a82970022 0x19fe38682970012 0x17142f68529042d 0x1f210bc58b0b22) (w 0x5741ef458b8052 0x13d42ad84f882bb 0x26c0a8835c89eb 0x17162af835a89f3))) (q (q (w 0x13e6178830109f1 0xd6234dc0530171 0x5741ad46b58632 0x17c21180b88d97) (w 0xc8418f83de8dc3 0x11c423686648e0f 0x1c9423687348e33 0xc8444680108e37)) (q (w 0x7dc2ad834c8e3b 0xc6414a8219049e 0x14f426985268e3f 0x8f444f83428e43) (w 0x10942c085508e47 0x65c063811e8f0f 0x1d2428586a4823f 0x9040fd827090c7))))) (q (q (q (q (w 0x22de1c78438916b 0x15ea45cc2411099 0x22e245dc8ad092e 0x443de48b9848a) (w 0xb8c1b748bd8026 0x13c42b08444917f 0x3bc0b044f18756 0xcca0b0c17f02f6)) (q (w 0x5fa2b0c31701de 0x87c19848c181ee 0x2431948c3862a 0x1862462c0130022) (w 0x231e00980110012 0x213205fc101017d 0x2326098812b0092 0x13ba45ec0091179))) (q (q (w 0xea2465c2490a06 0x136a466c5950b66 0x36421948cf871a 0x18fa469c46511a3) (w 0x1b9c00980090022 0x6d40d4868891ab 0x2366060811c91af 0x17d2463c6d1118d)) (q (w 0x4b246dc4150b1a 0x231246ec037006a 0x16342d148c58e1a 0x237e1c887b28b47) (w 0x17e224ac3970929 0x238600480130022 0x2382471c231065d 0xfbc21c48e18d42)))) (q (q (q (w 0xffc20184b491cb 0xe141c38566896b 0x23a61f4843891cf 0xcca475c415096d) (w 0xd409748ed8622 0x8cc3a448ef806e 0x3dc33148f18d7a 0x6c409848f381de)) (q (w 0x62c09548f58092 0x3bc07b87bc91ef 0x23ee0da837491f3 0x131a47ec0fd069d) (w 0x69c09848ff883e 0xc441a641a78092 0x4aa481c56f1203 0x3fe23580cf01fe))) (q (q (w 0x24161c8838d11d5 0x241e13a81e904e5 0x582484c0790061 0x129424f809b00e6) (w 0x243626884e49217 0xd02487c3a709dd 0x9ba488c33f1172 0x17ba489c1fb0482)) (q (w 0x17be4898591008e 0xcbc27280cb0efd 0x1dfe46e87b289cb 0x9c246ec8310c4d) (w 0x100c2584125824a 0x12c1e0491587fe 0x241e0948906922f 0x1a2407780f70029)))))) (q (q (q (q (q (w 0xddc44088449233 0x1d242c087509237 0x247e0d88374923b 0x19143d9492185d2) (w 0x249632887b29247 0x136a493c233065d 0xcc2107c393041e 0x22f2494c5690466)) (q (w 0x1e403d87bd02aa 0x1bec47c817f02f2 0x1ef403c817e82ab 0x68407f492b91f2) (w 0x17dc0da890481ff 0x1c142c085af0dfe 0x248437c85290862 0xb8c47d45f788d6))) (q (q (w 0xfbc2c0852f0dfe 0x1be42fb84310e0a 0x2024379865f08d6 0x202618184908bef) (w 0x242a496c75d0d8d 0x24be263888f05e6 0xd32498c6170f65 0x9ba499c26f047a)) (q (w 0xd5249ac2cb058a 0x1294485811d04b2 0x3c37d862d0942 0x15bc2bd856f062a) (w 0x15a426884e49217 0x109c0aa44e5843e 0x1d8a485c56f1216 0xabc20f85490e42)))) (q (q (q (w 0xcbc49785370562 0x18b447c815502fe 0x53405f41558df6 0x83c38040bf81fe) (w 0x2fc0f384e50ed2 0x55410f832f0196 0x18ac2fb890b0dba 0x19ec379865f08d6)) (q (w 0x12c45a40bf8b7e 0x12fc2ee8769072a 0x68448240ff8b1a 0xaf405f87b30dfe) (w 0x24ac380814f0f46 0x1bcc490892700e6 0x5fc2c685f50e0a 0x32c06c867b02f2))) (q (q (w 0x12fc067876903ce 0x10c400f86f907de 0x18ac32f846b0866 0xb8c4838374817f) (w 0x12fc3b480bf0d62 0x10cc1f7801f019e 0x11ac37c862b0862 0x17dc1bd86f30cbe)) (q (w 0x1df205fc65f125a 0x3bc307414d899a 0xeac3a0414f8d1a 0x1ccc49141558e52) (w 0xf0e1e185468563 0x1bf4444838909b9 0x15a426684110756 0x161c1bd44e58e0a))))) (q (q (q (q (w 0x139627286f68b7f 0x1bf419488731111 0x1c1426684110756 0x1c0c27286c701be) (w 0x141c32f87010dee 0x2fc27e850b0a1a 0x139622c8432817f 0x18fa2fac0ef066d)) (q (w 0x53a2fbc67901ee 0x17c20a7c68d01ee 0xc54119862d846e 0x1c86199832f062e) (w 0x21323b1c23309c1 0xd0c139820705ca 0x1424124882d116a 0x924139482d8096))) (q (q (w 0x16042b7842690e7 0xc1420e854c884f 0x23e61888350883b 0x13ac1238791074d) (w 0xc641a7479189da 0x241e1c483c8920b 0xa7a40fc30b103d 0xc8444a490b83e6)) (q (w 0x248e18f87f2912b 0x15e2485c2d51215 0x16ec085492785b2 0xd0c19f80010316) (w 0xd940d283708003 0x24b626684f69257 0x1782497c3eb0f65 0xe9427545e18ed2)))) (q (q (q (w 0xf142b28880926f 0x96c1aa49398896 0x209249dc31b0ae6 0x2f4084493d8932) (w 0x25060d584b2927f 0x1e5a4a1c0cb0655 0x6542bd47978a62 0x251e24c87b2928b)) (q (w 0xdd24a4c19d027d 0x1eca4a5c2e9036e 0x24ac1b1894d836e 0x1eca4a7c36f06ea) (w 0x3742c7495187d2 0x4b60968953819e 0x12ca4aac1ff0ed9 0x25660da895788ca))) (q (q (w 0x256e18a83170f79 0x117e082845f0ccd 0x164a1f8c3f1073d 0x126a4aec2450482) (w 0x17fc24e495f8bfa 0x14b417549618b2e 0xd942d385cd0f66 0xbfc2a4496386c6)) (q (w 0x259e23d80be92cb 0x25a629c856b0af1 0x15da4b5c52d129d 0x1f4a4b6c4a10b02) (w 0x251416947d38a1e 0x25162b7837b06f2 0xa024b7c1bf0135 0x73c4b749718612))))))) (q (q (q (q (q (q (w 0x536287814c92df 0xc9a4b9c2030b21 0x15cc1a6497581a2 0x13b24bcc25712ef) (w 0x16524bdc2c50582 0x12dc25980a9031e 0x64c0a2497d8586 0x119c1ea497f8292)) (q (w 0x35e06b83269303 0x80c10a80d1042d 0x44c1a940d1864e 0x80e18382f50136) (w 0x113c22284770235 0xe0c30884a10ada 0xf940088013070a 0x15a411187d08237))) (q (q (w 0xd4e189835a842f 0x8bc10e838309ed 0x2c41424385899a 0xc6c1c147d18502) (w 0x50c01081469307 0x261e24f857a930b 0xa224c4c1970239 0x18c144498b80c2)) (q (w 0x263e4b78376931b 0x1f524c8c0f70c65 0x8ac30047d5862a 0x8bc14449938436) (w 0x20a24cbc05b132b 0x263c183809b032e 0xc641a7834d04a6 0x26260638988832f)))) (q (q (q (w 0x263e02d839b0795 0xa1a41dc31b1075 0xd424ccc2810046 0x12da4cdc03f0082) (w 0x140442e499d835e 0x104c0db84b6933f 0x10ac08b844e9343 0x269618c88849347)) (q (w 0xeb24d3c8810135 0xd1c22743ad8086 0x144c49649a98aca 0x26ae2ba8988925b) (w 0x24b24d6c3190699 0x137a4d7c2570ae6 0x1b2a4d8c55b0aa6 0x1b2e190800f000a))) (q (q (w 0x2e41fd816d02bd 0xbc01182ab06b6 0x18024d9c071000a 0x26d639f80130022) (w 0x180e2cd86030935 0x1802032c06503c1 0xa5c1af49b78ac2 0x3d411583349373)) (q (w 0x140628088ce9377 0x26d24dec1f304c1 0x18024dac73f0012 0x5fc0bc807902a6) (w 0xebe02183ae937f 0x7921d8c0430761 0xfdc2c541e58086 0x256e189895a8b17))))) (q (q (q (q (w 0x23ca37dc6fb1179 0x15d44d148bd81e6 0x268e22b843e91e7 0x1c822fac3170be9) (w 0x133442747218ad2 0x212e2ba884a909f 0x22124b6c56d12d9 0x147c4cb49c18ade)) (q (w 0x263e28f898e932f 0xe124d4c55f1351 0x2bc03243858a26 0x24c6341893080cb) (w 0x2572492c73d1249 0x100c4a3495d8072 0x24f6201893c928f 0x1b2a4bec4b512f9))) (q (q (w 0x14d429346cb8016 0x249c1aa49c3852e 0x27161248342924f 0x16421eec3dd0375) (w 0xcca4e3c20b03fa 0x1bc0bf49c981e6 0x27360ab835a9397 0xd624e7c2910565)) (q (w 0x234305429b8536 0x274e03c82ba93a3 0xde41bd81bf1031 0x88c19b49d58b06) (w 0x1b9c4ea86f093af 0xa3c15949d58c52 0x27660678432851f 0x21aa4edc3130665)))) (q (q (q (w 0x83436c486b87b6 0x21dc15b49dd8e9e 0x2786080834293bf 0x278e28e822d12e1) (w 0xd0a4f2c2e70f65 0x22ac39f49e7817a 0x21f24f4c40b081a 0xc4c1ac487d8b06)) (q (w 0x27b607988ec93d7 0x15f24f7c5830e7d 0x21f439f49f18b06 0x894197487d8e1a) (w 0x274e11389d293e7 0x253a4fac2490689 0x268429487b312f6 0x1b9c495863b07fa))) (q (q (w 0x1cec392871b13d2 0x147428b85210e6e 0x1cda38dc4af09fa 0x1cec3d987d30a52) (w 0xdbc3c081b705c2 0x18ec20483fd06e2 0x6dc2cd44099256 0xd8c174859a8e4b)) (q (w 0xfbc204894f097e 0x1b9c49584630862 0x1c6c350863b07fa 0x10264f4887d0e7e) (w 0x102c20685810af9 0x8cc0f1471b8e7e 0x1c6c39a41e38ad2 0x15d442144098812)))))) (q (q (q (q (q (w 0x21f608783508e37 0x102e205840d0afd 0xc9439b81f91361 0xcc239bc40b0ef2) (w 0x924283826f03f2 0x157c2a9856b0e76 0x1b9c17f86a105b6 0x1a8439b86d10816)) (q (w 0x27a418182ff0b12 0x101c206854b0a8e 0xff44b5440b8812 0x1ae439a82db0c76) (w 0xff44f7870c87fb 0x152c4f486e70816 0x103420384090a8e 0x102e188833487fb))) (q (q (w 0x151c1fe85810e7d 0xff620684070812 0xcba203c0f3065d 0x10a4026440981ea) (w 0x16264e385ec881b 0x18ee1a689ab0fb5 0x164a350c56910a5 0xe9421e41e983d2)) (q (w 0x162e2c582ba8b27 0x210a1dbc3b709d5 0xd4235cc5750632 0x134c4e143518632) (w 0x2084015817e8da3 0x1122373c07b0566 0xff43b0470d902e 0x26e1fe809a8e6b)))) (q (q (q (w 0x1e0a39bc3fd0f31 0xff440c473b87fa 0xf161fe83c48e7f 0x1fe23b0c3fd10ed) (w 0xff425e478387fa 0x4e1fe8012897b 0x211227cc3fd09f1 0xff438e479987fa)) (q (w 0x461fe80108e3b 0x246a004c3fd0011 0xff440f47f987fa 0x207e1fe896e9033) (w 0x269a422c3fd1271 0xff40cb485387fa 0x46e1fe811a832f 0x1f5a101c3fd0405))) (q (q (w 0xff44ef47d787fa 0x21de29c84f287fb 0x97a428c20510a1 0x8f43ed491b83da) (w 0x25ae0c5812e9273 0x25be01f80410fb5 0x11123f0c9450fc1 0x14ec04d4445875e)) (q (w 0x15ec2bc84a9128b 0x26ae00985ea934f 0x25b2208c5150821 0x2411c49c38a72) (w 0x1434285872a8473 0x44009861093bf 0x11d426449e98012 0x27de29c874e93df))))) (q (q (q (q (w 0x26a4c1c31d1305 0x26644c149f984a6 0x27ee2b1825709ee 0x65e0cb80411359) (w 0x134e29e84d309f5 0x14f628b853909e9 0x79627d81e509e5 0x1f6a279c0eb0c65)) (q (w 0x17c04d49fd84ae 0x1fc612787f093ff 0x198a500c99b0f05 0x96c27b4a038012) (w 0xc140e4878a940b 0x14fe29f81e48f17 0x46a3adc8190eb5 0x4c304411b8012))) (q (q (w 0x26a503c0090022 0x443314a098392 0x242607889089417 0x26a4b2c51712c9) (w 0x123a506c1d50386 0x95c1014a0f87ea 0x284608987ea8407 0x27f23c5c78b0e6d)) (q (w 0x4c5054a13822a 0x275433c4a0b8012 0x28560a980c893ab 0x285e011802f0795) (w 0x2402502c4d51409 0x1c340644a1984ae 0x1c3618e842b022e 0x1b0c10f82310c01)))) (q (q (q (w 0x286e0fc827505c6 0x45c064881711e5 0x43c1a748f38856 0x184250fc319143b) (w 0x136a510c0eb01e2 0x14ba511c38d041a 0x10c43c68a258716 0x289e397850d1446)) (q (w 0x6940db82c91049 0x81442d836f04de 0x28ae171826e9453 0xdc01d84410c81) (w 0x233620088cc945b 0x3541f785890649 0x1aac19384310b13 0x1b6c22886510e7a))) (q (q (w 0x28c64e38324945f 0x18c28c878f0fd1 0x1464509847c8a33 0x28ce07886188a33) (w 0x146651785190db5 0x25de28c831112ed 0x14642b983111085 0x142c51586c29087)) (q (w 0x7e430087510462 0x27241978a1f0ad2 0x1aac38280f30622 0x96c11e85190ae6) (w 0x24ba12dc71712ee 0x12dc24c82e905c2 0x194422884b306ea 0x1d1c34781af0e7a))))))))) (q (q (q (q (q (q (q (q (w 0x96e421825b0d56 0x12fc0cf81ad0b35 0x96c3a6484390b6 0x8dc319425b8e2e) (w 0x216412d492f8446 0x96e2b985190622 0xd541ac82d504c1 0xd540f983588a33)) (q (w 0x54c44b809a86ab 0xf44ff48598016 0x1a341d28680912f 0x14661aa851892ef) (w 0x6940db82471049 0x22fc102885b04de 0xf72123c50705c6 0x6f40bb49ff813e))) (q (q (w 0x114439e8a26943f 0x253442d4a2788f2 0xc9c2c48888929b 0x1144516873d0e8e) (w 0x162636d86ab144e 0xd3416ac2d51379 0xaea4dec31906b2 0xc4438d4a278ec2)) (q (w 0x52517c5891457 0x1c1251ac2370446 0x154c4e44a37937a 0x24f251bc311146e) (w 0xdc41ba82c305d2 0x28e634781af0966 0xcec5178747146e 0x1d3422886510b12)))) (q (q (q (w 0x162612d86ab0e2e 0xc6c517c3190f79 0x28de07580f11022 0x27e64b789f90fb5) (w 0x2822479c31d11e5 0x72409f4a09837a 0x6f404d4a3b80ba 0x3c451d813f147b)) (q (w 0x154c1a74a3f80ae 0x272618889c91483 0x28ec09f81bd13f1 0x28f651d8a3c9487) (w 0x291610d822b0029 0x291e29088190511 0x27e2524c25304fd 0x180451f8a4b8132))) (q (q (w 0x1f8c32988f31476 0x1a3c51b8575022a 0x28ac08a86db06e6 0x1e0a479c479075e) (w 0xa241a38a170846 0x44c0318819050e 0x18023c1c6530a42 0x290c08787831076)) (q (w 0x2064143478380c6 0x26a50bc6530a42 0x86413f82ef05fa 0x1e0c1a48a16946f) (w 0x21ec0318a430226 0xec41b9847d0d1e 0x114412d858911e6 0x1e0e188834e8693))))) (q (q (q (q (w 0x236a50bc3490db6 0x2740b284b707da 0x3240a5819103c2 0x154c2ae83351326) (w 0x6744e4868f142e 0xecc39e8451027e 0x1d34188847d00c6 0xd2436d825b11e6)) (q (w 0x264c523414b8b12 0x194c0a5810f0226 0x96c479847d00c6 0x21ec2c483490db6) (w 0x260c425414b88a2 0x90c2c7425b8aca 0xc6428c43498b72 0x9d40ce886487db))) (q (q (w 0x1466171820510b6 0x5141d780591305 0x15d408a88450e36 0x21964ba8a308b13) (w 0x2112479c151143d 0x114c3d74845822a 0x23e611e88f89307 0x21143f180f10705)) (q (w 0x512422c1150b12 0x3ac42249c9807a 0xdcc34548458b12 0xe143f44a178dae) (w 0xe1612b85730a26 0x5123f4c5751089 0x1c12422c0ed021e 0x8d44844a1f9246)))) (q (q (q (w 0x1c32518c39b1213 0xd24277470d81d6 0x35419341098212 0x22241c781090693) (w 0xe9421e84410932 0x42632884630a0e 0x1a3c329878b0e09 0x91c3c5c6c306e6)) (q (w 0x1cbc38b86510e7a 0x1aac3a987470212 0x1802084c1210676 0x162438680f1143e) (w 0xdcc347814b0212 0x1cf43a982470d86 0x1c5c355874d0ca2 0x1cdc38242478676))) (q (q (w 0x91c2ba81088b13 0x138c48441098e9a 0x138e49d8600848f 0x45423186c3048e) (w 0x250c28c42478ea2 0x1442c44519840a 0x1b0c12384e30ca6 0x1cbc2868a230a32)) (q (w 0x91e08a87170d56 0x180402c80f10281 0xeac1e281bd1276 0x1d3408a870d048e) (w 0x143c50242478ae6 0x143c27b43c58ae6 0x6f40e4809b04ba 0xf14300810f0282)))))) (q (q (q (q (q (w 0x222406583891212 0x15cc32986c30f36 0x28a20a0c751099a 0x1434511814105c6) (w 0x194419d872f075a 0x1d1c1b9868f0e7a 0x5043c6878a8283 0x97632987368283)) (q (w 0x72402888590c01 0x1c1412e80930122 0x1b0c1e284330196 0x288c3a883730d1e) (w 0x1434428850d08c6 0x11438b872f075a 0x1b0c12e870480a3 0x1e3402f83730d1e))) (q (q (w 0x424123814100a2 0x1aac0a583730d1e 0x1cba028c7170e9a 0x23e2084c40f0792) (w 0x7e450d8271021e 0x3cc4f68553065e 0xe8c1da81088283 0x3f40ce8441096e)) (q (w 0x4261c481450292 0x5042b4850b0ea1 0x4240228a3913da 0x1d1c21988890196) (w 0x1aac02886db1456 0x1c5c328814b0676 0x422028c74d08c6 0x118c44484330196)))) (q (q (q (w 0x1a3c3f487470213 0x52c028874d06e6 0x28f415e85ac8283 0x32c49f81430b76) (w 0x126407e84130866 0xe9421e84410782 0x114031872f0a0a 0x1d4c3f487470282)) (q (w 0x19440a5833b0242 0x1a3c02886530e7a 0x5063a6846306e6 0x284c3a381090e99) (w 0x4260a580510282 0x1d44123c38d1111 0x18c39783ad125a 0x95c50987470212))) (q (q (w 0x42602881410ae6 0x26c19a825310d9 0x5244bf89930392 0x3cc1888653108a) (w 0x3a42d585b88283 0x63405e801f127e 0x110421e84330862 0x15cc50c425d874a)) (q (w 0x1cbc12e83b58ea6 0x1c6c3a3814100c6 0x118c19d812102c6 0x1cba0a0c6db0622) (w 0x1d4414489810a42 0xcd40f08569016a 0x504188814912fe 0x52c42289930e9a))))) (q (q (q (q (w 0x21ec08486db00a2 0x227a12ec74d08c6 0xe9421984410196 0xed4231871b0e8e) (w 0x97403180650e5e 0x42436d83110282 0x1463a6814b00a2 0x2852032c5010ea1)) (q (w 0x24bc19b41098856 0x8dc31f41418ad2 0x8dc11185f88297 0x1afc1c686b684bb) (w 0xc42438a0e876b 0xf1603c817f02ee 0x2222053c0a707b9 0x44408444138722))) (q (q (w 0x3c427941098642 0x52e111814a890f 0x138e01b80390689 0x422279c1a50e49) (w 0x164518410981d6 0x1466165833e89ef 0x162611182370c1d 0xf322d5c231066d)) (q (w 0x1fda1e6c7cf005e 0x141c27645ad843e 0x26e400845bb8492 0x238a386c32102a6) (w 0x354219472581ea 0x1f3e06583268f17 0x273a3f4c2010649 0x35421a47f785de)))) (q (q (q (w 0x214605484b6908b 0x216618b80ed0669 0xcfc05282c103d1 0xc20f4c36f06e2) (w 0x3d430043998732 0x1024300486d81da 0x10263ea87cb1326 0x3d444fc237065d)) (q (w 0x16a247cc2170c02 0x253c1b1836d10a2 0x39c1f781e90b5e 0xc9c19284311256) (w 0x118c39e86510692 0xfbc4a649098e2e 0x22fc218892b06c6 0xb84492492d88c6))) (q (q (w 0x252c49583ef129e 0x194420486ab0862 0x102636d84630e7a 0x225c11880790731) (w 0xa5c1488601136a 0xd6444a815102ae 0x248c079831306a6 0x118c34783d50e5e)) (q (w 0x10242b487510e0a 0x24b436189090db6 0x1d3438b80510de2 0x237a1ccc6510e7a) (w 0x10c4495894b06c6 0x1cf432883990ee6 0x10242b4875108c6 0x1bc448486db0e2e))))))) (q (q (q (q (q (q (w 0x1f921ccc74d00a2 0x1b0c031852105b6 0xe44295872f129e 0xe64355843107aa) (w 0x1b6c20485690ea2 0x1cf432884631212 0x1c5c02886f10e9a 0xd0405e81e880a3)) (q (w 0x27944a741e9803a 0x253c16f83999256 0x11e02381308813 0x1f9610682050a5d) (w 0x105402785a10bf5 0x4c405188e90772 0x13e2328439096e 0xd6a051c2c909d9))) (q (q (w 0x13a1dcc1570e0e 0xcca00dc1310036 0x105618887d51232 0x11a2d0c235144d) (w 0x158c3be404781ba 0x5c415d45fb8d42 0x23a6111880c91bf 0x1d22484c1b10b51)) (q (w 0xb7c4f2492d8ad2 0x43c52087ca925f 0xf7c0af493b8622 0xd6c1ac811303e6) (w 0x3cc07a834f069a 0xc44198832f0aa6 0x17e20f9c93b12de 0x250e3488231043e)))) (q (q (q (w 0x89410d822b0be1 0x8b412e49439286 0x164e22a859284bb 0x25361d787a70e4d) (w 0x5224bfc0eb1465 0x15c427849b980ba 0x20644c5809a89e3 0x94c14045718a42)) (q (w 0x262e29088190ae2 0x244e7c48d02fd 0x283e025827293cb 0x284e01a803904e5) (w 0x26aa1eec18707b9 0x24224d5c0110012 0x15d428849098342 0x27fe01a89fe8a23))) (q (q (w 0x250a41fc48d107d 0x28660f98a159276 0x235646a8079139d 0xdd250fc0fd0881) (w 0x46404d4a23835a 0x17413f4119807e 0x28162b98a049453 0x2412269c56b09a5)) (q (w 0x15bc1a84a318ade 0x28e613287a09467 0x2272474c56911d1 0x3cc4bf489d895e) (w 0x233601d88cc92ff 0x80a4fdc55f13f5 0x3451b42038ae6 0x140e2818756946f))))) (q (q (q (q (w 0x16823abc003147d 0x248c4df45a18006 0x118623083d4937f 0xd524d3c56f134d) (w 0xffc05343558636 0xffe4b787f8814f 0x26ca3fcc4630865 0xc4c49449b38122)) (q (w 0x28fe2b78a00947b 0xf721ecc3d91365 0xf761b8836f014a 0xf224d9c943065d) (w 0x22543074a41912e 0x2400988e69487 0x29360fc832e948f 0xe601d803909dd))) (q (q (w 0x3d4527c2370669 0x294e017838094a3 0x143c42784dd140a 0xba4511484f899a) (w 0x288e26784de940b 0x183a52ac31910a9 0x295e36089230e1a 0x198a3f6c0630fd9)) (q (w 0x1fb252cc00b0006 0xe5c27047ed8a42 0x1fa63f4859094b7 0x183a108c2110655) (w 0x248c3574a5d9246 0x1e41188a2694bf 0x1e415c4a618006 0x298e05087668573)))) (q (q (q (w 0x7da4aac95509b5 0x18405c41f7849a 0x2996102882a849b 0x10c429784d903d5) (w 0x1da41b4828d067a 0x16bc25f85d30b96 0x20c23580dd019e 0x4bc235843107de)) (q (w 0x20e23583750142 0x23bc21883ef0f65 0x201a041c08308d6 0x1af435d85cb8b02) (w 0x10c2533c6c30ed3 0x201c3a44a698722 0x1a843a18751123a 0x7aa535c31314ce))) (q (q (w 0x29ac17584d904d2 0xd642e885910516 0xc4c21883d30bda 0xe4453542698196) (w 0x4bc4ab82690862 0x33c06583751346 0x62c0c7846b01ba 0x20e0418089010a)) (q (w 0x21621883ef0b2d 0x4c2134c1eb0ed9 0x11ac1ba88ef14c6 0xa340f542eb8106) (w 0xcf4135884d0b92 0x4ac0988047011a 0x20c1ba82e911de 0x4aa046c46b05d6)))))) (q (q (q (q (q (w 0x2344124131806e 0x20c17588f50262 0x20c23588f708d6 0x23629487b28107) (w 0x20c098c2c306e9 0xda404285d68107 0x175e23588d085d7 0x23bc21883ef125d)) (q (w 0x174a477c46b06ca 0x1ba247ac3690b5e 0x16044b685790ade 0x14cc1dd83b691ef) (w 0x182c2cf83950496 0x17b400b82690b8e 0x4bc09589d907a6 0x23d421880890316))) (q (q (w 0x14b429582a7054a 0x20c17188ef08d6 0x126a041c13106ea 0x4be1b288ad0f62) (w 0x159a098c5251215 0xd6421785df03ea 0x92e4e688950af2 0x1804246807b1181)) (q (w 0xa5c4e68895136a 0x1d34361868f1246 0x1dfc03a8840854f 0x341f3848d0136) (w 0xb5c29285df0236 0xb5e2b684a10afe 0xb5a1dbc6410f65 0x27341ad835902a2)))) (q (q (q (w 0xac44988925076e 0xc4c19d83630a5a 0x6c40d081a9033a 0xa8c2358083036a) (w 0x5443589ca85af 0x1ca21dbc29f1232 0x125407e80cb106e 0x7d40098355065e)) (q (w 0x1a941db81ef053a 0x14ac3a4856914aa 0x1bac41282bd0136 0x15b42e586470c8a) (w 0x22544e683590546 0xeee189835b02a2 0x3dc03784bb02fd 0xf9e455857900df))) (q (q (w 0xaf42ef86110136 0x5cc2b7882506aa 0x1ba432087411312 0x48444a81510776) (w 0xc4c1ac835b0546 0x235c2e586868777 0x6a40ce83bb085f 0x20c0da81b10342)) (q (w 0x3dc52743bb85ae 0x20dc39744bb8ad2 0xcbc07e84950196 0xa740fa83550026) (w 0x1aac25d86010eb2 0x14ac3a8856914aa 0x273444a8575057a 0x1bc43478747104a))))) (q (q (q (q (w 0xd641dd86510ca6 0x6c40d081a90626 0x7d616b82a30106 0x52c1c488a90495) (w 0x1bb421a85810ad2 0x126c4d1852b0246 0xa8c18985af0bfa 0xb5e235852d0876)) (q (w 0x22ac2bc806f07c1 0xd5404d85df053e 0x67416b81730ade 0x10ec4c483590546) (w 0xd6c0a888950242 0xd541db406f8626 0x191c375809b0ade 0x67444a815100de))) (q (q (w 0xd6c4c483590546 0x1be090843b0626 0x15bc1aa8427053d 0x6a403788d70cf2) (w 0xd6415181b50342 0x10ec189835b1312 0x22a41f6406f8242 0x12ec42783890eb2)) (q (w 0x1d4421a856914aa 0x10f429581230746 0x22542fe849b1346 0x194c378868f0b5e) (w 0xd6c1ac898900de 0x6840d483130242 0x14b421d82a3036a 0x4bc41282bd08d6)))) (q (q (q (w 0x7d421d8a2d0a5a 0x20c0da81b10342 0x172c308406f88d6 0x123403d817f01ee) (w 0x234535412f8236 0x248c09786451232 0x22544e68359052e 0x10bc189835b02a2)) (q (w 0x6d40d881a114ce 0x180a097c19d0352 0x4bc21d88ad145a 0x6c40d0833b06c6) (w 0x1bc2358083036a 0x1cc07b89e4825f 0x1cdc4e688950bb6 0x189c3228923052e))) (q (q (w 0xd64019861f0c2e 0x17dc41f41f58626 0x273a08dc6eb0236 0x172c30889e901ee) (w 0x46c0b9873700e6 0x5444918359052e 0xc4c4e6889506b6 0xf14058879285af)) (q (w 0xb5c48c80150462 0xa5c08d81730e6e 0x22540a88a671246 0xc4c1ac835b139a) (w 0x6740d481b5085e 0x4c41f385f08163 0x15bc51983550136 0xd6435e86af02e6)))))))) (q (q (q (q (q (q (q (w 0xc4c1ad8151112a 0x17dc46a863e8237 0x248c14b8a310dd6 0xd644e688950236) (w 0x28c433c411b8626 0x2c421d89890236 0x4bc0fa8825057a 0xd6c0d881a10242)) (q (w 0x6740d481b500de 0xd6415383130106 0x6740d481b500de 0x111a037c3130106) (w 0x184425088070986 0x20e39a80030086 0x16aa058c49712b1 0x12243da411b81ee))) (q (q (w 0x10f42e58730825f 0x1cf4200840308d6 0x1ccc0da84b483eb 0x1be037846b03ea) (w 0x1e8a126c8190499 0x1bdc47f81c103a2 0x14dc38186f508be 0x15ec2be856b0a76)) (q (w 0x19ec45684970b02 0x1bc36e86fd11a2 0x1eca153c46b0b96 0xcc216bc92f123e) (w 0x2a44a84355844a 0x11ac25b88fb0862 0xd8c1b283b7836a 0x18ac37c86dd0dfe)))) (q (q (q (w 0x2512153c2a700de 0x16042bd8579094a 0x26c07e89268777 0x15ec24b84a51346) (w 0x2741dd43e78ade 0xc440b9833b104a 0x1be431582a70ade 0x172c37e43ed80de)) (q (w 0x1bc0c5818f1346 0x2fc1268696884f 0xe9403a819d0dee 0x1bd437d83750cf6) (w 0x14dc3d5843d0e06 0x109437e84970a72 0x15ec2bc89870122 0x4842c083bb100e))) (q (q (w 0x15bc188817308d6 0x1bc21383ed0586 0x11ac17543ed854e 0xbac0c7895685d7) (w 0xbae0da88fb0586 0x1bc37c83ed0dfe 0x1cc2153c2a70676 0x268a1f6c401087a)) (q (w 0x45c4d9442791fa 0x99441d88111232 0x237c350442f8622 0x2fc046874911e2) (w 0xb6c21786a505d2 0x1a2432287330622 0xa9c382442f8d7a 0x125c213406f80de))))) (q (q (q (q (w 0x188c04686d6854f 0x1d7436244278d9e 0x126c04285fe886b 0x201c36981051346) (w 0xd943ae86cf0b02 0x10d4257846b00de 0xedc36a449580de 0xd943ae86cf0c46)) (q (w 0x1bc24a843506c6 0x109c28d8786876f 0x109e04e82db0586 0x9343498a3112cd) (w 0x19dc2468075082e 0x109c1ba87ab033a 0x3f40c583a50d9a 0x10f44d186d9118e))) (q (q (w 0x1b4c24b85390a6e 0x15ec2bc8091084a 0x16041dd8987100e 0x1bc31283b70ade) (w 0x100c1f6424d88d6 0x9363ae824c87db 0x1b3c1db833b05d5 0x1d74037824d0daa)) (q (w 0xbae3ae86da849b 0x291a037c24d00de 0x46c473424d8022 0x9361f2824c876f) (w 0x24ba20bc5311045 0x10d61b784278a5a 0x14b415881f505ad 0x6d42718a6705be)))) (q (q (q (w 0xdc41b781a10362 0x172c00a41f580de 0x46c3088371036a 0x225403781f51246) (w 0x2c437541f58626 0x2c62b688070af6 0x1dd405885810dd5 0x2c603781f50dd2)) (q (w 0x1a1c1b885cb11ad 0x1d92058c0b100de 0x131c26483f908ea 0x18fa0fac41b0aa2) (w 0xac6491811b0ac2 0x1bfa16bc06f0ee9 0x2c437e82d70b96 0x125603783708163))) (q (q (w 0x1abc33c83130561 0x23fc24084c48563 0x109c15886dc8937 0xdbc0d0885f0dca) (w 0x10ec0378a2d06e2 0x582058c0b108b2 0xeda03ac48d00ea 0x1ad444a824b052a)) (q (w 0xd3a0b0c3110ade 0x92e18888ed11b2 0x14dc0e8807513d1 0x12940b085790776) (w 0x261c18881730942 0x1d62b7857b0ade 0x1d20b0c3111335 0xc441aa40758b02)))))) (q (q (q (q (q (w 0x45c51982a082e7 0x3e4049888f001e 0x9c16a807d015a 0x1a840fa82b50576) (w 0x234345814d0466 0x16040b9867305c2 0x6c416d84270cea 0xdc41b7819d0342)) (q (w 0x1a1c30b86830942 0xc44037812100ea 0x1f620a86a480eb 0x23c415d8073134d) (w 0xb6c17086bd011a 0xdbc49088bf0342 0x1914399806f06e2 0x10ba056c6470d12))) (q (q (w 0xad448c8175052a 0x247447886a10576 0xb6c17086bd011a 0xdbc49088bf0342) (w 0x1a2403e80ad06e2 0x1d43a087330c8a 0xc442b7806f0242 0x244125407585ae)) (q (w 0x15bc0b0831107ce 0x2b62c081210876 0x22241f786f90f65 0x239a08bc43b145a) (w 0x45c08d8923112a 0x1f421382e10d7a 0x2b439986890c8e 0xdc41b781a10362)))) (q (q (q (w 0xb5c03a843b145a 0xc442b7806f08d6 0x146c2a340758162 0x6c4213876680fb) (w 0x1bc1b8836f0342 0x110409184e4815b 0x1d7436940b1874a 0x217c45286c4822f)) (q (w 0x172c037811708b2 0xb5c3ae86d4822f 0x1d408bc1170247 0x7d651886c682c3) (w 0x14c4455424b81fa 0x20dc4a9824309da 0x1b3c05685a90496 0x6c40d085050c46))) (q (q (w 0x1b4c250806f06e2 0xdc41b7897b0162 0x1b3436c846b0a0a 0x27ba056c75d00de) (w 0x2c62c0841f0942 0x186403980550171 0x1b1c4918737112a 0x109c35686250cee)) (q (w 0xdbc0ce81a105b6 0x1bc367862306e2 0x156056841f0eba 0x1b4c3e982470dad) (w 0x2b636689c3075a 0x2b420f876b1121 0x1543ae858100de 0x1d4091816100ea))))) (q (q (q (q (w 0x1d603083ca80ab 0x1252056c85f0e81 0x15602a81618352 0x1392123c1ff03d5) (w 0x2b4375424b81b2 0x234170836e815b 0xa8624a81a10362 0x6c41b7897b0119)) (q (w 0x1bc27f84950342 0x1ca40aa84108563 0x1d24158874b07aa 0x11ac16b87330c8a) (w 0x15a421d85550b96 0x172c091415580aa 0x16044b4415582aa 0x1d0c158874506ab))) (q (q (w 0xd5437743b782aa 0xedc42f86ed0562 0x45c2b483ed145a 0x554235805500de) (w 0xb5c03780ac822f 0x23da056c155022e 0x1d04056833b0a72 0x1904158874505ae)) (q (w 0x15a43a181550e62 0x45e0aa80550da6 0x154c2ac82a70af5 0x160402a8117015a) (w 0x1d3c2b486d8822f 0x45c4968122854f 0x792091c2d700aa 0xdbc17086a504ae)))) (q (q (q (w 0x6c43a5808d0a72 0x191424a82b10342 0x1bc09181170e66 0x55402a85530aaa) (w 0x1563ae82d7015a 0x10d2056c4830889 0x194403784950342 0x26da08bc0550e7a)) (q (w 0x1b0c18989230236 0x58434781170e0a 0x1bc150411b80aa 0x1be02a873d0ca2) (w 0x46e02a811b05d5 0x27ca091c46b0865 0x45c09186c30196 0x15a43a8806f0d56))) (q (q (w 0x15417580550236 0x14c113803080ab 0x6e00d843880a7 0x1be246848b07c9) (w 0x154c021844f0c85 0x3bc30041178aae 0x8544b9411b81ee 0x55610e82808247)) (q (w 0x14f20b0c9770885 0xc742f441a184ae 0x5860b086868363 0x7961b182df06dd) (w 0x85620289d10a65 0x13ba150c18512d5 0x142158c3a50a0a 0xd3216bc1d7141a))))))) (q (q (q (q (q (q (w 0xa2216fc1ed03e2 0xede11683558a3a 0x1ac41f3c52b0e01 0x95612a853e87db) (w 0x206a202c03f1391 0x1542208c56f0a2e 0x93c51b44158a3a 0x10d62b58876885f)) (q (w 0xa741ac44458a2e 0x11662b7834c853b 0x207a24ac3111015 0x13e415b44b59142) (w 0x273438e44bb852e 0x138e2ac88128987 0xd0a292c18513fd 0x85c319426784ce))) (q (q (w 0x30c1ad453d8ac2 0x14e428187148a7f 0x142450745558a62 0x37606e88b68acf) (w 0xea4024812d0bc5 0x924122818f119a 0x22b41a1885f0482 0x14f2096c1050882)) (q (w 0x42a1d4c72101ee 0x42e1a1833f0316 0x44621581110895 0x10ae28b89fb12f1) (w 0xfde01483f70741 0x1fa429ec52d0bd9 0x18bc38588748b57 0x34629580d08b8f)))) (q (q (q (w 0x1c3433f82b90c65 0x54c31942b99246 0x248c0bf817900f2 0x14ac21686b28b97) (w 0x20ac330442d8de6 0x172a216c20d085a 0x10f2243c923090e 0x121c379443d88ae)) (q (w 0x198425788150d66 0xd243b6448782de 0xc9410284868bd3 0x17de0668326890f) (w 0x13822fec1fd0649 0xe2441e46038f1e 0x1c4c235851b0c06 0x130a301c487085a))) (q (q (w 0xc840a9817b00f6 0x5ec0a88a268c83 0x19043198079046a 0x1aca320c6311246) (w 0x211c0ce864114ca 0x37c37986030e12 0x10b4389816f090e 0x180e3c686b2890f)) (q (w 0x248c11a88950c65 0xae41ce83fa8c83 0x18cc03c817d02ae 0x67425b840f112a) (w 0x190443d89230b96 0x10b438986f302de 0x118c30184870e22 0x1fe20bec4870e22))))) (q (q (q (q (w 0x79c3b642b98196 0x1c2c07780f70c66 0x2a413a41e78c5e 0xe760d98049096e) (w 0x2764137823f0ed9 0x4a43cd8960847f 0x4a623184b1096e 0x8fc15f82c104d1)) (q (w 0x23aa11fc46313b2 0x17442d385e50346 0x68c09442698b9a 0x9d446d8463096e) (w 0xe7411f826905da 0x142c4ec895509b2 0x23a44c8412988c6 0x8cc28d832f0bea))) (q (q (w 0x198409487130ad2 0x1b24151862f0e16 0x17ea094c70902fa 0x6f41e2423f8a36) (w 0x3cc02c823114c2 0x1b2410f8406837b 0x10342e1426982fa 0x2944ae81b904e2)) (q (w 0x103c25884b7030e 0xb6c38585550a96 0x9bc120876c814b 0x136449d86df014a) (w 0x9a431980bb12aa 0x1c5c0b1862f0e16 0x142c25781bd0242 0x1c24079823f0e26)))) (q (q (q (w 0x296231817d0d92 0x14cc050840d0c0d 0x924417893504e2 0x9a626c84308373) (w 0x18ca0dcc5030372 0x15bc49d840705be 0x14540dc8714857f 0x6f415f86df014a)) (q (w 0x3cc11f87130a16 0x118c25781290242 0x1c2438b817d0d92 0x4a62b483a8814b) (w 0x83a0dcc2a30e26 0x14a405241bd8a16 0x5f436481b9037a 0x1b241518128814b))) (q (q (w 0x1184389412982fa 0x502052c0a50252 0x1b7c3798311112a 0x3740f3843101fe) (w 0x18bc385866113b2 0x14b4231817d0d92 0x294359852b0e26 0x2ec07440dd8a1a)) (q (w 0x7c18985b70282 0x10cc21886f3010a 0x3cc09081630e16 0x14ac38984630d92) (w 0x5f406e80a50d66 0x10cc00f839481bb 0x118c2c684310bba 0x1acc295852d01ba)))))) (q (q (q (q (q (w 0x592052c70b014a 0xb0c03687b30312 0x28141ba8371041e 0x193429484bf0b4a) (w 0x1d3c151850b0e72 0x9bc0fc81f281bb 0xd8c16486d90dde 0x14a42f6836f10ca)) (q (w 0x1934046870305c2 0x67c337850b0e72 0x1d3c06e81a9035a 0x37629586c0811b) (w 0x27fa046c74f011a 0x9bc13a81850592 0x12d40bd40ff86de 0x53c471860e8253))) (q (q (w 0x183a0b2c5611186 0x53a0bec231043e 0x6261978331062a 0x6a607980550cdd) (w 0x6e619780f50c1d 0x28fa0dec92b03d1 0x79e18d824f1452 0x8fe4dd821b0c1d)) (q (w 0x1a3435482170119 0x27b4015823f0c1e 0xc4419883330f96 0x79c30742bf8e2a) (w 0xcb619680f501da 0x86c115893b0c1d 0x28fc185832d065e 0x19bc188808d0d52)))) (q (q (q (w 0x183a196c56900aa 0x24ec0be43a98456 0x3cc197852b0d82 0xafc153832d0d1a) (w 0x1c5402a866f0646 0xcb61888a1c857f 0x1b0429585890e9d 0xafc3a943c582fa)) (q (w 0xac16f860e857f 0x15d438188270362 0x15d40d883c4881b 0x10362068311066a) (w 0x20a409785710159 0x1f5c1bb81db0362 0x15d41a781191102 0xcbc07b8703015b))) (q (q (w 0x193c41d82530c1e 0x10342ab8a2b0622 0x15d415f81b11202 0x121e2c18578885b) (w 0x240413082d90ea6 0x10b621682bf0aea 0x6c40b180f9065d 0x15d4515842d000e)) (q (w 0x73c1ff80dc8963 0x96408c84b10d1a 0xc8c20682a7085a 0x15d415f834f1202) (w 0x15d40d883c50622 0xdec17c873a857f 0x3743a743ff86f2 0xac307440d844a))))) (q (q (q (w 0x209c47680c103de 0x26f416a85530fb6 0x306188870306b2 0x154c087823f03e5) (w 0xc444d687db0c76 0x8fe06087031052 0x5cc11580c30eb1 0x7ca0b9c82711da)) (q (w 0xd3c4c4810f0752 0x94c12781730aa6 0x20a41ac80c1047e 0x1c0c15f83110c9e) (w 0x162410b81b88183 0xafe2c18752847f 0x15842c442d586f6 0xa9c3a7868d0312))) (q (q (w 0xafc1bc41898646 0xb543278a0d05f2 0x9041c988c88753 0x119413787b9048a) (w 0x207c346850b01b2 0x193c1bc82db05f2 0x1bbc16a819d0e72 0x19bc10482bf0182)) (w 0x122c6a90752 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,212942310889210793618405638148),(4,128657491853445),(8,128657491853459),(9,128657491853475),(10,1008895386771816544),(13,3579064689059241861140),(18,73753035317191151377784965),(28,6980165639),(35,396339309344661509),(38,9740205143287027277828),(39,3578848511878611763204),(40,139653010686105),(41,59243748495756043683463301),(42,532505),(50,1144039656590483492),(51,900803498022609028),(55,1053966022695166087),(58,70125372288515545213771921),(62,1153052361860186313),(64,36724304899068945175001638352756875409),(65,5172571574543105002712366415233110),(66,26911375438),(70,8486529150700889645085),(77,95668115996806),(81,495453140528128047),(82,864777446627999785),(83,237708969987889299084955287558),(86,21011483652609831123416040705539372140336201793670),(88,1148541614467653792),(89,1153047410030968977),(95,990894183341555753),(96,126456119599206),(104,30528254876057658317840390),(107,3557007385),(110,126455380754533),(127,17281911249664149852270349782383558680),(132,968376734759198867),(133,10256777044789584658450),(136,9076770979995400216723),(139,1103503964563890262),(140,968374536876777616),(141,1144013822027341973),(142,963857191877664914),(143,117659959255191),(145,14647169687227289714694),(146,31433584114150981452881941),(148,544751954856225219438200324230),(150,26599578089280079797624838),(151,122606016749714),(152,131403183644839),(155,53198971810228306418278551),(160,69218087537911223741988928),(165,8449428540408032542774),(166,127008962420909),(167,8486317514509389709340),(170,8560320671284265795747),(174,8080516166485946712196),(176,569517102982024551823086682134),(178,73752961314012936897609756),(183,14831583285),(185,4949370988180735068110263936049286),(190,8486317520557777764454),(192,109961968525449),(196,1035927426943451164),(203,9076667381809801404573),(208,1148544911861538985),(211,3246811620502199762961),(212,8486317511760610639937),(216,135254360121491),(220,69519913087875270002753638),(222,240183944073202241597528514566),(239,1008911880453062808),(241,1031427131153162388),(242,35737819275309),(243,77075773301490041740353689),(244,193138293460732044070820683782),(249,842273747780272281),(250,1148518522374242356),(251,68310876637340193592213667),(257,69822587350213336656715910),(263,57181382975493),(264,29140078198789),(266,499924849418960902),(267,15369412771),(284,579421832369809290518511001762),(287,8486533697737132752998),(290,569510755420549347813404450861),(291,454886654860378147),(293,5838708761),(294,9076897091231669649586),(298,77078097838972648086167721),(301,7969961814379738636420),(302,1031423831544315944),(303,819750800968704162),(304,1035923583082487970),(305,1035927981531652258),(307,247724920292024342),(308,6778716197),(327,6494042138999314997388),(333,129205167079599),(334,129205167079587),(336,396351403905458184),(339,1103508359388889140),(344,56630687899686),(348,1220705),(361,1076457628526428294),(362,126456790515814),(363,9371729704300569567366),(367,135252212490403),(373,17047126041),(406,1107986125795041427),(407,12148048020),(412,1040457422434017446),(420,434195),(421,140204242903215),(424,1107988324952621206),(425,12550840474),(426,1031421083033829512),(441,434205),(448,887298196832829572),(449,109412279795844),(450,8523427186985137225864),(451,1022406185653944452),(460,240183944479044122018624937990),(462,31435650374669967808471057),(463,112163609419908),(464,125358017388676),(467,179226167279687),(468,126456790458470),(470,14362935495),(471,15436677319),(472,15436792007),(474,1026930677746540588),(475,1031423832282701960),(476,986391133268525188),(477,1148553160010367110),(479,3837319124235667931153),(481,9445804950007443939525),(482,1035927431171686502),(486,70126110225834137408020616),(489,27179728972),(490,6778716233),(491,923326993851793540),(492,4219248809499504341184646279733381),(494,1947346554134476421414485649195014),(495,986377388634980484),(496,1058434982672908420),(498,128657491853447),(499,15302344749),(502,15302344876),(504,114912388489348),(507,15302434957),(510,779216204627804294),(511,140752589430918),(514,118757524668551),(515,99516809453721),(516,29319329160039565676093446),(517,1098978926540390548),(518,8486529194138579279974),(520,1148544913740587177),(521,6778708045),(522,1153047412648313001),(523,140204242231391),(526,1153052360249286801),(531,2877984836415524159494),(532,3252489),(533,127005875372201),(535,6752287546632903573640),(538,1148545463832297638),(542,6308945990),(546,1148544913740472486),(547,999917878962077846),(550,1613911),(556,140200014921894),(559,463918595274367001),(560,6778789961),(567,3578997135614385790996),(579,140204243271873),(584,792728652910952501),(585,121510666272797),(586,9003042532902391062676),(589,77379554490089514397335704),(590,192420910907422),(597,1008928926708973726),(598,1144037465621479582),(602,58337570657900681810362502),(604,129205167120557),(605,71031513187840164512235654),(606,9408708775135029731462),(607,27381055564),(608,8560194570494699421849),(609,7527113853071961333907),(617,1148547113099509926),(624,127558718357668),(625,134702725193901),(626,5838675988),(627,8560284664479895593158),(632,71939646596774211337511113),(633,123616244075262640916799494),(634,1071984270166769830),(635,8449514104402369257605),(636,58337570675921678262050950),(640,56631627423780),(641,495452590638030889),(648,968374537145335961),(652,61027056541743),(658,237708063920772435063622270985),(663,54980816502828),(665,24562753582),(670,26575749165),(671,102816283795603),(688,134152566579347),(691,3800358068347996520473),(696,7416374836886141911174),(709,7268809893694743478416),(710,26105987148),(711,1769933346462285828),(712,1787947744971767812),(713,56631157776457),(714,14610172612439680614406),(715,26911293516),(716,1044961020786090153),(717,15089787958356128956422),(719,3252549),(720,1031419433027993733),(721,18052923468),(722,3350797),(724,14462598659850004201478),(725,2877930791019160322052),(726,842272647933173923),(727,26374422604),(728,1148552610657673382),(729,3252551),(730,3252501),(733,60480052191273),(734,3350807),(735,15101075616),(738,16577421466),(739,105557411668013),(747,237593),(749,89070240825351),(751,131403183644834),(752,1463688571801092100),(756,2878034378209710096388),(757,900808995714924616),(758,26575749196),(759,8052374120802385627220989945462790),(760,774708206148550700),(761,27381055533),(763,3556974611),(764,756693807639068712),(766,3557105699),(768,139648849559684),(770,8449410519962276364451),(772,1026909785281298532),(774,729668911339962396),(775,1035916984536039526),(776,963859390498111574),(780,810737003167514676),(790,69217681669002059599462444),(793,864780198695960640),(794,126456052408487),(797,824256599485014168),(799,819744202422255670),(817,729666712316706840),(819,463919145969852438),(834,7969898756287098986644),(845,62870636635070970534658181),(847,11274723373),(848,1031423832416952468),(858,12550856874),(860,118210050842777),(869,14698373267),(872,129208119943341),(880,7416383839136856023180),(883,61963942288379895728021637),(899,986391134744920196),(902,8043699253277296402579),(908,109961364119641),(909,118209782366361),(910,981896881503576211),(911,842273747243442339),(912,125906229297196),(913,7969745628951496261687),(914,99517413400709),(925,1013416030708703366),(927,106114751643782),(938,117657945514073),(939,6420228132309881241733),(940,52594619603403980974112900),(941,8523220013704958509190),(942,434201),(943,140750441807905),(944,97318390186118),(945,1044961020786155693),(948,1148512469422620716),(950,2878034367763275890692),(951,9076798003793328914582),(952,1026915284316102803),(953,53330676531229),(955,8633913992795462672524),(956,6778429481),(957,1044928033423827089),(958,1044961022799421613),(960,56629010030633),(961,135252212621462),(962,140750441783456),(963,1148545463429234833),(964,6778429485),(965,5906014227),(966,3557138473),(967,1351733),(968,18278994567683015902077845963326750726),(970,1049448671051579432),(971,131402847551591),(972,869292046472691846),(973,712724),(974,1220695),(975,1098977826827436119),(976,126457260343401),(977,102266259619984),(978,9003056068993060610217),(979,8191327264457341984921),(980,1153049059566846097),(982,140750441750688),(983,436900846807556125),(985,2878034374361151045638),(987,1049449226176331828),(989,8302007716801951219848),(990,102265454215300),(991,7379512873936181411912),(992,56631627382820),(993,7121222428107295981704),(994,69218419556783805007446152),(995,97318120980524),(996,7121258459103539544200),(997,134152566546579),(998,5839028244),(999,1220661),(1000,1044928033423917201),(1001,140203236565190),(1002,134152566677667),(1003,869292046204256390),(1004,100616656674966),(1005,12282282134),(1006,100617059377302),(1007,436889298781052953),(1008,1153061705292898438),(1009,1107986124989816982),(1010,351322555933859877),(1011,17114341536),(1012,14646953510045854253060),(1013,140200014921878),(1014,905323042515001497),(1015,1099005867931246788),(1016,8560320675132556468360),(1017,102816283992227),(1018,125905692598408),(1019,6899870508621260685452),(1020,794644),(1021,1044931881915932808),(1022,842273747377660054),(1023,102816283893919),(1024,8301940138067320078360),(1025,23576414949478771034554374),(1026,140754602934487),(1027,140754602959063),(1028,869289846576250933),(1030,1099005867796496547),(1031,247721072001318947),(1035,139653010940059),(1036,97318121750662),(1038,1099007517265797316),(1039,869290396399935622),(1040,995408229403304106),(1041,140204243271775),(1042,23576378015458226969116678),(1043,134152969429156),(1044,12550856858),(1045,3557064729),(1046,255039224839743179931013947417),(1047,3800484172986323378212),(1048,450567),(1049,9003056068993060511877),(1050,73753035317191153861034117),(1052,923334692245373085),(1053,135252212523171),(1054,48383075459097),(1057,193141618117375920745446875142),(1058,48383075459091),(1059,328785314934104084),(1060,55531176271892),(1061,7969961829224420925593),(1062,193135270555792614949463916548),(1064,436897545655156753),(1065,7932924208295128989830),(1066,125906229543081),(1067,53330676416541),(1068,1098977825887821971),(1069,35737148137504),(1070,468430991934431270),(1072,752176461297090601),(1073,1026943871617933408),(1075,29139205824520),(1076,131398619684902),(1078,1144013822027309205),(1079,671084725137514504),(1080,15034024025),(1081,3837386668332997222408),(1082,42884510621702),(1084,7969961814378463568008),(1085,1220696),(1086,9076622340864584392851),(1087,48362678154879239658856518),(1089,14362542169),(1090,1107986125593895081),(1091,12953395360),(1092,712772),(1093,1148545463832027312),(1094,129205167079597),(1097,8560081978854747472005),(1098,12550643859),(1099,905319193217540233),(1100,15034138713),(1101,3837386668332527419400),(1102,10201342041),(1103,125906229297285),(1105,7969885235041178214486),(1106,5906014233),(1107,140200685994144),(1108,135805055565988),(1110,51682885427225),(1111,17114341552),(1112,8781695141208057897161),(1113,102816619552941),(1114,3837170490052855488520),(1116,193135270371347692210505252868),(1117,9445881518890039042073),(1118,815240603533221912),(1119,35738289020969),(1121,134152566710435),(1122,1053962173263904832),(1123,1053962173263806516),(1124,14623090117770467913338498048474644484),(1125,463926291654434857),(1127,57181383237668),(1128,5905817625),(1129,6509797401),(1133,364834455871356944),(1134,1490951),(1136,1053962173263708200),(1138,5906210836),(1140,127558718234787),(1142,134152700993684),(1145,6899798442230055862412),(1148,1144040211581444242),(1152,135252212621478),(1153,140200014946470),(1154,135252481073302),(1155,7969930299079226622021),(1156,118477608307068424572575750),(1157,128654404575399),(1158,1099004216314462371),(1159,12027745567050494967846),(1160,23576341126470930062770180),(1161,3837170491702391414819),(1162,6510280783),(1163,31435318297265438485454873),(1164,8264956585624875040796),(1165,819750800968704165),(1169,12550774947),(1172,125906229543085),(1173,53330676473887),(1175,23576857680345389592723462),(1177,74355690216328583438475300),(1178,499956736397221924),(1179,495453140528324681),(1180,12282150951),(1181,100617461899411),(1182,240189082819596846065216782342),(1183,10256632915856673923093),(1184,436900846807261209),(1185,815242252061605928),(1186,1148549307223376006),(1187,29319956398883714411659270),(1188,689133216292995105),(1189,53330676359185),(1190,569519521424157798756376035400),(1191,29319329160039565676118022),(1194,2109620686244567064757832373026820),(1195,53332622442521),(1197,12148170884),(1198,193135270371347694958948777988),(1199,215510722273310),(1201,193138293497625538815980601350),(1202,1153052361994117289),(1204,17181958375),(1207,1499271),(1208,1044941227764793508),(1210,3557007379),(1212,127005875388585),(1214,119687235206549993062400006),(1215,729669461565677620),(1216,827465),(1217,436900846740447261),(1218,972865490711134341),(1220,117658147291287),(1221,7416415369282788245638),(1222,8560194570494699405465),(1223,8449545644995675234437),(1225,1144013822497169554),(1226,8560320671284265549957),(1227,1031434827398979717),(1228,1044931881915957381),(1230,436897547735801885),(1231,463926292795432998),(1232,436897547266039825),(1233,6308945942),(1234,1107988324952694953),(1236,8191322751510859112615),(1237,1053962173263970376),(1239,1040457421293019305),(1240,135805257162916),(1242,139653681987788),(1244,7969754636150751002769),(1246,1108011964721193128),(1247,76774906955189633609343124),(1248,1148518522240229545),(1250,56628540153878),(1251,14646953507848106164230),(1254,120409074057373),(1257,792728653515694213),(1258,106115086336028),(1259,9003042531802678059156),(1260,5905784851),(1261,134152969429140),(1262,8486529193584326156325),(1263,125357748199465),(1264,30239120105491),(1265,1031430429688012966),(1267,30239120072723),(1268,1053962173935091798),(1269,12550840490),(1270,1098978926540333209),(1272,140203706269889),(1273,99517413531796),(1274,463904850170945558),(1275,1148549311920652388),(1276,824251651145777296),(1278,127005875314838),(1280,9076622340864785719440),(1281,70730204146695338711990296),(1282,35736879603729),(1283,1053967671761666148),(1284,783714856385847430),(1285,1053962173263577112),(1286,869290396399902854),(1288,1148518522240098457),(1289,57177826205703),(1290,6752323573230227259432),(1291,125356406440036),(1292,6899906541815251435560),(1293,628928249938393868667625742344),(1294,1107986125593714835),(1295,83019034189894),(1296,7895936133009253769302),(1297,1099007517265797284),(1298,450402848590045228),(1299,779212906092920966),(1301,118209782390937),(1303,824257148972318852),(1304,140200283398294),(1306,8449617691592382103648),(1308,126457259827241),(1309,6235706646178032681105),(1310,125906632220845),(1311,9408663734191557648528),(1312,534852968530387177594783252633),(1313,8486344536107691049062),(1314,8264956589474239889504),(1316,6752301060730723270792),(1317,824254950418858128),(1318,12147916837),(1320,9003042531802677977221),(1321,887299847174111366),(1323,569518312055557765267955957804),(1324,89070643503128),(1325,1044961021390299300),(1326,8486344542154266804326),(1327,842273196815597612),(1328,815246650914349189),(1332,6778716237)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2481023,get4 s2481023 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2481023 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22e40f582a51225 0xe4c0d3812b1192 0x824235850b09b6 0x74c15e868d01b2) (w 0x19bc122874b0e76 0x1bbc39c864f0752 0x1aa416a819d0182 0x5960b2868c8257)) (q (w 0x207c0f5c4e30e05 0x193c2eb868d02ca 0x59609586c105aa 0x1f2c461817d0371) (w 0x5943378a0d03d6 0xb54327812b0d82 0xad431a87c88257 0x37411289f3027a))) (q (q (w 0x3043278a0d05ea 0x77206ec12b05aa 0x264049813d8b0e 0x59444a870282cb) (w 0xb54115821b0c1e 0x53a0b2c0dd0256 0x4f40b18171051e 0x594197852b0d82)) (q (w 0x37416a80930132 0xe4c027413d86f2 0x1d2c06c84650872 0x4f440f873b0d1a) (w 0x99416a819d0c9e 0xc2406e866f0256 0xc4c42a40dd8256 0x161c32783fe8257)))) (q (q (q (w 0x4f4469874a827b 0x8fa09ec0dd0312 0xa9c09e866f0f96 0x37619180dd0e9e) (w 0x1c5209ec0230171 0x6220a7c0dd10ae 0x253a0a7c14f0a56 0x1d3c23184310722)) (q (w 0x19340a786c1147a 0x30437787030e72 0x1eca0a7c0dd0e2a 0x1fb4354894b05c2) (w 0x11841c8872d1256 0x154231866f0862 0x1ce43268a3d0e9e 0x1c5406086ef0e06))) (q (q (w 0x109a0b2c14f01ba 0x53c0b286c11256 0x30437787390c9a 0x1d120a7c0dd0e2a) (w 0x1d4c2c08457100e 0x10320a7c14f0e96 0x10cc065832f045a 0x7944214165829e)) (q (w 0x1ce4326852d02e3 0x78c36080c10dde 0x594354808d0e06 0x10ca046c0dd0e2a) (w 0x23604680cb029e 0x23434688950789 0x1c540d4832f0e06 0x236046868d01ba))))) (q (q (q (q (w 0x1e403d83b914ad 0x14ba060c6c10c9e 0xfbc26c85e90402 0x10cc2188325003a) (w 0x23436c87390c9a 0x36c10840dd88c6 0xa440b582b6829f 0x290a0b2c81f096a)) (q (w 0x93c0aa417d80f2 0x62602b899482ab 0x229c2b7834b1419 0x3c452e41a98612) (w 0x5a425a41b981d6 0x7ae23c887882d3 0xc9a100c1230bd9 0x4e43ee40e781ce))) (q (q (w 0x248c0be4139941a 0x8264918a4282fb 0x1b62108c8610fb5 0x8fe337808d0eba) (w 0x91604683730db1 0xc7c147c12f06b5 0xc8409742a5801e 0xa942ef835906ba)) (q (w 0x1a32097c5790af6 0x3441924245848a 0x3fe07f837481a3 0x1d14152c44d078d) (w 0x11ec20f80b10762 0x1ce407f84fd1472 0x9140e681630242 0xb8c06e874b047e)))) (q (q (q (w 0x2c604686d9040a 0x6e447985a10411 0x8fc05886c10182 0xc9436c40b1848a) (w 0x1aa4058808d13ba 0xbfc4e982088163 0x2c4122852b0d82 0x8a44798a268413)) (q (w 0x193c36080c10372 0x25142a440c1847e 0xa9e2c088190f0e 0x4341b0822f0eb1) (w 0xeec0cd855f1362 0x26404884a502a2 0x147406082a3054e 0x193c05882090e9e))) (q (q (w 0x1d2c11f8245039a 0x2c6381875301ba 0x7640dc817d02fd 0x1d2c11f80b10e2a) (w 0xd242d540c181ba 0x1b04060870281bb 0x5bc1b9868d01ba 0x39c05887390c9a)) (q (w 0x18a2046c08d0db2 0x128432940b192de 0x190c32380c1888e 0x10c01f845708c6) (w 0x228c259410d88a2 0x434021803f0f36 0x51c202819d0196 0xc00a803d007e)))))) (q (q (q (q (q (w 0x15ea0bec00d0016 0x160c300419b8b06 0x18c400680030016 0x154c19941b980aa) (w 0x18940dc88bb0abe 0x2c430084e501be 0x296400680030016 0x192a0dcc00d02fa)) (q (w 0x12140bc42098a1e 0xcca11fc817095a 0x15b422585650aae 0x18340ce8095047e) (w 0x111c24b84b30356 0x29640868043007e 0x2c006801502fa 0x2294312423f8006))) (q (q (w 0x29640dc8643047e 0x5f6086800d02fa 0x5f60be810d10f5 0x6e62bd85430afd) (w 0x8fe0be843b08fd 0xcc16481b51005 0x29640d1863d0366 0x34001800b002a)) (q (w 0x91605883410686 0xa9e32583390c9d 0xf41848521050d 0xce432542bf8082) (w 0x92445c864f041e 0x2c4020863d04e2 0x142c28382a685ab 0x179c48742a78082)))) (q (q (q (w 0x92413982c30b36 0x2c431e80330f02 0x2134161827285f3 0x83c0ff895d1222) (w 0xbe432783390c96 0xafc30e82a705aa 0x190c020863d0766 0x18c40d181b3047e)) (q (w 0xc0058015036a 0x91409380b10202 0x5f4241800d14b2 0x49e025889a8203) (w 0x125c300856d089d 0xc01f800b0966 0x5f60868043001a 0x125c300855d0335))) (q (q (w 0xc005895702fa 0x190c02a8631001a 0x5452c8101047e 0x40600680030016) (w 0x5e403d815707c9 0xf43e1417d82fe 0x284026419b8082 0x1644120826f04e2)) (q (w 0x68e05880330852 0x28613780a104e1 0x3401f897f027d 0xc9211fc1cb007a) (w 0x18f40198327037a 0x3400580030c66 0x2142db41bd8162 0x48431e80bd01d2))))) (q (q (q (q (w 0x43421840858866 0x21400f8432848b 0x4040de8341048a 0xc0058015021a) (w 0x2142042c0b1001a 0xfbc4a787b306da 0x2141b18365048a 0x2c431e80330c66)) (q (w 0xc0058015021a 0x271c30e4085801a 0x7e42f885ed0336 0x10c419280dd07de) (w 0x1e2c31e803301ce 0x4043068085047e 0x434006800b0006 0x68c2958942810b))) (q (q (w 0xf2c06985ed09fa 0xe4c08b86390f36 0x103c1f48497071a 0x15a425b84b30c96) (w 0xcbc199819d03f2 0xf431e803f027e 0xe2404281210086 0x540868101048a)) (q (w 0x21ec00680030016 0x39e001895b021a 0x21407383730c49 0xfc3ce813e810b) (w 0x185404281d9007a 0x14d427a40e78496 0xf420f83ca8203 0x404327419b8086)))) (q (q (q (w 0x1040cd863908be 0x193a080c0b10086 0x2c422f838d0412 0x2c4019812c8337) (w 0x4b4290861c825b 0xe24080819b0c72 0x8fc52c806f1112 0x34001800b0c1a)) (q (w 0x434042832301ce 0x10ec24d80848203 0x3452c88ad092e 0x4040e985870162) (w 0x39c3068323047e 0x214001800b001a 0x10c420f890681cf 0x1854021803d08f6))) (q (q (w 0x5c430e410180aa 0xe2c325852f10aa 0xc4ad8431071a 0x40431c863d0066) (w 0x40608680850162 0x183445e81cd027d 0x21401e803f0202 0x39c31980550c2a)) (q (w 0x39e006800b0006 0xf401f84770f75 0x58c07c83328203 0x404001895b0016) (w 0x3e604280e70c86 0x256c07c828f022d 0xfc00581630f46 0x25c04a808f0006))))))) (q (q (q (q (q (q (w 0x74c2df408f81ce 0xc005800d0c1a 0x23e318808f010a 0x15430a84770181) (w 0xfc0738643011e 0x1ef2047c0850086 0x25600680030016 0x3063ae813f0c29)) (q (w 0x1832073c18306e1 0x74c06040f986e6 0xc9c06580e50c1a 0x34001803f0016) (w 0x23c3128085007a 0x2c07c40c18c62 0x23c312800d0006 0x110419e885c8203))) (q (q (w 0x18e41d281178a0a 0x2141b8875d1002 0x32c08081630182 0x23c312810d064e) (w 0x29c1e0412d8162 0x61c0f483630a4a 0x18e42c983a50a0a 0x18f4019875d1002)) (q (w 0x58c0608085095e 0xc9c06583250202 0x2c40478625021a 0x104269808d025a) (w 0x11dc30a40a78086 0x190c25084470eba 0x214021803f014e 0x10e329808f0c4a)))) (q (q (q (w 0x9fc08282670c39 0xdd452c82db0106 0xf401f819d039a 0xc940fc80970082) (w 0x30404281010c02 0x2c058808f0c4a 0x372001c00d0006 0x5f4310863d0066)) (q (w 0xc94065801d0006 0x404021806f064e 0x2140478625012a 0x2e287808c8007) (w 0xec2006c4e9075d 0x1334046403389d2 0xfe29c808c807b 0x98a020c4fb0119))) (q (q (w 0x13a4130404389d2 0x20e274863480df 0x232042c5150119 0x13a4291408f8ae6) (w 0x25e289808c812b 0x232053c5170119 0x95c04640b18ad6 0x37626a808c8183)) (q (w 0x232080c3ab0119 0x16c4046410d84a2 0x5c627487a0825b 0x2320bec88b0119) (w 0x25a4046419b8fa6 0x6f6458808c8347 0x2320a6c14d0119 0x27f404642098da2))))) (q (q (q (q (w 0x9163f7808c847f 0x232128c75b0119 0x80c046425792ca 0x9861c2808c8407) (w 0x2532131c4e91379 0x26bc046426789d2 0xafe4bc808c854f 0x582161c4f10119)) (q (w 0x684046416189d2 0xb5621a808c8343 0x23217cc4450119 0x10ac04643398822) (w 0x23612a808c867b 0x1d2056c4e90159 0x198a03ac5210846 0x275436f425580aa))) (q (q (w 0xdb652f86dc86c3 0xa441ab83d90135 0x5b43cc86e70576 0xc1f9807902a2) (w 0x83c4ec876c86af 0x26e001809a870b 0xb4a1c5c0030e7d 0xc3b042d38006)) (q (w 0xeae00184bc8753 0x13e21d7c00307ad 0xc1f043b18006 0xeee00183de8773) (w 0xe021c3c003070d 0xc3cc43818006 0xf1600187068783 0x20620aec00302b9)))) (q (q (q (w 0xc40f43d78006 0xf7e001885287b3 0xff21f0c0030fad 0xc3f043e58006) (w 0x946001825087d3 0x80a1fec0031419 0xc51342038006 0x1016001898a87ff)) (q (w 0x294a206c0030ae1 0xc50444118006 0x10ae00184b4884f 0xb5a216c0030975) (w 0xc09442d78006 0x2b600180ac8253 0x5920b9c00302e5 0xc0d441658006))) (q (q (w 0x5a600181688353 0x7da001c0030271 0x26a09cc31f0532 0xdec1688193016a) (w 0x39e07381e88327 0x1d5c0f4c1130135 0x10d608987da83ef 0xff40a3444587c2)) (q (w 0x112e02e8146888f 0x15da226c3171489 0xc44528444f807e 0x446080811088cb) (w 0x70e1bc81c30715 0xf0415681510251 0xf416a447f8762 0x13441c342d58016)))))) (q (q (q (q (q (w 0x1ccc32288748907 0xb34299449b8d7a 0x12c602a8710895b 0xeaa25ac52b0e91) (w 0x18c1d643ab87b2 0x12d20d0c1a104a2 0x276c37f42518ad2 0x1af429587490ad2)) (q (w 0x246a25dc49b0daa 0xf40be84df05a2 0x26e216ac00b05aa 0x147c41a41d583aa) (w 0x133629586bc897b 0x28d42b488270dfd 0x12ec07684cd0e92 0xbe225dc49b0daa))) (q (q (w 0xcca06ec0dd021a 0x126c36a832f089a 0x1af416a84b485f3 0x1b5447682f90e9a) (w 0xeac09742d58936 0x1652097c5830696 0xd2e2f782730092 0x1d342b6812f0dfd)) (q (w 0x14c44f8874c825f 0x1d04456849709da 0xb542838249025e 0xbe435288ed0dd6) (w 0x12ec335849b0daa 0x126c36a86bd04a2 0xe24111890c84a3 0x19ac12587cd1232)))) (q (q (q (w 0x15a412880cb0976 0x1d02128c49b0daa 0x14ac3a48251025e 0x12ec33584b10d7a) (w 0x94618e887c825f 0x28c216ac5211319 0x1e43fb42f9821e 0x248c44a80150eae)) (q (w 0x15c00a43ab825e 0xd0c11e889504fe 0x1a2449183ab01fa 0x4bc399864501a2) (w 0x15433586ff04ca 0x267c3a040d18f1e 0x116438d82bf047a 0x1ca406886eb0632))) (q (q (w 0xbfc37f878f05aa 0x1543358051025e 0x39c1a040d186d6 0x1d22073c325064e) (w 0xbfc14040d181a2 0x4bc06882290a3a 0x15c49180148757 0x19ac37f87f5025e)) (q (w 0x113609780d100aa 0xbfc01f83f10a95 0xfc628e822909c2 0xfc417c80830569) (w 0xbfc37f844d000a 0xdac02a866b00a2 0xeac09780d10452 0x15433582ff05aa))))) (q (q (q (q (w 0x14609780d10452 0x1ca443883d50e91 0x14436a87ed147a 0x1bfc02a866b025e) (w 0x3460b2812e80a3 0x1c442c182fb06f1 0x1463a6812f00a2 0xff412981370fb9)) (q (w 0xbf4177809a826f 0x152412188688757 0x5f421c83ef070a 0x1ccc322874910c6) (w 0x4bc18180510d4a 0x154388874d0b06 0x1d8c3d4858a870b 0x4bc18183850466))) (q (q (w 0x1c44235874d0b06 0x1d7c0b3438580aa 0x8cc15d806902cf 0x1d342c1812f0606) (w 0xfc606c80550e22 0x160c097830302cd 0x168c03641678e9a 0xe441c98167034e)) (q (w 0x4bc151873309b6 0x15438880510d4a 0x58c1c284fd08d6 0x1b61f8874901b2) (w 0xc0c0b380690575 0x36409780550e22 0x2892034c06d03f2 0x1ca44388431071a)))) (q (q (q (w 0x1b609782a30e66 0x1baa0b3c303115d 0x90c120812d11da 0x28140268271047a) (w 0x13642ce81670e22 0x14bc2d7876d10c6 0x34c37f83ef03c6 0x10cc21880cb01c6)) (q (w 0x4bc15187330c8a 0x1b41d980510d4a 0xa3c161412d80d2 0x15b4042803f0222) (w 0x85428387908223 0x1bac3c0836506c6 0x1c4450281111456 0x115c37f831302ce))) (q (q (w 0x191409684511132 0x144352812f0e66 0x19ac03683b302c6 0x1d341b986d500d2) (w 0x8c40a9801480a3 0x248c03d883902ee 0x130c00a4069825e 0x1b6097892300f2)) (q (w 0x5dc0bf8157091d 0xc4c48c806900da 0x248c06888090daa 0x14438883030d12) (w 0x1bfc3358055025e 0x1b62b7826280d3 0x5403c88f307fd 0x32c0fc8923112a)))))))) (q (q (q (q (q (q (q (w 0x4bc19383250dfe 0x1a603480510d12 0xd4c00a815114c1 0x1bfc0978923112a) (w 0x14434480690daa 0x14615583b0802b 0x251a034c2010a5d 0x34625b84b30152)) (q (w 0x245a088c4631229 0xc24260412d88e6 0x4b6286812c825f 0x520b3c1d30029) (w 0x161c00a41d38b0a 0x7460e880148403 0x520e6c1cd0029 0x123400a428f8b02))) (q (q (w 0xb0e20d80148557 0x521c2c4a10029 0x129400a43b1893e 0xffe251801487e3) (w 0x5220dc41f0029 0x109400a441f8842 0x109623d80148843 0x52226c4750029)) (q (w 0x76400a447388ee 0x11d6245801483b3 0x520e3c1c70029 0x70400a41c5838a) (w 0x76e0ed80148383 0x520ebc1d70029 0x131400a44778996 0x122e263801488f7)))) (q (q (q (w 0x12aa00ac4c90029 0x12bc0ef448d895e 0x123e257848e83bf 0x7720f0c4af03c1) (w 0x12bc23e41dd895e 0x126e28e859888fb 0x1f216bc09305ad 0x1484097407d8832)) (q (w 0x49e2848126825f 0x11da24fc36b1011 0x1542250c42503b2 0xe1439e44a38836) (w 0x444147873c894b 0x12be11688588957 0x1e92258c43d0e61 0x25e2b4803d012e))) (q (q (w 0x406080844d078d 0x1cf2226c41b0791 0x12c425284ab100a 0x44608884010806) (w 0x100632c80550d65 0x3bc33189230cbd 0x1004079805501ee 0x107c1e4440381e6)) (q (w 0x70e0e1837a883f 0x1ba11cc0130471 0x44441244a583da 0x12c6088884c8957) (w 0x17b225ac1110b29 0x4442d444bb8222 0x130e088859a8983 0x16ba25fc111097d))))) (q (q (q (q (w 0x4442cb44c58222 0x1326088858c898f 0x14ba1e9c11107a5 0x4443d944cb8222) (w 0x134e088882c899b 0x258a26ac1111005 0x4444a744e58222 0x13c608884f289d3)) (q (w 0x1f921ccc1110731 0x44420444f38222 0x13d6088892e8813 0x24221eec11107b9) (w 0x4443b644f98222 0x142608885f289f7 0x236a287c11112a9 0x44429245138222))) (q (q (w 0x145e088853c8a2b 0x21d207fc11101fd 0x4441a545238222 0x39e08880e68697) (w 0x12ea034c11100d1 0x2c422741118b3e 0x14960b3837a889f 0x15ea030c0610505)) (q (w 0x128a297c56d070a 0x7641bf44a38a42 0xb7417284b08a67 0x49c2b388b5040e) (w 0xf3a29ac2490096 0x76c04d43cf8836 0xea42a641db838e 0x14f608787ea8a73)))) (q (q (q (w 0x28422a1c19d06e9 0xffc00a45558622 0xf0c122456b838e 0x91601f819b0016) (w 0x9c21e1c3b1089d 0x854276444f9272 0x7941398365013e 0x141c1248375117e)) (q (w 0x74404d457185c6 0x160628289368ae7 0x98611f810f04c1 0xfbc192852300d1) (w 0x18022c2c3490862 0x1612075c0f101d6 0x42430045878ca2 0x162632885228213))) (q (q (w 0x161a257c569095d 0xbdc021458b88c6 0x15c0c48465050a 0x16361168569000e) (w 0x15a42c6880d0c01 0x147404b84af045a 0x25c1ea8750812f 0x1fb4361459588ce)) (q (w 0x106c1e845978a56 0x165c3a843d18a42 0x25e2ca872f012e 0xefc0c682cb0429) (w 0x164c220899f09d6 0xcba0c6c3a5071a 0x15843ea89930236 0x27cc29586c2877f)))))) (q (q (q (q (q (w 0x19c22cac4390196 0x4322cbc09711a2 0x14844b8811b0106 0x1f1c11282b513e6) (w 0x1a3c38b852b0d86 0xe3439780550b2e 0x43604b86710b2a 0x15a411688270e09)) (q (w 0x19c4235810d0ea2 0x8b4511410d812e 0x15d444283de8b2b 0x31c4c980ac87bf) (w 0x154c2ab89051312 0x1ad431d825302e6 0xc4415f80971052 0x2b638b8705021a))) (q (q (w 0xefc2a981970e09 0x2b638b810d015a 0x2b404b80550ce1 0x46c0b786da812f) (w 0x248c38b81770252 0x31e031872e815b 0x14a4192897500d1 0x11da086c52b0ca2)) (q (w 0x5ce20d81cd084a 0x1f2c39288c30c01 0x1e444a8600832f 0x18021dfc9230576) (w 0xd5e491815306ae 0x1440b2836b0159 0x55c1ab89b480a3 0xd741578050815b)))) (q (q (q (w 0xc0c1df4051815a 0xa441f2405180a2 0x10ac0c883d902d6 0xaea056c051137e) (w 0x5ec0a986010056 0xd6a03dc92300f6 0x55c0948079078a 0x2b40b4807b136a)) (q (w 0x10b2028c05108fe 0xf8c386860100f2 0x146491805107b6 0x1ee18080710575) (w 0x2b62c881ff101d 0x90414682c7067d 0x12ec27d85c9015a 0x26a056c52907a6))) (q (q (w 0x4a6190835b02b2 0x158408d889f0c01 0x16cc487411b842e 0x5960828103096a) (w 0x5a610580db0651 0x21ca0c8c2c3073d 0x804299428d85d2 0xe7e11784bc86af)) (q (w 0xff2062c0c50a7d 0x29433e43bf85ea 0xf6620d8546814b 0x1a120adc15b06b9) (w 0x8043d643e5884a 0x10b620d84768857 0x122c23d841b0901 0x11fe391828288f7))))) (q (q (q (q (w 0x26a25ec4630b09 0xcf2299c1d7038a 0x15c51742038406 0xd5a19ec31d0636) (w 0x4dc1a3813f0572 0xcf619e830904fe 0x1c12001c003110d 0x44c04d86010272)) (q (w 0x28043ed855b021e 0x9fc02b805d147e 0x50a1a3c33d088a 0x7561fe81d503d2) (w 0x18c02e83df0e4d 0x14fe22e8666888b 0x28044d8818d0ea1 0x1fac0a3805d04fa))) (q (q (w 0x117429f803701fa 0x94c1fe833d0a0a 0x9f61018003068e 0x31e3f580c7028d) (w 0x31c08983e105a9 0x94c19e83fd04fa 0x74a063c003068e 0x9f4063872f0ff2)) (q (w 0xd1c12981d50196 0x112c1ef40c78006 0x160c3a341d5822a 0x94c1fe81d5018e) (w 0xe19e8003068e 0xc3d683bf026d 0x31e28e86d68007 0x4de00182790fb5)))) (q (q (q (w 0x11da0eac7dd088d 0x9dc1bb40818102 0x9de001825307fa 0xa1c1ab852108f9) (w 0x9f613b843507c2 0x9dc21a83e106ad 0x196032872e85ab 0x87410181a903f2)) (q (w 0xf8414385210006 0x192143c277086a 0xc0fc812f0352 0x1862032c2770406) (w 0x194116822f01f2 0x43c00181490396 0x21ec143827d03aa 0x1f6a032c2d508c6))) (q (q (w 0x19613b8065022a 0x80c308853f0bd5 0x43c07e802300c6 0xc0328137022a) (w 0x11041d2872e81f3 0x14043a1412f88ae 0x27040fc812f088a 0x87413c84350136)) (q (w 0xc02e80f903e2 0x18c09b80fd022a 0xf5a001c20300ca 0x1961278155086a) (w 0x1cba07cc2530135 0x17ac18e812f947e 0x4de02e805700ca 0xc7408787eb0e5d))))))) (q (q (q (q (q (q (w 0x13820d4c50502ab 0x150c09f41d5805a 0xb6c1eb811303aa 0x6a42f5822f0312) (w 0x1c243958065026e 0xc27e850509fe 0x6a629586b6826f 0x7c637b8a310e5d)) (q (w 0x7c2101c0571125 0xc6c09741f18226 0x26c12989990bd6 0x1caa097c1f107ae) (w 0x17ac11782270352 0x17418582890ff6 0x28c437b412f825e 0x268c20b84ec8353))) (q (q (w 0x6a407e81150e4e 0x154c1a6823d012e 0x7c61888137066a 0x17ac04b824f08b1) (w 0x1efc18881f101ea 0x7c43c786cc83e3 0x99c231838483e3 0x99e22884570e4e)) (q (w 0x10fa13bc1150351 0x15bc0d480fd1046 0x1c9c11e84ed0a62 0x9fc09b826704ee) (w 0x15c29586b705fe 0x99409787950e5e 0x1c7c37b41a983e2 0x28fa0f8c52b0d6e)))) (q (q (q (w 0x79e18d81e70616 0x1e540d481f10bd5 0x28fa097c265025e 0xbbc52441a98636) (w 0x4be0aa812e83e3 0x5560ac87fd0135 0xb5c0a384510b0d 0x43c18e805d0fd6)) (q (w 0x3242ae834e82b3 0x1f3c382831d02aa 0xc740878159147e 0xef4207869a8193) (w 0xe24213809b0756 0x1e401881f111e6 0x18040758057044e 0x1a3c36187050e3e))) (q (q (w 0x110a018c45d074a 0x1ff417380fd127a 0x7341ba8371057a 0x55619d819d084e) (w 0x15c3008a1f0fb1 0x1174382815510fe 0xe9401887cf0ca2 0x28ec52540318d1e)) (q (w 0x1f8c30080eb0eae 0xc43a381150aea 0x1842018c3730d1e 0x3ae02b805d0352) (w 0x2de4cb80b7131d 0x8bc02b830b06a9 0x15642b1883282ab 0x5543a38a3f0a3a))))) (q (q (q (q (w 0x12bc06486d282ab 0x15bc41d81550c22 0xb440fb41558e8e 0x7e43438289050a) (w 0xcc03a832506e6 0xc6c19c86d30c22 0x1d1c2b18311063a 0xcc060415980c6)) (q (w 0x56451f845900ea 0x1e2436941598e8e 0x5543a181a98622 0x1aec17f820284cf) (w 0xc7418d861104ce 0x28fc04881a084cf 0x140439342778e8e 0x7e413cc1550e86))) (q (q (w 0x17404883d70512 0x99c13b8747147e 0x1c4029415982b2 0x554295874284cf) (w 0x79e10c81e684ef 0x288403c805303ed 0x3ac308868703e2 0x14e3a380c906e6)) (q (w 0x1bf2064c0f504cd 0x28fc064861105f2 0x79c02986d30622 0x94430840538e8e) (w 0x79c029827b044e 0x15bc0ac82770d76 0xbfc15d40538e8e 0xe0435d80530052)))) (q (q (q (w 0xe82064c0530822 0x1dc3bb4159800a 0x270417e815907b6 0x32418e82f9147e) (w 0x14c0aa87470d76 0x1d1c18e853c80ef 0x32420884048193 0x1d1c51f809100a6)) (q (w 0x79e21080b882b3 0x5543a1821304f1 0x7c419786d283e3 0x1044060807702b2) (w 0x14c0648381005a 0x1dc0aa87430352 0x15042a28578805b 0x1044142827f0ade))) (q (q (w 0x15bc016825101d6 0x15bc41d80530e8e 0x1fe4239402d8e8e 0x28ac36480e500a7) (w 0x1d5c33e8057028a 0x4543ee8003022a 0x1dc0d8863280ef 0x15d408a87e30006)) (q (w 0xb42ba81b080ef 0x11240ca84048193 0x15d408a871b0aca 0x7ac03b84790056) (w 0x34425402b80ae 0x45438d823f0aca 0x1f8c06486330056 0xc0168575022a)))))) (q (q (q (q (q (w 0xb403b80cb00a6 0x14e3d7867a8057 0x125c02987570f79 0x6c43f1800d1352) (w 0x94c38d86b90aea 0xb408a823f0fb6 0xe7c50b40538056 0x7ac23c842704b6)) (q (w 0x15642b18a2b00c6 0x4543ed82530e36 0x11b40294077805a 0x45411f8077025e) (w 0x25242594053805a 0x12a406589f900ba 0x15d40d88031064e 0x4bc4d4849708a2))) (q (q (w 0x13bc1d1884b08f2 0x8f4015871b0aca 0x45411f84ff0fb6 0x19da018c053005a) (w 0x1ebc01886190eae 0x212c4d48451092e 0x14c27f84ef0746 0x6c4515802b0fc6)) (q (w 0x8f438d85650aea 0x45411f87db04a6 0x75c4fc402b805a 0x96c224898507fe) (w 0x1c6c2b2802b08e6 0xae0168575022a 0xb602e81d7028d 0x1b1a018c1f50db5)))) (q (q (q (w 0x14e36d856f134a 0xa9a03bc56f0db5 0x10ec1d686cd0cce 0x2dc07c82848193) (w 0x1fc40198619045e 0x324031851f04c2 0x43c07e802b0876 0x14c04d40b78226)) (q (w 0x1032029c0310226 0x6343668075005e 0x10ec0d0803309fe 0x1b6c36b81130c46) (w 0xc40158453016e 0x20ec30c80530126 0xbe0188077021e 0xf5c03281890c31))) (q (q (w 0x8743e88a3e8063 0x94430c80c70636 0x1de36d856f09ae 0x93c30c831d1439) (w 0x1de36d856f00ee 0x2de0318425079d 0x44c0e281d5027d 0x135c01780c70062)) (q (w 0x1dc1178057000a 0x1de262895e8063 0x31e36d802f051d 0x524040817508ed) (w 0x2060eb805d0172 0x1f8c30c823d04a1 0xac09a8027133e 0xe94040887f0193))))) (q (q (q (q (w 0xfdc03a86cd08aa 0xf5c21080330172 0xac36b843b0342 0x31c01886db0ade) (w 0x14c0eb805d0122 0x1c40f34075805e 0xeac0eb810f0c32 0x20602e8091085e)) (q (w 0x68421080c90171 0x10943668081027e 0x15bc01586d70876 0x75c02e80310db6) (w 0x24403a83ab005e 0x204016403180a6 0xbc02980750062 0x1f6c04681e8805b))) (q (q (w 0xac21d8a3f0ac6 0x1e7a017c0c1011e 0x1d1c2a9808f094a 0xc4451587db069e) (w 0xc62aa81130132 0x136a029c50b119d 0x1761c681f90a16 0x133203ac0850e5d)) (q (w 0x108c04d82bd1296 0x1d43e083890792 0x110424c83a3079a 0x1d1c02289a30826) (w 0x3f408781151436 0x1cbc0fc84d70ca2 0x118c285803100ba 0xb5c0f040818d56)))) (q (q (q (w 0x2360a2814701e6 0x23e2a989ed03c1 0x286c076832d0286 0xdac046804500be) (w 0x204355850b0062 0x206355805d0e5e 0x1444048c79b0e8d 0xc44065886d03da)) (q (w 0x1e0c2a988ec818f 0xe2422640c9818e 0x1141e680750f82 0x115c2208a1b0746) (w 0x3f408781150e8e 0x142c26b80810192 0x1aac02e872f03f2 0x11409d844e80eb))) (q (q (w 0xb5c047834e8103 0x23e18880c7027e 0x252c02684c50b39 0x204047810f1436) (w 0x11e43a38413041e 0x1743978075084a 0xc4090836b03f2 0x260a02ec6ab0a16)) (q (w 0x101c3478773127a 0x1d632882e105d2 0x101c040c8570d1d 0x109423c874700ea) (w 0x11441ea833b0e5e 0x51c1d18a1e811f 0x26c44b81d7083e 0x3264368334818f))))))))) (q (q (q (q (q (q (q (q (w 0x154c19a81330899 0x16422640eb8622 0x3ac1a682590c02 0x3f408784410746) (w 0x322075c4570622 0x1f6c1a782590aa6 0x10c41c480c701d6 0x1cbc515874708ae)) (q (w 0x17404783111302 0x232063c0310d56 0x2674347408d8422 0x1141e48407081e) (w 0x3261c4850b04e6 0x154c19a80f30101 0xe8c064823d069a 0x1cbc04680fd0882))) (q (q (w 0x1d1c21880751302 0xc441b5833b1456 0x23c06384630a16 0x176355803100ba) (w 0xcd40658a2b0121 0x24e413640758622 0xdd40ce813f008a 0x21b430082e3021e)) (q (w 0x7e411982230d86 0x15a423286ab00ea 0x17c202ec05d0ea2 0x1d623282330446) (w 0x52040c521016d 0x18ec2e2408d892e 0x1a62948068811f 0x24610081db06fd)))) (q (q (q (w 0x164a05bc0f50be1 0x1c6c35d408d811a 0x31e188840108ae 0x32606588490d7d) (w 0x3ae198832f0ad2 0x32207ac28f0345 0x3ac3e588ed00ea 0xf5435f40c98622)) (q (w 0x119c06480eb8ad2 0x3ae23380ea8193 0x3ac3e580b711d9 0x32435d851103da) (w 0xed421c40b78622 0xcc419785690196 0xc4435b8467016e 0xcba05bc6ad0802))) (q (q (w 0x3ae06380c990f6 0x1dc207cc401142a 0x1d208ac0ed0e42 0x10941e440758ad2) (w 0x125c4a383a30372 0x8c4d1844105c2 0x3f420980a104de 0x1aec11e823b0822)) (q (w 0x28ac1a682df069e 0x1afc28586c30ade 0x3e4132811500ea 0xc4430f80eb03f2) (w 0x2dc06384010d66 0xa3c29740758d5a 0x31e111862c816f 0x1b0c23184570ed1))))) (q (q (q (q (w 0x1d603a861f0b0a 0xfa2075c2010945 0x1d636180750b06 0xde207cc1c70715) (w 0x3e41bc41158326 0x45207cc20106f6 0x160c0e141338b06 0x4ce09987ea826b)) (q (w 0x9ca09dc38b06f9 0x1f1c457414385b6 0xfb20a2c6c306d6 0x1c841978943112a) (w 0x51e13280cb0cea 0x6bc1b180d10939 0x1dcc3d788571256 0xf42068c4c70bfe))) (q (q (w 0xed403180d1084a 0xfbc1c484cb09ae 0x1acc20081470862 0x1d4357861f028a) (w 0x2b426541458866 0x38c069843107de 0x1d435784330c3e 0x130c4a5828e828f)) (q (w 0xd8c1b282490346 0x2b405e83410686 0x10c41f7801f097e 0x1d435784330c3e) (w 0x51434886b30d86 0xcdc44a80c682ab 0x15a433a80cb0626 0x51c0aa86bf0d62)))) (q (q (q (w 0x31e21981450d22 0x1afc21980cb0e41 0x5c00e8270828f 0x7626c8146802f) (w 0x173a0aac5290a1d 0x28449a82ed098a 0x5541c8801d105e 0x279c00b81470a06)) (q (w 0x10cc30f82490a0e 0x1d435781450d22 0x1b0a00bc0c706d6 0x31c13782db02fa) (w 0x2140a286910a16 0x5e00b84d7076a 0x1abc120861f09f5 0x760a2869100ea))) (q (q (w 0x19d40e587e70d85 0x7406780d30cb2 0x10cc00f80c7002e 0x51c13484310722) (w 0x1ab430f8584802f 0x4441ca4017802e 0x1d62318016803b 0x5a063c3630a31)) (q (w 0x1b0a00bc6bb08ae 0x5e00b8075016e 0x123203ac0a90a25 0xde2054c4890332) (w 0x80420d856b0716 0x44618f829c819f 0x15ca0a2c41b0321 0xb3405141478382)))))) (q (q (q (q (q (w 0x6940db84c08147 0x566016865a82ab 0x40620d80850201 0x5a0bac39d0a25) (w 0x15432d417d8606 0x63623483d48313 0x1e6c444801f01d1 0x2042c086cc8323)) (q (w 0x14c434980550cb6 0x68c2bc80330ae2 0x188c1c2828f0da6 0x14b41cc41938aa6) (w 0x188c0d4c1e50343 0xa3c2a9857a8363 0x1b6c0c981b10db6 0x520c9c6c90362))) (q (q (w 0xa3c2bd41b18a66 0x1b6c05b86d2836f 0x1b240f286230342 0xdd41b284f4816f) (w 0x20434941a186e2 0x91432d80330ae2 0x13140d0828f09f2 0x1b6c295852d0dae)) (q (w 0x6a421d819303ca 0x64e3648623016e 0x68c1d2845d022d 0x64c36686db051e) (w 0x188c36480b70352 0x6862618508822f 0x10fa0dcc36f05ce 0xdc40dc81870306)))) (q (q (q (w 0x1b3422e81e5022e 0x188c36480b70326 0xebc1dd848e816f 0x60e1148016822f) (w 0x5a0c3c0550cd1 0x15433641938efa 0x240088382838b 0x88400b41d58026)) (q (w 0x79e20d84a083af 0x6c20f4c30d0a95 0x7c00e41b18836 0x76218843307de) (w 0x6f20f6c233002d 0xe142be41bd810a 0x107400b41f1851e 0x7de233866483eb))) (q (q (w 0x2108c31513ad 0x5740af400193ce 0x19f40b9870882bb 0x146c2a8417382de) (w 0x82c00042138836 0x62fe8325064e 0xcfa10cc2b3002d 0x5a110c2cb059a)) (q (w 0x63c03b42298522 0x64027418f87ba 0x6606f832910ce 0x12ea027c5ad002d) (w 0x12d2119c52d0fd2 0xb9416e85910542 0x159c45a820713ea 0x92402581270a6a))))) (q (q (q (q (w 0x12c4172834a8097 0x81c16683430206 0x40e0fd824913c2 0xd142778105074d) (w 0x7ec2c785e30206 0x40e12489e1040e 0x24d40b2c1650685 0x11ac02581030142)) (q (w 0x92428389e10b76 0x13417082748097 0x131421484b702aa 0x12ec28984d90726) (w 0x29a423084311296 0x10cc06980ac8207 0xd9410a41fb841e 0x31e2dd8781018e))) (q (q (w 0x5a103c301002d 0xbfc00b4225844a 0x8fe17e8016847b 0x5a11ac235002d) (w 0x87c00b42318462 0x89e1138016843f 0x5a122c2bb002d 0xadc00b424f856a)) (q (w 0x96e151829e84a3 0x1fa130c2a3061d 0xa8c11d407f8546 0x99e17d80168477) (w 0x5a134c295002d 0xa5c00b407980f2 0x9d6178801684db 0x5a13bc2f3002d)))) (q (q (q (w 0xab400b4279860a 0x9f6157801684f7 0x5a13fc293002d 0x1cc00b407180e2) (w 0xa163e2801680e7 0x5a143c8b3002d 0xea400b42918972 0xa5615185de8527)) (q (w 0x5a14bc491002d 0xf0400b429d9042 0xa8638e8016853f 0x5a153c929002d) (w 0xa8c48542ad8f0a 0xace4918016855f 0x5a15ac9bf002d 0x78c00b42b78d42))) (q (q (w 0xaee4f9801683c7 0x5a15ec4f7002d 0xa8c09842cb8fda 0xb4624d80168263) (w 0x5a16ac4e3002d 0x53400b425784ae 0xb5e24f8016829b 0x5a104c209002d)) (q (w 0x223400b42dd9186 0x8e6151823885cb 0x5a151c3ab002d 0x1c9400b42e78fe6) (w 0x1ee03d801685db 0x5a0cbc197002d 0x14400b42ef8a72 0x5e101801680a3))))))) (q (q (q (q (q (q (w 0x9520e2c1c50e25 0x1a9a101c0110012 0x1972178c1ed044a 0x10ca179c6df00aa) (w 0xc4c17242f981a6 0x80e009820285cb 0x184c313802b0c35 0xbf602a866485f7)) (q (w 0x1c1217fc4f10a11 0xcac102830180a2 0x1c141198050840b 0x1a3c328820501b6) (w 0x1a3a028c5f701ae 0x1c5c10085d70a4a 0xc0e469820580aa 0x1a3c08dc5690235))) (q (q (w 0x1b6c29587510606 0x7fc0ba43038eba 0x132c238850b031a 0x11c25b89d909f6) (w 0xc0c04b86ab0ca2 0x1d7436d820508e2 0x11c41f584b6808f 0xc02023c047040a)) (q (w 0x1c5c0d5868f0a56 0x5d61028047036a 0x1b6a0ffc09705d5 0x7fc35580510236) (w 0x1c5c34781750ea2 0x11c10281b50356 0x28401a8164808f 0x141c124893504e2)))) (q (q (q (w 0x5f44578046806b 0x46e2ac835a80a3 0x884000810706cd 0x16ec12489c50f02) (w 0xc944e385d48003 0x185c03686790002 0x1a3c339867b06d6 0x1a3a000c3490eba)) (q (w 0x148c0008267115e 0x12c02840018c2e 0x21ec15d406d8c2e 0x3e423180010cee) (w 0x10a083c06d0ce6 0x2cc0ee88e90132 0x1eb4116851d13c6 0x41c295868b0b06))) (q (q (w 0x19dc19d806d0ce6 0x48434780f90002 0xc44099890280db 0x433b806d0cf2) (w 0x4d434740018d1e 0x1832000c0010caa 0x8040f3406d8446 0xbb42aa815c8167)) (q (w 0x19dc1a9893b0566 0x63c2978160820f 0x185c0d481e5051e 0x433e868f00aa) (w 0x1194036840a8267 0x2ec05e81330cf2 0x16d406583b301d2 0x12ec219801d071e))))) (q (q (q (q (w 0x19f402a86550862 0x1a2c2b483230002 0x19ca036c52b0a5a 0x260412486810596) (w 0x19e434580bd0686 0x41c2db81e301d2 0x19ec26380cb003e 0x1b4218843307de)) (q (w 0x1a3c02a86550646 0x19da000c0010cfa 0x630b80010b0a 0x15b42318385036d) (w 0x422b86870d1e 0x16ec25687808003 0x2f611e84a280db 0x41e25e80f50d1d))) (q (q (w 0x72099c0010c2e 0x1a040de868708ae 0x4d6000868f007e 0x28ac0f881a90cf1) (w 0x66c09a83b3075a 0xf40a6868f007e 0x1954000861709ae 0x118c081413580aa)) (q (w 0x3d4081c50b00aa 0x1a2c000868f0c2e 0x19f40998677026a 0x1a3c2c181a28267) (w 0x4ce0008133026b 0x6600c819d052d 0xba09ac0010269 0xbe05380c10ef6)))) (q (q (q (w 0x89430680ed065d 0x19e40d4823d002e 0x29c30b80dd005e 0x19f402a86550002) (w 0x3d40998673026a 0x19da017c0010d1e 0x430b802f020e 0x17dc0a782328003)) (q (w 0x8040ed82ac805f 0xa1c12c87bc8183 0xddc1fe89011276 0x19c417681970aa6) (w 0x376295817d008e 0x15a410b886d11d9 0x11e023867081db 0x37606e875101da))) (q (q (w 0x40a076c52b0ea1 0x41e04b86ab0ca2 0xaac23a82e51369 0xdac20181cd056a) (w 0x402099c0550ce2 0x16cc1c483a71196 0x34c25d8747086e 0x83c056852908ae)) (q (w 0x41c099800103f6 0xecc28586510e0a 0x19c402e86f10d56 0x1d44076809700aa) (w 0x25e0b3800080bb 0x11e408f827d06bd 0x17c0a4813f0dc2 0xb541fe8129040e)))))) (q (q (q (q (q (w 0x21b419781970ab2 0x37402382ed0c02 0xb9c382405f8e0a 0x11c0cb855900be) (w 0x1d4402e852b0e2e 0x17e233843080bb 0x17439789810ea1 0x15a43e588f880bb)) (q (w 0x79417f405d80ba 0x17402340ad90b6 0x3762b4821080bb 0x3b602e83730db5) (w 0x40602e85890db5 0x115c15981090e8d 0x1b6c15e85870e0a 0x119c2c3410780ba))) (q (q (w 0x1cbc084c05d0db6 0x41e0008107023f 0x1b6c08387790ea1 0x11c076810100ba) (w 0x1bc4001804681db 0x2080c0ed0d56 0x1aac1f281cd01ca 0x32c02e86db01da)) (q (w 0xc9c36d411f823e 0x47e023811f00ba 0x19c401584530b09 0x47c080871700aa) (w 0x194437880ed0d56 0x1b6a076c05d0db6 0x11fa080c05d0b16 0x1e240fc80cb047a)))) (q (q (q (w 0x10942908325064e 0x43400081cd00c6 0x404076805d0db6 0x4344c0872e821b) (w 0x1c8c0318284821b 0x148c228872f047a 0x19440e685870212 0x32c080810d0ea2)) (q (w 0x17436d80ed064e 0x18c1b9800080c7 0x41a031c05d0db6 0x1de43a8878d06e6) (w 0x17436d80630d56 0xca4092834280bb 0x11a031c1fd0482 0xb3c04d404780ba))) (q (q (w 0x3b60e6800080bb 0x6e2080c3c3008d 0x41e0f28371033e 0x13d2084c0f5008d) (w 0x41c1b283750a5a 0x43602a8698820f 0x1b12052c0a50d31 0x89c10c40b7816e)) (q (w 0x5bc364411f8546 0x158c0118024824b 0x192429140238ab2 0x4a6167825a804b) (w 0x148a099c5c70d91 0xbf438441358c26 0x23841c18080827f 0x4c00480110406))))) (q (q (q (q (w 0x53623389aa8103 0x53e27f85070d4d 0x19720aec27f0a4d 0x18220b0c6e90496) (w 0x14940004165821e 0x5d621181e882cf 0x20bfc17f0001 0x27c139418f939a)) (q (w 0x9240a7809f842a 0x99432480f50b76 0x216c1b781e506ca 0x1924056804705c6) (w 0x65e28380f4815b 0x3d41ba85150519 0x3544e384b505d2 0xc941b2836301ca))) (q (q (w 0x11c0cb80e7064e 0x19243898055097a 0x74c1b9816681ab 0x282072c0d5008e) (w 0xd9c26a85d5138e 0x1e040c582cd0f16 0x53c0728463138a 0x99432485bb0492)) (q (w 0x11a050c0d506d6 0x11c05889f7090e 0x11a050c0d50142 0xa3c02340d5870a) (w 0x9ac437833681cb 0xfc02340e783f2 0x3d60418218807f 0x20c419f82c102a9)))) (q (q (q (w 0x1a4c0ac86c4829f 0x1540aa82e1097a 0xc9427982fa82b3 0x56401d86230882) (w 0x6942dc814f127e 0xfbc1b8836f098a 0x118c02a84310866 0xb8c08184ca8077)) (q (w 0x53e231843107de 0x13b40fc800b09c1 0x74265850d0552 0x1ac1c481030dae) (w 0x1694219801f035e 0xb1c164894b097e 0x53c1ba8155059a 0x10c41f784c50c46))) (q (q (w 0xb4349803b08c6 0x130a00ec0550cb6 0xd8c27484f110a2 0x188c00e86c51256) (w 0x10c41f784bf0076 0x20c41b4401d88c6 0x7425e80890116 0xfbc01d84c50ba6)) (q (w 0xd3a00ec4630862 0xee1888901022a 0x2035c3b1008d 0x4141a14089828e) (w 0x4162b484948117 0x296a08ac56908c9 0x8f420a41478a36 0x5662b48a5082ab)))))))) (q (q (q (q (q (q (q (w 0x3aa0b3c51d0b29 0x147403240eb8612 0x4de09b817080cb 0x6c20c5c51d0b19) (w 0x15bc0234197884a 0x68e2b680468337 0x11a058c0b1008d 0x14dc02341b18b06)) (q (w 0x6de29d8046836b 0x11a0dcc4a9008d 0xfc402341bd894e 0x74e2be8046839b) (w 0x11a0eec579008d 0x15dc02341e78af6 0x11e2bf804683d3 0x20a9c1530001))) (q (q (w 0x544000416b82d6 0x5b60b6800082a3 0x20abc1570001 0x3bc00040f381e6) (w 0x72e0e5800081df 0x20e4c1c90001 0x3dc00041cf839e 0x3c6078800081ef)) (q (w 0x203cc0790001 0x6fc000407380e6 0x7c623a8000837f 0x20ffc2ab0001) (w 0x70400041d183a2 0x5e60bc80008383 0x20bdc17b0001 0x58c0af400182ee)))) (q (q (q (w 0x5de0b181de82bf 0xd6a0b1c16303c1 0x6dc0ee41df82a6 0x7440f8848a83c3) (w 0x8460ff88c4840b 0x125c06a85930e1d 0x3dc0778632842b 0x89e03980b88433)) (q (w 0x52602c80f10291 0x1612120c1530c65 0x9ec1ae425988ce 0x422135c15102f6) (w 0x20aa13dc62f097a 0x2141ec427d841a 0x122c0e0829284ff 0x1cc0bf42858aa2))) (q (q (w 0x1cc0bd428d8432 0x26412d815a82f7 0x2c40ee415b87c6 0x79a12dc03f0362) (w 0x66c0f4428f8336 0xaa610188c48547 0x7da151c0e50545 0xe1c02041f788d6)) (q (w 0x240ea80130022 0x460cd81dc8013 0x4e06a81a303d1 0x10637680ad0e25) (w 0x2692056c3190dd9 0x23e18c8253011e 0x1ea0eac22906b1 0x4f4122407b846a))))) (q (q (q (q (w 0x1862038c07107e6 0x79a09ec321063e 0x3cc19742ab81aa 0x179c2de810a856b) (w 0x141c12489e7121e 0x76410080148217 0x281c0fa809a83b3 0xb060a8835a857b)) (q (w 0x13a2163c0f30389 0x118c21883ef029e 0x73403582bc829f 0x4242dd853103a6) (w 0xd64136814f01ca 0xc4c0ea86ed0c92 0x119c21942bd8e02 0xb2c197872b0196))) (q (q (w 0x71415e86a705e2 0x24ec30442bd86d6 0x71415e82ed043e 0x7cc38042c986d6) (w 0xdac0e282bd0592 0xaf6189870083e7 0x59211dc2df0475 0xd320a4c7830292)) (q (w 0x4c602383590262 0x52607684250291 0x4c40f580a90235 0xdd4380819d13b6) (w 0xaf400380590292 0xb1c353804105c6 0xcba02cc1f306d6 0x7cc02080590476)))) (q (q (q (w 0x66c1b582c70d4e 0x1a9c0f9836b0082 0xb8c15e893280b3 0x277c1b581f30082) (w 0xb1c52686a700b2 0x1a9c020819b06d6 0x46a02cc36b03e6 0x8ac10d860902a6)) (q (w 0xb1c380832f0666 0x1661b58059057a 0x46e115821b0c11 0x1661b580590389) (w 0x1da098c19b069d 0xdd40d7819f0a5a 0x28ac07e87431346 0x7cc17180410262))) (q (q (w 0xc4c02c836b038a 0x14fc206872a8083 0x3f408781130236 0x2694098802b057e) (w 0x10435383130336 0x682020c36b038a 0x41c0f281ad033e 0x192402086ed020f)) (q (w 0x7cc1f3805903e6 0xdec13a81da8083 0x73c04d405986f2 0xee0cd803a8227) (w 0xc4c3ff805d06b1 0xde41bd80b50e02 0x26a02ec0410e26 0x1c4a05ac35b02a2)))))) (q (q (q (q (q (w 0x10602e80410362 0x2a202ec0790c11 0x2a60e981dd0346 0x4ea08dc31303a9) (w 0xfa09dc151012e 0x70a0a4c5310b76 0x1ac14741658362 0x2d405080ac8343)) (q (w 0x99c10382750d4e 0x1c4c02086d706fa 0x10416b86d6815b 0x71638980970e26) (w 0xd7403c8151023d 0x281c150826d0c12 0x17208fc1f103fe 0x1760bc817f02a6))) (q (q (w 0x31606280f10c11 0x1a9c14880a10dd9 0x7c40ff811f140e 0x1b5c15980c500ba) (w 0xdda02ec0ed0082 0x17433640a184ce 0x17638081c500aa 0x20ac11481f9049d)) (q (w 0x6fc336829f0136 0x1b5c05681cb039e 0x6c438087130082 0x9a408b40ad8e26) (w 0x54c247829d00e2 0x1cc0bf800102ae 0x1e41e2848e80e3 0x316000835b07f2)))) (q (q (q (w 0x2b4020801d00b9 0x9602086d7004a 0x1e9a02ec0970855 0xdcc01240ad81aa) (w 0x65a012c0410dae 0x9dc1498041839a 0x45e0e6848a81e3 0xc7414780d50239)) (q (w 0x76c12987dd069a 0x804001819b038e 0x12dc1f585128007 0x4760d7845b1296) (w 0x1c24106850104f5 0x5ca08fc0250d32 0x47e072811f0766 0xcbc087821f0c65))) (q (q (w 0x5460cd878305da 0xbba0b9c9810e11 0x5436f81cd0292 0x5cc212841b02a2) (w 0x47c36480f301ca 0x47e34c80ed004a 0x47c0a8c52b0049 0x71608d80b4823f)) (q (w 0x142c19288cf0d99 0x136402f86cc838f 0x9402fc1c7041a 0x4040fa8008838f) (w 0x4410481c504be 0x394189811b0566 0x1bda004c03f0162 0x9e42a8405380a6))))) (q (q (q (q (w 0x240e280950842 0x14c004c0e50626 0x3cc52681c7004a 0x89c04d4053838e) (w 0xa4c17781b7112e 0x109420d8015039a 0x14e07680e500a6 0x1a4c19288450245)) (q (w 0x2434b40958c36 0x119c53484bb012a 0x14c012869d071a 0x2040da82ee8013) (w 0x11dc0e6806b03fe 0x1094072841b002a 0x47c07680530012 0x712004c0250a56))) (q (q (w 0x2fc18982b3051a 0x14e0db82ee802b 0x24330827d0049 0xbbc0e681d28103) (w 0xe3438480958836 0x7fc15481b50862 0x198423580e503e2 0x744029809a8203)) (q (w 0x634330411f8382 0x106c08f80148247 0x39408081230e12 0x2401280810d92) (w 0x20607b8254802b 0x10c41c6809505f9 0x80c0da80131106 0x25607281f103fe)))) (q (q (q (w 0x5fc061802104a9 0x1cc210817b0172 0xacc16081c50526 0x197a010c0bf0626) (w 0x7040e8809b0236 0x2543bc865b0042 0x24012801500aa 0x195a00ac0250a56)) (q (w 0x2400a8021821a 0x56212842c8013 0x74a04ac7790d91 0x1b7a05cc0d50292) (w 0x9404a80b91456 0x10604c8040812b 0x6dc01f80331481 0x109420d804105de))) (q (q (w 0xe241c6852b0e12 0x25438784570862 0x198204ac0e5004a 0x2404a80998bae) (w 0x1040298196812b 0x6dc0e940538836 0x290205fc1970173 0xbbc21e81b70746)) (q (w 0x14c20d8041092e 0x1b4c44486cd0712 0x17a061c7791302 0x14ac061405f884a) (w 0x14a02fc02500be 0x1de44c086cd0a56 0x39402f80d5004a 0x44131803e80bf))))))) (q (q (q (q (q (w 0x1bdc0fd86e30336 0x260431b84570a56 0x5240f440c38a16 0x40451586e28203) (w 0x30c39381a301aa 0xfc13f40c39302 0xf241fb86e08203 0x13ac44b809b0746)) (q (w 0xbbc29881b70a66 0x104080852b0526 0x142c06184250836 0x39402f80250012) (w 0x44121803e80bf 0x2814026816104e2 0x12ec27d842903f6 0x34c071839109b2))) (q (q (w 0x61c441879b1112 0x142c4c080550c26 0x30e0d182aa809b 0x14ac02640d381ca) (w 0x9402f80e501a6 0x52004c0950012 0x23842998a4107ea 0x1ac0da81b70066)) (q (w 0xa4c029854d01aa 0x109420d80410202 0x39401289810d3a 0x14ac00480210012) (w 0xacc3794009804a 0x1a419240218432 0x14e05e8708809b 0x95a02fc3130389)))) (q (q (q (w 0x26040294069807e 0x14e0728009004a 0x10602083d70945 0xad2029c15100a5) (w 0xd240264095844a 0x75404d404d91ba 0x128c36640e38582 0x13611e8981009a)) (q (w 0xb2c39384570191 0x1364c0804d044a 0x260405e812f00d1 0x1cc122404d809a) (w 0xbf2034c65f00be 0x3940268981017a 0x94004805301a6 0x4ec1ad400982a2))) (q (q (w 0x302026c2010626 0x8040e140538236 0x30604b82ac817b 0x544004820100b1) (w 0x16612586d28013 0xa52001c0030855 0x292064c15f001e 0x2400e810186e6)) (q (w 0x47c00e86c8823f 0x3cc331411f8012 0x9e403880ef01ee 0x53a091c05f0566) (w 0x144a097c6dd0c56 0x6bc25b89811296 0x14ac534812f0246 0x29a4068412f88c6))))) (q (q (w 0x6a423186970246 0x1b22068c61b0d2a 0x53e00e813b8202 0x26c21180850a95) (w 0x6641a940858526 0x46c0588085008e 0x16441458246810b 0x1e04256860706b2)) (q (w 0x1c2404285bb0492 0xc4c17c820f071a 0x52429586f30862 0x1a6436f84630a16) (w 0x94004862f014a 0x163 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,720660612707876892),(1,106115154387040),(4,1867872),(5,15638241382),(6,13423403111),(8,17181819063),(9,140753462026336),(10,9445723868168969199712),(11,8560081976654650449964),(12,53196315019653499503050777),(13,3579064689059241861140),(14,12080390209),(16,7084364957754933477404),(17,1044961019644944517),(18,1867876),(21,100616656592982),(22,824257699197952052),(23,29140078239750),(24,824258248886706329),(25,14362927207),(26,33551491847874556257927193),(28,6980165639),(29,140750441865397),(30,15369789542),(31,1957990),(32,1153032016868089952),(33,819750800901554279),(35,16510730462),(37,3800277001905436303366),(38,869297544567193628),(39,842272647933091884),(40,12952371225),(41,869297544567193644),(42,532505),(44,963869279793684505),(46,106114214264860),(47,842272645784633372),(48,70125113921492577663877265),(49,3837170494450901999641),(50,1031424931324518553),(51,900803498022609028),(52,54710387330149820643115032),(53,14967070816),(54,201217540546601),(55,783718705347706983),(56,463042773332419982548969816092),(57,79724055724060),(58,44535321788465),(59,52782934097950),(60,77524495597596),(61,1031430427271798828),(62,1153052361860161737),(63,918813498284212269),(64,54709870767270918825189404),(65,100067035111527),(66,8781555505427332775980),(68,95668316930076),(69,47832447107097),(70,633890589782940057958630481993),(71,842273747377660056),(72,106114684665952),(74,815244451554623516),(75,106113677393948),(76,105563317338141),(77,11678236816),(79,2251604972042313896654132943765510),(80,106114214789164),(81,57181517373487),(82,864783493941952540),(83,15637749862),(84,140753461534817),(86,7969961822626344280160),(88,8412580088807716880448),(89,990902431893364832),(90,842270998531276828),(91,864791196093284397),(92,17181687983),(94,12953264224),(95,1153043563887665248),(96,1153027613921738780),(97,17181630560),(98,547226020549856804719372369948),(99,3800322043399268073478),(100,72241361272592638654390301),(103,972895730502475872),(104,3691846732939613161652818651971608),(105,1761376),(106,14967038048),(107,3557007385),(110,125906229420180),(113,842270996517191708),(114,2105440),(115,4949356131385674711609538165080089),(117,110513871986784),(118,88520954478620),(119,99515802738716),(120,9445638286581439397932),(121,99516071190556),(122,55012618798570880331735084),(123,99515802624028),(124,1581152),(127,257520544789322773185970798616),(128,864783493941952565),(129,454916893040779270),(130,1031424932129874068),(131,292764215368982534),(132,835680),(133,31133013019346791783661589),(134,105564390883353),(136,15772115107),(137,869290396399943708),(138,1031424932129742981),(139,9445723872017259946080),(140,968374536876777616),(142,3579060203054015258653),(143,125357211943080),(145,56523960508967866421444632),(146,121508921245760),(147,3800358072196287201305),(148,1053939631060697133),(149,125906632220841),(150,360328107062009881),(151,450664884096629002513533968408),(152,12282380438),(153,105565196386349),(154,83566440849432),(155,900820541056557159),(156,8338770590665645785251),(157,864790095776718912),(158,842272098378350644),(159,109964048924744),(160,69218087537911223741988928),(161,797194311400996872),(162,114912186630240),(163,125907840344228),(164,16039469097),(165,8449428540408032542774),(166,1053962173263970393),(167,105565197238369),(168,1867821),(169,102814740275228),(170,1153047412648255532),(171,120409073868828),(172,1031423832416788613),(173,986391133604274221),(174,1071985919098478636),(176,963870386016403485),(177,7084274890715557535773),(178,1581209),(179,1099007517064077481),(180,29139809804293),(181,88521089064988),(182,121506840666140),(183,14831583285),(184,109962437927015),(185,109964048506944),(186,1071984268153462929),(187,864779649342513181),(188,990879889287708700),(190,12953460780),(191,990879888884989980),(192,109961968525449),(193,125905424130092),(196,98966247579700),(197,8449424030210529992807),(199,120409074057244),(200,10182994570444435292178),(201,1044961022799421484),(205,2023607),(208,140752186695776),(209,2023639),(211,3246811620502199762961),(212,436884901674196998),(216,2105537),(218,1958123),(219,1958063),(220,14967038111),(222,14967070935),(223,106113677910044),(228,88520954880028),(230,14966579296),(231,106113677795356),(233,17181819102),(235,125905155678252),(236,8191327260608715497568),(238,17181884654),(239,102816283779100),(240,17181884591),(241,1031427131152957484),(242,35737819275309),(243,17181884638),(246,125906229436460),(248,121510732496924),(251,13423018073),(255,121509792972828),(256,17248559200),(258,77379443796107671557111836),(264,70730314890226664668135452),(265,1153047412178550880),(266,8228112604634207035456),(267,15369412771),(268,7084364964907463475228),(272,7449534511),(274,99517145063468),(276,102816082649132),(280,99516876365868),(281,238715520470269956),(282,125905155432492),(284,70730204146705235390537773),(286,11879653420),(287,97318121644076),(288,58035339153454128402268188),(290,96768030244908),(294,9076897091231669649586),(295,96768433094700),(296,96768432898092),(300,4899381254),(301,1581158),(302,1031423831544315944),(304,7084346957107299483693),(305,1107988324952637543),(307,106114751733804),(308,102815814148140),(309,66497819958313277626613788),(316,11879456812),(322,633895426002997624241199087644),(323,102816619552812),(328,129205167120428),(329,11879563308),(330,131403116462125),(331,792721499642830892),(333,129205167079599),(335,106114751643692),(337,130856783372384),(338,8560262142083443769431),(339,125906229542956),(340,1053962173263904920),(343,128654337433645),(344,56630687899686),(345,12550692908),(347,1031423832416747564),(348,1220705),(349,99517144924204),(352,102816283877404),(353,14027432032),(357,905323042246434860),(360,125907236102188),(361,131403519107230),(362,134702725193772),(366,134152566628396),(374,99516071059500),(375,1153052360450490412),(377,105565331324982),(407,12148048020),(424,1107988324952621206),(432,100059853537308),(438,100066497314860),(441,434205),(448,108312768168068),(451,124805442584708),(471,112710814679172),(475,1031423832282701960),(476,129203489095812),(477,120407396073604),(489,3317836),(491,11879653534),(496,106114751733918),(516,3579010659609152430086),(517,1098978926540390548),(525,14027399264),(528,14026940512),(530,119310501748832),(559,463918595274367001),(560,6778789961),(567,3578997135614385790996),(569,119311441272928),(573,77379443800614570726457440),(577,125909316288644),(581,9445732885816805687392),(583,121510666272865),(585,121510666272797),(594,783718705347731559),(597,2324532972958062346246),(598,24562753599),(599,1031423831812808851),(600,16624427273292065200537604),(605,3244108),(606,6509993990),(612,3186764),(613,6711509036),(617,31132533327434734136270873),(624,127558718357668),(626,19647369106215931717222406),(627,8560284664479895593158),(649,44535321788432),(651,3244077),(657,3557138438),(691,3800358068347996520473),(706,5906014214),(712,1787947744971767812),(713,56631157776457),(719,3252549),(730,3252501),(733,60480052191273),(738,16577421466),(739,105557411668013),(747,237593),(749,89070240825351),(752,1463688571801092100),(764,756693807639068712),(770,8449410519962276364451),(776,963859390498111574),(780,810737003167514676),(793,864780198695960640),(799,819744202422255670),(819,463919145969852438),(847,11274723373),(858,12550856874),(869,14698373267),(908,109961364119641),(912,125906229297196),(938,117657945514073),(942,434201),(943,140750441807905),(951,9076798003793328914582),(953,53330676531229),(960,56629010030633),(965,5906014227),(966,3557138473),(967,1351733),(971,131402847551591),(973,712724),(987,1049449226176331828),(995,97318120980524),(997,134152566546579),(999,1220661),(1007,436889298781052953),(1023,102816283893919),(1038,1099007517265797316),(1043,134152969429156),(1044,12550856858),(1045,3557064729),(1054,48383075459097),(1059,328785314934104084),(1066,125906229543081),(1067,53330676416541),(1069,35737148137504),(1089,14362542169),(1091,12953395360),(1102,10201342041),(1108,135805055565988),(1119,35738289020969),(1122,1053962173263904832),(1123,1053962173263806516),(1128,5905817625),(1129,6509797401),(1134,1490951),(1138,5906210836),(1140,127558718234787),(1142,134152700993684),(1152,135252212621478),(1181,100617461899411),(1184,436900846807261209),(1208,1044941227764793508),(1210,3557007379),(1214,119687235206549993062400006),(1216,827465),(1232,436897547266039825),(1237,1053962173263970376),(1240,135805257162916),(1250,56628540153878),(1264,30239120105491),(1265,1031430429688012966),(1268,1053962173935091798),(1269,12550840490),(1281,70730204146695338711990296),(1282,35736879603729),(1285,1053962173263577112),(1289,57177826205703),(1292,6899906541815251435560),(1301,118209782390937),(1332,6778716237)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2481023 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x2208dc62b0205 0x240688025025e 0x34608f80b1004a 0x1bcc131803f0109) (w 0x10c4295838d0e12 0x24231819b0276 0xbb4308403f804a 0x13c515810f023a)) (q (w 0x7418881310246 0x10c4149838d0236 0x74231852b0062 0x13c3098102809f) (w 0x34401f8009004a 0x14ac50c8696809f 0x13c32b801d010b 0x34401f8009004a))) (q (q (w 0x24058813a809f 0x2744c085128163 0x17c3ff816281a3 0x34408d81038626) (w 0x118c25b8a690a56 0x94004801d033a 0x38a058c0b1009e 0x6dc023411b8392)) (q (w 0x66c01880d10136 0x12cc24b84b714d2 0x280a018c19d08c6 0x5b40a9815707f6) (w 0xa441ad80730712 0x197c02f82b30862 0x12dc207803102ee 0x14ac00e831108c6)))) (q (q (q (w 0x13c0048025033a 0x1a62018c0b1007e 0x13941ba403f803a 0x40c08d809d0ee6) (w 0xfc0d486970626 0x2430d819d0d2a 0x74004403f8d32 0x1a6432b803f010a)) (q (w 0xc6012804f0062 0x1f7c53481a70a25 0x11c40d584b701b2 0x940188009014a) (w 0xc4086803100aa 0xfe07780808063 0x12f2023c0f311d9 0x5ca027c6c90c5e))) (q (q (w 0x17e330804f0596 0x6436480210575 0x6a010c2650f8e 0x840d580d908e2) (w 0x17c004803104ca 0x6e0188009004a 0x6bc42b8075096d 0x254034402188c6)) (q (w 0x89411e84610042 0x18fa010c01d0a52 0x1cc03c80e30632 0x9202fc2b3048a) (w 0x6c01880090042 0x2da004c01b00aa 0x544004401b805a 0x79c0ca81128013))))) (q (q (q (q (w 0x860d881e106fa 0xdec1bc819505a5 0xa52012c1dd03ce 0xd6405480b50532) (w 0xdf42af85c5039e 0xc24010c1b10042 0x25c43cb8548805b 0x6fc08940318612)) (q (w 0xdac01d836080d3 0x6c40be83788077 0x260a8800900e7 0x79a03ac16b06b9) (w 0x902040c1a3037a 0x1e60bf817900f2 0xcda042c36d0c7d 0x94204ac23101ee))) (q (q (w 0xa7a03ac22900ea 0xb5405a409d84d6 0x1d404d40b18ab2 0x1d60df81cf053e) (w 0x22068c4d70011 0x8040d040d98e42 0x43628f80088207 0x22089c3970011)) (q (w 0x8b4004411b8ad2 0x47e28e8008823b 0x22091c1930011 0x1344004412f899e) (w 0x54627080088277 0x220afc4df0011 0x3441ca416389ba 0x5b61cd800882d7)))) (q (q (q (w 0x220b9c51b0011 0x8dc00441778446 0x5ee117800882f3 0x1eda0bfc21d0011) (w 0x2154004418781a2 0x64e4548008831b 0x22068c0d10995 0x26c40044195842e)) (q (w 0x6664f18008832f 0x220d0c1e30011 0x504004414b8296 0x69e47480088283) (w 0x220d5c25d0011 0x1f400441af85a2 0x5560aa800880fb 0x220dec3b70011))) (q (q (w 0x18140044105820a 0x2e0058008837f 0x2201ec03d0011 0x5640044115822a) (w 0x70640e800882b3 0x220e1c4af0011 0x62c004416782ce 0x19603280088317)) (q (w 0x220e2c2a70011 0x84c00441c783ae 0x72e0f680088393 0x220e7c2b70011) (w 0x8d400441838306 0x37606e800883a3 0x22095c12b0011 0x51c00440238046)))))) (q (q (q (q (q (w 0x1ee03d8008828f 0x195a004c4830011 0x237401741d58f1a 0x76e46e852283af) (w 0x5420f0c59f02d5 0x2c0b141e38226 0x46c01e84310712 0x2bc144400b88c6)) (q (w 0x1bcc071823f052e 0x60c1b9815f0ab2 0xf40808523014e 0x96c00e86c90c5e) (w 0x55c062400b8016 0x29e0c486c8807b 0x2be0b7809d052d 0x31619781950431))) (q (q (w 0x73a080c1a10cbd 0x3120b1c31701de 0x72c16e832f007e 0x2c084403f8236) (w 0x27604e83768017 0x542062c319031d 0x184a084c16d03a2 0xcc20b7c5230eba)) (q (w 0x62608d87cb0356 0xa7c038807b01f5 0x20a416080b502a6 0xcca038c319050e) (w 0x93203dc31701de 0x22a07dc563025e 0x196c34986d30492 0x7520e7c00b0d8a)))) (q (q (q (w 0x8ca0e7c1cf03ae 0x186c32b80cd01b6 0x182066c78d064e 0x25f413940db8086) (w 0x12c42c880490366 0x1e044e289e10442 0x5a403182490b76 0x78a024c00b0a0e)) (q (w 0x2c2031c183021a 0x99c08682d501b6 0x3ea058c00b0306 0x57c2ad8563031e) (w 0xacc05840db821a 0x18e0c1806301b6 0xf2058c0750139 0x123a01ec0b10572))) (q (q (w 0xf601e809d028e 0x1d401e81f90069 0x1b1432d86930b76 0xd600580630766) (w 0xd41b58075015d 0xd403a8070806b 0x184157835e806b 0x4e418f80b5060e)) (q (w 0x55c1f1810d0276 0xa0c157835c807b 0x56c1dd83e100b6 0x1b2c1f1810d007a) (w 0x5ec1dd403d82ae 0xf6365803d02fe 0xa6c02180610169 0x43446380db0ab2))))) (q (q (q (q (w 0x156405a40438016 0x4bc17a830702be 0x51c08688c70086 0x4444634043807a) (w 0x4340ed804303c6 0xa540ba403d807a 0x186409e81de8087 0xf40bd817f03b6)) (q (w 0x196c0258692807b 0x33400586c50c46 0x221a01ec035007a 0x54202dc08f00d2) (w 0x4440a9861902da 0x3140a388c71052 0x1ad402180b480c3 0x10e18c81110536))) (q (q (w 0x7bc14a81290a95 0x10c11c84190d6a 0x314066818700c2 0xd601a803d00b6) (w 0xdac36380190cbd 0x1a5a00cc26704ca 0x237436e865f0092 0xd400c84630d8e)) (q (w 0x237429186c68033 0x28200cc0350032 0x60c140825300d2 0x5aa01ec10d04ce) (w 0x239410581fd0bc2 0x18ac06f882b0872 0x1b1c3c5865f0d2e 0xd4231803d0766)))) (q (q (q (w 0xd436340198032 0xe0200cc01902de 0x5cc0d381510212 0x2541c340358396) (w 0x58c08d85630276 0xd60b18034807b 0x4740c6856302bd 0x22021c11b021a)) (q (w 0xcdc0af80ef01ee 0x176c02540498236 0x2c0bc81770356 0x5cc1b0804900f6) (w 0xc4c01a811b06d6 0x18ac025869680b7 0x10c01a805b0dba 0xb6c010405b8016))) (q (q (w 0x5cc02481f904de 0x92400583130a0e 0x16c32e86570cbe 0x8600580350086) (w 0x8401ac2b911d9 0x660b280190236 0x2c01982a50da5 0x10e08983fa8043)) (q (w 0x196a00cc01901f1 0x16e00c83730bae 0x4ac00c85d70cbd 0x10ca031c05b00c3) (w 0x175c32e86570216 0x1a6005843b113a 0xd6c04081b90191 0xc4c0f381dd13d6))))))) (q (q (q (q (q (q (w 0x18c03440718346 0x46c01a80190766 0x35c02c406380b6 0x1a41b9865a80d3) (w 0x184034c01900c6 0xd6c0d880a880c3 0x195c32e85bb0a62 0x1d6005865f0626)) (q (w 0xd641ad82950151 0x234400c407b8626 0x1d2047c7550103 0x19a43cd80cb11da) (w 0x18c030811b011e 0x30a030c16500d2 0x1a603080638402 0x20203ac06101d5))) (q (q (w 0x145a040c0691106 0x153a047c52d03c2 0x141c0a482490286 0xb6403e40958016) (w 0x102c4808a0b094a 0x25432e819b0206 0xe240e083cb008a 0x195c3cd84310196)) (q (w 0x80408d80810cd2 0x220c0b980610836 0x2c034803300ea 0x1094067404580b6) (w 0x1214249405b80c2 0x106c0b984e703b2 0x18421280190166 0x114005805b0066)))) (q (q (q (w 0x250424b81e68033 0x1b1a022c65b0362 0x68c012402d805a 0x1cc0d8802d039e) (w 0x1b4a016c07302de 0x1140d1805b88be 0x64366865b0d8a 0x38411940458016)) (q (w 0x11446e8975064e 0x1cc00c8719005a 0x6c40cd8024805b 0x18da012c165005a) (w 0xb600580370cce 0x64366806300b5 0x2c34980030d8a 0x172001c0250cb6))) (q (q (w 0xde012800306e6 0xc01b875d0cad 0xde00986d28007 0x232022c0c300b1) (w 0xe94096840f0902 0x80404b80630da6 0x196c00c86cd004a 0x80432d80450016)) (q (w 0x302022c0250006 0x9400182010f1a 0xe0228373008a 0x572022c2b10015) (w 0x16e4d58059825e 0x16c022805913d1 0xbbc21082c30136 0x74c03580d5039a))))) (q (q (q (q (w 0x2c12485bb0a62 0x9405e800280b3 0x9c0cc85f88007 0x93c12283170106) (w 0x5f416e81c501b2 0x2c001811b0396 0x1a7409586f6804b 0xc2013c0030032)) (q (w 0x6c4001811d023e 0x1ec34b40318016 0x9c2828031032a 0x2c0d88003004a) (w 0x19c0118334804b 0x2441bf80930302 0x47408f8309037a 0x6c4001811b0032))) (q (q (w 0x1c422f86a28047 0xc34b8053009a 0x8c32b800b0362 0xd6a011c025004e) (w 0x1bdc0d883130152 0x134a012c0030032 0x16ec2b38051058a 0x772013c00b0492)) (q (w 0x9c018c6690346 0x92401281b1008a 0x2c01185bb0a62 0x1c40458726804b) (w 0xc00c8053009a 0x92433286f70402 0x39a013c00b0032 0xc08d83130ebe)))) (q (q (q (w 0x18c37e404d85b6 0x9240938567009a 0x14c4018800b0402 0x640fb82010b76) (w 0x9401380450016 0x8e00580230492 0xc34a812b0db9 0x37403d40258046)) (q (w 0x11bc36e80cb0342 0x6c401d80190dc6 0x1c40b040198006 0xc0d8803b00a6) (w 0x8c32e80250032 0x660b280230dba 0xd2011c19703cd 0x3e400180190236))) (q (q (w 0x18bc01786c88007 0xf409140198006 0x9e001803e804b 0x941c4883d0d91) (w 0x1984235811f035e 0x73414940258006 0x5cc20d81c9050a 0x30c23d402f81ca)) (q (w 0x4fc4238215033a 0x1b2409280df005e 0x1a64052802701ca 0xc0058661004a) (w 0x45a012c0030132 0x9e17b83d70112 0x4740af85630091 0x29408f80190236)))))) (q (q (q (q (q (w 0x9433088d30006 0x39401340198006 0x9e072841b0aa2 0xc330875d0d91) (w 0x51c0f882a88063 0x8a013c003004e 0x9c09f8215023a 0xc408d8167023a)) (q (w 0x2c00c80e5023e 0x1ac10240238006 0x23140ff8042804f 0x6dc13080ab004e) (w 0x3940e48547036a 0x9e001841b02e6 0x842018c1b50545 0xaa201ac00303e2))) (q (q (w 0x108416181190ede 0xc401a848b08f6 0x3410a80b90112 0x1b7c0cd8027027e) (w 0x18bc01186990096 0x640728661004a 0x11ac468800b0006 0x282a00cc0030cc2)) (q (w 0x151c0f881ff036a 0x39420d802f02e6 0x8c0fb85848047 0x15405381350c26) (w 0xdcc0018019003a 0x12aa011c003014e 0x694012c00b0146 0x41432b885b117e)))) (q (q (q (w 0x23c17985051342 0x32c00f81a10352 0x8c32f84310866 0x2c00c80550c26) (w 0x32c08040278006 0x6402a80230866 0x47c1c48150805f 0x8e011811d0862)) (q (w 0x12b404385bb06d1 0x13242e080270376 0x14b41e9860b0bb2 0xbc42d88bf030a) (w 0x6402a80230cae 0x31c01240278016 0x22fc0c28027140a 0x8c32b850710b6))) (q (q (w 0x6402a8613005e 0x34c44140198016 0x48400cc019113a 0x6400d86928047) (w 0x1b4005401b8006 0x24ec0bb8632804f 0x9c36f81150816 0x68429683d30c16)) (q (w 0x9e00c80030de6 0xbe00582490089 0x16ec12481e5013d 0x141c1b781851426) (w 0x13a018c00b05c6 0xa0a01ac003003a 0x60c02b802901ea 0x552014c0190016))))) (q (q (q (q (w 0xd4014814501ca 0xa608f823d035e 0x1e201ac003029d 0x1b241b986f301da) (w 0x640018035024a 0x64c0a481dc8077 0x3942fc83810c7e 0x5cc084403d806a)) (q (w 0x186c12c869c807f 0xda021c03f0d26 0x52407286cd005e 0x1160728058806f) (w 0x189c024c2590dc5 0xfc02180450d8a 0xf60148035007a 0x7e40e883250c31))) (q (q (w 0x5cc2a3403d807a 0xacc34b40438836 0x52402180448097 0x12c042804381ca) (w 0xa401a803d000e 0x19400b8380800f 0x6408f823d035e 0x5cc0a68584802f)) (q (w 0xebc2ed83bb02a2 0x18643c783810772 0x17c13c80e28053 0x2b201ec33b0632) (w 0x1b1a022c01908e6 0x3f405c806f06a2 0x164c1d28441092e 0x39436684670da6)))) (q (q (q (w 0x2c00680450336 0xe412c86f68097 0x2c09b8373007a 0xfc02580398032) (w 0x5c01a802903a2 0x1e5c0df4029800e 0xc6c0e382690022 0x1a4c28386c70016)) (q (w 0x46005803501ca 0x6407280f10391 0x71c0088039007b 0x1c00b80350052) (w 0x640728040800f 0x5e0ed80b68023 0x1a014c003000e 0x8201ac0030266))) (q (q (w 0x10940b980bf01aa 0x8600c80e50836 0x1b3402285930da5 0x61403b8021001a) (w 0xb8c1ba88bf0a5a 0x36005801d0036 0x6e00187cf0d91 0x4422b802d0a45)) (q (w 0x3434f80190056 0xd400e8029000e 0x36001804e800f 0x8f414b837301d9) (w 0xc36485c70032 0x6c01d400d801a 0x1e340068007001e 0xc00686990d92)))))))) (q (q (q (q (q (w 0x6bc0a28154801b 0x1b1401b8692801f 0xc840ef4011803a 0x10c024401b8d2e) (w 0x4446e83730036 0xf400280e5001e 0x5c003800d003a 0xc7409840058006)) (q (w 0x640038005021e 0x1e0018708800b 0x1b7a006c5070015 0xc34c400f8006) (w 0x5e00186f28023 0x3a200dc0030e1d 0x5c4005401d8046 0xa600186328043))) (q (q (w 0x2a001c0030281 0x45400c402b8066 0xce0ac8018805b 0x6201ac4250031) (w 0x62c00540378386 0x8c0c840398032 0x2e2dd800a8077 0x6201fc0ed0031)) (q (w 0x8c07f404181e6 0x5600a80188047 0x62021c1890031 0x11c00c40459276) (w 0x10c41f780d08033 0xf441386f6808f 0x46c023846308ce 0x57a01ec0050396)))) (q (q (q (w 0x47408f80390012 0x26002811b006e 0x10418981df0005 0x72001c017000a) (w 0x10242da814b0176 0x10cc00f84bb11ba 0xc8c23184310a5a 0x1fa00bc03d000a)) (q (w 0x7fc2a880010156 0x17e420d801502a6 0xf427e800d0042 0x10406e83130066) (w 0x1a8a000c03f000a 0xd7c01d82950026 0x145c05d81530b6a 0xcc01e83230bf2))) (q (q (w 0x1402080dd0626 0x541718022802b 0xf400b80e50002 0xcdc0fc80030012) (w 0x1418980410236 0x5600486968003 0x5442d80310db9 0x64001803d0002)) (q (w 0x9a000c0050236 0x44002811b0572 0xd41e340038012 0x1c1c481730836) (w 0x6c22b802f0862 0x2c29880130056 0x654014400781ca 0x1c007802d008a))))) (q (q (w 0x2400280110006 0x1a54083803c8007 0x2400080030c36 0x22fc5098024800f) (w 0x216c0cf81ad0062 0x401e800d05c6 0xc4402140018006 0x28001000e)) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h28 h30 h33 h42 h46 h56 h58 h60 h62 h64 h92 h94 h95 h106 h120 h126 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u61 := (R (R (R u62 (R (R (R Z3181 u30 30) u46 46) u58 58) 62) u64 64) u190 190)
  have u54 := (R (R (R u62 (R (R (R Z3184 u30 30) u46 46) u58 58) 62) u64 64) u190 190)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u53 := (R u61 (R u54 (R u37 Z2708 37) 54) 61)
  have u118 := (R u54 Z2753 54)
  have u59 := (R u61 (R u57 Z2919 57) 61)
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u125 := (R u61 Z3105 61)
  have u63 := (R u62 (R u61 (R u57 Z3106 57) 61) 62)
  have u45 := (R u62 (R u61 (R u57 Z3111 57) 61) 62)
  have u29 := (R u62 (R u61 (R u57 Z3112 57) 61) 62)
  have good : Claims4 f s2481023 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z869,(R u37 (R u7 Z1971 7) 37),Z3756⟩,⟨(R Z298 u69 69),(R Z1018 u92 92),(R (R Z2273 u106 106) u124 124),Z3968⟩,⟨Z496,Z1222,Z2650,(R Z4059 u29 29)⟩,⟨Z705,(R u101 (R u65 Z1692 65) 101),(R u120 Z3298 120),Z705⟩⟩,⟨⟨(R u65 Z63 65),Z897,Z2055,Z3902⟩,⟨(R u7 Z340 7),(R Z1075 u69 69),Z2414,Z3989⟩,⟨Z546,(R u121 Z1280 121),(R u120 Z2692 120),Z4094⟩,⟨Z764,(R Z1763 u106 106),Z3359,Z764⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z919,(R (R (R Z2194 u41 41) u59 59) u171 171),Z3923⟩,⟨(R u65 Z415 65),(R u7 Z1135 7),Z2471,Z4012⟩,⟨Z594,(R (R (R (R Z1364 u25 25) u28 28) u59 59) u155 155),(R u120 Z2892 120),Z4140⟩,⟨Z788,(R Z1843 u164 164),Z3469,Z788⟩⟩,⟨⟨Z186,Z966,(R u42 Z2234 42),Z3945⟩,⟨Z457,Z1187,(R Z2590 u118 118),Z4037⟩,⟨(R Z651 u69 69),(R (R Z1499 u95 95) u125 125),(R u121 Z2942 121),(R Z651 u69 69)⟩,⟨Z808,(R u101 Z1899 101),Z3641,Z808⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z877,(R u101 (R u71 Z1997 71) 101),Z3823⟩,⟨(R u7 Z311 7),(R Z1022 u92 92),(R u101 Z2317 101),Z3973⟩,⟨Z514,(R u120 Z1226 120),Z2657,Z4067⟩,⟨(R u7 Z719 7),Z1712,(R (R Z3313 u124 124) u126 126),(R u7 Z719 7)⟩⟩,⟨⟨(R u65 Z68 65),Z903,(R u121 Z2102 121),Z3906⟩,⟨(R u7 Z344 7),(R (R Z1097 u30 30) u150 150),Z2427,Z3994⟩,⟨Z557,(R (R (R (R Z1312 u25 25) u28 28) u58 58) u154 154),(R u62 (R u54 Z2770 54) 62),Z4107⟩,⟨Z770,(R Z1788 u33 33),Z3384,Z770⟩⟩,⟨⟨Z158,Z926,Z2219,Z3927⟩,⟨Z436,(R u7 Z1146 7),Z2486,Z4019⟩,⟨(R Z598 u92 92),Z1387,(R u120 (R Z2907 u118 118) 120),Z4147⟩,⟨Z795,Z1866,Z3524,Z795⟩⟩,⟨⟨Z247,Z976,(R u42 Z2238 42),Z3952⟩,⟨Z461,Z1199,Z2594,Z4042⟩,⟨Z679,(R (R Z1579 u29 29) u63 63),(R u121 Z2981 121),Z679⟩,⟨(R u1 Z814 1),(R u37 Z1906 37),Z3661,(R u1 Z814 1)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z881,Z2022,Z3868⟩,⟨(R u71 Z320 71),Z1051,(R (R Z2378 u106 106) u126 126),Z3980⟩,⟨Z523,(R u121 Z1265 121),Z2676,Z4072⟩,⟨(R u71 Z733 71),(R u42 Z1729 42),Z3321,(R u71 Z733 71)⟩⟩,⟨⟨Z87,Z907,(R (R (R (R u42 (R Z2138 u41 41) 42) u46 46) u58 58) u170 170),Z3910⟩,⟨(R u71 Z366 71),Z1114,(R (R (R Z2456 u46 46) u64 64) u176 176),(R Z4001 u29 29)⟩,⟨(R (R Z572 u28 28) u140 140),(R (R Z1336 u92 92) u94 94),Z2806,Z4116⟩,⟨Z775,Z1817,Z3390,Z775⟩⟩,⟨⟨Z178,Z947,Z2223,(R Z3937 u63 63)⟩,⟨Z446,(R u71 Z1161 71),(R u121 Z2523 121),Z4024⟩,⟨Z628,(R Z1391 u92 92),(R u120 (R Z2911 u118 118) 120),(R Z4157 u63 63)⟩,⟨Z799,Z1870,Z3550,Z799⟩⟩,⟨⟨Z285,(R (R Z994 u28 28) u148 148),(R u60 Z2242 60),(R Z3959 u63 63)⟩,⟨Z477,Z1210,Z2641,(R Z4049 u63 63)⟩,⟨Z689,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u121 Z3039 121),Z689⟩,⟨(R u65 Z845 65),(R u101 Z1932 101),Z3668,(R u65 Z845 65)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z891,(R u120 Z2049 120),Z3898⟩,⟨(R u71 Z330 71),Z1060,Z2389,Z3984⟩,⟨Z538,(R u121 Z1274 121),Z2683,Z4080⟩,⟨(R u71 Z746 71),Z1751,Z3327,(R u71 Z746 71)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z911,(R (R (R (R u42 Z2143 42) u46 46) u58 58) u170 170),Z3916⟩,⟨Z386,(R (R Z1127 u94 94) u118 118),Z2463,Z4007⟩,⟨Z579,(R (R Z1340 u92 92) u94 94),(R u120 Z2837 120),Z4122⟩,⟨Z779,Z1831,Z3424,Z779⟩⟩,⟨⟨Z182,Z954,(R u42 Z2227 42),Z3941⟩,⟨(R u42 Z453 42),(R u71 Z1174 71),(R u54 Z2560 54),Z4029⟩,⟨Z637,(R (R (R Z1495 u94 94) u95 95) u125 125),(R u121 Z2934 121),Z637⟩,⟨Z803,(R u101 Z1891 101),Z3611,Z803⟩⟩,⟨⟨Z290,Z999,Z2258,Z3963⟩,⟨(R Z488 u106 106),(R u120 Z1217 120),Z2645,(R Z4054 u29 29)⟩,⟨(R Z701 u94 94),(R (R (R Z1654 u92 92) u94 94) u95 95),(R (R Z3259 u95 95) u125 125),(R Z701 u94 94)⟩,⟨Z864,(R u101 Z1940 101),Z3694,Z864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z873,(R u37 (R u7 Z1973 7) 37),Z3757⟩,⟨(R u7 Z303 7),Z1019,(R (R Z2275 u106 106) u124 124),Z3969⟩,⟨Z499,(R u120 Z1223 120),Z2651,(R Z4060 u29 29)⟩,⟨(R u7 Z710 7),(R u101 (R u65 Z1698 65) 101),(R u120 Z3299 120),(R u7 Z710 7)⟩⟩,⟨⟨(R u65 Z64 65),Z899,(R u120 Z2056 120),Z3903⟩,⟨(R u7 Z341 7),Z1076,Z2415,Z3991⟩,⟨Z547,Z1288,(R Z2697 u124 124),(R Z4102 u63 63)⟩,⟨Z765,Z1765,Z3372,Z765⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z921,(R (R Z2195 u59 59) u171 171),Z3924⟩,⟨(R u65 Z418 65),(R u7 Z1137 7),Z2480,(R Z4016 u63 63)⟩,⟨(R Z595 u92 92),(R (R (R (R Z1365 u25 25) u28 28) u59 59) u155 155),(R u120 Z2893 120),Z4141⟩,⟨Z790,Z1845,Z3471,Z790⟩⟩,⟨⟨Z187,Z969,(R u60 (R u42 Z2235 42) 60),Z3947⟩,⟨(R u42 Z458 42),Z1193,Z2591,Z4038⟩,⟨Z652,Z1558,(R u121 Z2943 121),Z652⟩,⟨Z809,(R u101 Z1901 101),Z3644,Z809⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z878,(R u101 (R u71 Z1999 71) 101),Z3824⟩,⟨(R u7 Z312 7),Z1023,Z2359,Z3974⟩,⟨Z515,(R u120 Z1227 120),(R u60 Z2662 60),Z4068⟩,⟨(R u7 Z722 7),(R u42 Z1723 42),Z3317,(R u7 Z722 7)⟩⟩,⟨⟨(R u65 Z69 65),Z904,(R u121 Z2106 121),(R Z3907 u29 29)⟩,⟨(R u71 Z363 71),Z1103,Z2430,(R Z3998 u63 63)⟩,⟨(R (R Z569 u28 28) u140 140),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R u62 (R u54 Z2771 54) 62),Z4108⟩,⟨Z771,Z1799,Z3385,Z771⟩⟩,⟨⟨Z161,Z942,Z2220,Z3928⟩,⟨Z440,(R u7 Z1148 7),Z2487,Z4021⟩,⟨Z599,(R (R Z1388 u92 92) u95 95),(R u120 (R Z2908 u118 118) 120),Z4148⟩,⟨Z796,Z1867,Z3525,Z796⟩⟩,⟨⟨(R Z269 u5 5),Z982,(R u60 (R u42 Z2239 42) 60),Z3953⟩,⟨Z467,(R Z1205 u56 56),(R (R (R Z2615 u49 49) u59 59) u179 179),Z4043⟩,⟨Z680,Z1606,(R u121 Z3036 121),Z680⟩,⟨(R (R (R Z833 u25 25) u49 49) u145 145),(R u54 (R u37 Z1908 37) 54),Z3663,(R (R (R Z833 u25 25) u49 49) u145 145)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z882,Z2029,Z3895⟩,⟨(R u71 Z321 71),Z1053,(R (R Z2380 u106 106) u126 126),Z3981⟩,⟨Z525,(R u121 Z1268 121),Z2677,Z4073⟩,⟨(R u71 Z736 71),(R u42 Z1732 42),Z3322,(R u71 Z736 71)⟩⟩,⟨⟨Z88,Z908,(R (R (R (R u42 (R Z2140 u41 41) 42) u46 46) u58 58) u170 170),Z3912⟩,⟨(R u71 Z367 71),(R Z1123 u94 94),(R (R (R Z2458 u46 46) u64 64) u176 176),Z4002⟩,⟨Z574,(R (R Z1337 u92 92) u94 94),(R (R (R Z2830 u53 53) u56 56) u63 63),Z4118⟩,⟨Z776,Z1818,Z3413,Z776⟩⟩,⟨⟨Z179,Z948,(R u42 Z2224 42),(R Z3938 u63 63)⟩,⟨(R u42 Z447 42),(R u71 Z1165 71),(R u121 Z2525 121),Z4026⟩,⟨Z631,(R (R Z1392 u92 92) u95 95),(R u121 Z2930 121),(R Z4161 u63 63)⟩,⟨Z800,(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u45 45) u53 53),Z3608,Z800⟩⟩,⟨⟨Z287,(R (R Z995 u28 28) u148 148),(R u60 Z2243 60),Z3960⟩,⟨Z478,(R u120 Z1212 120),Z2642,(R Z4050 u29 29)⟩,⟨Z693,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u121 Z3040 121),Z693⟩,⟨(R u65 Z849 65),(R u101 Z1933 101),Z3670,(R u65 Z849 65)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z892,(R u120 Z2051 120),Z3899⟩,⟨(R u71 (R Z333 u69 69) 71),Z1064,(R (R Z2406 u45 45) u63 63),Z3986⟩,⟨Z540,(R u121 Z1276 121),(R u120 Z2685 120),Z4088⟩,⟨(R Z754 u95 95),Z1754,Z3328,(R Z754 u95 95)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z913,Z2170,Z3918⟩,⟨Z387,(R (R Z1128 u94 94) u118 118),Z2464,Z4009⟩,⟨Z581,Z1341,(R u120 Z2841 120),Z4123⟩,⟨Z780,Z1834,Z3427,Z780⟩⟩,⟨⟨Z183,Z958,(R u60 Z2229 60),Z3942⟩,⟨Z454,Z1182,(R (R (R Z2565 u49 49) u58 58) u178 178),(R Z4033 u63 63)⟩,⟨Z641,(R (R (R Z1496 u94 94) u95 95) u125 125),(R u121 Z2936 121),Z641⟩,⟨Z804,(R u101 Z1892 101),Z3613,Z804⟩⟩,⟨⟨Z293,Z1000,Z2267,(R Z3964 u29 29)⟩,⟨(R Z490 u106 106),Z1219,Z2646,(R Z4055 u29 29)⟩,⟨(R Z702 u94 94),(R (R (R Z1655 u92 92) u94 94) u95 95),(R (R Z3260 u95 95) u125 125),(R Z702 u94 94)⟩,⟨Z865,(R Z1957 u118 118),Z3696,Z865⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z875,(R u37 (R u7 Z1974 7) 37),Z3810⟩,⟨(R u7 Z304 7),(R Z1020 u92 92),(R u101 Z2304 101),Z3970⟩,⟨Z503,(R u120 Z1224 120),(R u60 Z2655 60),(R (R Z4064 u29 29) u63 63)⟩,⟨(R u7 Z713 7),(R u101 (R u65 Z1703 65) 101),Z3300,(R u7 Z713 7)⟩⟩,⟨⟨(R u65 Z65 65),Z901,(R u120 Z2057 120),Z3904⟩,⟨(R u7 Z342 7),(R u54 Z1080 54),Z2418,Z3992⟩,⟨Z548,(R (R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58) u154 154),(R u101 Z2742 101),Z4104⟩,⟨Z768,Z1773,Z3380,Z768⟩⟩,⟨⟨Z141,Z922,Z2217,Z3925⟩,⟨(R u65 Z421 65),(R u7 Z1139 7),Z2484,Z4017⟩,⟨(R Z596 u92 92),(R (R (R Z1366 u28 28) u59 59) u155 155),(R u120 Z2903 120),Z4142⟩,⟨Z791,Z1853,Z3488,Z791⟩⟩,⟨⟨Z188,Z970,(R u42 Z2236 42),Z3948⟩,⟨(R u42 Z459 42),Z1194,(R Z2592 u118 118),Z4039⟩,⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z1559,(R u121 Z2944 121),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z810,(R u101 (R Z1904 u69 69) 101),Z3645,Z810⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z879,(R u101 (R u71 Z2000 71) 101),Z3854⟩,⟨(R u7 (R Z317 u5 5) 7),(R (R (R Z1047 u5 5) u29 29) u53 53),Z2370,Z3975⟩,⟨Z520,(R u120 Z1228 120),(R u60 Z2667 60),Z4069⟩,⟨(R u7 Z723 7),(R u42 Z1726 42),Z3318,(R u7 Z723 7)⟩⟩,⟨⟨(R u65 Z70 65),Z905,(R u121 Z2109 121),(R Z3908 u29 29)⟩,⟨(R u71 Z364 71),Z1105,Z2432,Z3999⟩,⟨(R (R Z570 u28 28) u140 140),Z1334,(R u62 (R u54 Z2773 54) 62),Z4109⟩,⟨Z772,Z1813,Z3386,Z772⟩⟩,⟨⟨Z163,Z944,Z2221,Z3929⟩,⟨Z443,(R u7 Z1149 7),(R u121 Z2516 121),Z4022⟩,⟨(R (R (R Z623 u5 5) u29 29) u45 45),(R (R Z1389 u92 92) u95 95),(R u120 (R Z2909 u118 118) 120),(R Z4152 u63 63)⟩,⟨Z797,Z1868,Z3545,Z797⟩⟩,⟨⟨(R Z270 u5 5),(R (R Z991 u28 28) u148 148),(R u60 Z2240 60),Z3954⟩,⟨Z469,(R Z1206 u56 56),(R (R (R Z2616 u49 49) u59 59) u179 179),Z4044⟩,⟨Z682,Z1614,(R u121 Z3037 121),Z682⟩,⟨(R u65 Z840 65),(R u37 Z1909 37),Z3665,(R u65 Z840 65)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z884,(R Z2034 u56 56),Z3896⟩,⟨(R u71 Z327 71),Z1054,(R (R Z2381 u106 106) u126 126),Z3982⟩,⟨Z529,(R u121 Z1270 121),(R u120 Z2679 120),Z4074⟩,⟨(R u71 Z740 71),(R Z1735 u33 33),Z3323,(R u71 Z740 71)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z909,(R (R (R u42 (R Z2141 u41 41) 42) u58 58) u170 170),Z3914⟩,⟨(R u71 Z368 71),(R (R Z1124 u94 94) u118 118),(R (R Z2460 u64 64) u176 176),Z4004⟩,⟨Z576,(R Z1338 u92 92),(R u120 Z2833 120),Z4119⟩,⟨Z777,Z1819,Z3415,Z777⟩⟩,⟨⟨Z180,Z950,(R u42 Z2225 42),Z3939⟩,⟨(R u42 Z450 42),(R u71 Z1167 71),(R u121 Z2529 121),Z4027⟩,⟨Z632,(R Z1393 u95 95),(R u121 Z2932 121),Z632⟩,⟨Z801,(R u101 Z1889 101),Z3609,Z801⟩⟩,⟨⟨Z288,(R (R Z996 u28 28) u148 148),Z2254,Z3961⟩,⟨Z480,Z1213,Z2643,(R Z4052 u29 29)⟩,⟨Z696,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u121 Z3041 121),Z696⟩,⟨(R u65 Z856 65),(R u101 Z1936 101),Z3689,(R u65 Z856 65)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z894,(R u120 Z2053 120),Z3900⟩,⟨Z334,Z1067,(R (R Z2408 u45 45) u63 63),Z3987⟩,⟨Z541,(R u121 Z1277 121),(R u120 Z2686 120),Z4090⟩,⟨Z758,Z1757,Z3352,Z758⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z917,(R (R (R Z2191 u41 41) u59 59) u171 171),Z3919⟩,⟨(R u1 Z389 1),Z1129,Z2465,Z4010⟩,⟨Z583,Z1358,Z2843,(R Z4130 u63 63)⟩,⟨Z785,(R Z1839 u164 164),Z3430,Z785⟩⟩,⟨⟨Z184,Z961,(R u60 Z2231 60),Z3943⟩,⟨(R u42 Z455 42),Z1183,(R Z2588 u118 118),(R Z4034 u29 29)⟩,⟨Z644,(R (R (R Z1497 u94 94) u95 95) u125 125),(R u121 Z2937 121),Z644⟩,⟨Z806,(R u101 Z1895 101),Z3632,Z806⟩⟩,⟨⟨(R Z295 u69 69),Z1006,(R (R Z2270 u106 106) u124 124),Z3965⟩,⟨Z493,Z1220,Z2647,(R Z4057 u29 29)⟩,⟨(R Z703 u94 94),(R (R Z1656 u94 94) u95 95),(R (R Z3261 u95 95) u125 125),(R Z703 u94 94)⟩,⟨Z866,Z1958,Z3752,Z866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z876,(R u101 (R u71 Z1988 71) 101),Z3821⟩,⟨(R u7 Z305 7),(R Z1021 u92 92),(R u101 Z2311 101),Z3972⟩,⟨Z512,Z1225,(R u60 Z2656 60),Z4066⟩,⟨(R u7 Z714 7),(R u101 (R u65 Z1704 65) 101),(R u120 Z3310 120),(R u7 Z714 7)⟩⟩,⟨⟨(R u65 Z66 65),Z902,Z2059,Z3905⟩,⟨(R u7 Z343 7),(R u54 Z1089 54),Z2420,Z3993⟩,⟨Z551,(R (R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58) u154 154),(R (R Z2748 u118 118) u125 125),Z4106⟩,⟨Z769,(R Z1787 u33 33),Z3382,Z769⟩⟩,⟨⟨Z155,Z924,Z2218,Z3926⟩,⟨(R u65 Z424 65),(R u7 Z1143 7),Z2485,(R Z4018 u29 29)⟩,⟨(R Z597 u92 92),Z1381,(R u120 (R Z2906 u118 118) 120),(R Z4146 u63 63)⟩,⟨Z794,Z1865,Z3505,Z794⟩⟩,⟨⟨Z189,Z971,(R u60 (R u42 Z2237 42) 60),Z3950⟩,⟨(R u42 Z460 42),Z1196,(R Z2593 u118 118),Z4040⟩,⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R (R Z1577 u29 29) u63 63),(R (R u121 Z2945 121) u125 125),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z811,Z1905,Z3651,Z811⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z880,Z2011,Z3866⟩,⟨(R u71 Z319 71),Z1050,(R (R Z2376 u106 106) u126 126),(R Z3979 u63 63)⟩,⟨Z522,Z1229,(R u120 Z2674 120),Z4071⟩,⟨(R u7 Z725 7),(R u42 Z1727 42),Z3319,(R u7 Z725 7)⟩⟩,⟨⟨(R u65 Z71 65),Z906,(R Z2112 u106 106),Z3909⟩,⟨(R u71 Z365 71),Z1108,Z2435,Z4000⟩,⟨(R (R Z571 u28 28) u140 140),(R (R Z1335 u92 92) u94 94),(R (R u54 (R Z2776 u53 53) 54) u56 56),(R Z4113 u63 63)⟩,⟨Z774,Z1814,Z3388,Z774⟩⟩,⟨⟨Z164,Z945,Z2222,Z3930⟩,⟨(R u42 Z444 42),(R u71 Z1158 71),(R u121 Z2519 121),Z4023⟩,⟨Z626,(R (R Z1390 u92 92) u95 95),(R u120 Z2910 120),Z4153⟩,⟨Z798,Z1869,Z3546,Z798⟩⟩,⟨⟨Z284,(R (R Z992 u28 28) u148 148),Z2241,Z3955⟩,⟨Z472,Z1209,(R (R (R Z2618 u49 49) u59 59) u179 179),Z4045⟩,⟨Z687,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u121 Z3038 121),Z687⟩,⟨(R u65 Z843 65),(R u54 (R u37 Z1911 37) 54),Z3666,(R u65 Z843 65)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z887,Z2048,Z3897⟩,⟨(R u71 Z328 71),Z1058,Z2382,(R Z3983 u29 29)⟩,⟨Z535,(R u121 Z1271 121),(R u120 Z2680 120),(R Z4078 u63 63)⟩,⟨(R u71 Z742 71),Z1750,Z3324,(R u71 Z742 71)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z910,(R (R (R (R u42 (R Z2142 u41 41) 42) u46 46) u58 58) u170 170),Z3915⟩,⟨(R u71 Z370 71),(R (R Z1126 u94 94) u118 118),(R (R (R Z2461 u46 46) u64 64) u176 176),Z4005⟩,⟨Z577,(R Z1339 u94 94),(R u120 Z2834 120),Z4121⟩,⟨Z778,Z1822,Z3417,Z778⟩⟩,⟨⟨Z181,Z952,(R u60 (R u42 Z2226 42) 60),Z3940⟩,⟨Z452,(R u71 Z1171 71),Z2541,Z4028⟩,⟨Z635,Z1490,(R u121 Z2933 121),Z635⟩,⟨Z802,(R u101 Z1890 101),Z3610,Z802⟩⟩,⟨⟨Z289,Z997,Z2256,Z3962⟩,⟨Z483,(R u120 Z1215 120),Z2644,(R Z4053 u29 29)⟩,⟨(R Z699 u94 94),(R (R (R Z1653 u92 92) u94 94) u95 95),(R Z3258 u125 125),(R Z699 u94 94)⟩,⟨Z859,(R u101 Z1938 101),Z3690,Z859⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z895,(R u120 Z2054 120),Z3901⟩,⟨(R u7 Z339 7),(R Z1072 u69 69),Z2411,Z3988⟩,⟨Z545,(R u121 Z1279 121),Z2689,Z4092⟩,⟨Z761,(R Z1760 u106 106),Z3353,Z761⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z918,(R (R (R Z2193 u41 41) u59 59) u171 171),Z3920⟩,⟨(R (R (R Z410 u25 25) u41 41) u137 137),(R u7 Z1132 7),Z2470,Z4011⟩,⟨(R Z593 u92 92),(R (R (R (R Z1363 u25 25) u28 28) u59 59) u155 155),Z2850,(R Z4131 u63 63)⟩,⟨Z787,(R Z1842 u164 164),Z3449,Z787⟩⟩,⟨⟨Z185,Z964,Z2232,(R Z3944 u29 29)⟩,⟨(R u42 Z456 42),Z1184,(R Z2589 u118 118),Z4035⟩,⟨(R Z647 u69 69),(R (R Z1498 u94 94) u125 125),(R u121 Z2938 121),(R Z647 u69 69)⟩,⟨Z807,(R u101 Z1898 101),Z3635,Z807⟩⟩,⟨⟨(R Z296 u69 69),(R Z1017 u92 92),(R (R Z2272 u106 106) u124 124),Z3967⟩,⟨Z494,(R u120 Z1221 120),(R u60 Z2649 60),(R Z4058 u29 29)⟩,⟨(R Z704 u94 94),(R (R Z1657 u92 92) u95 95),(R (R Z3263 u95 95) u125 125),(R Z704 u94 94)⟩,⟨Z868,(R u37 (R u7 Z1962 7) 37),Z3754,Z868⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
