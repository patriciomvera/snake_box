import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s2295017 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 138554572243056) (lf 286725) (lf 286725)) (lf 1450033) (lf 9298167940976811344076) (lf 3342663)) (node (lf 1543675923) (lf 1040443) (lf 136905372803273) (lf 3424627)) (node (lf 120409073885339) (lf 14027432133) (lf 13577312605488510795824) (lf 131951596797976)) (node (lf 1368227) (lf 136903762043093) (lf 3522821) (lf 12885549120))) (node (node (lf 1237127) (lf 132503030833321) (lf 140202699612319) (lf 3375445)) (node (lf 1946329093) (lf 1613893) (lf 7584194667) (lf 3408255)) (node (lf 253975) (lf 1712209) (lf 16711876792) (lf 131951865233436)) (node (lf 127004935774371) (lf 136904298930329) (lf 3178773) (lf 16912449603))) (node (node (lf 24740957888517) (lf 20804059158) (lf 123710025212121) (lf 3375457)) (node (lf 5838725143) (lf 1035941177416278150) (lf 139104127639725) (lf 13422878792)) (node (lf 53328528777241) (lf 8855378520966094717072) (lf 208915598884972) (lf 2031784)) (node (lf 10994736881380318601250) (lf 1810525) (lf 3211559) (lf 15436734566))) (node (node (lf 1187857) (lf 139101174472891) (lf 23891312676) (lf 3506535)) (node (lf 84122774184073) (lf 8560262142083443769480) (lf 140203907735783) (lf 16912449543)) (node (lf 88521223381137) (lf 1531274456545656852) (lf 17114710238) (lf 139649520484396)) (node (lf 8707709976289488486564) (lf 123709890978005) (lf 3506487) (lf 123159664394326)))) (node (node (node (node (lf 1409359877) (lf 139654889193596) (lf 1409359877) (lf 1409359877)) (lf 62126769446957) (lf 53332690034775) (lf 3457353)) (node (lf 15944596496403) (lf 1581121) (lf 1117024664621465800) (lf 3449251)) (node (lf 51129505521685) (lf 15906480325) (lf 132506789224625) (lf 11275567132)) (node (lf 3020202019) (lf 123709622509721) (lf 3227913) (lf 123158187999296))) (node (node (lf 40133852209157) (lf 106114751733905) (lf 9371950412022486253726) (lf 3490133)) (node (lf 117108525703317) (lf 5704884293) (lf 7315742765) (lf 10201653272)) (node (lf 10805829783) (lf 62127843385361) (lf 8523849851) (lf 11544100908)) (node (lf 128105521225897) (lf 6376104027) (lf 3408153) (lf 117661166649416))) (node (node (lf 112710479126669) (lf 136901614182553) (lf 1013431976714764496) (lf 3514795)) (node (lf 963857191877664902) (lf 40136939708425) (lf 139104127393965) (lf 14227767303)) (node (lf 35736342700049) (lf 5704933395) (lf 139104127525053) (lf 105564659515436)) (node (lf 129205167038635) (lf 68725718605909) (lf 3391789) (lf 2031823))) (node (node (lf 2214731785) (lf 106115557073053) (lf 61029808136231) (lf 3244399)) (node (lf 119307817394313) (lf 1925325) (lf 131407411994799) (lf 85772107743256)) (node (lf 123705863938193) (lf 118761551593620) (lf 3195139) (lf 12482895930)) (node (lf 3288719399) (lf 121510733455517) (lf 3350935) (lf 138552827412566)))) (node (node (node (lf 2483200005) (lf 97318524526761) (lf 69825498701855) (lf 3244363)) (node (lf 46731190509587) (lf 106115490054320) (lf 7449976939) (lf 3391869)) (node (lf 10478164982626875768844) (lf 663631) (lf 1085498367919390896) (lf 10469531676)) (node (lf 3020201989) (lf 123709622493385) (lf 3162383) (lf 138551351017536))) (node (node (lf 92919001391241) (lf 7084346957107568115856) (lf 53332689952801) (lf 3424599)) (node (lf 1237015) (lf 13691846853) (lf 7584194605) (lf 11543085063)) (node (lf 1318945) (lf 101553901350691461298487312) (lf 8523833451) (lf 13423149128)) (node (lf 8560118005452542083208) (lf 6376087579) (lf 3522841) (lf 16644636744))) (node (node (lf 1187975) (lf 1531963) (lf 1013430876934635680) (lf 3424613)) (node (lf 13745439023113) (lf 1477220814650114056) (lf 62129856929895) (lf 15033171975)) (node (lf 87046200935750735069642768) (lf 1744981) (lf 139104060407996) (lf 13892943916)) (node (lf 1417261) (lf 68725987057749) (lf 3391797) (lf 17047347326))) (node (node (lf 5436088337) (lf 864795044787617948) (lf 1612349146650951718) (lf 3408241)) (node (lf 7969822190145161560200) (lf 1679437) (lf 9372026984762365821102) (lf 105563317338136)) (node (lf 123708011454617) (lf 1540282755446358038) (lf 3285391) (lf 123157785346106)) (node (lf 385063) (lf 123709890928797) (lf 3473729) (lf 16644833376)))) (node (node (node (lf 188423) (lf 132503030849705) (lf 140202833862875) (lf 3178833)) (node (lf 46731190542357) (lf 869298094524989600) (lf 1941739) (lf 3506557)) (node (lf 270367) (lf 1712335) (lf 24831279186) (lf 116558702215196)) (node (lf 1368103) (lf 119311307448473) (lf 3293455) (lf 15033172035))) (node (node (lf 900803498022609030) (lf 20669825044) (lf 1585320401457348640) (lf 3359067)) (node (lf 47830836387863) (lf 98530627489893313900199942) (lf 8389500973) (lf 12885426183)) (node (lf 53328528793625) (lf 123709085524113) (lf 8255135803) (lf 14362673238)) (node (lf 32438613270563) (lf 14967087323) (lf 3490077) (lf 14228774996))) (node (node (lf 1433735) (lf 103366643761306) (lf 15705358498) (lf 3359079)) (node (lf 1261021641035644936) (lf 8560262142083443769540) (lf 69826572574767) (lf 16107044871)) (node (lf 123705863954589) (lf 1531274456545771588) (lf 1720444884832075870) (lf 126455380754476)) (node (lf 11068532859376786243596) (lf 68725987057693) (lf 3522869) (lf 131955623329876))) (node (node (lf 11879587985) (lf 532511) (lf 132506789404841) (lf 3506545)) (node (lf 10404368998033204142098) (lf 6241755205) (lf 62129856716849) (lf 116558433779736)) (node (lf 2617548835) (lf 122060287959238) (lf 3416479) (lf 138550948364346)) (node (lf 11745452199) (lf 139103053717709) (lf 3178821) (lf 16644882534))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 139654083887216) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 35737416622125) (lf 8265136760400524181660) (lf 3375433)) (node (lf 5570207763) (lf 1040431) (lf 136905372803241) (lf 3506547)) (node (lf 102265185861787) (lf 14832771277) (lf 1657386792661942320) (lf 16644243480)) (node (lf 1400995) (lf 119311441764505) (lf 3547567) (lf 13893107776))) (node (node (lf 1368199) (lf 106114751766673) (lf 140202699579551) (lf 3391829)) (node (lf 5704491029) (lf 5167980613) (lf 68727060930667) (lf 3441023)) (node (lf 6375596055) (lf 62128917192781) (lf 136904768684216) (lf 16644276252)) (node (lf 127005338443943) (lf 136903761928345) (lf 3211543) (lf 17046683715))) (node (node (lf 42334217805837) (lf 106115288604825) (lf 123710025212113) (lf 3408225)) (node (lf 84023517438318590189256710) (lf 1035945575865442438) (lf 139104396091597) (lf 1695751)) (node (lf 35736342732817) (lf 8855446076609906966672) (lf 208915598884956) (lf 16912810108)) (node (lf 96218878664867) (lf 53332555817045) (lf 3309863) (lf 16107044943))) (node (node (lf 1140957193) (lf 103916399599773) (lf 195720318058532) (lf 3539303)) (node (lf 101715094462613) (lf 8560262142083443753096) (lf 132507192058031) (lf 16912539772)) (node (lf 106113677893785) (lf 120960776315076) (lf 17114710238) (lf 105565599039546)) (node (lf 8707655931444491223180) (lf 139103322218715) (lf 3522871) (lf 126458199326806)))) (node (node (node (lf 2483101701) (lf 62126769446929) (lf 69825498701915) (lf 3490121)) (node (lf 1677893651) (lf 4362477601) (lf 1080992019110232232) (lf 3187075)) (node (lf 10478164982626875818004) (lf 13758931085) (lf 1085498367919587536) (lf 94568469331996)) (node (lf 303139) (lf 136903762043081) (lf 3326217) (lf 126456722931776))) (node (node (lf 40133852274697) (lf 132504104607913) (lf 1843297) (lf 3539285)) (node (lf 10470228117) (lf 5704818693) (lf 68726792478765) (lf 10469212167)) (node (lf 14966595743) (lf 62128917192721) (lf 8389615723) (lf 12483625018)) (node (lf 6789194545579406164104) (lf 6241869907) (lf 3424537) (lf 123158724870216))) (node (node (lf 112711552966797) (lf 105565532782744) (lf 1013431976714764448) (lf 3539297)) (node (lf 117658348609670) (lf 44535120453641) (lf 1135039063399416012) (lf 14228185172)) (node (lf 53328528744465) (lf 6107619411) (lf 16980476124) (lf 11543273516)) (node (lf 102816082649251) (lf 51133398294557) (lf 3457325) (lf 16912449615))) (node (node (lf 3288473609) (lf 139101174472877) (lf 196819964190790) (lf 3285391)) (node (lf 7969822190145161576596) (lf 1794255) (lf 140203773485231) (lf 11275534360)) (node (lf 123708011454621) (lf 120960574849172) (lf 3227907) (lf 13893058618)) (node (lf 401455) (lf 139103053766813) (lf 3375425) (lf 139652339056726)))) (node (node (node (lf 78582687194285503361908741) (lf 106114751783085) (lf 105785658228184424664121374) (lf 3260747)) (node (lf 5704425491) (lf 106115490054304) (lf 7449960491) (lf 3416479)) (node (lf 8117414157133615939732) (lf 647239) (lf 1085498367650955440) (lf 109961632350236)) (node (lf 303109) (lf 136904298930389) (lf 3211535) (lf 139650862661696))) (node (node (lf 110512261177481) (lf 20669825044) (lf 53332555735073) (lf 3473751)) (node (lf 1677910035) (lf 14228750533) (lf 68727060930637) (lf 11543830572)) (node (lf 18144022470681) (lf 132505178579145) (lf 8523833435) (lf 1376335)) (node (lf 8560118009301034123400) (lf 6107586587) (lf 3195163) (lf 138551887888456))) (node (node (lf 1302673) (lf 1414197357163397146) (lf 1925351) (lf 3457381)) (node (lf 18143619751945) (lf 1477224663142154248) (lf 69826572574827) (lf 15033491552)) (node (lf 87046201075363972919820304) (lf 51132995625029) (lf 139104060407996) (lf 116559775957036)) (node (lf 59926672416805) (lf 53332555767837) (lf 3424565) (lf 117661971955796))) (node (node (lf 5436219409) (lf 1135011022429847708) (lf 1071984270166769830) (lf 3441009)) (node (lf 1269787) (lf 5436448837) (lf 9372022478413690945710) (lf 10201096216)) (node (lf 123708011454609) (lf 1540278906820018198) (lf 3293443) (lf 126456320278586)) (node (lf 7449468967) (lf 139103322218701) (lf 3506497) (lf 138553498501216)))) (node (node (node (lf 319495) (lf 132504104607919) (lf 140202833862871) (lf 3342673)) (node (lf 1677893637) (lf 565315) (lf 16040943787) (lf 3539325)) (node (lf 6375612447) (lf 1695943) (lf 136904835801273) (lf 117658213859356)) (node (lf 6912532515) (lf 136903762026649) (lf 3326223) (lf 15435874371))) (node (node (lf 900812294115631238) (lf 20669825044) (lf 12986944728738600452128) (lf 3277151)) (node (lf 5838675991) (lf 98531217785703672605851654) (lf 68726792233005) (lf 12886007872)) (node (lf 53330676293663) (lf 132505178546321) (lf 2072701) (lf 15033761888)) (node (lf 58827831877675) (lf 14832853147) (lf 3522845) (lf 14362001487))) (node (node (lf 1433759) (lf 103366643761306) (lf 7315431461) (lf 3408231)) (node (lf 1261025489527685128) (lf 7969930299079227113608) (lf 110621361578709332567638062) (lf 16107233392)) (node (lf 106113677910169) (lf 1531274456545771540) (lf 17114710238) (lf 131952938975276)) (node (lf 97318390292621) (lf 68725718556749) (lf 3359031) (lf 16644735060))) (node (node (lf 14027071633) (lf 1040449) (lf 136904835915977) (lf 3539313)) (node (lf 10404369013426501156891) (lf 7315497029) (lf 62129722499121) (lf 117657945423896)) (node (lf 1306066984232058915) (lf 122060287959190) (lf 3449251) (lf 139650460008506)) (node (lf 16040452267) (lf 121510330736797) (lf 3227973) (lf 138553901154406))))) (node (node (node (node (node (lf 1335431) (lf 16913465468) (lf 1335431) (lf 1335431)) (lf 62126769446959) (lf 9298167940976811278492) (lf 3408201)) (node (lf 10109185061857406386195) (lf 1040415) (lf 132506789159081) (lf 3539315)) (node (lf 119857371906203) (lf 15906513101) (lf 1657386792527724592) (lf 138548666662936)) (node (lf 1351717) (lf 123709622509769) (lf 3178761) (lf 116561118134336))) (node (node (lf 1630343) (lf 132504104607917) (lf 8265145767599913156766) (lf 3424597)) (node (lf 5704425477) (lf 5704851525) (lf 62129722712109) (lf 3539327)) (node (lf 778271) (lf 62128917192777) (lf 136904768684216) (lf 138548935098396)) (node (lf 783718705347707014) (lf 8265118743802991411352) (lf 3277079) (lf 13422420040))) (node (node (lf 9887797121270329483268) (lf 136902151184553) (lf 123710025212065) (lf 3440993)) (node (lf 118208171548823) (lf 1646665) (lf 139104396091565) (lf 1105999)) (node (lf 53328528777233) (lf 5839167571) (lf 1711436586065690716) (lf 17047027838)) (node (lf 102816082665643) (lf 68725987057755) (lf 3244331) (lf 16107823216))) (node (node (lf 2214731789) (lf 139100906021037) (lf 195720318058532) (lf 3359083)) (node (lf 101715631349909) (lf 12175328519692063703106) (lf 140203907735727) (lf 17046683655)) (node (lf 123705863938201) (lf 990910679573102740) (lf 17114710238) (lf 12482797626)) (node (lf 8707709976289488437388) (lf 123709890977949) (lf 3359035) (lf 131955757547606)))) (node (node (node (lf 4630585349) (lf 11215908654132681342992) (lf 69825498701911) (lf 3539273)) (node (lf 46730922074131) (lf 175926222913568) (lf 1117020816129196200) (lf 3219847)) (node (lf 10478164982626875817996) (lf 15906611405) (lf 1085498367919587504) (lf 102265050841116)) (node (lf 3020201989) (lf 119311441666201) (lf 3178765) (lf 131954281152576))) (node (node (lf 9739988966106397196292) (lf 132503030800529) (lf 53332690051153) (lf 3359063)) (node (lf 14228324501) (lf 97926090784102505085681668) (lf 8389533805) (lf 1376263)) (node (lf 14966579355) (lf 101553310987325458780586000) (lf 8389615707) (lf 12886278208)) (node (lf 8560118009301034123428) (lf 6241869851) (lf 3473689) (lf 126457259802696))) (node (node (lf 112161729937549) (lf 136352328261784) (lf 1013431976714698912) (lf 3375461)) (node (lf 1253401) (lf 44535120437257) (lf 1080994218401956012) (lf 14362001415)) (node (lf 53330676293657) (lf 5839151123) (lf 16980476092) (lf 109962706092076)) (node (lf 129205167055019) (lf 68725718605853) (lf 3178801) (lf 16913129596))) (node (node (lf 5435957257) (lf 139101174472861) (lf 196819964190758) (lf 3309935)) (node (lf 7969822186296669536392) (lf 1925339) (lf 140203773452463) (lf 94568200896536)) (node (lf 106113677861009) (lf 1761367) (lf 3252619) (lf 116560715481146)) (node (lf 7449485359) (lf 123709890928845) (lf 3408193) (lf 126458870415456)))) (node (node (node (lf 1105927) (lf 132503030849709) (lf 105785658223678075989245982) (lf 3293515)) (node (lf 15944596496389) (lf 106115489988768) (lf 13355992209000642732074) (lf 3441021)) (node (lf 8117414157133615939724) (lf 778319) (lf 1085497268139327664) (lf 10469629980)) (node (lf 95119098552483) (lf 123709622493337) (lf 3244303) (lf 14227767363))) (node (node (lf 110512261243017) (lf 2523172) (lf 1585320401457348688) (lf 3490135)) (node (lf 47830433718291) (lf 1630279) (lf 68727060930605) (lf 12482723847)) (node (lf 53328528793629) (lf 132506252353741) (lf 8523833403) (lf 1695912)) (node (lf 8560118009301034107016) (lf 8255135771) (lf 3244315) (lf 139651399532616))) (node (node (lf 1433745) (lf 12617998506) (lf 1892515) (lf 3506533)) (node (lf 10330320810210796666888) (lf 1477224663142137864) (lf 69826572574823) (lf 15435874311)) (node (lf 88521357631641) (lf 51132995624981) (lf 139104060407996) (lf 117659287601196)) (node (lf 11068532859376786292772) (lf 68725987057741) (lf 3473717) (lf 123159530176596))) (node (node (lf 11879456905) (lf 532539) (lf 136905372803303) (lf 3457393)) (node (lf 32437539397651) (lf 6241787981) (lf 1974385) (lf 109961363914776)) (node (lf 8264866511433774596240) (lf 1540282755446259734) (lf 3326211) (lf 131953878499386)) (node (lf 909359) (lf 123709890863261) (lf 3522881) (lf 139653010145376)))) (node (node (node (lf 581639) (lf 106114751766697) (lf 140202833862815) (lf 3227987)) (node (lf 46730922074117) (lf 581699) (lf 1925291) (lf 3359103)) (node (lf 2080595991) (lf 1827023) (lf 16712007896) (lf 123155772080156)) (node (lf 6912598055) (lf 136904298930377) (lf 3358995) (lf 16107044931))) (node (node (lf 1155085) (lf 20669825044) (lf 1585320401457250336) (lf 3318163)) (node (lf 47830836371475) (lf 98531217821735768159698950) (lf 139104396091627) (lf 1105987)) (node (lf 18143888220177) (lf 132506252353681) (lf 68727732019293) (lf 15436415078)) (node (lf 10994520702001000833058) (lf 14967070875) (lf 3178785) (lf 15033172047))) (node (node (lf 1695903) (lf 106115557187757) (lf 23891640388) (lf 3424615)) (node (lf 1261025489527668744) (lf 8560226109437932765320) (lf 132507192090855) (lf 2031623)) (node (lf 123705863954585) (lf 1531270608053633044) (lf 2089198) (lf 16644407340)) (node (lf 130304812884139) (lf 68725718556701) (lf 3408183) (lf 138552693194836))) (node (node (lf 14027202705) (lf 483375) (lf 136904835915945) (lf 3359091)) (node (lf 10404369013426501148690) (lf 7315628109) (lf 1657386792662171728) (lf 123155503644696)) (node (lf 11208532131) (lf 118761685827734) (lf 3482023) (lf 12885450816)) (node (lf 16040452263) (lf 139103053717661) (lf 3211591) (lf 139653412798566))))) (node (node (node (node (node (lf 1327238) (lf 17047683198) (lf 1327238) (lf 1327238)) (lf 35737416605713) (lf 1826911) (lf 3424585)) (node (lf 1220629) (lf 11732696719620588290078) (lf 136904835670185) (lf 3252619)) (node (lf 1286173) (lf 14832738501) (lf 132507192074449) (lf 139648178307096)) (node (lf 3020202019) (lf 136904298930391) (lf 3211529) (lf 117660629778496))) (node (node (lf 1122313) (lf 132503030833297) (lf 9371954918371161129118) (lf 3473749)) (node (lf 83418980732527781374738436) (lf 4899512325) (lf 8389501035) (lf 10200743943)) (node (lf 10805829787) (lf 53331750363153) (lf 136904768684216) (lf 139648446742556)) (node (lf 1035923583015338118) (lf 9150562459341049888920) (lf 3375385) (lf 116561655005256))) (node (node (lf 95118293082253) (lf 136902151184537) (lf 123710025179297) (lf 3490145)) (node (lf 86871620378758) (lf 44535120453701) (lf 132507057627309) (lf 1695879)) (node (lf 53330676293661) (lf 6107603027) (lf 208915598770268) (lf 102266124582956)) (node (lf 102815948431523) (lf 53332555816989) (lf 3309867) (lf 2031695))) (node (node (lf 3288473613) (lf 139100906021021) (lf 1892455) (lf 3441003)) (node (lf 119309428007061) (lf 1794253) (lf 140203773485287) (lf 17046757502)) (node (lf 106113677893777) (lf 120960776315028) (lf 3162371) (lf 109963645616186)) (node (lf 1433647) (lf 139103053766869) (lf 3277119) (lf 16644751446)))) (node (node (node (lf 4630618117) (lf 11216124826914795126800) (lf 53332690001951) (lf 3195211)) (node (lf 1946329107) (lf 869298094524989600) (lf 1925227) (lf 3375485)) (node (lf 10478164980977407000588) (lf 1695823) (lf 8892402629997261095088) (lf 105563585773596)) (node (lf 368677) (lf 136903762043033) (lf 3195149) (lf 16644571200))) (node (node (lf 9740205138888510980100) (lf 132504104607889) (lf 53332690051105) (lf 3408215)) (node (lf 14228357269) (lf 117111747322053) (lf 7584194637) (lf 1376391)) (node (lf 14966579351) (lf 101553901283135817486237712) (lf 8389615675) (lf 1376323)) (node (lf 8560081976655523119240) (lf 8255168603) (lf 3490073) (lf 131954818023496))) (node (node (lf 9961593105864873607174) (lf 136351858360472) (lf 1013431976446263456) (lf 3391845)) (node (lf 18143619768341) (lf 1477224663142154308) (lf 1957999) (lf 14362402902)) (node (lf 53330676293649) (lf 102157552558725185994768402) (lf 16980345020) (lf 11543371820)) (node (lf 129205167022243) (lf 53332555767885) (lf 3375413) (lf 17046683727))) (node (node (lf 3288604689) (lf 139100905906333) (lf 196819494158374) (lf 3375473)) (node (lf 7969822190145161576584) (lf 128657491869900) (lf 8855513644349823500462) (lf 102264782405656)) (node (lf 123705863905425) (lf 1540282755446358086) (lf 3260675) (lf 117660227125306)) (node (lf 7449468971) (lf 139103322218709) (lf 3440961) (lf 131956428636256)))) (node (node (node (lf 73735) (lf 106114751783081) (lf 123710025195735) (lf 3342667)) (node (lf 1946361877) (lf 106115221553312) (lf 16040960235) (lf 3473789)) (node (lf 8117414157133615890572) (lf 909391) (lf 1007699) (lf 13892812828)) (node (lf 11544076450) (lf 136903762026697) (lf 3260687) (lf 14362001475))) (node (node (lf 756688309946753158) (lf 2523156) (lf 12986944728738600452128) (lf 3539287)) (node (lf 2080579607) (lf 56630687899719) (lf 8389501005) (lf 12483354682)) (node (lf 35736342749209) (lf 132506252353737) (lf 8255266875) (lf 14228455508)) (node (lf 1400875) (lf 104576584825608357357961242) (lf 3277083) (lf 14227767375))) (node (node (lf 1302663) (lf 12617998490) (lf 1925283) (lf 3539301)) (node (lf 1261025489527685140) (lf 128106595147973) (lf 62129856897071) (lf 15436144742)) (node (lf 106113677910173) (lf 46734814781461) (lf 2089087) (lf 123156845821996)) (node (lf 11068532859376786292748) (lf 53332555702301) (lf 3506485) (lf 126458065109076))) (node (node (lf 14026940553) (lf 532527) (lf 132506789404873) (lf 3482023)) (node (lf 50031738724379) (lf 7315529805) (lf 62129856946257) (lf 10201194520)) (node (lf 1335331) (lf 12617996332616565440534) (lf 3350935) (lf 16644522042)) (node (lf 16040468655) (lf 139103322218653) (lf 3547567) (lf 131956831289446)))) (node (node (node (lf 1122439) (lf 97318390276241) (lf 140202699612375) (lf 3277139)) (node (lf 5704458261) (lf 680003) (lf 1941613) (lf 3383707)) (node (lf 253979) (lf 1958095) (lf 16712007864) (lf 126454307012636)) (node (lf 10847144907794593103878) (lf 123709622395033) (lf 3522835) (lf 2031683))) (node (node (lf 24740957921293) (lf 319511) (lf 1585320401323032608) (lf 3342687)) (node (lf 5838659603) (lf 963883583378350214) (lf 132507057873069) (lf 13422362631)) (node (lf 35736342732825) (lf 8265082710607389065360) (lf 1711436586065690716) (lf 16107503728)) (node (lf 10994736874783114616866) (lf 122060556427418) (lf 3391779) (lf 15435874383))) (node (node (lf 927837191354318982) (lf 106115557187741) (lf 23891640356) (lf 3457383)) (node (lf 88520954929301) (lf 8560262138234951729288) (lf 140203907735787) (lf 2031751)) (node (lf 123708011454623) (lf 12544200348022960848916) (lf 2089182) (lf 138550008840236)) (node (lf 130304812884133) (lf 68725718491165) (lf 3473719) (lf 139652204838996))) (node (node (lf 7674638256168252833928) (lf 483359) (lf 128108608430249) (lf 3391859)) (node (lf 102815008792731) (lf 7315496973) (lf 1657386792662171696) (lf 126454038577176)) (node (lf 11476983971) (lf 123709622509781) (lf 3514795) (lf 109964048269376)) (node (lf 1071953480082866342) (lf 139103053652125) (lf 3227975) (lf 16644964464))))))
set_option maxRecDepth 524288 in
private def p2295017 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17dc2ec823693830d141ad49bf8dae001a4dec5130a2a0c3424b82ee9377106c1bc49b981461ba24dbc229119926d618f83190a2523460c7845e8c5318a446885469367150c28b835893630d141b949af864a14124d6c2370ba624942a149ab8162101c1bd49a9845a00cc0d949a7869610241b745678d16159c00145fb8d0e17ea4d2c131087d268e05d80d8934300d40d945898d0e1622171c3a3090e00d4171499f856e2306167836f0c5a180a318c8c10c612676261854a918f025c06a4691918e1a424cdc21d0521266641b868e932f08dc4cac85d06b5149e241852693270f642a146178c2e0b924c8c09f1315217e04f82328ba3217c2e8498f890223aa4c6c0db10660a324c5c5af01b9262605d80d58b5e03524c3c2450a4d16be2d786490bae08da1dfc3e7077d261619382d2930725e43128542930309d43bd497f868a0a941ae897d91a611724bdc3a3090e00d416f497987a20d6a4bbc51706b525d605b80b3106125ce152845c8ba3174411c49718c4a0d6a4b7c3870a4125b624184ad100525ae2a0881390e21412111c2b708dd084e111821300bd08361068813009d237622e865391ba194a4b4c64512b916c625685408b571a242d545838b0616c22c9c593009d08ce119886101b9259e15b846a92cb091c41d4963849220ea4b0c47b0a39257e1ce852092bb0c9421f495b87820d82308c61105c922b6456894a8c47217c3114959868a0d624abc42f01ad2556152846492a7053406b49518146253e1e9894a886f101c21b494d854a22ea4a5c2a506c12526104828c928f091c4a2c38f0a41250e04f835c8c27121428a457185ca15c430949418c9216ba419c8330b5524fe1118296927b006400d82409277053443e85409273027c11e462d8d3e18b22f3c16d0452090c14b45a18b2e19ac2f34079825601e402f40a78006029c2b3868b0b4124de26f84bd0a15086610c805e926b11540034933845e086c02f4931897a24be26182ee925b082c1958504925714a42a049298476249e4218540924b1a2434a4923868a0dc2490c2d100da0b3a48fc09f046d2096412846091c3139410c85128c4b1a542bfc6890c4915ee2e985d70af615fc34a862911c1243e10e890e923b071c12a41b7836e095248dc4d509f924661228917890e147a307c60f05c9245624f854a8b7315fc2dc49138836157a488c2810f25243e0ca81aa8ac315843e841cb83960952429c85304a9049e0938256921b0ff4485c2670a9d242612488c4920f120428e490591da0aca21dc3fd076309b42a743ad87620eb421d4903836605f40da490187a210fa444c8890cb123fe47d835c91fb21741ae48fb90ba08ea47cc3a311ef091c29048f5898a22d2479c26b0a9d0c1e18382b291e30e8c28e4555898a1552477c49f0782152a476c309060e152a475c39d0a3923a6270855c91cf08f42bcc5790ba121ce08380ae8af315e443948e58a5212e42a04839907211ba471c52f0a8523861af88df8a2e150a157c2af1185237633b869691b70e5c29148d98cae235e4328238855f0b8416f82af068523560b883a101dd234e32986770c4d23463248698919f0c6418d82e08b77160c2dd45cb8cee172a466c21700bd232e338864f8d26193a464c1b5036605f40cb48c78af2190c21f48c587462282461c2e105be0c0415948c18af6191245fc3d9022122f61d182470a4522ee1a2835c917313142a648b788360dea45ac26b0a9922ce1ee85448b671a342d945c98d261722458c6db000d22be36f8006915b10fc43ac8750c4515f62be8238915722ac10e82210f1922ae3a4822b0eb515f62ea857d0ca61182454c3c106c5229e40b85ec8d671acc00348a58746149a451c3971143121c293489f87460e643ed489d8492090c3c7489b8d961ee402f48998d76001a328c6890ca1225e35b8006912b15ec3128360912708ac0d9438d87460e343f348918456144a447c12d0209223618382b091170e0429048898d3e19ba443c04f05ca164c346860e880b0bb420248858726220e1f8836691030ff42a7487f880e157a43ec83f0519191e324864690f70e6c2914879887221de34888758d26190a439c5ed051921c641e867090df1a74337465d8d1219722f1c5830bc521b61e9814708711a7634f869c90d71964236486982020efa433c6890c6121962c185d890c70364430c5d110bf1a4c2d4467d8a32150c33e869f0d1d217642085d690b70f742a14859848e147a42bc67d0a312156115815b052d1616027802f0b221a2c2c24853838e001a2cdc6010aef013c2bb859a90a30f6421c484f831e08d20bfc17f034d2136398884b848a20d2424c38f0f51211e2a28845846e210e40d8694908315fc314483f8bda20f6349869090770e6c29048398c9a20de34f86588bb71a7c2ed48358906147a419c6890bdd20c6001804f0ad21a342c9456d800615ae2b6856a905f117c2ea882d8cee194a415c5790ba208da414c18f104f117c412c6530afa175411a45f58b0617d2411c3e707f20bba410c6930c45207e00182e50ad61a1c308481d87de152a40dc57b0ba5206629785408aeb000c2bb8574902f1a4c2e84815809e083c409c5910d1617320acc16902b2017a408c4e50ab9203e3b3876d054a0d62406c0bb06e5202e1f583ff05dd135e0ce84d708d90f5e19183d7087d) (q (ReplayFast.packedGroup 6 0x24a2521c483090e200452187b2956704a40634ab18c2a177a557c2b106c527be2258451083a27ba556c34b069a207a05ec8870c22103c2b680bd124521f643e85469557295c315486f8ab221bc27e4aa989d61572438c92b10e213fa553c5ab0c892a9625685469547133c2354aa1905a1a5c2a04a9f881a156254ec54110e213f254dc5411533210c11a45d38ba6247a54bc337073a1142546c34707922a342a14a958fda25bc3f1489587a2225429f4a938c12189a548c32b02962402547c27f04fa15ca44ac8950d292a3634a857f06b12a063de8a8095170d241ae434f869e215a544c4df0ab52a1e2558746950b129c2a04a838dca1e8c4434a818da21e644434a7f82920a3253ec139016e036a53dc311062a10d253cc311062e13f253bca2b14b6221a53ac91f0dd529ce0c58a6c94e313442354a6f829a0a32536c4af0942116c30b8575069202341ae4a6b8f9a0bba3dcc7b905dd29a626284c90f8a0bba533c4070ab5225e14282830b2505de0bb889694cb051421f40178032005c06d4a6386220c5c2814a6185ea0bcc1b04a5f86220c5421e4a5d86460f3c21a4a5986b60be41ae43b7868e03dc1e58a59076d296e14f829b06b9048e09b812301ad29661a383a906b5295e432891e82a716f40a94a55853e215a529c34910ad294639a82ee943702ec2068a1a949b189c4168a4c949f12bc3084a4d922a1172525c19308c12926152835c948f0a942be4a45831e08ea521c3251159290626a8558947f128422f4a3d868e0f0c1ad4a3b89a6128427f4a3990de13fa51bc455115d229e4538234946b133c2ae4a2f8fda28bc3f14a33902e08f2518c78305dd28be1a28a14945b175c42089429457006400b80d8945315e411b4a2784de154a494c92901ad28962ff82b9047211ac30a85d49447284c1684a218c9e181250fc65708c1122e233848a943b053409f871c94370d144a98371143318b42d34a17919613fa50ac09907a60d6a509c6050c9e1182508c3c3079e185a507c48113e9255e05d83450b9e175c31689411082255a506c6070ce5255e4f4895706b5282e15284608aab09ac2aa4a09881610444434a07869202cc2c84a058aba133c27f49eb870e27aa497c751125e1d6a501c34906b528061c5877e93ff27cc06e49fd870e14724fdc097046d27e6258895493ef11ec4fac38b0a3927ce30485ac93e31bfc22a866a938b09bc2a744938b5a182416841bf8646221a001c4930006171c0df49bd88ea147a4d5c24b0a4124a64d58438906714d442b483190fe27a22cdc3130b360af2365c2090a091b1e41980dc8d7b11d428e469f8e661cbc4184693867a1142346c2050946221a345c33d0a291a262bb863e8d0f08744e24685895a1cfa341c5470a820f341ef852b0c211a062b684b70c2119fe29789288cef1b4c00346758dc6001a335c6a9000d199e36580068ccb1b3c003465f8dce001a324c6af000d18f636080068c731b140034635802a001a307c025000d0c6e35e800682ff008c0bf42c386360b0a15fc31b057d0b0618d82c08bd31b1c00342bd86260af215dc31305750ae618982b8857b0a7415e42bb853a0aea15cc29d0571162e2f4858a85cb18f4172404f8c7a013a001c63d000515be335856e869f1a1c1a745ff8d0e17fa2fbc68d0c1d15a634685688b1f1a342c745818d161602042c5f70109004e2fb80128b3f1a242cf46078d12181a2cec6930b3905ee349817a8c3f192431a460b8c92182a30ec6770ce9185633b865e8c1319dc30445998d3e16621dbc69f076d164634f85908a331a0c28c45bf8d0a14622cfc6810a31167633f8518892b199c24a45998cca12521dbc639076d0d3e30e834e8b2b187c1a742e58c2a0b920bdc5bf02f502162cf80848b231674042404f8b32013a2c0c591009d15ce2ca804e8027160400940038ae6000a2b7c56f000526a64da89bc92eb00644ba4585802e161242ac24310a9235624289a889b7091c46a419f8036067a1a7c29f069d105618b84da865f0c441974413862a10521a1c31508250ab614d82ac805f005c017402d802e00b215ec01d05790aee00e82ba8573007415c432d86220cb2198c3110661030e00c80c280f30c7403c403b803e00ea01bc01f006d00e600f803886830c641a0433f86320cfa0fcc3190685032e01080ca818f008406340c9804203220bfc1f902fd13be18f84ee834b008c0d241a78046069a213c31d084d13c618f84f088530c742144425863a1092279c31f09e527be19c805e93db25dc2a149eb8836112a4f4c34513cf02ec1b845978b2e013a4d6c3dd1359279605d876e8ad315a400149e380e60832232c82d08c9179634f85e4844f10642af4215844e085402f49e1846e173c42bc69f10ad214e35d85b584c6214a2b5c69f068e215a07cc0f9000615ac2da49df880e0de24eec3b90abd25c64b885428cb31a7c32c846a924b125c2ad45d3924a174a4edc4df0ab92766181830d0a21275e24b855c93ab061422f4565880e133c2b245bd8b7a013a163c435058e0dba2dec5910d1616f24e9c4e70ab926b605189ac93a30c7418c844e939f135423645a18a52150a143c2870b42013a2cbc66b0b2d27361868400924b249447149cb8ee21dec206876e939311dc2708512938f04c414a486b8d3e21aa4e2c2430531270e41782388bb3) (ReplayFast.packedGroup 6 0xf9c1b3451b8a6615620dfc32b037d09c645d8a4310461dd4241899f0dde09c43b789f50a3a1d9c1c0876d013e247c2eb85d5108220b428d854b0782252a28dc49f098a1d1c1d2c18f12a909c64118775074a1d8c28d8771133e1bbc0a680bb15b62bec3b68747159a09c41fe854b0986063c11a85d71282035c043836706d60e5c1584a43874a267c12549c5856a0dd2478c48111e1267e56c88bb90461dd441a872a9047146c3b8872b15761d9c1928a43143614843b988230dde20ec1c7876d0ede0a941a288bb133d208e1d287631486148441182090e8e27143b6838115f61dba45dc51b0ee2101c20688ba938b0e943b1851b0ee2053455d8767064a208c10489c50e8d290e28d877115761d9c19283a50ec6208c10487470e560924377814d14861db44e2c91f0bae191c21f83c107a627143864a43874a1d8c41182090e8e1cac12486ef0a361dc455d876715f61dbc0a683250d6e0e04567851d04de11f438682c1012e0df40588a4295f70e943b1851b0ee2053405d8adb0eda2b3c137870d15df025c576c5af01ad2aee395851b0ee2121c48489f50a3a1bbc3b7839715b61db248ac48712121494377839713d21db2411c51b0ee2208c3b383250e5624543778abb0a0619bc41b824914361dcc290838f12ce1dba55dc72b0492286c3b984cf09aa15743bd4a1b88fa147a48ac51b0ee2208c3b38325074a1d8c0a6828d0be6191c21f83c1122a146c3b883a50ec6208c3b38325029a14141d28abb0ec5208e39583a50ec6146c3b88487121227d4377876f029a208c28e83970eda0d1404f80bb14362b2c533877a90470e943b1851b0ee21cac48486ef029a208c38680971451208e395848712121bbc4118aed0ed9208e1d287630a361dc40a6809f15f6153424b882315dd2bee04f826f15df239c0c7874695cf051c0518a2895c312c427f4ac387ce153a4afc39712c122ee2af877a90471dac2a784c9117519c6186854e8a9319c43278972874b15244af872b15de1dbc57383a50a9a127c57087750a92146c3b884870ece0c9415b8ac30ef6153c4eb88229587135448d8889911211aa1d2caef0a362b0c2a4872b090e09141d2852095f327041e0854e95c32b842a44ae78a922b9c56186ef04da1c3404b826b0e8e2bde0c784b113852b0e3958aef0ede23dc1cd876d068a0e8c3b385490a361dc4241847d0eea1dcc1528325056e0b3c4cf8603080e2b0c4e54af388d6198432e861f0d460dbc28b8a9e95df2bbc4a386ee95df152428d87710ed61adc3958483090e09143ba876711161db45798af50e1a233657788cd05252bd619288ad813222b2579c26d04d61c343a3809f07a6063c11c8af190ba252a456c14107a622b2466c157119a0a42577c16704520a622a4c5490a3d2b6e04f8ada95db0e5c28e4aeb87021472574c3d3068a0d6c56b836e95b7255c48f4ad7904218ba492c2450a3d22ee1f582ee8a37249428f892512de1dbc45d876d15b60e743b3851b15c6257a28dc51b15ae1d1c2588ae78eea2b86241872a95b724942904ad78ed623cc13583f307c623ac2a64a2d8c3e175a492c5490a3522ee28d8ad10a930914395451b8a3615243b6881d872614722a4c51b0a3a0e743b383a10dde27f43b7881d0ec622ec570876b0a9e0fcc1f18441124a0bba28dc81d093e146c4b7876f15b61db42a48a2d0ee62b5c571c34515c60a941e0845d15ab234c1ac4a2d88f614841d086ef145a153a2a4c54912bf2b543b94549903a152456d876d0a3625bc3b7849f12be1d9c571c2b7068a0a944bf845d0c9a1954316860b06e60dbc16782d1080e0c84068844907421bba56dcad10a371d8c28d876d15b61cac124848708fa1bbc3b3877311762b8c3b74add8cae21944274adb8a9e146c3b6881d093e1dac1f983e305de13043a38add0ece0a9456d8ae58cae117256dc8650e560924377809f1489146e28d881d0e56121c56d830905612b6e1f7836295a70a841b148eb89820bba232c4650ba92076475881d0ed923ae3b188eb15a62b6c3b7876b15c61dcc13d877b0836152c2ad83f307c6139c1774ae38d6e119c3958487058226ec570c27b0ef52b7e152882495b7153456d876715bb121c3954429825610a256dc8bb0dde2b66124872a95a723ac29083a1073a1bbc2a58a2d8ece25bc3b783f70e1a026456a87730e562adc241877491d7153451688eb0ecd28b64fe876f11762b4c37748bb854a0d14516870d013204fc45d862b0b06163a516c26f0e8e063c516480f868a0d444074ad792be1d9a56ac47d0e5528b6516893895a70e8428e4ad187261482567c54d0a9e13044114acd8a9a12f4411854e95970dc450c80d690471dac4114ac98282035a563c61f0cc12b1624b854c947328e454f4abb95760a32446c88d06cd23b647682b0958720dc551caa30ab52b062cf8694957f217411b4abd829a264255dc61d0be12ae61c083788d8f026c473828d00161b1a553c193047123fe005800d11fd0866116821894870e041bc840701ae2a9c21e46e38dc602645218ab510021d0c243847d0f661fec1608ab70fd226ec404896f048a09ec3c849bb870e26ea55bc2a5056e25fc45d86210c4e20dc304846b09ee0b3a2c7c0bb01ad047e0858111023e01142c78592956b120c3a14a438fe60f4c0a0809914861d0a494c9410c8e))) (q (ReplayFast.packedGroup 6 0x53414685f30c8e17bc2d585ed107a0f445a68a7d087e21f42a182f70a5214ac29685710c76104a114c72b048a1adc114877b13962d8423e8b37090e0b044dd876f15c62b443b649cb8e5609140bb877108661dbc28f872b08fa120c59b84870ee61dd43b382b7064a0b4c506850488672d743b842298e5610cc59b8b610ee22d743958433166e2d843b882710ef214a42ab8229017a1ad43b287690ede272c05d828505062d8c2d386410d1e036c586854302961c341e283d504d22a1c4434b638bb618b434e8375153e0ad42678241033211a4239877296c31cac05e8987070e0e4c3b78b0990c61db2219c72b048a10cc3b88b0912de1dba584c4330ee209c43bc85290a821a6c2c1872b048a02f405d8b090a4a0e4c06c809f0ed910ce13887790a52150434d85830e56091405e8a7d08661dd41158b5d0ede02ec06d8131052d2d763958245017a033413887790d6e2d72219c2710ef208a429485410d3621942ab872b048a02f435a87650ed210cc5b0814b02821c341348747046e08d404d818705062c6a5b0c42b0d32191c3958439087e272c19288a10ecd10ce13887790a52150434b861d0d36160c395824502ee02f406686b70d6a1d943b483d1078a0f543b684330c1227964f280da8867052c2198b130a0108a6114872b048a0a4a5aec609132a1db2114c2710ef21cac5ae822b0eea1adc3b580790ef614a410e8747096a08a410b805f048a02f4066813102be055c3b8870d07b214fc43c869b1396160c30480dd01321db203cc217048a0a4c03c855e96bb1cac4c4c245052105de4c4876f16ba1dc40bb80bd123e175441689fd16bf1cac59b848712e61d9a5aec177017a09c44ca877896af194c49548df907a20841e888df12f126260bb8883817a218e05d809f10c6247a0bbc8830e5602f435b86b50eca1da43b681770ee20e4c5ab851d0a4211f42418487048a1dcc16087750ece1d8c4dd820b040a1dbc2c98b5103360a2c4c4809b011615a25abc77b0eda1dc45ab888b0ede0e4c2918b098e56120c243877516121d9a5abc72b118f0914306c27b0ec505de35b80bd019a1cac0bb8609114602f43b780bb0e5609c43bc8767106a147c50d8775166e1dcc19282b7160e180c30686050c5a160c41e837501b610bc2a346098702231a0bbc8830e5602f435a87650ed209143b1814d02ee0e041cb898b0ede1d9c04d808b0176036c2d385a90b5a176c40b8609048208d413b81790ad22c6c2e08073160e067a0bbc72b11062d5c0bb877516b7120c28e41778e5609c43bc82450ec61ad43b28769041608140bb8b5916661a320bbc69b10ca05da5acc5410a8e128c29683d5110d05de05e87650ed208d411b801102ee25d25abc0bd0e5609143b1814d01aa021c1b383c116ae16a406d4b578e5609c43bc883d0a8e2cdc28e4b5584161a36259868c91071cac441824504f21d8a441cb5716aa1dbc1c0888296af2d543b78b571107220c3b64b578e5602f406686b7118f228c291847d05822d2a441c0bd11061dc409c899091072d543b78119017a02dc1c380bd01aa231c043809f0e1a220c3b64b55922a169c5aa4885910a1db25aac0bd016e046406d4915817a02dc395862d04f204943b18245122a1d9c50d877316a70adc1ba4b5181762ac615b8241156211ba5a7c4ad08b92d361e884388927124c06d4b4b8702031a5a4c0bb056e26c24d5c39313552d1e2568972817b02f43954b4581520d925a1c3c50a8d02f605e876712121bba5a0c249114902f637780bd0e55288622e8a21059d2c8629689a71642150a59fc4ad167b0a941e8880f91ba151a05ec24910761db416282710ef21ad43b287690a42203c50d838f0742188431387730ede1dc431688370c1220b405e4b3b91a625ca59cc2490a3d2cde1388779090612b43ba480f8492203c2904b3588fa148a407c2710ef20e3c1d0839b0ede1dc4407876c96670f14598c52d0a852cbe1ea8b2d8966151a595c5430a820bf41e286109653182c169496b8a0a204c4b5867b078a0f5429585f516452c9e4108358964b04c41474b23851a09e413b814f110d2c8641e862e96072c0c21a4409881e10244434b1f906e2a8e2038aa2901f0f444074b1d872e241a58dc5930ad22c6604582369027204c2a34b15896a151a4cac3d1132902f615282b712e611844d3892108d611bc25b84a70326062c0f980bc932b027c422809f0a86247c28b899495c7121c23e876715c61dca584c2710ef211f458444a389462c5258bc2050d1a221c58ac52b0a812c4e26c84d3110d260e1a283d1130521e643c85429623219411a4b0f864a246a586c14110a12c2e23e847295272a4c16a4901895a25aa450c38b114121de43b8546915309c43bc86b7090e1d9c16084ad12021db41bc840715f6190c327883d08ba151c15088a8920312b419289731202191c32a4b098ee626662568967133224aa552c69515492c1e15b82d2960b14fc43b8434960718c41b7496789aa259a580c4ad12552bfe16d8afd85421172563cac706e92bee192843c818f0df4063837895b313242a940c7825e031a567c4d508d521d643a8438959b0b0c1c582c09577082c14645338a6214ca527c34506dd290e167846b106e180a4cfc4a1149d255622d85049177232c22e45338a66221a2cdc40d1412166c15182ce9047) (q (ReplayFast.packedGroup 6 0x9416142c1804a0b025b7c347069215d43008617057229c25b6c3c106b12c9e2b68a8e93e70adc1a282a508c2193432a862d0c1621041b982d106ba02c4013808701d91da642b864c8c0b2c9c30242d3864e052c16989f301b5032e3b480ca96d713042a64b6981762b225b3c325059d2d76421854694970a9c5254b05896a2d7251bc63f068513ee3e882ee837f13ec0df450180e201bc280459b946e1fe20e3c255038e22ba26cc3250a5212b429f8b050d2a1a5c34c84110c0e187432384fd087e134c26c814b0b352d9629484ad07aa0f14589886e8ef3062c3bc48cb89621dbc465891a857f009415f4b6384ce154a549ca9306b12d861ff8550933709ac4cd4b5f89aa24524a7c099129d2d7641e854696b30c9c0a7843e8c6318c41ba4b4991062caa46ec2a3054e207a435c2a516922d3423045198a2a21ac28941b9854a23720bdc19b03720624237817b0cb512561b9861f0a3106ee26881bb09292d5e15283251526252a5a6c61f0ca92cde0c789c2958f0adc05d8ac708d52c361928b0c91bb23742a24b318e3609a43aa4889911213f2114c3d9028e08a24d9c821107a26ca407c36906ce0a841e0880e911b22341b44b0d82820f641144b09895a2a845064a3989aa28e2159c2b30612145257ec487073a261a438c4ad10e12bce16e830905652bae3c382090ea92b8e3c282090ea52a1e3c582090eb12a164208695115129f62568b57141b12b422f4a059206069a4f6c4ad0a52166429f486b892e13ca2ccc4d510d61a3a27cc035036906fe0df84f90b3100ee01d80ee93cb194422f49d58bae206c420869513d9272e1ee89c09327028c04b86f890f30f6443c496b8a52264a38bc71705dd24c628b8558922b0adc2068af291ff1f2449848c7863e0c742ad48a992ee14fa441c52b15091de622d8a6d068e0d723bbc32508691dd657e83628edf12c446845f9879a2cc22b3c5670bf20ab23b6c4ed0ab91da6078812901d91d9e0f5843f087201cc092857283d307b40f4846c8ecb062c0c98569011e08da35bc18b0ad91ad60b3815700bd1a4625e854c8c1b01ac0368504886702743bb427180da01a421e42298d22151a05ec3250b090276395809d118e02f20bbc3810a450346110850c817b0274306809d02ee009c39580bd04e21de4114822b043a1dd43a384b50d6a24ac347869b0bb6219411b823501a206141208199036108a621982290e8d10ce0bb80270e561ad40d9819908651ad61388779013a14a43958b37124e213a219c177004e1cac05e8525036a061411a85cf0bb6090405d876f070e10ca114c09d04e21de42948177004e02f4107870d012e08dc2e785d50bb620b41148199048202ec3b7888b135a1db2114c72b036606ac59b89d4841f09a4148409d8ef6083c04e87630e5609140bb80bd04e21de435a87650ed208a43b6888b1146147c41a852114361dbc3b38b370eea0e4c3b9802b00521dc45a88325033a066c282888316b224543374229813a1d8c3958245017a247c2ea882d16be147a107c2010ef602743b1872b048a05dc01380bd041e08d448f81850eda06d40d5888b114611f40cc876f0ece2d443b9420f8ef602743b1872b0d6e173c107876f0b5a10ca107c17700d61ad43b4891503d60a1a04ec1770e5602f413887790d6e1ad43b28769013a01ac107877104521db41c985ad0a3a1dbc23e8483166e121c05d87730eea1d9c5a8819b056e081401488830a82145c1b9863710ca09e458d4883817a1ad43b287690d1e1a6c48a85cd90ca2c6a107c7690eca1ad41388779013a05dc03585cd041e211406945cd8bba20f4069420f82ee002405e814d013a01ac35a87650ed2220c347869b0d322194323827904ee15dc2c985810b0a1734454843f064a083c11a88df830e2c6a454c0bd02ee0344004808704e21de435a87650ed20f041e883c507aa1db430b852b110a1dbc1208857069a15a40bc8234910b0e041b3488382ee09c43bc806b0d6a1d943b480d384ee09e42bb85810b9a034c1e283d5162e185c107868d8a5612ac2a040d38b0217342a185470a5614b434688870976083a04ec177017a09c43bc876901a617b42f98821107a191c4418771029a22143b683d111be150c21f809d0a2e01b41ac827704f20b342c24885817a034c2f688170bd6176c0bb86b50eca1da44428381072e1dbc3b380bb04f200ac0148235048209dc0bc8b1a910b220c3b8851d0e5609c43bc86b50eca1da42418b37090e1dd44b583250ecd220e06985f10c3a17b432781770e5608a43b683930a3a120c59b84870eea1d9c28282cd08b9034e0bb872b017a29bc3b882290eda0e4c28e828d09062cdc0698775140a176433d422982ee1cac05e86b70ed216b43b780bb068a027c48f88ff04ee09e42e785d70c5a250442089b101ae250c0a482c90b0905de39586b704521d8c45481770ede09ec3bd85ad870e26ec28e847d090e0b020bbc0bd017622a4114876302ee263409f870d0b5a03640438883110916b645482290ec605dc05e85ad0c3a09ec3bd8b090e560e4c28e8483166e28143ba48a984521d8c0bb80bd0ee2053414685ef0b562794138877904521d8c3b880bd029a1cac0bb87650ed20db44e5876d0702283423e848311521dd2506c7690eca09c43bc80bd02ee08a43b1877106da272c575876c9397) (ReplayFast.packedGroup 6 0x2b7438546cb89620c943654c4d8e26228438d4c4b8492148c5f3837d004216d2624c27b0f1d311e1408762988b05e40cf48fd814a0aac47e8c40988702941558c4110ba0d8261ac093186931060528aa69517024c5454c3f84f61e1261ec187046930ee20687769873099448e88988c0b0a9430282ce9407024c5014c378a9e10142a683eb097a1ee261ac349132d30ce29a8432972b2e543eb4c3180da10fa5ecc3e717b130be05182368ea304ec3a84c2d84f61cb2615c8df0e51305e13d878880df01bc60b4c29854a1d324b4c14712d1309e5f38522984b12b43f74c2397d6099426484c10a9e0f9c17748c7918e0dc2610c01f01d9307e38f872116be1c4a60ecb5f0fa52efe1f38bbe98371d6460cc8e7137d1f463e8875c944f0ff45134c1780e610f210fc5610e3108460ca81ab0422087c02f4c1590061dbc3b04ae981462ba24b4c3d312d2254256ac2a515aa1182609c72307361c62608c7e707361f4a607c3ff09f5303638f82b70e25302e00c801d06e930261e980a31381301e29788568b2303ec2c84c0591ce19da601c019003a26c43664c0191ce199a4b4c57f12d122ee45d850490f314a443c4bff8a5226b2168c2d1124200b25fccbf90abd2ff60c7875697f7114c1774bf98846017a5fbc43317eb1d743e8872297e705b40ad805e954312b455040d188f203425f8c75d098e12fc5b84bdb97b61c8a5f7c2a514412fb613a843281d709241c78524818b03ac07880c50062017a5f5c2650a992f163848bc50e512fa65f48756968b0ff45a24be989820bba5f3c47d090e0b025f2c06b119d2f8e3c58be188aa22625efc8e70cd52d862648b6097bb13045b84bdb87d60ffc5b84bd987f20bba2f4c3510ac217a25ebc40f15f52f56150849f14412f4e48987e697a30cbc21a4bcf89be0bba5e6c54f080a0f9c5b8450b89c211dc285462587a218925e5c4e500bd27460ac89d097931ed42438744978f1fd41fb8726978b0fac2608a5090a7214c3a44bc387d60bba5e0c20914dd2efe1fc8a30976b021c5da4bbd829a036a5ddc3e711d92ee613788809767206c5d94bb78d36219411b8087101d2ed61e0888497671a542d848df91ce1922405c18d11bd017602e880a972301745c849b780ba26da475c05d11d5233602e88cc8d6b017435a421980ba0862109c05d04250bbe02e82ee842b017410a493380ba24ca02fc05d00bd056602e815897631ff422a865e92a7027c4a94baf90ba15225d6c3e707f22dc2476c8ed06c525f624f897c974709942a74b9588aa199a55dc4ad153925e61048579123d18963128978956f01dc03e81b2956b11f423d873094d71f4421949c3895a270a532c38b13c7120429248718262035a3e8c8e7115d1f3655a88008f931f8c44287d68f8b229c146478388720bd421e45e98fba1c941fd83e914d515861fe83e707f21c5a2a4c2a512850c663fc84830fed0c3e04f8ab685d711f4124887a80bb2e5402e878284b70c94082c54909f901762b085e9061e1f34130831905d601745c9810504b51e0e13d87828f830adc5b3476b83162c6a39ac14f15751b0e1958a648ac32e8c3b5431f868a1f42187c30f0f910c7614289e2861f1cd43e28783048a0c3c50d87c0861f0c7418f8561063212b43e286c3061e14a449584d514fa21c43478a9d031e20dc34e807303d22904092820c807300e40d5436f856e0dba5d5c17904812ea60438236974f0aa422e44b389662e961ef854697470c7418f82810ac12e860838104973f024c11b48c78a2e29023e8c2a5095a0d64312c6250a7d0c6618c87c5918e09ec3e84751829e15da18cc7510f8a0c6418f87830e6a08ac2884b2584c215324dac40d164a10e241cc2b7107225ca0dcc3d103711d463e287350ea208843e4848313692e7612e8290810302041204751972e1d425cdc5f70406081c2c94b9982f223725cbc49f105121a61f5886884b7060c12d4b9391ce2e4a5cac31f063a15825c9cb9304ce13d4202854d08ae13325c9c8e70ebe2b7656e876e9723097c4664b8f8242035a50bca1708bd2e363ec8701132a1fba5bbc09f07a22dda430c86101ad277e41b869d159e290415a89de9717027c381487189aa21c25c4c7ff095a20125c3c7890f1a1dfc3c98b5f0f1523ae26488ea91cf098c48e4671812e04fc47344058ce21532174c2e908091de604f8aa70ef208e25c2c09f06b502360468a02942f135450b45d387a2174a5c1c513060a1432472c81b0d2a23925c0c3d106c12dfe25e855096fb12e40dc4a0787022d2c58e8a0696f7208441e88a896f314bc5bbc23b108615125bac10104ad2dce1f5854e962f12dc589c3d50a8d236e40b82348b7b120446d41a588e611543b681a482a316f40a84ab5956a1472503c6bd0581248e1e980a305e70d144cb42d387ce152a163c02b05a50aee0468a0680e30f4429485430d1e1a7454f862d068a10341b786950afe0d6434c8647058e07d44918121062e006421c843500e215cc2ff82bb05e6160430c84d5065d28261058b16837f0c440df476794be1d9a46ec29b11b91826122860893df0c5c5894409862a10224e8c9d113dd0ede29c83b6919f0c5450442af919e0aba2b3c29b0acd2ab614f8aac95071f3c541469f8d5a1a7a546c52d151924be4978a69898229a25b8c7c905dd2b360128acc8587)))) (q (q (ReplayFast.packedGroup 6 0x2182349c219074f120c28a40498d1601242af84071226247c1d387388d17244c04f855f0fca08dc20383a78b9e18b44f44049922603341a8855f080e13cc42d85430a820f0424f81590aba137c2af841d044e2f2c10c80490d16120c5b84159800a199403fc09f13d228b411b40498abe10745e5821900921a2c241872280930cd42ae84e50abe10744898bcb0432056434580490d2601fc24183a6990f01845e54c858626293c3dd4bcb8abe157420e8bca990707542518b2d110e282453f407f843201fa447c2570abe0ef44474c81923a19da178c2f105dd31fe3cb86cd110d31ee63d879887b7075444183db110d31ee63d87a287b70f6c25b854698fb1b9436889130d9931ee489879698f31d5c4898754965b0f6c59641d58a5a075203fc03300fd30f661e856c98ef21946174c7585fa117222bc457115d31ce2a78b6b175931c65ec854e815703340554c6f890e1472636c09f18d7063c5234baf868a2ebc48f4c6787021af46334c69812e08ca633c2c1169519c6104867098cb092c44544bb878a12ae25d84ab0c2d2a660c78a988eeb19443ba4c63810e2232605c39316b52ca60a685ed0b52190c53780db01ae01bc5944017802e28646054c5598aa0d92630c48313f9317e041859c86133154158830903c5038e071837c9803300438c4c5d874201f262dc47d0a3931665a58c5797ce14725efcbe7018d2dbe5ef86ee9543007400d846e893b12dc22e4183893a060c22c4a7b95421172252c26704ca1c2a04ac34516dd004e04a8012837712940dd430586060c142a84a0194f62802009c2a700252c861e28b20837714dc0dd4955921a2552108c00504212f161868bc496c309bc5b041c984ca072262ac30b05612e9e2578ba6808b003c0224c538416050e0a1828c838f071c3ae48df91be1c225e8cbd10e5531462628bea97cb2f9411b4c4b84921482623cc310e3530de24c845898630fdc4854a578536117250fcbd1013913ce52b869a8323144c28a84bd09e5004e02081910052004c50f4c2b87e6152a613c03101e12b861048ae097ab0a7423543b3868a0dba0eac3c90a8506de0db81d482fb05f445740fd87660d2407e4463871614821a9c35308c52f46615870897371ca445c873e96cf0a6c2314b2980121612494c27b0f0a24a45944b45890e27d2594c07d0f121bc44ca879090bf027c1e88a330c86052c618885e940315dc467861b17a124a603e827b0f121e143788929189228041e083d30e1e242c6234a6183e211b2494c92900fa09ec62387890de21e1404f8a610e1e05041e9819310561e042d4864301ae037421f812106560c94141858494c314ec5944a31899228c2494c07d04f61e243788785013e24a43c6878f1272175c56d828110821e1c3b18a0f16ce0f041e9890b0e1d24a613d87890f0a24a41e98a610e1d24a613d878900fa1e14378809f14661e3c32189390bae21044e087871252298629d8281168928063c6809f15b608dc3c385d7141e21045b3406d86c210fc06e806d14c20b34197802f0b17162c30d49298e1e050421f8929064a28025b3c94b0efd2d762d98592968b1d8c594cb9311312afe13880da944f0664508c027035d269634a85a092ab099c61b4671831e19c20e4c4c10392078214fc2a906c1081614f829b0f2a250c379407d80fa201c10289630e89148e13c852285c70e6c1b34205840a01f440487df0fea0f44403879305c617b440b883d136608d443dc45b0a8d0b8e1e88c43186a1f3c3d186e504f20b8c34d869910ca191c11a818b0ada09dc2b9814f0ece0a32171c3d1188630d43e787a30dca220c2a185470a2e14b425b89970c2e021c2ba818b046a20942eb82a1054a191c3da83a30e8a0924171803506422694078452397362c8a248c84f09722d72213c08310ad081603e87930fea1f3c3d186e5019a309c248839b0e8a092429382eb084e21ec40187fd0fd62f2415b832515ba1d842918727028e181c102820b12aa064c13c85730eca16242eb802d1651255611a88250b9e1754151862d105a09e44d38a3f110d181e192828d0bda17bc2f888170c0e187411a895516cd148e5a28bd5144d124603e8c270f261fd43e787a30dca1f7c50887450492149c2918b3510062f243fe82a515ba1d8441281931516062c2ba84910fd62afc573872704ea312c3bd4abf840a082c61f4a8b81262afc5454c3f8ada09e42b94a11987e1e4a248c2a5064a0d1415b8605148628842488a10987f1d14124883510061f7c1c787eb12461c9c29d82750ef62e4c32f4c2780fa201a60fc275121a1dea4bdc39b12f5305e0ca81a1035d2f962eb884112992e1e2f68817109d01f603e8c1692f72424446407d985a01f413d878f113a228c03e827b185a1e3c44e888b0f0e0bac4bd8b8691cb23944274be1847e11ba502c18f104925ee241887a8eef307c38d4427984e228455c837d025e2eec21347658b261d9411a41f988f21fe203ecc3f17c209ec6168c490492149c59a87770f0e0b0c5c38035090e25ec170830103f2015403e8a05156d1dde13d8c2d18920924293878d166a1e2c26a86b90efa22843bf8325020a232c25084af0e92314438783d3014625445ab86210c4e15fc41b861d0c8a135c2818be50eed31466168c4b188d2f8613d8c2d189209241c783a30f0e20d45f08b86989f) (q (ReplayFast.packedGroup 6 0x1edc3648795030d063609b86dd0f8e1e7c3ae8805030f05240a68a6f0bda205c41e8235046e1a340c3818d011615b42ba8b2b0a5a12ac40f83d510f9052613c8277040e034c421880a826f000414480cd03821e0c41f8001026e1f743af82270fe504de0008149026e04c414480cd0d161d4c3ab86b10e961d3c1f88393009227ac225845118b617243a68755080e0c843ac80bb16a20adc0cd819d095a0dd45108637054e1732482c4b911a1202e405823490b726ec1c38c568f072014345875c844f20742418add100107065f68001051203340e08227107e0bd63c1885b0fe61e643de86d10eae12d4104887d051a17b42f88817107a187411a8237094615040c3818d011614b440f82f50a09216e14480cd103a0e4c024847d17ce031c42d874d0eb21d54470c55f0aba22de2038869899e2b1a42dc209051a17c430e8a3515c11e0e00082890ea62b8c3c142278382000414480cd044e20fe39b89ab0e75089e00082270b931d4c3ad8c0b0ead089e000883f044e1f543cc87bd0da21fbc58e851d0f560e043f080bb04ee09e42af88e9080e1fb415b8aed06ea022c04d86370bea21941468c3d040e15ca113c81d0002157c2ae8913044e101c20e85c8907f120c418c8010d1712e441445c9899e1f643e984e509be138444d87b90fae05a41fa8a97158e1e9a2e2c7d303f3216c11b41c183821d020ebc8e113a1070600087f10d6e1d74402879f0f8e1b74128868b03f2082425a828d131a17b400485c9102e20f40458235187a128c13b8279030e17142b981c100c6075a0fcc68b00021fc435b875d051203343ff824d0116026c13b827903f21e0e5c3828c83f31f1c36e8201040e15cc3cf86dd187a15b42e785d70bb6250412080db0332066c01381f903651ade3ed80b101761f9c1bf88b68d171fc411b85d71282035c05d8bd28d13064c35b463f94d224bc25e875a8c772f9c1be4619895a25fa2e3c81100bd16b641f85468b2f247c2eb8841129d16262d488210132272a29bc33b0c250d0e2a5834311fd126624c8b7089f7241416e42ff82220bfc2a244a587d62fa2035c06b092f00944dd442195e2247a1e7c2670a9a12f402e429f879e0a7a1edc54b092e12f41778343883e157a102c2ef037b10842af406b92de16b41254049873a147429084870495010e240851e801b2cb40ea8a088003003409f886100010036006827b0e4e00041a280491012027c021826704f600344c040438a9e0f044cb400184f60034024880904ea1fac021809f0fea053413c8277123e2af42e785d70baa206c4a085b91082191c41685ef00d6127c40380011006283c26287b5074a1d82000c14d04f61f3c3728bc114de1cd4000406b8ef61f3c372854d0a96099c1e08727132e042c08880fd00c62d72021c27b001a09d43bd827904ee01244048c310e4e04fc04c891f0bae17542dc882d00d627f45e489731316127c021406b801a09ec403404398621c9c2a58beb07820fcc1f18761132e044427d83470086018c2478a82801b0cbc5f681bd00d604fc0a68343143a1f84006826704090d0e4898c46840b10142a689d705dd01ae48f881b0bde0a342e785db127a175c323884104f209dc0de855f080e027c1a880cd040a262c0358343147a21b452f84390f06221c1e0848f0a9e152c48584a50e36082420f872109861c5a1a1c343037a1574267855f0fc20f6c20f87ed11d2274c3f782ef12f210141328c788687247c40d85ef051a06f42ae828912260d0c3f28aeb04ca2474332449b89860bba1a1c4df068511c629b885688272bec015849a837b06f4197c91f0b9e18b441841bd923e206c2f785d70c8e21044a085cf106e09e413b827504f601243e586e1013e06f40a68953147a2af4146823f00d616042bb86190c7e104c21e8783065e20044bc8000865f157426784f509c20cbc3fd82cb08e1140e13a877089df140c2b2843c89371a24209449789860ffc2a5435d8a9a125c17741fb893607ec2774343844e0bbc2618c2a837f0d1c1ad41bd8fd2244c3f9400d883e21a2000c04f0b8e165c31d85730b12037451e800d082606f457d8001005d00362cb863b147a037452d8413087a2bec2c2800d06ba145c0df42f187a6042a024c2f104f6012404f83450d1626543e786e504ee247c05d89970b9e175c1e4862d128227a406b834302921a22178c04904f61fac13d8049100e09ec02489950fea1e8c3e786e504ee09e448f881b05e2200c630874493c314bc4f04a2986da300c50c8a2a8d17049434546d382322e3a2bcc94d15ae0eca0acc1d5103d0126024827904ee05644ca891f0f7a1e64368881b0bde1a542518b2d03aa282453f8a8087b7247c2eb89410b9e20dc04f80d7047e11b20acc04904ee09e40668351171a265448f87bd0da61e6436885cf103618b434a855f0aba20c427287e10846017c03083da809301240ac827704f2247c2e785d7103618b44a088410d2a2cb42bc8315122632122bcc09f0a5a14ac2bc8a7682b30564024468b823204845654579813e05241058a2882b309dc13c815885e317bc34a8c8282b310ac489855f080e13cc2518b2d03aa150403f827b18fa31ec3dd8a2d16aa247c0a4857880930124295852d0d16157411384df05e2157c203891304ee09e40ac8c8700fe28b63dd8c7e90c3027c48f885b8176) (ReplayFast.packedGroup 6 0x3012113c58f0026075c5ad82270b8a16bc473860f000e007c02882ae8b5f01ac2c7801311ce075c1138c050b5e22322e2c01303ae01ac2c788e7044e30142d784871119089e4738289019a012462d89bf0cca238431e4019829a2bb411b80190176206c3f287bb0f2e089a2d7c14d010e07e4332458f83ae163c03545ad846e206c55245ab88d213f22c7c0cd04e10b2e5ef817680d701ac0098bed000203344c98c0080d7004c00087dd00d609d421982cb000204fc60042cb80021712035c1d7000208dc40d86950bde1e5436487b7019a01ac53780d3059601843ec855f0aba108c272889a80d70a2403587d4882713245ee424d8a5e2ecc11b41d78026075c00087db18e609945f641d783ae093409f84130e45093640287ff0f3e1f1c36e827908261c8c04b8237103617bc34a828d0bf22d545d28a0883af163c14480cd049a1d0400982210fce02ec3e386df0b560b140eb8185046a173c40b85db048209dc13c855f0332101c46a8bcb16521fc20ebc485017600043ed86df035a06d40cc8027048217742f08817128208dc04b872303ae2ef43f841d7890a0cdc1c883f103ad16ae3f385ab0f61124e15380290925048e05d82b702462d442d381991422036a2d5c8e911c21fe22c7c8050f3e1f1c36e89130fe2163c3ff8575082617b4391881713f5104e20980128b1f004c2c7881b046e025c20987228b1f244c3f8879f0f8e1b7c36e85ef0d2a29bc069855f00c2108c2e3441384ea29aa113c5ef044d07064ae882b0c85062625c8b36817b21144714013817a004c3a08709027e062416687388313000439b8289019a3192091c0bb0c5a21fc1ba4013802606240e08123027e19c4166875485eb04fc16641238aae00040668b4504e21e9c3db86c90ea6025c091885b0fa907060c480bd189d062600980bd000207040c487530eb617245ad8381078e1d520c4c18905ea104c1e3813f012e213c2e785d7106e250406b823f0aba23a4267846d0fc5104e3f283c7812e0d0e2d78b6885eb0bd409f80010c5e20742c787ee85eb04fc00082cd0fa50626066818904e30e0462c418980022d1409f87d90f4e23a404b81890fad070600087190e161c8458e8b5b07021c6c05d884f0b9e18b42af801791d2101c60683748027004c05e875d0e4619c400b4123978217bc2d58b690be6191c09f895d078e2bec06e812304ee104a00bc723027e00043ed87ff012e070400b81f90fcd070604b813f08f212143fc87b10313213c0c785cf0bae262c412883712820b245f080d6830f1a445e640178dbe0d0c1f38bad11fe137c544850d08460862009c0bd030e004c00b8189038219c43af41c187b207043a7874b0d62025c11b882b103617b4113c6950595074e2568b0c838312d42d68bc083131c9438886ab0e2a04dc3854017989e04fc17a4013830e02f4000818900261f74392880116b60e0404b87e901762da450c81d2802702f40c38189029a000400987530eb62d6c1c082710ea9004e05e818703121adc009822703822d6c1c080170b99004e24184870f3a1f0c00987ae8d6f02f400087190e161c84241851d0702005c38d41898002062409f862f0b1e1f6440e87ee8b1f025c11b85d7128204fc00080cd0b1e23a435b8b1d131e1f5235bc2c10d6e1f545a587e08d6f20744dd87d28c5f03342418be70fb22d2c3f282cd81762bba0c4c72109060622101c7d507021f820c4c719103a1c720c3c0bd00021b743e3879f0eba1c8c402813f012e213c0c385d70fe2250435b80d6802712e41ec85470d2a194434d8583027e21f4101820708be004c114845d03120b344ba80da89df18442968b2a826f12d41048bc1127617b42968817107a08dc04d8136817b000405e862f09de1d4a317c0bd0c5e0ff45cb854a8c5f000405e82750866099c48584050a9a0fac4eb87b889df24345f641378d1a151c1ea8136831b20bc42741378c2208dc0458c3c817b02f43af8137031a1d3c3a586b10e520534277875504e21d6c2f8c4ad0aea17b440b883d046e08d444185b10a8e026c04585eb831614b41ea881e8aeb09e413b857484e302ec0008753090609c40a4863689df09e413b80010ea61d3c3a586b10e520e045ad875b095a13bc2f685758e6a0b2c34d8865046e08d404d876a89df205c41e8237176a151a165ca6f0e6a034a138cb1d0abe15743a6840709c20dd415b8758817b04dc0c680bd0e8600043ee818f046a173c40d862d0bde2f044008b5b07021fa405d81d3963a157c2ae87b3080e13841ba82b70ff505262fa88650b06178c146823501b609041008185144d02f60a6827704f207040e982710b9a02ec00b84830292089c25c85f10be60824363861d0c8e26342778a63125a02f2138c1d307022d6c0a485750bda0f0440b8ba91109074e399872f0d5a061a00bc0bb04f209dc0a6855f080e005c0e98a6f131a17ac2f685f30c5a205c323837514be09c414e880a83a709dc13c80bb0f06053410082070596205c11a818503a6150428b83710c6e160c2f180db144e0902165c62f0b52190c1ba80d701b6297c21e809b05951e0e0a6868f0d361a6431685f50b06191c1ba8a6f01ae036c52f843d040e0024165c2cb0b0917363dd87970d9a061a2bac149044e2c142f642278f3a1f0c36c818682932f04537879d0f861b640a441c18002))) (q (ReplayFast.packedGroup 6 0x1a2451f41498d12184209bc9ef029213fa056c7f9026e02b439e8249105e24243d681370fae021c10187fb12121eb409b87d7054a021c526894c840704b430c87f6826f1fe412687e304060e0409b851d018e0b5c1604137826e1dcc13a85c90f1509363fc824d0f1609ec18c87fc849b04dc3b98087025a1fdc2e486ff049a10ec1a1871e8b9325943fc424d849a1fea2d6c34312ca1bfa09bc5ad0eb222943fd812d0fee12d444286ff010e1efc3cd86d5046e04dc422881b0f161c7c34a825f125617243fe48a5910a1bfc43f8878910b1fe44b1873c90ff09842a74845908a11d22d6cc190e3e2e8c3fd83d9010e04b42d687f690f3202c3c5412d825a1cf210dc25f0526086c35a449d848e1272436c22b052104b63fc812d10961e2a42dc24305211a4e136854c89770e0c1b3412d8ff209ec3fe812d06321f5a096c0010dfe04b438f87f90f7e1e6c36a869307a6028c4a8882b0c5617b432188650aea21b45ac81eb024a1d92096c12d080309d43b9412d8ff209ec3fe812d06331cf44b184ba825b1fe427a87d700021bfc096890b0ff60f4420088f10f5a1cf418c80eb0fc60a941a283590afe1a542a3849f09721454110875888031f5c00086ff0ff21004349c8f10f5910063eb82a506421f5c13d87fd025a242c3fd887f07a210d44d98642879f275411b412d825a098c1e787fb0fae1e0c3ac412d885609ec3fe83cf10b621e420083030dae09ec3fe869300a604b2349c7f90dae1a4c39e487984f627743fe485b885627744e64853832a26fa41fc4a3165a075459140b7816e04cc06b482f928a1f8a0ebc1d713f1188e56887d6863710ac3f18a2f0c460c6a10dc21b05210c7e18f87e2903b09e43b2480b84f6005c3fe47b998361dca3c1c3d10921150e3fe873d090e2d0425dc0170dfd033e2a184bb0a81004611b8011019e2eaa2e1cc190ee513863448234847305046344159973e0562073c06f0f1d038e07380e2809f02ec04f86210c56176c31688650b0609044d8823901b2035c36981f1001601a42c2804f056e170c622447587b22c520d2c47509c2069224ec481114904861a6834b155a237424e40c3848204840614143894617e425988871412050a06fc0df1565176622e85d90cad1b1e342880e8d231a443a446b7831e19c6232823a8cb3000406680170fbe1fac40382710e8918d613085cd85020272008c01116351086316869d118d0f6e3bf807d0f261e24037878b05822d7c2e6406f8e5a1adc3c6889d09061bc428e806f0efe19c44c783970f0e1e2456d878480df1adc03783db0f0e22743c684830a3a1bc421086350d8e0e4c32c46c78f221bc43c380bb0f121b1c34588528c6b1d8c31a89108d8f1c3c0a08aec8c6b23a411b878b0b9e0adc31a44218d6e01bc3c8889d0de20f6c3c380bb0f1a120c28e86b90f021df404f80970116026c3c2870f07261e2421087930d16214c3b186c70bba178440b8941046a062c2b68a8f0ed700ac0a580da8d8f02ec35c87810efa0904474878b056e066c1638b2688431bc404b870f05021d8c472885280df1adc44e86f107b61e1c05d878d09061474037879308421e141c987890ed6025c363476b95da0504363c2810e1e25543b144218f0e2ebc37843db8d6e22743c684830a3a1bc41c083870f0a1e242f8809f0842247c2eb88411296253c1e083db0e1d108635b889d0f1a120c28e83870f120e043c2879107a21bc404f84208d6f1e3441a872c8d4b025c5b4406f8f0e1e3419787850d4a173c427872d00de1d22352c0bb0c5a157c474840716a61e2a348c4c1146119c6507878c825b171c2af812d04ad146603a80550676146232ccbe50f0918d605d862d0cb215941ba462f89062ce22f9c407149d17c649487928b13162418d45eb828221e22e6cb4b0f0d172612a81fb0ab9171620683748b6306c40d98221032d16be3768b6f0dd1163e1fe8b628aeb051c1464427884e029a1d5c0170e050c6e04c8b68839f073c12a42f584f61f7c0008706855f12b4413422796be1e1a101c38106c5075e469894c829315640f5853281db103432586370efe30ec57d81390296279c35286570d721df428b83ab0ab227bc17c8c74819721944fd40ab819603b2035c0211841005e00b801300d6308c5f6406f898a120c110854b05a614341fc8bce80d72fb4000826517d610142a784c1009327743dc4019812e02f200bcbed002e075c0358013051203341258ad10e760534445873901762bb404b88de802f2fb42c7806b03ae01bc0248393143a005c00c8202802f01bc03581d700920e4c1cb858f03ae120c50e80ab012e1c6c05d81490abe18dc00b42038726000438e82f5040502ae50e823703f2262c40d87e90d9a1eec3cb87e10f5200ac2f7869501a60a32024c06f0b1e075c0358b5b0156012450e82270033006404b809b01161c9438886ab0e2a1c8425685750bda205c41e8235094616c42f58546844f1c7404b822680930a2406680491119089e50e81f90fc1006600c812383f21fa2055c0ab00df01ac0eb801311ce089c157806f11620c6c31c86350be219d2037c01303ae01ac113858f055e0e5c0eb848309ea053400981d10246061411a85cf0bae206c2ed86470bde24f452f8a6f04f209dc2af8815080e01ba091c22111ce0744332863d024623a460d42af8726) (q (ReplayFast.packedGroup 6 0x127c25684b10cea22d435940af800a197c51a84670dbe007c243801500a2016402b889b0cee18f412d81ca814b001400a867708ce072c36f801f090e18f419284ed00b2015c02880af071e0e6c332889b16be0adc1528345014a197a057c46718961b7a00fc467003e119c00280ae89db119c00286df0632007c057c899015e008c33540218dbe0094010838106f9119e00286488397072c36d418388ce060a274c4670a3107ee23381fa80172fec00543db88ce0f6a0d2c1a50015139e62d800a8323119c0c844e392c2002a26ec467186d136e59a800a8997305c005449788ce1dda246c935001512264de800a81a30344005447f8a16002a23ecab500150bae175800a88f71db4005447988ce2b3223bc95f001511ce585800a88b3286c005445591d2002a229c6bd001510064fb800a87ff272400541a38346002a0d0c1a100150f3e271800a879313b400543a589ce002a1b5c4dd00150da6274800a863f1154005431b88f2002a18cc47d00150c2e23f800a85d3119c24642e388f6002a161c477001505fe233817e834f119c0d342c188e6002a127c46708b106c6229800a832f119c161416588ce1222077c467058102be59c86de8047001413d80170cbd007e011801f0dbe09140d9821d036200140cb40158d5e1b7c00a824f0dce09ec35d824512dd0056357830b0db61b7c00286cf002a02bc44c827b0cbe258c00b866a815f1b7c1c9806b848a148200ac6df0d8a0054002866700d60e741d086c10cd6027c027894c80d7001433386df003e008403586bb09b62bf44c3866b0d8211f4187800a80d7001433386df003e008400086a9049203bc0358165015d072e00282e305d2072c44c430b86161b9c13d86bb05c61aba185c6af05d31b7c011801f000a120c1718899002e1aa412485b085c71b7c2418023003e091444942d7848a149a127c4970dbd073e25e854a839709ec37341c1852a0a4c10e824e837f0f240df412d82962afa05ec09b154d02964608565148500b611582968023090c1308292801b0f740518c2f054a15ea005c00d00161fb43fc83a10a42092439e400d8ff21cf437f880b0f16091400587ed0c4600343fd873d0dfe202c3c5824500161fb457e87ad013e247c2eb85d5108220b4152894d0fc62d3c1c385270fed003637f887900161fb400687d707260b8a006c00d00161fb457e873c801b002c3f686ff058200343fe89bb065e1f8a006c73d0dfe027c00587bf0daa091454a804f13820f0443f82810ee5002e39e87f9017a1f5c05287fb00221bfc00683c1025a1fdc3cd86d5049220bc48483450f5a30d419282a506b22a4c31586270bea20b4230876f0016062c3ac85690b0e00b439a899b0f1502f600886ff12c61fe2052c00d078204b43fb80a50ee614bc00886ff0ff202f41cd83a3071e1f5c18f87ac817b00341e080a50ee6238c34a8651017a14bc043812d0fee00341e0867d169e0d5c15083690fad029600886ff014a24243fc40a58f5a04b43fb80a5001a0f043ac84b50a8e1a5c30e86950ca2004437f81c1074a1f5a0e0c7f9025a1fdc4b286cb0f15029605280110dfe10ac03e85570f1604b43fb800d078212b42a386970d32187432387f90a861eb419284fd099e299c21a40a580221bfc0528853043a097436b81e1038a2fcc34340a58a760034096842b061a306417484ca80231fe443c80a5002102b61358b6a802302b43eb87f911161f8c00881ce815b004438f8141012e00341e0812d0fee20ac3fc864312ba1eb4231831a802300443fd800d07820ff41f583ff0fae0bbc000809f0f1609b43fc854d09821d640c7823d0bae21044a589c10f5a118c3f14011932a1f5c00683c1025a1fdc3fc80ad0f5a004438f809702820702008c12d0fee26543eb87f9015a1eb444587e3001a0f041b5812d0fee0c9400683c10f7e1e6c36a80bb03961a3c34d86990bb621942c18647048208d43b5895d086a04940f8801083970f0447185c2815b0e5c29284870e7900363fc800d0dfe0c643fd89950fae072c3c5873d048a02b445187ac815b0c643fd812d0fee02b43b9852f095a072c3c587f90e7a091400686ff064a074c480871f104e08040c7820f0eb1072e006880b0dfd02b600686ff10f202b43fc800d0dfe0c643fd89950f92072c0e7c3c70e3d072e12f81cb137e0b5c5ba830b039e0bba0e5c0ad04be1b5c08b86b5039626fa16bc00d0dfe0c643fd899505ad0c6600686ff015a1fe418c87d710161e2c21d871f012e16b43e44319801a1bfc000878b079e003437f809f0ff2247c2eb8841147a1754416860b063204b43fb87e307161eb419287bf0f361b54152846108ba0b540058a7286331fe400686ff06321f5c000878b05c71484052c2450e7900363fc80ad001a0b8c3eb400d8ff202943fd800d048e20bc1e7c3b112461c7a052c3d1025a1fdc00687f908021c7c12380a506d71d6425a8a990a8d02960b182690525003609687f70f7e1e6c36a878b06d61fec1e88c3508021c7c1e780a5001a206c11a85c90bda20f443d89b28b9304b43fb87bf0f361b5439a827904ee15cc13a8c3d0f7100362f7869504f2003441f440181462754617436b8f160dac5d1840086d71e2c09687f7150e2b9c38f890b08010c660568366840715cc101888685af1f5c056836a849b00d412181b48407) (ReplayFast.packedGroup 6 0x321f1c3e300190f861f0800c82e305c400643f7888e00321bfc37f00190e261c4800c870b0e14006439f873e003219ec33d00190ce619c800c866f0cdc00643f5888a00321f9c44300190fc620e800c87df106400643ed8836003219ac33500190e861f6800c873b0fd4006439587e600321c9c3f1001905a60b4800c87230fdc00643878882003218fc39500190c761f7800c862f0e840064315870e0032189c393001905ae0b5800c86230e440064007800e0c7c31c4109873a0032003c109062e0c4c18884390f8e001c39982490212120c292831506260c441cd838f07421edc3dd800d07a20d1458140078dee0c7423b8781002e001a23bc1090e661f1c492831706260c4424184398f8612b4444431d8dee0c743e38315070e0e4c1ce87bb0f6e1e9404f8578863b1f1c18e8521048a1cca18ec6f70f0209ec00b87ce82131f1c08487b70e660c7448486f700021e041228afd08c6003456d87ba863b04243db87a5062e0c4c18882a5148504263e387cb062e0c4c1888109001a0e4c1f7854b093e22243998b5b0f850426084831d0c8104263e58109063a173a084c315062210d452f84390e2a042411b4439909e2ee43a743db8456173218ec83706260c5c23540ed86321d1203ec43f087201cc2044007800e01f413d8bb080fb001c13d800d00fa0bd438380ed0f6a09ec32c82b7029a1e8c37287cf01762d440fc8493058e06740cd808b187d03b613d8807058a0e5c5e4851c800f001c3c8878f00de12b43c98529001a01f42f8877d0d721bc43c0872d0a4e0c7423b84e70efe0e0426c83250f0e0f141ea840d017603b443782850b061dac4f7431d8e5a00343c9806f0d721e041ed84d5168a1e1c2068a3910de0a0c18e4227844e1dfa293c06f031e29f2003c793000e140e1408432800f14ec3c7806f0a062e4c00345038a4e17c438785030e921a441328ac28a4f17c461c87490b1e1c3c281c07d0de2025c3c78af700dd004e12e8526801b1cec32f87ab0a061e243f882450b8e1c7400986230fc2222c00687d48c47197c3d586230ee21fc400985030f1209142e3871d0f7a1b4402887d512ca1bf441a85c9012e1fbc15b823713c2173c2ea834b069a20dc416822314e228345cc8b4e8cbf1fc42818789048a171c38e8013090e228c29287d50716197a28cc8110a31188e31185030f120974640463d848a0a622e3c5030f12188c1348215048a1fc2281c5030c7a1fc438e86770b8e1bf4009866b0fde1ef43cc86d105d60e6c25688270326062c354868f0d3620dc2fa886509ae314c40e46a9802612b43de87990da2128c2fc84b30a8e207c1e0808f046e17544168ad3169d19de00987d50cee1aa438e805718ee1a6a354c63d0a0519de0098c250cd71fc42e3862f0df913e624284f88ccf08dc11a8665811e1a2232fc0510fc118f660286228c770f74454463582da309a311c7570d16004a30cc76908bd173612189a08b8f09ec00b87f48b87056c02f418383060952252c0dd01b204f44ba401380261fc211ec26110b5004e00987d50fe608f413d80010fea1bf42e184a50e3a028c39d82491212251422c87ab0fc20adc4a68579163e1882252c75704de2d842a784a50a99170e00987d5047a000437e873b049220d456e87ee865f0e8c271423d80261f543f987890b8e1fd419785c30eae091c29083a30f560a940c7823d0782153c2a5826d093e1c7422e80a311b1170e13580ad0a9e10144ee82ee865f1fcc00987d50dfa0cbc3c485c308c618643d5432f8fe6004c2e387f50dfa1f5419787e08b8f1e2431a87d50f12173437e86190f56027c36887bd0b8e118c3f0804f15f1186604f8789054a18641e083610c4e20b44b98461093e063c45a87568c330a942a7826b17fa15f22e6c247128a1f842e688f90f56153c135826d0eae1c74304c18f014623ec4a645cd878208f43ab824704d6149a11ec247128a1f841a2818f047a2b543d5423d92121cea009c7f3002609ec3c4823d17b221fc2e6423d84f61e24056875708761c744b2823d0df917261228458847b025c13d8789031e08f42ea882d0ede1fbc425873a80271fcc3fa85c90dfa004c2f580170f1117ae13580ad18e1004e3fa85c90dfa17ac00987888bd71bf439d82450426228c22c87e111c21eaa2e4c9630e75171e3c485c3848a1cea2dac88b0acb0914124878d0e0209ec00b8802841f0adc4d88b4d12e502c6144875b1156083a035c245016201ac2d6839b0aca1f922d8c02b130916b61c0863b02ed159605d87008a87101c2068ab90fc9149e149829102b602ba10dc40d0bd5049e02c8127051d0016002821a8a3300145fc450b800a171a276c0050b691236002848c88cf00145f940c5800a031212dc0051721086600289b6842b00144664213800a182203cc00500f1072e0028218815f001410940a5800a085202fc00512650166002805e80af0f742a3405181460f741794025895a1f62011c411023210e2010c0971591001e0028006803f0f74051823b002b175c40d8a84800b119c36f8005014a19ac0118899048a005433b81cb003e121c31e832509da016402b8051004a008426a8b5f0cca2d2c44d8105095a12c433a899b0d65008600f86df000a119c052866b090e18f4276865f015e00844708664815f001423380a50cd6008c44c81cb015e))))) (q (q (q (ReplayFast.packedGroup 6 0x74a3eac49f096215343e5c26b03a5158615b82a50f961cea187c7e1062e0c5438c86e9061e1c6a29ac2510e4a09cc2e482450a6a1f542b0859d88961c6a2b0c9670cb6193c2ce876f068a074c38c826b0ac11f562e48245064a232c2c54273848a245c389425184a214ec3ea827303a217243ea852f095a091438886ab10322c2434786950316064c41b88570ca211743f687191116228c5988713056e29c409047ed854a0aa404a47e1862614823eac68b0f9f074c10e89888ac3153c05685608b17266c0e9451b8a9a0a944be436f8c5a0d2c42b83af06dd0cc6198858b05a1102e15b836f06ea0d2c05c8622829f053c21f43a98816146a0a7c3a9087904ee09d814f0b250f0e1e183588f370d243b9c3470d891d860fa8a608ebf1cfc2b2851e8eab1d540e987db0f0a1b5c3aecadd0fb11d6e4a28c1c8eab074c440826d0ea71e3c56e806e8e9b0664120474b85061612008c773002117360d185cc8e93057c20e841907e21e6a3a3c5690c691ca641b84d68d8321942fa8c5304ee09e4360470b8056163a0accb2d09460562358c52b0a5a1842231c4ff08c613f2302c16b0531162627f84fd03d6118e039820c86870fe42a541d38e521d740e9875b0c0a1d84425874883a71d7423187490fc20d0c3af84ad0e52074c3a684630e920d0c3af87d50c0a1d742438525072e0e2c3a98755068a1624385825b0e8e14bc04f86248b130d0c3af87d50b1218120e9c6050faa0d0c3af84ad0eba1ca42318749167e1d4c2e48325048a222c3aa82b714420a8c153888909a21d2c35881d316421c2c308825b104e1d1c0c586890a5e19ac05a849488c71d8430243438c0a1f3c3ae83430e1609b4394824504290d0e394875d0faa181412283430eaa118c445874d0b2e1d4a1a1c605012e0d0c3eac7ed0faa14843ae47ed8eba0c543aa83130ea60d14084874d0c0a1ac43f1c04f0a911f563ae87d50fc3091439447d786c62abc18084188fab18143e7c7610e910bb62a7840505da1532376c31711ed181637687290eba092422c89090e9a258c3a98c29049220d44a285210eb61d5418b8b3f056e0d14192875f0c0a1f2e4778a208ec309ec00b876089c7042427147c982be0a5a2ccc59916011f1e0c7857c8f87129c25b81488f7f1754416845c8ca7194c40c44e9890a13a23dec22109f113a601a839f09d11eee256852f14f507ce0f984148a7314e41a584948f7320cc21947b7871a21243d847ad8146075a3d5cb530fc91e9604782fb8d121d9a17bc2fb05ee0b3a0b7c16f02ba01623cdc33900b11e6619c84188f170e442a7478987de157a3c0c3110ef30cdc20c4777869a02fc1b84773842e119a3b8c199047e27141604399806a0e64078476d82e20a5a171c2e31179036640482c501b11cee1a282b70c090366189873a80d308fc0f88097046e175c4a080b701b22bb403482868ed30f4404f8b7711f625da3b2c2c50eb31d145e4892487fb1d943ac854b0a9a0ff413787df0ec20a945024765893e131441487608eb31d643c987650f691d663ac84bd0d251d963b283fd0fbe000438388f1100d1d960e787598eae242c3ab898107621e4a3abc3eb181d1d461ec887710a11d3e04786ae8e7b0cdc4d4436786fe0d9a27bc32109ee2bfa39dc31d11d91cce18e854a8e3f0fb418a83788e3b101c190841a895712ac5894715890a08ac4d446ff89861bf61ca854a8def121c08485248dcf086414b44cd81ea03dc36242ed899a0bb420146138442184a1c2c38508351b7e052851082bf057c0b9805889d30cdc1704037866e0b8427480368db70c5428e46d790961cda36ac52f108d111e24284468da30fb42af446588ca08d22fdc3170a4901ee10e82450a262e0c19f807b127d020e3448857010608da1e7c17302be0f3a25dc0f50112042a156c2ad0bf61842055c4bb015513be189851c80530adc192860b0c3e2c1c1b9837500520d34207856d0ae5054e11b827f12ae2184431827d00d2054a003c00709dd05260038148894b001c25240cf800e033a101c00704050486003812082b3001c0ac404f800e013a367c007133d050e00381428957001c25546c5800e207a360c0070ec91af600388148a47001c2914533800e14ca35dc0070ea105460038150812b001c04a46b5800e1de2106c00704191ace0038b488d5f001c46e44d9800e1362354c00716c91a0e0038b2a8d03001c58d4677800e2c8a069c00701a519ae0038aac850f001c143411f800e047a32fc00714d918e60038a8e82a7001c0a94635800e225a311c007110d0b9600382e48ae3001c2b845f7800e17da30bc0070c2d15de00385768b27001c2c94581800e1602308c0070c2115ce00385728be3001c34045c7800e1a0a2c7c00712e9161600385848af32e2c3ed4527866a106223bc3a10831114619a83a10835113e20e807b083511361f68a88888b0e54222444b862a1482224c3170a41111e19b8514888b0f8c177400b872a0f8c0054443863a153a095c41b083204ac0b983cf80b2017c1e7851288830e7c0b88418826f29e409b43db890a0f6a215c2430c6905d62158174880710ac201433f88560cfa212c42b08490036227800c88731134006441d8896003220dc44900191066228800c82df05bc006417382e600320aec15d0019057e0af800c882f105c00643e587ca) (q (ReplayFast.packedGroup 6 0x1cbc54582370afa175c3df8841094e12dc0df81488bb3204412385d8899301e439f435b86a207442644091869202441ad46df85561fb2044c345054a02222f5c10913c5074e2f581d283a307443aa46b58f7a074a349c1d118291a1e36f81d28c7f2b640e94619973a074a309c61303a5174e62881d28997132c0e940ad815a074a2dacba303a5034606881d2838307040e9456591ea074a2aacc7303a5104e20981d28a8722e40e943098612074a0e4c1c903a5084610881d289932ee40e944c791ce074a262c8eb03a5130634381d2815f02bc0e944bf8aaa074a052c0a503a511ee48781d286ab07444644047808e074a0e1c1c303a5076e0ed81d283bb07740e943418982074a137c26f03a5087610e81d2809b0744026423183a208c20f1c1e303a5012e02581d284d313240e941e183c2074a0f2c1e503a5099625f81d284c7131c0e9425d898a074a0efc1df03a5096e13281d2832b06540e942218442074a128c26903a5085613181d2831311ec097407980d61ffa009c01303a501ae035878d1016005c380807912c61f6207ac2a507a230d459e8a8d0f86209203cc07900d61e3440580170e02159422c8909128a14843d787e5062e0d1415283d101130d643fb862080f301ac3c6880b002e1c042b288011076116448489450fb21ebc3f28345108e0a9424f87f70a9618845b6406b851201ac03c8701042a0944390407980d601e40448aab0d690226044843300d601e42b286f70f5e027c15280f510020f741b08627105a1e6c48281d281eb027c555895b10fd022603580790aca1bdc3d7809f0f3a1b6404481d3054a02c44cd880081630f741b0862b10ca1d7c11d40898aca1bdc3d78c6d00d501e6035809f0512159436c872100f2096c219815308961f9203cc089100209b4349807910062dcc31f884f031e21942a14089811210cc2e9806a8113159412d406b8aca2054035883b0e0101ae04484330aca096c3908815012e01ac058829302622bb2058c0890866159412d8721012e098412e88010312074a044c8150b6a1f9403585650f3a1b6405887210fc2228c4b185c90f5e1c0415b8b5102820b1c0cd84930c7215b4042c0f501120d340428637101902c640a8565087620c405842158e0208544b28814842b085412f843304da200413481d30e0224243d7852f0972063c15286190f8e0d545be42158aca0852135c317001a1074181834084a31e3412887ab0ffe091c60489510f6e1ebc29284870e7d09463ff824701461e7436c862b10ca1cfc128823b031e074c135801310021d7c21948498972007a3d5c6ed0ffd1e6e2b2821d17391d7e2bf86950c42062c0c9852f1166215c25384b70f351ad64a78c090f5e1f945a2873e8a87195c31b85650b921d7c290848717ce1ebc505881506260e042a1806b0f550316121805b02b603120e2c1c503a508f61e9840d0d690046008823c82cb06ac0d6803502c920fe5e383b08a4f05bc29345d988ce0a5a0bac37f018d015602a805b02e90f3e20b841c83af1c0c0eb86f104f61c1c1e781d30bb2152c26084c9105f1e2417745d983ae176429083c107220c7437486f9132608dc2eb8841132e0d841a282a50df61bd45a2824a8bb30c4c37c83150df60d1408486f5054a0f3c0e9882f0a96153c24f826f0dd2264c2ec482f87820e444dc8996879f0f3c56e87008fe31c7c37d41d7907e1fc441f882f06260c5437d81090dea0f3c38086f90a9e09b40c786e91326075a41fc82f06261be408486f5054a0c5437d8345079e1c041e083590faa2cea417c521088b091437543cf905e1c1c13d86f1088a098441f42c3866e0b0c1e744458a9e111425e882f0e0e09ec3788b25107f0a04377482f907e20bc222893707e62a22423c973108b1fdc326482f8a9613d4417483f8e06120c375482f8e0213145cb81d28dff1bfc177466587da158a1d3c4ad0e0212e40e9849f04420e9c381422987b2051c114843f096e129c325864310ca20f441582350cca001a40ec4071039207e360869a903b09ec2af87068eb31d643c941ed8a0a07b427e48158dae1f62276c4ed03a5202e401827b00dd110619b84408d1b0f8c1ca8b70896b12d454d44ab92461ba2067c68d019e14b425586768ffb0b143db83970ff71bec00087d28ba31a9404b85d08d6b21d46044137813e10341a280bb13d2013c4ab8285159618cc4338a590d6a28f40a5861d0d4604da3e4c4cf0a262e0c03bc33f156e015403b81a79206069a03dc48311ca24540e984cf00f501c6038884b0e0101c603886fb048a228459f86f485970e04165417797ce05da21ec2430ed904be3e4812f0abd0466207811908791fe61e8853e8fef0adc316883715460eca318c63115f500a615b860b0b622d4405d819b033a00a2205c2b714e207a4204840a8feb12b44d74225844a074a3f9c3f913391fc647981d2860b0c141a047ef84ba074a38ec5290d2a19cc351853f09fa15641e0871c825f0fc410c403b80a6056c097803a8e2f277c3374535893e12c4187cbeb03a50bb61ec814710f909ce2ff857284a3090c1498467042e0a4203cc24500f20a4210fc723048a13d412887250b9209cc29a87270a420c3c10f888b0fde15342a7840505da13044ee8716843f1c8c12285c90a420c3c192871b0ac21fbc2a6854f13ae087a3f7c26b15ba) (ReplayFast.packedGroup 6 0x222c09082c50e3601ec38440a789ea017c037802100762394053412189ea017c037802100762394112825105210476010803b00aa010c1e8809f129615fc4d2405589ea017c0378055023903ae15882e7066a114421484188163027c0a940558a3e120c021802109ea017c03782a5013e1cbc3568c6d044a015430c8709016210ca021c04301d504763f086d680ab13d402f806f044a0944302402180aa00842f580eb906a1cc202ac52109ea017c03780210626205418a800500aa075c41a86ad0ebe1ce202ac4f50626205418a800500831c14370875f0fd1008601d84f500be01bc07180210dae01042de84f500be01bc36b888b00aa1ce42448731056e01de05d85c50c6e160c21d86a50e11015627a805f00de1224002800909060b5c115839708761fcc03b829700aa0642020c4f500be01bc01086d70912222c071803b0e861fa4241822b123210343d987c9158d008601088350e85008607184f500be01bc2b2809f004220d463587308043122427a805f00de0b142408a6500422b6c27a805f00de29941628739189a09b44364021831e027c0a083d3148a08cc41585d7004e16a42dc884100420bc40888c09023a010401f87390b0a08ac0f381a681c7001411740cf9416195442089508077002401d40898d662c5c358405f801209ec01dc8350e89001631788f1000900ce35d80ce800b002401d805d00be0014219803301120a044044089848e0224053c225052100ce002843300be017401d80090e86022412882810dca1e8c3da8727006602961528754811312e429788e500121ed40dc8032800b017c02e824709ea00140098089102a063c3a188490e1102264b2805c80bf01744b284f500ba20544a38247091200ec00482470e721d14398840d056e06cc574818f0e1209445cd405d801213d402e403b801213d401d805d80de09ec3a2403b862e091c292876d02e2017c284803b001900ce4b286d68013002401982cf00ba029439882a5104a063c2a1826f0bb21c2202ec03301c61cc40718009059e13d402e8089014e115439783d1054a26cc32d8aa101e9038e27a82cf00ba022405380090066120c07587a90d9a1e5c07a4089814a00cc22a8009059e1d0c1e880890e61029e3f4838f0f990296317805c80130174052896300661cc40528009006601741cd845301de20ec4b1873901c62232004c0a500ba0e6c2298963019a00cc16782b713b6002411186630cb61984432864f107a187c52589a70e5e1ab40908ab1109e02fc0d28235046e1d0c0c586890be2171c053400993b60024090c121031e12a40c6412180ba258c1cd8033034a1d0c2538bb71105002602e89630736114c0cd89db056e00cc004818f032606943a1812118c608da090c01b0b9e1754316882d047e04841b941a584ba2eec1a18a50801301744b1839b08a61cbc0cd82b7059e13d42ab8009034a0d3405f8373162218da0d2c01b056e15b40d2866908be193441b81bc80130a9c5258a230cae002446b41a580360adc2b681a50cd2269c3198615037b07cc23541a58d8a1abc50982f6814b0174317873680bb13d40d2806f17da01744ed80a5085a1c144f8868b098e093a052c4f5034a01bc00b82cf09ea069403786e9028e017438286f30d4e08a419086eb103a0e9c3a8405d80ba02742e981bd014a2e5c16940a5837a276c24d80a4837b069427a806f00660bf402e809d0ba6063c00b8adf0df10296169834305dd017627a81a504ea01ba019c03306660cec4ed81bc806700cc27a81a500de2c7402e8359014a0b3c00b849c806700cc22a850b0abe108c0cb84811022029458e81a512120e8c11882b305b10296052826304ca00cc0dec2ef102206f402c40a58086184c0d288f10495017601984811022016428e83a309ea06940378a0f0ffa24dc58e82cf014a152c00b86f900ba12aa052c4c3040900ce48380a509022c74019845508f22bca052c481014a00cc4838b1d08fe11e427d40a5963a241c1d181a5006613d4037838b0ffa014c24082cf0a0e02941ff851508f2127c16e82a1002e0cc2283c4f5034a01bc1678b1d120e0e8c1ac842d093b1e0c37c442d834a13d400b806e86b31c1400087dc86631c1437c83d1068a18a41ac4033920e0e8c0d280430066092a167c1bf059d0bf637a80010f4d0b3e21684f5034a01bc00b82cf0e62092437a42cf88aa10b427a81a500de005c16782fd04920c5c39b851d13b615742af833109ca0fbc0b7847714a10cc628383350ab60fbc52842fd8df21bac1898b5a859f10b427a81a500de005c07782cf0fe2092438f8738859f13d40d2806f0f1a005c0c982a5056e02243fb884705fa180c4908331059d10b629084f5034a01bc00b8317045f20d437541bf8212241a0d2c1a5163a1b5c24e81bf045e017c2af83f10a3208ac1d9c73915b61baa0d2c1bf0456069439841bf834a2134240851f163a1b5c40881bf093a069412286eb0e7e2b6c39c41bf890204243a487890e7906ce50586550c16193431682a5056e27cc1a283b3062e0b3c2168ad4834b069442581be834f069c0d945d992a2217461741a590960b1415f81a50e72238437589650bb21b5c112818f0f1b2114505475f868a1f8a0dfc947037d1d5605180b0837f1bac50386d7013e1cfc0df874318d6159239fca0f0e6106fe04f82a50d5a))) (q (ReplayFast.packedGroup 6 0x29741418532824b1fa445087b28243049423140ed82ee2ae2054c0a90031001e40381bd0fbe04840a1839707360e043da87070fd60afc0978007101202ec076801902822bba076cc1f06b5001e05d8807000a200c3d186e501da08dc58c809b000d03b605d83250b9e175c40d85db1282191c34a82410ed6128c5998b2f03e204643114007900e001407688030f461b9411a814d0482177441e84a3165e1a24003414d900e00143d186e5033205e416085690362170427881e7033d04be0de87df100e050c1cd870707021fac05d8121000a200c1cb87b5064a1e8c37282b700522d4416386610d32175c32a819b033a29c40978809164208dc58c809b0ada1a043628683024a0f5428b8b02825f201c1cd8707000a1a4c09789fb0031050e3a281430e0e04840df814d100e001440187a30dca147432c84e7179202ec15b802916a209e413b8493058e175c0cd8680837f1e4c4038521048a1d120a1c745100e06f44b187de827f17bc34a827704f2050a090c1bd0fbe06fc4038313000a200c37287e10a3a1d145e48249048a25b418c82710e0e1e4c3f5868b104e02ec0c9818b02421dec06c8097027e2bb20dfc807062614744048733000a200c3a2848717762b7426241bd900e06f438381bf062e07ca0fac251003106fe0de8707100e06fc3da89090e8906fe0df8807000a2cfc40141bf837a1c1c4038809037e317440381f38a4209243a241bf900e0014401824711f225143da87eb064a06fc4918018837f201c136854f07821cec22c8744837b201c000809f0f2606f400c81bf132a20243b2826d0a9a1ed42a7849f0eae0d0415286b6837f06f400c80010f2606fc41f8808837f00044038793000a200c48f8745048a1bdc3da84ad054a1efa0dec09f046e175c2ea881b105a1a5442081bc806f091401b41bd8002027c0df81bd101106fe4038005100612b431d41bd8f26201c00288030eb21f544b941b9816e020c252860d0b0906960a5860d01b906461f183ce831b131c00c418984f215ca0b5cc2f0031054e01a8354825f09bc2a7854d06821d5a093c3930031048615b84ad103214bc3dd868f054620dc42b8a710cd5047628b8927046d03ae18882c30ef1038e0b5801881b70e5431f40d989da0062053c0af052902763f78256810707d403dc1eb09fd006600c872280ef020c11a405f8b0a036a02ec46700ab071412a40198e12006412482450dd21c3c00b827b0e4d006600c8458808708d45cf80218d1215ca00cc0190e1e09ec0108727002e20ec374402180321c3c010827b0e4e005c3748719008623143894043800a1c841928b3f0e4a25142b0871a80430064387827b0e4e005c22486e8803311640028721043e1c3400c803700421bdc38980050e4212c43f0871912e6193441b89670b3900de10e86188043001439080190dee1c4c10f870d0e4e04bc0c486d10fc215740fb871b0e321864258884680330014390821f0e1a245c00c8725002209842e487d50042223c393402181de00143908713064a125c26a8b4b020a1c6200cc9170e2600143908b3f0e320064393855f12ca1724138855d080e1ba4434871a8033245c38980050e422cfc38c84ad0a5200643748c1305d6125c38b8b0e80330014390821f122e1c4c59f87190e1a1c4435580cd11ca08743f7801905961c6a00cc529095a0c941b68b5f081a0afc26c886f050a133c354847300c2068c093400986fe0f845574005801213d400c806f04f6008439380050e0e025c01b814d03f21962010c03709ea0064037800904f60ff440480050e0e05343d186e5004217b414682750076027410384ec8043205c58c8020807709e413b86bd1532034a010c817107a138404440198076006412280050dd600243a2803700421b5c633873900861d0c10d88e50502287a021c019048a008436b803b000a319c39c86eb006e1cc4004874500ee0adc0d883c70a760a2438485e903a212fa010c019048a0014375803700761cc404f80430e8601542eb85d510ca2104416894b12a229241e087090a2e12fc136818f0aa2127c0104055803209140028a748087006412280050dd6265401b403b963a00641228005006e13d440a8a0f076500de0df8037062a001422980ef018d00de01d84f500ba00dc40a809f00861ce4514875f0e6100de002805d0086015401b856518ce1d0c189803b00121d1435687310e7214a415b8b510176066c0ce849506960d3402f83e107420e4c5288709091e025c0fc86af0afa0a1409e81930d3d017e075836280bb010c02e4037800a002427a868b006e01bc13d82f501b22c743da40378086017c03d8481006e283c0cb407b80f6010c0c7803b000a13d4398873918ce205404f8a4680f7017c021818f0d1600ec00487430e8a1cc443586d7063a21fc281405f808600ec00484f500aa205404f84e308a60c5439c807b1452017a03dc0430e7213d402a88150076063c49c85d71082173c271809f0d160d1451489c1078201ec43f87b880f71d7c3d9405f8f6a1d7c3f540558626114a021c019000a002427a8483048a01bc27782f4806f001400480368077001400c84f500121c1c13d844500dd00de084803680430d4c2df401981c600ec01084f500be01bc02a88e5014e1fbc219804307b20062021c021008600ec02a848909ea017c037811d0dae) (q (ReplayFast.packedGroup 6 0x250441686a511a209ba0d8c9fb03610bf60608025041e1bc4138878705be0bf43bf42ff8182009410786f104e21e1c16f877f09ce0bf600388b705e50b7e1cb8c6e85430304012872d041e1bc4037877d0d7214742438be70efe031c3c380290bae08d2107c89d107506c6427826e82ef103405d84210b4e1a92060c0c10e59042626782f2818301bc084877f054a030444e86f1013e0a8435c877d041e0b7c25687910a6a05dc3b1826f123e2a2c2be85cf0bae1a2442081b10d9d0b7e084877f0d72030444e86f10ebe1e1c03782a5013e0a84107831505be193432a88410a92145c36d84e717ce277c17e42df821225cc3bf420f82121dfc0378b3f0f22030444e86f1013e0b7c2a783c10a36252a060c0c1128a04243bf82a500de1bc404f820f054312c435b420f82121dfc037820f167e1e4422c80c105420b7c2a6869105ae001a16fc59704dd0a8659f8791064a1354150420f88960306084877f00de1ae43c3875f0de20bfc16f8790804306cc15b820f10722fbc05f80c1033a0ca401042ff82121dfc35c875f0de201bc0328459064a158216fcb3f00c90a8608288ad093e09bc2a641098212121c48489f50de22b6c3c341098212019437884870d722d143c38345009e250c1508be3032e0b7c013886285fb0c54114837883730b2c1794115812e06e2083c1070805040e08381028033045400c411382260062137c26f003105a60b4801885f30e4400c42f787ca00620aac1550031055e0ab8018808f011c00c416782ce00620b0c1610031058e0b1801884cf099c00c425f84be0062136c26d0031012e025801885eb0fec00c41018202006207fc0ff0031001e2af800685e7157400342e98ac6001a16ec3f1000d0b6e1d2800685b313ac00342d7883e001a169c423000d0b3e1e4800685971394003426b89be001a058c001016102d6002826a810b02d4042411187a60442156c29b05590b0e1a383c2856709ec32c4187800a061a116c22d0a6d07660028bf082a3001447f406b800a01aa012c0250f0901961248448806708d440d85ef04ee1a542ea85cb002e08240ec87c504f20194019815083df0f740518c2f103615ec14d813e800707bc00142a78e6a062613b818884e71ec400287ae84cb0f7c17f42638dba001436c424b87de001a11fc017047e0f9c2a7825b049508fe11f8bec84a31c0c0028700849f1e7c002879c849709d4377423f84b608cc1778341061d08ce1fc863e842b028404786c4822302640a081108093085400c4025804a1f6c002875c804b005c37c87db000a1f6402487dd0e6e009413d800712121e9c124844908b214844a2832518220adc51a8888809309ec0038bed0aba096c2da8ac5080a012200bc27b002e001a118c52f14a908be560854084530fb400341d1812e027c0e88018843f30244a887b6822f045c00c4205803213b421941f987d600620b5c3e9003104a60e2815f0381016e12286e6801b14ec36e879f0f1e00343ff8b8904ea10cc02d818f046a082424884b508ca175413c82770f8a14b429582f90b96188c03281d880b71e3c00687ff0a762e2436e879f00b61a6c3e88019027e171c40d866680b71b743cf86c117e900360028c49000e04a40fc805b089a0e241f68b71066a00340b784e50cc9016e00281f90452065c02d87b109d21d0202dc2290252001410f8b71066a1f9c0fc8c49000e013440282b70d16098c102866310ca05ac02d84e50d0d081615b800508d61d0426782210a2105ae0b78263066a00143a082210a22133c23586610c3e05ac10284390be61f6a0b5c3a1073a05ac3ed4229800a31240bc421f800a115a103c9db000d07e6002878f18920eac00341cb8a16001a094c00518921e240034075845610f2026c00503960f8c0fc84bf025201340eb87db031e247c2ea882d00ea282c3d8407580ea001c02681d7025200143ed81cb07c6087c219891f0b9e0cdc4198345040e1f9a10fc1cb07c621fc0fc4207882e0e120c8c0bb0fa501360e583e303f20ec4026838903960f8c0fc8441000a04a410384be809b00140e583e303f212fc09481710882064420e82e708320cf41de804d040f00643f387b10c121f6a026c26d009a0452094c1f903960f8c0948441063e2eea094c1f9039610ec00c8733093e0f8c25f81d7012e2cda064c12901be0d9c0644205863e149a0e5c1cb03f301d400380051891072e37f81f9039600620fcc39104da2dfa0e7c22b088d072e37f84bd0e6600143ed80a30a9602b40c78a470f620cdc38a8740836302641db407583621bf403a41b1898601d641784df0ab612f439984df089a00141f881f9126e144455481cb00b201d40e783870362065c174830705b507e625e83f30a9507de04f82f283e71324506874283cf13243a18737167e1cc20dfc741037b0014264419f87a2151a0bcc455000d05de2a783e30d2215320a6c78b003105161238012828709ec0a186a10d46193c3b78145068a167a0a2c1450f0e091c2c58738828b251c4a282490e59050e13d84d5153e050c35c89470d99050e13d81430a6a140a0a1c4d50ab2104454f81430c9a194441b8673159e1d84587891b05720cac139414389aa1dbc22f8a5708ba064c0c581430cde16220a1c8370fda215a09acbc3003104be20684d5181208f40a286210afe04d434e8645153e) (ReplayFast.packedGroup 6 0x32420e413f84fe268c13e802b0c46080c1a684708213001436a84330fde088c10782f3026207ec08580db81e6096202bc00b12ca1baa00fc7410e86015c00a84b9031e007c39b4057802a1d0c002800b0e5e1ab439b868507ba015c37581f70211015e05183dd000a132412381450bf610cc2978b791166062c0c9868f0d2a20dc3288b47174e11f404a8856808b1a2c40240158e861a2c00580e303ea088a006c4ad103213cc39b400b80ae003400581db009a01e456e873305420abc1a08269047e0bbc12580db077d00360ea81ef0016076c02b800d06da09c41598702801b07bc00581db00ae005c00682a30de61a9c12886fb06260b7c25684e70dea09d415b8827031616bc09f86c11036194432e869b046e2d3c53885f90e9d002e02b801502b2015c0ed8025002a06c400081d7045e019436e879f0146013403c87e717ca1ec40058c2f0b9e0d1442b872904f2206c2f78c53008a15dc1d78a36808b30bc2e7834510ae1ca42ed827901462f9440d85ef0baa187441685d7108216e43168c530aee16042b9861b0b1a057425084af0c460f2c1da810f008a0d7a0aec34508be117434482a9017e0cb41bb85ab0481002e1cf806500160ba40b782db02ba1a3420e401583aa00520f7c05700ca00320eac05715ba01ac006401580ae076c0d8801481270cdc1298446802b00543fd8093004906ce11a8b9f110607540a4409380021a9c37982a304a209d40f78092802b005401240558092015200ac00d000a01ac48481b3014600543f48be50f6500561ee84ad002900360068804836701e400082bf0dc21e843f48805068a092418b89090a4a0a1c18c82a5056e06cc0108a8b11fa062c25084af0ad21b142c3836f0c060b4215fc065001905660268add00f1040e0c787ac8103066404040db863a0c7c081405780ae036c3a1804d01cb2b7426440db8d16015e3a0872d02b200140de80170dd60c5c02b80250fc2036c3a1831d0e660d041348a510496039441140db8d5a1cbc342813f13ca1b0440d818b0d3608dc25984a30bf2085202bc72d02b2015c3a18bed04b616d418780db07c60ac61a08a5080af06f400286ad0e5e1a1440f8056855f096c221416f873e0b3c16d816f00b21a343cc400b8496104c005854a8547075c38242a184de110a0acc15905331d04146cadd037905660ac822f0e850a1e3d9822f85f20bfa0edc0290f1d015602a81db00b1070e08b805503b6070a0acc7410d160a1c014411d8a5e12b43dd822f06ae0472084c1b10e71024e1a282af0316064c08485cf10361a5413c81d5165a128c2b886c50b6e024c05f85908213064c0c584ad173e1a240ac869b0d2e17d430e827904ee15cc105828d02121402143c27517a109762f388550395095e12286f684a7054c20d420f8fde0bcc1078222844f09143f0416181c6097c149415582c2055402c804900a903e6195814b04a60eb407c401981fe0062111c007052a0b740574103883a057408140e581ca1072107c2cf02bd07c60b1829280970bd40258116826b15342a78405068204d20edc04901fe095a0e1c04700b106c61148006835325943ee419d8446030a0cac5cd08cd060e438828e82d3049c1bf80e318aa045a027c345009e2e120a9c30d000a12640268005100a0f843ed82f7093e0f0400ac0a3002a30ba09ec485066e224209cc24302a504ce115804d000a1f6c152825d019e09b409981210af104ce12e818f093e19c2067c18f019d0486121811982c60a62063c3c107a609b42a840c186fe08a41bd40b990fe031a037c3e310fe312200cc01903b60962014cbe3005201bc637872c810b13543478697106e1a7430e84d702422902037c72d01de1dfc03780c70f2212b406080250efa1ae44b186f116961e1c15b80bb16a206744cc80b913f6025c16680690baa1b54099813d010a14e441683df040502e603780c1004a258c3bf86f101de2d2c3c38b51033a02ec063879100521df435c889915ba06544cc851d0a4206a405c812702320ac41808309083610640e182dd02d2016208cc02901820d8c01240b9856e12b419282c701722c844448a210aee1344151861680530304012838107361e1c37880bb005201bc060802506260e5c3bf8325018e1e441cd86f107021e1c15f86b9030612b439683190d1606c408c85df0bc218744a086470a0a1dac106813917ad046618c83250482066423984cf09fa19bc33d8679060e160c323876b02320a1a0d8c52f10322a7434784cf0bb61d341604183830607c41204183830601bc060802506260e5c3bf83250bbe18740f64183818e1e44256806e817302e409c840f0c6100a6060802506260e043c3806f072e1dfc15b80c70f220e6c378877d0d7202ec5a88029058e067433086990cf2195453884ad0fea2d3c5a182a308161024311862d0272190457d40c78182009403782fd091a031c0c183970702089a0c1c2fd018e1234150818f03060a0412d876283070bf4140876303061232063c0c1004a1234189872d041e1bc4037831d05fa1354002851d05be2f9c3bf80c70f0e259c5638663080e219420d844f03620c12183c69d0c5a02ec206830706e2133c49843078c5a176c05d840d0ee2090217fc26f0a9d0bf639682fd0182009410786f104e21e1c17f831305e60b6c5df854b0a9e127c0d885d70baa)))) (q (q (ReplayFast.packedGroup 6 0x162024c00504ea10cc13382f304d6010e5ed854e8067076c00084c9041212c40c7800f109e09d42ea84330b96099c0db400f8002005400581db001e00a6035824f04c62014427881b092217bc34a83d5078a220c291400f80020054005818f03b6005c258884f0b9e17542ed882d0c3a24f45b386cb00661ecc40289090e09000600a800f03b6000405380288077152c1038bac8053150c03c400183b6003c05381db001600a40078015007608fc01280010e0625a449186f5168a1fea01dc1db001600a4007801504ee00ec01289630aa900ee0a383d3014630bc573827504f2173c2eb85d50416176c2dc8841105a24f41788ba70b26047c2d982ab01fa0d7a014c00f04de04d200fc4cb115d003e0ed8017001e20140ed8705002a007c014800b028e092445187b300d60bac3d086e104ee1b04325866300760adc57d83d70c0e29c41058408807709243f4897b01da16b4169867501c206041084029900a02a44bd401f83b6003c00a800b004a2014382824900d61e84370801f005200ec3d94029854a0c9454588250326062c344856f0b4a00a402085f5054d00a64b98bef0042041432684690bb6030a00fc805049201ac3d086e1063200ec3d982a5003e2a2c02085f510ca1cd40144041854a18ac32b82c301921b3a01dc9091009007e1528325003e080445d401f854a1e843708ae50bea00ec153400f83b60054005801f001d00ee43285e3046e08d40c28689010206b2007c049004a094400783c107b201045f6400f8092018403e84b7094e098c1278251001e1a6c34c85f510ca16ec3238235046e062c03481470aea085401d80730085003e03c8273090a00d425b84a7093e00940358263049e08844718b33011210cc17285ff0cda01540a3800f030a062c0a481af042a066441585ed0bba196c33b8241017e016a007c235104a175c15685b90142003c45f405580820bd40b58b7104d6143c19d805480c301f425b84a704c6093c03383d9078a14f430880b100c21a3c34d886500ed02c625b84a7102e236c11b8c5f029101862f6867701a609d403080550865019e03e84b7094e01ac131824f01621a6c34c85f510ca16ec3238235046e062c03481470aea085401d83270087019c02140b1896e129c131824f166602c405a882b11b6062c10a40b5966617b4321867716b2034a058c8e317ed01f6131824f104e01f42a3869b0d322194323823700d2051c3d282ec80fb0f64034c06b04ea2fda024c3d104c6093c1288079044203d41398035090a012425384b700d21a3c34d86950bb621942bf8235173e31040c2818b08b615bc0d789590b4a0664061406987a2098c12781b3166602242e785d710360b942ff88370c8e17bc336867700b60a2c13b807c80b70ae4246846b03d21052024c3d1104e151c0c9818b0d361a644328647173e1a242b4827702761d9c43e4029846a1a240c4401f8016076c00f84ad07b2151c34a865114ae1a6c34785db127a1b0200fc00b095a01241a8801f0de61a9c01485ae803f002c00a8049095a209c0c5819306a2016c21988190d1e20dc118801f003a006c36e846f05d5016e05484ad031a22bc1cd880e809312b4012819f0d362194617802501b20474219403983ca0784023817f0071010602480a90081005639680170e820a343a0872d00160054375805b004a01a4053c25b17d901fe13482b080d308cc2a68ac30561016e0298147037a00144b480a30e620cbc61785d704ea16e4179872b05e207ec12d80da80a709bc2a68bc50a9d010e1d6810c808305540e14015802a005c39640158e5a002c3a186ad0e5e1d0400281bd0d0a00541ec881f0a8d005600a87410dd60e6c0548743000a1b1a014c8270326062c00fc52f10321a3c34d8865084e08da00ac741037a1d04012800b0052001439786ad0e861a140cf827704f21a6c2fa88650e6a010a005c015009a002c03c8add0081002e003824b0082005400f81d705e6014c005801504da013404b8af70991014e2a7839506b9010600a800b0f96153c00382dd07ea029a00fc00b0dda1d0200ac00b002a007c0204051843a015a020c805048a112c3f482570f66089c3ee806b0082040c402824508961fa411387dd04ae1b84071816100b610cc02982dd016a02c4382404184ae1ecc122821d052e05c4020401f800e1a2c114800b002a014403487e701761b743cf80cd05ba0864125840700ae025c03f89fb0fb6173c2eb85d51036176c3168941105a1a5412080c1086614bc08487b1062204a402c801f0336301c1a6813d1712117c36a845d03260f7c2b3413d859604f2094c173067210641e0871517121512084c0bb13461ddc1ba802b059218e4064c68908c103063f7812904a901a616e824500b60fdc2904051802a1a2c00582dd043208a402b8069018205c4381822700a21be2060c21900b60a5c121870280d31bec3f3817100b5015e07181f50529007e18882f3000e0b3c16d82dd0496057c02c8b71067211da00ac7410e86002c00f8005002a015c04b868513f6175c2dc806910520422034c00b003e005402b89fb0baa20b42eb89410b9e176c43280050d0a1324356872f09de0c4c4b2835105120f041e683df01821ce405d824100d211f40f9819b08ba064c15685670a560d342df40698bb602ec1208097027e01a2060c2290182) (q (ReplayFast.packedGroup 6 0x1a2c0de800280170a0400040038052000413d80e70006002c1308502800700a40de87ff009a000c000827b01ce033c3d883d30146063c0df823b0bae25042dc800f04a202dc0888c43047200fc3a5400f890a08ac09c400b8ffe061c3ed40078a060002001c0030d1600a2001c00104f6039c264826d002900060088003000e002c000800f07b2004c256854701961a6a009c09702820f641278263046e173c2eb881b128216e434a86a5021603cc009809d0865004e04b8141117e0f64085852f09761b5407b8265094e17dc2b88587180e165405289911886018c0174003801e000400181f50526055c05782908007004400980030866003c0c68649001e06340008245115d000e00384ad10321a3c2ed893d000e002c25688190d36219458c8235031602f434782310ad21a6432386970c3a17942978001001e0a2413f808308c6164c00180f88027003c00081f5002203340de804909910046003800b00b60f6400780010512009400886f90d4e1bac381825105be12b42a386f50d2e1a64192861d0c8e1b0c21a81ed102610fc08d820c802300940008055000e003c005801100261d044b2873680631fbc01d4013800e0004007821d00160f6425685470d32191c34b861d0026259448480310f4d004e0038001001e087400583d9095a151c34c86470d2e187434a86510d1e20dc00987b100630c9427e84cf052e0ba409884368027087401a889f002604c4233803106160652018ca0d030a06ac0cc81fd08de11b417482b509ee10da009c21d052d004602a81bd099206fc12782630fb608940088013086600f40b6846702b60b2c174805d0636121407782730062127c288833f06060b9c180842507060df406f8364806314bc1ec85450d2a1944525845f030a062c1ec852f0a8a1a3c41b85db00621b5202ec50d0a262e0c0ef86b5067d00f61128296804b000402a800700160094375870304a22cfc37a84870a4a248c1c586fa804b003c0008025002610ca012c0a3000e002c1ec853b001e0004297805d099212b40cf867f0d1e1a540c588370462194401e87410d5a00944b886df08b900f602e84c9043a028c256867f030a2cfc0cf86950ca21a6c2dd868f046220dc29789830f6e062c0c983d9052e04c41788ba7007a1ec435f852508fa133404a8470807b242401e86dd012a25c202ec4f5000a089400881bf049e098c05287b1006a121427c817903be069c165850c80b7003c000805503ea07c4148821d0dd5015600b86eb048a1c0a01ec30b049900c6043808f0ad2168c0188199033900c61218011043a06ac018829708ce03a416581ff03ba144419f830113b20d9201dc05d098100b606b80b30b1e15b40d2832b029e1b3a003c007005a0004005800f100a2594382803b0e86050404b8271024500b600781d30001001e0078001001600b400387dd007a1f7400087430e0a20143718924807b2014014814508661d0c12383d301461e84370821d12121ecc4a88b57148e18ac3138027030a064c0c585bb105a06d40d5831902fe25cc24f84af0942078c266803d021d001e016800b001e00043e5854d04d2153c08383b9000d01260e0815702ce072a022c1f5043a0482016c001001e00b401dc1f50e861f3c40240338476175c2ea8957108220b414f8a3d147e2894308402d83ea02b4029854f043a26245ed4029900a00144004025800a0004005896505c6079a00bc243048e1d02007c48d0532003c1468044801f003c00082890016005c01280e5031e13d4139825103a2050442782390afa2bb42e782c9106e2f82012c00b0002003c00b818f04da039427a8005030e09cc09980210af21f6c0638af0802f005c07240218af208ea00bc18f09ea00141288017030e09b42e88032802f13d41288005031e15e43ed823b12ae00ca00ac54d0a9e07e40a840118522170c149400f802a000400580290ede195432888410d2a003c23a80110f6620144a881a8802300a427a8015000200b40008029001e1dbc32886550c161934008843315ee06ec04380a3011e0004121883715420054005802112ca14843d3838f002e3042010c83715421f6c00a87b1001622341c187e7002f0adc3e0836f02f61aba007c76f0ca21a5425884f5002a0004005800f002e090c0b1876f0ca219cc010802512ca1e9c3ee87f504020a5a012c76f0ca219cc3d88805004a08043fa40218486058c3b7864d106e2a8432886950caa182c258818f033e1ecc40287a1064a0a9401082d50fd2009c1c780f1010e15f2007c001001e00b63a0848b10b100a600081bf04ba1322012c00f0242201412f84b9120a194c21940158002005447c8740802f1d043a18965033e1cda00ac0170992002c0008909002a00d4121818f0ede195c32888650d2a08ec23a8087014620143ed889f073202ac2338bad05b20bca00bc001006a090c1158485034e240c16584dd0a190056007824302c600b42648909100a12c40c7876f0ca2270c34a8087033e0e643ed400f82c6090c1368292800300043a9800f0002002c00b818f002a094410488a70ae900560078001002a002c0128add005100960c78147046a206c2f789490092009403c818f12c608d42ea882d08be127c01d404995ba01e403580cf124609cc019c7e703720154003400f801e00cc02481da80ab0b5c1698151045a) (ReplayFast.packedGroup 6 0x76a00bc0110012000c00082570e06004c00a80d90a05005600089fb10862c02009c01310090046008801500020194624401580220004281800302e21fbc2604011800209ec00881db0006001c01b87ef08862012009c7cb088500460ed800300120004580868f0d3620dc4328007006e1fbc38187b1046e27ec043812701c6045c02581690226011c3f3810101fe01644b3801516e100260df8001037a312426480750992000c11081bd0e06002419b8011062212140e78093012e054c0ec80eb0f02105c09887e7032e02ec170802701a9002638180030442007c00b800900361f9a004c31b00060dfc009800903b22dc41b580d0803f1c0c001822101de007c0ba87e6803f000c00b801b80a2271c1664017800600043f7850280270e8419a812a801f000400980170a52003c0df872f0d5a1cdc37584ad0ff2027c34d86970ed2225431285830c3a064c0c582a9068e0d2436981a50d8a1a7c0f58a3a801f003c0de80010006004c13d81db002e006c37c87950d9212b4122821d0a52007c1928023063213641e283d50042022c55d84d30c221a2422f864d060e0d3a010c6c900021e5426c83d5078a00841b6802509a617dc2fe82bd0c6a00ac0a589ff0b61009619284ad000214a443784fd085e19ec4328583017a08ec06b80dd0506062c3854023864a12b400085290049007e00781bd0002000c009827b03b6005c00d86f9048a08743d38487003e22840c887d30042086c2068307013607d414282830b4e1904147812d0262017a010c003000206443e9821b060e07d42d38182803f06f400080030d9212b4294827b0051006e25680010a5201c43fc809f0d361a5434b88950c4a160c328861d05360aa41a3834914561b4c0d289ef00f6080a007c001002e14a400987db07a2003c25687f90d32191c01187db0e0612b43fc86990c8e2a441e886950afe023434b861d0ca21b743cf8579053e28f40418202801f004c38187db0dba1e7c00b8579001e0a9400d400f802e1f6c1e880130e06310c00086dd0f3e0a0429489ad0af222545c084a7096e18843158865050a00840c5856b001d006e1e88c43000214a400d818b08b61fe45bd868f0d2a16a43218a530afe01b42b4814b0c69006e0008769094e0a0c1e88c43000214a4154801b0316116c3fc868f10ae294c3b9401b87a2217c51985a90c861b4c5004017802600040018017037e1d0439786ad0e861cdc3758053028208f457a87390e62100426a801e802f000413d81db002e091422c8017000206f413d81db048a004c00d87dd0e0a00b40a0823d15ea0492016c0030e0a076c122821d03ea00b4192800109aa041424f82c5013e000c01c8185148d00b63d980010f421b84122813711421fa200dc00104f6076c12280030b15005e2cd87db00261c0c40286dd0f3e000400b84c909aa006c1528325020a027c11b8a8b10ca010200dc001100a005c264827b03b6004c381801b0fb5007e1e98099028200cc621818b003d006e00084d50dba1e7c001821d013e00cc0c281930316002c219801b0282007e1e9801f142a0d8451e865f0dbe198c41b85830cde045200fc6210c56189c2bf88370b06187432284d70059006e3e581c90085005e000827b03b6000c2b24013800209ec0ed80130a7614a400b81bf0e821cbc356873709ea12b41e887f903ce1a3c34a86970d320b8c34e857f0ca21874323891b09aa290450684ff0862280c17d40178002004c13d81db002e007c0de801b172a12b4000852907a22cfc3fc86950d3215fc323802f043e136a017c003043a00040fa89b50f6e136a00dc013003e06f4256800104f6000c294801b0d9200a6042892a803712b400180010a520f443fc89ed0036021200fc001002609ec3ed848d07a21b743cf80010a5200a400f82a5167a168433e8a8d094e12dc34a83490ca205245054029800214a400184ad010a1fe200fc7b10006076c10e801709920f6c0be84f88027000c000827b03b6004c3a081450a05004e009848c803b068423d40138026000413d81db002e00743ed875b03790076009800104f6076c00b82a5003e06f419284d5020a290c25784a1003a0a7401483d312a218842bf88370c8a135c36188cf086900a6001821d03ea046200fc00104f6076c00b88050006000413d858b03b5004e000827b03b6000c01480130e821d0c39b8731005e0b8a009c00104f6076c00b803b0026007c22c87b0803f000c01d8013000209ec0ed821d006a0c2c171801e80771f6c48487a68027000c000827b03b600a400987b10f6600be0a181451865004e000827b03b6000c10e8029002e004c1d1838d0f3e1b74402812f0f960462009c909000209ec0ed8017005e0f4c001821d005213d43cf86dd025e1f9c00981850326062c0b28199139e196c33088210c8e024436187468027000413d81db002e00bc00180290026127c01d8487100a1f2c140843310e603142158059038a09642a983bb174100ee01a800104f6076c001821d1186240c30740138002135422f8a170c9a194441b869d0ce62b3c5ea8aa103d20ea448d82b906460cac009402f83b6000c0224029802e132401482250f960a42012c4d51539005610b81a3039a0da40ff400395ba000a009c5fd0c0217dc2bb853108222902008c0e3024e1e02007c5710d8a16dc07d82ba8007))) (q (ReplayFast.packedGroup 4 0x140c001800100361f2c0e34013800200140bb8008802300244028005000225ac34d886513f61c0c3a085030002006c001803080130024000400d8dba1b244b286a680130a04004400b8fba1c144b288048013000c102400786a2003c002c0050012000c3ed800104f6076c39b8037000d0016000827b03b60014376800a800b000413d80110016076c001801303ea038c00e800d002e0f040018005000214a40de86850dd61ab4027853f0e721a543288b470e620214200401781c6005c02b400d80060004004827b03b6004c0fa80e3001600740088433037a0034375401783ea0064057400b8026000c0058bf68023000c000827b03b6004c07181f5002e004400ec21d0c79005e001800104f6076c00981f5029a2012009c00117fe001c000827b03b6000c0098017006e1d0c03f83e30171005e0018001100a01bc2094013800209ec0ed8003002600dc59287428027000413d81db164a2012008c0530e8500260008011185a004400489650e81002600480110006004c3a184ad00021bac00b83110e82138c26a80150e3a049c3ba401780221bac00180130e8600243a08313002a049c07187d680271f2c18e8ac300fe1542008c0090002004400b8065189200d403280030002090c00988af003a11ec0cc8598802f000400b801b84f6) (q (ReplayFast.packedGroup 1 0x6c00181d3037a0004002801b04f6002400380030026002c006852912d612b40424013837a000400d896500120054009874304261fa2008c0010022) (ReplayFast.packedGroup 0 0xa003c24680110002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2295017 : (runProg 6 (evenMask 217) (s2295017,get4 s2295017 0) p2295017).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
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
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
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
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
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
  intro h20 h26 h27 h28 h30 h31 h44 h50 h52 h58 h59 h60 h64 h66 h73 h113 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u90 := (R u26 Z1288 26)
  have u91 := (R u27 Z1341 27)
  have u95 := (R u31 Z1553 31)
  have u37 := Z1871
  have u101 := Z1872
  have u49 := (R u113 Z2488 113)
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s2295017 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4163,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1182,Z2376,Z3651⟩,⟨(R u1 Z389 1),(R u31 (R u27 Z1566 27) 31),Z2690,Z3837⟩,⟨Z635,(R u101 Z1932 101),(R Z2883 u64 64),Z3956⟩,⟨(R u113 (R u65 Z853 65) 113),Z2252,Z3338,Z4068⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1221,Z2424,Z3707⟩,⟨(R u26 Z457 26),Z1712,(R u50 Z2754 50),Z3882⟩,⟨(R u31 (R u7 Z722 7) 31),Z2011,(R (R (R Z3101 u122 122) u123 123) u128 128),Z3976⟩,⟨Z947,Z2268,Z3412,Z4099⟩⟩,⟨⟨Z264,(R (R (R u27 (R Z1365 u25 25) 27) u28 28) u59 59),Z2462,Z3758⟩,⟨(R u27 Z512 27),(R Z1814 u97 97),Z2788,Z3916⟩,⟨Z771,Z2060,(R (R (R Z3180 u30 30) u58 58) u64 64),(R (R Z3996 u20 20) u60 60)⟩,⟨(R Z1049 u5 5),Z2329,Z3500,Z4123⟩⟩,⟨⟨Z334,Z1530,(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3791⟩,⟨Z574,Z1869,Z2837,Z3935⟩,⟨Z795,(R (R Z2143 u44 44) u58 58),(R (R (R Z3261 u95 95) u125 125) u128 128),Z4016⟩,⟨Z1124,Z2356,Z3578,Z4140⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4167,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1197,Z2383,Z3656⟩,⟨Z441,Z1606,(R Z2694 u114 114),Z3861⟩,⟨Z665,(R u101 Z1937 101),Z2904,(R Z3960 u20 20)⟩,⟨(R u50 Z871 50),Z2256,Z3353,Z4072⟩⟩,⟨⟨Z156,Z1225,Z2434,Z3713⟩,⟨Z479,(R u50 Z1729 50),(R u50 Z2760 50),Z3896⟩,⟨(R u71 Z736 71),Z2030,(R u57 Z3106 57),(R Z3980 u20 20)⟩,⟨Z1014,(R u37 Z2278 37),Z3433,Z4106⟩⟩,⟨⟨Z288,Z1440,(R Z2482 u128 128),Z3763⟩,⟨(R Z544 u91 91),Z1822,Z2799,Z3921⟩,⟨Z775,(R u57 Z2074 57),Z3204,Z4002⟩,⟨Z1058,Z2335,Z3528,(R Z4127 u60 60)⟩⟩,⟨⟨(R u7 Z339 7),Z1540,Z2613,Z3821⟩,⟨Z590,(R u101 Z1892 101),Z2845,Z3939⟩,⟨Z799,(R (R Z2167 u105 105) u122 122),Z3319,Z4054⟩,⟨(R u7 Z1135 7),Z2362,Z3613,Z4145⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1209,Z2392,Z3665⟩,⟨Z447,(R (R Z1654 u95 95) u128 128),(R u37 Z2703 37),Z3874⟩,⟨(R Z678 u30 30),(R u37 (R u7 Z1962 7) 37),(R Z2909 u128 128),Z3966⟩,⟨(R u50 Z883 50),Z2260,Z3382,Z4077⟩⟩,⟨⟨Z184,Z1229,Z2444,Z3719⟩,⟨Z493,(R (R (R Z1761 u66 66) u97 97) u114 114),(R u50 Z2766 50),Z3901⟩,⟨Z758,Z2035,(R u57 Z3116 57),(R Z3987 u20 20)⟩,⟨Z1020,(R u37 Z2291 37),Z3439,(R Z4111 u60 60)⟩⟩,⟨⟨(R u71 Z319 71),Z1447,(R Z2487 u128 128),Z3778⟩,⟨Z548,(R (R Z1842 u44 44) u52 52),Z2807,Z3925⟩,⟨Z780,Z2117,(R (R Z3208 u125 125) u128 128),Z4007⟩,⟨Z1076,Z2341,Z3564,Z4131⟩⟩,⟨⟨(R u7 Z343 7),(R Z1547 u90 90),(R (R Z2619 u52 52) u59 59),Z3827⟩,⟨Z598,Z1905,Z2856,Z3945⟩,⟨Z803,(R (R Z2193 u44 44) u59 59),Z3324,Z4058⟩,⟨(R u31 (R u7 Z1146 7) 31),Z2368,Z3617,(R Z4150 u60 60)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1215,Z2411,Z3689⟩,⟨Z453,(R Z1658 u128 128),(R u113 (R u101 Z2732 101) 113),Z3878⟩,⟨(R u31 (R u7 Z713 7) 31),(R u101 (R u71 Z1988 71) 101),(R (R (R u57 (R (R Z2929 u25 25) u49 49) 57) u58 58) u59 59),Z3971⟩,⟨Z917,Z2264,Z3388,Z4089⟩⟩,⟨⟨(R Z189 u66 66),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R (R Z2458 u44 44) u64 64),Z3733⟩,⟨Z500,Z1787,(R u50 Z2771 50),Z3909⟩,⟨Z765,Z2055,(R u57 Z3124 57),(R Z3991 u20 20)⟩,⟨Z1028,(R u101 Z2304 101),Z3456,Z4115⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z1497 u95 95) u125 125),(R (R u113 (R Z2537 u97 97) 113) u114 114),Z3784⟩,⟨(R (R Z570 u28 28) u44 44),Z1865,Z2815,Z3931⟩,⟨Z788,(R (R Z2138 u44 44) u58 58),(R (R Z3232 u59 59) u64 64),Z4012⟩,⟨(R Z1102 u30 30),Z2345,Z3570,Z4136⟩⟩,⟨⟨(R u71 Z368 71),(R u31 (R u27 Z1559 27) 31),Z2680,Z3831⟩,⟨(R Z621 u5 5),(R u37 Z1910 37),Z2869,Z3951⟩,⟨(R u1 Z814 1),(R (R Z2217 u105 105) u123 123),Z3331,Z4063⟩,⟨(R u71 Z1167 71),Z2372,Z3632,(R Z4159 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4164,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1184,Z2377,Z3652⟩,⟨(R u1 Z396 1),(R u31 (R u27 Z1571 27) 31),Z2691,Z3840⟩,⟨(R (R Z646 u69 69) u73 73),(R u101 Z1933 101),(R (R Z2884 u52 52) u64 64),(R Z3957 u60 60)⟩,⟨(R u113 (R u65 Z856 65) 113),Z2253,Z3339,Z4069⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1222,Z2427,Z3708⟩,⟨(R u26 Z459 26),(R u50 Z1724 50),Z2755,Z3883⟩,⟨(R u7 Z723 7),Z2025,(R (R Z3102 u122 122) u123 123),(R Z3977 u60 60)⟩,⟨Z950,Z2269,Z3424,Z4101⟩⟩,⟨⟨Z267,Z1437,Z2463,Z3759⟩,⟨Z515,(R Z1817 u97 97),Z2793,Z3918⟩,⟨Z772,Z2061,(R (R (R Z3181 u30 30) u58 58) u64 64),(R Z3997 u20 20)⟩,⟨Z1050,Z2330,Z3505,Z4124⟩⟩,⟨⟨(R u7 Z335 7),Z1534,(R (R u50 (R Z2566 u49 49) 50) u58 58),Z3792⟩,⟨Z575,Z1870,Z2839,Z3936⟩,⟨Z796,(R (R Z2164 u105 105) u122 122),(R (R (R Z3262 u95 95) u123 123) u128 128),Z4050⟩,⟨Z1125,Z2358,Z3579,Z4142⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1202,Z2385,Z3658⟩,⟨(R u26 Z443 26),(R u31 Z1614 31),(R Z2696 u114 114),Z3866⟩,⟨(R Z675 u30 30),(R u101 Z1938 101),(R Z2906 u128 128),Z3961⟩,⟨(R u50 (R u26 Z873 26) 50),Z2257,Z3359,Z4074⟩⟩,⟨⟨Z159,Z1226,Z2435,Z3715⟩,⟨(R (R (R Z487 u66 66) u73 73) u90 90),(R u50 Z1732 50),Z2762,Z3897⟩,⟨(R u71 Z740 71),Z2031,(R u57 Z3110 57),(R Z3983 u20 20)⟩,⟨Z1017,(R u37 Z2281 37),Z3434,Z4107⟩⟩,⟨⟨Z293,(R (R Z1441 u90 90) u91 91),(R Z2484 u128 128),Z3764⟩,⟨(R (R Z545 u73 73) u91 91),Z1825,(R Z2800 u114 114),Z3922⟩,⟨Z776,(R u57 Z2076 57),(R (R (R Z3205 u122 122) u125 125) u128 128),Z4003⟩,⟨Z1060,Z2336,Z3531,Z4128⟩⟩,⟨⟨(R u7 Z340 7),Z1541,(R (R (R Z2615 u49 49) u52 52) u59 59),Z3823⟩,⟨Z595,(R u101 Z1895 101),Z2847,(R Z3940 u20 20)⟩,⟨Z800,(R (R Z2168 u105 105) u122 122),Z3321,Z4055⟩,⟨(R u31 (R u7 Z1137 7) 31),Z2365,Z3614,Z4146⟩⟩⟩,⟨⟨⟨Z61,Z1210,Z2406,Z3666⟩,⟨(R u26 Z450 26),(R (R Z1655 u95 95) u128 128),(R u37 Z2716 37),Z3875⟩,⟨Z701,(R u37 (R u7 Z1971 7) 37),(R Z2910 u128 128),Z3968⟩,⟨(R u50 (R u26 Z884 26) 50),Z2261,Z3384,Z4078⟩⟩,⟨⟨Z186,(R (R (R u26 (R Z1309 u25 25) 26) u28 28) u30 30),Z2450,Z3721⟩,⟨(R u27 Z496 27),(R (R (R Z1763 u66 66) u97 97) u114 114),Z2767,Z3902⟩,⟨Z759,Z2049,(R u57 Z3117 57),(R Z3988 u20 20)⟩,⟨Z1021,(R u37 Z2294 37),Z3443,Z4112⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z1472 u25 25) u30 30),(R u121 (R u113 Z2525 113) 121),Z3780⟩,⟨Z557,(R (R Z1843 u44 44) u52 52),Z2808,Z3926⟩,⟨Z782,Z2122,(R (R Z3209 u122 122) u125 125),Z4008⟩,⟨Z1089,Z2342,Z3566,Z4132⟩⟩,⟨⟨(R u7 Z344 7),(R Z1551 u90 90),(R Z2645 u123 123),Z3828⟩,⟨Z599,(R u37 Z1906 37),Z2858,Z3946⟩,⟨Z804,(R (R Z2194 u44 44) u59 59),Z3325,Z4060⟩,⟨(R u7 Z1148 7),Z2369,Z3618,Z4151⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z1217,Z2414,Z3696⟩,⟨(R u26 Z454 26),(R u37 (R u1 Z1666 1) 37),(R u101 Z2742 101),Z3879⟩,⟨(R u7 Z714 7),(R u101 (R u71 Z1997 71) 101),Z3098,Z3972⟩,⟨(R u27 Z932 27),Z2265,Z3390,Z4093⟩⟩,⟨⟨(R Z190 u66 66),(R (R (R u26 (R Z1313 u25 25) 26) u30 30) u58 58),(R Z2459 u64 64),Z3754⟩,⟨(R u27 Z503 27),Z1788,Z2773,Z3910⟩,⟨Z768,Z2056,Z3158,(R Z3992 u20 20)⟩,⟨Z1032,(R u101 Z2311 101),Z3458,Z4116⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z1498 u89 89) u125 125),(R u50 Z2560 50),Z3786⟩,⟨(R (R Z571 u28 28) u44 44),Z1866,Z2830,Z3932⟩,⟨Z790,(R (R Z2140 u44 44) u58 58),(R (R (R Z3258 u123 123) u125 125) u128 128),Z4013⟩,⟨Z1105,Z2346,Z3572,(R Z4137 u60 60)⟩⟩,⟨⟨(R u71 Z369 71),(R u31 (R u27 Z1560 27) 31),Z2681,Z3832⟩,⟨(R Z623 u5 5),(R u37 Z1911 37),Z2875,Z3952⟩,⟨(R (R Z833 u25 25) u49 49),(R (R Z2219 u105 105) u123 123),Z3333,Z4064⟩,⟨(R u71 Z1171 71),Z2373,Z3635,Z4160⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z4165 u60 60),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1191,Z2379,Z3653⟩,⟨(R Z410 u25 25),(R u31 (R u27 Z1572 27) 31),Z2692,Z3841⟩,⟨(R (R Z647 u69 69) u73 73),(R u101 Z1934 101),(R (R Z2885 u52 52) u64 64),Z3958⟩,⟨Z864,Z2254,Z3351,Z4070⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1223,Z2430,Z3710⟩,⟨(R u26 Z460 26),(R u50 Z1726 50),Z2757,Z3886⟩,⟨(R u31 (R u7 Z725 7) 31),Z2028,(R (R Z3103 u123 123) u128 128),Z3978⟩,⟨(R Z964 u91 91),Z2271,Z3427,Z4103⟩⟩,⟨⟨(R Z270 u5 5),Z1438,Z2465,Z3760⟩,⟨Z526,Z1818,Z2794,Z3919⟩,⟨Z773,(R u57 Z2067 57),(R (R Z3183 u30 30) u58 58),(R Z3998 u20 20)⟩,⟨Z1051,Z2332,Z3521,Z4125⟩⟩,⟨⟨(R u7 Z336 7),Z1535,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3801⟩,⟨Z584,(R u37 (R Z1888 u5 5) 37),Z2841,Z3937⟩,⟨Z797,(R Z2165 u105 105),(R (R (R Z3263 u95 95) u123 123) u125 125),Z4051⟩,⟨Z1128,Z2359,Z3589,Z4143⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z1203 u20 20),Z2388,Z3660⟩,⟨Z444,(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z2697 u114 114),Z3868⟩,⟨(R Z676 u30 30),(R u101 Z1939 101),(R Z2907 u128 128),Z3964⟩,⟨(R u26 Z881 26),Z2258,Z3372,Z4075⟩⟩,⟨⟨(R Z162 u20 20),Z1227,Z2437,Z3716⟩,⟨(R (R (R Z490 u66 66) u73 73) u90 90),Z1734,(R u50 Z2764 50),(R Z3899 u20 20)⟩,⟨(R u71 Z746 71),Z2033,(R u57 Z3111 57),(R Z3984 u20 20)⟩,⟨Z1018,(R u37 Z2285 37),Z3436,Z4109⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R (R Z1443 u90 90) u91 91),(R Z2485 u128 128),Z3775⟩,⟨Z546,Z1831,(R Z2802 u114 114),Z3923⟩,⟨Z777,(R u57 Z2080 57),(R (R (R Z3206 u122 122) u125 125) u128 128),Z4005⟩,⟨Z1064,Z2339,Z3545,Z4129⟩⟩,⟨⟨(R u7 Z341 7),Z1542,(R (R (R Z2616 u49 49) u52 52) u59 59),Z3824⟩,⟨Z596,(R u101 Z1901 101),Z2850,Z3941⟩,⟨Z801,Z2170,Z3322,Z4056⟩,⟨(R u7 Z1139 7),Z2366,Z3615,Z4148⟩⟩⟩,⟨⟨⟨Z88,Z1212,Z2408,Z3668⟩,⟨Z451,(R (R Z1656 u95 95) u128 128),(R Z2722 u49 49),Z3876⟩,⟨Z702,(R u37 (R u7 Z1973 7) 37),(R Z2911 u128 128),Z3969⟩,⟨Z891,Z2262,Z3385,Z4085⟩⟩,⟨⟨Z187,(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R Z2456 u44 44) u64 64),Z3722⟩,⟨Z497,Z1765,Z2768,Z3907⟩,⟨Z762,Z2051,(R u57 Z3118 57),(R Z3989 u20 20)⟩,⟨Z1022,(R u37 Z2296 37),Z3445,Z4113⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z1495 u89 89) u95 95) u125 125),(R u121 (R u113 Z2529 113) 121),Z3782⟩,⟨(R Z568 u44 44),(R (R Z1844 u44 44) u52 52),Z2811,Z3929⟩,⟨Z785,Z2124,(R (R Z3210 u122 122) u128 128),Z4009⟩,⟨(R Z1098 u30 30),Z2343,Z3568,Z4133⟩⟩,⟨⟨(R u71 Z366 71),(R u31 (R u27 Z1554 27) 31),Z2678,Z3829⟩,⟨Z605,(R u37 Z1907 37),Z2859,Z3948⟩,⟨Z806,(R (R Z2195 u44 44) u59 59),Z3327,Z4061⟩,⟨(R u31 (R u7 Z1149 7) 31),Z2370,Z3619,Z4152⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z1219,Z2418,Z3701⟩,⟨Z455,(R u37 (R u1 Z1672 1) 37),(R u113 (R u101 Z2745 101) 113),Z3880⟩,⟨(R u7 Z716 7),(R u101 (R u71 Z1999 71) 101),(R (R (R Z3099 u122 122) u123 123) u128 128),Z3973⟩,⟨(R u27 Z935 27),Z2266,Z3401,Z4095⟩⟩,⟨⟨Z247,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R Z2460 u44 44) u64 64),Z3756⟩,⟨Z506,Z1791,Z2781,Z3913⟩,⟨Z769,Z2057,Z3166,(R Z3994 u20 20)⟩,⟨(R Z1044 u5 5),(R u101 Z2317 101),Z3469,Z4118⟩⟩,⟨⟨(R u71 Z331 71),Z1528,(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3787⟩,⟨(R (R Z572 u28 28) u44 44),Z1867,Z2833,(R Z3933 u60 60)⟩,⟨Z791,(R (R Z2141 u44 44) u58 58),(R (R (R (R Z3259 u95 95) u123 123) u125 125) u128 128),(R Z4014 u60 60)⟩,⟨Z1111,Z2348,Z3574,Z4138⟩⟩,⟨⟨(R u71 Z370 71),(R u31 (R u27 Z1564 27) 31),Z2682,Z3833⟩,⟨(R Z625 u5 5),(R u37 Z1913 37),(R (R Z2880 u52 52) u64 64),Z3953⟩,⟨(R u65 Z840 65),(R (R Z2220 u105 105) u123 123),Z3335,Z4065⟩,⟨(R u71 Z1174 71),Z2374,Z3644,Z4161⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R Z4166 u60 60),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97)⟩,Z1196,Z2382,Z3654⟩,⟨Z440,(R u31 Z1577 31),Z2693,Z3854⟩,⟨Z652,(R u101 Z1936 101),Z2891,Z3959⟩,⟨(R u26 Z869 26),Z2255,Z3352,Z4071⟩⟩,⟨⟨Z141,Z1224,Z2432,Z3712⟩,⟨Z462,(R u50 Z1728 50),(R u50 Z2758 50),Z3895⟩,⟨(R u71 Z733 71),Z2029,(R (R Z3104 u122 122) u128 128),Z3979⟩,⟨(R Z969 u91 91),Z2273,Z3432,Z4105⟩⟩,⟨⟨Z287,Z1439,Z2468,Z3762⟩,⟨(R (R Z540 u73 73) u91 91),Z1819,Z2795,Z3920⟩,⟨Z774,(R u57 Z2070 57),(R (R (R Z3184 u30 30) u58 58) u64 64),Z4001⟩,⟨Z1054,Z2333,Z3524,(R Z4126 u60 60)⟩⟩,⟨⟨(R u7 Z337 7),Z1536,Z2594,Z3805⟩,⟨Z588,(R u101 Z1891 101),Z2843,Z3938⟩,⟨Z798,(R (R Z2166 u105 105) u122 122),Z3317,Z4053⟩,⟨Z1129,Z2361,Z3610,(R Z4144 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z1205 u20 20),Z2389,Z3663⟩,⟨(R u26 Z446 26),(R Z1653 u95 95),Z2700,Z3873⟩,⟨(R Z677 u30 30),Z1958,Z2908,Z3965⟩,⟨(R u50 (R u26 Z882 26) 50),Z2259,Z3373,(R Z4076 u60 60)⟩⟩,⟨⟨(R Z164 u20 20),Z1228,Z2439,Z3718⟩,⟨(R (R (R Z491 u66 66) u73 73) u90 90),Z1749,(R u50 Z2765 50),(R Z3900 u20 20)⟩,⟨(R u71 Z749 71),Z2034,(R u57 Z3112 57),(R Z3985 u20 20)⟩,⟨Z1019,(R u37 Z2290 37),Z3437,Z4110⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R (R Z1444 u90 90) u91 91),(R Z2486 u128 128),Z3776⟩,⟨Z547,(R (R Z1839 u44 44) u52 52),Z2806,Z3924⟩,⟨Z778,Z2086,(R (R (R Z3207 u122 122) u125 125) u128 128),Z4006⟩,⟨Z1067,Z2340,Z3563,Z4130⟩⟩,⟨⟨(R u7 Z342 7),Z1546,(R (R (R Z2618 u49 49) u52 52) u59 59),Z3826⟩,⟨Z597,(R u101 (R (R Z1904 u69 69) u97 97) 101),Z2855,Z3944⟩,⟨Z802,(R (R Z2191 u44 44) u59 59),Z3323,Z4057⟩,⟨(R u7 Z1145 7),Z2367,Z3616,Z4149⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z1213,Z2409,Z3670⟩,⟨(R u26 Z452 26),(R (R Z1657 u95 95) u128 128),(R u101 Z2729 101),Z3877⟩,⟨Z704,(R u37 (R u7 Z1974 7) 37),(R u57 Z2924 57),Z3970⟩,⟨(R (R (R Z915 u66 66) u90 90) u114 114),Z2263,Z3386,Z4087⟩⟩,⟨⟨(R Z188 u66 66),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R Z2457 u44 44),Z3724⟩,⟨(R u27 Z499 27),Z1773,(R u50 Z2770 50),Z3908⟩,⟨Z764,Z2054,(R u57 Z3123 57),(R Z3990 u20 20)⟩,⟨Z1023,Z2299,Z3446,Z4114⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z1496 u89 89) u95 95) u125 125),(R u121 (R u113 Z2532 113) 121),Z3783⟩,⟨(R (R Z569 u28 28) u44 44),Z1847,Z2813,Z3930⟩,⟨Z787,Z2126,Z3211,Z4010⟩,⟨(R Z1100 u30 30),Z2344,Z3569,Z4135⟩⟩,⟨⟨(R u71 Z367 71),(R u31 (R u27 Z1558 27) 31),Z2679,Z3830⟩,⟨Z609,(R u37 Z1908 37),Z2862,Z3949⟩,⟨Z811,(R Z2196 u59 59),Z3328,(R Z4062 u60 60)⟩,⟨(R u71 Z1165 71),Z2371,Z3620,Z4158⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z1220,Z2420,Z3703⟩,⟨(R u26 Z456 26),(R u37 (R u1 Z1677 1) 37),Z2753,Z3881⟩,⟨(R u31 (R u7 Z719 7) 31),(R u101 (R u71 Z2000 71) 101),(R (R (R Z3100 u122 122) u123 123) u128 128),Z3975⟩,⟨(R Z940 u20 20),Z2267,Z3410,(R Z4097 u60 60)⟩⟩,⟨⟨Z261,(R u31 (R u27 Z1358 27) 31),(R (R Z2461 u44 44) u64 64),Z3757⟩,⟨(R u27 Z509 27),(R Z1813 u97 97),Z2783,Z3915⟩,⟨Z770,Z2059,(R (R Z3179 u58 58) u64 64),(R Z3995 u20 20)⟩,⟨(R Z1046 u5 5),(R (R Z2325 u105 105) u125 125),Z3479,Z4122⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1529,(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3789⟩,⟨Z573,Z1868,Z2834,(R Z3934 u60 60)⟩,⟨Z794,(R Z2142 u58 58),(R (R (R (R Z3260 u95 95) u123 123) u125 125) u128 128),Z4015⟩,⟨Z1120,Z2349,Z3577,Z4139⟩⟩,⟨⟨Z386,(R u31 (R u27 Z1565 27) 31),Z2683,Z3835⟩,⟨Z628,(R u37 Z1915 37),(R (R Z2881 u52 52) u64 64),Z3955⟩,⟨(R u65 Z849 65),Z2250,Z3337,Z4067⟩,⟨(R Z1177 u95 95),Z2375,Z3645,(R Z4162 u60 60)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2295017 ok2295017)
