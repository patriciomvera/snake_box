import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1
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
private def s2443959 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 1679555) (lf 139104396091597) (lf 3473789)) (node (lf 2080563219) (lf 103367511432038939215151174) (lf 1728691) (lf 2031683)) (node (lf 125905692565667) (lf 139103053717709) (lf 70927023841377) (lf 125905692565667)) (node (lf 169328347856916) (lf 1062977070778040516) (lf 3211591) (lf 169328347856916))) (node (node (lf 188423) (lf 663631) (lf 69826438291503) (lf 16107044871)) (node (lf 10404368998033204142098) (lf 6510288981) (lf 16712016089) (lf 139653010145376)) (node (lf 162734700544036) (lf 140202833862871) (lf 3547567) (lf 162734700544036)) (node (lf 1532077) (lf 9076870068535266164902) (lf 3391829) (lf 1532077))) (node (node (lf 3288473613) (lf 132506252353741) (lf 62129722499121) (lf 116559775957036)) (node (lf 4228112407) (lf 14832853203) (lf 17114816699) (lf 4228112407)) (node (lf 7449485359) (lf 106390194929471083827036192) (lf 3473689) (lf 7449485359)) (node (lf 680003) (lf 136905372803301) (lf 3408225) (lf 680003))) (node (node (lf 46731190509587) (lf 14698569875) (lf 974899) (lf 1491011)) (node (lf 11208532131) (lf 68725987057693) (lf 70927023792191) (lf 11208532131)) (node (lf 1466419) (lf 106993846205060452603936802) (lf 3522857) (lf 1466419)) (node (lf 954875284410613892) (lf 68727060930661) (lf 3211631) (lf 954875284410613892)))) (node (node (node (lf 1597573) (lf 1925315) (lf 130307497500845) (lf 3383707)) (node (lf 100615985488019) (lf 119311441748167) (lf 8523800663) (lf 2031823)) (node (lf 810742502000967812) (lf 53332690034775) (lf 1729453183732678752) (lf 810742502000967812)) (node (lf 99517816152213) (lf 1062977070777794724) (lf 3408201) (lf 99517816152213))) (node (node (lf 1368199) (lf 1712335) (lf 132507192090799) (lf 94568469331996)) (node (lf 15944730714125) (lf 136903762043093) (lf 8389615723) (lf 139653278580836)) (node (lf 32438747504683) (lf 140202699612319) (lf 3260687) (lf 32438747504683)) (node (lf 1482925) (lf 7047274597) (lf 3539285) (lf 1482925))) (node (node (lf 5570207763) (lf 1008921229322190992) (lf 111225898279995991730552880) (lf 139649520484396)) (node (lf 14966579355) (lf 14967070875) (lf 2072701) (lf 14966579355)) (node (lf 7449468967) (lf 123709890961617) (lf 3490077) (lf 7449468967)) (node (lf 1728707) (lf 1925227) (lf 3309923) (lf 1728707))) (node (node (lf 5704491029) (lf 12544182333624451366932) (lf 811091) (lf 14228570196)) (node (lf 8338730055520019054755) (lf 68725718491165) (lf 115457138711704186634747998) (lf 8338730055520019054755)) (node (lf 3959840803) (lf 15772475619) (lf 3359023) (lf 3959840803)) (node (lf 98531217821735768159698950) (lf 68726792429645) (lf 3441009) (lf 98531217821735768159698950)))) (node (node (node (lf 873787397950718084) (lf 7315628109) (lf 9298240007367613317292) (lf 3244417)) (node (lf 963857191810515078) (lf 9076770979996205891734) (lf 16712130775) (lf 16644735060)) (node (lf 10847144907794593103878) (lf 69825498701855) (lf 3285391) (lf 10847144907794593103878)) (node (lf 1499317) (lf 108203214782563847118798886) (lf 3539273) (lf 1499317))) (node (node (lf 42334217805837) (lf 1712209) (lf 140203773485287) (lf 116558702215196)) (node (lf 10478164982626875768844) (lf 136354006221012) (lf 8523833403) (lf 139654083887216)) (node (lf 129204361732267) (lf 9371950412022486253726) (lf 3358995) (lf 129204361732267)) (node (lf 2072749) (lf 860263) (lf 3473751) (lf 2072749))) (node (node (lf 10403111059) (lf 5704933395) (lf 132507124990184) (lf 13893009460)) (node (lf 2214830097) (lf 53332555817045) (lf 1711438235534573660) (lf 2214830097)) (node (lf 16040452263) (lf 123709958062288) (lf 3359011) (lf 16040452263)) (node (lf 6778626117) (lf 16846250155) (lf 3457381) (lf 6778626117))) (node (node (lf 29139004465157) (lf 119311307415701) (lf 2056439) (lf 15436529766)) (node (lf 6778298403) (lf 123709890977949) (lf 115457138711701987074490430) (lf 6778298403)) (node (lf 12148170899) (lf 13134568226422340206660) (lf 3424565) (lf 12148170899)) (node (lf 5436399685) (lf 132507057873125) (lf 3252619) (lf 5436399685)))) (node (node (node (lf 13221601413) (lf 14832738501) (lf 69826572574823) (lf 1490951)) (node (lf 153937533730836) (lf 6510288983) (lf 17114783927) (lf 138552827412566)) (node (lf 819750800901554310) (lf 105785658228184424664121374) (lf 3449251) (lf 819750800901554310)) (node (lf 11585104751532957909034) (lf 9076870068535266394310) (lf 3293515) (lf 11585104751532957909034))) (node (node (lf 1302673) (lf 6510223377) (lf 62129856946257) (lf 16644276252)) (node (lf 4228128799) (lf 6241869851) (lf 16980599003) (lf 4228128799)) (node (lf 11068532859376786292772) (lf 70925010313249) (lf 3277079) (lf 11068532859376786292772)) (node (lf 69823216705567) (lf 925801) (lf 3277149) (lf 69823216705567))) (node (node (lf 1946329107) (lf 14698586323) (lf 132506990739664) (lf 16644472884)) (node (lf 10625756950164884652048) (lf 68725718605853) (lf 16980599021) (lf 10625756950164884652048)) (node (lf 3288702993) (lf 7181475939) (lf 3375401) (lf 3288702993)) (node (lf 55531042021381) (lf 68727060930667) (lf 3408231) (lf 55531042021381))) (node (node (lf 117108525670533) (lf 990909030104334484) (lf 2056403) (lf 17047142526)) (node (lf 3557072901) (lf 139103322218709) (lf 140204511772894) (lf 3557072901)) (node (lf 6863008549520194945170) (lf 13134568226422339960868) (lf 3359035) (lf 6863008549520194945170)) (node (lf 1477237858288320580) (lf 130307900350637) (lf 3375485) (lf 1477237858288320580))))) (node (node (node (node (lf 1106053) (lf 1794253) (lf 132507057627309) (lf 3506557)) (node (lf 5838659603) (lf 103367511405016791359471638) (lf 1126035161941164210) (lf 2031811)) (node (lf 125906229436579) (lf 121510330736797) (lf 70927023743073) (lf 125906229436579)) (node (lf 1387137825643986964) (lf 1062977070778040484) (lf 3227975) (lf 1387137825643986964))) (node (node (lf 319495) (lf 647239) (lf 110620845065368920025317422) (lf 2031623)) (node (lf 981886983952629915) (lf 729173) (lf 136905708339416) (lf 131956697071716)) (node (lf 162734700625958) (lf 123710025162911) (lf 3162383) (lf 162734700625958)) (node (lf 1532061) (lf 9076870067985174806694) (lf 3424597) (lf 1532061))) (node (node (lf 5436088337) (lf 123709085556881) (lf 111225898279995991999184976) (lf 125355869110316)) (node (lf 6375596055) (lf 16846135515) (lf 16846250171) (lf 6375596055)) (node (lf 3154468903) (lf 106390194929469984315408416) (lf 3490073) (lf 3154468903)) (node (lf 811075) (lf 131957033582820) (lf 3473761) (lf 811075))) (node (node (lf 46732801122323) (lf 1744981) (lf 1007715) (lf 1597622)) (node (lf 12013838499) (lf 68725718556749) (lf 70927023726687) (lf 12013838499)) (node (lf 3959857203) (lf 15504023779) (lf 3309867) (lf 3959857203)) (node (lf 1026932878448541828) (lf 62129722662957) (lf 3285391) (lf 1026932878448541828)))) (node (node (node (lf 1335443) (lf 1053962173398220994) (lf 139104127393965) (lf 3408255)) (node (lf 118209782145171) (lf 122610110881991) (lf 7986798679) (lf 17047347326)) (node (lf 1368103) (lf 69825498701915) (lf 3195139) (lf 1368103)) (node (lf 12148056213) (lf 1892455) (lf 3424585) (lf 12148056213))) (node (node (lf 1630343) (lf 1695943) (lf 140203907735783) (lf 12215091228)) (node (lf 51129505521685) (lf 136904298930391) (lf 8389615707) (lf 16644882534)) (node (lf 32438613270563) (lf 140202699579551) (lf 3293455) (lf 32438613270563)) (node (lf 1482909) (lf 7047274597) (lf 3359063) (lf 1482909))) (node (node (lf 1812127763) (lf 1728595) (lf 111225898279994892218925104) (lf 12215287860)) (node (lf 14966579351) (lf 14698569883) (lf 70926889492573) (lf 14966579351)) (node (lf 7449600047) (lf 1013431976714764496) (lf 3522845) (lf 7449600047)) (node (lf 1859779) (lf 16040960235) (lf 3375461) (lf 1859779))) (node (node (lf 3556941829) (lf 12544200349672429617172) (lf 811059) (lf 14362787926)) (node (lf 1351717) (lf 105180088500219139439820828) (lf 115457138711704186634747966) (lf 1351717)) (node (lf 3959840787) (lf 15504007331) (lf 3309873) (lf 3959840787)) (node (lf 963883583311200390) (lf 68726792429613) (lf 3457393) (lf 963883583311200390)))) (node (node (node (lf 9592613182896179609605) (lf 14027432133) (lf 1957999) (lf 3277185)) (node (lf 1261056276323024916) (lf 9076798001593970114710) (lf 16712130743) (lf 138552693194836)) (node (lf 100617059360931) (lf 69825364451415) (lf 3326211) (lf 100617059360931)) (node (lf 2039991) (lf 108203214755541699262988326) (lf 3195211) (lf 2039991))) (node (node (lf 112710479126669) (lf 6510223437) (lf 140203773452463) (lf 117658213859356)) (node (lf 990878240020267148) (lf 136354476007638) (lf 8255135803) (lf 16913465468)) (node (lf 129204227498147) (lf 1843297) (lf 3490067) (lf 129204227498147)) (node (lf 2072733) (lf 7584161893) (lf 3490135) (lf 2072733))) (node (node (lf 12013723795) (lf 6107619411) (lf 1085498367919587536) (lf 116560312827956)) (node (lf 6509830173) (lf 68725987057755) (lf 1711436586065690716) (lf 6509830173)) (node (lf 130853629149350) (lf 123709823844560) (lf 3211559) (lf 130853629149350)) (node (lf 6778691653) (lf 9224444023324234498218) (lf 3506533) (lf 6778691653))) (node (node (lf 46732801187861) (lf 990910679573217476) (lf 2023651) (lf 16107618416)) (node (lf 29140078338083) (lf 139103053766869) (lf 140204578824415) (lf 29140078338083)) (node (lf 12550856883) (lf 13134568226422340206628) (lf 3473717) (lf 12550856883)) (node (lf 12101532535098593296452) (lf 139104396091627) (lf 3449251) (lf 12101532535098593296452)))) (node (node (node (lf 11074183301) (lf 15906480325) (lf 62129856897071) (lf 1491079)) (node (lf 32437673631771) (lf 6510288983) (lf 16577781975) (lf 139652339056726)) (node (lf 7046832167) (lf 123710025195735) (lf 3457285) (lf 7046832167)) (node (lf 11585104751532957909018) (lf 9076870068535266394278) (lf 3342667) (lf 11585104751532957909018))) (node (node (lf 1433745) (lf 7583965201) (lf 62129856946225) (lf 138548935098396)) (node (lf 6375612447) (lf 8255168603) (lf 16980598971) (lf 6375612447)) (node (lf 11068532857727317475340) (lf 70925010214945) (lf 3326231) (lf 11068532857727317475340)) (node (lf 1432213954964602910) (lf 132506789404901) (lf 3211615) (lf 1432213954964602910))) (node (node (lf 3556941843) (lf 14295916691) (lf 1007735) (lf 138550545711156)) (node (lf 1335331) (lf 68725987057749) (lf 16980599005) (lf 1335331)) (node (lf 7583703085) (lf 6778806307) (lf 3408169) (lf 7583703085)) (node (lf 125908377247941) (lf 68726792478821) (lf 3424615) (lf 125908377247941))) (node (node (lf 117110136283269) (lf 990910679573102740) (lf 2056371) (lf 16644522042)) (node (lf 6778429477) (lf 123709890928797) (lf 140204511707358) (lf 6778429477)) (node (lf 1482805) (lf 128108474425541) (lf 3309887) (lf 1482805)) (node (lf 1477237858288402502) (lf 139104396091621) (lf 3391869) (lf 1477237858288402502))))) (node (node (node (node (lf 1204357) (lf 1925325) (lf 139104127590605) (lf 3539325)) (node (lf 5838725143) (lf 103367511432038939215052822) (lf 2023543) (lf 17047249022)) (node (lf 125905692565637) (lf 139103053717661) (lf 70926889525345) (lf 125905692565637)) (node (lf 1387137825643986964) (lf 1044961022799544484) (lf 3342663) (lf 1387137825643986964))) (node (node (lf 581639) (lf 778319) (lf 132507192090855) (lf 2031751)) (node (lf 981886983952621714) (lf 794713) (lf 2056315) (lf 16644866148)) (node (lf 162734700625956) (lf 140202833862815) (lf 3211535) (lf 162734700625956)) (node (lf 2072763) (lf 1908841) (lf 3473749) (lf 2072763))) (node (node (lf 10035389090458612408332) (lf 132505178579089) (lf 111225898279995991999184944) (lf 131952938975276)) (node (lf 6375858207) (lf 14967070931) (lf 16846119099) (lf 6375858207)) (node (lf 7449468971) (lf 123710025212113) (lf 3522841) (lf 7449468971)) (node (lf 1614019) (lf 136355080093924) (lf 3490145) (lf 1614019))) (node (node (lf 1946329093) (lf 12544200349672429731908) (lf 1007699) (lf 1491023)) (node (lf 11476983971) (lf 51132995575837) (lf 69826975227999) (lf 11476983971)) (node (lf 3557187619) (lf 15772459235) (lf 3457325) (lf 3557187619)) (node (lf 1630279) (lf 68727060930637) (lf 3342703) (lf 1630279)))) (node (node (node (lf 1597587) (lf 1679437) (lf 9298240007368016167084) (lf 3441023)) (node (lf 118209782210711) (lf 9076798002144061571270) (lf 17114800375) (lf 117661971955796)) (node (lf 6912532515) (lf 69825498701911) (lf 3227907) (lf 6912532515)) (node (lf 12282388647) (lf 65427854647335) (lf 3457353) (lf 12282388647))) (node (node (lf 24740957921293) (lf 1827023) (lf 132507192058031) (lf 13087506460)) (node (lf 10478164982626875818004) (lf 136904298930389) (lf 8389615675) (lf 16644964464)) (node (lf 58827831877675) (lf 8265145767599913156766) (lf 3326223) (lf 58827831877675)) (node (lf 2072757) (lf 7584161895) (lf 3408215) (lf 2072757))) (node (node (lf 82814444134824463330082835) (lf 5839167571) (lf 132507192107217) (lf 12080144436)) (node (lf 2214846493) (lf 16846119067) (lf 14020102025499227553884) (lf 2214846493)) (node (lf 91277957943850287122169894) (lf 123709958095064) (lf 3178785) (lf 91277957943850287122169894)) (node (lf 1613893) (lf 16846282987) (lf 3391845) (lf 1613893))) (node (node (lf 5704425477) (lf 119311307530437) (lf 679987) (lf 15033876576)) (node (lf 3020202019) (lf 123709890978005) (lf 115457138711704186634616894) (lf 3020202019)) (node (lf 12282405043) (lf 15772442787) (lf 3375413) (lf 12282405043)) (node (lf 1035941177349128326) (lf 59930162339885) (lf 3482023) (lf 1035941177349128326)))) (node (node (node (lf 10000343173) (lf 14832771277) (lf 62129856929895) (lf 10470088732)) (node (lf 153937533648916) (lf 1777753) (lf 17114783975) (lf 125358687682646)) (node (lf 127005875298467) (lf 69825364418591) (lf 3350935) (lf 127005875298467)) (node (lf 2039989) (lf 108203214782563847118569510) (lf 3244363) (lf 2039989))) (node (node (lf 918828891648401540) (lf 7583965261) (lf 9372026984762365821102) (lf 126454307012636)) (node (lf 1302559) (lf 1794139) (lf 17114833147) (lf 17047683198)) (node (lf 1417261) (lf 70925010313305) (lf 3522835) (lf 1417261)) (node (lf 1135009372759752860) (lf 7584161893) (lf 3539287) (lf 1135009372759752860))) (node (node (lf 7748434236364146507923) (lf 5839151123) (lf 132507124990160) (lf 117659824472116)) (node (lf 53328528777233) (lf 68725718605909) (lf 1711438235534458972) (lf 53328528777233)) (node (lf 3288719405) (lf 1859683) (lf 3227943) (lf 3288719405)) (node (lf 5704818693) (lf 1941613) (lf 3539301) (lf 5704818693))) (node (node (lf 117108525670547) (lf 990910679573217428) (lf 2023635) (lf 2031798)) (node (lf 3557138469) (lf 121510733455517) (lf 1148555360443678942) (lf 3557138469)) (node (lf 12282388643) (lf 13134550210374361710628) (lf 3506485) (lf 12282388643)) (node (lf 1477229061658427460) (lf 132507057873069) (lf 3187075) (lf 1477229061658427460)))) (node (node (node (lf 13221666949) (lf 15906611405) (lf 69826572574767) (lf 1597575)) (node (lf 32437539397651) (lf 729175) (lf 16577781943) (lf 16644833376)) (node (lf 162730942447652) (lf 140202833862875) (lf 3482023) (lf 162730942447652)) (node (lf 11585104749883086422042) (lf 8781695141208057757862) (lf 3178833) (lf 11585104749883086422042))) (node (node (lf 927837191354318982) (lf 62128917192721) (lf 62129856716849) (lf 139648446742556)) (node (lf 2080595991) (lf 104576584825608357357961242) (lf 17114816747) (lf 2080595991)) (node (lf 11068532859376786243596) (lf 106390194929471084095537232) (lf 3375385) (lf 11068532859376786243596)) (node (lf 565315) (lf 136904835916005) (lf 3318163) (lf 565315))) (node (node (lf 5704425491) (lf 14698602707) (lf 974947) (lf 139650057355316)) (node (lf 2617548835) (lf 53332555767837) (lf 139105000063196) (lf 2617548835)) (node (lf 7583703057) (lf 7181492323) (lf 3424553) (lf 7583703057)) (node (lf 125907840311429) (lf 59930565189677) (lf 3506535) (lf 125907840311429))) (node (node (lf 810733704834072708) (lf 1761367) (lf 1859795) (lf 139650460008506)) (node (lf 55528894341157) (lf 139103322218701) (lf 140204243271902) (lf 55528894341157)) (node (lf 1387137825643986964) (lf 128108474179749) (lf 3350935) (lf 1387137825643986964)) (node (lf 1477237858288402500) (lf 132507057823949) (lf 3416479) (lf 1477237858288402500))))) (node (node (node (node (lf 1335429) (lf 1794243) (lf 139104127590573) (lf 3359103)) (node (lf 10256777031044682629126) (lf 122610110882003) (lf 8523800679) (lf 2031695)) (node (lf 125906229436549) (lf 1826911) (lf 1729453183866896480) (lf 125906229436549)) (node (lf 169328347742228) (lf 1062975421309026468) (lf 3375433) (lf 169328347742228))) (node (node (lf 1237127) (lf 909391) (lf 140203907735787) (lf 17046757502)) (node (lf 1286173) (lf 123709622509781) (lf 8523849851) (lf 138553766936676)) (node (lf 1400875) (lf 140202699612375) (lf 3244303) (lf 1400875)) (node (lf 16980074669) (lf 62129454243941) (lf 3490133) (lf 16980074669))) (node (node (lf 114358941221000) (lf 132506252353681) (lf 111225344864161882050265136) (lf 16644407340)) (node (lf 10671579287) (lf 16846151899) (lf 9372081034554964132026) (lf 10671579287)) (node (lf 4228243495) (lf 123710025179345) (lf 3195163) (lf 4228243495)) (node (lf 1630403) (lf 136355549880550) (lf 3514795) (lf 1630403))) (node (node (lf 3557007381) (lf 12544200349672429731860) (lf 1007667) (lf 1695926)) (node (lf 12013854883) (lf 68725718556701) (lf 69826975227967) (lf 12013854883)) (node (lf 3557187603) (lf 15369789603) (lf 3522861) (lf 3557187603)) (node (lf 6912925767) (lf 68727060930605) (lf 3408241) (lf 6912925767)))) (node (node (node (lf 1597603) (lf 5436448837) (lf 9298240007368015970476) (lf 3539327)) (node (lf 819742003734659206) (lf 9076798002144061571222) (lf 16712130791) (lf 131955623329876)) (node (lf 6912598055) (lf 53332690001951) (lf 3252619) (lf 6912598055)) (node (lf 1107986125593821334) (lf 108203214782563847118798918) (lf 3490121) (lf 1107986125593821334))) (node (node (lf 24740957888517) (lf 1958095) (lf 140203907735727) (lf 13892812828)) (node (lf 10478164982626875817996) (lf 123159866687700) (lf 8523833435) (lf 138554572243056)) (node (lf 10994736874783114616866) (lf 9371954918371161129118) (lf 3490065) (lf 10994736874783114616866)) (node (lf 1417373) (lf 7584161895) (lf 3424599) (lf 1417373))) (node (node (lf 10134659219) (lf 6107603027) (lf 1085498367919587536) (lf 13087703092)) (node (lf 6509830175) (lf 1810525) (lf 1711438235534573676) (lf 6509830175)) (node (lf 11745452199) (lf 123709958095056) (lf 3326241) (lf 11745452199)) (node (lf 5704884293) (lf 16040943787) (lf 3424613) (lf 5704884293))) (node (node (lf 5704687637) (lf 119311307530389) (lf 13651140118577370775602) (lf 15302312036)) (node (lf 3557072931) (lf 139103322218715) (lf 115457138711704186097745982) (lf 3557072931)) (node (lf 12148170915) (lf 1876069) (lf 3391797) (lf 12148170915)) (node (lf 8486466157489704943750) (lf 68726792233005) (lf 3359091) (lf 8486466157489704943750)))) (node (node (node (lf 10000375941) (lf 15906513101) (lf 69826572574827) (lf 12080701492)) (node (lf 153937533730838) (lf 5973401685) (lf 17114783959) (lf 16644751446)) (node (lf 127005875364007) (lf 105784551419033653416149022) (lf 3416479) (lf 127005875364007)) (node (lf 16644489396) (lf 131407277777063) (lf 3260747) (lf 16644489396))) (node (node (lf 9961593105864873607174) (lf 7584096337) (lf 1974385) (lf 131951865233436)) (node (lf 2214846487) (lf 6376104027) (lf 16980599019) (lf 2214846487)) (node (lf 59926672416811) (lf 53332555735073) (lf 3211543) (lf 59926672416811)) (node (lf 69823216705583) (lf 860261) (lf 3359067) (lf 69823216705583))) (node (node (lf 1220629) (lf 14430150867) (lf 132507124957392) (lf 131953475846196)) (node (lf 6509830161) (lf 51133398294557) (lf 139105067180253) (lf 6509830161)) (node (lf 7583703087) (lf 6913040483) (lf 3326247) (lf 7583703087)) (node (lf 6778560517) (lf 62129722712165) (lf 3359079) (lf 6778560517))) (node (node (lf 117110136283283) (lf 972894631594852500) (lf 2056419) (lf 16912924796)) (node (lf 6778363941) (lf 123709890928845) (lf 140204511772910) (lf 6778363941)) (node (lf 12282388627) (lf 13134568224772871192612) (lf 3522869) (lf 12282388627)) (node (lf 1477237857751449668) (lf 139104127639781) (lf 3219847) (lf 1477237857751449668)))) (node (node (node (lf 13221798021) (lf 15906480269) (lf 69826438324327) (lf 1695879)) (node (lf 50031738724379) (lf 6510288981) (lf 16577650871) (lf 138553498501216)) (node (lf 1333122667527847972) (lf 123710025195679) (lf 3514795) (lf 1333122667527847972)) (node (lf 1532085) (lf 9076843046387410583718) (lf 3342673) (lf 1532085))) (node (node (lf 2214731789) (lf 101553901350691461298487312) (lf 70926084186161) (lf 12215222316)) (node (lf 6375596059) (lf 14967087323) (lf 17114816731) (lf 6375596059)) (node (lf 3288719399) (lf 106390194929471084095537184) (lf 3408153) (lf 3288719399)) (node (lf 581699) (lf 136905372803303) (lf 3375457) (lf 581699))) (node (node (lf 29139004465171) (lf 14430134419) (lf 974931) (lf 12483739706)) (node (lf 87650737709102135901454371) (lf 68725987057741) (lf 2089087) (lf 87650737709102135901454371)) (node (lf 11216124826914795126800) (lf 6913024035) (lf 3457321) (lf 11216124826914795126800)) (node (lf 125908377182341) (lf 68726792478765) (lf 3539303) (lf 125908377182341))) (node (node (lf 1237015) (lf 65426780905495) (lf 1859763) (lf 16107044931)) (node (lf 55528894275589) (lf 123709890863261) (lf 70927023841393) (lf 55528894275589)) (node (lf 169328347856932) (lf 130307497435301) (lf 3547567) (lf 169328347856932)) (node (lf 12175328519692063703106) (lf 132507057823917) (lf 3441021) (lf 12175328519692063703106))))))
set_option maxRecDepth 524288 in
private def p2443959 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x144a026c57f009915462bf85608a6b15fc2b345338be6162a28dc5c70a3501162e380448a63171c2d9452f8b8e163a009c5ed002514ae2f685ea8a4f17b42c642bd8c120af20a6c6090299037e30480de8a47182429143178b920c5a15ec5b7057907fe2cc81fe829b15a40a640df8aa2037a026c5350099148e298804c8a3714cc02640458a5e011201bc52b006d144e2918036886b149c01b40138a36004a000c51300010cee152833a8847089c2c9436183861c42197c29f0b4d0c6617b863c8223008c088431783860d82124c227084508fe11283168453089418c41e9804a07a2110c221047d021e010808683df071c0f741e1838a078208cc229049102460138090811f009c047402980520462116c22d065d078e0e281e2845f08bc21a4331845a0cc2196c22d065907ae0e381ea83db071c0f645298a5200da29bc0010e5214da3adc2e70eb5142e28580008ef3066c2b685798c1215e23bbc36701d11786235837288df18242374133826603a22c9c1ff0846164c2fb85e08eeb0b0c15f84f88deb1bd40c04627804e00a43138499031d1aa635484d08ee7109c27b4771842a087422a476f848e11523b6c0e709050c5618a83130dd91dae21584508a9b00dc29185f50a991d8e20984508eb701cc3b145e3894e1342294c5e30a511cae215872b0eb5190e07d86428ed309341334571894e15c2160c2c1057e0a32398c1a30c551ade39b851902fd13f6215849507760d8c1cd875b0052071c115873104821ada27dc4fd08e213ea3b3c24d05051d96230845f0ead1d8e2b881808e470d8c3ad45718ae21c8c268476180fe0c1c147475f82c606123aec25306120a023adc49508560e620f9c1f3050216ac2c34759880213722acc5d70ab11d5e0c087558b0a099a3a9c27904f6095c1594751895a1d3e17084d08e9b019c3a3459b8b3607fa3a5c2a100de1d1a3a4c0fb076a04923a3c0990dba06023a2c47504e51d0611c81fa8e6f119c23584d30e3717441b9471186ba0d7c36046ff85b6099a2fec46504cd16862d081f90bfa162237bc1830deb11b4133455f8dea157a358c4d30d531c6c133433b8a7e162404c833b03f51a8626786e708950e4e0f383928d3713342e8c6ff0ba1165615285948a8b0a9434d45438dee150a290c5210a89149629280368d171ae42c4417d82fa1a1636e80988cfb084c22c465d896a192633c81930d6918f623c8353042609ca28ec51d0abd15762f9855c8b730eec1c145a780d21a6a2cac237068515be0f2839e881712d420586b48a2f16540ff440b832a12d432e86850d161c4428b83d50802101420587410d621aa4324857301fa14742e881d307660de228fc37508d209a228bc4b5097619f4342868b0e22197428f86a902c606cc31e8073030215d42e385a70a2e0b3c17e86a105421d1228bc4b50d6a12ec33e86850d161c4432e851f0d5206cc31e807302c606042ba85c70b4e15cc28e85d10ade145c29f81b10b721d1c35045b98c9211c42dc83530946090435881d307c61cda2dcc4a10b711d160e9826a8a3f12d428f81b30c79147e25a865d097619f40b1874502fe15d428f85a70ade145c2ad86b500e61d2435081b10c9216e41d283c10d62056c09247498ade145c29f8747853e1a6e06980988b7311c425185b9052a0aac134824d0d351d1625a865d01ea06c43244743854602623a0c4bb096a19f40b186850d161c44202840b0d521b6432445b988ee07340e985b88e7f01bc13445b987021aa22cbc1db070d14462dc81ff0a22165a39ec5c70a8514662b885730a3214742ff85d109a6118c1b9473b82c61b6a39cc3b9046e07ea39bc3a501f60de239ac37308c6133a399c06f030d16ae30485aa8d6f10ac24a86b7073213d419081ea8e6310ac22b472f86360974146472d87e20d941c0472b88ee13da383c4b50e0d1ca62fb850a8e4f129c267472582c6061436a84ce8e4717cc2ff44f180de0a8c0c0846d04d113be278845b09dd1c8625881988e3f1b1c0bf471d8cb203ec352471b8bfe168e2f985a28e33119c26847178832110a38ac59303fd152628f85488e270c8424b84f88e2312dc25c820a8e1f1614134470d86c60e02385c21b04321372384c4b509b91c1e21584f68e0b129c1f584ce8e0712b426841ef891e12440f7470188e60e0a37fc5ed0c011bf624c84f68df7060c37cc6c706e91bde2e386028deb14742b9454b8a42152a2b2c5ed0ac917362fe85cc8de7096413a46f1849a09a22a3c5370bee151a2e7c5f30b9d1bbe24783bd094516fe27486070b7d1bb601b81ff0a4a17dc2c9426d88fa09b41c246eb8782128a2e2c5c70b8917ee19f85c18bf617f42e046e984ae0a42373c6cf0bcd176e2f985da8c0f182430346e584ae0a3a2d7c60d0be616ba371c1810aef14842bb46e184ae0a3236fc0950dbb15bc2fe853e8bdf0f5426745858da615d2237c5ef08dd14b62c28515806e145429646db81ea05fa36cc0fd02fd1b5e0b184d303021b5635e85fe8da7147c2d346d182c60602367c5fd0bf51b362e585d78c12175a365c0b1015a00bc04e809b0a1f000401b850b0bee1492286c0010a1e1432364c3730d8f15cc362c5ed0ba11b0e2fe85a08d8300040ff850d0be2165235fc2f909b91af628c85708d7712b426746b98bfa15ba35bc4bd097e082a104c2090021) (q (ReplayFast.packedGroup 6 0x1ffe11b83ad0e2d1a0e11d87fd0d0611223fec3ad03ce07ea3fdc05704e91fe60ba849d022a063a3fbc291051a032c027808e8feb03d409247f386c608141fb87f18e4a1f9e3f383808fdf095c13947ed850211a41c7478f80de1e3a33ec3c10cfa0e023f5c0670a891fa607d87888fcf007c0f047e583ce0e3a3f1c23707721122222c3e30889183636e85448bb70e3c2ee85db0a62183414084650f8d1c5e28187168fc30aa425147df82b6182219fc3b703a60a8c037833e8b8711bc2b645278a4e170a3eec101020a08223edc48104e91f6632e87a68dff1bfc2c2c58503011e7624882a90dc11d8625183bf03d913c635c86c309e10cfe07d833f08d611a43878182867f03ec3ce40938aea1cf42e280930ec20cfa3ebc2750fab00740f1458b8b1608642c7414987ba05223e9c25304aa1b023e8c17502ee0712287c0850106143a3e7c4f908f20a323e6c7270f971b9c22247c98762079c24581f903f607341188381089e0d54209838e8f8f122418684e88887133c37384428f8b0f8407d87c3899e1f0636a817e8ef71dec3dfc6d50e051ef61f587808de3123c1cf839902a30544014464d89220aac251426583a60edc1b8846904c916de1de85b68b7f0f9c0ad86a08b6f123c1b1839f073210cc014800701c21c942db83848b4316fc19e41bf852e1bc20b8c2a3037e07040de864d0b421cfa0b7c17102de00423b4c2970ed11eee04d80cd0159088e11b83b9099a17fc30086030a6614ac2e287390896110c19e815702ba106411147b985421bfa130c26102e2120a168c09f05a11446128826882930d643c04141827e144208fc1490282047a3dbc0b701291ed621384bd09e91ece28b835b0a1915ae24e836b022a0e6a288c03702bf15ac0af42eb8a220baa3d8c0bd03351ebe1f284cc81e30d6c07847ad86420d3a06ec12501ba048a3d5c11102451e9e1fd84dc8f470564092479181a202623bdc1630be503c607883728eb307240e584828617093c04f82d706160af211fc5bb047d02ee25880bb0186024a185c24f056e099a168c24f05a20c2c15e4537849a094429b8086818712c406187a2817702e405d84ec8a9b153406c4227844e089427446638382070c237431189620c443d14617896206dc20e84ea84470c44111440b881619dc0c986b2887b064c33b440b8f221a4433d86750f3619640b1843d0d5a185c35a840b09321a2427c84f7060e109c3bd869d063a1d642f54617887a1964348806f02c606042b6860709621ab434481b10c8e03d430b869d0cc61a941fd84dd096e12e42f58241069e115422c830708260eec27484870d55198e2b986c50aea1b4c03786628c2f06cc30b86388ef70a8403781b3030218e42ba80d30ef510f6348843d0cb2058c03781b103021e9c32347a98832121c27447a781ea193a21ec15b0c590d061a0843d09dd0f5e1eb835906e51e9612782d104cd1e8e0dc84ec8f37064433a47918f221e560c986688f231e0c3ca81b10f221e6c07a8643078219123cdc79b0f43064c32f479d86ea17542e985770da6060c236873e8f37058c2f985750ae61e7436286d300de1e6a3cfc1930cdd1e761e087988f2306c4037879301ea1ccc2ba85730da61b143c8879b8326198c337451b81ea1ccc2b985650aea00b409e8139006200bc28d4791832619cc1fd84dd08ee12dc1c0867d0f211e660c986728f2f064c338479583621e4c07a815b0c9e1cca28dc06f02c604ac094812d0a2e166c286851504a20274040851a8f27064c31f47918972064c2be46638546198a3c7c7330dba1d0a115c00904551e3624684930cf1190e07a86428f17064c325478986ae0eac1b9478783f20dd42e685888f07064c3c147858d8a0dca3c1c1950c95194620283f70ad319442b4478181ee0dca3bfc07f01291df602780908afb199c0078009001a15f23bdc2dd0b8a0cfa29ec5ab0a791ca6150806905ba099a392c363077a0e0a117c399073e054411745af89d216bc1404715847208cc30f4711890e106427546838a6617a2331c3b703a6147a327c5730a3a18222f5c0090bd518f60d986388c5b06c4323461f86160c44376461d81ae02621afc12b06be037a016c159005a04f230bc0d30e9518560ad80f50c130ee409245f784a2099a2b4c00f001a00242b445518aa216422fac5630e7117ce03781808ac7149c2a0412f8ac604ba115c00f001a08aa2f8c2a50e7117b624684f88bd7003c00680108b930754135452d889615742f44223844614b40f445c787aa0dca2dec3bd06c60e141c185b7843607822d9c48f0b4f0efc2514045805a08e4022459981ee04922c9c49508620e622c7c47904e916361b2848282cb05940b3850c8b1711e413b43a1890209e21cec39d08e60e822c1c1c504f115fe256872480231894008457d8c3615fa2b4c6170af908ae30a85688417187c10541c78056071a0f7c22b03dd07ae11581ea83db08ac0f641e9844606fc0f4420b8c3a082a007c00f04150026004820a801b003410540118d0600422bfc663002115f632780108ad318b40084207840e00420e3c1c7002107260e480108403080400841c5838a00420e5c1cb002100062be80008aaf15f42ab454f8afa153a29dc57d0a7507fe2de81fe806f16f401b45558be215522b3c5f10b0515862fb87148a1717dc28545138bea) (ReplayFast.packedGroup 6 0x121c33e86ab06c6122406c8263107619d434b845b08c212140b984830976130c26286b30bd6076c36f82cf05ee0c0c10e869d0c720e0403383bb03021ab435e85ff0a06134236fc1db06c611841398279052a0a9c02b869d0fe218e403c80750022165c3fc864700fe03d436f817e8fe3118406987468d2b042c2b9851d024119f62428487091203640c986710cd60ef43f040d9890e03643cb80d90f2a201c06c8363077a218415087f10d2a10dc26f867d03ca1ce23f8c06f08be11843f8486181b2201c1de8695086e137c33e81eb0c9a1a7c06c481f88ba118407d83b507c21b240c14807867e1e7c06c47f18b2216242bb86c3100d1a5606c84870f2e121c24480d9103e064c3f8468d8d1a0cfc34a47f18cee19ac339866900de0efc19f866f06c6202c326866d05b61fc240fc79710c6064c0d881b30ce6207c31583bf0c9a17dc33646a390c21a8a431c1930cd5036606c86908bc711742f1463d876a0dca06cc0d90d6618b406c86b300de121c355845f08c203d40c185750c7a1b4c0ad833f0d5a1a9440882a3039a1cfa31ec0f501b21acc24386ab08be15d42b986d30a3a0cfc35282a30c121cfc35681cd1021178e1f183b50f01151e32381b10d6513863b282dd0c790366037848908b611842f9856d0aea15e439e80d909c20a8c3a180950eca02dc16a82e70c72012c0cd80a1834619ea025c04b0142151c043454f87760d341a9831b048217ac1f88211884a114206cc0d9067e1a9206cc4870d560d8c23085f30d7a17fc2f182d50e4e08441ea845b0eb6117c03785750da61ee4297873d09120a8c3a180950e7e02dc0e683810d561a0434383a507761ab4401859b0ac2153c2c080d903d2010e02181fa8dc7019c37147fb88c21fec0c0469f832619b234cc6b30d3e0aac34c4861867e1a3a2afc4610abe049242fc3ff0b710c1633b8669060a18aa0bec46100d605f236ec6dd030521763488639060a1aca115c30505e60c0411548078e7e060c0e6880690b7074c39f485980b601ac00044cd846e0eb416d84a70a0a133242bc2db08c921560f3828089ab0f9417484d4887710ec092407180e2061a409c8130221214e38a851681cb039401448518b5a016c38a474d81a61d32344c0f5030d199e33386888ebb125c3ae46678326199a427c49f0dc1213607d871f0fd1212e15581ea909315cc35e86c50bfe1cd234dc2cf0d35211e35286ad07c21aca2cbc1010812165a422c43710870ee41db86a290830f841bc47198d721b3c38c818080e301c40b245f780ce151436e818680bb01742fb44af82ba055c257477b8a16154c088403585b61dea00cc019006920fe22b821708a120f6276814b09d120be0e681fc8ee712f43b947f18a02178c3028577103e061a37bc6c30ded1f4e1f883828f9b065433a476187e615f229cc5290a72021a263c7590412081c263471581f203bc2864599876e16621a1c2570dc21fdc0658343000a023a341c78d094519f624787f08c3f057430f45e1876a17820e0c3fd0cf903560e080d4882307bc3b0440d881a081420843418a060d0230fc3b90d0506f60de882e844b089438a4309844a0c22287c0210a1d0c561128314896713fc3e6430b89660c2a257c2250c3d0c4e25783128a6f07043e940d5804214da022c0d500891cae24a872a8ec300ac3b042d189660b421afc16906bd16e61b185b88753127c1d4481187f620422c9c3690b2517ae34485ea83df00ac0f741ed805607b22afc55f02fd17462e884d281ff075c07f83748cab20cc32a483b8d22095c34b483980ea18e241bc177002120d603c801084d3074c1344641836219023f8c363073208bc10283cb0fe107ae01581ea818f03f41f180c6901311d44044833875a106428182988753097c045829287270ea41ab8392906308e40fe482f83a2075c360476387aa1d8a366c4a70a0213a21a3c6cd071d011e1a38046905b18ac0d7863e8b8303f40c2434384ee09d410c81e28123034c17083430b821352028c05101210e9e21784f6818f0d5c1d383728123031c048482b80d60262414c31d097e13e23a7c2e70ed118be0ba81c68bb7129c3a7422b8c5e08aa2d7c2cf0ead0a660f3848905320c342ed846308d216ba3bcc163095a1de40bf48278d120fdc20285ea904b1a2420083f30bd5208e1528098903b003c40e4821801a002403e481f81ea18fa40ec00d0012082c0bc8758903712a41ed84ce8f670d643d94817892a205a373c2d90dcd206621386fc902f10cc27b481585f21be613a827300ae073437c81869027155421a4707892a1c1a02fc05f030120461dd870c901f10941b4839a8e470eec391467b8f4219ea406c257055209d22ddc4a907be133a114c5bb0451202e1ff838107061164082821303c120260e68272900f03ac1c247cf891a0efc395475d86421f3a3aac257055212443ce86e90fee032c13a82bf045912ae367855a861f12ac3ae830f09a11c5e16986e7895613422d6c4d1099e08441698516899b13343738716861f1b3c2d64309861e0c2437647498a4a10d4285816500b606022f0c3e101f61d242ad86b90b9a17840bf446580de119430285ff0aee168c37a446580de1c6426885f308ca1d52402c4ff0e4d1c3e38781868627094c18984890832079c2d7480387b212a426745fb8bf61342400c5c109a1))) (q (q (ReplayFast.packedGroup 6 0x16dc0f5828b04fa0dd434c87290f1e18ec19c81a308150dee0c980530cd100a6070802886eb12d427c4343876211840bf85750ae614bc28e81fb060b0e34090427788560e6a12ec19300a60974334833f0cdd097602981f702f6117c23084850dde07b41a0866900de17cc15185750eae1cf436982cf012a01fc148847904ba024c33b87b90685024e38483f7080a0694049408f8546216a029c1f708ba118402984a1055207ac1a0808f0f3e0edc07d817f0ae61474362812106e6042c1ce842b04ee0f843cc427780a60aa41a08485094207ac0fb808f0f3e0edc07d846102fe15cc28e812102160e7c23b845d0d8a0dcc1ea859303260c1433b85f704561372047c2a9068207ac250829508b612141b187230732104c04781930ce60c1428282370772110c1ea8868811f0aa41a08485094207ac1b1839f032619dc37884b501ce0384136848280a70dd41a080010d0612140298799078207b40c982c680a70004341843706ea0f0c1a0825700021a0c0fb848503da1ba414680cb064e064c3fb808f04ee014c1bd81db090612f4006434183260d04338437580021a0c1df879906ea000434183bd074a1e7c22e846101f605fc2af8573087e1e121bac0010d060ef41d2845b08c21e7c3e280fb0abe056c0c9834b8cee06c431f43438cda19c43ae8341891619aa182c2ad0cd90b1e12b8343052107de00081930cf107a61e880e881b3199c41040938cce2072004c66700110036333800c801f199c007403d8cce00f2048c6c902fd00ae139801d04e9009e13982750e161f52000c48901b2009c34b8001054e07a434e40018cce024416781f7004e024c35680010d4a05ec38e848901b2098c41d86750d2e121c3558461090a0edc0f4869d05ee0bb42f5842502fe14642b983d507d6147422a876f0c8e04841a2810b0dc20a3c015808d007a04c40a941e981220b3c0fb8001004e05ec38e850103d1024600080270d4a0364244869704c620ec04983b703ee05ec38e86230d0e11742308091052a0a9c34e814100ae09e40e6871f06e905061db845d08c2060c2ba85730e7a1474362861d012a026409281210f7a02dc0a04223858e120a0fbc02700021a940bd871d09120364131883b0d2e118435981f710ba0be403382230d3907de1db84610362024432382a703661b6c34e86390aea019c43040938002009c352845b08c2024c27f87c4812705ec00080270e3a122434b80d904c6118404982a70d3a07dc42e806704471b742a241f789120364013869701260a9c34e8237052a000435986a5076a05ec38e81f70423178c31641f788c217542e985770a5e060c0fe8057039a1d4a049c4850912036401386b300021a941da817b0e3a098c41d869708c20244167885d05f2019c34e81830a060a940698092812311742308273012209d2013c0d9090e009c3cb848910c60aa424281930b4e19ca0f4c46102fb15c40bf409180ae073437d402781220364000802709fe117422d8845032619bc07d881f07c2015c1b9869b1019009e06c8489090e12143cb817d004e0efc3cc417d81b200040be884508ba024412b82a9032619bc33b866d01f620520bec4df01b200041318333054a08dc0be809103261d5418281e500ce17d42a2417d908a118404882a9101a1fbc02b81cd03fa16442bb818301f6190c0d886a68123122443140278fc2218a000c0d9090e116c33e86ab0dbe19ec3068001059e009c35683bb01221af42ff870309a614041ea869d05ee0bb410885ea8123118439d817f0c8e03ac42f402780020b3c36f867b0c1a121c33e86230d020364244846109fe1c0c30285ff0aee14cc368817f00d6019c02d80ef0c72142c17d85810d3a0a940f487388003122406c867d0d2e121c35580010d3a0a9c013854f0d59009e33e80d90912098c41d86df0cf6183434b80010d3a0a9c3fd86bd0bfe15cc28e85750a5e15b430387ef03b6077c0e684870d560d8c33a86230d0e116c24284ff0772133c1f3864701220df401381e502fa07da013c2a70dd21cbc013808b0bd61f440088115026505f61dc8231047610e4220834b01ba048c18384ef037206dc409409187aa0ee41b18485070603ac2af81210882042c2b781f6800319f406c848904c620ec36f867b0c1a121c35583630c461a04343845b08c214041528001074a0eec35682370b7e191c04883d507b205f40e681fd0b2216242bb86cf0da221440bf417d84f20e1c02b8101020a1fc441c8010812308dc15285010912116c11184430e4e1a8416f82d309ca139c20b841d0bf2180c0ae86ed0c0e17140678340800319f430685010dbe19ec24386ab06c6024440382a50c1a140436f867b090e19f435583630c461a0434380d9091205ec22d84610c8e03d40bf85750d7a14bc2ff87030b76133c16f82d30b5a0f542cd856707020e0c0f481cd03be04240fa80db066e1d1c0be805b0001201e356846107fe0e0c075817f0d7a17fc3a888068123183428084870cfa1aac1b1845b054a0ee411b85bf0c8e21a41ea809090d311841c08383039a03ac0fe88678d1605fa048c091100f06bc31c460d8cfa036413184610d66201c17c885d0d3a019c3068180900f19f424386ab01b2219c35683b910ce201c356486790221e9c0ed8865896e12e42f548618e7a1512403c1b10c8e03d40ad855e8dbf) (ReplayFast.packedGroup 6 0xdc61f48370867700240078758861f140419d41c385a60c3a0b3c1c30f65018e0b38062893b14042ed4393877a1fca1b3c48b0725097e1b385968423127c12f414f892e08420a0c49d028103960a780e48a17127435544fd82ce0602279c56d0aea175c29787c881bb03743d544ef82160472273c6d5030d0e4623483908147028c02a44e5846a0c52259c3e7083212ca010c0210a71097e12f808b051d13863b3853d01290176150806f0f4a01744294147828e0e42250c55b0c1108663d382191021118635c86f688b7059c22d443f88f21314261843e80c7018c2c28460890b1b6436a87048813102431944818ce620cc33544638fae1fba22dc06308b51186031851088bf0bcc182445d83d610e222dc2510ead11060818107002110fe18282788873123c1de843882a30e7c1cc80e102a110e61b186f1073e001c07085bc884703f40c3409188ce118c04844098c6a20cc31b40718e32182a02fc07102ce017a1fac2e10e310f0e1ab83ab0f790e8632a8656872f07242c1431985ce0c621c6c6b90d861bd2012c021004a0a12038c71500e205fa10cc21903c320441fd81e1003e16e21bac0fb03a61c3a1a1c83d084613a219dc4a705c217ea18cc073094e1d6c23686a882830dac0a0429387e215f2137c26f09f109fe25e84bf001d008e011881284df0cac01e425d8e36133a082c1df020a0e1a10bc64708060fd42f5421587fa0fc42f54211897e0c9c27a41f188120fe42f5418387821a0a0a0c115073d02f62c68304814b1f2c267405380ea20d2025c0bd0095011e25e858c802f1b1c1bb4015860a0e12001c1770c5d00060a08375090a20a4000821100a605ec352871d00061a5c38984bd0bd60c6420e400380a6000c033863900a611741db825c800719d424586ab090a20a422e8461103e060c3568573085607c436284bd0bd6090441f8455074a171a000c21102820dd4000806f0006130433d86d10aea1cf40298479090a0054355848b0d2e0c8400b829503da00ce3bf8292802f07b41464015842205041ba800100de000c25e8053097e17ac23d845f08c200541908017059e08543ab829506a1005e312832109f610cc24287ad042e19d200ac21102820dd4000806f0006130433d86d10aea1b4c25e8053097e17ac3128263090a1a5c3b48675059e0ac423b834d06a60c94279824303d60e341d1400380a61894000806f04c61214389882909f213dc34b832509160a5c3558343102e10c431c803d0bd60bfc12182b106a50006029869100021a5c1538713097a12fc2f5830505ee1fba000c0530d221a04343848509161aac33a8829000211ec23c84c1097a19ec2f5830505ee09cc13c829500ae13f436886ad0aea15cc1dc873d0a5e147404a807f04fe063c0fd810b0476048409180f901de055c2874001890a014c33a882909161aac1b186910002118437e81f1102e13e421886ad064a17ac18280330c72019c0c085750ae61cf428e869105ee19d424586ab090a0f0c14a83b9012a01fc052818f06f60e840018015002e011c01e40a586c6042c1cb833a80670bdc1e18033090609e403c837a8067120412d826f0c4e00f401980b3034602921e1c2f706a609cc12184810c4e00f21a1c45f08c20d0a1c6c117007908460a0821106e90c66153831884230e3402986b30d4a084434b83c3083b0cfc348421180a6122c35584b50cea07c435684610366084431c86e30ba9085e1218217042600f4386808d072e063a1c6c05300021ad4359838d0d2206cc31c82a300de014c00086b50c461a04343841d0eca1ab416782d70e120f5420381a50c8e19ec0ad851a86870b9c3ab433b870a03ac090433780120422182c1df03b6082c006800f038907c621586fc8283014c22f84610d3a050403782a109c21bfc359414180a61a74311868702f60a9422d86b3088207c4352871d076e0504033863900a6116c359845d04bb11840bf85730d8a1ef421f41f180a61104356869d0d2210e4152845b0d66000435a8461094211dc26084bd097e19ec2f583fd03b609741c383810c7203ac1d283bb060605fc35587530d7a1ae41a1830500ae17fc0f8874706760cdc38144a18002014c35a869d054a095c242825d0c7219d437e84f9084e0c9c2f581db06061d4c03c807506f60044244c36709051106029869d054a116c3598505077208dc220445b80a606cc12e86388873014c34e86230d0e000435a817b0d2e122c14d86ab0cea10e435982b303d6116c356842b0e461bf4352871d097a12fc0a085eb00ae162a22dc05307721a7411b85050d2e0a6c220c45b04ba16fc31c843f835e191a21cc00100a61ad424586ab08c21c1c35681b10c8e03d40ad864f0db5107622f84610b5e1f6220bc84902fd0f0e19082a705f20d321c6c4b5090a1afc414882686f705d441b4305876211840bf85750ae614bc28e830503f10dd602980010d690d06353833f0d250976230874c8183030404b41f7905e1fba029c37b00a6024e19f879e80a705ec0c9825d09420a5402981f708be1184242838d0cd20d0403787570c9a0b3c049867705b619b2049c4b506ea0c9c049438d8326097414a805303ee117c230837b00de1d5c1c682db0b6e212c336438d86c60974250845f06f60a5423085f30aea1b4c39f81cd070a03ac0378757059e064c02981f7090a)) (q (ReplayFast.packedGroup 6 0x209a06cc4b709720c1423c80d904560c0413c818b059a040c03b8200859b001c32c418b84560c040c584b709720c1432e83c1077a142c2de8007035a0e82115c4b70972001c0d68568831712dc25c830508f211dc1c08385059a135c0c5827881b312e425b847900360024180827880fb029c03e400781b212dc25c830502f60b34115800681b306cc25b84b9060a05ec166822b0c71001e053817b071612dc25c830508f211dc17c827901b2001c2028387003606c4084438b896e12e4182847701a60e2c1c380eb09a108ae1e0822b07790e2e25c88268457142c25b84b9060a197423b81b10a8208ac2de81b30715150615287eb0ba2150407580f50a560e1c32283d50ffd142e17c82ad0a150cde34883c10d1e06cc31880670b2a1902166c4b9096e11dc1c08385080a101c162c00f066d088e162822285970b2c16684828d430c9427d446384ae118a343c49706421ed2313c3bb0c4d183607a860c828b12c40a240bf896202fa327c4ad0f89153e101854e8b2f122c2cb41658002059220dc48b10a90cce1d7841a85670ccc15942af86660aba08cc333023108b6199822c865b0ccc196435186a2193a1a7c34f0c9d0d361a6864e86a70d4c327431b8636193a178c2f10c9d0bbe177864e85db0bb432742a7854e193a1a4c3490c9d090e121864e848f091c3274345868a193a191c3230c9d0c96192864e863f0c7c327431d863a193a190c3210c9d0906120864e85ef0bdc32742ff85fe193a17ec2fd0c9d0bee17d864e85f30be432742ab8556193a156c2ad0c9d199634381930cc917162e284a28d3f05840b18483098a19ea2b8c0fb0ae1026604c8095016e0082003c00b000e01f234ec3e1076a03ec048469b853a1ff233ec7370cf909be1d3826e865312fc19440e9822a03a234cc495085613da342c363090519f628c81848ce30fec2dc44f5885613d2327c69f0d390ca6194803c802700bc009459581ea056c32786888a4f165429385f0861f0c34187440d826a1032336c493031d199e12b849b0905186e0ca86ac86f305fc363837884df186c13741078c36041a288c61b0a2114e630d85388813186c20443978c360e5a263c61b098d197e30d87d08caf186c3ee41c58c3607120e5c61b0395081e30d82068413186c10441c98c360722100c61b040100f630d803c8bfb0d8c1de83848b6f10bc27d446785ce01cc23381850aea1af436985ff0bfa134a233c46708da1ac228dc1a50cf509de13b85b6888f111c2db44098a3616da10cc2190b6d0e2e1c5840882a305442db445d88ba16da21cc4390b6d07860f085b6828305042db46558e5616da117c22f0b6d193638685b68c871fe42db463b901e16da1c9c3930b6d16e62dc85b68c6b20442db46338f9e16da317c7230b6d18b637885b68c4f1dac2db46258e4a16da2b5c56b0b6d16ce2d985b68c3b1bbc2db4117822e16da08ac1150b6d10b621685b6886710cc2db4431886216da212c4250b6d0dae1b585b6877b0ef42db4495892a16da24dc49b0b6d123e24785b6878b0e2c1e243a3874616da1cec39d0b6d0e6e1cd85b6873f0e7c2db4399873216da215c42b0b6d0da61b485b686c70d8c2db41ed871607b21ddc3bb0b6d0efe1df85b6878f0e2c1e3435f8db21b1c06342d585aa0d7a30dc61b03261892306c3eb0a321cdc36d460385ce0e3211ec23d02ba112a2fac16302fd178e07d85f684df125c13745d382c606722dbc7970d5513461528570899f03dc2db43ef89a20fbc26745ad8d9e173407b85ac8ba3034c2b844fd80b613f22e4c00102c612c4237441787860fac2e8437184aa094c29b81bd06e109762c1817e8123105c048846b04b9106e20d8395821e0e522acc5010ba50a2614481ea890b1404242436787620d9c2ac812085170a2c0f5441180da1722091c3b102450d1e000835707560d1c3f442c7858e0aa420845db81ea15ba187c0d3061d174e38280fd0c0a17fc2bb85cf02fe11ac2d7453d898614f22dfc2370b7d13b60ae81570dd902fe0dc819b017e13b21aec41506b9171e0b186d889d70a8442b447388e61baa0a2c1b7033205142754277892a09da2e2c2a903d5170e235863c8b7b0aa43f745b781a60b841f584ad09a618142a58535005a1b2c0948155027116be1db87bc8b5b0fac39a4107820e040c0e440c181f6049205cc0b901810126024846e8b4f0ff422c459d89be16322cbc5b50bbe1fb22a7c3050a9d164e38186d50da1163615481830b6607b4163421d843a103a2c5c0fd0f111616034874e8b07058c32f414d825205320b2c4ad02c90ca619484f88b03058c3ab44478e161014386433b8bd2111a105c20b06750d7e12782668677003419d40ed81da04341af405180a21df405941f183e2191a1a1c16902561c8211fc7e7070505960b185c30da103ce286816501e605fa113c2270ac208fc1a1437788d60dda038c2cf00e1010602080b0893b127403384e68a1711e425b84b90a1515c6033856f8d0a061a2b3c07b00ee00421f7c2d307bf0fbc1ef859a8abf130c2c645138a261674110454f87fa0e022a2c4c5090514f6262830486bb0d741c7453984ea09cc0158075038912ae2558726858f0aa424882c6856f0adc12982808a670d943e9451b86c60eec2dc83810282144600f81c48a170c14139440188021d82249c4930a15) (ReplayFast.packedGroup 6 0x20b40d981a30cee160c1f5884c8527079c07d8357076e0a743c381d706ce043c0868661030e15bc2ba873d0a5e02540218406850f064c2ce8251867e1e5206ac19301aa19bc33c878d067e1e542c6866b054a03ec30c8661056e0edc1ab81e706ce1e1c086810f03a2075c1288413079e160c42685d107d620b2128c1e706ae00041c783470bb217741ed85cd0a5e14c43a0830881ab1e340c1819307820a5433c825101aa1e54154866b0762079c13184bf074e0ca401c832d08260a1c1ff8459046207ec2c885210fd620b2143c66b03ce0ec407a85d10c56068c12e84f90aee0c1c2cb42638ee6064c33581e707620f0400083050afa0ff42a784f307120d5423b80eb09ee17d420987a1071e068c2ef862b0a421faa128c19303b318cc21583630c4e07ac0a7844f052503560c9806f05b60a540f680d50bda160c1c687570a7e092c12680330cd503560c983c104c60a54157832706560a1c06a80470afa0ff441f8459085e091401e40d5876201bc16d826308fe05841b680f50db60e343a387570aea14fc2ad80cf0da60254090841101a901ee282879880c30944030826680db0764036851e80ef01ec03b84c6820b04142b44135826a0b12002c1350009087609a821c80b301642b4425f84be15a21b6c80b0ad1095632b8568826304c42b441b5826a103a0d7c3f90ad1042609a8108835304d40da416b880615a20a6c1af0ad104ce0d48568823f175c08f8155021e051c0a6405986da04ca026c16b013a016412a804d0b6a0a0a323c7990d59191629d83608c830fec292415f806e057a02fc6cf00bd11160ad8444889f0eec1fe844e8c7f0c8427d445f893e052a1ffc3ff0ad1086631a851508be086220ac5c5082918ee1db86a48c6f0bf42f5463187ce1f0a314c2150c9a0c1431d8425093607ac1ce4101820215a22f6c4c10bd9071e0078009001a071a289c3b90d5d0cc61dc86ac83971efc2fa40b386d6072a00cc2ad05f60d341a9827b0de6084c1988039019202cc0d780188967056c259446f8f161962211c2df0f5d106e2488512882b123c1de8414867b200419e43cf898213da196c4fb065a13da0d0c1a10ad1069e0d38568868707141c241b1836215a215dc0670845094e2d5825308de0aec20d428583ce106c1428253010a0e820a5c2a70dc1051e0a58146841312c40cd83430a2d05b60b6847d08ea095c12d8259020e0e0c1c3830503be08240f583c7022a0f3c3bb452d8a5a182230ec2790c3a09ea0bac49f02e9112e11d844a8c3b095c15944d584ae0a9c13a43cf879e0e8a244c0130d0905d60ba848880bf1354373805f10060a2a2cdc4bd1031165615387ee8953130434c441586c60e641178151079618921dfc19305e717140a842b7877e171432a40a5895210540524229853a079c15b828308360e2c0428228804f0bcc25c8259004d15a63c98646865b12fc196430f854e1ba214dc29b061d07a61b681e90905158618e82ef069d155e2ab8360813f027c04d83a08aa3073c1d0401d803a197a2a6c3d50c99072612d81c88a8315dc2fa453782b21012299c715045514a61b1838281230fac07e80908a4b0be426e44ed85560a32227c3810426113a1b8c31d09d90c261ab83710612106a28bc09d013e134228ac0070f4d00ee01d81188a270aac2514317895a1b5a024c1ff09a20c5c02442198026086200ac5330029143e04e8059015913d607a815b09e9142e033859489eb18242a885f089e305b4249848289db125427a44db85ee0bb42be44d9855a128a009c013032a001a06ac10d01a9004e0d8800700261e2a25dc5030fc5004e00380130f25070630e82ab08b9004e00984b709720b14003801309761e8407584770e7615cc28e81c10fbe1e621f7c66507dd0dc633283708047199401144d78cca13b2267c665099d0f7e33283de89a3199436044a18cca144a02ec66500b90086332802082cf19940b341bd8cca06f221ac6650e91102e3328536880f199428744058cca15321d0c6650dd90bae33282ea83ff19940ff438b8cca15821b0c6650b350cde33285148603199429442cd8cca149201bc665006d0a2e33285168457199421a40998cca0d82031c06f0d21001e33a8007035a196425d867b02c6004c07581b30c721a4403981850aea1cf40d88647096e12e4162800509b6018c04c8595065e1ab41208409069e0a2c1a94099800e06b432c84bb0cf6058c00980eb036618e43488073030a15cc28e85750e7a06c432384db0992102c33280730c460ec42ca8743065e142406680d10242184c0878528801709041a94005800a002c0844063896e12e40098405001a018c32881950881018e00984b9096e1014004800f080e05ec08440138316001c23b84d907060cdc0c5801308ee13641c183c1070e073403181b3036218a431b84f101ea056c250406380e606c40c9863f0b2a19ca009c4bb0cf6062c0b1865d000e12e423b8691104e0e1c0e68013036e06c40d986470c7203d403981850aea1cf4369866500e60a8c0df879100c60262009c86508ee12e44138387039a08340c580070cba1a4425d867b094a1994311868102c606cc0d886390c8e01cc07a81850ada15cc2bc819b03320d0c04f809d025a004c360418b81b206b432540d98322064c32c4007897212dc23b830501b20e1c0038651032a)))) (q (q (ReplayFast.packedGroup 6 0x14600486a108aa115c31f83a507aa137c0bd80070d66188c34084370ee2086c0b5821f01fa0244283861100a615cc362837306ae0142029c4fd030e01ac0794051800e002434c84a9052e11e40d4819704f201443218052813f12fc1b840078012001c1778515035a027c352841d08dd01a603480670ca5027e04f8007097206940d981650a4a0f5417781ad0362002428a86a508de19ec34b806701fa1d7c2b986c50a3a15d439e829d0b16176c3c883b70b32048406680f102aa008a04fc009000e0bbc28a8203054e118a036c12b025a1342003c00900da0ec431d806d074a002428a8007088e0be40f0406d83660594036809f07e612dc292800905461a4204fc51b00da0fcc25b81ad08de058c29280090d2201cc26e81b1059e047c04f86a4823f058c03980010012188c34083c901ea06142b685750ae61524369851d0f760c2c1358267039a11a431a87a3023e154204fc0fd04d101b600485eb00120bf428a86a5035a11bc0d2867b02c606c407e81b302ca08343118681050e192403381850ada15d42b985790e7a1b4c3628293013e1a44151806d061608241c581b703721e44166409f834a19ec0d98165035a0bf40d8820d013e0a54005409f88de019c0b1809f01a21d1a04fc0090a2a1a9423780fd02c6019c0c285730d8a0a4c2ba852f0ada181c2d5857900020a1c32484b10c461a042648437013e06dc0dc84a104921a5c15381f685270d641ee8372849312c404f81b706020cdc18a82850c261794124850909d1027e0cc819b0252027a143c009050e0a4c18e882485270a6c149834e85370a1c00482ef10490a1e14380090536090438482ef0bd50a6e00484b50a4a0a1c2b08637052f00241a7835306420ac2149c4fb089a1c22143c42709f6109c1f9845507e60d1438442838fea196a140c50102f9077623f838103ba08fa134c1d3030a1bec2ba84690da609a213fc16306bd09be0b281c90a71098e0a6816484a30bec0b2424582c612b4318421385ce01cc33e405f8d72017a0f1c67b01f617d20b2c1650c71055e0ab8110834f0ffc2dc403b819e0e82013c03b08a500661a9834f06360ac200bc2410b4d002600b8009032a064c3c581a70032029c04986790cde20b40d98485087900660c981950f16069c0538093004e005c00483c1003206cc33c866b0cee068c41684a70a0219ec07a817f0ada1af430385ff0f8e1d8c35d41a7832618ac01381e3003206543c58193034d078e0b2802703260b1c0ca878b034f005c00486790cd60a6c0c1834a82cb064c31540278012005c0c981950f161e5401386790c56068c0d9867b0cee04d6280803481271cc42c140278f2a06543c58193002e002401386790cee00ae28084ea804f1e5401380170f2a0a840ca878b034e03d42e84027802e034c0ca878b0326160c3a5401989220aa437540178032005c0ca878b0326009c1e0841b048a19dc3ca836d00de0d540d0867b02ca09343354019804e005c1ff83c109b21c0407581930426065400c878a804f06543c5802701261e52013c193004e0edc33740278326098c00b81b1058e19dc0ca878b000219bc1ab80fb00560b3c17d862b00ce061c30c86610cd6136c2b685750a320d9c14e81e7079216ac39e83e9021e043409a840b004d00ae00b81950f1603ec1318357055a064c00086f9049605343158067030e1984335856d0aea0d9c14e81e70b561cf4087810d026a009e1418791080d005e00b81950f16064c0f1866f0cd60b1c1284017832600ac00b867703c606543c580f5032a1e2c0c983b10cde0a740f38357067e1e1c3ca81cd055a0be40138273080211e4292402b8b660aac0ca878b04c6078c34682630f2a06543c581e300de064c14b824d06ea19ba00bc02b032a1e2c0f182630f2a064c00b866e84c70ab42d9402b8f06064c0f18001001200ac1d2827f0f2a0b1c131826f0cde19e42e585b106ae0fac048884d0bae19ac006846d053a079c27182808057078c13f879509b20ab4341802b094e0b3c20b866e84ff03d4399857304df1b14131c3c30cdd078e1e08193042609140ca867703c61e2a122c3c100260fec3d3864108b20bf41a48473047d084e24784d90381078e0c980f500020f0420d83b10cd6186414e81e700321e54399806f0f1e13842ba8573016e14bc369851d00861614090808f821e101200cc1930782106c335829d00120ab426c808f030e015c03380190c55023e0f383b10aea13cc29783f103f2136c404402b88ea1d14015800b03c5005e1f581d300de03f4109808f08da11a400b85c0842703f41f585a90b4a15dc36283770b8107660b183b101ea1cec3a3839f0aea15cc085873d0a3a047404a815902aa02dc202418381ea17da09ac1d70f0d035603383f4801b0ec43f240098f06123426f828703261e7c0c183c1052a0764004820307fa1164122821304820e0423b826f04c60aba004c2870f3e0f040bd82b7084e035423b84bf04fe0a4c004800d038a0ffc1c040d5856e109c143879f078205ec24680d504160024006800f08fe07141c08385026a0ffa06ac193091a0b1427c87750e120352162c193050e1e7c24683fb09f2035626f831d01aa19da15bc2870f3e0f040bd848d08a20fc41ff84f7052711dc25f827f0012003409a8342850f064c14381eb0c6619ac14980670c56) (q (ReplayFast.packedGroup 6 0x2641f580fd0d46170c0e941bf813206240df41d3813203f436c85730a3a1f7c35141bf83a60852056c1690159053e17382a308c902663cf86a4809b0a740f38001009a058c12683ad0be61d5c2b6857505ae0b940a785c90da602640ea81be8493142c0d9423f8a7e1faa10fc02f043d08ee11b852c845f027c0f7422d8d5a0ecc35240e5836e07640cf80e5074508a60dc81e2844b00040a280bf0869059607e86b68297027c0c6814a815b05bc0f14029845a001c00486b30052023435280ad07aa0b3c07e83b70d6d00a6004816500521a94114846e82cb002400386b307aa0b3c1ff808d057e0b0c17681650d220894116c02908dd089603986890aea1af436985ff0ed2134c34b84a7044908a600482ed083908960c681ee84470d8c278421f82de07ba10dc1af033e17aa0c5c36b0ed9056610d818a808b0564022421b836606c40c1800684330b740d942178776114210ac0fb06f108260f3829d03f1029625384190f521c4406284d70149032e2cc85ad0ab501be14880cb03e9017603786c300ba1182102c07b09d5048e15187b70e8502961d78123014a1124087823b0741080e3c6809f09d9053e0f385ab0bae0d740a741a981620e62024c6630091029e05381a882cb0bc40b2407980f205920d1c1a302c906ce0d98164835706ac0b2407580ea05920fbc30302c907d626f822c83df13e432441e389ee19220f0c3250c9107662188648838b10cc32441b9885619220dbc4950c9106be25f8648833f12f4324418d892e19220b7c4990c9105a62608648804b0094142414f891608a20a6c17702dd05062458252814b0f64052412b875e12ca026c0830099046e0b1864e801b122c0064109876a1112081c5050845037e0398602816307bc2e2403986ca00e2056c009042d0236004821480f7002403d40478c460024310402f863a1922013c49f011a0c8c14740178d02002433f4015815a02c4017851680070cc400b83a507620d8c13b8495085618bc06f81eb04ae053c2f58215002a1cb40238687004e077c00140df840a153a04fc3210c91012e0338688803703dc1ad812b02d203c406f811b0271006632486ad013e085a00bc189002e0ee4070401786620ec400d83a5002e1acc009844703c1005e1d2801b07620cc433a819108de0d8c34882a300de0db407a87330aea1b4c00b82e708ce04241354017874a006c1d883310cea1924253819108de1a44151806f06c60db42ed80f50e6615d439e8095016e1b4c16a86bd0bfe15cc28e856d0af200ac24986230d0205940d1867b02c607640f5827d002e012c1ea83f1042a1de40ce84d3020600640db812d05c611341d0839b02b213ba08cc17b032d005e1b18017047d04260e6854c82070bc417f85ea81e70f9c273880481c3002432340a3857611ba00dc01b07620cc42478189074a064c20a4039835e041200dc6490312040c25383a500120ec41b1801b0a52193407581cd03be00a423780b50a0200e42098425060a0964051869f01e6197c0b5867b01c204040e2816f0d2e1f1c2a0860e81c3002423780eb000a10240f285010002188c34085f50ada15d435e85790c0e14bc2ff82a5028a1b342dd822503e9028e00483b1028102860508164807302d432681db0a5200e424d849303d6009c1ce40398c9a076c0ef852906c60e641cd81eb01c2009c12b81c50212197c045866708a614f408c803902de08b41088271029a028a0b7c08b04ae0b2c111805504e2084205ac451011319340ef8363085a1094182825905da1164123803d063e0d34153827103d602d4249865f081202241658054805300243cd4027804e00a2072c0e507a5006e00483b100360506249867480ef067c33d401b8312002410a825907fe0ec41b1864902060e940a081eb0036120c11184c5058619ec03b879b07fe129c23780f502de1404153834c82df058c3e081b880ef19ec1ea84c90c9203ac1bf82790b2a015c03b81e2803706241d88363020619241d2816108f605bc0c6838501c6006c1308440803709642378109003609e4167828105d906360c481df0cbe19d20b7c0eb01ea0e1423781df02dd0506004821504b20f541b1864907320e7c226814101d60dfc0a880e102d619ec0c682590012120c11182c304f20d3c02b856703c714042bf846e82830d8c1cc844d0826002410a825907aa192425384c9070a077c079865f02d6050424182230cf6131c16183a90d2e0d3c28087c70c161b3c35d41899086002431d410382060ec42898103074a0d8c0c4852907ee0ee4356848f0b8a08ba0c4c36302060e941dc86ad091e0efa081c3a500120ec435983fb0432109422840778206062403b41b98bde16e20c2c259097213c20b5c1730a89054e17a81648263015c033825109a9049e004811f8a1619ca08bc6690b0a19aa05ac009032d014622883a5001217ac12380510c920dbc3118437034219ec0b1814d02ca045c01e80b501e6019c19f86d101f60f1408f86910ada15d42b983690926049c2bc873d0a3a1c840928121036e042c0af83a30f2207ac14a808d06461b9208fc3a506de0f1407d81e306d215cc1e9851d08f611c4090810b031e0e8c04681ea822f0dbc0988153078a045c33a40f3801219d2028c0090d4201441208247007a16dc18e80f280a3002427d831d00a203ce2f5859b0ce9) (ReplayFast.packedGroup 6 0xc0064133834e0032046c08d001904be12a800c825307c40064105820a0032080c1010019046e314800c82230704006410d89120032024c16d0019004e009800c802b005402441098ce20032083c439001903fe1b1800c81fb111c00640fb8776003207bc625001903c622e800c81d30ef400640e18b72003206ec4090019032e2fe800c819310fc00640c7820e003205ec0bd001903162af800c818709b400640c1860a003205dc25f001902de413800c816b0e4c00640b386da0032057c385001902ae0ed800c81530df400640a383be003204ec381001902661c1800c81270e1c006409186ca0032040c3ff001901be06481f4808f06bc10f40178c2e1c0c35d86e705d20f6400b838b015601040618096806309640b54023801a0eec1ff80b4802b0dbc006c02308de0054018800c8083154c166815d01b9005600a82628047005409940178f2202ec1d0400d802a027400a8263013203ec0c4800d00de129c00a8023002e011c03381870ada15d42b986bd0af2181c2a4851d0d8a17fc0608121027e068433d8081053a010417482d901220d5c3c4810d01fe0f6c28b81ff025e174a048c2d905d2058c04c80fb00020244265837301e20d642ab811080831eec0af80d10081024600684a701321cd440d86e7017e0fa4113408180ce026407d81870aea1cf400a87910ae2025405b815e804702640378023001901be00a8547032600541a5406582ba112a016c075005900763ed801d0fdd012e160806f0519005600a800d00ca13fc04c83b5009602443c140658096065400a809908de0194285819d0141019612480148097003400a8099086e08b402584ff02b6032a025c6b3035a1acc0d98015086e02b2011c4ff0d39006e03c807506f602cc0748010802b031c006801b094e02641f5846f002a03f400b8023014615cc35e851d0d8a17fc26982d905d2062407881490242166414581550aaa0442011c09900960f0a00dc0e1027605643564015803611bc00a8099008e005c0328189031a055c1f5816501fa085436d81d703a215b42b9851d0d8a1e8c09085990b5e0524078815508d20bac011877b0572020402d852280cb02642ac800c803711bc00a809907d602840b181be802b06cc09d400d802a04cc237801b001a00c62f18098805b01e4008401b84c6005600a801b001a141404c815b076a0f8c07b823a8037024c08481ad01250056049861b0132067c1f58047002e03dc00a81b7001a06e408d867b095a06240d582e101a6134c39b85f90c0a17fc2bc854b0a6a173c287802d00361e04267846900ca02a428681290456026c0cd80af018a00c415e8166835706ac049419f812604ec0ac861a82771acc00486ae823705a40f1409388de024c0c1800c8127026423780fd002a06dc00681b30126046c33d816903c6104c09d83e3076a056c30482370aba0cea08dc099001a005423781b3012604ec0ce807b023506761da815b0b8e15cc28e8282827702640c4819e812706dc359813b0cf605a411480930d5904ee31183eb0b8e1af42ff86bb095a134c19a833905be0b4c2b986c50aea1cf441185af1056016c0b3401584a60052084c1950d65031e0c88082802b003404c846f0756005406381090276067a084c6b305c21832063c3ab033a1e340cf80c70b9e17a413f867b02d2078c0c984130cee01ec084419f80121abc03d8090833b1acc0c6c3eb109a055e0b180a0802b11bc00680990cba06cc00a813b818e012e2ea85770095005623783ab06ae005c023804b01a6019c2b685750ae6152436281490f020f541f681a509ba19ec16780ed0029049e03d86ba815304ec054819c823f06dc1b58482810719d403bc0090ce5003600680070106064c0c8807701cb06cc056c6ad0a1611ba041c077001a001c0d681b3032e047c3c5407783620032028c18d045d00be1a28454803306dc0cf81d903c5002e17b800a801b020c33a8191010600bc359800d0cea02641f5846f014615cc36287e901ca1ab40dc80ad014d003604186b300ee00bc04c867502de0644237871d00ce061c2b685d700320f54423805101320d5c1e281ed08a2052c209800d0d2d006633a81910e3a11bc03381870ae61b140b780990fd20394356801900a308a40dc81af08aa090402840e581320ed4340846f0e3a019c35b818705b20ba42b9851d0d8a03c41eb838b0aa618240ab8120813b04cc2374083832619dc03b802f032a11bc0c981270f1a064c0ca846f00ce026407d81870ada18642b986c509b20e94004867307c2210431e83d70a3203c40e6846b08d2068416782d90cf616540de866b010602742914077805e026407286b30d2207140f083eb03a601da0f0c0e50d2204cc0e241d3895a1a4417384d30bfe168c2e78691054609920e2c099067e11ba072c19508de00bc1a0809908de00243cc879501f60ed41f0821280a705a40f7402f8356098c04c846f01fa00bc34086230d660fac04981890122141c308855500a615cc28e86c5024216641e180f1027e0442049c15b0bc100be04c826303a600240c9840d0cee024c12882ad069a00bc04f81e10f1a13641d2835303260fac10a884d039a09ec13981eb00f211f423c81c901ca003c121803d038a078a0e9c1d304a706443e641d3813211bc20e879508de098c21e8009013203f439985730d8a))) (q (q (ReplayFast.packedGroup 6 0x16c035801305661a5c0f3830d0532070c210841f002e0b3c19e85fb046608e401d40178006079c13a861d002e092c0e680db03e608cc268401381ea140412b849f00260b3c0fb8153026605f400281610905004e12b86230d02129c28082a50062015c0098029029100c600180f5030e15bc2b986bd01ae033c28e85ff02420fbc08783368053000c07a82a50a021a0431184870c3a03240e6867b02c61cec0e5856d0aea1af416982df0af2181c29785ff028a02fc41885bb0741004e0168012804705cc062401b88de1acc280826301aa08fa00bc07904dd004e001849f04ae07b403c861d072e02ac32f806f01160ea400282c900a900361f38442800b11dc23f80910415000e001800d0036004c24780e901fe064c0ca84a3022206c407e878b052a02d408381e50512071c00b810d0d3e008c03382dd030215d4369826b039a032c00280e3034a05e2011c1b3003700340ca800d0326000c006802301d2041c07881e5083600a400d813b0be2158c197401b801a03a400180f10036106a014c023001a002400186930d1e01ec17080d30a4d008e01181930019008e01181950019008e0068003022200343c58003020e07941318017003613d409d401b840a1e2a00bc00d0012000c27a868e801b1e6c00b800d02b202b40d9800c802f06c4006c00d08de1acc00b80f500061a44340806305461e3c39985750ae61cf4369851d0aca048c04a82d50c2a01fc35680fb0036007e39985750da60b9c233858508b60f7c29d8086803719d4311800300320474085866d00360dec1ea813e803704e409e8143007e101200cc1550a6d003623786b300061a44275802b0a0a00343564017802e1acc001846f0cea1a4434080630546006c02080470d5a00642f5820d04c60b9c06f845b0a7e048c04a81a10cf6160418b824f049a0f6432280868037000c34882a308de1acc07f8263063213fc35680fb0165005e359846f002a000c3488035026a141402086ac801b06dc0184003801a004c001848f01d203fc0c984a301620544316839f0186062a006c0030326000c24780e901fe003425180b102a20e64316839f013202bc06183cb01ce03040d7811e801b000c074848f01fe005c006801b079606a200dc0e9091e002407f81b5043a02ac2de80cb03d60542006c00d0005005e00180e9091e136400d81a1002d006e03d85030275005e0ca800d0cee1e2c2c1867b07aa03a424784d90002020c09385f90c0a180430c86610af2181c2bb852b0772051405f816504b900560d0867a801b03a424780ff05e603da001c00302be046400180ff08de061405b800c8007005c08c849301b205ec35980150006011c00d8029011a02b4008401b800605ec01180ad0d5a004630a855b0d72007a001c0f50006124c00883d50062006c356403182ba06bc114401181ea000c15280110d5a0f9c00dc15b0a0a08ea00ac0170232000c24980ff002a011c0948019020a17ac060837b05ee02ec049801b090609e410080eb02d2015c027867b0ebe1a540c740158232005c24980ff00821ab4282801507aa04a4018867b0d7618142bb86d100ce098a00ac0410d5a1414001849301fe04141bd82a5046e006c24184a50436005405d80eb0bee0532020c1b90102055a00dc259039202ec08a810100b2003a00bc6810232005c0c880e4801b004c006825b0092031c08440178232124c06c86b3002e03d400d8041005213fc079824500ce0282014c0f5000603fc356802901f6023412c869f02fe15cc28e812102160e6c1cf844d03d60a9c1a9404182f6008c35683e709fe12ac30a402381fe03ec044807501c1006e07a84a70a02127400d83d50e4e18142bb801f8e76028200dc003054a00442df86ac802303d4001817b092603fc07d80e1013a00140e6801f0022037408a81e503d6046c0fc82570d3e219a00bc1190006036431186b302f6124c07f80a300461ab427f801707aa04a412c80310d3e19ec35d85f90c0a18042bc86070aee14ac2fa806501f203bc11240178d6603640bd81190146008c35684ff0006129c00080ff020a0dec00b8295053a1a5c0988667003603ac08080110342084433d83070da215fc2b685730c0e147421d84e8803705ec05180230d5a13fc0018623000203fc04981a10cf6058c36885930ada15cc35e82cf0af2181c28e85ff0b1e185c05f86bb100601041f2838b056a1b9c06083d10035005e08c86b301b205ec05180230d5a13fc00186230002068433d826300ce017c368853f0ab6182c35e85ff002d028e00186230002124c07f850101460f54094808100621ab433d86bb0bf2181430086070aee14ac30b83110bea059627e823d0a65028e2808003094e124c07f810506f60a9405186ad046e005407581010392120c24e814d805a04cc13c80c9039a19ec0fe868b0be904ce16782c303ee072c2f584c30cf5005611b80030c46000407f8093039a07f42c385910b1215dc3678103034219ec0b185f50da2200c38b80f901de0052051c13301d612741314075813a15ac002851080df05dc12b807501160ea4037805480f3028c03c861c80eb081c0a98075029a18720afc17b01cb056407281b082bb06e404681568233046406cc78301b219d2006c2230019055e10b800c807300e4006414982ea0032044c089001904fe0ee800c8007) (ReplayFast.packedGroup 5 0x1fdc13a40058006004c005846f0d02188c0f68005086e065c0b78047078e001c033850b0252068433d81630da215b42ba873d0a5e003c34882a3009a00a434b400f8006175c03383ad00021a04311814b0d2e079c14e8747019a03441ae83330d36082419b8235039a0d8404e83550281001e0088262800b000c005846f0d02188c00986ad000e1acc0cb800f000a0ec403386910546053c17380df0a0e116c29f855b0c22184c09187910e2a0c040878120801711bc009800b0d66001c0d881b30a161ab2005c46f032e004c00584ff0032006c348814f04c5006e00184ff0832129c1d880010d02188c0f6826300be17642c4860b09d20c1c22f869703ce0a7400d869a803304ac001400b8006065c23783b10d02188c00986ad001e019c00286910546037c29f8123012a002c07a8689003e15d436982d48017000c03380df0a7e1e4404a81230bb20b9c22d80010342002c33d80210b0210840878390800b000c237800f00ce1ab400984c90762188c002869703ce0a7400580f50d1215bc2ba8573019a0344297851d041207ec090820f021e1282005c003053a079c03380010102068433d81630da21d1c2b68575019a03442eb852f041207ec118820f08aa12842098394800b000c00981ed093e0a9c12b884f061e002c18d808b0bd6001400c8023014d006618d808d04ae127c01c812f06f601f404980bd09aa0f34017400f800611bc1d886230026003c34880630546098c07a856f0e6615d42b9873d0a3a048c00c8124801f000c1d886810c46003c34b81e7053a098c07a801d0ade061c2ba85730e7a14bc28e809500860484042808e803b000c07a829d03ce068c33d873b0ada15d42b980ed0a5e147442c820903f61e8c2cf820f0441003e00182510d5a07b424f82a704ae165426a884f003a0d4c0058027005a0c6c123803d0226003c04681e9085202a422840298296027c028806908f200ca00dc61f06ba0ccc272401582b603d411d4013803611bc152801300ce034c0c1874702c60052009c003076211bc15286b30d02188c0098263034603d433d85f502c612b42b685750ae61af42bc873d0a3a17fc3d1812502aa00a419b80370af606ec0cc812d026e134c16f82d306c100a606780b90f62025a009c00300260a7c23786810c4600a424381b1036608640d280730cf6058c25883b101ea1d7c2b685750af2175c16880ed0da601841358267039e0754234806d0a1a174c02281990136051c115402980261acc015846e8027004c00dc46f0366060c0d8401380261a4200bc5430fd5004e237801b0306000c0cb84870c461a0435984a70a020a941d8803100ae)) (q (ReplayFast.packedGroup 4 0xc002878b001a002c00780090ce60eb433581e70002019c285829d0cc206843d085830da21d1c2b6857501a216ac2eb852f0da60ccc1ae869b046a045c01282ad060e000c002878b000e0034005800f001219cc3c6866b00ce014c3d086d10aea14bc1a882310d35003e00180050016001c0f6820308f20142005c0050326002c002800f001a1e2c008c50b0695002e0028193000a1e2c006807b001219cc00581a10f42005c3a8400d801e098c002878b0c2a156c35c81a304c600143c5873b0f41002e00183e7075a0052003c00f000a1e2c003800b049210f4002400b800e00640074007800a06c421e800f09fe00143c5800704c6053c3ca40078006001400382630326003c3c581ed0696000c03382ad075a106400084ff00161864330866b00be079c14e85d90ab616242f3860b06ba0c4c3fe82350149002e253800109221e7412b83070fee13a4038880c800f001c00780050f16142c00180050a0608dc1d6800b036610f2005c0030832129c0064007800a003c00381930696000c15280050f160eb411b850308320004253800b0cd205c416d84cd0b420f6430c8003054a1064257805d0bce12ea007c005032601dc0024007800a064c0018005001207b400384808017000c253810307ca180429587fe800f124412b82a90096) (ReplayFast.packedGroup 0 0x4a600140c98005001a1e2c00486730022)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2443959 : (runProg 6 (evenMask 217) (s2443959,get4 s2443959 0) p2443959).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h12 h20 h27 h32 h36 h58 h60 h92 h94 h96 h100 h122 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u36 (R u20 (R u12 Z161 12) 20) 36)
  have u7 := Z300
  have u71 := Z301
  have u76 := (R u12 Z546 12)
  have u84 := (R u20 Z970 20)
  have u28 := (R u92 Z1394 92)
  have u30 := (R u94 Z1500 94)
  have u95 := (R u96 (R u94 (R u92 Z1633 92) 94) 96)
  have u88 := (R u96 (R u94 (R u92 Z1643 92) 94) 96)
  have u80 := (R u96 (R u94 (R u92 Z1644 92) 94) 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2443959 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u101 Z1890 101),Z2793,Z3877⟩,⟨(R u12 Z494 12),Z2191,(R u121 Z2944 121),(R Z4097 u60 60)⟩,⟨Z897,Z2372,Z3267,Z897⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z2588 u122 122),Z3644,(R (R (R Z1311 u28 28) u30 30) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u37 (R u7 Z1962 7) 37),Z2824,Z3931⟩,⟨(R Z621 u5 5),(R u12 Z2236 12),(R u92 Z3098 92),Z4152⟩,⟨(R (R u20 (R Z994 u4 4) 20) u28 28),Z2414,Z3339,(R (R u20 (R Z994 u4 4) 20) u28 28)⟩,⟨(R u96 (R u94 Z1528 94) 96),Z2645,Z3708,(R u96 (R u94 Z1528 94) 96)⟩⟩,⟨⟨(R u7 Z337 7),Z2051,Z2875,Z4008⟩,⟨(R u7 Z722 7),(R u101 Z2307 101),(R u121 Z3144 121),(R u7 Z722 7)⟩,⟨(R u7 Z1139 7),Z2460,Z3436,(R u7 Z1139 7)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z2684,Z3759,(R u37 (R u1 Z1677 1) 37)⟩⟩,⟨⟨Z447,(R u121 Z2109 121),(R u57 Z2922 57),(R Z4036 u27 27)⟩,⟨(R u65 Z840 65),Z2345,Z3218,(R u65 Z840 65)⟩,⟨Z1235,Z2511,Z3515,Z1235⟩,⟨(R Z1760 u100 100),Z2764,Z3820,(R Z1760 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u101 Z1899 101),Z2798,Z3881⟩,⟨Z531,Z2198,(R u57 Z3011 57),(R Z4127 u60 60)⟩,⟨(R Z911 u84 84),Z2383,(R (R Z3290 u32 32) u60 60),(R Z911 u84 84)⟩,⟨Z1322,(R Z2593 u122 122),Z3653,Z1322⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u101 (R u71 Z1988 71) 101),Z2836,Z3961⟩,⟨Z657,Z2252,(R u57 Z3110 57),Z4157⟩,⟨Z1025,Z2424,Z3386,Z1025⟩,⟨(R u96 (R u94 Z1537 94) 96),(R u36 Z2650 36),Z3715,(R u96 (R u94 Z1537 94) 96)⟩⟩,⟨⟨(R u1 Z396 1),(R Z2059 u100 100),Z2884,Z4016⟩,⟨(R u71 Z746 71),(R u101 Z2317 101),Z3158,(R u71 Z746 71)⟩,⟨(R u7 Z1148 7),Z2472,Z3456,(R u7 Z1148 7)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z2700,Z3773,(R u101 (R u65 Z1703 65) 101)⟩⟩,⟨⟨(R u12 Z453 12),(R Z2141 u58 58),(R u57 Z2926 57),(R Z4041 u27 27)⟩,⟨Z859,Z2349,Z3232,Z859⟩,⟨(R u57 Z1253 57),(R u121 Z2525 121),Z3536,(R u57 Z1253 57)⟩,⟨Z1791,Z2770,Z3828,Z1791⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u37 Z1913 37),Z2805,Z3889⟩,⟨(R Z541 u76 76),Z2220,(R u121 Z3028 121),(R Z4137 u60 60)⟩,⟨(R Z943 u27 27),Z2392,Z3324,(R Z943 u27 27)⟩,⟨(R u96 (R u92 Z1421 92) 96),Z2616,Z3660,(R u96 (R u92 Z1421 92) 96)⟩⟩,⟨⟨Z267,Z2011,Z2843,Z3971⟩,⟨(R Z678 u30 30),(R (R Z2273 u76 76) u100 100),(R u57 Z3118 57),Z4164⟩,⟨Z1053,Z2434,Z3401,Z1053⟩,⟨(R u96 (R u94 Z1541 94) 96),(R u36 (R u20 Z2657 20) 36),Z3721,(R u96 (R u94 Z1541 94) 96)⟩⟩,⟨⟨(R u65 Z424 65),(R u57 Z2074 57),(R (R Z2907 u88 88) u128 128),Z4024⟩,⟨(R u12 Z769 12),Z2330,(R (R Z3181 u30 30) u58 58),(R u12 Z769 12)⟩,⟨(R u71 Z1174 71),(R (R Z2486 u80 80) u128 128),Z3477,(R u71 Z1174 71)⟩,⟨(R u36 Z1724 36),(R u101 Z2746 101),Z3780,(R u36 Z1724 36)⟩⟩,⟨⟨Z457,Z2158,(R u121 Z2935 121),(R Z4045 u27 27)⟩,⟨(R u20 Z868 20),Z2359,Z3236,(R u20 Z868 20)⟩,⟨(R u121 Z1271 121),(R Z2562 u58 58),Z3566,(R u121 Z1271 121)⟩,⟨(R u36 Z1819 36),Z2780,Z3854,(R u36 Z1819 36)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u101 Z1936 101),Z2811,(R Z3905 u27 27)⟩,⟨(R (R u12 (R Z572 u4 4) 12) u28 28),(R u36 Z2228 36),(R u121 Z3038 121),Z4145⟩,⟨(R Z964 u84 84),Z2406,Z3333,(R Z964 u84 84)⟩,⟨(R Z1469 u30 30),Z2641,Z3668,(R Z1469 u30 30)⟩⟩,⟨⟨(R u71 Z320 71),(R u36 Z2029 36),Z2862,(R Z3977 u60 60)⟩,⟨(R u7 Z713 7),(R u37 Z2285 37),(R u121 Z3137 121),(R u7 Z713 7)⟩,⟨(R Z1098 u30 30),Z2451,Z3427,(R Z1098 u30 30)⟩,⟨Z1569,(R u36 (R u20 Z2666 20) 36),Z3746,Z1569⟩⟩,⟨⟨(R u12 Z441 12),(R u121 Z2096 121),(R (R Z2911 u88 88) u128 128),(R Z4031 u60 60)⟩,⟨(R Z782 u32 32),Z2339,(R u94 Z3193 94),(R Z782 u32 32)⟩,⟨(R u20 Z1194 20),(R u57 Z2493 57),Z3508,(R u20 Z1194 20)⟩,⟨Z1732,Z2755,Z3786,Z1732⟩⟩,⟨⟨Z484,(R Z2168 u122 122),(R u121 Z2940 121),(R Z4049 u27 27)⟩,⟨(R u20 Z878 20),Z2367,(R (R Z3260 u95 95) u128 128),(R u20 Z878 20)⟩,⟨Z1282,(R Z2567 u58 58),Z3589,Z1282⟩,⟨(R u36 (R Z1842 u4 4) 36),Z2786,Z3873,(R u36 (R Z1842 u4 4) 36)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u101 Z1891 101),Z2795,Z3878⟩,⟨(R u12 Z497 12),Z2194,(R (R u121 Z2945 121) u122 122),(R Z4098 u60 60)⟩,⟨Z899,Z2373,Z3272,Z899⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z2589 u122 122),Z3645,(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u37 (R u7 Z1971 7) 37),Z2829,(R Z3933 u60 60)⟩,⟨(R Z649 u69 69),(R u36 (R u12 Z2238 12) 36),(R (R Z3099 u122 122) u128 128),Z4154⟩,⟨(R (R u20 (R Z995 u4 4) 20) u28 28),Z2415,Z3382,(R (R u20 (R Z995 u4 4) 20) u28 28)⟩,⟨(R u96 (R u94 Z1529 94) 96),Z2646,Z3710,(R u96 (R u94 Z1529 94) 96)⟩⟩,⟨⟨(R u7 Z343 7),Z2052,Z2880,Z4011⟩,⟨(R u7 Z723 7),(R u101 Z2310 101),(R u121 Z3149 121),(R u7 Z723 7)⟩,⟨(R u7 Z1141 7),Z2461,Z3437,(R u7 Z1141 7)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R (R Z2696 u84 84) u100 100),Z3761,(R u37 (R u1 Z1678 1) 37)⟩⟩,⟨⟨Z450,Z2117,(R u57 Z2923 57),(R Z4037 u27 27)⟩,⟨(R u65 Z845 65),Z2346,Z3219,(R u65 Z845 65)⟩,⟨(R u57 Z1242 57),(R u121 Z2516 121),Z3524,(R u57 Z1242 57)⟩,⟨(R Z1761 u100 100),Z2766,Z3823,(R Z1761 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u101 (R Z1904 u69 69) 101),Z2799,Z3882⟩,⟨Z535,Z2201,(R u57 Z3013 57),Z4131⟩,⟨Z917,Z2385,Z3319,Z917⟩,⟨(R u92 Z1328 92),Z2594,Z3654,(R u92 Z1328 92)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u101 (R u71 Z1997 71) 101),Z2837,(R Z3963 u27 27)⟩,⟨Z665,Z2255,(R u57 Z3111 57),(R Z4159 u60 60)⟩,⟨Z1028,Z2427,Z3388,Z1028⟩,⟨(R u96 (R u94 Z1538 94) 96),(R u20 Z2651 20),Z3716,(R u96 (R u94 Z1538 94) 96)⟩⟩,⟨⟨(R u1 Z398 1),Z2064,Z2885,(R Z4017 u27 27)⟩,⟨(R u71 Z749 71),(R u101 Z2320 101),Z3172,(R u71 Z749 71)⟩,⟨(R u7 Z1149 7),(R Z2483 u80 80),Z3458,(R u7 Z1149 7)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R u101 Z2729 101),Z3775,(R u101 (R u65 Z1704 65) 101)⟩⟩,⟨⟨(R u12 Z454 12),(R Z2143 u58 58),(R u57 Z2927 57),(R Z4042 u27 27)⟩,⟨Z864,Z2351,Z3233,Z864⟩,⟨(R u57 Z1254 57),(R u121 Z2529 121),Z3550,(R u57 Z1254 57)⟩,⟨(R Z1813 u100 100),Z2771,Z3829,(R Z1813 u100 100)⟩⟩⟩,⟨⟨⟨(R Z61 u4 4),(R u101 Z1932 101),Z2806,Z3890⟩,⟨(R (R u12 Z569 12) u28 28),Z2222,(R u121 Z3029 121),Z4138⟩,⟨Z954,Z2394,Z3327,Z954⟩,⟨(R u96 (R u92 Z1427 92) 96),Z2618,Z3663,(R u96 (R u92 Z1427 92) 96)⟩⟩,⟨⟨Z288,(R u36 Z2022 36),Z2850,Z3972⟩,⟨(R Z700 u80 80),(R (R Z2274 u76 76) u100 100),(R u57 Z3124 57),(R Z4165 u60 60)⟩,⟨Z1056,Z2435,Z3408,Z1056⟩,⟨(R u96 (R u94 Z1542 94) 96),(R u36 Z2659 36),Z3722,(R u96 (R u94 Z1542 94) 96)⟩⟩,⟨⟨(R u65 Z427 65),(R u57 Z2076 57),(R Z2908 u88 88),Z4025⟩,⟨(R u12 Z771 12),Z2332,(R (R Z3183 u30 30) u58 58),(R u12 Z771 12)⟩,⟨(R (R Z1177 u88 88) u95 95),(R (R Z2487 u80 80) u128 128),Z3500,(R (R Z1177 u88 88) u95 95)⟩,⟨(R u36 Z1726 36),Z2748,Z3782,(R u36 Z1726 36)⟩⟩,⟨⟨Z459,(R Z2164 u122 122),(R u121 Z2936 121),(R Z4046 u27 27)⟩,⟨Z869,Z2361,Z3251,Z869⟩,⟨(R u121 Z1274 121),(R Z2563 u58 58),Z3568,(R u121 Z1274 121)⟩,⟨(R u36 Z1839 36),Z2781,Z3861,(R u36 Z1839 36)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u101 Z1937 101),Z2813,(R Z3906 u27 27)⟩,⟨Z602,(R u12 Z2230 12),(R u121 Z3039 121),Z4146⟩,⟨(R u20 Z977 20),Z2409,Z3334,(R u20 Z977 20)⟩,⟨(R Z1470 u30 30),Z2642,Z3670,(R Z1470 u30 30)⟩⟩,⟨⟨(R u71 Z321 71),(R u36 Z2030 36),Z2863,Z3978⟩,⟨(R u7 Z714 7),(R u37 Z2290 37),(R u121 Z3138 121),(R u7 Z714 7)⟩,⟨(R Z1101 u30 30),Z2455,Z3430,(R Z1101 u30 30)⟩,⟨(R (R Z1578 u27 27) u32 32),Z2674,Z3752,(R (R Z1578 u27 27) u32 32)⟩⟩,⟨⟨(R u12 Z443 12),(R u121 Z2100 121),(R u57 Z2919 57),Z4032⟩,⟨Z811,Z2341,(R u94 Z3194 94),Z811⟩,⟨(R u20 Z1195 20),(R u57 Z2497 57),Z3509,(R u20 Z1195 20)⟩,⟨Z1755,Z2758,Z3787,Z1755⟩⟩,⟨⟨Z486,(R Z2169 u122 122),(R u121 Z2941 121),(R Z4062 u60 60)⟩,⟨(R u20 Z879 20),Z2368,(R (R Z3261 u95 95) u128 128),(R u20 Z879 20)⟩,⟨Z1288,Z2570,Z3611,Z1288⟩,⟨(R u36 (R Z1843 u4 4) 36),Z2790,Z3874,(R u36 (R Z1843 u4 4) 36)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u101 Z1892 101),Z2796,Z3879⟩,⟨(R u12 Z500 12),Z2195,Z2999,Z4102⟩,⟨Z909,Z2374,Z3278,Z909⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z2591 u122 122),Z3651,(R (R Z1313 u30 30) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u37 (R u7 Z1973 7) 37),Z2833,(R Z3934 u60 60)⟩,⟨(R Z651 u69 69),(R u36 (R u12 Z2241 12) 36),Z3105,(R Z4155 u60 60)⟩,⟨(R (R u20 (R Z996 u4 4) 20) u28 28),Z2418,Z3384,(R (R u20 (R Z996 u4 4) 20) u28 28)⟩,⟨(R u96 (R u94 Z1530 94) 96),Z2647,Z3712,(R u96 (R u94 Z1530 94) 96)⟩⟩,⟨⟨(R Z360 u4 4),Z2053,Z2881,Z4013⟩,⟨(R u7 Z725 7),(R u101 Z2313 101),(R u121 Z3150 121),(R u7 Z725 7)⟩,⟨(R u7 Z1145 7),Z2463,Z3439,(R u7 Z1145 7)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z2697 u84 84) u100 100),Z3762,(R u101 (R u65 Z1692 65) 101)⟩⟩,⟨⟨(R u12 Z451 12),(R Z2138 u58 58),(R u57 Z2924 57),(R Z4039 u27 27)⟩,⟨(R u65 Z849 65),Z2347,Z3228,(R u65 Z849 65)⟩,⟨(R u57 Z1244 57),(R u121 Z2519 121),Z3531,(R u57 Z1244 57)⟩,⟨Z1765,Z2767,Z3825,Z1765⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1905,Z2801,Z3883⟩,⟨Z538,Z2217,(R u121 Z3026 121),Z4132⟩,⟨(R u20 Z921 20),Z2388,Z3321,(R u20 Z921 20)⟩,⟨(R u92 Z1369 92),Z2614,Z3656,(R u92 Z1369 92)⟩⟩,⟨⟨Z261,(R u101 (R u71 Z1999 71) 101),Z2839,Z3967⟩,⟨(R Z675 u30 30),Z2261,(R u57 Z3112 57),(R Z4162 u60 60)⟩,⟨Z1032,Z2430,Z3390,Z1032⟩,⟨(R u96 (R u94 Z1539 94) 96),(R u36 Z2653 36),Z3718,(R u96 (R u94 Z1539 94) 96)⟩⟩,⟨⟨Z410,(R u57 Z2067 57),Z2888,Z4020⟩,⟨(R u12 Z759 12),(R u101 Z2322 101),(R Z3179 u58 58),(R u12 Z759 12)⟩,⟨Z1151,(R (R Z2484 u80 80) u128 128),Z3469,Z1151⟩,⟨Z1712,(R u101 Z2740 101),Z3776,Z1712⟩⟩,⟨⟨(R u12 Z455 12),Z2145,(R u57 Z2928 57),(R Z4043 u27 27)⟩,⟨(R u20 Z865 20),Z2356,Z3234,(R u20 Z865 20)⟩,⟨(R u121 Z1265 121),(R u121 Z2532 121),Z3563,(R u121 Z1265 121)⟩,⟨(R Z1814 u100 100),Z2772,Z3830,(R Z1814 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u101 Z1933 101),Z2807,Z3898⟩,⟨(R (R u12 (R Z570 u4 4) 12) u28 28),Z2223,(R u121 Z3036 121),Z4141⟩,⟨Z958,Z2401,Z3328,Z958⟩,⟨(R u96 (R u92 Z1433 92) 96),Z2619,Z3665,(R u96 (R u92 Z1433 92) 96)⟩⟩,⟨⟨(R Z296 u69 69),(R u36 Z2023 36),Z2856,Z3975⟩,⟨Z705,Z2276,(R u121 Z3132 121),(R Z4166 u60 60)⟩,⟨Z1076,Z2447,Z3410,Z1076⟩,⟨(R u94 Z1551 94),(R u20 Z2660 20),Z3724,(R u94 Z1551 94)⟩⟩,⟨⟨Z436,(R u57 Z2080 57),(R (R Z2909 u88 88) u128 128),Z4026⟩,⟨Z773,Z2335,(R (R Z3184 u30 30) u58 58),Z773⟩,⟨(R u20 Z1183 20),Z2488,Z3501,(R u20 Z1183 20)⟩,⟨(R u36 Z1727 36),Z2753,Z3783,(R u36 Z1727 36)⟩⟩,⟨⟨Z473,(R Z2166 u122 122),(R u121 Z2937 121),(R (R Z4047 u27 27) u60 60)⟩,⟨(R u20 Z875 20),Z2362,(R Z3258 u128 128),(R u20 Z875 20)⟩,⟨(R u121 Z1276 121),(R Z2565 u58 58),Z3569,(R u121 Z1276 121)⟩,⟨(R u36 (R Z1840 u4 4) 36),Z2783,Z3866,(R u36 (R Z1840 u4 4) 36)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u101 Z1939 101),Z2815,Z3914⟩,⟨Z605,(R u36 (R u12 Z2232 12) 36),(R u121 Z3040 121),(R Z4150 u60 60)⟩,⟨(R (R u20 (R Z991 u4 4) 20) u28 28),Z2411,Z3335,(R (R u20 (R Z991 u4 4) 20) u28 28)⟩,⟨(R Z1472 u30 30),Z2643,Z3689,(R Z1472 u30 30)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z2031,Z2869,Z3979⟩,⟨(R u7 Z716 7),Z2299,(R u121 Z3142 121),(R u7 Z716 7)⟩,⟨(R Z1102 u30 30),Z2456,Z3432,(R Z1102 u30 30)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z2675,Z3756,(R u37 (R u1 Z1666 1) 37)⟩⟩,⟨⟨(R u12 Z444 12),(R u121 Z2102 121),(R u57 Z2920 57),Z4033⟩,⟨(R u1 Z814 1),Z2342,(R (R Z3205 u122 122) u128 128),(R u1 Z814 1)⟩,⟨(R u20 Z1201 20),(R u57 Z2499 57),Z3510,(R u20 Z1201 20)⟩,⟨Z1757,Z2760,Z3791,Z1757⟩⟩,⟨⟨(R Z487 u76 76),Z2170,(R u121 Z2942 121),Z4064⟩,⟨Z882,Z2369,(R (R Z3262 u95 95) u128 128),Z882⟩,⟨(R (R Z1309 u28 28) u30 30),Z2583,Z3613,(R (R Z1309 u28 28) u30 30)⟩,⟨(R u36 (R Z1844 u4 4) 36),Z2791,Z3875,(R u36 (R Z1844 u4 4) 36)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u101 Z1898 101),Z2797,Z3880⟩,⟨(R Z519 u27 27),Z2197,(R u57 Z3010 57),(R Z4126 u60 60)⟩,⟨Z910,Z2382,(R (R Z3289 u32 32) u60 60),Z910⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z2592 u122 122),Z3652,(R (R (R Z1314 u28 28) u30 30) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u37 (R u7 Z1974 7) 37),Z2834,Z3938⟩,⟨Z652,Z2250,(R u57 Z3106 57),Z4156⟩,⟨Z1023,Z2420,Z3385,Z1023⟩,⟨(R u94 Z1535 94),Z2648,Z3713,(R u94 Z1535 94)⟩⟩,⟨⟨(R (R Z386 u80 80) u88 88),Z2057,Z2882,(R Z4014 u60 60)⟩,⟨(R u71 Z742 71),(R u101 Z2316 101),Z3155,(R u71 Z742 71)⟩,⟨(R u7 Z1146 7),Z2466,Z3443,(R u7 Z1146 7)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z2698 u84 84) u100 100),Z3763,(R u101 (R u65 Z1698 65) 101)⟩⟩,⟨⟨(R u12 Z452 12),(R Z2140 u58 58),(R u57 Z2925 57),(R Z4040 u27 27)⟩,⟨(R u65 Z851 65),Z2348,Z3229,(R u65 Z851 65)⟩,⟨(R u57 Z1245 57),(R u121 Z2523 121),Z3534,(R u57 Z1245 57)⟩,⟨(R u36 Z1773 36),Z2768,Z3827,(R u36 Z1773 36)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u37 Z1906 37),Z2803,Z3886⟩,⟨(R Z540 u76 76),Z2219,(R u121 Z3027 121),Z4136⟩,⟨(R u20 Z924 20),Z2389,Z3322,(R u20 Z924 20)⟩,⟨(R Z1393 u95 95),Z2615,Z3658,(R Z1393 u95 95)⟩⟩,⟨⟨Z264,(R u101 (R u71 Z2000 71) 101),Z2841,Z3970⟩,⟨(R Z676 u30 30),(R (R Z2271 u76 76) u100 100),(R u57 Z3117 57),Z4163⟩,⟨(R Z1046 u5 5),Z2432,Z3397,(R Z1046 u5 5)⟩,⟨(R u96 (R u94 Z1540 94) 96),(R u20 Z2654 20),Z3719,(R u96 (R u94 Z1540 94) 96)⟩⟩,⟨⟨(R u65 Z415 65),(R u57 Z2070 57),(R Z2906 u128 128),Z4021⟩,⟨(R u12 Z765 12),Z2329,(R (R Z3180 u30 30) u58 58),(R u12 Z765 12)⟩,⟨(R u71 Z1167 71),(R (R Z2485 u80 80) u128 128),Z3475,(R u71 Z1167 71)⟩,⟨(R u36 Z1723 36),(R u101 Z2742 101),Z3778,(R u36 Z1723 36)⟩⟩,⟨⟨(R u12 Z456 12),Z2147,(R (R u57 Z2929 57) u58 58),(R Z4044 u27 27)⟩,⟨(R u20 Z866 20),Z2358,Z3235,(R u20 Z866 20)⟩,⟨(R u121 Z1270 121),Z2541,Z3564,(R u121 Z1270 121)⟩,⟨Z1817,Z2773,Z3833,Z1817⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u101 Z1934 101),Z2808,Z3904⟩,⟨(R (R u12 (R Z571 u4 4) 12) u28 28),(R u12 Z2227 12),(R u121 Z3037 121),(R Z4144 u60 60)⟩,⟨Z961,Z2404,Z3331,Z961⟩,⟨(R u92 (R (R Z1444 u76 76) u84 84) 92),Z2627,Z3666,(R u92 (R (R Z1444 u76 76) u84 84) 92)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u36 Z2028 36),Z2859,Z3976⟩,⟨(R u7 Z710 7),(R u37 Z2278 37),(R u121 Z3136 121),(R u7 Z710 7)⟩,⟨Z1080,Z2450,Z3424,Z1080⟩,⟨Z1568,(R u36 (R u20 Z2663 20) 36),Z3733,Z1568⟩⟩,⟨⟨Z440,(R u121 Z2093 121),(R (R Z2910 u88 88) u128 128),Z4030⟩,⟨(R u12 Z776 12),Z2336,Z3192,(R u12 Z776 12)⟩,⟨(R u20 Z1189 20),(R u57 Z2490 57),Z3506,(R u20 Z1189 20)⟩,⟨(R u36 Z1728 36),Z2754,Z3784,(R u36 Z1728 36)⟩⟩,⟨⟨Z476,(R Z2167 u122 122),(R u121 Z2939 121),(R Z4048 u27 27)⟩,⟨(R u20 Z877 20),Z2366,(R (R Z3259 u95 95) u128 128),(R u20 Z877 20)⟩,⟨(R u121 Z1277 121),(R Z2566 u58 58),Z3570,(R u121 Z1277 121)⟩,⟨(R u36 (R Z1841 u4 4) 36),Z2784,Z3868,(R u36 (R Z1841 u4 4) 36)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u101 Z1941 101),Z2817,Z3920⟩,⟨Z609,(R u36 Z2234 36),(R u121 Z3041 121),Z4151⟩,⟨(R (R u20 Z992 20) u28 28),Z2412,Z3337,(R (R u20 Z992 20) u28 28)⟩,⟨(R u96 (R u94 Z1527 94) 96),Z2644,Z3696,(R u96 (R u94 Z1527 94) 96)⟩⟩,⟨⟨(R u7 Z336 7),Z2035,Z2874,(R Z4000 u27 27)⟩,⟨(R u7 Z720 7),(R u101 Z2304 101),(R u121 Z3143 121),(R u7 Z720 7)⟩,⟨(R u7 Z1135 7),Z2458,Z3433,(R u7 Z1135 7)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z2678,Z3758,(R u37 (R u1 Z1672 1) 37)⟩⟩,⟨⟨Z446,(R u121 Z2106 121),(R u57 Z2921 57),(R Z4034 u27 27)⟩,⟨Z833,Z2343,Z3211,Z833⟩,⟨(R Z1206 u32 32),(R u57 Z2503 57),Z3512,(R Z1206 u32 32)⟩,⟨Z1758,Z2762,Z3792,Z1758⟩⟩,⟨⟨Z493,Z2190,(R u121 Z2943 121),Z4095⟩,⟨Z884,Z2370,Z3266,Z884⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z2586,Z3620,(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u37 (R Z1888 u5 5) 37),Z2792,Z3876,(R u37 (R Z1888 u5 5) 37)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2443959 ok2443959)
