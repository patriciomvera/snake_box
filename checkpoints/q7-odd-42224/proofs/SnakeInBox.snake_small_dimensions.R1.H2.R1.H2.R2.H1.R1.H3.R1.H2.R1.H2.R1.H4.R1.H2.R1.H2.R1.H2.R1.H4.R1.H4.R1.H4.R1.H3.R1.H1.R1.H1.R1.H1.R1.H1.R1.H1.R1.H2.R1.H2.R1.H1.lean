import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2480437 : Store4 := (node (node (node (node (node (lf 286725) (lf 486415151055323148) (lf 68725718605909) (lf 3244315)) (node (lf 1812111379) (lf 34088551858214) (lf 15772459235) (lf 1277980)) (node (lf 414348759850450956) (lf 125907840344261) (lf 1941613) (lf 139652339056726)) (node (lf 11476983971) (lf 12470404365078758055954) (lf 8389615707) (lf 11476983971))) (node (node (lf 13221601413) (lf 11879702695) (lf 121510733455517) (lf 3326271)) (node (lf 46732801155093) (lf 106115557073053) (lf 130307497435301) (lf 139649520484396)) (node (lf 10805829783) (lf 15436792007) (lf 15906676909) (lf 10805829783)) (node (lf 12148121765) (lf 120960776315090) (lf 16980484285) (lf 12148121765))) (node (node (lf 86321394720901) (lf 11879686289) (lf 69825498701911) (lf 3293523)) (node (lf 118208171548823) (lf 11732417495893667069982) (lf 9076870068535266394278) (lf 123157516910646)) (node (lf 53328528777233) (lf 876635) (lf 140203773452463) (lf 53328528777233)) (node (lf 11745419427) (lf 9076798002144061571222) (lf 2072801) (lf 11745419427))) (node (node (lf 2214731785) (lf 12282388627) (lf 53332622934096) (lf 3285391)) (node (lf 119307280507017) (lf 4362469408) (lf 15638241481) (lf 138551351017536)) (node (lf 106113677861009) (lf 1712209) (lf 2023603) (lf 106113677861009)) (node (lf 127555161342088) (lf 6241869907) (lf 3227913) (lf 127555161342088)))) (node (node (node (lf 10872832132) (lf 8707709976289488486564) (lf 53332555767837) (lf 3211559)) (node (lf 5570224147) (lf 100617327796375) (lf 15772442787) (lf 117658213859356)) (node (lf 990879889489084556) (lf 125908377247941) (lf 68726792429645) (lf 138553901154406)) (node (lf 29140078338083) (lf 14698602707) (lf 16980599019) (lf 29140078338083))) (node (node (lf 1188963496839159812) (lf 16040452267) (lf 123709890863261) (lf 3211591)) (node (lf 83418980732527781374738436) (lf 139100905971869) (lf 1062975421309026468) (lf 109963242962996)) (node (lf 14966579355) (lf 44535120437257) (lf 139104127590573) (lf 14966579355)) (node (lf 15369412773) (lf 1761367) (lf 69827243663455) (lf 15369412773))) (node (node (lf 112711552966797) (lf 1581233) (lf 52232909938719) (lf 3277149)) (node (lf 118209782210711) (lf 140200686117039) (lf 9076870067985174806694) (lf 1736788)) (node (lf 53330676293657) (lf 15705260236) (lf 1941737) (lf 53330676293657)) (node (lf 15503581351) (lf 123709622509781) (lf 3162371) (lf 15503581351))) (node (node (lf 5436088337) (lf 3557179428) (lf 123710025212065) (lf 3187075)) (node (lf 118757524684936) (lf 12953559217) (lf 1925227) (lf 125357748158536)) (node (lf 8265006124671624741008) (lf 1513254010118275088) (lf 1859795) (lf 8265006124671624741008)) (node (lf 96218878664867) (lf 8255168603) (lf 3211535) (lf 96218878664867)))) (node (node (node (lf 4630585349) (lf 1433647) (lf 68725718556749) (lf 3195179)) (node (lf 29138736029715) (lf 855784546461073558) (lf 59930162520101) (lf 139648446742556)) (node (lf 2214846487) (lf 1630279) (lf 13429720636300764741676) (lf 2214846487)) (node (lf 55528894341157) (lf 51132995510293) (lf 2072701) (lf 55528894341157))) (node (node (lf 110511187370117) (lf 1450033) (lf 139103053652125) (lf 3244363)) (node (lf 47832447000599) (lf 1564735) (lf 61029808365639) (lf 126455917625396)) (node (lf 1318945) (lf 468418346611163144) (lf 69826438291503) (lf 1318945)) (node (lf 125905692565637) (lf 51682885648454) (lf 69827176546366) (lf 125905692565637))) (node (node (lf 148437157003280) (lf 3557187619) (lf 12913288357382577635358) (lf 3318163)) (node (lf 18143619751945) (lf 1144019871287591070) (lf 7047274569) (lf 1884262)) (node (lf 88521357631641) (lf 6241755205) (lf 1007699) (lf 88521357631641)) (node (lf 11208532105) (lf 119311441666201) (lf 3252619) (lf 11208532105))) (node (node (lf 10805715081) (lf 103366241173668) (lf 8302034753247350751392) (lf 100065759117336)) (node (lf 87421711769747) (lf 55531042054213) (lf 8255299691) (lf 117661971955796)) (node (lf 6644080675) (lf 14027399313) (lf 17114783975) (lf 6644080675)) (node (lf 128654538801323) (lf 14967070875) (lf 3326223) (lf 128654538801323)))) (node (node (node (lf 4630814725) (lf 4228243495) (lf 105181121517887267174711324) (lf 3260721)) (node (lf 29139004497941) (lf 1107989974220062870) (lf 486445941139456068) (lf 116559775957036)) (node (lf 4228112407) (lf 179227241136199) (lf 139104127639781) (lf 4228112407)) (node (lf 11611185315) (lf 50583239688212) (lf 8389607516) (lf 11611185315))) (node (node (lf 13490069641) (lf 11879702701) (lf 1826911) (lf 3178833)) (node (lf 10256777044239291965458) (lf 69823350956079) (lf 468430992672604198) (lf 105565330604086)) (node (lf 53330676293663) (lf 8560262138234951729288) (lf 17114718443) (lf 53330676293663)) (node (lf 30239724199971) (lf 119311441649815) (lf 2089213) (lf 30239724199971))) (node (node (lf 1187857) (lf 12282405043) (lf 140202699579551) (lf 3309933)) (node (lf 17593863946248) (lf 4362584112) (lf 15638257893) (lf 116561118134336)) (node (lf 88521223381137) (lf 15906480325) (lf 679987) (lf 88521223381137)) (node (lf 96768164659336) (lf 123709622395033) (lf 3326211) (lf 96768164659336))) (node (node (lf 14027071633) (lf 12617949348) (lf 6778806307) (lf 117657945423896)) (node (lf 1286173) (lf 11953868503918762827780) (lf 15906726059) (lf 139652204838996)) (node (lf 3615787041520735256611) (lf 5704933395) (lf 16577781943) (lf 3615787041520735256611)) (node (lf 26941055082509) (lf 1810525) (lf 3211543) (lf 26941055082509))))) (node (node (node (node (lf 286739) (lf 486415151055273996) (lf 68725718605853) (lf 3178785)) (node (lf 3422724115) (lf 34088551858198) (lf 15369789603) (lf 105563585773596)) (node (lf 103914654638235) (lf 125908377215173) (lf 68726792478821) (lf 126459138850916)) (node (lf 12013854883) (lf 14430150867) (lf 8523833451) (lf 12013854883))) (node (node (lf 13221798021) (lf 12819243183) (lf 123709890928845) (lf 3350935)) (node (lf 29139004465157) (lf 139101174472861) (lf 1062977070778040516) (lf 100067638165556)) (node (lf 12819112095) (lf 1646665) (lf 16980484301) (lf 12819112095)) (node (lf 11611185285) (lf 118761551708356) (lf 16980353213) (lf 11611185285))) (node (node (lf 95117487743109) (lf 1450157) (lf 53332690001951) (lf 3178845)) (node (lf 118209782161559) (lf 11732696719070564040734) (lf 8781695141208057757862) (lf 138550679928886)) (node (lf 53330676293661) (lf 181426532859980) (lf 1144045712696983726) (lf 53330676293661)) (node (lf 12282290339) (lf 9076770979996205891734) (lf 2072769) (lf 12282290339))) (node (node (lf 3288473609) (lf 819754100241744018) (lf 53332622934048) (lf 3309935)) (node (lf 87971199107208) (lf 12953575613) (lf 1908965) (lf 139650862661696)) (node (lf 123705863905425) (lf 53331750395977) (lf 2056419) (lf 123705863905425)) (node (lf 127555161325704) (lf 8255152219) (lf 3178765) (lf 127555161325704)))) (node (node (node (lf 1089541) (lf 8707655931444491223180) (lf 68725987057741) (lf 3227943)) (node (lf 5570256915) (lf 105015642742935) (lf 1876069) (lf 125354795368476)) (node (lf 990895282853224602) (lf 125908377182341) (lf 68726792429613) (lf 139654889193596)) (node (lf 55528357404707) (lf 14430134419) (lf 16980599003) (lf 55528357404707))) (node (node (lf 1188989885118226436) (lf 12819226791) (lf 139103053717709) (lf 3227975)) (node (lf 1237015) (lf 139100905906333) (lf 1062977070777794724) (lf 116560312827956)) (node (lf 12819095703) (lf 468418346611163204) (lf 130307497500845) (lf 12819095703)) (node (lf 15369281669) (lf 52232641470487) (lf 69827243663423) (lf 15369281669))) (node (node (lf 918820095555379332) (lf 1450129) (lf 69825364418591) (lf 3211615)) (node (lf 963870386419851410) (lf 140200686117023) (lf 1908841) (lf 1753174)) (node (lf 53330676293649) (lf 5436448837) (lf 1908945) (lf 53330676293649)) (node (lf 15503646887) (lf 119311441764553) (lf 3187075) (lf 15503646887))) (node (node (lf 5436219409) (lf 3557179412) (lf 15101305049) (lf 3219847)) (node (lf 972865490711134344) (lf 869299194305052832) (lf 7449976939) (lf 126457259802696)) (node (lf 1335331) (lf 1513262256791060496) (lf 1859763) (lf 1335331)) (node (lf 129204227498147) (lf 14967087323) (lf 3244303) (lf 129204227498147)))) (node (node (node (lf 2483134469) (lf 3288719399) (lf 68725718556701) (lf 3326251)) (node (lf 46730922074131) (lf 1107989974220161190) (lf 55531981545509) (lf 1409068)) (node (lf 4228128799) (lf 56630687899719) (lf 15906726117) (lf 4228128799)) (node (lf 55528357404677) (lf 50583239802948) (lf 68727732019293) (lf 55528357404677))) (node (node (lf 13490004101) (lf 35737416622125) (lf 9298167940976811344028) (lf 3260747)) (node (lf 47832447049751) (lf 35738356211759) (lf 61029808136231) (lf 138550545711156)) (node (lf 35736342749213) (lf 468418346611146760) (lf 1648378493627318318) (lf 35736342749213)) (node (lf 125906229436549) (lf 51682885648406) (lf 69827176415294) (lf 125906229436549))) (node (node (lf 1433745) (lf 3557187603) (lf 140202833862871) (lf 3342687)) (node (lf 144128933447761928) (lf 1144019320927797406) (lf 7047258185) (lf 2064508)) (node (lf 106113677910173) (lf 7315497029) (lf 1007667) (lf 106113677910173)) (node (lf 11879637129) (lf 123709622493385) (lf 3260675) (lf 11879637129))) (node (node (lf 11879456905) (lf 12617949362) (lf 1859683) (lf 1245208)) (node (lf 120407060603027) (lf 55530236715013) (lf 7449960491) (lf 125358553464916)) (node (lf 2886000675) (lf 1008921229187940496) (lf 17114783959) (lf 2886000675)) (node (lf 128654538793122) (lf 14698569883) (lf 3178773) (lf 128654538793122)))) (node (node (node (lf 11074084997) (lf 7449468967) (lf 123709890978005) (lf 3309873)) (node (lf 46731190542357) (lf 9076653868811560468630) (lf 486445941139456036) (lf 117659287601196)) (node (lf 6375596055) (lf 127008023060679) (lf 130307900350637) (lf 6375596055)) (node (lf 12148056227) (lf 119311307530437) (lf 68727664902236) (lf 12148056227))) (node (node (lf 13490135177) (lf 12953460911) (lf 53332690034775) (lf 3211601)) (node (lf 100615582834835) (lf 69823350956063) (lf 495452590436827174) (lf 109963377180726)) (node (lf 35736342732825) (lf 8560262142083443769480) (lf 16040943791) (lf 35736342732825)) (node (lf 56628540137507) (lf 122609976533143) (lf 17114833121) (lf 56628540137507))) (node (node (lf 2214731789) (lf 12148170915) (lf 1144037465621479582) (lf 3162479)) (node (lf 17593863929864) (lf 4362584096) (lf 15638257865) (lf 117660629778496)) (node (lf 106113677893785) (lf 13758931085) (lf 67076786634802) (lf 106113677893785)) (node (lf 127555161342116) (lf 1008925627905638600) (lf 3350935) (lf 127555161342116))) (node (node (lf 7674638256168252833928) (lf 1499191) (lf 7181492323) (lf 138548666662936)) (node (lf 51129505521685) (lf 11953940561512800755716) (lf 16846282987) (lf 125358687682646)) (node (lf 11208532131) (lf 6107619411) (lf 16577650871) (lf 11208532131)) (node (lf 59926672416805) (lf 53332555817045) (lf 3227927) (lf 59926672416805))))) (node (node (node (node (lf 141839281831940) (lf 130304812916909) (lf 53332555767885) (lf 3277089)) (node (lf 5570207763) (lf 30239925518358) (lf 15772475619) (lf 109961632350236)) (node (lf 121508719763613) (lf 117111478853765) (lf 59930565189677) (lf 138553766936676)) (node (lf 8338730055520019054755) (lf 14698586323) (lf 8523833435) (lf 8338730055520019054755))) (node (node (lf 1122313) (lf 11745452199) (lf 139103322218709) (lf 3178821)) (node (lf 46732801187861) (lf 103915996946589) (lf 1062977070778040484) (lf 1474612)) (node (lf 14966595743) (lf 44535120453701) (lf 16980484269) (lf 14966595743)) (node (lf 15369347237) (lf 120960574963908) (lf 1139548160517701820) (lf 15369347237))) (node (node (lf 95118293082253) (lf 12953460909) (lf 69825498701855) (lf 3195229)) (node (lf 100615985488019) (lf 106115691372719) (lf 9076843046387410583718) (lf 1572928)) (node (lf 35736342700049) (lf 1794253) (lf 16040960177) (lf 35736342700049)) (node (lf 15503515811) (lf 9076798002144061472918) (lf 1843393) (lf 15503515811))) (node (node (lf 5435957257) (lf 1482805) (lf 53332622835744) (lf 3342703)) (node (lf 972865490711134344) (lf 12953575601) (lf 15638241481) (lf 116561655005256)) (node (lf 123708011454617) (lf 53331750395921) (lf 2056403) (lf 123708011454617)) (node (lf 1342130966160048171) (lf 6241869851) (lf 3195149) (lf 1342130966160048171)))) (node (node (node (lf 1409359877) (lf 8707709976289488486540) (lf 53332555702301) (lf 3309863)) (node (lf 10403111059) (lf 135802505322663) (lf 59930430972003) (lf 126454307012636)) (node (lf 8117414157133615939724) (lf 954875284611965060) (lf 59930162339885) (lf 8117414157133615939724)) (node (lf 55528894275619) (lf 1744981) (lf 17114816747) (lf 55528894275619))) (node (node (lf 9731907717) (lf 16040583343) (lf 121510330736797) (lf 3162443)) (node (lf 47830433718291) (lf 1135012671898615964) (lf 1892455) (lf 117659824472116)) (node (lf 14966579351) (lf 360328107062231048) (lf 1957999) (lf 14966579351)) (node (lf 99517413499013) (lf 47834326425623) (lf 69826438225983) (lf 99517413499013))) (node (node (lf 253969) (lf 1466419) (lf 12913153249393756520478) (lf 3244383)) (node (lf 1253401) (lf 140200551833775) (lf 7047274597) (lf 1835104)) (node (lf 87045020344130017658339344) (lf 6241787981) (lf 1071986469257216176) (lf 87045020344130017658339344)) (node (lf 127005875298467) (lf 119311441764505) (lf 3195139) (lf 127005875298467))) (node (node (lf 2951695242168969035784) (lf 29140413874196) (lf 15101305041) (lf 85772107743256)) (node (lf 118757994471560) (lf 1613893) (lf 7315742763) (lf 138551887888456)) (node (lf 2617548835) (lf 15101206733) (lf 1728691) (lf 2617548835)) (node (lf 95669055742114) (lf 14832853203) (lf 3260687) (lf 95669055742114)))) (node (node (node (lf 2483200005) (lf 4228259887) (lf 68725718491165) (lf 3178801)) (node (lf 29139004465171) (lf 1107989974220161174) (lf 59930430971941) (lf 105564659515436)) (node (lf 6375612447) (lf 179226167279687) (lf 16980484331) (lf 6375612447)) (node (lf 55528894275589) (lf 50583239802900) (lf 68727664902236) (lf 55528894275589))) (node (node (lf 10268844169) (lf 35737416605713) (lf 9298167940976811278492) (lf 3293515)) (node (lf 10256632915856673923090) (lf 35738356211743) (lf 495453140528414790) (lf 139650057355316)) (node (lf 35736342749209) (lf 8560262142083443769540) (lf 1648386740300103726) (lf 35736342749209)) (node (lf 8412526040113556504708) (lf 47834259308566) (lf 69826371108926) (lf 8412526040113556504708))) (node (node (lf 1433759) (lf 3691405347) (lf 123710025162911) (lf 3178861)) (node (lf 17593863946260) (lf 1581121) (lf 15638257893) (lf 2080894)) (node (lf 106113677910169) (lf 7315628109) (lf 811091) (lf 106113677910169)) (node (lf 11879620745) (lf 123709622493337) (lf 3285391) (lf 11879620745))) (node (node (lf 14026940553) (lf 12148162724) (lf 6913040483) (lf 109961363914776)) (node (lf 120407194820755) (lf 55531042086981) (lf 4501501009324950700074) (lf 126458065109076)) (node (lf 3422871587) (lf 1728595) (lf 17114783927) (lf 3422871587)) (node (lf 1417261) (lf 16846119067) (lf 3227925) (lf 1417261)))) (node (node (node (lf 13221568645) (lf 7449600047) (lf 123709890977949) (lf 3244351)) (node (lf 29138736029701) (lf 106115557138605) (lf 468429893160960036) (lf 125355869110316)) (node (lf 6375858207) (lf 14362935495) (lf 16980484325) (lf 6375858207)) (node (lf 15369281699) (lf 121510599237829) (lf 8389492828) (lf 15369281699))) (node (node (lf 900803498022609028) (lf 1450159) (lf 69825498701915) (lf 3227987)) (node (lf 118207768879251) (lf 69823216672815) (lf 128108608413863) (lf 116560447045686)) (node (lf 53328528777241) (lf 8560262142083443753096) (lf 17114718439) (lf 53328528777241)) (node (lf 1324087980348203042) (lf 9076798002144061571270) (lf 2089185) (lf 1324087980348203042))) (node (node (lf 3288473613) (lf 12148170899) (lf 1843297) (lf 3211631)) (node (lf 88520954929289) (lf 35738289045536) (lf 1908967) (lf 125357211287616)) (node (lf 123705863938201) (lf 15906611405) (lf 2023651) (lf 123705863938201)) (node (lf 1044931881714614408) (lf 1008925627905540248) (lf 3178761) (lf 1044931881714614408))) (node (node (lf 1204243) (lf 34638307680279) (lf 6913024035) (lf 139648178307096)) (node (lf 144131132739452940) (lf 11953940565911115702276) (lf 16040943787) (lf 126458199326806)) (node (lf 11476967587) (lf 5839151123) (lf 8523849851) (lf 11476967587)) (node (lf 216197523944275980) (lf 68725987057755) (lf 3277079) (lf 216197523944275980))))) (node (node (node (node (lf 1335429) (lf 6936768500368374268044) (lf 68725987057749) (lf 3178789)) (node (lf 3422740499) (lf 105015642841255) (lf 15504007331) (lf 116558702215196)) (node (lf 846764701413228684) (lf 125907571875973) (lf 68726792478765) (lf 139653278580836)) (node (lf 1351717) (lf 14295916691) (lf 17114833147) (lf 1351717))) (node (node (lf 40133852274697) (lf 12819226795) (lf 123709890928797) (lf 3227973)) (node (lf 46732801122309) (lf 139100905971885) (lf 1044961022799544484) (lf 105565196386356)) (node (lf 12819095707) (lf 40136939708425) (lf 15906480301) (lf 12819095707)) (node (lf 12148056197) (lf 120960776315076) (lf 2089087) (lf 12148056197))) (node (node (lf 95118293049477) (lf 12953460881) (lf 69825364451415) (lf 3244381)) (node (lf 118209782145171) (lf 106115691372703) (lf 9076870068535266164902) (lf 1638472)) (node (lf 53328528744465) (lf 1925325) (lf 1958121) (lf 53328528744465)) (node (lf 12282355879) (lf 9076798001593970114710) (lf 139654889996480) (lf 12282355879))) (node (node (lf 3288604689) (lf 29140480991253) (lf 53332488618016) (lf 3252619)) (node (lf 118757994471574) (lf 12953575585) (lf 1908937) (lf 117661166649416)) (node (lf 8265006124671624773776) (lf 53331750363153) (lf 2056371) (lf 8265006124671624773776)) (node (lf 1342130966160039970) (lf 6376087635) (lf 3162383) (lf 1342130966160039970)))) (node (node (node (lf 2483101701) (lf 8707709976289488437388) (lf 68725987057693) (lf 3326247)) (node (lf 945853788618670227) (lf 135801968320663) (lf 59930162520133) (lf 138548935098396)) (node (lf 990895282853224588) (lf 1026932878649892996) (lf 68726792233005) (lf 990895282853224588)) (node (lf 29140078338053) (lf 51132995624981) (lf 17114816731) (lf 29140078338053))) (node (node (lf 10268778629) (lf 8781505959783715651750) (lf 139103053717661) (lf 3195211)) (node (lf 47830836387863) (lf 1135011022027194524) (lf 61029942616135) (lf 125356405981236)) (node (lf 14966841503) (lf 468414498119122952) (lf 69826438324327) (lf 14966841503)) (node (lf 125906229502117) (lf 52232641372183) (lf 69827176546398) (lf 125906229502117))) (node (node (lf 385055) (lf 3691421747) (lf 12913288357932669026334) (lf 3277151)) (node (lf 18143619768341) (lf 140200551833759) (lf 57731273498697) (lf 1867876)) (node (lf 87046200935750735069642768) (lf 7315529805) (lf 1007715) (lf 87046200935750735069642768)) (node (lf 1035927981531652258) (lf 123709622509721) (lf 3227907) (lf 1035927981531652258))) (node (node (lf 9731940489) (lf 3557064724) (lf 15101272273) (lf 98966247473176)) (node (lf 1270064574955216914) (lf 55530505183301) (lf 7449960547) (lf 139651399532616)) (node (lf 3422855203) (lf 15101206729) (lf 1126035161941164210) (lf 3422855203)) (node (lf 1053937981860438178) (lf 14832853147) (lf 3293455) (lf 1053937981860438178)))) (node (node (node (lf 4630683653) (lf 7449485359) (lf 105180088500219139439820828) (lf 3244337)) (node (lf 46732801122323) (lf 1107986125593821334) (lf 59930162274341) (lf 109962706092076)) (node (lf 4228112411) (lf 179227241021511) (lf 15906726061) (lf 4228112411)) (node (lf 10773348923200854310916) (lf 46734747664404) (lf 8389607532) (lf 10773348923200854310916))) (node (node (lf 110511187435657) (lf 1369121227842879504) (lf 9298167940976408625308) (lf 3342667)) (node (lf 10256777031044749778962) (lf 69823350956087) (lf 495453140528414758) (lf 1490998)) (node (lf 53328528793625) (lf 8560226109437932765320) (lf 16040943847) (lf 53328528793625)) (node (lf 1368103) (lf 51682885550102) (lf 9408965512754617893054) (lf 1368103))) (node (node (lf 11678236816) (lf 3691405331) (lf 140202699612375) (lf 3244397)) (node (lf 13745371906056) (lf 35738356162593) (lf 128108608659657) (lf 109964048269376)) (node (lf 123705863954585) (lf 14832738501) (lf 811059) (lf 123705863954585)) (node (lf 15637717129) (lf 119311307448473) (lf 3293443) (lf 15637717129))) (node (node (lf 11879587985) (lf 103366241173668) (lf 7181475939) (lf 116558433779736)) (node (lf 119857371906203) (lf 55531042021381) (lf 16040960235) (lf 138552693194836)) (node (lf 3422904355) (lf 5839167571) (lf 16577781975) (lf 3422904355)) (node (lf 26941055131685) (lf 9224371956933029675162) (lf 3326229) (lf 26941055131685)))) (node (node (node (lf 11074117765) (lf 11879702699) (lf 139103053766869) (lf 3277119)) (node (lf 46730922074117) (lf 106115557138589) (lf 486445941139210276) (lf 138550008840236)) (node (lf 10805829787) (lf 15436677319) (lf 15906676941) (lf 10805829787)) (node (lf 99517413499043) (lf 990910679573217476) (lf 16980599021) (lf 99517413499043))) (node (node (lf 9887797112474236461060) (lf 12953460909) (lf 53332690034719) (lf 3277139)) (node (lf 100615985504407) (lf 69823216672799) (lf 9076870068535266394310) (lf 117659958689846)) (node (lf 35736342732817) (lf 745549) (lf 16040911023) (lf 35736342732817)) (node (lf 1324114368627269666) (lf 8191327264458147414166) (lf 2089153) (lf 1324114368627269666))) (node (node (lf 5435957261) (lf 12282388643) (lf 53332690051105) (lf 3244399)) (node (lf 119307817394327) (lf 35738289045536) (lf 15638257865) (lf 126456722931776)) (node (lf 106113677893777) (lf 14832738445) (lf 2023635) (lf 106113677893777)) (node (lf 127554490237064) (lf 6376104027) (lf 3211529) (lf 127554490237064))) (node (node (lf 1543675923) (lf 30239992635415) (lf 15504023779) (lf 98966515908636)) (node (lf 414348759850500108) (lf 117111747322053) (lf 9224444023324234498218) (lf 138552827412566)) (node (lf 12013838499) (lf 6107586579) (lf 8389615723) (lf 12013838499)) (node (lf 486415151055323172) (lf 53332555816989) (lf 3326231) (lf 486415151055323172))))))
set_option maxRecDepth 524288 in
private def p2480437 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e221ccc57d0b35041e362823f07321b1408382a1071a16441758131109e057c0a980570eca02ac33980a101a9041e15083f9109a057c0228437030e041c107820707de13e2235c0a1100910ce29084aa873310cc41083990b8a1a520c1c1830add107601a80e287330fe4235872508661074412866d0d0a028440283950732061c2a882ed05e21654437868a883b0fe420e885f0ce9107607c83f90ce6107405088050732061c17886cf0902201a235c6b70d8a10cc11f83f9078a0a841278591071a213c17582b108d6219a438c44b088e1d32219c43310421a4a219c6c5047e0fe435b88590d9e10cc33980a107320bb44028187072a15442ca886f8a02138c25544338d8a0fe435b885908661b3a301c60300a110ce2c8838d109e093c21982a1034a0bac1588281036e138c0ed414d80a20534301c5e70cd2180a436c1870e4d21ae29081a509551c9639286c490d3030422a83be878b209434043bf877e157c1e248678506219605580e690bf028427e47c38f8601422f6c6610bd91c9642f84e707f219cc35b80a10e4a0e541cc81870aa20bb42ca8501092e12ac367485f8076217a431c6cd0daa218622086ca90bf0fe412484e703c6061c21b485d856220bc36a485b8346078a20ec41d0d012166127859d1076125c1344857817a0f0242ac3f91069214e14a8293017e1e3a428c1c70525213e0ad816508650fb61f683eb0779213616382c500ad1d86123876090970b3416780569093030c075484786ee0c4c1da4845806a01ea421c4e31083144c41fc481094920861fc883f09c610dc41d818705da2084255483f87f220f62ce850b0d9d20ee2cc88398aa20e4a41bc377076910de3ce8268886710dc1a284328f8300cc3e048358afa16621c4c47f071113f63ce826a83df13f40f7483380720782418c37b08760ec2417c57d0b6520b60228159021d20ae33485c90009189e3338626905300ec0f0482781560ed22f0c6670bc10e262b8853d097d0d7e1e183c50712116a025c35f009520960528803900609aa411c40f0b3118de31b8342904314042ce481f849e2076050826a9037093c1424819885e0e823b3c38307960e82115c297052a08ac3b348178522074413a481585620a6a409c25904e9204613a856d0745203e05080da901b0bc41cb480b88f611f43914807900e15441ca480985e21fb2403c3990b2a0bb428084a8900b09b4401c5590729200605882828fff0c4c25c42cb883e0b2c2b28309074917a62f480508ffb0bb419747fb818603a23fcc36900a218e433485e68fef050c170471d854e1c7213bc1af04ed1fd626a84a48c6318c41a147f382760b6a3f8c56704e51fbe1bb83928fdb11d424c47eb81860f0a3f4c0a1029203523f3c2f10eb51f9615882928fc7069425247e181aa02ac14a45878b0e1b523efc0c7052d1f7605083968fb7030c14a40dd81ba07623ecc1c3052518ce32485d58686175431947d78092083a0c0c225030207ca3eac307094d1f4e3dc81ab0f9d1f4612c82968f9f077c25284a706b20074186473782ae1cda3e6c0c3052d1f2e24d87c98a9e165a3e3c0a104dd13e61ae84f906911f1602882c30f8717b4330861e8f8306ac0ef47bf824a1ef603b80568be7001405485c90cd217ca3ddc47f0606135c25347b983560c2c25347b782620b6a3dac23d00ad1ece28987b18902128a316c031060a0ce22e5c5cb0c5a0d0a3d7c47509351eb633585cc8f570c8426f831c8f5315f42cb47a789d613bc24c412982520fc422d47a586ee0eca195c32f00ca0caa3d1c26b0ab20e5a3d0c5530b651e7e29785ae8f3b154c2cc479b8606128a3ccc62f06851e5e154879584b209ca2ffc25f0851176e2178383074113b62ff83430bb618da101c4410b65079e0fe820309da079a3c9c56907410b2e2c4858b06910b2616482cb00ad1e460f0817b03c51e3e0e38056801b0034137478d847a07823c5c243034a078a3c4c3d902ba03aa3c3c19d03bd067e0cf82768f0b14a425247838a3a12923c0c06305c11dfe0d0877d8486078a3bdc1cb03bd1de618d857707851dde2be850b0b2d1dd62ae84a48ee70c0c25341c1838207723b8c1c304be0a5a3b7c475099a12723b2c1c70eca0b143b6c56105311dae0e1825f05211da611187678246015a3b2c2c505211d8e11d81c703c11d8611d8056836b078c0f0817b03691d7e1c283a08ebb15a41d1475b86ee0e5a3acc73d04e9184633586108eaf0dbc19d4755870e023a3a9c4e30dd11d461eb80e88e9f13940d481de8e9b01441a185e90cd618ba3a5c71904e91d2617683a2873715a41cd84a68e8f0adc16c474587060f0a3a1c25d04e51d06204814308c51cfe23f84d909811cf612e873b84b60022214c26100111076214841d06911ce628085968e6f058c02b45f180a2176c2f84735881e118a399c18704d11cc60c081ce8e5f083c106817d03e51cb60a482da8e5706a413a472982860b6a2e8c00500a2173433585e88b9f00142e885ce8e4f093c134442b849e09aa20fc41f08560d22392c24f04d91c8e00283430b9e199c31845d9800a176c2ec472180ce1c7e02882370bce19a430a471d834209c238dc58d0b1e0d2238cc19b0e2f069c004471589ba072c0f047138aae0a02388c0b308860ad4387c3b30ab20a0a386c3ff0876118a1cfc303073d) (ReplayFast.packedGroup 6 0x61c36889190462205404a80990b9e173448e82db026604fc2f48213098e137440386b6923b1b4448e85710af2239436a491d842a0ac433986c709a608c40c3891d0d6e0adc15a86d50bae01ac0318333092e191448fc5b90da524760e582990526076405d825f123700bc004481584d60934127865b0d6e072c2bc891b0ce604ec06a82db0156205248dc24f0d6e15e40e5824d122e0ac414b81d905b602fc01a8133027e015c10885d692332464369891b05b209ac1588916923706440ca818d012a173c170864501f6140c477819692331fdc3668195031a0b8409f82d90562245c13580950b9e0efe2e583be922f093412786b7122b072c2bc82928927029417887a2891f0dd41c186c9014a2032246c55708f2123c24686c709a609ac13480950132028c24985cd0bbe0ccc014813f0f01123623a86d109be155c24686cd02860b841358269046202640c38673122300ec0f1448d891a1704369448f891a2454369448d8a9e165c246848f1221245623c85571226050c13582e1012a028c03585cf05b609a430b82151211244e2e086cc9223155c134849100c9243e04a826a921b09a42ab849c921706342e74909832208da291c5b90da910c621885230b49081e10782070a2e07ca242c537090a1eb2483c537090a13023ebc2430fad239615b86b68fc711fc29087e2871313541c4406591ca165a030c06500c2119219bc039066d24160c488de920705b413449018afe141c2cb48ff82920b8247ec52f0e9923ee18983b691f3101c23148f78162036247ac34b0e9923ce152827891e30ff4477c5810b311c6e2cc859706aa0ff431846418c821c6a476c2b102620baa475c2d905c222d4159814b0e9923a60a582e091cf04c4071443b888610ec3a648e58a9e1262471c3f9074123861378269013a196a46fc5e90bae173432d809104d51c96392826891bb140c31848db8572236615d874c91af04f439a48d580fe02d2469c5fb016916ee055813101d50efe2dd86d486bf0efc1e1835f0ada04bc33645e38bce178c01f48cb8b06232a468c3770761233e3d08280919b0bcc32d48cb8b0a1d32464c5550969231e2c285ae918b11d436748c3860a0e8a400c0b1100215641d948c1862612d245fc19104dd22f609e80d4917711fc26248b98ada0e823c1c4e30f0522de1eb83a2916b0ad4459c13905b522c609880ec915f065413647b584961ed2456c24f056e0a0a455c62b0c6122a61b7833c8c8319041ab87c2914f154c2d848a586f60df439148a38af6030c3a248a186c2153244fc6310892175a12ac25504ae173244ec3030eba129a14fc29f0d01226e15b85b2913311042d74897893215541c9489588021662277c4ef0ab5224e2098834872f101c2cc437986f20e5a448c1110236118a447c2170c5d22362aa84b8911718c423c85ce9113008c13c46598a220d0c32c46338c66105a443c25d001122160a285d6910704d416d4881887216ca43fc523069121f615f82bd0bd104de09b887b82320352371c5c30b721b8a43cc441017117162e280b890ef044c08a85b2835b06b413c487581560352180c30109ae128a28cc5890a321692439c4450171172e15c82bb0bad0da61b485cb0c7121be10186be90cb0bc424e485f87f6101431b484f86ce0d8c427485d8bae18ac18b485988ea12e2427c43d088a1d321cac379072920b602886630a65067e12d819e8f8715941d04799836e2194142466b8afa20bc16d82d90b3204541ef844d00ce17c432946698c0e02ac0724667848208e402b423f847e0baa330c3bf078215dc18f465b84a2094c2e7465186ba0d641d2407b805a01ea2f5c43d088218dc2ea85eb0bb211e42ad46458b3a165c20184150afe18c2320c5650745188e2b683a48c0f093c14144c7849e0a02261c4c30aba131a0cbc82b0b9e181c3188509032d188631186208c27188c309460f8c46183a2fbc6230bed0e063288380868719441a140518ca20142002c6510009174e33085d28bdf199c2f7460b8cce182a2fdc6670bf517d633385f48c57199c315463f8cd61e622e6c66b0b9918f633586448bcb19ac2f245e78cd2179a31ac6690cb50e0632083808bdf18f41c045eb8c7e0e021a1c635068501462f780508bcf179c02845d78bd60142002c5d70009174e2e980048c5b0f5c31647af899a1eba3c5c4e30f151d3e01d874e8e63089439841ef845207ba106c20d0f85208636884d10d8d201e0e581da8f87166c34047ad8aee0c6c25f476986ee02c41d945ed8bda01422e2c0050f5a17e2106c20d0d8a0a8408385c505d50b063e182c08b8b0a842e2884c841b1adc127820d103a19ca2e6c5cd00091716022810e86e700b40ec420d8d8a0a84083820d05d620b4426420d8d8a0a8410682ea8593101c2ca420d8d8a041c3b482c9041a0b4e2e286cc841b0a84158845d080e1adc36a824f0afa0e64280828310ba16c405588630a5a083402480e707a20dcc42c854d09c61b3a106c10d041a049c11382d28ed30a84416407780ee1da23c4c48303091c962ab849a8d2b031c14a45c9800a065c2e486690c0d166e209859a8c5f0d0c299862f0cd6197230cc3d906de11c2302c6190cc218121e2c02f01d5041e4108693020e0f12336c57b01920a521e2c3f90789166e05284fc8017002c2e744f981860efa1f7c03b0186)) (q (ReplayFast.packedGroup 6 0xc2429584aa92ff085446f497d836e25ee158829092f3052406c49778ca611424b9c38312e525d60c6819680e7136423f86010f8201ca4b9c3cb073d25c6183800892df0c0c1d3496d88c60d3423249258dee2494347496b86260ec22e8c16d0ba1105620a859c92d311043d2494f929e09ba4b3c387001111e6220874082f311e40bc496581560eda3c1c1a90f051f6e2bd87da92c70adc394496180d61d32474c5cb046a23a24afc14b0be1257620382f11075256e0d08278875b0eb425c48ed8882080c476846292b3061c3d7495780fe0a124aac2350e99254e12782b70501254631f823310df08d42f44107820e1b62360c86f0d81253e051865a929b0c2c311494b88720ac441749498b6608742d7494780a2198a42bc38b10ad2516284840b0b39180e0958293030a089c16845138a3e144c1a445278c06053a28bc5270a2e0d2249ec75d0945225618183d70eb91f8e20388348fa713543f147c18f821f4a3ebc5270fad0dce2c08894848309041b948098ac224f2267c4cf101100ce2728032859b15d416647eb8af61faa3fac47f0fe90c0623f83008c8315ec32049358af624d2242c4db090922a61ec88a89287069c13a40cb8242032a4a0c0b1117924fe17981950939232623a84cf093522ee46483b4848f072c2bc88ba8073091c01c480d814220321b9c1a306e51f0627287c08f630c0c27287b09177136445d493d8ada0a241e3423b8ec6071c11d893d0036076a49ec053007a1d8a336c84d0cda015a039c073007a077a49dc56d077900b6123802d03c524e624381c5098121662678858926f0c3c1d2488191020f1a49ac38b018e0f1a432c4cf08ea2192499c3670296119a498c36708c91ffe26784750ffd24be246871a925b069c409492b85de0bcc39149298882080c2a883b082570a5c0958292924f15f42d74719870e1c642b68274924b10b4210834892470e8c1d08357061d248612e8274923b103c2ce42cd838e0b34149491983b6006c0f04917848200b442d47d984be1f62477c5690749223644683b491bb072c14b48a38312173a445c4750afa1d342eb85030a5e13d430584bb02e606f2443c2b90a6216c2019c03310fb06ac0f148758812118a412c5010f51201e139819b034e221a3efc2a90f331d0c139825b0012069c13c476d90fa17a43a2c4450b6519a6130884d00ae031414a40398072078a039c1db00e6077a322c57d1045190613087de8c0306ac2dbc19d00110a463b6829089270c4c22084b50a9e16ba246c57f0a06165a1ffc3ff087a118a209c47711150a66123823b109a015c05f8298880702ec3a843e5818615ec1e68744800b025436980050537170c3624137881e026427e4095853606340ca813704d602542e786450a12140c31883bf880623ba09bc5530f3a196c09b429b84de09a404a80a30aa609443ce85cf026f165c201841511b904960c8850b01df09a42a9859680bb20ac31282f8800b017436480ef0da2034c36684cd014a0014191848d04de09ac0c3818d032a094c32d88a30b9a177c41284130da60494339813b01b60b84031802a824b00ec24983be81df017436480a501de19cc09d826b049a093c16d86b70562072c2bc8875053503be002803b09be017436480a501a61b341ec83e504d5034e204882480bb00140778187031a065402e86d109be034c33983d700761dec35b824f04d602542e781370d9a050c3bd86b7116a0b6c17082b1056e0acc11886d50bae07742b8805903921e6402b81250a7a19042db413781de061c02e86d1000a137c069867300761dec35b81910d260f5c40387b70cd1034e04c826b01de0174368813b05b60b8411882b10132001426f8187049a093c35b81cb0af20a6c0ee80ab004a034a02ec0ef03221a4c0ca818d030e0014191848d099a04dc36688a3100e19cc04c813b04d60b84129865b102a173430085df00ba00ac46f811901a5228e48c82d8900f00ec1e988070d6e228c0ec82390cce1cdc24748a3838e1cdc0764493827e124a403c2b70b7a1b5209bc0ef032a06340c3800502860b6c17081370ce600ec0a1849385c208c427381e2826f08540a18099026e036c03188de891f02fc075412181da048407443e5849e245c35b81cb03c201dc07640ef800a0c8c246826904de0934127825104a6026405186b7105619cc31280ef0996133436881cb007615e414b81e1017e1ed2077c38d093a126c1a982f8800b0f9400286c709a61234134826f093a126c1288253014a026405182ed05de173c36486730aa603bc366814305b610941fc840f07fe0e9c3698631079a13ac36588990a45109610a846708c601ac08e85d687cb001436384d3091a1fdc366826904de1274052809905da1b2433980ef87aa0e9c1fc84250f3a1b4a002c6c709a612340c68195100e12b418f84930d9200143fb86cd05c20b64099813b027e19cc1ea80ef0d6e228c3658313096a12e410e81bd0c16175a077c24f01de09ac04a85ce81df0b8416c8133027e0acc2eb400589261b240ca818d09a61234077809501320014339861b07ca01ac031833306620bb418986cb091e0f341d143e5891a134c40a890881df20540ca826b04a6196c300861712120176026813f00ba03f408083e501dd246616d8133027e20542eb85cf0cb6243a40ac217042612da403c195031a) (ReplayFast.packedGroup 6 0x93447d475592ca1d521afc0c306bd1c36292870c91fb04641d946f5938e1bd2451c9c90de921d63948680806315ec061835f00e203a4018831e866b0c0c270833490c719143444031806217fa038c57b018603a4073807104551c3621782ab0f86169202ec35300b9124e0a1844105c222cc16d846512da1c34249484f8afa110441a840b07fa221c49388b30a5e1d340a582e10fcb01ac23246df905e0b6c0a1868e8dbb18fc32e8534825304a436a46678332199c0ec42d18d5a1aa44e086aa8247048c4c482d08d0726c4379412982521b32146c2db05b2019c119852684471ed4019412b8b9a18240de41298252096409580bb0e9504ae146812b0dbe04a43f286db08821b741eb86d9007611040718131044621d434142238076139c11146dd8db6096436b831304ea06a436e83b110b215440db897b0b651f9609582590af60f341e882950db20c7c36b82b1109e1a0c20487e507260bc439586dc851b04a414680bb10c309643a5428d8252228c430886305191e5e41a86fe851b00ec1eb8796844709644e680e302a226b43c7828d04451e5e3cb86810e821b223cbc797139a038c3698151105e0ac43c748a382561b44094886104b209d40d489d305620a4436586c70d9e06dc3ff486184b204ac2bd83cd07a20a5418f884f10c210e449a874a90c30ac436486d10d021b1c20489b6909f09644e24755876215442aa85b312fa12e2094c1290d8913b60178860825304a42e3440d84f6033405ac84f0da21a9436988b30f5220d449380b506aa0ff429784ec825304a4095840d0156030c3aa88fa8017253c0c381d9036e070c25b800908fa002a051c8fd0d621bac37e868d0286234417083b311660b6c0a085590572172c028826b04d2186c05188a3046d23f646c83b3076e15441bd88e90b6616bc4438143057614bc170846512da258246cc6e70d12050c0a088b305b60ae446c48fb90c6213e368879f8d8e23ec365440d825210343aac3d70d91124e15c806b11961e7c3a6440d825204ac2498755088210f44e586fd0d5a1b9c34484d10286234416d82b1057216b414881b7096e155c23d826b109e028c233840d10151d56249843902560c7c431857b078e15b44e2449382561b44094812b0eaa272c34087291166050c1ff82b908ca25b436386cb10420d9c47e849291b325b434488cb0be20ffc2d7852f0c6d14c6354867f0d5a0c4c2688143092614bc2988929106205044b688d88eab04ac09489cb07b610bc4e689d104c21d5407889d493a71b1c4e986ca93a327344e880e302a227563c786c70d960ac44e9c31312512746012802f00121dc42af83a505da1b1c3658821139f0c4c19749cd806a056407149cb879a1b224e3c7e30e11263e3f186fe91cf139c0f0486181c60a1e0a8898e825304a414383d1015621843d286ca850f04a401d83d1050e239c4d7c38d0bf611044d780d30d0126be43a867e9103239c2314287825200ec0718287025200ec0ac81510f1e0a342738222850f04a41e8838d110226bc01d80e3007605640a8878f09ce0a1a3c7c78f05210a1e143822385a2088c0f0488187a200ec1c68881135f17ec220891b8e821a02440c9af01c51f961ba8551110104a609589c7071a0f6c061857b063e04a42b6826104be0f1c21c891b08121a02094c38d07b6030c2bd8295052e070c158812b063e04a43f247b78f6e038a4e4c6b101a61a324e3c38d07b6030c18f89c504c2097c004802f01c604c40ac815100ae071c4c982909237118c098891a938b030c2bd8297135e04a40e1891b9236038a4e1c1b70971270618988aa937f117c16d49bd80d205324ddc8d30b9526e631f85f9016926de499846308c216cc2da813906c614c4465498d8a3a1692474c68d06261a122fdc6ad0d12034c378424d916602d42fe85fb11d209323e8c23505c1093645985b505b614c40a585ec825715e41268259039604ac3e8494392860022498c6ff12d21bda487c6d30d2623563bb86ce849b093436247e580120b6c01788e6849b1a9446a824d063a263226fc0050d9d132622081cb0af2080c2d782b10a5a0a4c2b584c8849b072c2bc803b09be1dec0f08187046209a416c824d0fc923560e585790186265c14b82b105b208c426e89188283050449848d184a6243a459c2bb116502d646a80b5010e09aa455c44111a10d2e220820312521fbc23085830b0a0c5c1a588aa929f253c13449b58a4a16924d9c13908c526360e5857909ba13142b58297025704ac070898c93631bec23c868a935f037c4d6c159045504a61c580c7011e04a449a49ab84ea069c49149a983960964243819b0c05073624381cc934f00ec07449a5865e0cac01447c18ad6072c3e085fe934701d42a649878396261c2ff829693430c2c1d1499f83960a624cec383079a03b44cdc02f0076248a4ccc02f01d906c618581b10951265e0e58290932b05840aa805693270ac416d4785834a1e122edc3cd0bb5264607380ed018200d402b498f82b2015a4c6c7b50e29262e21783a6839b0734262484b9096214a3c3c1c30f0d26260298166806f00dc0ac80ec930f00bc0e58291052e246403b80e28f8313643e0488f805e03a23d5c4eb111d132626487ab098124660e589190bfd261626c847f0f7217fc2b7441f871a107c4924983894e0c2618483489303))) (q (q (ReplayFast.packedGroup 6 0x13c00586b70372127a16fc275035226aa051c0ed01ce00bc05180bd0e75093600586b712c61a0402783d7023e06e6217824d055209e40dc8272823f047c35241b9834e159c3118431061d047e066804f071a10a415b824f04d6254c45687290e4e01fc08f404f8016013c0dc86bd0db20d7c37b41b9809e02da0dac2b705b502de3f186d2809f1b243628429009e1e64154849e809f1a9421480cd009e101415b82db0272052c22f889b12a616d410d88ca809f02dc127826b014e013a05bc2b7088202dc4674141888a26ca05bc2b708820d940da8711115616d40a5831304360502027c2b712a622b41a58891016e013c2fe81b90bda052c16f84c980d6119a0dac2b7088206d445585b50f4212cc140449f856e21d21bcc09706f1013e2ec85d30b9a17f405b804f009a22443b6858310bd124e0d2877488670e2c05e80e900761982214c00b0d6d10362b58274872b196c0c4826886cb110415b889b0aa615442c1858505021c441d885b508ca086c25983618a6618bc33283650be10936154842f04990d7e2be82b7106a26fc44d434b812e0e5219cc213042e229c1404307846a0b7a168c56112750a3e09c895e849b263428c85650b160c241d2423980420c3a113c463137a1182111c0670fc906d64558203062e160c2c2834b0c52101431f4141913616d42c1882c8253156c2d584b68247248c01183a2823f00540b685f282072194383400b80161b5203bc259014601da05ac19b04e9028e01d802f04ea066c0d4807992ce248a005c079006a002c12c81290146157c43080bb011e039c139811f0206059a051c079006a002c12c8129014602ec11580e68147218400540798252002c12c807792fa1d2a018c8b105b5002e36686c50252002c03c803100ee1b2a018c579049a02ac09186ca8017002c0948031016a050422080a300761032051c14108821b7c15c82bb01d202ac05f80a3064603b4098816708ca25b402c87f88283218c37f40b5801600c409482230abe02d41d083f9028200ec20684410f2d05062af832112fa03a409080ab051e23ec0a088c30012199c48740b5801600c413d80cd036a1104113803b0169089e0058031036a08e405582270de908e609480e88447002c0188129049a02ac111803b11f5088e12680bf017602ac076815900ae071c47d8223121e199c11c81d903460022126c0e901ce273401785ff0455089e4278930836b263c378400b80161b12018c1290061048e22083b30aa21322069c4d90c021dea03bc441025201e40e584c90aa20ecc055807701cd002e094800b00f2072c2bc86cb088213242a883b301561dc414b888f085101e60e58579018619043b8888f001100de37986af01a61a2a005c12300f200dc2bd8321025209340058441044e19fc2988143007606d2113c4410642089c346814308ca22cc17082db00d60ae42e585e7129e18544844227888213343aa831309261a1401d89a7017602fc27387b50c5a089a005c24d024601e401b857b0abe04a435686fd0d12050c1708231001600ec074828f11cd002e3448143099a0b6c15882e108ea122c46c88d10b5a12dc0db82910176002c0178922801708c400588e30849093603c80370af617ec451824d006e15ec03c82d1007617ec2208129135e16ec3d2412380f200dc2bd832102520c1c091803b1252050618184e50671048e2bd81230a621ab2091c57b04f6033409186fd0dd61a3422081410286028c46888b313760b6a091c1230882124c34288e909a21d52183c079006e15ec19081290bf6228c34182d10076139419c8787060e002405d80eb026226bc126c4930d0d01e601b855f0252206403c824d007604a43588122849b1b44266812308821d5418986c6824715ec3654079806e15ec190812900f200ec4be835f0246093435741238252157c40c857b02461b2a1afc703049b139419c878712e1048e220855d04f6033436486cf0f4a139412687850d2501e609480370abe206401b86d10af61b2c36489c10d8d00de0948433007600dc091832100f21ab433f8441028606d6232836109ce0cea03cc079006e048c0da80050d1906d60da86ca844f1e4400441b589261a02091c037018604a4219803b01d601dc0db80790ea20d7c18888a308ea133425c407782460a4201bc433007601e4245812912fa00c43df842f13161c3401b812101da0e843e18793060a0bfc02b856d070a00240e388530692180c03b8227045a061c0da84ff099614044c582ed093d1efe01d86cb0d63110436487a5015603a2219c129063e0d7c36584410da21b1c41087d680f304a421986b10f7e0c8403c89298e061a2c24986fa80f300ec272878706760ce418380090bfe02ec075807904551efe01d81290f7e1a2c3a886af01a61bca3a8c0c30ea11efe01d80c301d6048c01d80c301d60a54148856d0bfe071c1e087bf00651ac6094831f06be1b2c49486ce8a63110429886b092530b44494856d04c2097c4d080089253110405180ab052a0ac4494872911d10b4645182d10d02262606986c8886704a421986cf044700ec4be84e50f0e0024090822292fb02ec074443382520c7c1af84330df61c0c374897b8882259626887d786261d52219c12912ca1c3415581a509c61e2c3eb8433005e0c324b2c129063e0d7c13d80cd0d4a1b4436584410d26) (ReplayFast.packedGroup 6 0xcb42fd409f857624041af86068127026c369883508221004449868105720aec349809305ee05143a6848d0c05024e04d86d311261a0415288e504b220d420884010afa0ac4049809f07220e3c13b86cf091a104c31b855b0bb205bc48a876f0da10cb62e987c685ef0b8406d80630e39026e2e0809a8463172c2fd87d082670d6c1964071837a12da027c6150da6013c099851908ba15f44498070809f1b4c099851908ba15f444982d905b608d4119804e8267001433982b1056e1b4c09986b70d2614843c5823105eb00bc2ff423189c606943c58775006a214a099c2b70d6e1cec35282b9057604ca0a7c0fb014e04fe0c7826e826720d4200841106be19943d4890105c21bf43a686310c26016c07d8001031e079a07dc3950b9d001600286c88183139c3a5400587de1464002813301f60302099c0050a32224c060c5c10e09001630a800507de133c28c80c108ba03ec16d868f0ba21acc360828d080a1a7a07dc45d0afa20bc2d8860505b1030606084cb099a134c16d88930e121bb41ec803b08f222a418d82ed0dfe1fbc07d875a8183030416c82db027e04cc19c871e8183224c18385d105b20b6c3598233026617b402885e90c9e198c0a780c10b61053e2a788cb05ea143424c40c188ba16cc21c80c10a660d0423b87a7089a0bdc1bb82550ab50306118814f0dda14c41ec84e70076030421987910e2d00161f780050a3217041a586c2899f14642e08618800b1854002414f899e07ec4324005800a1c141f7834a800b00141f7851908ba053c3694605842e04520a7c57d0eee01c62d882d905b6085c0338877046e18140a740058d0600144498704800b00143a8827b0b4e0b5412c807111261c2436c86af0176250a3a8c8930d651a0e1f78619869619ea1f7c3ef0c2b170428c43ef8a320fbc1fc88350da514662d382d50016026c33b43ef8d9e146434186730d92239436982bb056e1a94002868102ba186421c80050d0215f42cb85090b5e20d4200861507de1b2a28cc6830ce61b24191851911c91d2e01d877e8a330adc158825900e2245428c46838d9e2394364874b05720aec15886730d8e1b4c35284d305e215f441a837906e6165c20885030e9a1d4402c832b0d960c4406186830f1d1d461bb82f10fce029c209855b04ce12723a5c8e50d921cee12c82b7056201c439bc9150da11cae12c87da8e431104400471d85760ae438f470d8f5220d41aa83df0f551c0e48288e08dfb143c28386368deb179c31c836a8b77147c25145a984720e9a25ec37b0765127e01d84e70ef90d6611c830f06b2082a218c4e511390d96011800881e306cc13a407184b2026c33986f506ca1a3c038815d0b521bfc376831309a203c40718025065e0bc4395870486cb19cc12c872b013612f437a84ad00e216ec1b2842989a21334374436581361174443849f085210c41b28313022a16b446284b488531a242148364897b12b42be80710dfe16ec37684d1062612f237ac8930da51bae28484988dbf1bfc061867a8db315e446e46c1822221dc2a98282822b0b6c16c8067022913662bc84d88d6315d442546af8af226a2346c5791309136626c89868d1715e44cf40c584c20312342c3d7118510760b0841c8d070f3c43441cd8af20732335c29d12b508e61ad82388ccb025c330c25304d518a606480568c4b095414145d1915a0b6c21585d10e4d16a61ec85a88c2b16b427589b90f490d2e2be85b1013611741a582d9042e19aa1a5c835080210442be882f0b620b6416d844b042e0d2c390460785c2051446d45a9807616a2301c6cf035223ca2fec57b0f99045608a85268bf704d444245d38032196a2e8c111006103c605580c3108e1bfa062c0c501e2023a2ddc3d9007611e407480c3064116a60ae80ec8183139c01d83d903be078c11087b50e6e03040754565806a03b225ec54f097a1d5228cc09b00e21bac190851880e309641e78070860f04fc1834531895a0c84376851987b200ec23c44bd8b5212d224fc6e90d0a1ddc202869688f3139c3ab44318df60bc43b78777030e23cc34d44298d161a2417884cf0626111c22585090656222a202c1a111e50d961bb896a854f0a9c3494271900e09c204dc09b0d990d7e119834a865b0084186409b8b4e0b541c680b70d9a0d7c19682fb05521a0404d81490e520ac4472825908f21b2c2bd87e0865b0d941af879511c90c66196833309a20c621f5c2590e390d9639682fa86bf1a94008c0110d890d5e10c84b6869724044aa432980c20362126c65b0bde156a008c6cd049a0044364402b80c6003c46f4011880a0bec0a4880f0e5a20743f482b70056004217dc00b0ce50936364800b1006028433940118ab2094412987dd0022173441585f90c4a0bec194832708ca22ac439402b8ab20944129880d0fba0bdc2e685df0bf200ac026887900c109062c2843d0b65059e45a895111d5047e45a890112aa23aa018c0150c0e01fc018400b80161b52018c2d905b600c426340a389d61d32027c8770a4d00c610980670ba1002e36686c5009e002c018811f0146059c1af86d282cf1b0c2be88e50d81028e1e6838307460e8405183570f32041421a83eb08661d2c2b0825b05a20f0415680090182230c0b3831f048212f448b41b98e960e1c16f4031849a002c35b82b7037200ec01841b9823e)) (q (ReplayFast.packedGroup 6 0x1d3c3e7456f8a161eba19dc36f06751466049849104a6156c042826a87eb15e41fa44bb8cbe14ca242c35509d61962238c21100ad11be4208982873f0e1420d839e84630c0c4b987b30462106c1a4436d8aee0e0c1b642f985f2189c31842cb8536161c165846d809e1b22234c2470396190418e43f583961cfa165c589059509fe2ab827f08250fce1f983f50add11760d4892086370f2c3c98577063612141f685b688b7135c23f879a86db0c6c375435b86da13e2089c1130d810d161a2835a80a7139c029445589c621aa005c5c30015114e22e85c687b711741ed443588ba10d21eec45d07b9109e22e845a884711c4366416382c61b320abc1570d99106e20d86cc82cb059436643c987921b321e7c3cf0d990f661ec86cc87ab11b436643d388de1b321b7c36f0d990ebe23486cc86e31154366436d88a61b3217dc36d0d9908c621186cc82d3109c366415d82ba1b3209ec3d50d9901561e986cc801716e42e0800a80a70924414402b82920b84396802b0b3a1664233842506e216041a782f70cb100ae0a480d5013a1864170872d042a102c1fe832d0baa0d0c391880b05ee2384327861b0cc605b411b8535009a018c11184bb01b20ebc2284011891a1462005c00b0d89003e30c86d1013204f413580db04de10ac2a98251001e00442e28441040601844a482c0802302843a2400b8d9a0bec00580110d22026406a401185f6002c015868080171e5436986d50d9a0bec0a4800b11661cb417082150e0608c2005c011085e002c34982ab136a16242c5859f0692090c02482ab085e1cbc029805502d2043a381c14905c208d406a809d0e051e562c885c68d5f1abc32c40dd932a071c06e87648ef71dec26a429d853a1e52018c24f0e4e09ac01882828f2f139c48841818302082a05ac25b01690e6e270839a8acb13943ea416182c215923c3c3cd03711e1612c8765083a2654426881701c51b6612c86d88f03087429a470d87060e8a28ec48300110e6e181889d07360e92218c51d0e2d03c612c80f0858b1374261429987961c3203ac3d7086101be0e187d905320b144268791132a01bc03a88448efb265407546138c260c7c1f2477b8c0e00d442642e585ca1d843bcc0bf0521044605f805680630444018476d870615dc2b7475b838a130a222c44510ee118a375c3cb07791b4604c88bc86e3123430c81250f3a16642ce82690dd616044ba433789ce0dc419b44c589ba15e40e584c4893715f424d46078c0e1b423abc9390da11b6636c86d0848f091c36840d381a61b42345c68b0da11cfe39f86d08eab1f04368475192321b423a5c9970da11a3634686d0839b073436844d989b21b42039c0730da11cee3e986d08e631eb43684485890a1b4238ec9070da11c5e3fa86d087130e24368430186021b4238ac7bb0da11c363bc86d08393072436841c5838a1b4218dc31b0da114fe29f86d08a83150436845378a6e1b42243c4870da1072e0e586d08ae315c436845778aee1b4226ec4dd0da115e62bc86d089af135c36844db89b61b42256c4ad0e61073e25681ce8987130c36844c189821b42262c4c50da112fe25f86d08a7b14f4368447f88fe1b42190c4ad0641150e2568542863f12b418f44d58e2a1b42194c4d50da1044608882da828f051c19447098f5e006424c46eb813a22ba053c07f0765025e13580a7012e1baa1cec39d01d9037e4ca80df0ec91bae07d803e8d5f024c318469f87a2212234ec02f10f90ce60e183388d2b0e0c1e683a089370bdc24d413f813a04fa06ac26b04a209bc0a480d501b60b6c170811900c6003c4bf468f880e1672341c58107fa1652032c50b00c9013e033804e81d303a4394402b827602643f9826b05c20aec15c825104de00ac06d46678f02036a330c09311c1187e29082ae8c330244330461587c2156a309c03b079a1fea01fc901007e0dcc318402d835600b2303c4dd12322452302c38b017a0f0a301c55b127e0df41bd88a512561baa16fc25d05bd174e0f282688b6f0bfc1a44431886213943dc85b68ba315b41ba8827052d16f62bf85030b2916ee2be882f0b621c3416c4531920214662ce840b0c61145647784a8899f0ecc1d880b310b9126e480871a88f3070c33340e98292103c47f8215077e16742cc88d708ce0d3c2bf811d12c1032e06580e888ef1234480869c889b142c2ce4433818a0022209c31309a212e2208c351093110064a3853487df0ad444142f785ee063c4704395856608cc16c439180ce1b221c7c51b107d0dde130869486bf0684409435b861216ea1a5c09912810ce60ce81da865b18c42c0871a85ef196c135809101f509de28581ff83222322049c1951215019e049806683cb093c35b41798a2a21fa049c09302df16f4366409381261cb2033c0670da9024e03380930da9028e0c9849a8127024c48f40a1822621ea049c0670daa028413d85bd0d9a052447f82150126047447c4093880e019c04940a18b7a1adc36682b3056a0524203846711fe0dcc2cc883b00d615fc47a403f8822027a009c20103fe004c01f409f8a1e1672049c2c30126187a04dc1e502f1024e1b985990b3a20ec2bf83530ba9019e04982d905b6019c09a809f01361b4a04fc57d106a1ea42d884010822085c051409381360ae436988350802104404f80930d4a028440e87a305ee) (ReplayFast.packedGroup 6 0x3da029c31f0d96184c4c483cf06b5012e10d812a8087104c3ff847d0b910106017885a8047097c0e1819d0f120ce410f8243108207c200fc22d0082007c01d8023033a10a4116801f0076037405580c30082075401a884d004605fc0cc819d03a20a2402b82cd03ae01bc2af80e10246010c0be822f0a5a061c025818510ca1bea025c8bb06260a2a021c6f10de61be402586988047010400f80dd0176006c004401f803e030c0f4401f814a01ec0f980bb0082007c0d58008803f01ec076815b014a007c05f81f3017602ac021822d0082061c02985bf0012069c01140a5808205f403d804305121d840f0854701da2654173822e8047037c3568689014a008a06fc0df12f6040a06fc9690ddd02fe03d816501d901ee02182890ec2078400f838d05a6139c1ed4043803e0e34020822d038e070c0f480bb017e030c1b280570642077c0b082d280471024402401f808605ec13b804301be1d8c4ca8041045a008c00f81e901ea02fc061876100ae0c8403d83d302c30cdc1ed40df82f60104116861301be09dc0d581a303d202ac05f876103c206dc2df829502c21c0214ac15505171a5c37486ef00971ddc025417b808205ec172879085130b1c3bc42778512002206fc22d0c260c841448763132a0f5c316848f00121d843c8404389ce08b436380df03d216fc06186f100861be206fc0df030316fc36a40df81be0a24116831f07ca1b1c0208181001206640ce81618d361bec3bb816081bf08b418f83e50d8e01040d381e90b7e0a2c06f86ad12f61ad206fc22d008206ac2df81a301be1c1c35085c304ee1c2a06fc22d008206ac0d1831f07ca03344bd86fb0d361ddc06f428b82ca04f40764289817607a20f9c7650ef907a63b2899501c5037602081d1006a21341484041808203740efc1c701e9074e189888c830b00ec01a859f0dcd05862e186fe81eb26540b0811101cd037606e822d019a0b940ed85fd03b200ec01780350d62213442982910aba02ec05f805701ea1b540e98009030a07a434d877709c61bea0e9c22d01ba0b940ed81d9007600bc01a86b1109a214c2ae8291017602fc02b80cd01ea1b540c08009030a07a434b87770ea50606021822c81eb0b540ef804b01bf170c36f404b8086170c376404392f60b4a020c0df00821d8417280bf03a6038a020c04101be0bac426803503b20a2c071404185d21e5c06e82e30fb60ba411680df019a0a6c02580bb017e03840ec81e3036e071c0e182d300ae16fc2e1854b108a00240208043051203d40c086e90dde1ddc34b41818ffe25ec38340f590c61c02025c29b01ba0b8c3ed82bd00960f6c169404b827a0b8c14880dd052a157c3b5876505d2037c3c280e3083a00bc00485c300320abc02583a5061e0d641a381f28097006402b80f500960d1c0c042bd85c6037414a855f0ed61d9414d87db05d21684169854907b6078c017803500ae194418783a5001203d600c808f01ea10d214dc2e305d2037427181db0672078c34e81c7006a038402b88530f0a157c3ba85a10866187a144c0ab0dbe1bb40aac313082615541da40dd85ea05540ec80dd0512038a0aac76102aa0bd42c4422d8d161dea113c24701a60fd426c87550e6e0c7401a822d0c51055e2cc84d30816165c28185c70a321c6a0a6c16302ae015a0a3c40706e5013e1c6804e814f08d411985d680bf084c38f4015888209f412780b1019a051c1c684cf124e191402f82b7057e0af4113840b07fa09a413587a9002a13ac31b85f701520214053414785361b4c094c7e30d9102c613e8441028e249c2968129029a19dc058881b076e06dc18884b3058905363f18146825319cc2208147124e191402f83a9016204a41d98323029a0dd41ee88e2828f09f414d805f057a0afc22083a90cf602c43b4834b028e206c1d983b70dee01441ba85510cc6226409484b306460f741d0892509d214ca18bc4eb0b2d04a622080b1028e04a41db427d86c61a92094c44104fa0af415f885d062e12bc2598128899f0a6c36944bd864a11821b1c363053612ee32286d286c7017c15b8799053e1b120a6c05f057a0afc15b84410732118c1d6846109d605341b180b1097a1d32258c3f90a020e621d8c1ab0ac90eb625d846286c313ac29942858832118a13ec55904fa0eca094c12905090c5e2208555062e0ec2094c3ad02510c5e2a784b111310a6e02f82b70535080e01d83d701d9017e39084410e1e080c2da87a1016615442c285830a5a0a041d881b704360c4425984c306c2132c230805f0bce014426788cb0bba18341a88333005200040df405f8882080c2c285b50b061c3c05987a10502086c2a883b109660d8423081b70a5a0c4426184cb062e018419983510c5d016e02d805f08c912ee0348460862f110410185b50aa2160c1d883170c5612ea30dc2b70061171e077850304d22434466832c85f70bec18645c189ca1dca2dbc313004a1ff22cfc57b109a214433641df8dc61c2a0e7c4e706de0cf2078c1c90f19031626e81cb0e39001e0d48007005e1a7407881df047a073a00cc0bb139a031402b40178032005c137414f807e19940a743738cca0dcc2cc883b0b3a1e742bf835304d2025c35740d389b202ec069458b89a223022c4c0bf01c5088623f83290352129c00e869d0b0e03b409082210f79161e23f81a90652)))) (q (q (q (ReplayFast.packedGroup 6 0x20e189896b076e0dec057874c80db141417785df0bc2004c44f837b12d5018623a84d30939014e00882ef06d618e431a863b04660c4c23a84d3096a1ebc37a8505002614d42248585057616ca009c5050a1a18fa008c0110e52014c11980110286134c0e182f305de11d40098087116622d408e811708ca0c9442c84b500c21ebc282863f0cba1e02030c18b03f206f409580fd0c12020c042809b0c7d004e269847500da0184009408788ea134c0e182f300a608cc11a85d70c1617a40088143010e06442f8865305de1d3428287af031607e40de85cf03d20adc2288465064a12d404d8085011603f2043c47509a6014c11a82330be2194c0088143038621643ff84b7064a050423285ad08a1014e3fb801080270c9425a401189a60044119847503bd00460e182ef05e211d42698013096a12dc19280110c12016c233806d00a6106432485d50a0a1ebc0c581bd00b60b8445a886e80a7142c3e5811f031606f2008c4d3038611d400984b5064e0c9425b801105e60bbc178817703ae1834305860f03aa156c0ba85cd04a6021c029863700da04e40a585d680db01b4233405388ea141402984f483ab11d40ea83810c7e0214044850509ea22fc029c7af03ee061c480897900a5075e269847503860bc41778011002612d41928177096e0bcc0c8855b03aa18fc28284f503fe1ebc0fb8187120223fc02941778c7a05dc31f857f0b061064233846102720a3c4bb41d587ce0f84230419182ea09540de417787d20f8c2304173887a231a009c1c305de075c00882f305e2004c1a081410272052c0a4805b0802178c308843d0b0a16cc16b8173030e0644029417388ea079c0fe817702e6156c42c83e1097905060e182db00c3134c0a0834108ea07543058061080216b42d582b708c611941f083250ab621640ba80aa80c3134c23a843f00c2118c23283e307c20c942ad817510b1075632f85cb0a690506499836700db0f7c2324061823a0ad423283250155016e09c814b0bd1004e0e182ef03ae0bc40a0850509a611d40e182f105de075c0a084f30a5e004417987af0316016c2f2863d083224cc00980610272075423140619266173429785f10bae194c305845108c6118416b83250156095431280890135016e304864b03e211442f4805b046a052c1b3806100d907c609c88b501560c9423281d5823a0b6a0a0c63f0baa075432e8649046a14d420c81410e99075e0fa848b0a161ddc34184770db900460e182ef08ea134c18987ff096a20c410d81d70a16047c3d780110316182c05541d789a61ffc23a8313096a086c41881c305e60bbc17881d7046a07a40b687af0a0a175431b843b0c920a3c14241e9862612d410d883103c21c440b385e90b9a09541be809a83c30c4c25a821b015604ac306837d00a20ed408d896a83af134c3ff8475062612d410d883103860bcc17782f103aa141427987af0402062c0eb812b06fa026c04383b483af1c44170814b0bc5075631f85d50c6e1974324828f0a6a106416e893311b5070e23a84d3093a12640c381910326062c0fd850b0a0a14340e1814903c218fc2e6837f03aa014c189883083ab0fec1c9405383ae014c338874703a9014e02981e90dee1f7c35541e98da6176c3ef86ac83c3052c09c85e903bf074416c41d78032204c33741d58cf616e433e41d1843a0d5a0e1c47509a6126424e81fb05c1068e298859701f6154c0c78268830b0dbc17d417f833a01ea058c0b10cf105f6351827d0d5905ee0bd82a3055205920b1c3a502c60e9a0bdc5c30f32059600586a682c70e0c1ee41618afa1ea4281850904d220d428c84910c2a18c2097c06b06d1049e02a839e813713c42774093849e206c26381190bd2175c30885cd0126026a002c0670009040e2de85950a1218da07bc38307920e8207ac55b07c21662075c57f0b0218c2070c25712ad01be0e584db00dd037e1a9834f066503762bc81cb0eaa0a4a061c535043a085c16c40bf862a02ae25a84b9043606f2052c61902560944481405d84d22434392825104a6005c02e404b8ffe012c2c5407b8906170203bc3d700ed01be163884d0ec220ca01bc4e7006d014e3fb8680806f00ec1ec833a80331b2c061857b00a60f4400c831f03961dc4320806e80331b2c03d803704c219040e3801880f71b2c2bd80c30ee201be004802f006e0ac43db806e80a700dc0298131132601ba029c0370d96030c07583c5007600d42ff85fd038e072c02b812f063e13e201bc6cb0af6030c3ed856d006e0f3c2ff83c1078a0dc40b1878e806f1b2c061874b0522071c0db87db0af60ddc395806f0ee200dc23a84cd09720c44404843900a61d0403d800909da19fa03dc0370d96030c3a584cd08ea0a440db806f0c26122c25b87db0ada12e418887eb07a21b1c02982f10f4e21944048439019a001436a893f06f2063422c85d90f1e217c01a888080a71b2c3ed856d006e030c3a584cd08ea0a440db806f0e56184c24584b906221fac1e880cd000a071c2bd83770ee2002435586f909da014c343403780f61b2c061874b0c260a440e387db0ad61cac01d869f050e17fc1d8803680f701bc36580c30e961cac3098291038e1f6c2bd83770ee20c7c404843900f6002435584ed13121a1a03dc91b09da0022037c01f0d890066061838b0032023c49a812707e2) (ReplayFast.packedGroup 6 0x284025818701ba23fc39682150916017404282b5014a00ac25b857f062d009e03386c90096122c059804304d609bc21585530aae061c13e84d1004e0b8416c8145026a074402c87c4804f02cc03386c90096010c135855304de061c13e84d10b2e155c0fd8815004e05140b940278096019c364804304d6154c2cb826f03f602cc01382da81671b1c03386c90166012c02a896e81670fe40b4822f09f9012e367804b00161b4a042c0b3010a0aec38f40df834a070c1a440d1868e0d12027c0d10da61b242dc804f0da9034636481470d49016e140821300b5033e25681ae814f050426e804081470824004409983fe1a02042c57d0346166202cc57d0b2e16641aa80590576172c2f3805d05ee190c32a82e1014e04ec20b40598afa166416d81a30fe604d407d405185021c4c0518254808702643408091013a019c09380f702d20c7402c8131028a04d406880cf00a2021408c826701be173c100816b02e20c2c00480eb008604242c080f48213173c0b5830b12ce05b440d81710d0205a435784e90afe0c242cc824d0212105c0aa80450c921aec2f6843308e1010e1a7804281d7049c04c868102d2019c2cb859d0b0215fc319834d0087010c36340df826a012c033864d0bf602cc06f85970b3a15442c080eb089e0d441a683b30dce134419940df8cae193432380a7089e037c07584170b31037e1aa85990aa20ecc37384d101bd029e19f80a68233012c033826911c2154c3ce86470cae165c1aa8417014f0d04288408581ba0e240c386d511c2172c2dd405180b2051409380f7063a02141c486d500a21ea2042c135014e021416c40a7813203dc0678135028a029c26880fb0432074c36540a7824e1b1a02cc12701ee0c7417082db042a016406c806300ba0aec08e86d50f3e0e2202cc2db019a049c17082150232017402c823504020c2c01e81e6808702bc048809d0c5623842e7818702da1c5c021831905da145202ec0a70e3d012e112804b04d60a14117404b891a019c2a9855704a2093c3ce85970a1205bc13780990c660f7c1438597105e16bc15d80b304de027430c80670cc2237c32f85fb06c20b84266806300ba036402585c482df154c2cb879d04a212340928619032a099c330819707be05bc36a80b3105e08742e5428581f2019c13482850afa0a1e0b786d4850b12342cc85970a12124430a863282f702640bd868084ff0e1409e841b0741043e0878680811f031c1c183f3011d09f639c871684ef1bfc00a86c280a316ec287850700a107862be889883af108434040f78132044407b40ad83ae1b82029c41b0ebd012e18987ff09a6012c0f080ad00a5097e3ab875b04af15dc18e41078d4e041c37042538a7e15842b581c909ba1302122c2f90931090e2398475098908fe09286d282bb0574340423187f20e9a095c12b0d0101d61818075070e22da0e0c19d038101b6123831d07520064036407b848e0ca423f868d0f7201ea088c1690d0103b60a680ed01ce00d4088422f81321a0209fc619027e0282116c51900b908762fd866683471ea42be85b1105e0f7c2424173826a1c7a07dc527014f0bdc2eb40858466029c17b808481bb02bc38b40518afa02cc41a82bb11b601441ef86630a6616ba06dc3830531026e034809a8127111406d8241087a05cc10e8073075a01442e682c10cc6024c0dd853281b718c432d84450c7e01cc357846b0bd502860d1890101f6037438d4027842a036c05080270e3d03162bc80c4824f01541b784e106060cd409382310f660d24190851f0601089630c8661043f24bc4a280ea821303cc0844217815e24f2107c0190d7d07d62f7863083af19ec03386f6835b19d403386e482eb12240eb84fe81fb03f40ba84a8833f067c3a181ad0011027e04f86928137026c349404180821a4a030c1f500c1083624f8692836306c434941ad835a1a4a105c29d0d25082623c8692833f067c349420786be1a4a102c38f0d25080622a869283ff101434940c181821a4a0fec3eb0d2507de4c0869283e71cec34941f18cd61a4a0f7c5170d2507b6103869283d708fc34941e9841a1a4a0f3c78b0d25077e3bf8692808b011434941d783d61a4a0eac2050d25070e28d8692808f011c34941bd85561a4a0d7c20b0d2501260248692834b14ac34941a184121a4a0ccc20f0d2506460fa82ac82ef149434941758a521a4a0a5c1990d250506121869282730684349412b85421a4a08dc2a50d25037628780fb01d501be03780dc822f136c39840fd835e1a4a061c1b309ae1f52059c57d110e0ae42dd407b87060e1c4b3831d0c0201ea057c5210d25027e2718492813713940d28910811706943494087888623f2042c2d9046a240414685f1077e1bf420a86368107102c04f407392920eb42f4406d88d2072c0394069848a1a4a030c1ef03da08942604053804e0cc403480d88053004423a84d30466014c0c9818b03f6126423a84d30ffe0c4c17781e100520cc437a806106d6047408d86250c7500a626984750ffe078418984b500520184036809b04fe0ed2036c55906fa0eac2e78283056a175a030c31312d60edc1be85cf0166175a014c2ef06262294014889f12d500a62f085cf005202b41da405380c2014c17982ef04660c4c23a84d3096a1ebc198850500da00a404188710186100432e84490025)) (q (ReplayFast.packedGroup 6 0x22d4264871e80b7016c1c680990d4a01fc2c9822d043d01fe04c86a50f3a017e1348187041a1b1a02dc38d00b624740b7405b81de16742cb819508160ff42a7857f04890076339805b0132007202dc40f02861fdc394873512660854018c11d0e3d007600e86a502aa24cc28485030b321e742a78269127e061c24b8031043e05042f089a50d6e0064189816a806323c445a805f05661d3200ec673123a02641c6859d0d4a1f2424c82ed04620f3424685970aa609ac2a880ef032a102c34186310c6e17d4310801d015201fc10783b308be110c17082db042a0b0a00ec6830686198c2ea864f0c62182c2fa863f01de10ac0c6824f11d622d43e48195015200c402d80e1042a1e0400e81bf0b161142097c6c9009e05c4281850912ba026420381430fee119c478812e82e31a3c364405b85ae016a0b7c0990d4905b60eb834882ab164c0ab414788ce1404450413b87ae00ec2738797080608c4093c79106c9046e35381470dc1044e08d8270821f134c178806480930464024810e8223055402b40ff834e09e44cc8105117103f6153819e80bf131c02f82d880cf1b1430d80c50d6d018e00586e08057112c22388710be214242088102803b0b84111871e802700741fc802b00c6004c41e86d28027018c009810080c7040403386c904b6097403180088057019c364810104b60974004801d0ad603fc185802b01fa075c20d80e90da503fe0808013003a044408083f904b2044c47282e1042a1b4c2cc85810d6e0fbc36780ff050d044e00e82db0223019c364814902e1018e2b5830b0366138c25340138b22004c291401d8202096c03386c904ba00244a6801d0026148c369401d80ce1b24080825b04ba00244a686cf0c460c1436384d305da019408080670d92096c12e80090ada0e8412c894d0d9e188c18286c709a61adc11c8111003a0d94176811302360b8416d83ef03be03a4159871f09ba0f2403189cf0d95044e0a0825b033207b428087ed04a50446098813b0236043a080c0270d4903fe24689450c7e1d34325822300c623dc22840a5808e043a040c39b0b82120420f40778b52043a03ac6d30026015600586a480271b4c0098055000a049c09a80750fe2169203ac127000a04d403a838502f101d61d2865111120c3a02ac6d300aa1ca4489405580261b4c47282b103fa096439b86c70d9e004448940138da60014489805500ea07f403b87990ce6049c0a4872905720aec36782e1046a17a41ff801312b2204a03ac6d31226001447282db0e5a04c4101867280ab244c002805500ea19cc1eb87990e32168c1d0407591ca1cb202ac91304b21cdc1588729024e09ca028c02907aa1532014c3f9122614041ae828702da060c289834903de1c1416986e1000a044401486730276014406281b50d8501463d782db05c2062c0c982b9057608d40fc85d701fe040404085ce805300a40c189130a020a1c0b685130e0a0b4c370800509ce01541b7803b067a0bb403a84cd0fd900a6489835d02da060c1a484f70a261c140f782870a020fe40b7811105a6244c37684d30dc200a40db80510d8602940624051856e014416c82db060e08cc08985e8814b134c23a87ff09321bfc17681968053244c37684d309d2064423a87af014a12640c582ed05de00a40cb86fe805311d401488a512d6162c2d682d8832f0f24386419189ba0b1412b871c80eb00ec10180750299060e258828682db0a1c28083f91226106c23682d302d905ce1c8867282e304ec088416f8dda1c1437b84d305e2225a0b6c3990dc1048e38c8123102105ae26e81cb03b5035606a80c3069103ee243818281b7036c07d836c82d30924303410d808a04320afc045021d056e0eb875e825b0f0c07dc12d01f503e607c8190821b0434340410b82161a0208dc11b0d0105660de868082a30544340415382a61a02022c0450d0104160828680808f011c340415582be1a020a2c1590d0104de0ad8680826b10bc340412785521a02024c0490d01046621686808213169c22940fb8b4e109a07bc5a70a8503d616786d481e7115c36a40f18a821b52075c5390da9037e29e86d481b315c436a40d58b1e1b52061c58d0da902e62b986d4816715d436a4073888a01ca052c4750e11023e130808e801f009c007409f8abe1742014c2350051001e2718006813b0e1c16f408588fe030a011c4e3004501d626e80f080e3007c11d405d815e027a02cc57b06ed013612c8736800b0014364404b92261b82021c89500e900ae03386c901be06c2013c00b0da6009c30c88f101aa027405081370d02164403386c90096122c06682d5015e00ac2658043030e17242558841094a05ac181830b0612158c2b4800908421d7c07983dd07ee115c2294043804e18640a488f101aa027405088ff0e5a0854025848b11c21c9c13486170c3a10942a98251046e165c2e6804d00c612142fc82c301b2078405c402b8096009c30c88f101aa027405081f30c32009c0a480d5013a00ac13482510b9a1824025848b11e2028439688ff11c210942a98597090a155c393821500e100ae013861911e2035404e80a10096061c06e802b0a9e11f423d85cf0e3500ae0138619029223c406a809d0142012c0c380dd11fe1cb4245804300d6088c2e4846702da12dc24285ad0b2e15fc0154043804e186447880d5013a) (ReplayFast.packedGroup 6 0x1c00040d787ea0002069c46f0001032e1cd80008193117400040c581a60002060c587000102fe1d88000816b1a7400040af88620002055c73f000102a61238000814f1c5c00040a588fe0002051c7150001027e19c8000805b00b4000409d840a000204ac2010001024e4d0800081230c24000408d8f620002044c7750001021e3b9800080f3180400040338066000203bc783000101d63dc800080e7079c000406f894e0002036c19d0001019e0d580008007000c17e406589420002031c30b0001016e251800080a71294000404b815e0002024c4e30001011e0d4800080570c0c000402989ca0002012c00101be0fd200ec00100de01b200dc00b0d49004605a80088017000423f83290f7206a43ac400583e60002001c48b0003000c00880750002191400240038016000a007c645001d002e26f800080071b142e18087000603f43704003800202a400240018052000436480870022000c2c88159026a01d400581770d4e16942b38112800700040088109000900062e186d300521b24015804b00a61b3c0088005003615f416a827b00b6165428485010b7a021c23a84cd00d204ac02488ed020618c431f86cb0c1e18ac03983830af610e4000801d0cb601f400180910ab609b40558089030e0c4406b8199078e009402380c90145000623a8001127e02fa02dc6cf002213342be8597000a102c1fe80110afa00a4367850302aa08b431840538056014c062805a80a7021c0958169109a0b9c0af404b8056021c10586a4809300140438011087a090423182b1026207aa015c6d30056021c0f886a48057042c35b401d8d9e0044002857d010e0e642de85090125006e339801f0b8619cc00d802b0022021c0958005026e07c435b80150092007412786ff03d60f341588866809304dc4ce86ac803b00442be86cf010e04dc095804908ea093c2ad8375003a02940708936803b021c36780050022005409b812b00520fe41cc85bd0a1207ac1588283048202240fa401b809615e4043812b003a01a40e584d502d6031426e81690036052c02d8751109a0b9c0048297011a043200ec04b04f600a400e404b8b8619cc35b802b010e07c40028011002a018c029804b0dfd018e015804b0d59014e008857d000a005401586cf009603840ab86e68097021c09b812b0092001400883cd00ca01dc0eb83490a6e06440e48990805703fc0024029871a018c002c0110052001416986c4803b007433b4029810e0044367814105a6043c09e802909ce00ec01b81cf06220bb417f804b0056043c014808701821a92025c475099a1dbc0c389c303b900ae0338053069100a6015810f027a021c0a0804b00f204e409180db0e320e8411c81df03b200a40d784ad09b901e600886a50c361ada025c02b021e04f416980870282012c03c84dd023204e406d81e280f31b3c00882d30dae134c01586b9021e04f4025857d08ea0c7c03c86db06261ffc25a81bb0a5e0254353809d01b6032a04ac24f0c0501e6169802b0d72043c09e804b00f206e434a812301b60b441d7839c80f3004436781050d4d00ae087813d010e050401584e7007608342018127039d00ae08780190752021c103813d05a6012c367831d048600ac352809509ba029c0e68078812b006406680110d9e1b1c4b280950ffe162c10d85ad022900ae367801907520c74121813d0dae03b410881c70056137429f84c28057004436784d3027a15f41898965096a027c297802b0e920caa087c01105a619cc0438111021e1b1400981170225046600886cf0d4e041435c41178d8a23943f9411185a60442087c10f0d490446043810f040e1a92087c673004e1b12085c0110d9e0416127816081ff018c364405980b2252c49a406380c61f8c00840ef87da04b41de406380220014031808701de170c07ec1f10d6503be37080fd0d4d03a611480f681c304dc101404b8096004206dc7191335012e03a82d30095031e14f879881531914008400f801e19ea043c08711aa0042032c0db00ca0db2043c07f002201d4362406380c601fe2e186d280c7004403a806280cb075c1f8810a809b054c088401d803e1af2008c181050e1b3c008801d0a46013428586d2809b247436940118a46007414386cf0d8a0044369850b00fe0384063832302e20e3402684cd0a1615bc2cb859d032616042bf840b05f20192026c0df015219cc0a4872d05c20ac41198235009a1afc2cb87c50aa2021a063c0e901de19d435d8013125a204c0dc818703360f742b78009018e1b62077c0e909a6113403283f905da058a074c6c9021e06b2070c8f1128a12340b340a987060f2c08b831b0745026633880270d4501fe08081250cdd017e1ca811e80231b4c3678287003a026405486c90e3201fc3678287003a1b1404c80a90d921c6428586c700be134c008831d0f96036426e80df097e061c20640a9880e113204cc23f0d4901fe10183d70d0a0e8439e810504e5017e1e6878701fe248a00ec5230039015e0a2815100ad007636986c5003a0a1c00980e90226040202dc11902d9007636986c5050e1b3c097801d0ce61334265805b0286103c06f8141028e247202dc0990d4a134c0a0805b092a1c9c134879d0d6e04ec363405b8b2e154c02f401d825e19cc00e805b012a01fc35281390182204c35d407f82860b843948215081e))) (q (q (ReplayFast.packedGroup 5 0x20d413585010be60fe4029807d01420002012c0050492002c095804b012a022c0cc806303420114256803d03b9002e2e1800b05a500761eb802b0052042a005c6d3001619140c0400b85a6031c005801d004a026c005401d80861b22005c0c70da6002c00e814f0d49007600e812b005201a404581db0072071c426804d03d5009636983970aa6025c352401d80161a9435b881f0ce5002e36480c70016009400e841f03ae04440464025804a1a940518672804b03fc0148069011600cc0ed8087007200240e3855d0cd1007607f802b0039002e00586b30d8621b4040400b8016060401288550ecd007606583a500ce259a005c0290116040c04e834903ae032a002c00b000a043c01d80c4800b00140b986c5003a002a00dc6b9049e025a005c00b050e001400d846d0d89006e169800b80160184037400b80de016c00580d909ba011c00d806509ba011c0138005018203240e28009010a038401780b507b6015c13c80f903a9015e052805701c615141dc84be80cb001436480a500ca02b2037c05b00de001403bc04f02c901be02d8005009e1ae4353824f0d920294370809709ba022c032c06f00a60bb4280840710720b2200dc0d901e2006a02dc1810017002c02d8061814a01da02dc00500b6013c362405b8b86002e369800b0a0200142be82c90d91002e0058027808e029a005c00b0a021ea43694025816205f4051827680171a940f28733014d0016002800b00a900160138004803707240554005800a016c012801b04ca010c06c8025014a037c26e80d1097e130406a831d079a0e0c3b680fb00c2098c42b83a301e6034c1a4806509fd009e013802480b7009408a8027821e010c012c027004a0262013c099004e036c03d40278ce6006c04c8027015e035c26e8113015201ec03c84fb104a15e405280fd00b6023c18e40af803a1b82050c06302c5023e04780908133026429180a10cf6006c01386e10302026608a8913022a02bc3398047030e0374351809902f609ba06ec187002a1c9c02380a501b61ab43b680130b861a9a058c0b10ce102be0578114814316440508115050d028600d80a10ce20014051c8f1027d028600d886d0036045405280a301ba1c9c0c788f10142137403a807d0012037c12f41158da6006c08981870ba5044e3d48501014d000628e80008103020400040d181a20002088c5130001043e1138000821b210c00040dd81ba000203dc07b0001010e02180008217085c000410583820002045c08b0001026e04d800080bb0174000410383ee0002042c0850001008e011800081ff05fc00040fd88b60002070c2210001036e1658000800f) (ReplayFast.packedGroup 4 0x4f408680d301221d72000c00300aa1b4c0008003800a004c064800700210006013801d00021a9441187f70aa609a40fd891c8003009c00e80150026001448088f100860e34352804900021b1c2688083001e0c4c19686270bc2003400b8002801b009419789a5031e0032007c01300be083a000c0050026010c18f80b907060f34049860502b600040078008803b009c00e840f02861ca4170846700d608540188734803b005401586cb003e004c00e86c680570014009801d063e012c05c8383079a024c302815b0746002404880eb018605d2012c0cd002719cc0138025008e004c13a4025804a009a00fc00509a2007a014c56b017d009e00586c4804b0404339401f800a02542db8072802b002c2c881088017060403f82d30c8a031c00582d2801f01b4069400b8302170c05b85c30d92003c005801f002a01241248071004a1b4c24d8672804b0014045809500e6012c0868063007a03dc4d14015800a0124124809f00160c7c35986a912f61ab402c8009005a01d42b5859e801f170c00781290ded003e25d800f000a04dc005831f002a012413b8383079a1a540ad83a301de039c0888089017a01b41b240158d6e15f400a859907f21a54365400f8d4a003c3528049004a079401380a30da5009e005867b04d21ea40c3818f0312)) (q (ReplayFast.packedGroup 3 0x8c1d487e3001202cc01780b50f6a092c07a812110a600a41ed400d80020034008c04f000211b4143400d80161a9437080070016006c006801300920504011804100110036000800b001a003e03b8912801b0014009800b0002012c024808b02820254006800f001206142a68287002200ec1ec8037020a0c840a680e5077611b40838422802300040028133061a06bc1a380e8801f004c002808b005e008406781dc801b001c0058001009e046a003c6c90003000c00380011225001e009800104fe04f40248007030e01b403386a512ce0e841d183f901221c9c21b86c301da08f429d8050800f0124009800104fe) (q (ReplayFast.packedGroup 2 0x140038025062609ec3708965089620dc469803e802f002c00386a70036001c009814103d2166c0ae4015800e004c0a0805d00e607a401a822a801b001c005811a80130004005800f001200040084009801a005400980490046002401780b5047a1ed40a68588802b001c005801300021b8400680490032) (ReplayFast.packedGroup 1 0x60004005800f00020044002800b00261b84353800900fa003400b80bb04c200641d48321006e1b5c00a82870016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2480437 : (runProg 6 (evenMask 217) (s2480437,get4 s2480437 0) p2480437).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h29 h30 h44 h56 h58 h59 h60 h64 h74 h84 h92 h93 h122 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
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
  have u3 := (R (R Z3907 u29 29) u93 93)
  have u67 := (R (R Z3908 u29 29) u93 93)
  have u33 := (R (R Z4051 u29 29) u93 93)
  have u97 := (R (R Z4052 u29 29) u93 93)
  have u39 := (R (R Z4054 u29 29) u93 93)
  have u103 := (R (R Z4055 u29 29) u93 93)
  have u120 := (R (R (R Z4061 u29 29) u56 56) u93 93)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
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
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2480437 := ⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z1100 u30 30) u150 150),Z2335,Z3445⟩,⟨(R u1 Z392 1),(R (R (R Z1363 u28 28) u59 59) u155 155),(R u121 Z2519 121),(R (R Z3964 u29 29) u93 93)⟩,⟨(R (R Z678 u30 30) u142 142),Z1750,Z2753,Z4146⟩,⟨(R u65 Z849 65),(R Z2086 u33 33),(R u57 Z3111 57),(R u65 Z849 65)⟩⟩,⟨⟨(R u65 Z68 65),(R u71 Z1161 71),Z2362,Z3612⟩,⟨Z456,Z1540,Z2586,Z4016⟩,⟨(R u71 Z736 71),(R (R (R Z1817 u67 67) u97 97) u103 103),(R u120 Z2792 120),(R u71 Z736 71)⟩,⟨(R u84 Z901 84),(R (R Z2166 u74 74) u122 122),(R u128 Z3199 128),(R u84 Z901 84)⟩⟩,⟨⟨Z284,(R u84 Z1220 84),Z2388,Z3704⟩,⟨Z526,(R Z1574 u29 29),Z2642,Z4043⟩,⟨Z773,(R u37 Z1885 37),Z2850,Z773⟩,⟨(R u84 Z944 84),Z2219,(R u128 (R u120 Z3304 120) 128),(R u84 Z944 84)⟩⟩,⟨⟨(R u7 Z339 7),(R u121 Z1277 121),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3823⟩,⟨Z581,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u120 Z2685 120),Z4077⟩,⟨Z801,Z2011,(R u121 Z2938 121),Z801⟩,⟨(R (R u84 Z1021 84) u92 92),(R u37 Z2281 37),Z3353,(R (R u84 Z1021 84) u92 92)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1124,Z2342,Z3500⟩,⟨(R u1 Z402 1),Z1381,(R u121 Z2532 121),Z3972⟩,⟨(R Z700 u74 74),Z1755,Z2770,Z4160⟩,⟨Z869,(R u121 Z2102 121),(R u121 Z3136 121),Z869⟩⟩,⟨⟨(R (R Z162 u3 3) u20 20),(R u71 Z1171 71),Z2370,Z3644⟩,⟨Z462,Z1545,(R Z2592 u122 122),Z4022⟩,⟨(R u71 Z746 71),Z1831,Z2797,(R u71 Z746 71)⟩,⟨(R u84 Z905 84),Z2170,Z3225,(R u84 Z905 84)⟩⟩,⟨⟨Z293,(R u120 (R u84 Z1226 84) 120),Z2395,Z3746⟩,⟨Z538,Z1588,Z2646,(R (R Z4056 u29 29) u93 93)⟩,⟨Z777,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u128 (R u120 Z2896 120) 128),Z777⟩,⟨(R u84 Z950 84),Z2250,Z3317,(R u84 Z950 84)⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2465,Z3866⟩,⟨(R (R Z596 u74 74) u92 92),(R u128 Z1647 128),Z2700,Z4108⟩,⟨Z809,(R (R Z2034 u39 39) u56 56),(R u121 Z2942 121),Z809⟩,⟨Z1050,(R u37 Z2290 37),Z3384,Z1050⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1129,Z2346,Z3519⟩,⟨Z443,(R Z1388 u92 92),Z2548,Z3979⟩,⟨(R u7 Z710 7),Z1765,(R Z2776 u56 56),(R u7 Z710 7)⟩,⟨Z882,Z2135,Z3158,Z882⟩⟩,⟨⟨Z182,Z1182,Z2375,Z3665⟩,⟨Z503,Z1553,Z2606,Z4029⟩,⟨Z758,(R (R Z1843 u44 44) u164 164),Z2824,Z758⟩,⟨Z909,(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R Z3233 u59 59) u64 64) u191 191),Z909⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u57 Z1244 57),(R Z2408 u39 39),Z3756⟩,⟨Z557,(R Z1603 u93 93),(R u60 Z2655 60),(R (R Z4060 u29 29) u93 93)⟩,⟨Z785,(R u37 Z1910 37),(R u57 Z2924 57),Z785⟩,⟨(R u84 Z999 84),Z2258,Z3322,(R u84 Z999 84)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z1336 u92 92) u122 122),Z2483,Z3943⟩,⟨Z626,Z1726,(R u37 Z2714 37),Z4132⟩,⟨(R u1 Z821 1),(R u120 Z2056 120),(R u121 Z3036 121),(R u1 Z821 1)⟩,⟨(R (R Z1073 u69 69) u93 93),(R u101 Z2317 101),Z3390,(R (R Z1073 u69 69) u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u7 Z1146 7),Z2354,Z3548⟩,⟨Z452,(R Z1392 u92 92),(R (R Z2562 u58 58) u178 178),Z4008⟩,⟨(R u7 Z722 7),(R (R (R Z1791 u3 3) u33 33) u39 39),Z2784,(R u7 Z722 7)⟩,⟨(R u84 Z891 84),(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),(R u84 Z891 84)⟩⟩,⟨⟨(R u84 Z186 84),(R u84 Z1209 84),Z2382,Z3689⟩,⟨(R Z519 u3 3),Z1562,(R (R Z2618 u59 59) u179 179),Z4035⟩,⟨Z768,Z1868,(R u120 Z2834 120),Z768⟩,⟨Z928,Z2205,(R u128 (R u120 Z3292 120) 128),Z928⟩⟩,⟨⟨Z334,(R u121 Z1265 121),Z2427,Z3816⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u84 Z2677 84),Z4070⟩,⟨Z795,(R u101 Z1937 101),(R u57 Z2928 57),Z795⟩,⟨(R (R u84 Z1017 84) u92 92),Z2267,Z3327,(R (R u84 Z1017 84) u92 92)⟩⟩,⟨⟨(R u71 Z369 71),(R (R (R Z1340 u74 74) u92 92) u122 122),(R u57 Z2497 57),Z3952⟩,⟨Z652,(R Z1734 u33 33),(R u101 Z2736 101),Z4139⟩,⟨(R Z833 u145 145),(R u57 Z2074 57),(R u121 Z3040 121),(R Z833 u145 145)⟩,⟨Z1088,Z2329,Z3424,Z1088⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z1102 u30 30) u150 150),Z2339,Z3469⟩,⟨(R u1 Z395 1),(R (R (R Z1364 u28 28) u59 59) u155 155),(R u121 Z2523 121),Z3965⟩,⟨Z681,Z1752,Z2758,Z4153⟩,⟨(R u65 Z851 65),(R u121 Z2093 121),(R u57 Z3116 57),(R u65 Z851 65)⟩⟩,⟨⟨(R u65 Z71 65),(R u71 Z1163 71),Z2366,Z3613⟩,⟨Z457,Z1542,(R Z2588 u122 122),Z4017⟩,⟨(R u71 Z739 71),Z1818,(R u120 Z2793 120),(R u71 Z739 71)⟩,⟨(R u84 Z902 84),(R (R Z2167 u74 74) u122 122),(R u128 Z3200 128),(R u84 Z902 84)⟩⟩,⟨⟨Z285,(R u120 (R u84 Z1221 84) 120),Z2389,Z3742⟩,⟨Z529,(R Z1579 u29 29),Z2643,Z4048⟩,⟨Z774,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R Z2858 u103 103),Z774⟩,⟨(R u84 Z945 84),Z2220,(R u128 (R u120 Z3305 120) 128),(R u84 Z945 84)⟩⟩,⟨⟨(R u7 Z340 7),(R Z1282 u93 93),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3824⟩,⟨(R (R Z593 u74 74) u92 92),(R u128 Z1636 128),(R u120 (R u84 Z2686 84) 120),Z4078⟩,⟨Z802,Z2022,(R u121 Z2939 121),Z802⟩,⟨(R (R u84 Z1022 84) u92 92),(R u37 Z2284 37),Z3372,(R (R u84 Z1022 84) u92 92)⟩⟩⟩,⟨⟨⟨Z35,Z1125,Z2343,Z3501⟩,⟨(R u1 Z405 1),Z1384,Z2541,Z3974⟩,⟨(R Z701 u74 74),Z1758,Z2771,Z4167⟩,⟨Z871,(R u121 Z2106 121),(R u121 Z3137 121),Z871⟩⟩,⟨⟨(R (R Z164 u3 3) u20 20),(R u71 Z1172 71),Z2372,Z3645⟩,⟨Z493,Z1546,(R Z2593 u122 122),Z4025⟩,⟨(R u71 Z748 71),(R (R Z1839 u44 44) u164 164),Z2798,(R u71 Z748 71)⟩,⟨(R u84 Z906 84),Z2183,Z3226,(R u84 Z906 84)⟩⟩,⟨⟨(R Z295 u69 69),(R u120 (R u84 Z1227 84) 120),Z2401,Z3752⟩,⟨(R Z545 u67 67),Z1589,Z2647,(R (R Z4057 u29 29) u93 93)⟩,⟨Z778,(R u37 Z1906 37),(R u128 (R u120 Z2902 120) 128),Z778⟩,⟨(R u84 Z952 84),Z2251,Z3318,(R u84 Z952 84)⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R u128 Z2473 128),Z3868⟩,⟨(R Z597 u92 92),(R Z1653 u92 92),(R u37 Z2703 37),Z4109⟩,⟨Z811,(R (R Z2035 u39 39) u56 56),(R u121 Z2943 121),Z811⟩,⟨Z1056,(R u101 Z2304 101),Z3385,Z1056⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u7 Z1135 7),Z2348,Z3525⟩,⟨Z444,(R Z1389 u92 92),Z2551,(R (R Z4001 u29 29) u93 93)⟩,⟨(R u7 Z713 7),Z1773,(R u120 Z2780 120),(R u7 Z713 7)⟩,⟨Z883,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3166,Z883⟩⟩,⟨⟨(R u84 Z183 84),Z1184,Z2378,Z3666⟩,⟨Z512,Z1558,Z2613,Z4032⟩,⟨Z761,(R (R Z1844 u44 44) u164 164),(R (R Z2829 u39 39) u56 56),Z761⟩,⟨Z910,(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R (R Z3234 u59 59) u64 64) u191 191),Z910⟩⟩,⟨⟨(R u71 Z321 71),(R u57 Z1245 57),Z2414,Z3757⟩,⟨(R (R Z567 u28 28) u140 140),(R Z1605 u93 93),(R u60 Z2661 60),(R (R Z4063 u29 29) u93 93)⟩,⟨Z787,(R u37 Z1911 37),(R u57 Z2925 57),Z787⟩,⟨(R u84 Z1002 84),Z2260,Z3323,(R u84 Z1002 84)⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z1337 u74 74) u92 92) u122 122),Z2488,(R (R Z3944 u29 29) u93 93)⟩,⟨Z632,Z1728,(R u37 Z2716 37),Z4134⟩,⟨(R u1 Z823 1),(R Z2059 u103 103),(R u121 Z3037 121),(R u1 Z823 1)⟩,⟨(R (R Z1075 u69 69) u93 93),(R u101 Z2320 101),Z3412,(R (R Z1075 u69 69) u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u7 Z1148 7),Z2356,Z3550⟩,⟨Z453,Z1393,(R (R Z2563 u58 58) u178 178),Z4009⟩,⟨(R u7 Z723 7),Z1799,Z2786,(R u7 Z723 7)⟩,⟨(R u84 Z892 84),Z2145,(R (R (R Z3183 u30 30) u58 58) u190 190),(R u84 Z892 84)⟩⟩,⟨⟨(R u84 Z187 84),(R u84 Z1213 84),Z2383,Z3690⟩,⟨Z522,Z1563,(R (R Z2620 u59 59) u179 179),Z4038⟩,⟨Z770,Z1869,(R u120 Z2836 120),Z770⟩,⟨Z932,Z2214,(R u128 Z3293 128),Z932⟩⟩,⟨⟨(R u7 Z336 7),(R u121 Z1270 121),(R Z2432 u103 103),Z3818⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u120 Z2679 120),Z4071⟩,⟨Z796,(R u101 Z1938 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z796⟩,⟨(R (R u84 Z1018 84) u92 92),(R Z2270 u124 124),Z3328,(R (R u84 Z1018 84) u92 92)⟩⟩,⟨⟨Z386,Z1341,(R u57 Z2499 57),Z3958⟩,⟨Z665,(R Z1735 u33 33),(R u101 Z2740 101),Z4141⟩,⟨(R u65 Z840 65),(R u57 Z2076 57),(R u121 Z3041 121),(R u65 Z840 65)⟩,⟨Z1089,Z2330,Z3425,Z1089⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1117,Z2340,Z3472⟩,⟨(R u1 Z396 1),(R (R (R Z1365 u28 28) u59 59) u155 155),(R u121 Z2525 121),Z3968⟩,⟨Z694,Z1753,Z2760,Z4156⟩,⟨Z859,(R u121 Z2096 121),(R u57 Z3117 57),Z859⟩⟩,⟨⟨Z141,(R u71 Z1167 71),Z2367,Z3632⟩,⟨Z459,Z1543,(R Z2589 u122 122),(R (R Z4018 u29 29) u93 93)⟩,⟨(R u71 Z740 71),Z1819,(R u120 Z2794 120),(R u71 Z740 71)⟩,⟨(R u84 Z903 84),(R (R Z2168 u74 74) u122 122),(R Z3209 u122 122),(R u84 Z903 84)⟩⟩,⟨⟨Z287,(R u120 Z1223 120),Z2392,Z3743⟩,⟨Z531,Z1584,Z2644,(R (R Z4050 u29 29) u93 93)⟩,⟨Z775,(R u101 Z1891 101),(R u120 Z2889 120),Z775⟩,⟨(R u84 Z947 84),Z2221,(R u128 (R u120 Z3310 120) 128),(R u84 Z947 84)⟩⟩,⟨⟨(R u7 Z341 7),Z1288,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3825⟩,⟨(R Z594 u74 74),(R u128 Z1641 128),(R u84 Z2689 84),Z4105⟩,⟨Z803,Z2026,(R u121 Z2940 121),Z803⟩,⟨(R (R Z1047 u5 5) u29 29),(R u37 Z2285 37),Z3373,(R (R Z1047 u5 5) u29 29)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1126,Z2344,Z3505⟩,⟨(R u65 Z424 65),Z1385,Z2542,Z3975⟩,⟨Z702,(R Z1760 u97 97),Z2772,Z702⟩,⟨Z873,Z2117,(R u121 Z3142 121),Z873⟩⟩,⟨⟨(R u84 Z179 84),(R u71 Z1175 71),Z2373,Z3661⟩,⟨Z497,(R Z1550 u93 93),Z2594,Z4026⟩,⟨(R u71 Z749 71),(R (R Z1840 u44 44) u164 164),Z2806,(R u71 Z749 71)⟩,⟨Z907,Z2185,Z3231,Z907⟩⟩,⟨⟨(R u7 Z304 7),Z1235,(R Z2404 u39 39),Z3753⟩,⟨Z546,Z1597,(R u60 Z2649 60),(R (R Z4058 u29 29) u93 93)⟩,⟨Z779,(R u37 Z1907 37),(R u120 Z2908 120),Z779⟩,⟨Z958,Z2253,Z3319,Z958⟩⟩,⟨⟨(R Z360 u136 136),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u128 Z2475 128),Z3939⟩,⟨(R (R Z598 u74 74) u92 92),Z1712,(R u37 Z2710 37),Z4112⟩,⟨(R u1 Z814 1),(R u120 Z2051 120),(R u121 Z2944 121),(R u1 Z814 1)⟩,⟨(R (R Z1070 u69 69) u93 93),(R u101 Z2307 101),Z3386,(R (R Z1070 u69 69) u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u7 Z1137 7),Z2349,Z3545⟩,⟨Z446,(R Z1390 u92 92),Z2554,Z4002⟩,⟨(R u7 Z714 7),(R (R (R Z1787 u3 3) u33 33) u39 39),(R u120 Z2781 120),(R u7 Z714 7)⟩,⟨Z884,(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R (R Z3179 u58 58) u64 64) u190 190),Z884⟩⟩,⟨⟨(R u84 Z184 84),Z1196,Z2379,Z3668⟩,⟨(R Z514 u3 3),Z1559,(R (R Z2615 u59 59) u179 179),Z4033⟩,⟨Z764,Z1865,(R (R Z2830 u39 39) u56 56),Z764⟩,⟨Z915,(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R Z3236 u59 59) u64 64) u191 191),Z915⟩⟩,⟨⟨(R u71 Z330 71),(R u57 Z1250 57),Z2415,Z3810⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1606,(R u120 Z2674 120),(R (R Z4064 u29 29) u93 93)⟩,⟨Z790,(R u37 Z1913 37),(R u57 Z2926 57),Z790⟩,⟨(R u84 Z1008 84),Z2262,Z3324,(R u84 Z1008 84)⟩⟩,⟨⟨(R u71 Z367 71),(R (R (R Z1338 u74 74) u92 92) u122 122),(R u57 Z2490 57),Z3948⟩,⟨Z638,Z1729,(R Z2722 u181 181),Z4135⟩,⟨(R u1 Z825 1),Z2064,(R u121 Z3038 121),(R u1 Z825 1)⟩,⟨Z1076,(R u101 Z2322 101),Z3415,Z1076⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u7 Z1149 7),Z2359,Z3609⟩,⟨Z454,Z1537,(R (R Z2565 u58 58) u178 178),Z4011⟩,⟨(R u7 Z725 7),(R (R (R Z1813 u67 67) u97 97) u103 103),(R u120 Z2790 120),(R u7 Z725 7)⟩,⟨(R u84 Z894 84),Z2154,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),(R u84 Z894 84)⟩⟩,⟨⟨(R Z189 u67 67),(R u120 (R u84 Z1215 84) 120),Z2385,Z3701⟩,⟨Z523,Z1571,Z2630,Z4041⟩,⟨Z771,Z1870,(R u120 Z2837 120),Z771⟩,⟨(R (R Z938 u3 3) u20 20),Z2217,(R u128 (R u120 Z3298 120) 128),(R (R Z938 u3 3) u20 20)⟩⟩,⟨⟨(R u7 Z337 7),(R u121 Z1271 121),Z2435,Z3820⟩,⟨Z577,(R (R (R Z1630 u30 30) u64 64) u160 160),(R u120 (R u84 Z2680 84) 120),Z4073⟩,⟨Z797,(R u101 Z1939 101),(R u121 Z2936 121),Z797⟩,⟨(R u84 Z1019 84),(R Z2274 u124 124),Z3351,(R u84 Z1019 84)⟩⟩,⟨⟨Z387,Z1353,(R u57 Z2503 57),Z3959⟩,⟨(R (R Z673 u30 30) u142 142),(R Z1737 u33 33),(R u101 Z2742 101),Z4142⟩,⟨(R u65 Z843 65),(R u57 Z2080 57),(R u57 Z3106 57),(R u65 Z843 65)⟩,⟨(R (R Z1097 u30 30) u150 150),Z2332,Z3427,(R (R Z1097 u30 30) u150 150)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1123,Z2341,Z3488⟩,⟨(R u1 Z401 1),Z1378,(R u121 Z2529 121),Z3971⟩,⟨(R Z699 u74 74),Z1754,Z2762,Z4157⟩,⟨Z864,(R u121 Z2100 121),(R u121 Z3132 121),Z864⟩⟩,⟨⟨Z159,(R u71 Z1169 71),Z2368,Z3635⟩,⟨Z460,Z1544,(R Z2591 u122 122),Z4019⟩,⟨(R u71 Z745 71),Z1822,(R u120 Z2795 120),(R u71 Z745 71)⟩,⟨(R u84 Z904 84),(R (R Z2169 u74 74) u122 122),Z3211,(R u84 Z904 84)⟩⟩,⟨⟨Z290,(R u84 Z1225 84),Z2394,Z3745⟩,⟨Z535,Z1585,Z2645,(R (R Z4053 u29 29) u93 93)⟩,⟨Z776,(R u101 Z1892 101),(R u128 (R u120 Z2890 120) 128),Z776⟩,⟨(R u84 Z948 84),Z2222,(R u128 (R Z3313 u124 124) 128),(R u84 Z948 84)⟩⟩,⟨⟨(R u7 Z342 7),Z1296,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3854⟩,⟨(R (R Z595 u74 74) u92 92),(R u128 Z1642 128),(R u120 (R u84 Z2692 84) 120),Z4106⟩,⟨Z808,Z2029,(R u121 Z2941 121),Z808⟩,⟨(R (R Z1049 u5 5) u29 29),(R u37 Z2287 37),Z3382,(R (R Z1049 u5 5) u29 29)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1128,Z2345,Z3506⟩,⟨(R Z436 u74 74),Z1387,Z2547,Z3978⟩,⟨(R Z704 u74 74),(R Z1761 u97 97),Z2773,(R Z704 u74 74)⟩,⟨Z881,Z2124,(R u121 Z3143 121),Z881⟩⟩,⟨⟨(R u84 Z181 84),Z1177,Z2374,Z3663⟩,⟨Z500,(R Z1551 u93 93),Z2600,Z4028⟩,⟨(R u71 Z751 71),(R (R Z1842 u44 44) u164 164),Z2817,(R u71 Z751 71)⟩,⟨Z908,Z2188,(R (R (R Z3232 u59 59) u64 64) u191 191),Z908⟩⟩,⟨⟨(R u7 Z314 7),(R u57 Z1239 57),(R Z2406 u39 39),Z3754⟩,⟨Z547,Z1598,Z2650,(R (R Z4059 u29 29) u93 93)⟩,⟨Z780,(R u37 Z1908 37),(R u57 Z2923 57),Z780⟩,⟨(R Z969 u67 67),Z2256,Z3321,(R Z969 u67 67)⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R u128 Z2478 128),Z3942⟩,⟨(R (R Z625 u5 5) u29 29),Z1724,(R u37 Z2712 37),Z4113⟩,⟨(R u1 Z819 1),(R u120 Z2054 120),(R (R u121 Z2945 121) u122 122),(R u1 Z819 1)⟩,⟨(R Z1072 u69 69),(R u101 Z2311 101),Z3388,(R Z1072 u69 69)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u7 Z1139 7),Z2351,Z3547⟩,⟨Z450,(R Z1391 u92 92),Z2560,Z4005⟩,⟨(R u7 Z719 7),(R (R (R Z1788 u3 3) u33 33) u39 39),(R u120 Z2783 120),(R u7 Z719 7)⟩,⟨(R Z887 u20 20),(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),(R Z887 u20 20)⟩⟩,⟨⟨Z185,(R (R Z1205 u20 20) u56 56),Z2381,Z3670⟩,⟨(R Z515 u3 3),Z1560,(R (R Z2616 u59 59) u179 179),(R (R Z4034 u29 29) u93 93)⟩,⟨Z765,Z1867,(R u120 Z2833 120),Z765⟩,⟨Z917,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3263,Z917⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u57 Z1251 57),Z2420,Z3813⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1614,Z2676,Z4067⟩,⟨Z791,(R u101 Z1936 101),(R u57 Z2927 57),Z791⟩,⟨(R u84 Z1012 84),Z2264,Z3325,(R u84 Z1012 84)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z1339 u74 74) u122 122),(R u57 Z2493 57),Z3951⟩,⟨(R (R Z649 u69 69) u93 93),Z1732,(R u101 Z2729 101),Z4138⟩,⟨(R u1 Z828 1),(R u57 Z2067 57),(R u121 Z3039 121),(R u1 Z828 1)⟩,⟨Z1077,Z2325,Z3420,Z1077⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u71 Z1158 71),Z2361,Z3610⟩,⟨Z455,Z1538,(R (R Z2567 u58 58) u178 178),Z4015⟩,⟨(R u71 Z733 71),(R (R (R Z1814 u67 67) u97 97) u103 103),(R u120 Z2791 120),(R u71 Z733 71)⟩,⟨Z895,(R Z2164 u122 122),(R u128 Z3186 128),Z895⟩⟩,⟨⟨(R Z269 u5 5),(R u84 Z1219 84),Z2386,Z3703⟩,⟨Z525,Z1572,Z2641,Z4042⟩,⟨Z772,(R u37 Z1875 37),(R u120 Z2839 120),Z772⟩,⟨(R (R Z940 u3 3) u20 20),Z2218,(R u128 (R u120 Z3299 120) 128),(R (R Z940 u3 3) u20 20)⟩⟩,⟨⟨(R u7 Z338 7),(R u121 Z1276 121),Z2439,Z3821⟩,⟨Z579,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u84 Z2683 84),Z4074⟩,⟨Z798,(R u101 Z1940 101),(R u121 Z2937 121),Z798⟩,⟨(R (R u84 Z1020 84) u92 92),(R u37 Z2278 37),Z3352,(R (R u84 Z1020 84) u92 92)⟩⟩,⟨⟨(R u1 Z389 1),Z1355,(R u121 Z2516 121),Z3962⟩,⟨(R (R Z676 u30 30) u142 142),Z1749,Z2748,Z4145⟩,⟨(R u65 Z845 65),(R u57 Z2083 57),(R u57 Z3110 57),(R u65 Z845 65)⟩,⟨(R (R Z1098 u30 30) u150 150),Z2333,Z3430,(R (R Z1098 u30 30) u150 150)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2480437 ok2480437)
