import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s2451640 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 125354526933016) (lf 286725) (lf 286725)) (lf 15503581351) (lf 1958095) (lf 8855504637150434525356)) (node (node (lf 1433745) (lf 14362001466) (lf 1433745) (lf 1433745)) (lf 16174686383) (lf 9150562459341049888920) (lf 2039929)) (node (node (lf 118207768879251) (lf 16643981391) (lf 118207768879251) (lf 118207768879251)) (lf 69823350956087) (lf 140202833862815) (lf 3211543)) (node (lf 8191210140627843104918) (lf 98531217821735768159698950) (lf 1908841) (lf 3318163))) (node (node (node (lf 2483101701) (lf 117658213859356) (lf 2483101701) (lf 2483101701)) (lf 129204361732267) (lf 123709085524113) (lf 140203907735787)) (node (node (lf 10805715085) (lf 125357211287616) (lf 10805715085) (lf 10805715085)) (lf 3959873587) (lf 68725718605909) (lf 140754468831452)) (node (node (lf 14563877013) (lf 126458199326806) (lf 14563877013) (lf 14563877013)) (lf 140200686117039) (lf 53332488618016) (lf 3309863)) (node (lf 87046201075363972919820304) (lf 114912455598217) (lf 132506789388489) (lf 10469212167))) (node (node (node (lf 1122439) (lf 116559775957036) (lf 1122439) (lf 1122439)) (lf 8707655931444491223180) (lf 51132995624981) (lf 508967238281003088)) (node (node (lf 1220629) (lf 15302418532) (lf 1220629) (lf 1220629)) (lf 1581239) (lf 121510733455517) (lf 141304359002353)) (node (node (lf 2214830101) (lf 131956831289446) (lf 2214830101) (lf 2214830101)) (lf 1153027620231053472) (lf 6778806307) (lf 3326271)) (node (lf 1335331) (lf 1695949) (lf 1941613) (lf 1695879))) (node (node (node (lf 95118293082253) (lf 116560447045686) (lf 95118293082253) (lf 95118293082253)) (lf 12819226795) (lf 51682885550102) (lf 9445818464107209818288)) (node (node (lf 117108525703317) (lf 125357748158536) (lf 117108525703317) (lf 117108525703317)) (lf 8389091357) (lf 9298167940976408625308) (lf 3260675)) (node (lf 2080595991) (lf 46734412128261) (lf 486445941139210276) (lf 3293515)) (node (lf 10773348923200854310916) (lf 14027432133) (lf 139104396091627) (lf 16912539772)))) (node (node (node (node (lf 9518817198302440767492) (lf 138548666662936) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1450151) (lf 62128917192781) (lf 62129856929895)) (node (node (lf 927837191354318982) (lf 16107044922) (lf 927837191354318982) (lf 927837191354318982)) (lf 16174686381) (lf 6376104027) (lf 8389615675)) (node (node (lf 6715326495144419672198) (lf 17046683727) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 34638576148511) (lf 140202699579551) (lf 3162395)) (node (lf 35736342749209) (lf 8486466157489704943750) (lf 66528037642343) (lf 3309933))) (node (node (node (lf 4630814725) (lf 131951865233436) (lf 4630814725) (lf 4630814725)) (lf 128654538793122) (lf 8265082710607389065360) (lf 140203907735727)) (node (node (lf 14027071633) (lf 138551351017536) (lf 14027071633) (lf 14027071633)) (lf 3959840787) (lf 53332555767837) (lf 69826438225983)) (node (node (lf 10404368998033204142098) (lf 139652339056726) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 864796144030826654) (lf 123710025179297) (lf 3309867)) (node (lf 123705863954585) (lf 8560262142083443769540) (lf 9150666052579048063176) (lf 12214255623))) (node (node (node (lf 1122313) (lf 126455380754476) (lf 1122313) (lf 1122313)) (lf 3288719403) (lf 50583239802900) (lf 508966138500743216)) (node (node (lf 5704425491) (lf 16107724912) (lf 5704425491) (lf 5704425491)) (lf 2040001) (lf 123709890928797) (lf 141304358904033)) (node (node (lf 121506840682637) (lf 136355548954736) (lf 121506840682637) (lf 121506840682637)) (lf 680003) (lf 1876069) (lf 3227973)) (node (lf 3615787041520735256611) (lf 1794255) (lf 68726792478821) (lf 14362402902))) (node (node (node (lf 918828891648401540) (lf 126456051843126) (lf 918828891648401540) (lf 918828891648401540)) (lf 8781505959783715651750) (lf 118761685827734) (lf 1007699)) (node (node (lf 954848893111279748) (lf 138551887888456) (lf 954848893111279748) (lf 954848893111279748)) (lf 4362444829) (lf 69825498701911) (lf 3350935)) (node (lf 6375858207) (lf 97926681115943859833552900) (lf 61029808136231) (lf 3227987)) (node (lf 15369347237) (lf 14832738501) (lf 139104127639725) (lf 94568200896536)))) (node (node (node (node (lf 1597573) (lf 10469457948) (lf 1597573) (lf 1597573)) (lf 1908913) (lf 62127843385361) (lf 62129856897071)) (node (node (lf 5435957261) (lf 12885450816) (lf 5435957261) (lf 5435957261)) (lf 12953460881) (lf 14967087323) (lf 8255266875)) (node (node (lf 13745439023113) (lf 125358553464916) (lf 13745439023113) (lf 13745439023113)) (lf 69823216672815) (lf 1843297) (lf 3326235)) (node (lf 53328528777241) (lf 44535120437257) (lf 62129454227529) (lf 3309935))) (node (node (node (lf 11074117765) (lf 100067101294636) (lf 11074117765) (lf 11074117765)) (lf 7315267629) (lf 6107603027) (lf 8855513644349823500462)) (node (node (lf 1812111379) (lf 1597519) (lf 1812111379) (lf 1812111379)) (lf 1499191) (lf 51132995575837) (lf 69826371108926)) (node (node (lf 120407194837147) (lf 136354475212896) (lf 120407194837147) (lf 120407194837147)) (lf 4362592289) (lf 9445746397716005191888) (lf 3178813)) (node (lf 123705863938201) (lf 8560262142083443769480) (lf 7449960547) (lf 12885426183))) (node (node (node (lf 9740205138888510980100) (lf 139649520484396) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 3154468903) (lf 14564368581) (lf 132507192107185)) (node (node (lf 46730922074117) (lf 16913031292) (lf 46730922074117) (lf 46730922074117)) (lf 8254906427) (lf 139103053717709) (lf 141304224686273)) (node (node (lf 990879889489084556) (lf 139654620758136) (lf 990879889489084556) (lf 990879889489084556)) (lf 1613893) (lf 55531981545509) (lf 3227975)) (node (lf 1351717) (lf 1053962173398220994) (lf 62129722662957) (lf 15301927012))) (node (node (node (lf 647185) (lf 139650191573046) (lf 647185) (lf 647185)) (lf 62125695672337) (lf 123709622509769) (lf 679987)) (node (node (lf 47830433718291) (lf 14362001487) (lf 47830433718291) (lf 47830433718291)) (lf 1024045) (lf 69825364418591) (lf 3326217)) (node (lf 12819112095) (lf 125908377182341) (lf 495453140528185382) (lf 3195229)) (node (lf 1368103) (lf 14832738445) (lf 139104396091597) (lf 10201096216)))) (node (node (node (node (lf 1597587) (lf 109961632350236) (lf 1597587) (lf 1597587)) (lf 10994520702001000833058) (lf 132505178579145) (lf 110620845065368920025317422)) (node (node (lf 3288604689) (lf 13893107776) (lf 3288604689) (lf 3288604689)) (lf 450611) (lf 1810525) (lf 8389615725)) (node (node (lf 13745371906056) (lf 138552693194836) (lf 13745371906056) (lf 13745371906056)) (lf 96114251522628260181950494) (lf 53332555735073) (lf 3178789)) (node (lf 53330676293657) (lf 468418346611146760) (lf 15638257893) (lf 3219847))) (node (node (node (lf 73735) (lf 13087637548) (lf 73735) (lf 73735)) (lf 130304007577741) (lf 6107586579) (lf 62129856946257)) (node (node (lf 10134659219) (lf 14362894422) (lf 10134659219) (lf 10134659219)) (lf 34088551858198) (lf 123709890978005) (lf 140754603065534)) (node (node (lf 1286173) (lf 131956697071716) (lf 1286173) (lf 1286173)) (lf 12953575585) (lf 9445746397715736690848) (lf 3309885)) (node (lf 123705863905425) (lf 876621) (lf 16040960235) (lf 1597575))) (node (node (node (lf 13490135177) (lf 13087719478) (lf 13490135177) (lf 13490135177)) (lf 7449600047) (lf 52232641372183) (lf 132507057660081)) (node (node (lf 5704425477) (lf 13893173320) (lf 5704425477) (lf 5704425477)) (lf 483373) (lf 9298167940976811344076) (lf 3187075)) (node (lf 2214846491) (lf 55531042054213) (lf 486445941139456068) (lf 3162443)) (node (lf 3020201989) (lf 7315529805) (lf 59930162339885) (lf 16107233392))) (node (node (node (lf 647215) (lf 13422362682) (lf 647215) (lf 647215)) (lf 11879702701) (lf 123709622493337) (lf 2072805)) (node (node (lf 47832446984211) (lf 15302516836) (lf 47832446984211) (lf 47832446984211)) (lf 1564735) (lf 140202833862875) (lf 3244303)) (node (lf 14966579355) (lf 1630279) (lf 1071984270166769830) (lf 3211615)) (node (lf 10846928735012479320070) (lf 909391) (lf 139104127590573) (lf 13892780056))))) (node (node (node (node (node (lf 286727) (lf 126454038577176) (lf 286727) (lf 286727)) (lf 15503646887) (lf 1712209) (lf 9298240007368015970476)) (node (node (lf 1302663) (lf 15033172026) (lf 1302663) (lf 1302663)) (lf 132504104607919) (lf 9150593986187843141784) (lf 8523849851)) (node (node (lf 118208171548823) (lf 16644694136) (lf 118208171548823) (lf 118208171548823)) (lf 69823350956079) (lf 140202699612375) (lf 3227927)) (node (lf 1318945) (lf 127008023060679) (lf 62129454243941) (lf 3342687))) (node (node (node (lf 4630585349) (lf 123155772080156) (lf 4630585349) (lf 4630585349)) (lf 129204227498147) (lf 132505178546321) (lf 132507192090799)) (node (node (lf 14026940557) (lf 126456722931776) (lf 14026940557) (lf 14026940557)) (lf 3691405347) (lf 51133398294557) (lf 2089087)) (node (node (lf 7969714099905612644488) (lf 131955757547606) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 140200686117023) (lf 123710025212121) (lf 3326247)) (node (lf 88521357631641) (lf 119310502109321) (lf 16175145189) (lf 10470088732))) (node (node (node (lf 1237127) (lf 117659287601196) (lf 1237127) (lf 1237127)) (lf 1062946280693907596) (lf 46734814781461) (lf 508967238281003056)) (node (node (lf 1677893651) (lf 15435874371) (lf 1677893651) (lf 1677893651)) (lf 16711688375) (lf 139103053766813) (lf 141304359002337)) (node (node (lf 6241394717) (lf 136354877866086) (lf 6241394717) (lf 6241394717)) (lf 1597507) (lf 7181492323) (lf 3350935)) (node (lf 2617548835) (lf 1679555) (lf 62129722712165) (lf 14227767303))) (node (node (node (lf 95118293049477) (lf 117659958689846) (lf 95118293049477) (lf 95118293049477)) (lf 16040452267) (lf 122060287959238) (lf 9445818464106941382832)) (node (node (lf 954848893111279762) (lf 126457259802696) (lf 954848893111279762) (lf 954848893111279762)) (lf 532525) (lf 1826911) (lf 3285391)) (node (lf 6375596059) (lf 55531042021381) (lf 1062977070777794724) (lf 3342667)) (node (lf 11611185315) (lf 14832771277) (lf 132507057873069) (lf 17046683655)))) (node (node (node (node (lf 1106053) (lf 139648178307096) (lf 1106053) (lf 1106053)) (lf 1368201) (lf 53331750395921) (lf 69826572574827)) (node (node (lf 1187857) (lf 16643981370) (lf 1187857) (lf 1187857)) (lf 106114751766673) (lf 8255168603) (lf 8523833451)) (node (node (lf 7896026205551489900678) (lf 17047347326) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 69823216705591) (lf 8265145767599913156766) (lf 3195163)) (node (lf 53328528793625) (lf 1646665) (lf 62129454243913) (lf 3211631))) (node (node (node (lf 10000343173) (lf 136349911810076) (lf 10000343173) (lf 10000343173)) (lf 1417261) (lf 8855378520966094717072) (lf 140203773485287)) (node (node (lf 14027202705) (lf 139650862661696) (lf 14027202705) (lf 14027202705)) (lf 417829) (lf 68725987057741) (lf 69827176546398)) (node (node (lf 10404369013426501156891) (lf 125359358771296) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 1144019320927797406) (lf 123709890961617) (lf 3178801)) (node (lf 123708011454623) (lf 7969930299079227113608) (lf 1925227) (lf 12214919222))) (node (node (node (lf 40133852209157) (lf 131952938975276) (lf 40133852209157) (lf 40133852209157)) (lf 3288719399) (lf 46734747664404) (lf 132507192107241)) (node (node (lf 1946361877) (lf 16643981379) (lf 1946361877) (lf 1946361877)) (lf 2039961) (lf 139103322218701) (lf 141304358904001)) (node (node (lf 121506572181645) (lf 138554572243056) (lf 121506572181645) (lf 121506572181645)) (lf 811075) (lf 57731139264549) (lf 3260741)) (node (lf 11476967587) (lf 1794243) (lf 59930565189677) (lf 15033171975))) (node (node (node (lf 918828892453707908) (lf 131953610063926) (lf 918828892453707908) (lf 918828892453707908)) (lf 1450033) (lf 122060220711062) (lf 1007667)) (node (node (lf 1237015) (lf 139651399532616) (lf 1237015) (lf 1237015)) (lf 8389140525) (lf 53332690001951) (lf 3178761)) (node (lf 3468267126628559306774) (lf 125907840344261) (lf 495453140528414790) (lf 3277139)) (node (lf 15369281669) (lf 15906480325) (lf 139104396091621) (lf 100065759117336)))) (node (node (node (node (lf 1204359) (lf 105563585773596) (lf 1204359) (lf 1204359)) (lf 1908873) (lf 62128917192721) (lf 69826572574767)) (node (node (lf 2214731785) (lf 13087801408) (lf 2214731785) (lf 2214731785)) (lf 16174817457) (lf 14832853147) (lf 8255135803)) (node (node (lf 18143619768329) (lf 126458065109076) (lf 18143619768329) (lf 18143619768329)) (lf 69823216672799) (lf 53332690051153) (lf 3178785)) (node (lf 53328528777233) (lf 468418346611163204) (lf 66527500738633) (lf 3342703))) (node (node (node (lf 13221601413) (lf 11543199788) (lf 13221601413) (lf 13221601413)) (lf 3020201997) (lf 5704933395) (lf 9372026984762365821102)) (node (node (lf 1812127763) (lf 14227767363) (lf 1812127763) (lf 1812127763)) (lf 34638307680279) (lf 105180088500219139439820828) (lf 141304358887647)) (node (node (lf 120407060603027) (lf 138553498501216) (lf 120407060603027) (lf 120407060603027)) (lf 4362477601) (lf 8302034753247350751392) (lf 3195197)) (node (lf 106113677893777) (lf 8560262142083443753096) (lf 8255299691) (lf 12886007872))) (node (node (node (lf 9740205143286557491204) (lf 12214288438) (lf 9740205143286557491204) (lf 9740205143286557491204)) (lf 4228243499) (lf 990910679573102740) (lf 132507192074417)) (node (node (lf 5704458261) (lf 17046683715) (lf 5704458261) (lf 5704458261)) (lf 8254873627) (lf 121510330736797) (lf 141304224555201)) (node (node (lf 990878240020267148) (lf 139654889193596) (lf 990878240020267148) (lf 990878240020267148)) (lf 46734412161093) (lf 59930430971941) (lf 3260743)) (node (lf 3020202019) (lf 1679437) (lf 68727060930637) (lf 15435874311))) (node (node (node (lf 253959) (lf 12885426234) (lf 253959) (lf 253959)) (lf 62126769446929) (lf 123709622509721) (lf 67076786634802)) (node (node (lf 30238650343447) (lf 14362992726) (lf 30238650343447) (lf 30238650343447)) (lf 1024029) (lf 105784551419033653416149022) (lf 3326221)) (node (lf 14966595743) (lf 7822338331541218279556) (lf 131407143297191) (lf 3244381)) (node (lf 30239724199971) (lf 663631) (lf 139104396091565) (lf 13087473688)))) (node (node (node (node (lf 1597603) (lf 10469629980) (lf 1597603) (lf 1597603)) (lf 10994736874783114616866) (lf 132506252353741) (lf 110621361578709332567638062)) (node (node (lf 5436088337) (lf 116561118134336) (lf 5436088337) (lf 5436088337)) (lf 483379) (lf 53332555817045) (lf 8389501021)) (node (node (lf 17593863946248) (lf 139652204838996) (lf 17593863946248) (lf 17593863946248)) (lf 106115691372719) (lf 53332622934096) (lf 3309861)) (node (lf 53330676293649) (lf 110514274869385) (lf 132506789404873) (lf 3277179))) (node (node (node (lf 188423) (lf 109962706092076) (lf 188423) (lf 188423)) (lf 130303739076749) (lf 102157552558725185994768402) (lf 62129856946225)) (node (node (lf 10403094675) (lf 15033172035) (lf 10403094675) (lf 10403094675)) (lf 30239925518358) (lf 139103322218715) (lf 140754602934462)) (node (node (lf 18143888236565) (lf 136354743648356) (lf 18143888236565) (lf 18143888236565)) (lf 17248559295) (lf 9445746396616225063072) (lf 3326269)) (node (lf 123708011454617) (lf 745551) (lf 15906726059) (lf 13422362631))) (node (node (node (lf 7379382255801213173892) (lf 109963377180726) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 12819243183) (lf 51682885648454) (lf 9445818464107210014928)) (node (node (lf 86321931657363) (lf 116561655005256) (lf 86321931657363) (lf 86321931657363)) (lf 483357) (lf 8265136760400524181660) (lf 3195139)) (node (lf 2214846487) (lf 46734143692805) (lf 486445941139456036) (lf 3195211)) (node (lf 6778363941) (lf 6241755205) (lf 110016382146554406048989228) (lf 16643981319))) (node (node (node (lf 9961593105864873607174) (lf 647226) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 106114751783085) (lf 123709622395033) (lf 2072789)) (node (node (lf 47832447049751) (lf 15435874383) (lf 47832447049751) (lf 47832447049751)) (lf 69823350956091) (lf 123710025195679) (lf 3260687)) (node (lf 12819095703) (lf 56630687899719) (lf 127558852591782) (lf 3244383)) (node (lf 10847144907794593103878) (lf 1712335) (lf 130307497500845) (lf 116558433779736))))) (node (node (node (node (node (lf 286739) (lf 131951596797976) (lf 286739) (lf 286739)) (lf 127005875364007) (lf 53331750395977) (lf 9298226494919463764140)) (node (node (lf 1433735) (lf 15301640250) (lf 1433735) (lf 1433735)) (lf 12953460909) (lf 9150593986187708924056) (lf 8389615723)) (node (node (lf 118209782161559) (lf 16912449615) (lf 118209782161559) (lf 118209782161559)) (lf 69823350956063) (lf 122610245099679) (lf 3277079)) (node (lf 18144022470681) (lf 7896134315035445444742) (lf 66527500755045) (lf 3228003))) (node (node (node (lf 2483200005) (lf 125354795368476) (lf 2483200005) (lf 2483200005)) (lf 95669055742114) (lf 132506252353681) (lf 140203907735783)) (node (node (lf 11879456905) (lf 131954281152576) (lf 11879456905) (lf 11879456905)) (lf 3691405331) (lf 53332555767885) (lf 69827243663455)) (node (node (lf 1269787) (lf 136353804124246) (lf 1269787) (lf 1269787)) (lf 140200551833775) (lf 123710025212113) (lf 3195179)) (node (lf 106113677910173) (lf 128107668971721) (lf 15638241481) (lf 11543085063))) (node (node (node (lf 1368199) (lf 123156845821996) (lf 1368199) (lf 1368199)) (lf 1062946280693858444) (lf 51132995510293) (lf 508967238280806448)) (node (node (lf 46730922074131) (lf 15436636262) (lf 46730922074131) (lf 46730922074131)) (lf 1499289) (lf 123709890928845) (lf 141304359002305)) (node (node (lf 3394345040695296950284) (lf 138553901154406) (lf 3394345040695296950284) (lf 3394345040695296950284)) (lf 565315) (lf 6913024035) (lf 3178821)) (node (lf 2886000675) (lf 1794253) (lf 68727060930667) (lf 14228185172))) (node (node (node (lf 112711552966797) (lf 123157516910646) (lf 112711552966797) (lf 112711552966797)) (lf 16040452263) (lf 999917878962077846) (lf 9445818463007429755056)) (node (node (lf 954846693886673028) (lf 131954818023496) (lf 954846693886673028) (lf 954846693886673028)) (lf 532509) (lf 53332690034775) (lf 3293443)) (node (lf 4228112407) (lf 97926090784102505085681668) (lf 1892455) (lf 3178833)) (node (lf 125905692565667) (lf 15906513101) (lf 139104127639781) (lf 17046757502)))) (node (node (node (node (lf 1204357) (lf 94568469331996) (lf 1204357) (lf 1204357)) (lf 1351817) (lf 62128917192777) (lf 62129856929839)) (node (node (lf 1140957193) (lf 16912449594) (lf 1140957193) (lf 1140957193)) (lf 132504104607917) (lf 6376087579) (lf 8523833435)) (node (node (lf 1253401) (lf 117661971955796) (lf 1253401) (lf 1253401)) (lf 69823216705583) (lf 9371954918371161129118) (lf 3244315)) (node (lf 53330676293663) (lf 44535120453701) (lf 66527500755017) (lf 3244399))) (node (node (node (lf 13221568645) (lf 138548935098396) (lf 13221568645) (lf 13221568645)) (lf 7315234859) (lf 8855446076609906966672) (lf 140203773485231)) (node (node (lf 7674638256168252833928) (lf 13422362691) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 303125) (lf 53332555702301) (lf 69827176546366)) (node (node (lf 10404369013426501148690) (lf 126458870415456) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 1581121) (lf 141302345474265) (lf 3309873)) (node (lf 88521223381137) (lf 8560226109437932765320) (lf 7449976939) (lf 475143))) (node (node (node (lf 40133852274697) (lf 136350985551916) (lf 40133852274697) (lf 40133852274697)) (lf 4228259887) (lf 414377900465750036) (lf 141303419363565)) (node (node (lf 46731190542357) (lf 16644595832) (lf 46731190542357) (lf 46731190542357)) (lf 136352328237208) (lf 123709890863261) (lf 141304358772929)) (node (node (lf 720662262378037388) (lf 139654083887216) (lf 720662262378037388) (lf 720662262378037388)) (lf 1614019) (lf 59930162520133) (lf 3293509)) (node (lf 11476983971) (lf 1925315) (lf 68727060930661) (lf 15033491552))) (node (node (node (lf 253969) (lf 136351656640566) (lf 253969) (lf 253969)) (lf 62126769446959) (lf 123709622509781) (lf 811091)) (node (node (lf 17044108140563) (lf 14227767375) (lf 17044108140563) (lf 17044108140563)) (lf 8389140509) (lf 69825498701855) (lf 3211529)) (node (lf 10805829787) (lf 125908377215173) (lf 495453140528414758) (lf 3342675)) (node (lf 125905692565637) (lf 13758931085) (lf 132507057823949) (lf 10201022488)))) (node (node (node (node (lf 1335431) (lf 10469531676) (lf 1335431) (lf 1335431)) (lf 1044931881714614408) (lf 101553310987325458780586000) (lf 69826438324327)) (node (node (lf 3288473609) (lf 109964048269376) (lf 3288473609) (lf 3288473609)) (lf 16174686353) (lf 14967070875) (lf 114248139091603012690067514)) (node (node (lf 18143619751945) (lf 131955623329876) (lf 18143619751945) (lf 18143619751945)) (lf 96111964126363120197550110) (lf 53332690051105) (lf 3211553)) (node (lf 35736342700049) (lf 468414498119122952) (lf 66528037642313) (lf 3252619))) (node (node (node (lf 13221798021) (lf 105564659515436) (lf 13221798021) (lf 13221798021)) (lf 7315234853) (lf 6107619411) (lf 9372022478413690945710)) (node (node (lf 5570224147) (lf 14228676692) (lf 5570224147) (lf 5570224147)) (lf 34638307581975) (lf 105181121531399715726917660) (lf 140203773386943)) (node (node (lf 119857371906203) (lf 139653010145376) (lf 119857371906203) (lf 119857371906203)) (lf 35738289045536) (lf 9445746397716005191840) (lf 3244349)) (node (lf 123705863938193) (lf 647245) (lf 7449960491) (lf 1597447))) (node (node (node (lf 110511187435657) (lf 105565330604086) (lf 110511187435657) (lf 110511187435657)) (lf 4228243495) (lf 1761367) (lf 141303419363537)) (node (node (lf 46731190509573) (lf 17047249022) (lf 46731190509573) (lf 46731190509573)) (lf 4501284809600976371738) (lf 139103053717661) (lf 141303419248833)) (node (lf 990879889489035404) (lf 55530505183301) (lf 57731139018789) (lf 3293511)) (node (lf 55528357404707) (lf 5436448837) (lf 62129722466349) (lf 15436144742))) (node (node (node (lf 385055) (lf 548922) (lf 385055) (lf 385055)) (lf 11215908654132681342992) (lf 119311441666201) (lf 2072825)) (node (node (lf 47832447000599) (lf 15033172047) (lf 47832447000599) (lf 47832447000599)) (lf 8388976669) (lf 105785658223678075989245982) (lf 3162383)) (node (lf 10671579287) (lf 8412634141899923931268) (lf 130857454854342) (lf 3277149)) (node (lf 56628540137507) (lf 647239) (lf 132507057627309) (lf 109961363914776)))) (node (node (node (node (lf 873787397950718084) (lf 13892812828) (lf 873787397950718084) (lf 873787397950718084)) (lf 10994736881380318609451) (lf 132505178579089) (lf 110621361574202983892762670)) (node (node (lf 5436219409) (lf 117660629778496) (lf 5436219409) (lf 5436219409)) (lf 417827) (lf 68725987057755) (lf 68727664902236)) (node (node (lf 17593863929864) (lf 123159664394326) (lf 17593863929864) (lf 17593863929864)) (lf 106115691372703) (lf 53332622934048) (lf 3211559)) (node (lf 87045020344130017658339344) (lf 119311039013063) (lf 16175145191) (lf 10200743943))) (node (node (node (lf 319495) (lf 11543371820) (lf 319495) (lf 319495)) (lf 792728653582860428) (lf 1744981) (lf 62129856716849)) (node (node (lf 10403111059) (lf 15033983072) (lf 10403111059) (lf 10403111059)) (lf 34088551759894) (lf 123709890977949) (lf 1153061708313116862)) (node (node (lf 51129505521691) (lf 138553766936676) (lf 51129505521691) (lf 51129505521691)) (lf 17248559281) (lf 6913040483) (lf 3211583)) (node (lf 123708011454609) (lf 876623) (lf 16040943787) (lf 13422878792))) (node (node (node (lf 9887797121271134789636) (lf 12214460470) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 16040468655) (lf 51682885648406) (lf 9445818464107210014896)) (node (node (lf 117108525670547) (lf 117661166649416) (lf 117108525670547) (lf 117108525670547)) (lf 1024059) (lf 9298167940976811344028) (lf 3227907)) (node (lf 4228128799) (lf 55530236715013) (lf 468429893160960036) (lf 3244363)) (node (lf 55528357404677) (lf 7315497029) (lf 110016824881924623630434348) (lf 16644104312))) (node (node (node (lf 1187975) (lf 1695802) (lf 1187975) (lf 1187975)) (lf 132503030849709) (lf 9150593986187843240136) (lf 1876181)) (node (node (lf 84023517438318590189256710) (lf 16107044943) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 35738356211759) (lf 140202833862871) (lf 3293455)) (node (lf 14966579351) (lf 98530627489893313900199942) (lf 1071984270166769830) (lf 3277151)) (node (lf 11745419427) (lf 1695943) (lf 139104127393965) (lf 117657945423896))))) (node (node (node (node (node (lf 548899) (lf 136349643374616) (lf 548899) (lf 548899)) (lf 8486322024707295297670) (lf 62127843418185) (lf 1957999)) (node (node (lf 1433759) (lf 15435874362) (lf 1433759) (lf 1433759)) (lf 11879686289) (lf 1794139) (lf 8389615707)) (node (node (lf 118208171532435) (lf 16913129596) (lf 118208171532435) (lf 118208171532435)) (lf 34638576148527) (lf 140202699612319) (lf 3326231)) (node (lf 53328528793629) (lf 8486430125394151096454) (lf 57731273498697) (lf 3178861))) (node (node (node (lf 4630683653) (lf 126454307012636) (lf 4630683653) (lf 4630683653)) (lf 1053937981860438178) (lf 8855446076609906966728) (lf 132507192058031)) (node (node (lf 11879587985) (lf 136352327729216) (lf 11879587985) (lf 11879587985)) (lf 3959840803) (lf 68725987057749) (lf 69827243532351)) (node (node (lf 10404224882845128286226) (lf 138552827412566) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 140200551833759) (lf 123710025212065) (lf 3244331)) (node (lf 123705863954589) (lf 119311039013001) (lf 16175145161) (lf 11543830572))) (node (node (node (lf 1630343) (lf 125355869110316) (lf 1630343) (lf 1630343)) (lf 1433647) (lf 50583239802948) (lf 508967238012370992)) (node (node (lf 46731190509587) (lf 16107044931) (lf 46731190509587) (lf 46731190509587)) (lf 1581209) (lf 139103322218709) (lf 141304358969537)) (node (node (lf 121506572230797) (lf 139653412798566) (lf 121506572230797) (lf 121506572230797)) (lf 581699) (lf 106993846205060452603936802) (lf 3195205)) (node (lf 6644097059) (lf 1925325) (lf 62129722712109) (lf 14362001415))) (node (node (node (lf 918820095555379332) (lf 125356540198966) (lf 918820095555379332) (lf 918820095555379332)) (lf 16040583343) (lf 122060287959190) (lf 1007715)) (node (node (lf 954848892909928580) (lf 136352864600136) (lf 954848892909928580) (lf 954848892909928580)) (lf 1024065) (lf 69825498701915) (lf 3326211)) (node (lf 6375596055) (lf 97926681079912863791333380) (lf 57731273252903) (lf 3342673)) (node (lf 11611185285) (lf 14027432077) (lf 130307900350637) (lf 85772107743256)))) (node (node (node (node (lf 1335429) (lf 100066027552796) (lf 1335429) (lf 1335429)) (lf 1908901) (lf 53331750363153) (lf 69826572574823)) (node (node (lf 2214731789) (lf 17046683706) (lf 2214731789) (lf 2214731789)) (lf 132503030833297) (lf 4501428942933745877018) (lf 8523833403)) (node (node (lf 18143619768341) (lf 123159530176596) (lf 18143619768341) (lf 18143619768341)) (lf 69823216705567) (lf 9371950412022486253726) (lf 3277083)) (node (lf 18143888220177) (lf 40136939708425) (lf 66528037642341) (lf 3285391))) (node (node (node (lf 10000375941) (lf 139648446742556) (lf 10000375941) (lf 10000375941)) (lf 3288703013) (lf 5839167571) (lf 140203773452463)) (node (node (lf 1543675923) (lf 13423370312) (lf 1543675923) (lf 1543675923)) (lf 3355738132) (lf 68725718556749) (lf 69827176415294)) (node (node (lf 87421711769747) (lf 131956428636256) (lf 87421711769747) (lf 87421711769747)) (lf 4362592305) (lf 123709622460577) (lf 3326257)) (node (lf 106113677893785) (lf 8560262138234951729288) (lf 8255283307) (lf 1105978))) (node (node (node (lf 9739988966106397196292) (lf 138550008840236) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 7449485359) (lf 50583239688212) (lf 132507192107217)) (node (node (lf 1677893637) (lf 16912449603) (lf 1677893637) (lf 1677893637)) (lf 4228341803) (lf 139103322218653) (lf 141304224686305)) (node (node (lf 990879889489084564) (lf 138555109113976) (lf 990879889489084564) (lf 990879889489084564)) (lf 1630403) (lf 59930162520101) (lf 3211591)) (node (lf 93469629776035) (lf 1925339) (lf 62129722662989) (lf 15301640199))) (node (node (node (lf 385041) (lf 138550679928886) (lf 385041) (lf 385041)) (lf 62126769446957) (lf 119311441764553) (lf 811059)) (node (node (lf 30238247673875) (lf 14228774996) (lf 30238247673875) (lf 30238247673875)) (lf 368669) (lf 69825364451415) (lf 3227913)) (node (lf 10805829783) (lf 125907571875973) (lf 468430992672604198) (lf 3178845)) (node (lf 1026915284114751620) (lf 15906611405) (lf 132507057823917) (lf 105563317338136)))) (node (node (node (node (lf 1335443) (lf 13087506460) (lf 1335443) (lf 1335443)) (lf 1400875) (lf 101553901283135817486237712) (lf 69826438324271)) (node (node (lf 5435957257) (lf 12885549120) (lf 5435957257) (lf 5435957257)) (lf 132504104607889) (lf 122060556427418) (lf 2072701)) (node (node (lf 17593863946260) (lf 136353669906516) (lf 17593863946260) (lf 17593863946260)) (lf 96114251527134608856825886) (lf 53332689952801) (lf 3277089)) (node (lf 53328528744465) (lf 468418346611163144) (lf 128108608659657) (lf 3187075))) (node (node (node (lf 1105927) (lf 11543273516) (lf 1105927) (lf 1105927)) (lf 130303739125901) (lf 5839151123) (lf 1974385)) (node (node (lf 3025491222364862709779) (lf 14362001475) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 34088551858214) (lf 105181121517887267174711324) (lf 140754603065566)) (node (node (lf 119857371898002) (lf 126459138850916) (lf 119857371898002) (lf 119857371898002)) (lf 12953575601) (lf 9445746397716005126304) (lf 3277117)) (node (lf 123708011454621) (lf 745549) (lf 4501501009324950700074) (lf 1105987))) (node (node (node (lf 13490069641) (lf 12214362166) (lf 13490069641) (lf 13490069641)) (lf 7449468967) (lf 52232641470535) (lf 132507057856721)) (node (node (lf 5704491029) (lf 13422420040) (lf 5704491029) (lf 5704491029)) (lf 532539) (lf 139103053652125) (lf 3162371)) (node (lf 1302559) (lf 42336097181701) (lf 59930162274341) (lf 3342663)) (node (lf 6778298403) (lf 6241787981) (lf 68726792429645) (lf 16107044871))) (node (node (node (lf 647199) (lf 1597498) (lf 647199) (lf 647199)) (lf 11216124826914795126800) (lf 123709622493385) (lf 2040021)) (node (node (lf 30238650327059) (lf 15301640271) (lf 30238650327059) (lf 30238650327059)) (lf 11658900736126495326236) (lf 123710025195735) (lf 3211535)) (node (lf 12819095707) (lf 8412670172895966150788) (lf 130857454854310) (lf 3162463)) (node (lf 56628540203047) (lf 778319) (lf 139104127590605) (lf 10201194520)))) (node (node (node (node (lf 1409359877) (lf 116558702215196) (lf 1409359877) (lf 1409359877)) (lf 96218878664867) (lf 132506252353737) (lf 132507192090855)) (node (node (lf 2951695242168969035784) (lf 123158187999296) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 417811) (lf 53332555816989) (lf 16980484317)) (node (node (lf 10268893333) (lf 125358687682646) (lf 10268893333) (lf 10268893333)) (lf 140200686117047) (lf 53332622835744) (lf 3227943)) (node (lf 87046200935750735069642768) (lf 128107668906183) (lf 15638257865) (lf 10201653272))) (node (node (node (lf 581639) (lf 13892943916) (lf 581639) (lf 581639)) (lf 1062946280693907620) (lf 51132995625029) (lf 62129722499121)) (node (node (lf 84672462880915) (lf 15301640259) (lf 84672462880915) (lf 84672462880915)) (lf 104465886920854) (lf 139103053766869) (lf 140203706269886)) (node (node (lf 6241361947) (lf 139653278580836) (lf 6241361947) (lf 6241361947)) (lf 17248559265) (lf 7181475939) (lf 3277119)) (node (lf 8264866511433774596240) (lf 12175328519692063703106) (lf 130857723322538) (lf 1105999))) (node (node (node (lf 95117487743109) (lf 13893025846) (lf 95117487743109) (lf 95117487743109)) (lf 11745452199) (lf 47834259308566) (lf 8892402629997261095088)) (node (node (lf 86321931657349) (lf 123158724870216) (lf 86321931657349) (lf 86321931657349)) (lf 3959791645) (lf 9298154428528259072156) (lf 3252619)) (node (lf 6375612447) (lf 55531042086981) (lf 486444291670442020) (lf 3260747)) (node (lf 6778298373) (lf 7315628109) (lf 132507057873125) (lf 16912449543))) (node (node (node (lf 1302673) (lf 14227767354) (lf 1302673) (lf 1302673)) (lf 12953460911) (lf 9150593986187843240088) (lf 138555109966036)) (node (node (lf 84023517546408279781031942) (lf 16107823216) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 35738356211743) (lf 123710025162911) (lf 3326223)) (node (lf 14966841503) (lf 98531217785703672605851654) (lf 130857387475110) (lf 3293535)) (node (lf 15503515811) (lf 1827023) (lf 9298240007368016167116) (lf 123155503644696))))))
set_option maxRecDepth 524288 in
private def p2451640 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2afe17c89c305320ae416e80eb0fda22244478a450d06220435689b5157b183c443452d853211c4296834105f20b743f68abb948a220255cc3fb07fa23fc3fc80d30892113c334842f06a21a7447985cd08e223e42d283a8956f084c1d544df8842015c26f49d78d9a275a554c2f305ba20421e4cab307911d662e98759077d0f2624c82dd155216042d283c8956b0b744194ab3858e29ba558c31703db07b403d46fb8f1e1bea557c2dd0f5d2ab616385a715512aae06981d114912aa624c82dd0fda214c06989af0892113c0e8866906a21a742e085570ac62212553c4990182052c524844903a219a412285c10d392a962748a788793220c429854d11090f061e083c909b12a8e441888f09d22202549c299056d2a3e5478a9289bf02b41f8806109bd0dde1a68376954321dc4bd8810953f166c3128662953b060c1a04a9b80ae02b254cc527037a1e1c4e186290d7909ee4e1808904f60d02534c3510ac51a660bd80be8a9b0a642a689af089e11242ab86690d391536156844314d2111c34c854d0ce5110e33684430ab92a5e2e08562952b07a42b143e987d20fbc2b14a938cc619941f785b907a10c76248846286370c7418d8088952313f42314a8f869a0d3c1d449a581ae1f9a148c29113492a36192832701112a2e06b8a32951310041fd8662950f10bc22f4a8587860f2c26c44e1881a192226ec4e1078a1372541c7af01112a0607584e308cd089e2de822694ff0d642ca899894fb0804313857694f710d4272845a94f31a0c3574a7780c206b40aa4a758f2e1b5c00447498f2a1d22539c24b0c8529c606980d7033929ae2178a6a94df0b7443945978b2e15d2536c0f514c129ae0698a528ddf1e543774a69894e294c533c69d055a284a532c37908b5298e31285748ec71d8c1df4a6185320aea52fc67b12352976207839694b7034c08e4a5986b2112a52bc059075d29562c5835b14aa15bc2b581f50c1225aa52ac5430a8a25aa529c4a7089129461c18574949f19a42244a4d81e603bc4bb4a2b86b228aa525c40d0731292615786710891291e271846a948b03d415c4a4386f615ba520c28b04f60222395c2750e5601ea51fc1910a4128f637b807a94770dec51cc53d0ad505e60bc8136946f17f450b4a358cda156a519c42f089128c62068520945f1d741df4a2d885e111a515c53d0ab128a628a81168b230d642c88560944f066408b4a2581ae287a511c359133326642ae4a2186b2268250fc4a9143b0d642274a1b81a6112a50cc2930cc91d7e3ba86e3877e1b8c3af4a1780ca091250ac25f039a08a2509c6670ab528462068396941f0e0c2cb857a941b00ec01e82ba941701ec18c81ed8df61e3c39f40a782e6029c04441e583da079400e4a098c42281e2f0865a940b187c2ba4a0389ee118a500c4f90d6d0a06140808893ff169c33249fd852e0a0c04449fb884602223acc3670eb21e5c3a246d98db21d641df49f98ce610fc2ac49f78a7a156a4fac2b9056e03e40fb81f512ed27ce3cc86da93e309cc4f7c4130c9127b61c4859f070927ae04a8093066927a62d685b10ab1279e0bc84950a192796217845c872b0e5404b839293c714f42b649e18cd61aba4efc30b05712776307864093b70e0c23549d98eb60efa4ebc5010d7527562cf88a293a7214c16c883093a31b0c4e7c4fd0d75273627486ae9397133c0d8841f08f614ea4e4c67b1059271e17189c585ae20ca4e1c321064602224e0c4a70a4126fe24c8520937b0b9c40449bb85c60b9c42749b9851217cc33249b78c4a1ae23a9c78f0ea526d61c184689367189c32f49b1935a22820fec1e304f207f410a49af85320aba4d6c53d0b0a15724d5c31f0d7126a600e89a7869a0d3c1d749a584fe022216fc2f505be22324d1c3b1075e0f841bb49a1885e112a4cfc5ef051a107c36a8664933b0e0c2bd499b8e021c2e3cc870a933319b42254997932e0a1414488a4932f20d4149884a932b0a144c9c1e90b4a08524c8c4a9089d1c963cc8724916b22d400e498f8f8a23bc044498d90ee1ebc00e498b8d86227a4c4c2930cb9261e1498662930b0c2c35746118c2218244c1c07b077e1bdc4c0c7990eb525fe2cc8576817b05d405e810892fb080c2bd497b899a12f41e849798092046a4afc07b00a21bd43cb86ea91bb018412246ff8eae1ba603d86e90dfd17762ee887891b307341034787835606f404445dd8bba0b7447441cb848a090c0e582288bbb1aec2ee885b063e225436fc2d710f1177635d867511ce19e447086b70c4a238c17c867b11b61ef446c88af070e188431b82990bba23744b8846a8bbb0a642c2853d05f21a5c46c88af115a1eec21782b9056e19cc07c81f50dbe17042d785dd055e035c350895f103117760ed81df0aae002422386d707be1b643c385dc8dbf235c45687bb0ab615640ef835f00121b7436f875d10f21a4434983be92ef002403d86db0f321bda4bac00912e71b7c36e497181d60ae24b7c07f01020ca24b6c35f12d700241df86dd0f2a1d72373c0090dd21b9a4b4c2890cb91cae37a87970e55259e0db834092cb18a435c43cd879a00724b1c66f056d258607a845e92bf130c26b83d092bb07dc308856c92b703ec27582ff12b3117433882b8895b1024256852092af255c49b85891271255e2c7858512812556433858f10d5) (q (ReplayFast.packedGroup 6 0x29fa4f3c6d51531269e1fc8ac49347269c4d1495f8072257a4efc5991529267e3608a08930316144fb48d9869e27b243bc2a113bd1d6e2d0899e83f300f40fc41fb807a07ea21dc3490875151e1a585468c370fe430d441787e6105a1b3c34506cd18661fc86188c3b0fe430e44f587ee13d2279c3f709e50da61a2836886cb0d141b2405180720142029c03900a5013e01c804e870300fc1c0437f807e0dfa1bec03f06f910561f9841481ff00ec07f40fd807603f2215c59d14f9029e1ff80a686e70d341b9405b8082016a1fdc3fb085510a61fd8428885b0fec216442787f6109a084c0430211042e021810a8df7097c46c4631880218c2103c045040d14361ff850c86eb0d341ba4633880218ca287c3ff0a1d142e1ff850a87130d3c1c44385869e0e1231ac4010c690e1e1a78386844f098c11346f787fe279a05ec043017906060c08aa88b2f183c4f144a1910e163443c433b885e03d422e43158706295a134c705046f1bec03d41fd801227cc38041ed8c0e1afa0c0caa1030107960f6831483032b845578a17156629bc1e0833b05ba0a6453783410d9a283456f8adb0daa2b742888ab3078210f434b887510f61fb406989af03a22af4032806100c62b2418881810c0e182c307888703fa07942e6869b110a113c2cc8a6883cb034c4d781d110f621d414c8adb0d06283452a84a1095e0efc3ad87990dee01ec0f288790b3e21dc2b183510b2e26841c1888083fb144414c8adb10ea21ec3f680d3135e2b24188806300c21a0c50685c1046e295425084af077e1d6c3cc86f700f6079443c8269011207f443bc8850b1e26020fec59f10ee2b1c27d81fc84d30804134498193f219b42a88a1a83cb1654208804d0c92026452d418190f621d4341851104561aac271818115ca174c2e2869b089228cc21884f3077e26043bc418190ee16042ca85890b1e21e4443888503fa0f44563823f03ca0884111814f0112007405c818083fb1fb424b8877026604c400e808903fa07fc0248a0f02322b3607a88809593034c3418299141a0adc15c86ad14f229140e180ef04ae183c0fd8ac90e3a113c3cc80290db71b6c0044abd90f608ac0a88155048a08f405d85c10b760394007802b0452091c043825f026e08541e285810bfe2b942cc8abc867710f419d89c306460c84030815102aa02ec09b80e5079e003c0f38ae286770be434b833b159e2b34032806105320adc56f81f114f2138c29a853708560e941d38993042a074456889ae959f0a64340843d056e2b7c34186ad14f2138c29a8537083e120422a82dd07f2181c14c8adb141a144443a87ed10f2034c4d78ac9089e29541ac85c1159d2b963218641013a1caa50bcab307821a0421e82dd10ee1fb444180d3094e1c64529844f03a219a4217835115a622042e08557142e091411f888500c2018c0f28563029e16642d280e5090a0e1c05c846895c708a411e4acf959e1972570c2dd10f92b5e30786ac83cb079456b808895bf0b744474add85ba222256dc3130572059c53c41e5826204bc1e8801d03ca2b66111823e95af088410f83d10266007256ac4e30d7d2b4e253869c95a30b744478889110a17342c78a55088a1582566c15102aa2b340bb80bb065604dc13083c5079e0f2c11e81e50bfd2b3e2d18884959b0544121817704c20caa38cc4a714911b5e00481e10dae1e5c38c4acb89fa107c23885309593095c0e184a1095e13cc3bd87790f2a1e6438f875b077e18540fd427d851e09f404441cf8446073a563c5fb0bce0f424b9c129001225cc3864ac5877e18643ad87990f152b0e271846295830fbc1f88242954f18a43304aa1858229ba541c87d15052956341869c92f7074411f43c194de0b041e0475d87c60fbc330473d81a6292236ec5ef0ac50f0617883c115690f262d1866487832abc24c8ab307920f04537897b05ba0bcc3f3881901a62924224844f03a219a41a883590d3a20942e085630dba168c41446dd8932034c52481d1089e0d441ac88250b82158c2c08353089210c4219866d0052206c40a87a1053217141df875d0eb616643ca8799104e1b7439e895d14aa00241c781f514b6046415b856d02b6183c18b497b8272126416e887d0f5e21dc3f68aa101a6292422481d10cd210bc34e88810b820a14553823f048a08841118061028e018c4bd4a8581d611aa4ebc4f109de260a2a6c9d704f51376221844687830f041788ab4878329bc142849907920b7443c888310a615344428697087a13741e08a850d022acc3f680d3149211240e886690d3a170450b84d909220b743f680d3089e0d4452481d1089219a434e85c10ac610bc440843d090a1ebc2cc838708c51c4e389807a957f146c1c6845a8a9b164c2a64aad8f92138c232497b803a022408380be833b01ec0ce87138dea1e5c38947598bde2a5226fc6070cb90f261788499071629bc55683c9058e137c41b883d107220fc42587e901a62afc4bd85ab149211242278669086200a434e85cd0eb1137e24c84df157f0bcc3f3882901a62924224844f03a219a41a8869d0b821734560882489bf137c557c2dd10a5137e1428aaf09bd2ae6040807f065514b6069880a89bf06dc25e8499087a1a5c26f8ab90a5a2afc4b386cd05ba1fb4444888f01a61a0c524844f0d3a07441a885c10b9a2214560c5a50ac5) (ReplayFast.packedGroup 6 0x3a25d9c2670c612ec60c88116972f2e5c35b4baf90a61a244374bad83be0aba5d5c021055d0a0614a828097531a3c4464ba785320c0415c4ba596ae15625d1c37d17431d445174b9f8b8625aa5cec66b0d590a8e15182a50db52e6e31686b897330c043574b978c0e15aa5cac4e90d552e4e2278af106a6260a5c8c5590cda111a5c7c0d30891153636689c30a992e362098197138116c62d886728c231924321841308121842184c309060e1b925c5c2f11065237646f838312390a2e14588dc971310cc2254b8786f20e5a5c2c885141e21e25c1c06102a920e60ad81670a390a9e153883885530aa45c0c4330ce52dfe2a8867296fb14fc2ac4b7b854203cc5af4b798c421ada5bbca2f0a8225d25b2c4fd16c92dd6146818096071dac5a88b0313052dce15085da8f130c2c35645db86160b521dfc5db077e1e2230bc6170d591d7e30586ac89671d7c2594b718ba61a725b7c3f307ee146a5b6c349068a111a5b5ca0d0f512da61f983f90c812d9e5758b1b13052d96238853496c7013408e4b618c1215aa5afc30905712c065798b0116bb173c3b54b5b818a03b408b4b598f1618725abc5cf0b86155c3b186e70866031422548ef920e006c00880190f891fce47787f291f317dc47c4a1793b217c445248ff8be617f400e45f78bd617dc00ec8ff0036004400c801c91f324e447c85f10036004450b4b378be62cda5aac84b0bd6211a5a9c26b06812d46189831114792d3e0c58b4d82ca045a5a5c1930a412a863248aa1082628f25a4cb1308922d1e5938b248c1b1b6c4ba8a3d0c1a28ba5a2cb090542215a5a1c49b0a392d0601d803902352cfe36286d31269262e4c588aa967b1b0c360892e96770fcc1fc864696730f5c1ea844e966f17e449c4b3580121ce2599c7630db21b9c3a28b31854e20e41b34b2f87e60fdc28f4b2d87ba113a595c9090d8a225a594c409094a146a593c44907b6112a592c6e30eea12d23b7cb130dea08dc3b7877d09e610bc4d0844907b612d2591c6db0e392c8636986d1125d2c7e0a18448963b2c4c2794b1b86920d142254b19963222ac36088a496331b14368894c962f19e449f4b158d1e2c345768116831306240b38116962710c42448448962313a407f448f8862126c273848e961f10bc21981fd83fa03fa576c68f02ce2bb2586c15d02be1aba0d0c71303412c2e1fc83f70d552c261a4834b0ce52c1e34784ed15d92a86324864308122a82582c68f061a2c0e30986ac96032bcc2b0835f0ed52bfe303857695fb173c5174afb8eae0e0257cc60f0d552bde05d80e495eb147c31e86b095e7170c29f855a95e310c424d844895df182c2e1864295db0c3c35747f380221fca4ecc89913b122f600888bc95d700ec01c811895d3105c36c876495cf173c3244ae58b7218c23cdc85f0036004400c879a95c70334254844895b71a3c4e64ad18d1e2b5a567c25d0c612b261ac855c958f1b9c562c49b094a1d8a55ec6b90b82181c3214ab38d6e099c35d4405881e10145344aa18c161daa54cc37907252a56372875106fd230600888c0951f19e449d4a8982ee05fc24b4a7f8be61a823dac0110f6929f62e086a094d3139c276898294af10cc07780b6949b20fc42585f1119300444644a1780321e12504c4330891276600d801900221e624cdc5d10b21236603d87910c312356204898291a3138c1bc8464919b0024394821a9193006400d877e918b02cc094899b01f9230600d8019131922f600d80190f1d1fce00d87f29173291419d82f909c61aea45ac48d12e51ed600d80190f691bfe1fa86ff070122c60f882bb01d6082c09147718dd21e0a1a1c3430ee225da457c29d053e25d2449c53f0ce5216627384e90ec61b8c37c86e710731504339481785320ae23f9c0190f4500763ec801c8f9b1f3441c47c58fc2205a3e0c79f0fe51ed63ee87b48f371eac3cd47998f661e623d1c7c511691e5e3e487968f2b1f543ca478f8f461e3a3c2c7d10f091e063f287808eff1e9c3bf47778f7a1dda3dcc3fd11b10f463e083d08ee31efc3b84743806e1d0a1a7c047069d0d0e3db83428df7011437d438987fa0e221c2c3fd07090e1e1fe838687030fd41c0437f87ea0dfa1bec3f506f90e061a3838086ff0d1c1bf437d868e0df21e8c7b907a1006e00d83d0802300441e8401980320f4200ec8c9003920e645e801c902f234400e47f38fe600723dac8cd00391e6e42c801c8f33224c00e4797917200723cac8c500391e3e40b801c8f0b230400e478191aa00723bfc83900391dde457801c8ee322c400e47438f6a00721e5c3cb00390d3e1a7801c86870d0c00e43c3878600721a6c34d00391d063a187408e771d0c39d472f8e861cba391c7430e451c463a187108e0f1d0c38346f38e861bca378c7430de10efe3c083be80f71e0403d40098f0200223a6c7810e991db63c0877e8eab1e043aa46e18f1e1b823a5c78f0e95151e3ca854688771e5421d471f8f2a1c7a381c7950e051d463ca87508ed71e644ec46db8f321b6a3b4c7990ee11d1e3cc87468e671e6439946f58f2e1bd2384c7970e111d863cb87768d2b1e6c34a45478f0a151a21dc76908751bf63b6843a8df31dac21d43bf8ec20efa03dc6fd00f51bd637a807a8dcb1be403d40098dca0022370c6e1001127e65448a8e93e700ec52649ed81a6))) (q (ReplayFast.packedGroup 6 0x21ca5bbc40d0a352a7e29f8b76830b1b2c54f862508462fd20a2c14505e622320a2cbf3111605142c085930b1e21e4444841f0f5e06120a2cb85028a1fb25c2c2e513db0b1c439418585de20ca0a2c2e510e61b4c0658b8503b6075c0ef88330cf621fc4f682e510e619ec43f80cb030a051444049ed90fa1eb443a887b0932132c25d8449089e2304219843106be2f720a2c2e510e61b4c33d887f17e6222c43e87ad10ea21ec3508a7f0bfa17a444488c113da13dc43c8471028a280c447837907062f4c4434b85855e19ec337867110fe156c2248ab98b8226de24c86a089bf2ffc4db89fd0642137a551ca750e8a0d92532c62f06421ae24fdc24f049615b24e7c59d14c51ebe36789b88eb7075c4ba464d83661d6a250c61f14a1105630f8576874f16045f9888b094222341d38415110a163c2c98585111221e4443867b085621fc17289c7102217cc144864d0c3e197452885750d9e1b044408aa306f22f12326c2890be621f43d781cb0f0e019403086a1118202243608131111e125c32684e30a0a2f0c4408a650af51e1e43e84c318091936334842f11020e0c528857b0c0e080c356830110a51056250867911190e9e250888d17e6222c1d388870b0a15321d3c4a1111a0e9c0f882010406214c14c8a9305760be42a68873111a2fcc445887d0f5e1eb443a858f11121b4414983410f0e0b1c44187ed01de105433d887e882b0a6406989af175a076c0eb855514ea264439882f6874f21cc250888d074e20cc17788110c9a19e420a81db110919365f9888b0da222242fcc58f0a9910562c08bf3111617e433c8879110a163c4448293082a19343318a9f0c4e2a0c0d989b386820b0455c464d90fa1ebc211842b0111105616387ed034a0d0416082f902f6214c40b89af01ea034c440887f08de26d21d3c873094222342c08bf3111621f414283a703d2079c442858f0b26222443c86d10be626e420c8423082a197430f86271182072c2618066874f21cc142822b094222342c087ad10f6085416082c70092214c3f68299074e0aec15c811b0232095417c818302ba032c1a082f70da61cdc4418197046d0e9e2c08285058e1fb41608853042a03ac07a88810c9a222436889b90bf221e41d389b48c9b2fcc44585950b1e2e12250cbf3111621f43d784a10c9a22242c78589110a221c173887305e220cc142867d10fe2aa40c08183034a06cc0d780890fda080452d804913251d6e0d280888c9b2f94250858117e6222c3ad88850b0a221c5c5829310fa1ebc32689cf110627ec2118bf5111e26cc528888097eb1b2c4e186b893671a0c27489b293f70a4c4e788830cc61b2c447868314a2220455189b3858e0b043f68bf510a51936149832d17e6222c3d786070c3e189c312888f0d061aac35684e305f226cc60586d50c9a2a8c0e58383181a06044fd4c0d90fa1ebc050808902de11aa605c4e3111e21f43d78665068217043c38a5511062a8c253838313f7118c237887e9367138c312862710fa1ebc32a841f08460d04551808902de276a3adc4a10b021d6c14982f1106617bc0f489b30dba08fc2de82630c6a08a436581cd0cca0e844c949b3852617bc0f4865f0dba08fc1d0821505821bea3adc32d17e6222c43e87af17160a343ad85ef110619f443f8aa90302129c0c181a50366148404484031365273e36a841f0cc512865f9888b10f212842c98595110a2224173887305262e2c3b2c5ef03d2277c12280330cfa0fb41b945f997e6222c2c9854d8cf2221226fca9f17fe27ea20acbf311161a8453f85f91112163c44241859466050c08b80f50582214a0a2c87d0f5e0bbc0a288330a6e10842a6414590fa1ebc0c1878703760b0419087ed10a6273c44080f50196045a09ec2e510e60a1414c8bf3111619ec43f80cd0f5a21d443d8bad135e07440eb808d111229fc2f98499047e112422782170cd219b4219843106b20d7c2ab86e70ec621e4096c5b70b4e137a046c0cd135e075c14c8bad0b1e27b409e8a750dc21bac3b2870f18161124227843106be155c0468191031e061420a860d0c81023608e811700a203cc046812d0289302e0668143094604745ab8c0980a2301e04a80970c9104f6066843301de295c224813d022d301626b88c09807008c1b44c0189fa1b2435b4bff8c4a1adc0bf86b897fb025c049851e97f704c424b4bf98b4e198a5fbc05707592fce33a8bf311192fd607a845d08c22e5433883790c0e0aec0f885690af2221a5f9c2c917c92fc61bd846097df03d41bd845f0ce20aea5f6c4a70a392fae2bd8be983e22a4a5f3c5cd15a52f96173887297c713ac2728982972f138c5cb4be186b221e25efc6130c16260a5eec5ab12d52f6e206858b13b92f660f38063048a2f5e11e85bb04512f562c5837b072d2f4e2c1860f1471165e2c185969477183c51d4ba58cce1a724f6c59506b227b40eb8a1b0cda10c45d24bd188d2118c0be80b902112f3e28b8646979b2b5c333856a979718f446a868b0d592f26010811c978f103428f4bbb8d162eea5e2c42f08b52f0e0f8820310a60c045e0c9e1056d2efe181826d06692bf62e18afc977b183c56b86b10d1629a25ddc68d13052ee60758464976f19b42b54bb58d1a1aaa46ac41311a92b9607a8a450ce2117212ec6650cb6097431a40e986422b92071c0e3001a) (q (ReplayFast.packedGroup 6 0xf545d044dd86b2137450e4cd7831a147266ac2030b3a15ea669c6791289332e66586ba99a319e44334ccf83b62112662c01100363312666c67b122d332e284808892d316744b44cc9909a17d42f187b4998f140c35b4c9f993e20aa44cc59908ea0e0c02c8a0f136a0ebc0ff81011131331600c87c09987004400c801b0f09330632d80ab8156197202ac055011130960f8837918492a462388a90997f1b0c35b47b98afe1ee42bb4cbd8bd21ed265dccb917cb0b745f24cb9995e22a265bcca105ca0b5c4084cb5924e0b744404cb3923232c616e887e995f0b5c4464cad8026002c00a87e105ce1e62655c2e7123132a616b898c994f226c652c2d710fd328e26184d70f35328643982db1025234607588d0993f130c26b87b4993b19ec45444d189a224e42c988e49937167c2bd44d18b2a163c47044c1887a13442604c998cf6251264bc67912a53256238853895230e0c54847978022006400d879699270064008801b0f99324620b851a991f006400d80110f2930063128c00991b006c3bb4a17914a178450b4b4b8be2106432d4ae18086011c2344a8d921e133c40f4a858cf223a2520c16502350ff6290848909e90a461fe829084f70ff413d418587fa0612326c3fd0c99137e1fe84de85030ff4140401187fa004200cc3fd003127f61fe8a4080370ff400d431b87fa0c6a4f3c3fd1519270e1fe89c293770ff44f3427d87fa09f2483c3fd13f902261fe8088892705340aa8493026d23ce1fe864d04f500b64dd88a905e220d2015c1e7042a00b4015845291330dbc1a644bf879e12fc260487d9206213c2f7894a87af14741eb851e8983246441684d3098223ba268c4d5097e134440e485f84e60cd21fec87d07fa0b5c44c47f988262d2a200c73b05ed0ff61fe887c87ff1b9c3ab43fd8582217c570890707fa0ffc1508401058e1fe452282b9150a23ca63ec2850301242e1bd845a88030ffc20082f9061631f44854b1f89d227920a0c141163d322e2a081c89913133c3504a2781a6289a643c19b0dd131be1508c6e990b0d642b04c8385320c0415b4c818b82076c4c04c7f854a03bc15d4c7d8d8a1af263dc91101a6200263cc3c111352b0e5e98af906f22b0a540ca810d5d31de5b680c90db531d6069880698e70a644364c71848608f42e081d10ab5054e14c8a448143053c0a980a100d131be18582b684f70544030827a98db04f4157414581a62eb40a282ae818b03145044c6b8c72184c290851b032e29a2634c68d09ce1aac31c851a986f274c61b88c918cf2abc4374c6584c208f2631c59318c30d645c24c5f894e113a62ec2930681316e2f086a098b31abc12c86aa98af01ec3c84c37955e21bc36884cf09ae30dc261879b0cf2219c62b81d103b620c4149823f051616f4330865d0b4e10a262bc86f09aa218424c82c70e7a1faa61bc3ef186d3156107865c986f130c60bc5e10f352fce2f685df11dd1c4e389819e97c71a045ec4aff83e22bfa5efc5f50bc623ba5ecc2d711152166584885897970fcc5e54b4996362d22587c347161d1d96144876494770d2451d4a4d818a29325d5c045008e15e242cc3f710b12cce1a28b3296072c2c581463d87e618f25c9cc1717251dbe1fb876e8c232cec3084b4987ee2d22306c3f90c192e8e1a28c36880b0fdc2024b5587f22f7a46ac3f311a92cfe1fb8be2966f03645d549d787ee275a1a1c743068529a61fb8a68961f0fdc5d14aa3868a2a8a52bc00f17b1137e36084de947700ec58745838b0628ea526c2a514ad28ae2c38a2a92cb1b2c4b2448f8d1a123a37fc03f0dfd23fe2fb8a4c8943166c25045f78bd223fa2f2c5e50bed262e59f898a92072cdc5aa48c98da229fa41fc83f1191230643e88c08f6b240c3da47b9808e1ee21c4c04707110e1e023838691172fcc4454c4d921600446264b61886210cc37387570ec60df45b04c538922143a628c0f51761162e206858b0725313e1ae81df0ab93136485801b00321e0231ec63f0c79312e2f486a09893162c1bd8bb68c8b026c04c8644976f2edc22f4a5981a629621cfc46b073e119a4cec2030b3e26725d1c4e909ce2e8a623c5990af5311624c8a1c988719d44a2414583ae05121c2c0470709310626b86a0983b076c2e88c1c987f07fc2bb4c3d8d061ab2564c5870a7a2b2261dc40f03361482521c5870a7a290a61cc40f073130de1aa835d12d530d627489cd0cd2116a619c80905ce1fba618c6830d5530be33a8932985b19d448c4c2b8cea21ba614c2dd05b2213a613c68315ad0fae1f58376984b181c2bc4c2386162b424b2c32112c930865a88a3d183f13b43574c1d8a7a160c2ad4c1b8b9a295260cc53d0b0615b260bc349068a113231ec8d50c7a16da60ac577073e15fa609c0cf00960472608c4f90d75303e0168376981b29bc4544c0b85b6301616e882c917b035c06587fa903b207445e4bf58da2261a5eec9030be217843da457d8b3e0e0c2be4bc38176125a56cc5e315b12e2e527869c970b112c24fc66d0ab105162ab8b570862112a09ec66f0ab50236179888d028a220c172887317e6222c3d6887510f60bbc4198b850fda032c0c881171716214c14c813d135e03bc07a8bad0d8a1b440eb86e112ea223c444808d095a127c517853f0df1127e24f84e70a391be651786f90d1619ca5c5c2e50582) (ReplayFast.packedGroup 6 0xd7c227472d894a1024290471b89da2d52353caf112d503fe07f8cba88fb19c414e829f14b20b3636d86ed00a103fe67081e115fe28e407f8ca705ae0784252849b0fda19e4442847d05620b3223ec199165e034c5138a5b08fa2e2415781d70e5a0c1451d8a1b0e3615445fe86a70ce51cb606982af03ae2e240cc8b2f144e296c4f5871b0cd2307c51d471b94b2286c02885510dda19cc345876a88fb19c414e829f14b2286c1b186db0dda1c04028806d04d32c445fe40ff85c6078457f8a390e5a27d407f82b10602320c5d38ba10e3606643fd8a0908fa19e4134471b8e5a2dbc38d426985322dbc4008b8904d103fe0f0872d05ae1fb443f819914b6289c06980c50e7a2e3c29080211466113c51d8b3901fe0e440eb87010e8e0d9a5e6c0211783075c51d4b998d1a139c3574aff86920d144598a1b0fe12bd61ed8d10947300ec3e18a270f3927d634684e719d61aba0f0c1e119fd27563078bcc934f078c0ff821483c3078467b49638b2627a237ec6e70df9078665d867b03c11b7e57f86ac83c3078465d427785ce1f120f0c675194e09dc69381e117321b7a46cc58514711b7e3d88891112e043454988170dbe13a46718cdd139a03ec35889d5184a15a43458257112a16044518ced0b322b14450872312c61e4e0e181fa8dbf205c0758a930f62224444b810d113a1e4c36f88d90952035c50489af132200a44fa48d985321ec444888970d2e19e44508b8913ea03242198a09158e26bc2a886730d1e1a2c17b873b15891b7e14c81c303ea1b7c45189b511291e4e44e881701d62a4c14c87b11122225c0868d170cf2225445081db171226bc06489f503ea26d4451471b866a1c6c290447d860213a423e8bc08e5b13b466b471b84961cb2134c9f501fa07cc13442779a4e0c041628c8304ee30d4677847d86022f2c15e84e90f2611f44ad8cdd0d62066c1bd82571a3a236213bcd27174e03ac6418301057a078408684550cf2348c23382e30d1e1a2c34684e30d62095c38d8bd910ea1ac45e58ac5134e1cbc643860f066a341413b49a7894a1ac45e58ac5134e321c57a4bd986022f2c6418ba7057a2db4504883901fa27d438281f3046e2e860cd8335013a148238dc0d90e3626ba5c4c0d9175911f618084e919b2337435889e10ad20ada0f0cca71a4e07845c4847d113a33744ea8b99861621ca5c4c7b11122225c14c810d08aa11d444a86df0cf222841ac81d703be2b1c4fa887710e52b1e0648b8893eb1b9c37086db0e0a03f403a806d107230843458ac48dbf229c3d88891112e0abc06c80c90cf222842c9835909ba2b1c2ae41e183c211f41c58d2706020a645068c35179619e44fa89af0e361b7a4fac301179630d41c58299141a036436fccef0f2633644ad819b13e907865ec847508aa349c5d0867917321c6c36f8c83174e08ac086875303c20324219844b06b234023a9c2ad16351c6e0ef8d0083c3070c1808bcb057a1d4c00485930e3607825ccc3011796320c5d3847508aa0a6416b82af01b203245cc887897970fe41fb86b0973308ac08683a70ea60d141a5855d117d1d4e18082bd0ea601d403684ed031a20e45cc8bc7066a1a2c13b872f15891d4e07e87010e0a1c0c36d875303e607d41c086e513d629725d0cba111360b8c4204ba19a4e0a6408689c505c6225c44887b1114e34a423e889d071613a46718cdd13ca03ec07c8bcb1142076c15780d913aa0c4467684a50936111454f89ad0abe0dfc2e58ba093ab13a454986b1184a15a44ea4bcb89d2279407d8ce319ba1ec444b85a5184a0c445e58cec984b13a454986b1184a15a44514d29914e1ec4448889708ea225433c88a103b6164c1ac89af190a157426e80d90192176424d8a9e9a2f229c44888970cf222840ed83591a2d27164e288349a2f164c68b4d27858a2154692c2d710a5348e54088169a4319e4423479389d20c045cc866b0cd21a2c34682b712b6116c358851f04ae15a4205c8d50c32269c3c9840b0dd10dbe1b785629a3f2d545dd86ac9a3b1ac4357861316522eea57acaf50669346e5dd86729a3310bc21980fc941303245044d158bc21fca612ca9319ba30943584bb986f22ee25e5c4a71a292e76125824f173a0ada396c09d00f62f2c3968276806b268c01a83ae990f063464342bd807600f415e437580660dd2563c5410a7e2b1a68bc9ad12c5345633c88a899db1474676851a87ff0ffc1bf4d1386be28b4688c3df0ac11c4e04d87129a0b0264682496386b2158426e855d07be126c333853f0a82258c51786ad04ae1c7c0fd4cd988aa30d466e89cd07ea0dfc345868d19b21d3c252876a91b32e644f086b10d162dac1fc88d89a1f0c0417d88529a1b0d644d64d0b8cf224aa67dc9e519f534262d384230761341e0b2845c9a0b027428f4d0389ce2d0a680c2d7110933fe4558cfd85ae223a67dcbf111b533e61b3844699ef338444f4cf58db61c740fc4cf38cf6244a678c2e7129d33be16b88808d4b199c352856c99db026c0ce4ceb86621472674c347069222dc274845a99cf024c3894c4d89ae3132672c03b007e118202ac04100a9053624981770299338e2548a8a99c30b5c4414cdf811a22123aac7550e4133762748bc4952b0fd454a4c35868e30d445b4cdb807600fc54387c699b313a44e68c35145a146c345868d06fe)))) (q (q (ReplayFast.packedGroup 6 0x23fc3504d2985f2335c4e88ce08ee32f1c02687709a4f104c29047418c8e147c3038ad486330cc45058319082627c43a085210b862b1268fc4030c911dc63b884f48e5316f413186308e2710c422446ef905a1334499463d80f61ca411b877d0dca1bbc08e8af10c7a13d410c8bc70002014231ec2370efa2bc408e8b1b09ea147c5e3895f0046112c334866d0c790a3e20e828f0e2534461fb8d109a3b115466d4d1b82d2341a5a6c15d16990d8647883609a230fd454dcbc511e122de1408a9a8f8f23d40cc8b2e86c322dc3e3898281a303441b04d0f89c60cea10ec21d191533b604a8a5a99cf2c2c341890499b32a7c2ae4ae5899e2b92644ca2700ea0cb466b8cb71773271c26782d711122b963678a7e8edf1ab435782570edd0dce1f68372937b0c0c33c89bc88b319e4181c32d194e01d45728cd7060624e436782e5104a133c53f82e3108d0c0e5dc8cd715ca2f841728c8905c60c0c20f89cb08b22032644c6cf060a164c1ac8c830b821a8424c844f088e0ab42214c8386b2305e2c98c8517c70ab45c243038d9e2064181883a97c301d45dfc2d711112ee666b807515ca201436782e50fce133c53f82e30fd12d76009800b0f81272e36789ca95cb1a8c19681e1144e1fea540c2b7057207dc0fa89f28e2b13a457240b3818602cc08b43058e2a0c14351832d129319ec134430595021c546668a810e2a01d41828948950319d438a485f854229123dcc46b0f5f02f424b471597c633c22a1c5430ad51c4e2fa86648c771a3c54088768bf30dd422944598b4e1eba1a5c1d312d50c1636782e305ca213441583038be6322217dc5f1182d06262c6858511c103fe01f803d0add01d603a80ff01a60b940c440ff99ae1a5c03a86a3087a0cb417c830506060bec68788750f5a21ec06980ff05ca33b4288832f06620e9c0758a5b19d60d2c4438203057d0d2e3078af90c8e025c3b7427390ea1a3c5a2419f868a0d2c45f858f0ab9062603a8aeb163601d40ca8bcb144e144466b86970311015602a83aa80eb335c03a82d70bf101d666b8ce7144e14441728bcb0cf209cc037807504da2c145df8613033e21d444286ad0c861c545778b5c84e7289c6738d091a22335c2888299102e116433c8c8303e22f2c15e82d710ea221c442871304e6217c0b380fb0d5e1ac444086670c0e18ec2be8be10ab11c4e5138ce71a12344428882e50532205c22c82d7110e320c0f88bcb057a0cd468b871319b2191c30387b90afe15f41bc839710f111663078ad113aa1ac422c84e317722202688cd111a49217e03d86e9046e1c843c1870510be34640fd80050386071c07e8d131a352d763468b5c9a2f056c586866b05710d861b0844e82c7058c0b089e1057111361af85cf0899217e307885f15ad17e62fc888a9a230b14684c2d70fd92d862178b6098ef036463b4c858b26321218ac59f06290f8e1f183e50d410a7e5b7829e98d72f2c68f447d8c1631aa01cc03908f933ae3418cea88170fe4205471387e61c4a54fc34b153d0c5623a8314952b00fc54a4d0180ae342243ec54910f912fe21e84be97bf17cc5ef4bf38bd62fca1bac3ed06e9339e17d830119ce214a4aac67912a9339e17d82c50fd9062667586af0312339a676c0d30662045a151c2a305712ee62398bb890bf1ac44ea866b0d1a0ae422c84f2832b065442f4ceb8d161a341874ce78d5a1abc309876e861f19a41874cd98072339a66bc32d197532460a28b84977327545dc82b88ebb1d740fd4c8d803200446464c87899617f43504c358bfa1e6a612c1c503f5127e1a2834b0ab1113624f844c8b0f161c5474b47868e0d2c2b54adb885e242a560c675100d1b7e36f8c6e944f1a8c196843d04d11db6014844e86e700cc1b947678bde19923aec76d0e410d4e56083f10eba098c0e5430f968e293a186c991023a008c20b426984d232ea14fc6e914d21d9c648426986a60a7c0f08a27113e226c3f780d30f62224444b88730d1e0c2c186830f0cf222840eb81df15b61b6c3808a3d032e04741348116972709542b649f58bfa27621a9ca27113607843f780d3055e0a6c439429f944e227c44d81e1053e0d4c4fa84a90fde034c57888a503a21ec444882ab10e61a3c16c8b070d5e20d44cb85150be619e411f811d1142085c01081d715b625cc16a49f583c21fbc44f80d3114a07443d888910892113c06282ab0cd200a435784ed082e064443982d9106a265c2f98679047e228410b81d705aa25d438689f4882f113c290811d012e2ce41c8841700a21bc43b34adb85521544563496d8e6a0bda38dc1d712d90d4e513889f113607843f7829f06a612940698af110e62b6c568889d11461c6c0f88203152621521a9c0d315e21ec44488897089228cc334889d0d5e1ab456b84e309da184c30588a3081614840cb8b9306a6225408c80eb13b50a7e51381e10fde227c14f889a8e371ec4448868f15a21abc356871b11461454303857d023a013444a4c2186c622ba38dc6ad0e361aba5ecc4090c190a7e06987b111221cf415789af0cd619c414e829f13c2273450d84ed0a2a296c08b802303f92e9e5fe811a962322bc21d867294b307c402482149473034c4d74a27997603fe33a80fe93eb10c421981288ee725d43b984b486a700840698449089e19a421886ad0c262d541a9895e93d7) (q (ReplayFast.packedGroup 6 0x2f0a23ecbd7058e228a1eac761122603043a2894115e2144447d88c30fa61a8c1348b4f08fa1cb467883d519a624dc16088690532332c08e81450c92190404a8b548f2b23ec46187d315e626645178363115e0aba1eac7610e8a25044898b4f19e225143ca80c115e223ec46187d30826144c5048887160a235437283d5144f03b4579447d9652065c3b089130e8a250406087950a2a113c28b8b4f0a22289c5788c43045623ec46187d3110e2c143958aa10c8e0f7423e4b2990061d8428886a3058e09a23cacb4f0ec214443518269122603043a2894115e223ec46187d3165232643ca819719970b1c401479596aa1aac3ca8a4f0a32191a64cc74512821d844898b29169e030457888c30fa6147c2098b550d561a3c4434b4f960e221a51fc0ed145d0d2e0fd8a9280df2bc41a5806f147e32643098b55154212945a74c998c82190c2898b4f845e292251fcb29166d01be0378a3e966f2d543ca864286972bc40c584ed169e1cb408e8b5b0d5e278434582af166e0d2a621c84915570b644434a3f84e22a82471ccf118851d8644382dd19311d16443874511c6169c5eb88a30ec20a4c16d82dd05b2209c4a28849058e29fc2f988030932135426184d70cba244c64785bd155608fa3a2cbd711461d843a2888705b60b7416c8827128a21241638a7f1006126426a89131417034c50e49bb99e625124c2c9c319951d865eb88a30da2346a3a2c9370db333c4669468785b6221a30bc67512850f5633c893687231a1c24e869c837f1a3c4c240878102021c0df415f81e6045c5a6815f12b10c6618c89bb14150d9e25480cd023a045c4c88af1149e147451f8391012e03cc01183d506ce1d143b086f50db213d41888616947f12a451f4d1d910e0b5c4514bd785ae221a145c9fd011201845eb828a9a372514678c2dd110d17b62ef85ed002133be16e888a87ff117422d80f107fd33362cd861f0cb9040e0818122974b2e942ad4b83836a2e0a353c58f01a61cf40ef81d718320d7c50486a6940731ac45343ed88c6280c28181e0823f048408f846886df16941b74179892a05e2019c03307da0dda65fc29b0d1e19ca080c10108d132f615d82b702ca03f255bcab7075127d64fa88348c770c2c31d47898d1e1e225f8c4e317e132ae0268197023527d62f489f49913034c5104c6b8cea32ea62bc26911553146274833a8b931a142e4869c9867108c3314c1189d211824dec9bd065a19ec6194bb398a218265d98c108a8718242a14c5189f232fa5fdc0cd18a12f3606980cb113613544094601878a0f3c3004bb9885e27942778a2f12d61d4407c837f08bd279621789e508b603e41ff4a5788ba116c07d8a948f2b1aac358824d17751d9e2d1876689bb0d642c989990192036464884dc8f0b1e542c28784948f0cc40ce4a4182ce205a3e3c15d14810d5e02583570731101e203841118d51d6e1fc8c570c3518f62f68664829b053433a858b829a19dc01c8caa868f02041438a56866717f465e414d829a33c2193c4e308c10c965238bc682e30d1c1a288ad0b16230a0a6cccd0073322401c8cfc81db077c3ad4039865a32dc66b8039033233844e386c3099e321c5dc8c4b0d42170416b833303060e9c46084f91a3e14da01cc17119ae00e4086863d029a0b5c07641958a0e2fea076c039138e08ac64487ad10ea21ec1d3888301a6045c19a819514b609b433c80ed110905364e3843d0d86133c6438c4b05ae230427c8c11066a125c192832704d604cc5418a5700c206d4072814c8c7b0b5c66b8bb9138e05c415888831112034c3608a7f022e19e424c88850e7a2e3c41c8bcd14b505c666b832d0c7a0664677817119c118f666b832d0c7a33bc0b882d700720cd413681950f8e214a0b8c6c3099e05c43504cef80720b5c31fc85311022b2c522463d85ae335c4e386791772220c444888501a62b2c3608a7f1712126420b40ed8c7a03b40b38bc70a3e18fc5c28c6d00462d060eb82cc8c7b2bc45a086f5147a18f43758b01144225de01080508f8f2d0401c843d021a1f1c069881714b62a4c4d78aff01e603bc0e1802112ed3246252849b088a3362632cc6519221ae264ac1c70386156a632c06318ca295a648c06314ae098c11e4c2b808e11ac3e445f78bee23fc2f0884a9833034c6484b658a06119a547c675151d27ae615886c93a3108c4ff430f8d221a4c187459183b616424b7c4a513d505c64e884fd12de05c465f826706512b2e14c829b10a525be4e884fd16ca25bc65f85370c9e2b2a3dcc5030f712b2e1f283fa8bcb179447c85e112712af60b8832894171b2456543198d92107c27e8c94857f022c02840398072322467e40398662034c15f842f1a3634746448cd705f210f4086832f05ae296c08b8aff1466268407a84990046271c1d3887b0cf21dc4442888906321b0c01c888286332af43504039863201bc12c8039028a190a3b8c6c114fd1d061fa83f717890afe1988cef1912335c06982f91a520cbc17182d716821dc45a68117165e03ac6958853074e22243a084131416096412a82bf0406221c60c854c9a5718dc36086bb0d72138c28186210a3a23fc4db47719a522d0416b82e3065e0be46448cd713a2034c17e82ff0f8e26bc52d8af1004234ac1d388890e821dc4209895e9a5718dc36084170d761ae424c85030c42) (ReplayFast.packedGroup 6 0x7e00a800b0026185c3e68b5d0d02039c22a848308ca11fc07a801f08ba025c08d819709d6185c07a82cd06860c5c15d43438532185a166c1530c2d025e00a861716ba025c0a941ed86fe1d540fd40978d02039c22a8483012e1f5402380451935025e00a800b00261f3430b8b5d01ea1a040738455090611fc00f845d09d6138c4b084650f0207b43b08a6105f20e2c3df82550ad2257c04a80970c8e1f642d38451008e01041d686bb0caa1afa0f6c6170ace298200fc617002a002c00987cd08ca1e041c580f50ce2291415d82f9059a138c2758457003e065c08d8095012e0d0c07481ed0cfa1e120f6c1ed176d0d0e0738047008a1a1c62386070c4a1f443ec80518b1e191a00fc2550f7e00dc37a86eb062e045c08d801f00a10c5e3df8255006e08dc39f8199062e19ec31f42cd8c2e19c452280f50576095421a84370cda005400580130f9a11943c0838b08c21bdc0fa8745059a0d0c3b080cf02311d8630b801f004226ba166c7b7006e2d343e3801f05991d160cb8ba68def09541c580e7008e01143db87bf0faa0dfc3ab87510e461a1c31287d903f6311c0e187d10b1e2bf42ad4687808a3052232c61701ea13a4608845d0ce219a415d8b950ad2181c3ea859f1755039e0738ae10f910dde37b850d0922053a0afc0cf1759039e03e808501060ddc00a80e716ba057c1d5c0d31465057e00a80e716ba002c00987cd15c21f240af8085010601f40698377931e19ec34387e082bf185c042808300fa1efc01b80f502be084408c8117131e024c28a845d12b219c421b82bb04aa1b9430b87b7006e19f43e880ed135d084619d80f51451047e079818b022d039e00a800b00261f3402080430e8a1e8c1bb81230182039c578811f0932129c3f082c70f3208440f0411f80161d14009804100860ddc09180c1002a1e8c0238a33023e1f221bbc0150026002c3a287a30f9a011c020804303060ddc3b0851d0a42035c27184030f1e11940d787c90f3228b41a883ab0f7a0d6451887d10fb2168c3ac82e30f4d0dde00a801300161d143d187cd093212a425284a709361e3c3f081af0f32078410884450cf20054009800b0f460364064804700821efc01b87d1055a336426e858113461ef2108c617002a004c00587450f4601f40238041135e0b8c0e8877f0cf21dc43e887d90f561ef44d18211146e0ddc21683aa8f571edc3df803706b2318c56380ed15f91e5665487988ec3011c0218a33155a14723a2c0150016004c3b087450f1d1d86020804301c219ec09181af19591d16179867b0fc11c6e07485890fb1185e30b82c10f55185e00a800b00261e643d586090f4600e430b46098cf6182431fc2dd0fc111663d1803908b1185e162879e8c13020c03e8085150509ee00d8228847709ec2dc86b90d6e17a42dc89ab0b76185c27e832306420be438d823b008a270c30482c70c7d1c6e19b82f9058e083c11e871b00c218fe605863f0fd91c6e19183210d0f0b74541423b8c2e0ce419b8aa90d0e004c020817902a208ec10a468786460c8430489c28c2f0c8c19087e113861824605888c8c1323cc5c1847d817605e213dc47d0036004400c827b0d722b3c4b38609131909ee00c801100360f444e18323131a04dc0de827b0c130b6c40e447d8c122802074c47d01d104960ed8c8481d3346c6798d1b0cf2185c40180391146034c49b868701d2232442481db135e0492074c93701d224b4401803911461b4c471894301a623ec46187d31282255c35085c118da2e140ef81d703b60d7c2a888490582321c4348c8f0532121c5d989470db211345278a0915de182c51382198d5a09343c485b70e4e086236cc43f0ce61a2c675896b027e2932343c9370c2e03a449688030072228c36988e31286034c34386a10b8217a463681db10911a1e3698c5b12ad185e074892d1006034c47d88c30fa6126426584bb191e16ac33c8937089b292422787131412077c38d43d58aa210fc33942ab946a1172074c0e9178509a60498396824b0b0443440e98ec233c44a280e909ae130c64785ab09aa244c24c8745128223ec46187d30cf224dc33a89430e7a0aac35340e99a36185c67889bb0e8a250436c8957126e049407484a5089903a636c89370e8a255c4a08a67128a03a409283d503ae077c57888fb11861f4c1348b85158e2e7a134c43d0a221a8c13486d9126e1d144ab894111f6230c3e985570aa2221c665868f160a2c1c15489211542065c67643d58e8a2504578899906be1e52092c74512821b6449b895714ce25143438827087a03a428886a304d20f5447d87d301a6032406c8803035e053c092848f055a110c648844706be2a7c65f888694cf129c2e68a6714a503a60748803128e1a1c41383d50faa34740d786c502aa1a84555884914ee08e44e1834081d3251c3a289410db2255c49b80d314a625140748b4e94a7129c2e68b8a81d3251c01c88a301a61b1435085c118da076c4248c4b0bfa323c2818cc701d21aea490c6e5144e260a1eac8e312861d141ea86d912ad0f561ea87618d0e209a1eac3d5128e1d8448980c1165224842178a53128a2d3c5e1c47d10052d3e490803911461b1444382c1053622e44344b2987aa1d84621847d1226200c01c88a3050a251c060888705360b74157894503a21b143508c4b18ca17f40728c8f0a06))) (q (q (ReplayFast.packedGroup 6 0x3b4305821915dd0afe06989af05321f2c45d88f509321a8433c892b0b1e076c5c481d7183221141af85510bd217f436c84871925021e043891d1a1e1aea043c0d3135e074408686b90d7614242818291057e0d043168087192619e451b8ccf12550afe14c80d30f9622ec47a8341030619e44958145135e2e2452d81171906075c07a80ef123a1b6c3aa86ed057d050e1968142846b0b1c3ff418f8536036406b80c9119a22d416a414199c2050443281438582227a0a0c7850ffe243c069893319c2227c590898b053226bc19e80490232296c07980f501de05043ae830b06220ad42cb80d3028226bc3e588f502861aac58e877d046e19140c782350f1d050e06989af12661f2c45d88f50c0e182c232878f0cf2050c226892a88cb034c4d781db046a24ac3cf831708ca01f23c7c9330f9622ec17b86790e6a03b4495475d95ae1ab435782b70c262c740e1875c828322ec47a8669028233aa19ecc2f0f0a24cc670898b067a07c43c7479f985e24c44998c831a150cf648787ff01a624c44d781d10532227c590898b0f9622ec47a833d042a1e7c18b82cd1256237c0a28c628f3f160448787ff01a626bc14c87cb117623d430787950f3e0514685479f8c1e160414c87cb117623d43218641013a19e4495853d1712257454083130e551e5611a822f0c851e1667087848b2f165c685478f98de220a3c2c2c7113d1e0607a88768eff2b1c06c8a9e8ecb013452e476189322952005c00b16e91d5600589848633002c18c428b80160a2a39fc00b18f91ca600588b68b3f002c2cf418580160612326c00b0c99120e00584828503002c140471b801627f21a6c00b06990f2e00583ca8e2f002c4d443cd80160f321e1c00b0785060600581808637002c18d46fb8016279a37bc00b138509f6005827c8dbf002c48340a78016029a044c00b01110a4600582908d0f19e449c41fd807607f232ac855101e30dc435463f89da2c3428e463581962ec222cc67b08b109de01c87a30cf609da318c5a708462fda317c62906421af2315c359072515962b2872881d333340744627939e03a20b8c56502e1189636f80e88c3f28140744617987e03a2304c9a701d116a666a80e88b3f2264074459d92fe03a22cdca9101d116664b480e88aff30040744315862a03a22bec99d01d115ee4ed80e88af315f40744577988e03a22baca6501d106160c280e884bb159412e45738eca03a22b3cbeb01d1137e52880e8894312840744415882a03a2249cbff01d1120e26f80e888cb2374074442b885603a222bc9df01d111464be80e887cf298c07443d1936a03a2102c20501d1080610080e8879315cc07441ff83fe03a21c1c38301d10e9631380e8871318bc07443878c5603a21bbc61f01d1080e10180e88687167407443178b3203a2166c59f01d108ee2cd80e88473159437d42078aca18c20ccc565040d039e2bf80e8812f15e407440858aee03a2041c57b01d101f62ba80e880df189407440478aca0e2200fc5650c6900562b285a8802715941c3400b803e1f7400a800b0026011c3cc814d05961e7a023c01f05921f72022c2930791010e142834080831b4c350401f802a002c009898d00821ecc00f82db0f1d010600a800b002632a200fc041002a002c009898d003e0b7402186d30fc1010e0db80150016004c4c6861705620214041807d008e011416e82d909261f843bf8065099e1a845728c4b07a2053c11c8495068214dc29a832b006e08ec1d2857a8083182400a800b0026263407282d7058e1eca01bc3e707f5007e00f80150016004c3ca401f858e185c14c801f002a2d74073800b00261f3434080410c121e8c242838b0c2e296c06989af0042045c07787b7006e010c2718bed17fa1f8433c8b410fa1010e0218c2a808300545ae8097021e002c00987cd03221e3c0cc87b30316065c0c1801f0f92185c0738681008a01043db87bf006e26bc0e882cd0f461214072831706ee11443ec8457042a0cdc14283430f4e1f9411a806e88af185c3db87bf0b3e169407487d117122a02228c0450082169c149821486ef0114020858108a2085414987d8862f185c00a8b5d135e03bc00f87c90f7e00dc005801305f20c5c1bb86e506221e0422887d90d963172228c0450b1e16243e88a0f0fa90dde2c081d1008a01043db803701da1f4410a8a0f05261c6a18bc2f90c2e00544d7801f0016004c3e6831706870d0c0228041002a002c00986cb0d8a1f643f08a5305e21f444ca877e86870d0435c826b05260a1430387d90f4e08d432143178106010c1bb8c2a859b007c3e480e708de1ef430b801516ba025c08789af03a2044c077800b00261f340cc87b30316065c0228041059a0c5c10a826b05260a143ec87a7081a165411a8648862f185c54981c30f6e1efc01b8581062e1f445d68a810dce1f543ab859d070228443ec43178b02185c02380450f6e1efc62380e9150200a41cc85a3081a1f62166c617010a020c03e82cd060e2a0a166c617010a020c03e82cd0fca0c2c54140978016004c00a87cd16ba06640c581970c2e039c3408085010601f415c82bb04aa025c24282cd0fca21dc54142cd8f7e00dc351867b0c7e2ac204bc0150016004c3e68b5d032e062c12a8199003e1f24073838b08de1e8c3df80370dea1bac11b87170c2e29c408c8977135d) (ReplayFast.packedGroup 6 0x2c92187c041061d1f660208c908fab01044b547d380822a023e8c04119d51f360208bba8f97010454f41e5808207920cec04103391f260208b60828b01040a2472b80821caa37cc0410df11f1e0208ba28f7f010456247bd80822ef23dbc04115611ece0208b568613010418441a1808206823d5c04116a11e9e02089828f47010459944b3808212ca3cfc04116011e3e0208b668dc70104371476b80821daa3b1c0410ec51ba602086e8846f010411b4785808228f203dc04100f51bd602086f48e83010451746e580821b9239fc04113e518ae020895e88b3034c15743bd98ea245a1ddc41b0a750ed61fa873e86c310343078bdb0462191a18ccc6f05762b343f6426f93b2006400d801108b101e627a807780821dec3bc87510ed60df42a1404186320102038c421037a021a020c041077a0eec1da807900ee01c43158361070609bc2388785121213f4231462b8c561d04476426f84de2414315879f11d91e161378ce68083010446b475d884a1bda3acc535015214c239fc4cb0d411ca620f86648db307fc1f343e187620ebc1f080108dab14c429d8173037a1b4e04486df0d9f0e9433146cd88f606ec29d46c996d22cda1b3c19106cd0c3e344830e80170cb4005415d82ba291a26ec04109b91b0e196873e8d83057468b4645807a33d22c8c5d10b2118be03f8728820311d4080459b8d9618ba29cc5a30eb114462638a8c83c31b440f044858a22121223fc51108fd136e28884da89b3144426c44298a2210a2216c5110859109e28884268a1b1444286450b8a22142a043c539010d14ce29980868a6f14dc04345358a6a021a298c531010d14ee29d8086837306e404341bd837a021a0d3c1a7010d06a60d48086835706ac04344f789ee021a25ec4bd010d12ee25d8086897312e404341bb8376021a294c529010d11b6236808688e711cc043447188e2021a23dc47b010d14ae29580868a5f14bc0434425884a021a210c421010d107e20f80868a4f149c04345258a4a021a27fc4ff010d1406280808689f713ec04344f989f2021a27ec4fd010d106e20d8086898b131404344cd899a021a265c4cb010d162e36480868993132404341b18362021a0dac1b5010d133e26780868a47148c043457f8daa021a23cc479010d131e263808688ef1b3c04343f98d86021a1fbc6cd010d06de0db808687eb1b4c04343f388ee021a165c377140d078636086cf03c109be33c826f112e0b5c43d426f90f60b2c48083f510ba09bc04388f70632010446b82d9107a0a1419683f311fa120c3d1890887e70fdc1fc83f30b1e1e2428d864116562ae21fac3190082235c1fb83f50afa23c45e287a684df0c6402088d7059a0fdc1fa826f0afe225c3ae8b0b10ba19a4101845b07ce23c22bfc04111ae0fdc1fa857f08e211dc4788bc511d915fe16589010082235c47b859b0afe162a2cdc1b70b17206c16d887a8aff1b4c1fc83f3099e14ec350841f0b8223f42c7864087cf0e0c041426f8cf623b41fb83f51536010446b89090632166a020c785008223b4165890107e60fd41f3859507260d64322404180821704165890107ce16545b4404184de225c165890107ce16542c5808716d21e3c2e68905098e0102137c2cb12020f9c2ca831916d22cec2e0826f107a15fc476867d0db223da2bfc3f507e60e4c1a8835908ae23da1f3c58b010e0e2c18c88fd06861eac484857f07cd1eae165890119ce0fd41f9867911ee164c1c983590f4f19ec47647a399ce2f2c59786d105f22a7236cc5cd0cf624122c5c58b0c5623b21f3c38507cd18ae33d87848b170b2c48083f507e6162c47b85930c55162e3cf86d885971e8c340869705960b243fb858b112d0c6618c890105961e9a3cfc3f707e61e7a3d3c7f70632240433b88ed00720b2444b47a38cea24123cfc4a70a351e3e33e88f686330c6429e88f70cf21e1648282dd10f51b6633c89048c8b19e447b4319863223dc2c2864486330c6447e85890c890c66322858d11ae0c6433c8ce68633242436c87850fee19f447680391a220c6444b46d9810e2dbc33c8905094e1b623c2c785058e225a3c2c2e705ca24144e5881a8ebb0c045e546d98cfa23b2322c3f507f215aa312c30b0c4907865f281e1115219ec62b462d969a307a0f0cbe5195e078401c894914bd07860f089bd10150efe51f83be850f1ab4355831113ad09e614382790111165e4b28754810f220c16e808688cb2594044418585260612080c3830201113603786b6866b09b417e8334867b0d0c04b42bf88de0f42043c9330cf6021a145c3770b7d08d61a186d1052617841bb865c84330c443098a73152505ee637887703f603bc591416f8c6e2cf40a0c06f06860502043c08719ed050635c86b70cba33040bf825b0df60ca2096c9b71491021e11a890f028224cc043812d05822192096c0d30259050e084817b02de0d02096c2930f9622ec47a89af03a219e449581db108a23242f98499047e11342278a4f042e14fc1ac8557025a237a043cc2f126208d40a0890f126624bc0a188650432021c17c83230dee0c84441808b05220a6406987cb117623d416c82db0cf22114411892b0b1e30644d78b8906b2074454088df05160b3402b86088433219449889350f9622ec47a82bf1a162e3c33680d3149e28244d782990b1e076c0a281d7089a)) (q (ReplayFast.packedGroup 6 0x211c4c28841053204e434b88370f4a2344428845903be0f443e9808b0dee1d5413f834091a3034c14c82b902be0abc4b78af101de075c07687d50e6a1a2c17b86af0e1a1ab243dc9c7058e20d2358c9c7106a1ac442886c512c91ac64e388350d62212c36889648d6320cc4d388330d1e1ac44bd862510611ac643d84550716271c4bd8831106e1e942c085a5059a211c307853d12ba1ac45e9831306fa259c3a885c30b9e1f94587868d15f11ac63078ad70cd6275415c88d10d61269e4bd8c23106121ee4e3883507ea25920c9c9c7106a064c21d407188e213f443d80710ded268e5aa86c90a2619024c7c18b0626263a451c9c7106a060c0db8117019a2032241c637132e228a0c9c5850b1e120c42541878c92064c0c3872a933b162430845b18b6616c23b6c2cd09bd1c9650486db18ee1db44d7421d90720bfc15c41658532298454981650f0a1b9439286db01da08724cac19b1a4d263e079816309da05aa1edc039060502be68c85190a2e0f6c22480af01f9262e1fa86a092c71904127872a8f271e4c2b4c71f0dc9101612b859312c610141cc8393009a15a437f470d98de095c43b80ef0542057c5bd89af03861c3430a817a93131ebc23349858cf625924c1c25503f525fe17c874492cf190c4b3864087ab0f545c242a5854a2e024bec557135d08461088a3292f70b044e244af895e2cb24a4c949101925de1a1866292d715fc39449698c8619041268967813a1caa2cdc6cb0b3606ac29b4965985220ca4b0c1f113c6080a4afc67b108115be2b5856f04ae07e236cc2cd0db12566273868d1a063164159863f0339255e076874092930b6c419484d86a22a5a21dc43b19de213a21dc675109902d605a80f50875108e211862e928f11b4234494588da118a4a1c5ab0fa905d60ba849692830b14403814d0582229a49bc2d91115227e2d3889e926b13e425d8536913f016423d889e926719f448d46fb8df61aea498c2db111924be41782db111d24b616d882892570bc4474492185b6222a285c4910a15247644582dd129d244e44782dd12a50f7649e82dd11090f661ee83d9072506a60dc81a90111243e01c86f492131adc35d86fb04ce2af2483c0eb14c1241623883d092032acc04448fd8a6e14d420f848090270fcc3e6c41f0a751dd616e88088e2b1c543f380f510ee2042200c4010ec51d162bf8c5c871f03d42178a1b01a62a1c4d78119022e00a41c780930c551c5638a8aa910591c5608682c710261bd633c867b060512de33d881e88bb107c32d4435886e03e422e440b858e22a21c6cbc5145a0e3428d43db856610bc2238abf14ad00be0a7802f02a10c0633980f90f9501b6036830086b719ec48842b391fa1472036c4e901ea11841bc806d05660aec0f8835b08ba19a45ca8607012e1604188831319ca1d1403d87910e422a5421a866d08aa33a40fd81c307b62f1c4808115135d0f6e2c086190b5a156c18b834312710d6e03684e9060203d4159845d08c20aec334856917290ace33882b308b90c06036830b060227b43f64091858e1fd2036c71509d2115415e8ce912b2273435889e101f619a4346868b0c0e0adc22d81f104ae0de42b480970816160428d806d0dea01ec52b87cd0dd61c841ed8399009e00040fd406d89d2273434682bd08aa33a4358868b12b203ec4f082b704ae19a422d85690816146c28f81f10c0e0de404b858101f22a940368bfd03260e641ed86e30e821dd425b844506b625d40e189ae811f023c048851e91fb026c28d406d80da13a422a8ce9139a1ac447e86690d1a1a2c22d840b06fe146c3a787510ed61e341ef86490c3124062068b7716aa0f6c1cc48fd89d234121dfc117077e046247dc6e30ef923de2bf898891eb0d7c3ea46398f6619245ec86428a5b078431c88f519fa22ac33d891b0d42126433c893f058e14b450e48f58c7217042f585f3127e21440ed867b123619d464289508c7333fc33d891b0cf224fc31c885103b60b0416388711472202a31cc8eb0c72178414688f509aa246c447829b0b4e0b1c32e880b0b7a25ec22c48f598b618e23adc41f0eb523ce455803914bd1d6e0d8847b0a7518e60f0863914fe214416c888e8c73130c62642318c8e08c432044b186f614f41ac8adb150e290c2b58a2b072a0e4c0b3825713d218e43ad41d58bb2172c0ea40258b260d642ac8c610ac22df43368541004a031c22386e7094612c43b148f18686080c20a40d5888e113c218843301aa110c0eac1d50fa923360f880848e1b1a3c15088cd12ea176c386848d05b604a2476c2810cc1238e2c6837b0ad5237e0da808891bb12ec26587f291af022c3e9445f81f2117a461c28913fd22ee10d87270e3e309245bc3c5079e17fa13ec27d0cc106ae0d581bd011122d62f88d149147169c32e489f883e0ec244cc1b70681225e2128660910f0b6443f48838bea178c3f947298b4e1ca243dc4fd0d7521a602b821490cb0a04331485d85e62462424c78d0c31211625d84cb04dd1b4e2bf81bd03561b4a41ec365104f1d243a04823844617a411f481b89fa162c5bc48038bd230d2025c37b081a2f5422f8461009610dc27589750dc90efe04981a0808301041df477f80821dfa1b3c04106cd1ffe02089208fef01045dc47e580822bf2353c0410d4d0576020815c8fc3010457447dd8082) (ReplayFast.packedGroup 6 0x20ce01c8800905b1ff401c890c83d307a405c46ef905a132c377482d91de133c40e426989d6341a04dc09b04d113860d48086872b17a42df826106510da624e8c690721024e2558b70804710343b587a70e9e0e041ca8397012a008c04984e113820da2415c46d15851d9662c82b30f091b7636e80b88e2b0dec5cb8ada80970dec3b28bef01ea07d40fb804a89c31734270428d851a02e2147c28f0171096e12d86b8853f0acc62c829e896f215444e806d1155089e113822504be02121aec35d10560b7433a882c880b14f41ac835f0f910d7660588250582203c1ae882f058e1f9c36282a1102a1e8416c815f01720a1433d881f08b2074420283d3030620641a082f90dee0adc04581f10fa60b3443444058b1e11640eb80d30f4220540a2815f080a296c08b80ef0db61bb46044405902a1e841e984b686bb0d74160880f0e2a208418582a1102a1e8456887890c0e0b1c3f382b703e215e440c873107a6207a1aec2c1101e0c2c38a868f05420d746118877152606fc5838b050f120b64273860b118a0b540e288ba86bb1c54410830b0d1e0a8440a87a115ae263c43b82b7037e1e2407781f10c0e182c2bc8819080a0d641ae835510b1209e16d8cde86d30d144138368906316c43b547bd8f7a1482406c4e717691fa661d840f0f7b122428f47a5831a066c3c247558936111a39dc447086610c43ea449384b22e4a06ac5d90b96164c1ac8b6d01a90506249806f06860504148865c8e6311b431d4711894e1c640e88b8b109a317a0d3c1a711bd1c26603804e815702ac21446b184ae1cfa138c27113dd1a9e2c784fe8c73202c2eac06d0ff9171e29b817f06551026307837d0eae1d442e389dd0c86027420486e906261ef22e3c5c70baa2c3c5da87408c4b1754320460d921a01b443045f78cf6221a2dbc94110d913fe0ed856088771a3c31240b992ca02e44af425187ea226205cc25101a610ec4b280b91076271c41a84ff10961b4433c8847056a17042aacc450d4113fe4bd8831053202e441d843b04a2259441b87a51a420f4e0a282b4871f2bc43ea42b581a6318a124c1d7128506ee15680c3174a156c25587ca8173259405c884312f620c433d8841049201b415a897b106202e4421867b10820f4c124806d0cf2271c41a83f50d461a842e084ff1096180410c81bb0fd2054c189838e837711ec0dd85350a76143c201817f16a6192227fc0b9108625ec418824900da271c41a83f50cf6210420f84ff0d9a1fa227fc97b1062271c41a815301ea228c4bf43d3887602e4421897b106209240368679108e271c41a83f5053216042c785851096107c14986d306820be41638a450fd10ad624c84cf15162032128c87b0fd109264e388350cf621044bd88310172210c42886c5053222e427f419389ca279205cc0b9129105660c884a901a60a641b3873d131e057c0eb899115e2031420b85210f6625d42aa841304321b9205cc0b908de210455a884f08ea1fa423889c7106a056436286d110a2212c55a884f0f4a20dc21d897b1062271c09c8d2101a62bc44c7829911a209fc2c7814512de0c4417b89670e6e182c3714159827202e42378841156a213c23a87e908e2271c4bd8831106e1e9433c8847049205640c982b482b3034c4bd883105322ad44e38835106e1e9422c81df03ae25bc5788159018a293c076873505ee2dec4b9827f04a2214213fc30b11a1094614c86bb05f21bdc54982b905aa022c128873e82b325ec418829908b2075c0ef80d3156a213c41b87a509321a842e08b850aa210fc33985b701671f543b18a4d0e220b4c0598159025509264bd88310876034c55a884f0cf2211c09c8299106e1e94271827f078a0f4c62085c10bee163c08f845903be075c5788b850aa2092421f86730b6e1f543b18a4d0e220b4c09545b78d2220ca124c0d30b1e2e142a88af103ae077c35380c5149e0acc30686390ffe09242db427f956a213c33c8847027225ec4188299106e1e9413f8499098620fc2d585759712034c22c81d70e2603144b787d484ff2ad442789c712f620c441b87a50d4209fc28182b590a22344185883284ff1704069897b10620a6455a884f0876271c41b87a5107e17dc2d5858f0d4e1164252849b0f7e077c0eb873b170a1f5417b8551149a0b4c15240b992ca252435889c7106a25ec418867904fe130c350860101720be415a87e9106606bc185834110a2194435c40b984fe1ac44e388350cf2130c3508601130a1a5c42380b909ff0b1c3f440b9878a04e442089c7106a25ec41888370f4a043414980b916ca119c42888d109ed02e64e3883512f602f40a1800d0172028213fc97b10620a6443d87e9056a25c413f42b58d62271c41a82f9056a133c0db8535068213fc14842b5930a2104069897b10620a644e38679108e04e434b88370f4a0ad4428830b06260bdc39a87310e120abc578812b149a03b215ac2f912f620c435889c7106a19e442389851082034c0c986bb0d72142430382910682060c32681170aea0ad44f1427f930a210443d87e90d6225ec4188299138e20d433c884702721a5c41b87a504fe060c0db864d102e234412388510642116435d81df03ae138c39f8bfd14b509fe43d87e90d62271c41a897b106209fc03884cf10a21a842fb83d1184620ca13fc97b10621ac44e388350cf2))))) (q (q (q (ReplayFast.packedGroup 6 0x4c2154897865a0a6432a4889859231aa443c6751225220e40480391231213e3fa803911b52136110808890670bcc32a48318f3a0b143d44823858a202a13bc01b04ed16fe11185be900b0a8441c8b5e818f10cc0638448845708ac488480386c610123f8c1970f551f065798561133215742e787d90a821cea38ac3790706337444e42778032004413b87c0872b14f438a422b9066228205cc3950171089e115822686a70d4c05c47d7900602e213ec27d01711dc644180b88edf230c05c4767904602e213cc2790171115e22b80b88c13182405c400b801602e22ccc5990171010e02180b88ae715cc05c40a1845602820e7c1cf01711d1e3b380b886670ccc05c45398a7202e2397c77101711c6e11589c6805b08ac016402b805602e2386cbdf01711a3663880b88d0f2b6405c464d8e3602e2302c8c9017106060c080b88c0729dc05c46018456274a2fec9b9017117ee4c980b880c3018405c405f80be02e2110c2210171087e10f80b880d708ac0354223844602e22fac22b0c0517a62f480b88bcf179c05c45f384561812031c06301710a1614280b880d308ac0344225845608920e5c1cb0171090612080b88487090c05c406580ca02e22f1c5fb017115d62fe80b883df08ac0f7423f847e02e2122c2450171123e2f180b8882f17d405c43478be602e20f3c1e70171078e0f180b885130a2405c415980da056219dc53d11c5007600e8888840f099c103401d803a24b2010c0d30e32129c52d8021082d0076397880502721a34160886b05321d1c48a888915ba252c1a38339067e19340db848f003a1a8433c893908b22e6c35d81db11fe138c281833b1245123e4a5832d118e1f5c4a682d904fe1a1a1a3cadd12962224346872f100a1d1c48a80d3058221ac46387d705b20d1c4a68789037e1c34343434791121a3416c80b915ba252c36280430d1a2b744a588890e5e20143a38915058221ac14c86f7064600741a38061091d007646387d70932133c26b84c3003a16ac33c857512710d1e350867902a2055405d80e5026e0d1c300466989321c92059c0d30cd21a2c2258b27005202ca3afc7d10edd1d1e33d8746841f083c042474791120b744a5472f858e1a32383c2f10d871b0c05c468d977e2292247c2d901710ede12b8259152508f60b48a40827708f405c4127858a2152058c43109ce1a341db86ab0c26123c31f876515e21d545bb82b30a3a1b943a3870b004e04ec05889751662049a31cc68b0ebd171e07a839f0a421ef43bd87790956129c05a8830894710343de440988623464383876287fb244433d893c873f0ff428f42758a7a183c5e9895d101a0df420487570ea21cbc3f286410c86104c13a439d8cf6212c3f5830b0d1e01c435186390d021e743f8839d100a163c56b81bf160a2c1c3568b9909c6181c30588d50eda1fec3fa848506b22a64231439d90961fac185868f00e21a8c31c8d23037e138c3408071090a212c3f5830b0d1e1a8c31c88770d5a03ac303839f08d60e745fa4071894601c22c8c2a10ce5128e1fc83f5101604fe4de87ee80e319d440385c7100a1e743f8867b0cf21fec400884b0fd60a64038880b0b22213c42687fd027e1a842e084a3055a1fde14c858f17122bcc68989810ab615043fb44a3885e0abc3e88b7f134104fe3fd842f05322e243ce87f1117a2a2c15789a1164e128c09f81d70aa219cc34587d510a303e405b484f899e2142426c5910fea11c4038880b1a121fbc42787e7036e14d427181bf0fd9211e27b85348b2319e4400867b0ff60d642c886a10932133c4d2844e8b2319d440383590b82305a038cd090fde0a6433a88070b8e201433c88010b1e19ec3fd85910d6e1aec13382f903560ae4075884d0ffa01c423587f506f2004c1ac8393070e100c4238536909b34243f785910d761fb416c80b90d6e099c0d586f70cf619d422a884d097624d43ac887b884212022c8c2990cf61fec33c8801171219d440385c7100a1e743f884e309f213f43fe8591109a02e22c8c58f0ba2076c60e85910ab615044f2484d909a21463f3884f85b61fb2426c4cf18961a842fe8cc490970b0468487ee8da7107c11d86d28b8f11dc329880b137a1fbc42588c901721a8433c85c11002076c33d86750ff6201c2e3841f190a1fd22e3c47710961a8433a88070ca6202c4de87ef119202e433c880103b617044c084771096194c40589bd0fde0d0c14982c108561b4c2e383409097133c3f384c7117a212c42385e10ff61264329880b137a1fbc23b82930cca1ca42d187f5143a2002425c41f0fea131c3fd84cf0fce126433c8801117a2872329c4770ca6212c423899f0a4a2de2425c4770cf2200442585c10be217cc2f080b9198a13e4226853d0cea201c2c281db0ab5212e23b86a08ca711dc329881b8bc218842df8b790d72098428080890502225a329c4771036194c35b864b0d41194e23b84e309fa13e428087fd198a17c433d87fb085e212c03786530e52242c3fa484b883623b240dc499099e1f9c26387fb108e206c54587fc908f12ec2658cc4908708ec26f48418bc217c413745ef8bde02e241fc30703e62a4a127c649049e1902270c41f09c113b653f80b882d70e5c601839282c713b4189883902c61b040b5483b897a1bba366c41f0d9920de00d801100320d3a41ac0f5150d) (q (ReplayFast.packedGroup 6 0x17da0c2c0a700aa11dc2cd875d0d7505362f8863711f2164c2c281851919029e02283470e2212ec34b82ef0ddd011602a82c700aa19ec23b81a9014e06ac022859b029a140436f896a808b06a423b8055014e06ac49a87110d2e132c3778045198606e616d808c8353015421286f708ee1aec280846482df1a5c24c84bb0dde1d9c46e414d9112166c29d84fd0901029e1418aa680ab11dc0dc833b0cf60154265867908360eec29585b504b605cc05384fd0c0e01bc0d480890cca011c3298d010b0208ac333853d0d4605343d8889b096222720a6c82d11c6053202ac52f067619ec0dc871108ee276400d8011003209dc3f9834d069e0e5427184fd0a021e5c02a8c8d15b605ba02ac41f04b601520b7c33b02dd096e314825b0cc10e562958477089a1c44444852f0f6a19ec3f98011003600641a789d904ee06e435b84630c52176c2708395191914ae0dc84770a5514be0dc84770a5d0cee19d81b908ee22242978bdc867717741a381db067617044c085dd8be217ac0dc871108ee330c297c4f9097614ae29a875912110cee2f8871108ee113427c801b002200641a78626837318dc0dc84f906760d1c1718a16867711dc0dc85230d4106e63888477111211340dc841b084a107c29586790df614bc23985dd0d761adc3038629011205dc24b87b50f2e0cec661452f88ee14bc30386b68a5f11dc0dc852b0cf2113420f801308361c44444852f114e22844ec88950a7a238c3dc889c8a5f11dc22681b9083e004c295841b0e2209dc3dc81b908ee14ac29788890cf623f20dcc4770e221d6c04081b90e7614dc0d38ca083731d6c23b844d0e2222243c8803900e211ec23981b90bba14dc49a84cb0bb61ed41cac58d072a19e466147918eb61c4423b879108f206e446e85368f231c4423b87910cf6237435047918eb6020423b87110be20d1c13b8935034e0ba40a0475b8eb61d7e33d8ca68eb71c4434b875f007201c4239875b093212ec37787679516176a3adc4770eb51d7e23b87110e761d6e48485368e7712ec26589d88e2311dc40d4667909e22522edc4bb09961e5a2dac4770be2132c33083bb04b6029a2a1c36306b21d9c2a144ff98f222a225bc13910750fb613c81e7027501d642a886100ea21aa094c305114d035615084f30ef21c2c3b581290b6a176a012c0d500490c5618a886287c30bbc2a48251087a0f6c38884ff0cce225445287b11122076c086873b05620a644d784b7171203240808585135a26043ec835f0b9608b44ac87d503ea322a080c47500b2169c250838302020fb41f0473b8a9210f41ed812689ff05042a4843d07b6229401684cf0eb622541ac859314fa13fa333c3590b26152421e83db0f6222440ed8ac71a1a13fc4cc855d0b96176406c877f0cce150439d848912ea1aac62c88488e2f0bbc0a04711803a0784373c2d905e22232360c23d0d822f1a0d8c1b1028114b6249816912cd101629d8c53010d0c3e070814084a30944443895084a31e442a488270e2e0a64373880b0a5a25343c8858f0ebe116406987e311a605145c2855107a623ac0ed803911560a1448981df03ae1c440a08251111e0be41878a45102e19cc49480eb080a24123c8c93f15be325a388c52d129a1e442c7893f12661b9c405852d129a1e442c7893f0b02034c3888c968f231c5c373880b0a5a25343c88adf12a6234c3f1875f162e1f9e08f8299055e057c1e9814503ae092c3d0873f0f9b18ac08c47a1832e301c52d411d832e301c08e47918dce202c069875e8f0712ec42346ed88ea0402373c2c719fd150e0eb829901da1b9c36d86e50eae1c7417f821d12b62a4c3df837d0a8607ea0cdc2991712163c56387c103ae1b9c5f185c30b9e1efc39d404f8b1e0d6426e8a4b158e075c07686db0dda013c0cd87e90fca27c23b3c55704951c5e438871710451d7e48d867b12251c5e4898871058223ca264c4c902811b4e06b8af08d630fcc36987cc8d0b06dc0a0435d9012249c42f888c8047182c01143538626259a125c3b70c86092c1268a9284330864104c72b0c91050640882dd0281073e3b38209039d05060a089c9103d0cd6374878282030b3402c86d902021c5a13fc6850b8a2b4a010c021030606020a0c811028230120c9c1930fa909b61368bcf066909661a8831481a3205c0798a93038618e43af8b9901662c0c35684a501a21ac20a0ccb7102219e4412869704b220543d0832d05b20d7414288290da218141a382c7046a0d4c0a087e7103a20bc25d82c104fe203a348c69111251d96333869311ea157212cc259196d18661ac82ad089d13962728b428b2f0a2439442599022302c33c82c110220964414859705b218122cbc259105220442cb82d9068d165e24c882504b220a416387e705261b4430c80d3089e28cc1ac8821103227442cb4619904a096441482c70fce203c24c80c510222dec15082930a7a20543d0882f0d1e31bc33981f508621a3c150815f08b20b644b981d10bb6085c11f425986ba2042020c63f00822e64273880d04b21d94159807b0db607943c8816503ea1862020c741115e18fc3b5876500821cf442c400b85e20b74445800b035e1fb2461c53b0a6e13dc24048bb86ee23da45cc2ef0c09228e0b384f48a5b2b7c4a9852d125d18f620d863c913315fc23684b909ee14d40d584630857) (ReplayFast.packedGroup 6 0x5963a98ca4815f01fc66b800105ae0b8c4298299135e2dac43a8ca50192036414c803902ca1474159851b043a0cc45498817015e1c9438087a501fa07dc1c689e4815f07cc0fa86e50e0602ba0b2cca500061264222872f0a9a066c00e400795e20abc4cc8c210e81000617382d7111a329401c8007000101fe6528039000f0b144254001994a000c17382d70002001c00e885305322dac43a8ca500061a8c2a68299047a0b942c7819b171201fc0b2899513e211144be416585321b943c2823712ea1c2c392877d0866032424d84f50256214203fc3b704d9001e65280030002138c1728165047a0a6403f8b6b15260bf4003416583c20504171872f0d6e1884651407f807a000c27181e1089a08f40fb8007800e01fc00186a3069210c421784f505c61de4334872e80ff000c156844905c6126439740078532078415782e30e5e126435d8c7705f22e843c24003921e0942000c29d000e000c65282d709c60b940a086a305c601fc00e81650386071c15783bb047a07cc19a867307c20ee42d985af074e000400183db13e219043728513081a1d2467c4335886210bc22084f5132a0cd21f0c0070006122c34a82370dc612944ca43db853a001400080070006066c57987d908860d7c4ca867309161e9a1ddc95519a21574579844306be19cc24586e30d290596172814109c60b8c03f801d05ae214c17182d709c62a4c19782fd15260be435f86070a9a001400080070006163c0eb805115e6104c0b2407f83c21cbc22686b70c421aec65182f903ea2a4a02fc07f04f2017c0f38244876b1bd4128416182c223121d0c57518810e562c5825085071a2414d8b0884b713f412842098f420822102c2d9110902c624d80b0815702ac32d415582aa05020f7c47109ee021a005c10d00162aa20dbc57f0d6105b61d0865e829b17945f9894a8263249c036886e8253130c0a04109896e0502034c01711d1015616e8878805f220c4544017802e015425d802f11720502022c90d01ea2182017c04500aa11dc25d80170c0a0f140db8069083e14dc27d84950dbe26cc017406988ee015425d8017036e1a84034867b0c0a0f1402288891186109432c802f068212540988133063623f41958109085611aa034c2c7002d00be0a8802f00d10416442891f0f02219a00bc67b08ee222402a84bb0cf2011412881290c6e0534035889b040a005c02282510cf201ac42a889b029a01c4141833b068d028616c887280d70f6c6524017802e0a0c1718346802f11dc02a84bb09da041433d889b008a094423b888900aa12ec33c814d04b604a40b683c50c6e0f8403884810506107c2e0822b0b020ed42c28203072a13ec24a8529011218bc434803103de01ac00b80e501410e56022825108ee222402a84bb0cf219ec0a68129113618dc1f08071020a0a0c2e0822b02da096c240841f076a23f40d3871684b719ec23b8055097613b412d804504a22224094847700aa12ec33c82830b820e5420f85310e2e015427d804504a211dc4448679029a096c082812902da0e5420f8405034e08ac1dac5810b0a1b3a1cac14d05f6236c2c9822a85f705341ed82b511290a0e23b805509761a8212dc071008a0944444812908ee015425d86790c6e19ec0a68303113608161f084ec820b015427b820500e204142398466840b015425d804504a2222409484770cf2096c276820508da11c40a68ca70e361a8444a826f8b820ad2102c055097613dc23b85350a62118c0d3841f00260e9410286a10cae021212dc47700aa12ec0a082ef09d905b623b8055097605b435086590a6e13ec140416d80aa12ec140816d02e6125a02ac04504a20154420867b04b509761a1866484b70154022825108ee096c42286a084b70114128888900aa04a423b867904ba0a0c1bb863704b6166212ec67904b907560ee81d484bb0114128888900aa04a423b863704ba178433d839504ba178423b859705f5097617d841f008a094402a847704de17c42d3825c872b096c171889a84b7094412d814c85f70114128805508ee0e5413785f105f619ec14142fb80aa0114128839504de17c421e83db05f605321cac04504a211dc2f0867b029a0a0c1ed82fb912a0114128888902520d6423b863704b60bec0a080d70d42126422742fb88ee133c276428391360b9428886a084b70f840ed80a700e1053645083db1221015623b888900aa160412d8bdd0526053433288e708361ed42c3823484b719ec02a863704b608d414185f111f222d400d801100320d3c1a385930eee16a444f82fb00e20cee0ed8a388507096c11a829300aa160423b814d0cca19e420d8cc30b26323212dc05508ee18dc2c685850bca053433c88e080ab015433c825b104e050212dc477099e316a0d4c35906be0d8c3d1414d85261ca202ac88900aa2f741da87b4814f034c096405580aa0ed402a82c700e211dc1498729191a1a5c350867909321bbc26388dd1986033450e40558c6e0d1c47c805500e2029c0a682fb030b076c14c81a8829b17c4008801b00320d3c2d440a78c6e23e4640834680ab17c433d88b50036004400c834d069e18dc47c83470b82076c64289f7191a107c11d847b0751011623b88890c6e1c4402a80450b8217c41a380a7030a13e45ee88f9029a076c11580710d9a323464285f68457076c09e81a988b2))) (q (ReplayFast.packedGroup 6 0x5c24c85c1031a077412b82cb06b20bc412f42cb8b8212645c8856103b6097e11a877084af23a449e89190b260d645c841f984b60ee20eec4c909720774179870c82eb01bc0ba41dd8992005c0ee82f512790776264801707de17cc2d585b905ea0e540c685c1002e18dc3ef88cf11d205d4009853d04ba249c521837b11c626040e182570c3607743c6871f12ea07e421b845e84bb096c4a2423b872a05d20c6c0171112253c11d82f1031908ee00b8889129e08d617983fe844f16e40be416f8afe149c0b781aa844b0bb4441420b89220ee20e6c323064202220bec5a7083e15fc4c3417586860ee41d0852502fe21920b9c395077105be181838c828709dc4ec40e98da2003403783a106461b7c1908089097a0ee40748335070a10d2074c6d1001a01bc1d083230dbe0c8404480e9046a20dc21a40e98be21074330409182fa05d2006c2c1012200341c1823b002e18dc19680e90caa01b421d888081d303a403682db10a503a616d8880801b0b1c048823b0106082c33d8889002e024411d86d10cf203a41e2807d02de193c0b9847f0b520a4c1d28607090e0e2c31b83ad07d600cc006814308d6138c2828089011602b40c182730d56147c1eb868b0fc105be07486d10cf2005c26386a107c61264201892102de14820b9c3a9181e0ec20b7c191100204961ce87ec81d3024411d86d102e60494074861f039903a60b9809104761b4411283c9169620dc2f0816f01d2089c146422582e60494048823b0da210540e6c25d003105ce04886d1047608940e6841502e5073611d81cd079205bc5a5801a844b024411d807d01221b441bb817384ba006a092c0910da208ec0928173082a0d3a0b9c23b0da205cc20c801106ee17840b7865d04be0894146417384761b44165817300210d3e008825d883205ce2f883e2824b024436883cd069e0d341e1812510860e942d4863105261bb4044814308d605fc0b98340824b005c3cb806d0b521e6a048c67b0cf2097404884cb099e17041a385f7024a0812267c09104ba0f1436884c705de133c16388bc899f0a3400b86d10cf2133c48883e30852028c12281d10259133e3028499002e1b4450f83e3080614840c884cd858e1fea265c8890da219e400b893b122e16dc2658a25098d132e44484cb058e0ef2265c34703b626ba263c1290d41024633c825d11c2236c0488017115a1eec16082c710b61fd40ac8129135e076c302409191b6034c048425d846a09721f1c34314310976368825d07c6323212ec6d1098e1fcc45a825c898f1b4433c8637098e179412e8cc2898f005c3688889098e1ed400d801900221d0c1a1829309ba07440ed83470bfa09140518428898f1b441f1c5f104bb131c14683e304b9131e36885f105de130e1f086a0897b08ec61944b78efe1562258c46d04b6119a245c475008d11de030814088e7138c075857a88bb08ec22e41a183ee0682234c30f075f13242294057875e0ea402b842c87b711a40be83da81bf0f8406f4465967e144c127444d80ae108403080ac8883019412242078772081c1da40df8252276206dc0df01b61e6221fc607077106d60da83ff0a6d0a061408bf884fb123c13e4435868601f2215c303074105461818088827304e426d40678272019a09ac1390269038e09c80e2828305440a0414f829e05020dac1b5028110262678140880b13340a043ff897a05020d1c1a3028106960d2814080c301840a04149829205020a5c14b0281018e031814081bf037c0a041b3836605020d7c1af02810fe626a814081b7036c0a040dd81ba0502032c06502810fde269814087c3135c0a04147828e0502097c12f028104ce099814086571a8c19543db8d46143200fc6a3003d0efe351863287771a8c28742518d7e09421dcc6b704a10ed635d825087431ae4128438d8d7a09421c4c50104a10e1e1fb825086df0e1c12843498a0e0942191c32304a10c861908250866b140c12843318a120942197c38904a10c7e18f8250860718a412842ff8c420942037c06f04a10bf635a825085cf1acc12842e58d96094216bc6c504a10a8e3638250853b33941ff42958cda1f22145caeb077d0a261888b9c83c70af415141cf83c6073a136c595149508de1a2883c843b11ec27041f3869210220f5c4310ea9071e2e886a6835b0a4c4b541a780722f320cdc2890e8d065614a89d0831b2224664414d8a9205320b7c5e1051505960f5836e806f028c01b40e181c222a2090c4c702dd038600b801c815f069c0a0407f95aa094203dc4f904a100e666b807b0cf6329401c807100022b0203dccd705ca050416b82e300fe06b4030810d111601ec3c3860302a2036c0708179000219e4181825107f2048429a407f821a335c1da8cd705ae0b940a082e3111601ec03f867b000101fe3c383f9074223040ca84f9120101ee2f4867b194a000400b84cf17c21a84027c3f904a100f63628c2304a100061718000800700ec01e8a610f510006057807f194a00040b280031a4a14740c6829916d600e4156833108922a4c40b8d1903861c9438040038002335c03f80af02ca329400180390932126c252872f003a0b5c429854d0532075c0ef858f16d6013c0cd85570aa210fc4f8824b0a8610d40e38a93102e03dc374807b0f4e1d5c39085b106fa15ac0fd41c7865e0bfc32185b10f4d) (q (ReplayFast.packedGroup 6 0x1dd43f6425f870e0ed212bc0eb0962246201ec5810b0a00f211dc685068108961b783a0843707d43ea421180de25da0d8c60704a1013e01c804e82ef163c00e402d836200b2027c0a117ca22a433d8be5115200a465382110fde209c02780d31406005c00e858f08121a842e089f50bd20ad4636807b092e081c44a81d107720ed40bb82cd065e181c13c808910d22584194421197ca22a44138017009e102435089f50bd201ec24b820707720ed40bb832f058a0ca20eac299148a075407a82f903e20e345f8833c840b01bc2cc41438cf6050a0fcc2ff03f106ae038880882c304f422c410586b2164c25b8c6281a30b9425e814c807b0e1c0d5402980520f72016c4c908f20c3c0164029805200e44504029844a08ec102835b00520fd416b803d0da224e434b88bf0f9e034c4d78885061631bc43b80d1038603bc0cb8bc90dad03f62ba8440807b00a414c86d112721a5c1fe888507ea0b5c036868f061631bc01e8877160e2c145cc863902c20b540e2821b0e4e1c0c2a382a901f900a611d835b040a00a2072c383059a020c03e82010b720efa014c0e5151e08441638801131e00a42e0832d068e240c082888518460b3421d421186b6084411dc2c110cd084610282b1151e0b1c40080e5005217041968347120617a42ba8cc30d3e22145bd81050412247c19a8207092e02f42bd420981a60842082c7cf11c21344206824b0411039610282c7005217a42ba8cc30cf612ec07282c70582219c400823b110a0414347830b08e2348a11dc017058e00a42f48575198619ec63d82c110ce2a3c4008939135e121c2e088bf0f9e2384268824b110a209c347830b0f0221dc5bd8c6f037e1e2420380ef038603541ab86d681cb01ec1da8497151207341908885037a0b6c099806102aa0394113c00f04520fb20eec349092a193423b81cd068100a633d82c70051051e1468687047e091411081490296051c030806301120d0434c83cc805324444008c7b044e0f3c1e3823b136e1cf40e886a10272081444281dd0e7a113c01480c50292018445f87cf050a0b0436b834110ce070c63781cc8477089411ac4090d41089e1138cc3044a130a113c4c7044b0b6c4424025804a14ea10ec683093a139c0c4420b87ee01940aa420385162c3408b41dd850a09120eac0f5057506ae0378663084a05320c6c1b3011102ae01c80ab14de2274454801700da23c442a40ab894200e41bb83c714de22a400b85e103c20d0c0554031848608fc0188066831318fc14f414d839a05320bac25b076905be1be88d8829b01bc17283a0805f24f4017818d11d216940b7402f91d207c4101886f005e249c0c68a6d101100be101886f127a169446787df0b3e20240c4846f08e22464017814d02e90626101886f03e206aa0b9c5890b2a23a40b9818d101206240f8820310de29b449384710357241c1e8418d858e32e20c4c5890b1e24f42c0859511d205be1f38927101200e445482c110de05bc41a8379010505ce2ca88e90b1e24f42c4858102e60f9c4938189101200e445482c110de03d42bb8379150e05ba0b9c58f127a05cc0c4c67d0002102a0b9c58f127a05cc33e802e82e720242c4859511d216040b981759012080c437820103e2298454980eb01ea0be449384df10de07c42bd80cb111a31bc19882e7011206cc02141738b12080c437858f127a233c3ef814d02df19f448c414d97f60d9a0a1c677129d032e16c888c814b0a6c44640878196030414c853d0716115405287ab009a04240cb840f18721ef40434109899211b434285f902a9029622a82990a7a313c1c580130fa60ae402680eb128e2e6461c808786aa1be2016c46906ea0552012c011010e198424883bb05f9006e00b8889129e152446787df002212640528919003601bc1bb806b1152042401281ad11d1006e00b80a5123222244a78549119e1f7c0088499003601ac454857f08ba23a412b859306b2111c227843108660754221401b802e029448c801109320e5422e88e906b228b40fc89268023005c31b8011003600b40a6870d028622a403582e90991050e0a1801707de006c016822711dd050e00b801b005a18dc0a6818d0e1a170424c8257014b0bbc264402d802217043b0401b8022170424c8a5507fe005c4984011802e0e540b98011060600b424884b907fe0874112839500220c0c0b9802d092208741ff84b9031a005c20f84ff003607bc42e84990782249c1d58808805b004432885b90c9605cc20f8395031a0fbc00b88ef13f20fcc23d87f304ee0f02008c395041605cc20f839500220294331802d052e1b7c0e68389071900b62478017005902962d38172803706ac190816e8023005c0528173072a0fbc2f985a700360064008834d106e107c33183a9051a11ec0a140a582e6107c1ca83ef0bbe16842f6883700360064331834d07520eb4291847b014a0e340e6814282e705cc2f78637031205d42ef83ef046a19f43f94189829a0bbc1ff417582e6063417585ee82e706341f785c10932005c0ee825702ea05cc2dc8235198505ce0ba81dd122223841ca81f9123e08ec56d84e302e505d61ca818d04be06240ba425f802e12642e0818d03ba095c12f88db0596123c175c2eb07810b2e12f839507de0b2c1058c8c8597077412f8017093217040c6825707de16e411a8c8c84bf) (ReplayFast.packedGroup 6 0x3d415f892682ef06940c640d180de0344474414d836605320a8c1510dcd034614980d082a324dc082802903b6054402780e9017600742e8855b0cde0b642fb84590fd905d617988e882bb0a8418487d282a30544373415b8f6e078c3c2415789520334063838e82a324dc0828029009e0b5c0ed8151014217da0a8c2d90fd904de444867b0b6e0ef44d7413585ae0c8421541238cf62182090c15107410416163804e82070b1418a40f983ea072207bc3b309160eb2053c11f0f9902864c085c1014d013e02780a105c6013a051c0a31129036e16683e680f70cd42bd407186b207ac5c884a50209013e01c8cbb004a00a4027801d16320d1c1028071104e1fbc50188910f6219ec3508873194e12640d380df053611640288af112de03141244071824e0074158807105b621ca038c34716321a8406f82ff00e1013e65d875f0052009403d804e816f163c1ac840d03d609b41c9804d07021bfc3a887e5049d025e2548ce30c6a264439e80c510720d8c0eb81fc80f71ec44488a0300a6034c4b78af10b1e01ec29e805110e60a6c22c83d303ae0a545c786910ce61efc3b587d505a61c8c3a780b70ade03c41be407b8f622244501805310aa034c4b78af10b1e21cc14d845902be05141e981d70f4222542be889d085e28cc14e86910a2613ac127878e80a7034c2c787e6809f00940148cbb0fde013c093405186c6077c4d6404f9406163c44887b100a2014c25480d70892113c02789ae80a7280c2c787ef00a214f44ae87b111220a645c4810b00a6030406d89af15e225bc0e0829510e61a44339844b0dc61f543b582d30aae1df405b80f7133a03e44518d050f09014e02887ef0f62224450182991712042c44a805910e614f4501858f05322e2444887b100ee014c21786910ce61a4c16882b901f21f543b282ad12dd014e501858f0a7a257444a87ef11221ec444e847500a6060c09180eb05720b440ae867308260264573829480ef14f414c81d703ea072416782b680a71cb429e895d052a1a44339869305a201dc3ea82b901ee23541cf40518f62224450187ef05322e24085889500a212a467180d7089e096444e40518f62224450187ef05322e240858895059a016402980c101b6070436c86170c122274303826b13ca28cc289805080bb0d7c5c840538fde21cc3d888911406163c14c8b8902162254166805900a6060c03d8103042a09ac13c815700ba22742178691012e0edc41f86470a2e279204bc58f033a104c02886490c0e18742e780970f160de453d876a82071ec44488a030b1e1fbc14c8b89021622540e881e7135e2bcc22186ed01921f6444e88051a26064c153883f0d26067446a879f01322d64028407b83061ec44488a030b1e1fbc14c8b89021622540f888b114c20adc23a815b060e0b4444e819d085e03e420980990d220a9c32485cf0325014e3d888911406163c3f782991712042c44a872d00a601ec0e881e7135e2bcc37680c90fb22274402852109ca064c41f88d480a71fbc3d8889114060a645c4810b112a0164135827902ae068c02982b914c20c1c168805d113a10bc54382a703d9017623a810280a7280c3f7872d0f62224414c8b8902162254075812308ea227421784e501f21a440c98763107e1bcc37886e911aa0174029809e80f71cb4166805905322e2431b87b101fa08540f88a61056e03ac168807b113a10bc272830080f711d41c183b100f6048a085c58f06b2137456381eb04da075c0768a750fca1bac38440b9837631b2054c9630c91028e080889c80f702a4216407187420ee40bf80b880bf037c350404f83ae200a01ec32f074100960278137009e009402f82c700e200a419b8937002e00742e8803d0455017e012804f058e0e1c014867b00be096c0ba8323039a0c8419c807b0d4214dc2f480a3044e06e4071c47715ee055203dc409011a0b6c204405f870e017c0dc81b480bf0e1c33d82c700e20b041648323039a0ce408581f9011a038c03d8177058e0e1c33d82c9039a0ce40fc80e305820c8c08584bb026a04842f4805f017e073c1e6423b924a0eac48b407b839a0c8c17c838700f60bf409a823b0d4215d42f487d710be1e5a11dc69f017e017c09085bf0799084e492886d18e629120fcc409052e05de3ac887b0a6d02ee0bb8028804b013c160804f004a21bc05d8137904e04da01ec58f007a00720dac285047502ee01280cb104e013c19b8339039a0be40128299058e20241c380610176109452280ad124e084c12d81f9051e06d447740bb809e0cdc19c81cd05f2009414c82c7101200a412f88cf0fbe0e1c00e8a45124e096c05d842111d20ae41e9825684bf0b244a74025804a013c01482bb026f0e1c11d82910712097a012c025057600a2012c2f1053e013c0e681bd06460a44190831f19de0e1c0308025026e10940fc85370022072a09bc04f070e33bc19181cd053e06f41488029003a163c2e680bb080610fc32040bb80c214dc0568405041a091409d85bb0bfd009614882c700c206f417c86810176109421180250a6e132424040bb80c20a44014801d0b9a0b54165869d093211dc0aa80bb026e0f3c45b81ca85ab0b743f642cb8cd61a2455d8bae853f00a414f82bb85c2023214fc04f19de07340de868105e20a5c264867e852f018423b847d02a90a2e0a9886084ef)))) (q (q (ReplayFast.packedGroup 6 0x2b2c125815f0172075c04282ad023d02164b38085032e104c60385c70235021639f815a80f70074172804505ba01ec0c181a503660ce40448303071a138c28f8403058206cc0d2808906060a341728661082e09f419c838d065a1954460814d05020cd4023887903aa220203dc28d05ca0d0417c831f039a21d44298acb0116018440b815f08461f4c43c82110b26100c0c980a6808b0b04001403d91160b7400a4033802a013c16382d4803304f42ad8b6b0f95005641380330cf6013c0908029006619ec0228025020a202401e804f05ca02ec4a58151119e1f7c14c815f002a006420680a7018601ec0eb86db0e3a02145308983102d0216079808480f71f7c467840d014e030c14c815f15e603445308817195607c412a82f900f628c45e387bd15ea08f43d3407b81821f7c0c5811500f61ba41cb80fb15f5034620680f301ea0444087826d0f7a0e7c1aa88fa814f0a640af89af023e02145308817195609543c9408583ae03d407780ed0db61dec3a7839f0702044c1cb401991d20b340bf8a61102e07c412a80850032045c0cb80a68033130414280c1018601ec08d8049042a182419f81e70f8a082c0a78133003101ee26088cf0fbe060c0cb818b041605540a7878511de018c09986db03821f1200ac0330cf600a402281051012009401e829902be013c17280bb129605441428681119e1f7c21e832d0a7a257403d838b0096005449380d103a2075c1568135032e04a639f811914b22982068c38b0026103429e895d0532057c4d689af15e6030c0688a6103ea1f1c4ba815d0f790346075810f064901ee29e895d0532057c03d81d701a2030c0768129029205760cb818b02ba056a094c10f0291034609a81970e7e029a03dc29902be26044d681290b9e0bdc1b2874d0e7100f60278151006619ec1428045020a009401482c100f603444a580bb033a06940d98339007a02220cec80910de0a640af88cf00860be40e6835d102e022c03080eb057e23a42068193135e07440eb82450e7e170412541938182043c4df815481a30a14068806f042208141c583e50e1a053421484bf052e0ee203dc2c110de0a6440488cf0fbe10f42c2815f00ae010c0c181a503660224123888d00f6252c0a489ad135e2bcc09480770186128c3e341498532057c0eb82ad026b045c077873f12ea047420987bd0fc904a614c815f130226b44d780770b9e030c551407b90120b044378299119e057c03d408586de021207dc36f01ce09441bc8326808b050c019c82702a2013c0128029006601143ef88cf123203ec172894b020a20240298121858221ba07dc2c701f503f614d88af12d903ee4048919119e1f7c160886f00a6007407d80d104de081207dc86f0532246440488cf08b2077c03dc057008606940d9812080af0be446b81cc808b013c0a880250052041402280e9017603a400e82d7050a0b0402b87fb10c201ec34f812907c21fcc112836f05f20734549806103e2083c122407b85ae1f0c19686a10b8215d42f4824b0fe621fc5bd89670c0e0e841dc833903b9015e1608057093204a41f08b6d00f61fac3d4879b01a6282439e85ab12de2bc44ab407b8582015c24c8b6d07c204a4074801d011e03a400e82d70f3a331414c8b89044a0dbc085832307721fd43b6850a80af0b5c074801d0d4217042ba85e9093e015c3f587a90f36034c15a87a118da25bc42d88531596077c0eb807b10c610bc14e8a330d22119202bc2d70d42170424f80e9003a015c047c00300a5015e16b86a10bd215d42e080e9003a0cb43ce8cc5049601c43fa807b0ffa10bc02b84e303ba295c0c1808f08262ff4682809e80af092c1dc83b50c0e0be44b380fb102d01160128105009e0544014858505ae1a04160828500ae18dc07e87fb10c222cc14c815f0326138c0228499056614743e9818305f2010a022c28505ae064c27187fb058214f435085c10aea17a42ac87f306a2077419a81b3008e11fc022890d085a2adc67d40fd8d020b0402b86370b0a14f407f82d7050a05243f5885700a2034c050896f15e207440eb80fd0f6628ac2ac885b052a0d445c78499136e17a43eb8135040d052602b86370b0a0b5c142814909321a7c0c984e30a36147420181830086073403080ad041a09120c9c53d05ae0ee41da8565039a0184346414985ae1614340853d01fe015c31b86a10b8215d42f48a2b0ab2127c103835100a633143fa813583ba0cd40d9804708fe10b455b4057850a0b5c00e83470c0a04d402b81cb00c205240e6804280af0a140ce4033809e064c0a880250052068c31b825f058e00cc33a8941122e201c1de805711ce12146448925188a1a8419983351311015e33a8941100e0b3402b83a109be0be41094057859a25041de8807122e16dc1b78c9f0d4215d4199807b124a11fc4d0835100ae0de441a407b866a1ebc03d4033809e05440d182c70cea250433a8917004a201c0278151050a0ef44658637032600a44f58c73034e1594019801311ce1214510892508c60cd417e833306821a840a48242834f0e8417c81cd01162e243e94033809e054414283bd0c6e00942b289af03a208fc07e813b0bd20ccc0308033040e10b419a804708fe2ada0d1c193065a222400e8997031a0d1c3028c9f033b051c17f8c5483270a8c16b894e831b22244a7417f81d6) (q (ReplayFast.packedGroup 6 0x57c29e858500661274255869b130206ec2ac81d7046e2a8c30a80ef145230c2019c299002a1a0c014853d0ce629542e485d7043a06243a08b0f016a236435482b8801700cc0068027002a01ac005801d000e0a3401082d4801700cc005800c80672f94006c01d002a009c3408007006624646538605001a0b1c02c8013090a0214486806d0069021618e83db08c5016665386d1000e0d1c00a806b0906181c43f8789006b0b044304033803a0054014806b006600d45128059010a001c00a8029115204fc1a381e101a6155202cc029144a0b1432a4035806600540358027006a016405080a5010b0b0432a405f800e0054345868f080101660038997003a00544548895027e0d1c0f080d3014a120c02c812c806b0b1c0934033800e00540358997004e007401482b10532000c5c4803306b2289426e81eb158e07440eb80850b8200d402f8aff047e25d410b87350142263c05982f712e62dca042c0290b2601c202fc2c7006b00a4158800309ba22a40f086a109321862019c299005200545c482b1000601b4003806b132e00d457f803300be03a4050892711d2034c0ac898f135e25bc578809f03ae0bdc04280b30e6a14fc15280ec80bf0ac400a8003000e22a409f80ab068e07840ac805e80670a64014801517120ac4001806d0a7a021c05080d302b211644b78af103ae02cc01940a1802a00a40928808810f0ac400a8003000e00a44548895027e0d1c0f081590142120c02cc6a101be07442de823e806b0054036806b006a0b1c0514035802a01b4003806b132e0b1c01485850a7a005403580071152225444e834703c201642d384750906181c46c856d06f207c401a8214804f2224013891700620ef40438031122e009c1de8c5e810f00a400a86830e32155c5694031911200c203dc3830acd00c600a806b1406009c46587db122e16dc4a78807006203a400e807b01a6021c24d84a511162c1c3c481bf16aa14545b14087941600a203dc8e7059a222c2db8027100e245c00a8c51124a0e0c18585668063253c018801d00f616da018c007002a01ac5018027100e0a141a386050da226dc11d80310026121409b831d03a209141f88139028e1ed2018c01500d6280c36880070c0a0d1c1428483032a1dbc20c8087000e005409c8031079e098c00f40878da218141a38285193e073c0a386230b7a079c0448243079a041c097814b017d002e005801c80f7222c6118014809f30b448b4027802a006e03582c71405001e178800680332234185873106b900263c286e50db61c7c0fd8c7e800f001c014801b03b6266c0434007810e001c00480290036174449b86370176076c0b081ab058a1802004c02903b6006c49b89af01820bbc0e38351001217dc474891907e60eba004c029003618dc49b80bb03b6174400a855b0a8226bc0e380270496127c14c8a0d183a034c06487f700121b84390870503f632f2003c0290032001c474885b03b60b142fb88790fea0a6c22c40078032006c49b80290ba2076c4c08007009e01ec2fb857d124d013e01489370036174400a81db130218dc05d84e914261aac30989cd0ab609c4336845b04d22a52003c029126e006c2e881db0c6e02ec24f855b15e619bc027800708b2212a003c7a9000e1faa027c029003618dc49b80bb03b6174400a81c706a2127c4c0810d106202c43cf874f06fe33740814019810e00a400d85d1126e18dc05d8015093e013c15881db053226bc0018b89019202c400c40f78c0e1aa45f4857881a315fc34284c91025033e07786fc81531a3c2c840a5819a0644254830c813f06fc2398876810b1b8c3ea870f0256293200dc2ef003501ee091886e80bb065c026840f013d014663f80ef03f632ac2b4404f894a176402e4033854a1b6c3ea874f0c2a05ba00dc2f10035001e069896f000d006e01c801d009e01440198017035622a409080290036005c01c88a9014a1a140ed807b123206dc3a282f9135e29140608109124d01ee19d802880670144027801d002a00cc03d8085002a00e445480ab027e21540f0834301be1a8433d85c1194e114438a82fa80f7005400e807b010b0034065407b802a00e401488a9030a04fa028c01d00a2005c0654051806600a4027801d0072076c03d80510caa0214043c5f7019502162c2853d03b610f44c085d90b9603fc57f80851012001e0698006810b1b44050884a80a3005401485850a7a00e40ed82b1053201b44c089af135a17640138345000608b402885f71012249c48c80c301f22a8c36d86e112ea021a028c2990052076c22c805080f700540148039115204fc0f080a10ebd013e00e8039009e005c205404f8066013c00e82c7007222a409387b10052076c00a806d113a040444a84dd0bed013e00e82c7009d014601481db002a16144d6834500a214f407f89810b96176414c89af01921114116895901f21f52027c03911521d7c00b88910f6200a408681db130217642e589b115920d4444a85a700b203dc2018127005200542c280510a7a0a644d780c908861114339851b12b2086c352403d862218aa019c03305e20632019c015060a280c01481db058e04da012c18b032e14640544015802a0bcc02782c10052009400a8033007a013c0a8807b008a0cb404240a78b9a0e442c78c6d019e02e2042c5cd0722163c24f82dd10a6) (ReplayFast.packedGroup 6 0x7c00d8029002200dc018808f0f5100de00f810d087a2bfa018c01f003600a400880d300a6025c014801f0022006c02980150b1e034c4b780b1001610f403580590f4205845c2855110a61a3c5828b0705521ffa00fc015003600a4008858f003e12a43fc8b6d018e1b4c06b896f149e18fc01882b110621ffc582808c8063006c014858f003e004400a84a901ae293c31f844f06a21124336896f19c6289436987f916da031c0018b550ffe1ab424983110fd60c5442d401f803e212c162801f802a006c01480110b1e18dc21e806b0006007c448807500da0a645c4889d0216225413a809f10e5007e00a8003003e1a3c5a28031008e00dc16387ea808f0054001801f0d1e2d14018829b055d00c6008801b0052163c00a80b10d1e032406c82ad15e6110c0d487c0803f000c00f803110a600de01481df0022006c00a858f15e225bc58d800b087a01ac01b805f158e154415240318052004400d80150b1e2bc44b78b1b001610f4035800715e6100200fc003055a0364064801100360054014858f033e02c4579800b087a01ac00387c106be100200dc011087a00c4005c0150d0610f4008802917ce002a008c01f008e0054008801a808f0054008806b003e280c16480470d2e004433f4047802a0044035801f1406011c02682c313d5011e00f8015002201ac50182c9000e007c00a801100d6280c14c82b10356011c342894f002e0fd4204823500860ccc2ba82f915120cac040806300d22914492406988e21e0a031c3fb1185013600f85b6808f248400fc011003e329c1638011003e1fec65988270022007c6538685000e005400b83f508120b044c58915036a21842ba85e905f21fcc1458a8910fe24341958c230f1206fc27b808101ee0fec29b401f803e2f9400f8015002201ac0238855009a0b140d5404d803e0054008806b008e0384026887280b300a400381450ce2286c1b180fc809b0054008806b003e034c014858f104e22443e887b105362c1458a8b8908b2051410181d7170a28ec5bf4047802a0044035801f01c21ec4448804710e621dc0268015002201ac00f80e1061618e457681bf160a1a3c014858f0f622244413800700b22e441af81f3054e063c5a44059802a0044035801f01c20c2c31c81bf0052163c448882709121f741af8be315e9013601485c30b9e0054003868f10ee0c2c58281bf15da07cc15380a9031e153c4d74047802a00a42c7801100d6007c14c8b890f6222440698145170a01641af8713008d007e00f88270d0a001c361401f904e1a140038029009a0074146857f058e06ac03180d3002e0eac50e8927003e11c420f85a70a7607bc4fc4063800e209c2bf828d058e06ac069868505820d0400a80290932018c15a801f083e05f40d6853704ce1c3427d832a80c7005c46787df0b820f7c0d688e90b260d64511844b03ae077c21884330ee5013616082c7009a06aa02cc827002a00a4069816105321f441ea404d802a00a42c78827002201ac003827300b21a3c582806307ea08d40da85c105f22b5c31c86af00d22e441af8363009a034c0b08b8f162a2f04101404d8d1e31bc15e817b038a0132034c827005212243ee835f01a62e12031c01500522c1413987df10de034c5658c23135e2eb40eb817a80b300a42c78015104e00440358007111a0fd411a80d3036a17042ba85e905ee0be45c288c10e6e18e41af84870dc501360df804d091a2dca026c78116f621dc0df878901de0352023c029018a163c01b873c8073005460d8028806f00a40eb801501da1b6c3ea87e50c1618e45778641013a1eaa01ac007002a00a429e860f12ba259a016cb4d16b618e43ea401f80d22392008c011003e1a5c1638cba803f0b1c0164011803e00445f2401f805a0046008801999de050a008c2c10022006400a832d003e10f456582dd0fda1eb4429802b006a0b3430384df119a0c6201ac029002a17342c7800704960d4c14c80290b9a163c00a849f05e6295415c8a790c72054c07780f3091213cc259877b01da2bd2016c0391939007e00f88270059007e01c801f193a006600a82c10cf60064437401f99de1a5c00f8cba805700a400a858f0b9a1a0c003853d0c1e309c2968af8803f0054341801100520bcc16e85cd0b1e1a5c00387ed0f5a007c2368cb505822b2c4298a45049603d4189820312ce0ab435482aa803f004400a8683005217342c78a5509320b7443c801f0fda1eb41798685093e1a5c31b800705822b2c429815f049600ac1ba803700c6114c29980c101ba138c1018c6d131a1aac07981d703fe181c00480e7009a10445c3402b82aa050406080dd017a080c0bc80f508ce32d200fc0150d061a5c0148583105632d2008c01117ca0b1c008801d05aa0cb400f82c11065007e00a857f000e0bcc26481b50d0a0b7417c8a7902a6138c29a846d1101004600e8889007203841638017002a2024160886f0022007c01589270f022232015c343000e11b401a889900561c3445d40358afe131420d86d48057005c44c88ee803f00a400b894f101221bc00a88e9053214f400f892701ea0dec4718a450d52118200fc46d0026209c5e881088023001c2bf828d002a107c06883f30b4e06b40be80110e1a105c24781b70a7614c400f81bd09ee0994131804700560ec4033820d027500ce00a80290532))) (q (q (ReplayFast.packedGroup 6 0x2184383886e807f011c01f838b0e0e002201fc00b10fe1fec185815300f62432000c01b000100be02684d88003247400d802f00160004606402f803600ba00cc019004d00be005802f008200fc430886f05e2013a01fc02f006a00fc023806305e200241c5838500fa181c037801d02e6103411840638082013c49382c704122022020c32f008100fe373832d0006018c02f803f0b82007403582f3095200240b98a31081a092c0c3406b865a01ac1638009101205cc20680d30f42092c324811f0e5501ae25386c31716060c0d780d314621fd2031c0470716137c1978009009f0bcc0bb86c2806b002c659402f803632ec373800b006a183409882c7094e00bc16e83ab110100d601a800b009e1704015802d00b2295425387f2809f017c01a82cd09be036c1328053050a013c11f80190b7a09ea02fc00b00a60a14031804e806b0b1c005832d00d6126402f85c114aa000c48c880910de0eac0b180cb124e002c48c85c1004600d40728173006e1e84206821880bf017c17880470019017e035849900160cb402f802f00da24641d5892680db0f04658406b879e0f14035806d0bea0d0c178800d801a21ba036c06b001601c42e0806d026101c603580230b82002c072848500e601b63418ad3196501ae005806b00e20b7c036848505e201ce437863b111901b602384df007a1b6430383cb026601b2038c2f1026101b624b84e30d5630c45d4406b879e002c0238053050a013c122823f06e62854041839b006101a6282809108cd00ce019806386e6091202fc3cf0016014c142804f048a08fc1b98a1501b50106100804080b300ac01688ee805f17543f5401f803e0072004c009005d001631e800480a707a40024051801205aa027c457000901361f48004808f0c5c00240418b3a001201fc573000900f60b280048077066c00240398a72001201bca85000900d643e800480671b7400240318bf60012016c5e7000900ae2f1800480530dc400240278ac60012011c5ef0009007e2d18004803719e4002401986d6001200ac36d000900462d28004801b10ec446400b8cfa0012004c549000b209c002400785e624c2002c00b000a329c33d8cbb000b002c00288b30cf600144678005050621d2002c2c1000a008c00f8011002a00a4002832d001600342c780190f8621844c7829902be009c01a824b000e31bc64a817a800f0054014801f00220014006858f00160064430802704960cb44c787c3006a0a640af86970036001c0eb81970011009e00f802900160054008829902be1f0c2e785c310fe1a3c0df887701de2162003c0150052007c0088005001a163c0018697065a006c429898f006a00a40ef81d7002a00442c78007131e092c09a800912ce030c20986db0a3e1c74354834a803700a4003813d18da156c0af82f70186150459a40198cf60012006c6970022001c006801d07f21812002c2c1003e00a400c800510de0054008829902be01b43ef801b111a00a429e800b002200541858877015201dc5cc80ce8037007c0148019000a21bc00a80110532057c03689270fbe002c446868f06161e246378877037e027c5cc83b701d603bc27188e902f611ac2c9854103860de42ad8b1107b216b43a04005802a1a0c00f801100520cb400180050caa163c2e6803906d2024c05382ad0c5a04744d14005802a00443418029001601b44c7829902be001429e8585005600cc339801b093a12ac34d89810376075c37e80ef18fe045c65581f70a2a1e9c30a86aa80370a6400a86830052004429e8673001600cc0af898f14aa172401b85d701de31fc21c8cab03ee1e9a002c01100360014013849d09561a6c0148593002a004414c815f131e01b4341800b0062075c156854b0ce600b437e403180520054008829902be01b400589af01861f2c588855f0df21d2c1b240278052005414c815f14aa00dc2a980c3135d001600d8029002a004414c815f131e01b40058027000a00dc24e84ab0d3602e43e581d701da00c201bc029002a004416e8683000e29542e485d7008100160088015000a03bc0288311102d009e14c8015005200440af898f006e1274255869b0376009c05c403780520054008829902be0b74341800714aa17242eb8041043a030c077876b022e1fc440b401b80520054008829902be263c03686830b1e17341b480930036029c156802783ae009a018c6e10df1009e0088015004e00b60778117102e04640cb803c804f002c01487cb1546156200cc019004e004200fc01f0cf6002c26640238cf61a5c005804e803f0b1c13b401b802a1a0c00880290b9a10341b4824b01261b0401186408017004421e800b001a007c21e810d15fe00c400f8015003600a4008802d007600fc0398cdb163e2f4c2be80b70f7500b601882b1003e005400d80290022163c21e806b016200b42548191019a2b8c4c887f9149e12b433883630c7e00dc5aa86ad03ca0954126825315de190c0ab8557191500de00a801b005200442c78b07160a02c421e806b000e1cac57787a6805b004400d80290b1e0054058801f001610f4035800701a601644b787a102c22e140eb81df0aa200b45aa8037160a259a016c029002a00444b780b1003e062c016403780520044003801b002a163c0388879016200c421e806b0d922d5427489670c8622044fd857c8063) (ReplayFast.packedGroup 5 0x9dc000840d050a014c2c480030c6e00341968029039a022c0d98061048a17040158649049e0094213872b015a062c0b3897880530004206828500a600342c48171000618dc014886f0096249c01685c100b2190419a81b0805b0004122823f00c201942b28251066a0cc442688ee8053000c5578001081a0a14029800d0b1205c431b832d05ba012c44080290002091411f806100ca159412883350662213446040298b821904303807f004b00042068589178e009428d4021803600a2004c0210011009e00d891d058e0b0401340298dce00c40164027800200b4006832d004e183c2c48029000600bc20686470066319c36082890e5500ce04c80951382296c4044027805a10f40068aff00620bc4177892b10de20244a58897003e0a4c0698026806310f4004c00d003a0a4c004402f801a0154474402d803600d2004c053003a007c004402980021624178836111d1009e00089af03a207640e98233045e01743e98311025100860008293001a008c01c8053048a00a411f80610472016c10a40199672189200ac0010b121e5439e400d80360032008c24b12cd0036008893100190046179800d9112247400680110196000434282c100320134437894b18462232008c00d05820bc434286c30002000c3428019003a1624196804d0d06183c61386ab02d200442e089688023014c0088027002a32c200cc0230359003616382c10dce247401a8001087a00441428053001a006440480d3004200bc02c88ef007a08fc013824504460f3411c822106a20184018817701120e8c1cd812f029e2f444d089268043000424380d3111a21bc46787df00a60a141968021005a00742c48c23023e00cc000823f048a087c2b28061011207341a48250805b0004029803900460d4411f82451342113c11c821f00c2249c24c803101120e8c03440218002121c1e780d3111a21bc46787df00a60044010801d0b12308c08f802d0067170412586110f421caa016c001079e08fc01382290aca0d44130825113420cd449340218002014c0088039004608fc11c82290062098c0b6401980020a141c5832d094e2db416e86c3009e000c42987ed0306091c53580d3004214741d38b8b15e212bc13f8b8d047a29a403c400d80a6004401580188003222400d8cbb0582006c48e801b0001002601180328003000449882f3000332ec163800d00121b9c0008387008202bc005828500a6010c02f8323039a00ac01680610276089c13d83ff01c5003665d80470002003434282f100161b0c65940099976000401f8041015e0e2c00482f1009b0e1c14281b5089a073201fccbb0016000434282c7007e)) (q (ReplayFast.packedGroup 4 0x3400381ab00361f7c46788e910de2b2c4468b7b00020e1c0da400180020cb417c81cd00ae0adc04581a11825001e16082f305e200040018685001a00141c3801300861b0c56582f905aa0b74429887f148a09744404005858e001c0018009000a000430781ab0016006c090400b8002003407a8c49006d00161788001001a001c00280030036183c00581ab11d2312407a81208017001c002800305e60004006868315f213c4277860f0b1230f45a3832d0582011400587eb10b60dec62488e30ae203c42a282dd04aa19140f2809b1825002e00086850c1e011436186830b12003419680110b8a174c14387410e9201541bd841100a1001e16380090006001c177801b001600042c4860f168e0bc4404891901a61f4400c80150d562b5c244816909e612d43b48778800f003c00d8006801f000c00480010036183c196800b001e233c404891901a61f443558ad7162605a427982c10ef221bc3998c2305ed003e1428685065a06046584009800a000c00e80170dcd0016000800900060074010858d00020a34011857f003e00e401d80530cba00141a88403084a0e640248215058208e413281990482003c0334021802e00340ba4009803a000c2bf803b084a007c16381b506360022001c01b123a0b0400d82c70042009c00386e7005e) (ReplayFast.packedGroup 1 0x2006c65d400191120004001801b129d000e6778001858e0b040008007003624c2000c0070036223416c8003000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2451640 : (runProg 6 (evenMask 217) (s2451640,get4 s2451640 0) p2451640).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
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
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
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
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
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
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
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
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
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
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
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
  intro h26 h28 h30 h44 h58 h59 h64 h84 h92 h93 h122 h188
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u90 := (R u26 Z1288 26)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2451640 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3954,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u84 Z950 84),(R u101 (R u71 Z2000 71) 101),Z2802⟩,⟨⟨(R u71 Z321 71),(R Z4057 u93 93),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u84 Z1215 84),Z2273,Z3052⟩,⟨⟨Z523,Z4126,Z523,Z523⟩,Z1560,Z2418,Z3424⟩,⟨Z754,Z1791,Z2647,Z3756⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3972,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1053,Z2055,Z2834⟩,⟨⟨(R u71 Z362 71),Z4073,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u57 Z1248 57),Z2335,(R (R Z3208 u94 94) u125 125)⟩,⟨⟨(R u92 Z588 92),Z4142,(R u92 Z588 92),(R u92 Z588 92)⟩,Z1588,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3505⟩,⟨Z782,Z1857,Z2685,Z3897⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4008,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1125,Z2124,(R (R Z2880 u64 64) u184 184)⟩,⟨⟨Z440,Z4092,Z440,Z440⟩,(R u92 (R u84 Z1425 84) 92),Z2362,Z3292⟩,⟨⟨(R u30 Z664 30),Z4158,(R u30 Z664 30),(R u30 Z664 30)⟩,(R Z1656 u94 94),(R u57 Z2497 57),Z3612⟩,⟨Z811,(R u101 Z1889 101),Z2753,Z3920⟩⟩,⟨⟨⟨Z287,Z4041,Z287,Z287⟩,(R u71 Z1169 71),(R (R (R Z2195 u44 44) u59 59) u171 171),Z2909⟩,⟨⟨Z479,Z4108,Z479,Z479⟩,(R u30 Z1510 30),Z2381,Z3323⟩,⟨(R u7 Z716 7),Z1730,(R (R Z2567 u58 58) u178 178),Z3668⟩,⟨(R Z887 u20 20),(R u101 Z1932 101),Z2781,Z3936⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3958,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u92 (R u84 Z1001 84) 92),Z2025,Z2807⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4061 u93 93),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u84 Z1221 84),(R u37 Z2278 37),(R u57 Z3112 57)⟩,⟨⟨Z540,Z4130,Z540,Z540⟩,Z1565,Z2427,Z3441⟩,⟨Z764,Z1817,Z2652,Z3816⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3976,(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R Z1075 u69 69) u93 93),Z2059,Z2841⟩,⟨⟨(R u71 Z369 71),Z4077,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u57 Z1254 57),Z2342,Z3231⟩,⟨⟨(R Z621 u5 5),Z4146,(R Z621 u5 5),(R Z621 u5 5)⟩,(R Z1600 u93 93),Z2468,Z3524⟩,⟨Z791,Z1865,Z2694,Z3905⟩⟩,⟨⟨⟨Z141,Z4012,Z141,Z141⟩,(R u7 Z1132 7),(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R Z2885 u64 64) u184 184)⟩,⟨⟨(R u26 Z450 26),Z4096,(R u26 Z450 26),(R u26 Z450 26)⟩,(R u92 (R u84 Z1438 84) 92),Z2368,Z3298⟩,⟨⟨Z693,Z4162,Z693,Z693⟩,(R u37 (R u1 Z1677 1) 37),Z2541,Z3635⟩,⟨(R Z833 u145 145),(R u101 Z1895 101),Z2758,Z3924⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4045,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1177,(R (R Z2220 u105 105) u123 123),(R u57 Z2924 57)⟩,⟨⟨(R Z492 u90 90),Z4112,(R Z492 u90 90),(R Z492 u90 90)⟩,(R u30 Z1514 30),Z2388,Z3328⟩,⟨(R u7 Z725 7),Z1737,Z2613,Z3701⟩,⟨(R u84 Z903 84),(R u101 Z1936 101),Z2788,Z3941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3964 u93 93),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u92 (R u84 Z1014 84) 92),Z2030,Z2813⟩,⟨⟨(R u7 Z338 7),Z4065,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u84 Z1225 84),(R u101 Z2304 101),(R u57 Z3123 57)⟩,⟨⟨Z548,Z4134,Z548,Z548⟩,Z1571,Z2435,Z3449⟩,⟨Z771,Z1831,Z2659,Z3824⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4000,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u30 Z1091 30),(R u57 Z2070 57),Z2855⟩,⟨⟨(R u1 Z392 1),Z4083,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1341,Z2347,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨⟨Z629,Z4150,Z629,Z629⟩,(R u30 Z1609 30),Z2482,Z3598⟩,⟨Z797,Z1869,(R u37 Z2712 37),Z3909⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4016,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u7 Z1141 7),(R u122 Z2157 122),Z2889⟩,⟨⟨Z455,Z4100,Z455,Z455⟩,(R u30 Z1451 30),Z2372,Z3305⟩,⟨⟨(R Z702 u94 94),Z4166,(R Z702 u94 94),(R Z702 u94 94)⟩,Z1712,Z2551,Z3645⟩,⟨Z864,(R u101 (R Z1904 u69 69) 101),Z2766,Z3928⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4049,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1198,Z2254,(R u57 Z2928 57)⟩,⟨⟨Z497,Z4116,Z497,Z497⟩,(R u30 (R u26 Z1518 26) 30),Z2401,Z3359⟩,⟨(R u71 Z739 71),Z1758,(R (R Z2619 u59 59) u179 179),Z3743⟩,⟨Z917,(R u101 Z1940 101),Z2793,Z3946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3968,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1044 u5 5),Z2049,Z2829⟩,⟨⟨(R u7 Z342 7),Z4069,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u57 (R u26 Z1239 26) 57),Z2329,(R u30 Z3167 30)⟩,⟨⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z4138,(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R Z570 u28 28) u44 44) u140 140)⟩,Z1579,Z2450,Z3488⟩,⟨Z777,(R (R Z1844 u44 44) u164 164),(R u84 Z2677 84),Z3868⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4004,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1118,(R u57 Z2083 57),Z2862⟩,⟨⟨(R u65 Z415 65),Z4088,(R u65 Z415 65),(R u65 Z415 65)⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2356,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z652,Z4154,Z652,Z652⟩,(R u92 Z1638 92),Z2486,Z3603⟩,⟨Z802,(R u37 Z1876 37),(R u101 Z2729 101),Z3914⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4037,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u7 Z1149 7),Z2188,Z2901⟩,⟨⟨(R u26 Z460 26),Z4104,(R u26 Z460 26),(R u26 Z460 26)⟩,(R u30 (R u26 Z1505 26) 30),Z2376,Z3318⟩,⟨(R u7 Z707 7),Z1726,(R (R Z2562 u58 58) u178 178),Z3661⟩,⟨(R u26 Z881 26),(R u37 Z1908 37),Z2772,Z3932⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z4053 u93 93),(R u7 Z316 7),(R u7 Z316 7)⟩,(R u84 Z1209 84),Z2262,(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨Z509,Z4121,Z509,Z509⟩,Z1553,Z2411,Z3385⟩,⟨(R u71 Z746 71),Z1765,(R Z2643 u113 113),Z3752⟩,⟨(R Z938 u20 20),(R u37 (R u7 Z1974 7) 37),Z2797,Z3950⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3955,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u84 Z952 84),Z2011,Z2803⟩,⟨⟨(R u71 Z327 71),(R Z4058 u93 93),(R u71 Z327 71),(R u71 Z327 71)⟩,Z1217,Z2274,(R u57 Z3106 57)⟩,⟨⟨Z526,Z4127,Z526,Z526⟩,Z1562,Z2420,Z3425⟩,⟨Z758,Z1799,Z2648,Z3757⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3973,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1056,Z2056,Z2836⟩,⟨⟨(R u71 Z364 71),Z4074,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u57 Z1250 57),Z2336,Z3211⟩,⟨⟨Z594,Z4143,Z594,Z594⟩,Z1589,Z2462,Z3506⟩,⟨Z785,Z1859,(R u84 Z2686 84),Z3898⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4009,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1126 u94 94),Z2126,(R (R Z2881 u64 64) u184 184)⟩,⟨⟨(R u26 Z443 26),Z4093,(R u26 Z443 26),(R u26 Z443 26)⟩,(R u92 Z1427 92),Z2365,Z3293⟩,⟨⟨(R u30 Z668 30),Z4159,(R u30 Z668 30),(R u30 Z668 30)⟩,Z1659,(R u57 Z2499 57),Z3613⟩,⟨(R u1 Z814 1),(R u101 Z1890 101),Z2754,Z3921⟩⟩,⟨⟨⟨Z290,Z4042,Z290,Z290⟩,(R u71 Z1171 71),(R (R Z2217 u105 105) u123 123),Z2910⟩,⟨⟨(R Z489 u90 90),Z4109,(R Z489 u90 90),(R Z489 u90 90)⟩,(R u30 (R u26 Z1511 26) 30),Z2382,Z3324⟩,⟨(R u7 Z720 7),Z1732,(R Z2590 u113 113),Z3670⟩,⟨(R u84 Z891 84),(R u101 Z1933 101),Z2783,Z3937⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3959,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u92 (R u84 Z1004 84) 92),Z2026,Z2808⟩,⟨⟨Z334,(R Z4062 u93 93),Z334,Z334⟩,Z1222,(R u37 Z2290 37),(R u57 Z3116 57)⟩,⟨⟨Z544,Z4131,Z544,Z544⟩,Z1566,Z2430,Z3443⟩,⟨Z765,Z1818,Z2653,Z3820⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3977,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1076,Z2060,Z2843⟩,⟨⟨(R u71 Z370 71),Z4078,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u30 (R u26 Z1293 26) 30),Z2343,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨⟨(R Z623 u5 5),Z4147,(R Z623 u5 5),(R Z623 u5 5)⟩,(R Z1605 u93 93),Z2472,Z3545⟩,⟨Z794,Z1866,Z2700,Z3906⟩⟩,⟨⟨⟨Z156,Z4013,Z156,Z156⟩,(R u7 Z1135 7),(R (R (R Z2141 u44 44) u58 58) u170 170),Z2886⟩,⟨⟨(R u26 Z452 26),Z4097,(R u26 Z452 26),(R u26 Z452 26)⟩,(R u92 (R u84 Z1440 84) 92),Z2369,Z3299⟩,⟨⟨Z696,Z4163,Z696,Z696⟩,(R u37 (R u1 Z1678 1) 37),Z2545,Z3637⟩,⟨(R u65 Z843 65),(R u101 Z1898 101),Z2760,Z3925⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4046,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1182,(R (R Z2222 u105 105) u123 123),(R u57 Z2925 57)⟩,⟨⟨Z493,Z4113,Z493,Z493⟩,(R u30 Z1515 30),Z2389,Z3351⟩,⟨(R Z728 u143 143),Z1750,(R (R Z2615 u59 59) u179 179),Z3703⟩,⟨(R u84 Z906 84),(R u101 Z1937 101),Z2790,Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3965,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u92 (R u84 Z1016 84) 92),Z2031,Z2815⟩,⟨⟨(R u7 Z339 7),Z4066,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u84 Z1226 84),(R u101 Z2311 101),(R u57 Z3124 57)⟩,⟨⟨Z551,Z4135,Z551,Z551⟩,Z1572,Z2437,Z3469⟩,⟨Z773,(R (R Z1839 u44 44) u164 164),Z2661,Z3825⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4001 u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u30 Z1093 30),(R u57 Z2074 57),Z2856⟩,⟨⟨(R u1 Z398 1),Z4085,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1353,Z2351,Z3245⟩,⟨⟨Z632,Z4151,Z632,Z632⟩,(R u30 Z1620 30),Z2483,Z3599⟩,⟨Z798,Z1870,(R u37 Z2714 37),Z3910⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4034 u93 93),(R Z165 u20 20),(R Z165 u20 20)⟩,(R u7 Z1143 7),(R Z2165 u105 105),Z2892⟩,⟨⟨(R u26 Z456 26),Z4101,(R u26 Z456 26),(R u26 Z456 26)⟩,(R u30 Z1457 30),Z2373,Z3306⟩,⟨⟨(R Z703 u94 94),Z4167,(R Z703 u94 94),(R Z703 u94 94)⟩,Z1723,Z2554,Z3647⟩,⟨(R u26 Z869 26),Z1905,Z2767,Z3929⟩⟩,⟨⟨⟨(R u7 Z311 7),(R Z4050 u93 93),(R u7 Z311 7),(R u7 Z311 7)⟩,Z1202,Z2256,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨Z499,Z4117,Z499,Z499⟩,(R u30 (R u26 Z1519 26) 30),Z2404,Z3380⟩,⟨(R u71 Z740 71),Z1760,Z2639,Z3745⟩,⟨Z928,(R u37 (R u7 Z1962 7) 37),Z2794,Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3969,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1046 u5 5),Z2051,Z2830⟩,⟨⟨(R u7 Z343 7),Z4070,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u57 (R u26 Z1242 26) 57),Z2330,(R u30 Z3178 30)⟩,⟨⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z4139,(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,Z1584,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3495⟩,⟨Z778,Z1848,Z2679,Z3870⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4005,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1121,Z2086,Z2863⟩,⟨⟨(R u65 Z418 65),Z4089,(R u65 Z418 65),(R u65 Z418 65)⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2358,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z653,Z4155,Z653,Z653⟩,(R u92 Z1639 92),Z2487,Z3604⟩,⟨Z803,(R u37 Z1879 37),(R u101 Z2736 101),Z3915⟩⟩,⟨⟨⟨Z189,Z4038,Z189,Z189⟩,(R u71 Z1163 71),(R (R (R Z2191 u44 44) u59 59) u171 171),Z2906⟩,⟨⟨Z467,Z4105,Z467,Z467⟩,(R u30 (R u26 Z1506 26) 30),Z2377,Z3319⟩,⟨(R u7 Z710 7),Z1727,(R (R Z2563 u58 58) u178 178),Z3663⟩,⟨(R u26 Z882 26),(R u37 Z1910 37),Z2776,Z3933⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4054 u93 93),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1210,Z2267,(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨Z512,Z4122,Z512,Z512⟩,Z1557,Z2412,Z3386⟩,⟨(R u71 Z748 71),Z1773,(R (R Z2644 u113 113) u123 123),Z3753⟩,⟨(R Z940 u20 20),(R u101 (R u71 Z1988 71) 101),Z2798,Z3951⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3956,(R u1 Z15 1),(R u1 Z15 1)⟩,Z961,Z2022,Z2804⟩,⟨⟨(R u71 Z328 71),(R Z4059 u93 93),(R u71 Z328 71),(R u71 Z328 71)⟩,(R u84 Z1219 84),Z2275,(R u57 Z3110 57)⟩,⟨⟨Z529,Z4128,Z529,Z529⟩,Z1563,Z2421,Z3427⟩,⟨Z759,Z1813,Z2649,Z3769⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3974,(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R Z1070 u69 69) u93 93),Z2057,Z2837⟩,⟨⟨(R u71 Z366 71),Z4075,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u57 Z1251 57),Z2340,Z3225⟩,⟨⟨Z599,Z4144,Z599,Z599⟩,Z1597,Z2463,Z3519⟩,⟨Z787,Z1861,(R u84 Z2689 84),Z3901⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4010,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1128 u94 94),Z2135,(R (R Z2883 u64 64) u184 184)⟩,⟨⟨Z444,Z4094,Z444,Z444⟩,(R u92 (R u84 Z1428 84) 92),Z2366,Z3294⟩,⟨⟨(R Z674 u142 142),Z4160,(R Z674 u142 142),(R Z674 u142 142)⟩,(R u37 (R u1 Z1666 1) 37),(R u57 Z2503 57),Z3632⟩,⟨(R u1 Z823 1),(R u101 Z1891 101),Z2755,Z3922⟩⟩,⟨⟨⟨Z293,Z4043,Z293,Z293⟩,(R u71 Z1174 71),(R Z2218 u105 105),Z2911⟩,⟨⟨(R Z490 u90 90),Z4110,(R Z490 u90 90),(R Z490 u90 90)⟩,(R u30 (R u26 Z1512 26) 30),Z2383,Z3325⟩,⟨(R u7 Z722 7),Z1734,Z2594,Z3689⟩,⟨Z897,(R u101 Z1934 101),Z2784,Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3961,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u92 (R u84 Z1010 84) 92),Z2028,Z2810⟩,⟨⟨(R u7 Z335 7),(R Z4063 u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,Z1223,(R u37 Z2291 37),(R u57 Z3117 57)⟩,⟨⟨Z546,Z4132,Z546,Z546⟩,Z1568,Z2432,Z3445⟩,⟨Z768,Z1819,Z2655,Z3821⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3978,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u30 Z1085 30),Z2061,Z2847⟩,⟨⟨Z386,Z4079,Z386,Z386⟩,(R u30 (R u26 Z1305 26) 30),Z2344,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨⟨(R Z625 u5 5),Z4148,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1606,Z2473,Z3550⟩,⟨Z795,Z1867,(R u37 Z2703 37),(R Z3907 u93 93)⟩⟩,⟨⟨⟨Z159,Z4014,Z159,Z159⟩,(R u7 Z1137 7),(R (R Z2142 u58 58) u170 170),Z2887⟩,⟨⟨Z453,Z4098,Z453,Z453⟩,(R u92 (R Z1443 u90 90) 92),Z2370,Z3300⟩,⟨⟨(R Z699 u94 94),Z4164,(R Z699 u94 94),(R Z699 u94 94)⟩,(R u101 (R u65 Z1692 65) 101),Z2547,Z3639⟩,⟨(R u65 Z849 65),(R u101 Z1899 101),Z2764,Z3926⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4047,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1191,Z2250,(R u57 Z2926 57)⟩,⟨⟨Z494,Z4114,Z494,Z494⟩,(R u30 Z1516 30),Z2392,Z3352⟩,⟨(R u71 Z733 71),Z1752,(R (R Z2616 u59 59) u179 179),Z3706⟩,⟨Z909,(R u101 Z1938 101),Z2791,(R Z3944 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3966,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u84 Z1019 84),Z2033,Z2817⟩,⟨⟨(R u7 Z340 7),Z4067,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u84 Z1227 84),(R u101 Z2317 101),Z3129⟩,⟨⟨Z557,Z4136,Z557,Z557⟩,Z1574,Z2439,Z3470⟩,⟨Z775,(R (R Z1842 u44 44) u164 164),Z2664,Z3854⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4002,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u30 Z1094 30),(R u57 Z2076 57),Z2858⟩,⟨⟨(R u1 Z402 1),Z4086,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1358,Z2353,Z3257⟩,⟨⟨(R (R Z649 u69 69) u93 93),Z4152,(R (R Z649 u69 69) u93 93),(R (R Z649 u69 69) u93 93)⟩,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2484,Z3601⟩,⟨Z799,(R u37 Z1873 37),(R u37 Z2716 37),Z3912⟩⟩,⟨⟨⟨Z185,Z4035,Z185,Z185⟩,(R u7 Z1146 7),Z2170,Z2893⟩,⟨⟨Z458,Z4102,Z458,Z458⟩,(R Z1473 u157 157),Z2374,Z3310⟩,⟨(R Z704 u94 94),Z1724,Z2557,Z3649⟩,⟨Z871,(R u37 Z1906 37),Z2769,Z3930⟩⟩,⟨⟨⟨(R u7 Z314 7),(R Z4051 u93 93),(R u7 Z314 7),(R u7 Z314 7)⟩,(R Z1203 u20 20),Z2258,(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨Z503,Z4118,Z503,Z503⟩,(R u30 Z1520 30),Z2408,Z3382⟩,⟨(R u71 Z742 71),Z1761,(R (R Z2641 u113 113) u123 123),Z3746⟩,⟨Z932,(R u37 (R u7 Z1971 7) 37),Z2795,Z3948⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3970,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1047 u5 5),Z2053,Z2832⟩,⟨⟨(R u7 Z344 7),Z4071,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u57 (R u26 Z1244 26) 57),Z2332,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z4140,(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,Z1585,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3500⟩,⟨Z779,Z1849,(R u84 Z2680 84),Z3895⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4006,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1123 u94 94),Z2117,Z2869⟩,⟨⟨(R u65 Z424 65),Z4090,(R u65 Z424 65),(R u65 Z424 65)⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2359,(R Z3262 u123 123)⟩,⟨⟨Z656,Z4156,Z656,Z656⟩,(R u92 Z1650 92),(R u57 Z2490 57),Z3608⟩,⟨Z804,(R u37 Z1880 37),(R u101 Z2742 101),Z3916⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4039,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u71 Z1165 71),(R (R (R Z2193 u44 44) u59 59) u171 171),Z2907⟩,⟨⟨Z473,Z4106,Z473,Z473⟩,(R u30 (R u26 Z1507 26) 30),Z2378,Z3321⟩,⟨(R u7 Z713 7),Z1728,(R (R Z2565 u58 58) u178 178),Z3665⟩,⟨Z883,(R u37 Z1911 37),Z2777,Z3934⟩⟩,⟨⟨⟨(R u71 Z319 71),(R Z4055 u93 93),(R u71 Z319 71),(R u71 Z319 71)⟩,Z1212,Z2270,(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨Z515,Z4124,Z515,Z515⟩,Z1558,Z2414,Z3388⟩,⟨(R u71 Z749 71),Z1787,(R Z2645 u123 123),Z3754⟩,⟨(R u84 Z944 84),(R u101 (R u71 Z1997 71) 101),Z2799,Z3952⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3957,(R u1 Z17 1),(R u1 Z17 1)⟩,Z969,Z2023,Z2806⟩,⟨⟨(R u71 Z330 71),(R Z4060 u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,(R u84 Z1220 84),Z2276,(R u57 Z3111 57)⟩,⟨⟨Z532,Z4129,Z532,Z532⟩,Z1564,Z2424,Z3430⟩,⟨Z762,Z1814,Z2650,Z3810⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3975,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1072 u69 69),Z2058,Z2839⟩,⟨⟨(R u71 Z368 71),Z4076,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u57 Z1253 57),Z2341,Z3227⟩,⟨⟨(R Z620 u5 5),Z4145,(R Z620 u5 5),(R Z620 u5 5)⟩,Z1598,Z2465,Z3521⟩,⟨Z788,Z1862,(R u84 Z2692 84),Z3902⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4011,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1129,(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R Z2884 u64 64) u184 184)⟩,⟨⟨Z447,Z4095,Z447,Z447⟩,(R u92 (R u84 Z1437 84) 92),Z2367,Z3297⟩,⟨⟨Z687,Z4161,Z687,Z687⟩,(R u37 (R u1 Z1672 1) 37),Z2511,Z3633⟩,⟨(R u1 Z827 1),(R u101 Z1892 101),Z2757,Z3923⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4044,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u71 Z1175 71),(R (R Z2219 u105 105) u123 123),(R u57 Z2923 57)⟩,⟨⟨(R Z491 u90 90),Z4111,(R Z491 u90 90),(R Z491 u90 90)⟩,(R u30 (R u26 Z1513 26) 30),Z2385,Z3327⟩,⟨(R u7 Z723 7),Z1735,Z2604,Z3696⟩,⟨(R u84 Z902 84),(R u101 Z1935 101),Z2786,Z3939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3963,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u92 (R u84 Z1011 84) 92),Z2029,Z2811⟩,⟨⟨(R u7 Z336 7),(R Z4064 u93 93),(R u7 Z336 7),(R u7 Z336 7)⟩,Z1224,(R Z2299 u173 173),(R u57 Z3118 57)⟩,⟨⟨Z547,Z4133,Z547,Z547⟩,Z1569,Z2434,Z3446⟩,⟨Z769,Z1822,Z2658,Z3823⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3979,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u30 Z1087 30),(R u57 Z2067 57),Z2850⟩,⟨⟨(R u1 Z389 1),Z4080,(R u1 Z389 1),(R u1 Z389 1)⟩,(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),Z2346,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨⟨Z626,Z4149,Z626,Z626⟩,(R u30 Z1608 30),Z2479,Z3551⟩,⟨Z796,Z1868,(R u37 Z2708 37),(R Z3908 u93 93)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4015,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u7 Z1139 7),(R (R (R Z2143 u44 44) u58 58) u170 170),Z2888⟩,⟨⟨(R u26 Z454 26),Z4099,(R u26 Z454 26),(R u26 Z454 26)⟩,(R u30 Z1449 30),Z2371,Z3304⟩,⟨⟨(R Z701 u94 94),Z4165,(R Z701 u94 94),(R Z701 u94 94)⟩,(R u101 (R u65 Z1698 65) 101),Z2548,Z3644⟩,⟨(R (R Z859 u89 89) u113 113),(R u101 Z1901 101),Z2765,Z3927⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4048,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1197,Z2251,(R u57 Z2927 57)⟩,⟨⟨Z496,Z4115,Z496,Z496⟩,(R u30 (R u26 Z1517 26) 30),Z2394,Z3353⟩,⟨(R u71 Z736 71),Z1754,(R (R Z2618 u59 59) u179 179),Z3742⟩,⟨(R Z915 u90 90),(R u101 Z1939 101),Z2792,Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3967,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1023,Z2034,Z2821⟩,⟨⟨(R u7 Z341 7),Z4068,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1228,(R (R Z2325 u105 105) u125 125),Z3158⟩,⟨⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z4137,(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,Z1577,Z2444,Z3472⟩,⟨Z776,(R (R Z1843 u44 44) u164 164),Z2676,Z3866⟩⟩,⟨⟨⟨Z88,Z4003,Z88,Z88⟩,Z1112,(R u57 Z2080 57),Z2859⟩,⟨⟨(R Z410 u137 137),Z4087,(R Z410 u137 137),(R Z410 u137 137)⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2354,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R (R Z651 u69 69) u93 93),Z4153,(R (R Z651 u69 69) u93 93),(R (R Z651 u69 69) u93 93)⟩,(R u92 Z1637 92),Z2485,Z3602⟩,⟨Z800,(R u37 Z1875 37),(R Z2722 u181 181),Z3913⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4036,(R u84 Z186 84),(R u84 Z186 84)⟩,(R u7 Z1148 7),Z2181,Z2897⟩,⟨⟨(R u26 Z459 26),Z4103,(R u26 Z459 26),(R u26 Z459 26)⟩,(R u30 (R u26 Z1501 26) 30),Z2375,Z3317⟩,⟨Z705,Z1725,Z2560,Z3651⟩,⟨(R u26 Z873 26),(R u37 Z1907 37),Z2770,Z3931⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z4052 u93 93),(R u7 Z315 7),(R u7 Z315 7)⟩,(R Z1205 u20 20),Z2260,(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨Z505,Z4120,Z505,Z505⟩,(R u30 Z1524 30),Z2409,Z3384⟩,⟨(R u71 Z745 71),Z1763,(R (R Z2642 u113 113) u123 123),Z3750⟩,⟨Z935,(R u37 (R u7 Z1973 7) 37),Z2796,Z3949⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3971,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1050,Z2054,Z2833⟩,⟨⟨(R Z360 u136 136),Z4072,(R Z360 u136 136),(R Z360 u136 136)⟩,(R u57 (R u26 Z1245 26) 57),Z2333,(R u122 Z3201 122)⟩,⟨⟨(R u92 Z575 92),Z4141,(R u92 Z575 92),(R u92 Z575 92)⟩,Z1586,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3501⟩,⟨Z780,Z1852,(R u84 Z2683 84),Z3896⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4007,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1124 u94 94),Z2122,Z2875⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z4091,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,(R (R Z1393 u89 89) u123 123),Z2361,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u30 Z662 30),Z4157,(R u30 Z662 30),(R u30 Z662 30)⟩,(R u92 Z1651 92),(R u57 Z2493 57),Z3610⟩,⟨Z806,(R u37 (R Z1888 u5 5) 37),(R (R Z2748 u113 113) u125 125),Z3919⟩⟩,⟨⟨⟨Z285,Z4040,Z285,Z285⟩,(R u71 Z1167 71),(R (R (R Z2194 u44 44) u59 59) u171 171),Z2908⟩,⟨⟨Z477,Z4107,Z477,Z477⟩,(R u30 Z1508 30),Z2380,Z3322⟩,⟨(R u7 Z714 7),Z1729,(R (R Z2566 u58 58) u178 178),Z3666⟩,⟨(R u26 Z884 26),(R u37 Z1913 37),Z2780,Z3935⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z4056 u93 93),(R u71 Z320 71),(R u71 Z320 71)⟩,(R u84 Z1213 84),Z2272,(R u122 (R Z2998 u90 90) 122)⟩,⟨⟨Z519,Z4125,Z519,Z519⟩,Z1559,Z2415,Z3390⟩,⟨(R u71 Z751 71),Z1788,(R (R Z2646 u113 113) u123 123),Z3755⟩,⟨(R u84 Z947 84),(R u101 (R u71 Z1999 71) 101),Z2800,Z3953⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2451640 ok2451640)
