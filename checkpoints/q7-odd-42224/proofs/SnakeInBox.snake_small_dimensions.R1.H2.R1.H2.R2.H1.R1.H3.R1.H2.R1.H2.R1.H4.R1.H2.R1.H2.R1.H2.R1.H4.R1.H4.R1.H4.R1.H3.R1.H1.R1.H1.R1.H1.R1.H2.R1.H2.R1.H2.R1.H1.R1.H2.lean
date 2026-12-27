import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s2455604 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3506533) (lf 286725) (lf 286725)) (lf 1450121) (lf 8855378520966094717072) (lf 139104127393965)) (node (node (lf 1695919) (lf 16107044871) (lf 1695919) (lf 1695919)) (lf 11216124826914795126800) (lf 104576584825608357357961242) (lf 16577781975)) (node (node (lf 86871553228934) (lf 126456722931776) (lf 86871553228934) (lf 86871553228934)) (lf 140200686117023) (lf 123709957996704) (lf 3547567)) (node (node (lf 53330676293663) (lf 16644751446) (lf 53330676293663) (lf 53330676293663)) (lf 12101532530700077023240) (lf 128108608659657) (lf 3506497))) (node (node (node (lf 4630618117) (lf 3375473) (lf 4630618117) (lf 4630618117)) (lf 129205167038635) (lf 51132995510293) (lf 140203907735787)) (node (node (lf 11879587985) (lf 116558702215196) (lf 11879587985) (lf 11879587985)) (lf 12550824099) (lf 68725987057693) (lf 16980599019)) (node (node (lf 10404369013426501156891) (lf 16107724912) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 869299194305052832) (lf 1876069) (lf 3408153)) (node (node (lf 123708011454609) (lf 138553901154406) (lf 123708011454609) (lf 123708011454609)) (lf 1794243) (lf 16175145161) (lf 3162443))) (node (node (node (lf 1122439) (lf 3391869) (lf 1122439) (lf 1122439)) (lf 6936768500368374268044) (lf 1540282755446358038) (lf 13577312605488510992464)) (node (node (lf 12013723795) (lf 117659287601196) (lf 12013723795) (lf 12013723795)) (lf 172627285327898) (lf 52232909938719) (lf 139105000063164)) (node (node (lf 10477894764999764770828) (lf 138551887888456) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 55530236715013) (lf 130307766132933) (lf 3211559)) (node (lf 8338730055520019054755) (lf 13758931085) (lf 62129722712165) (lf 3424597))) (node (node (node (lf 42334217707533) (lf 12482723847) (lf 42334217707533) (lf 42334217707533)) (lf 11745452199) (lf 136903762043081) (lf 2056439)) (node (node (lf 5704491029) (lf 123157785346106) (lf 5704491029) (lf 5704491029)) (lf 139101174472891) (lf 9371954918371161129118) (lf 3187075)) (node (node (lf 10551960966121102983190) (lf 16912449615) (lf 10551960966121102983190) (lf 10551960966121102983190)) (lf 1630279) (lf 13208364209916567371814) (lf 3359031)) (node (lf 1026915284114751620) (lf 53331750363153) (lf 110016382146554406048989228) (lf 3277151)))) (node (node (node (node (lf 1204357) (lf 3424615) (lf 1204357) (lf 1204357)) (lf 1400875) (lf 5704933395) (lf 9298226494919463764140)) (node (node (lf 2214731785) (lf 16912449543) (lf 2214731785) (lf 2214731785)) (lf 16174686383) (lf 1126021967331868826) (lf 136905708339416)) (node (node (lf 2214780937) (lf 139650862661696) (lf 2214780937) (lf 2214780937)) (lf 1144019871287591070) (lf 7181475939) (lf 3326217)) (node (node (lf 53328528777233) (lf 126458870415456) (lf 53328528777233) (lf 53328528777233)) (lf 119311039013061) (lf 16175145191) (lf 3195205))) (node (node (node (lf 10000343173) (lf 3482023) (lf 10000343173) (lf 10000343173)) (lf 1053937981860438178) (lf 12544200348022960848916) (lf 140203773485287)) (node (node (lf 1204243) (lf 126454307012636) (lf 1204243) (lf 1204243)) (lf 2523172) (lf 68725718491165) (lf 17114816731)) (node (node (lf 102814874558611) (lf 16913031292) (lf 102814874558611) (lf 102814874558611)) (lf 680003) (lf 55531981545509) (lf 3522841)) (node (node (lf 2617548835) (lf 139654083887216) (lf 2617548835) (lf 2617548835)) (lf 1679437) (lf 7315742763) (lf 3293515))) (node (node (node (lf 1122313) (lf 3506557) (lf 1122313) (lf 1122313)) (lf 8707709974640019669132) (lf 122610110881991) (lf 13577312605488242360368)) (node (node (lf 1946329107) (lf 131952938975276) (lf 1946329107) (lf 1946329107)) (lf 1414197357163397146) (lf 105785658223678075989245982) (lf 2089087)) (node (node (lf 103914654638229) (lf 14362001487) (lf 103914654638229) (lf 103914654638229)) (lf 97926681079912863791333380) (lf 1062977070778040484) (lf 3195179)) (node (lf 3020201989) (lf 778319) (lf 59930565189677) (lf 3359063))) (node (node (node (lf 95117487743109) (lf 1105987) (lf 95117487743109) (lf 95117487743109)) (lf 16040452263) (lf 136904298930377) (lf 2056419)) (node (node (lf 85771907383428) (lf 16644522042) (lf 85771907383428) (lf 85771907383428)) (lf 106115557073053) (lf 53332690051105) (lf 3260675)) (node (node (lf 14966595743) (lf 117661971955796) (lf 14966595743) (lf 14966595743)) (lf 127008023060679) (lf 9076870068535266394278) (lf 3506487)) (node (lf 6912598055) (lf 101553901283135817486237712) (lf 139104127639781) (lf 3408225)))) (node (node (node (node (lf 1335431) (lf 3359083) (lf 1335431) (lf 1335431)) (lf 58827831877675) (lf 14430150867) (lf 62129856929839)) (node (node (lf 5436088337) (lf 94568469331996) (lf 5436088337) (lf 5436088337)) (lf 16174686381) (lf 68725718605909) (lf 8389615707)) (node (node (lf 153933775552520) (lf 14362001475) (lf 153933775552520) (lf 153933775552520)) (lf 21475369008) (lf 106993846205060452603936802) (lf 3244303)) (node (node (lf 6510092321) (lf 139653010145376) (lf 6510092321) (lf 6510092321)) (lf 8560262142083443769480) (lf 136905372803301) (lf 3260743))) (node (node (node (lf 11074183301) (lf 3424627) (lf 11074183301) (lf 11074183301)) (lf 59926672416811) (lf 118761551708356) (lf 9372026984762366017742)) (node (node (lf 1812127763) (lf 139648446742556) (lf 1812127763) (lf 1812127763)) (lf 20669825044) (lf 105181121517887267174711324) (lf 2072701)) (node (node (lf 120407194820755) (lf 13893173320) (lf 120407194820755) (lf 120407194820755)) (lf 1728707) (lf 59930162274341) (lf 3277083)) (node (lf 6644097059) (lf 6241755205) (lf 16040960235) (lf 3178833))) (node (node (node (lf 9740205138888510980100) (lf 3408255) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 3288719399) (lf 9076770979996205891734) (lf 1085498367919587504)) (node (node (lf 46731190509587) (lf 105565599039546) (lf 46731190509587) (lf 46731190509587)) (lf 7010609527555859234970) (lf 140202833862871) (lf 210015244632158)) (node (node (lf 846764701413228684) (lf 15301640271) (lf 846764701413228684) (lf 846764701413228684)) (lf 117111478853765) (lf 1062977070777794724) (lf 3457327)) (node (lf 10773348923200854310916) (lf 1827023) (lf 62129722662957) (lf 3539287))) (node (node (node (lf 112711552835717) (lf 14227767303) (lf 112711552835717) (lf 112711552835717)) (lf 35737416622125) (lf 1117015867454554312) (lf 1859763)) (node (node (lf 1237015) (lf 13087801408) (lf 1237015) (lf 1237015)) (lf 864795044787617948) (lf 1585320401457348640) (lf 3350935)) (node (node (lf 12819095703) (lf 131955623329876) (lf 12819095703) (lf 12819095703)) (lf 1646665) (lf 9076870067985174806694) (lf 3440955)) (node (lf 1035923583015338118) (lf 132506252353741) (lf 132507057823949) (lf 3514795)))) (node (node (node (node (lf 873787397950718084) (lf 3211631) (lf 873787397950718084) (lf 873787397950718084)) (lf 96218878664867) (lf 14430134419) (lf 69826438324327)) (node (node (lf 10805715085) (lf 13087506460) (lf 10805715085) (lf 10805715085)) (lf 12953460881) (lf 68725987057749) (lf 8523833403)) (node (node (lf 32437539397651) (lf 15301640259) (lf 32437539397651) (lf 32437539397651)) (lf 12953575613) (lf 15772475619) (lf 3457297)) (node (node (lf 123708011454623) (lf 138553766936676) (lf 123708011454623) (lf 123708011454623)) (lf 1794253) (lf 16712016101) (lf 3408201))) (node (node (node (lf 73735) (lf 3449251) (lf 73735) (lf 73735)) (lf 130303739125901) (lf 118761551593620) (lf 1974385)) (node (node (lf 10403094675) (lf 109962706092076) (lf 10403094675) (lf 10403094675)) (lf 20804059158) (lf 69825498701911) (lf 1711436586065690716)) (node (node (lf 981886983952621714) (lf 125357748158536) (lf 981886983952621714) (lf 981886983952621714)) (lf 55530505183301) (lf 13134568224772871192612) (lf 3522847)) (node (lf 11476983971) (lf 100344827939109294114897932) (lf 16040943787) (lf 3277139))) (node (node (node (lf 900799099506311300) (lf 3539327) (lf 900799099506311300) (lf 900799099506311300)) (lf 7449468967) (lf 119311441764553) (lf 1007715)) (node (node (lf 5704491029) (lf 12482895930) (lf 5704491029) (lf 5704491029)) (lf 9224218816401005428890) (lf 122610245099679) (lf 1148555360443547838)) (node (node (lf 6375612447) (lf 16107044943) (lf 6375612447) (lf 6375612447)) (lf 125908377182341) (lf 61029808365607) (lf 3424565)) (node (lf 11611185285) (lf 62127843418185) (lf 68726792429645) (lf 3244381))) (node (node (node (lf 1302673) (lf 15033171975) (lf 1302673) (lf 1302673)) (lf 62126769446957) (lf 6241869851) (lf 16712130791)) (node (node (lf 5838725143) (lf 116561118134336) (lf 5838725143) (lf 5838725143)) (lf 106115691405487) (lf 123710025179345) (lf 3482023)) (node (node (lf 2214846493) (lf 123159664394326) (lf 2214846493) (lf 2214846493)) (lf 44535120437257) (lf 62129454243913) (lf 3375425)) (node (lf 1908903) (lf 123709085524113) (lf 132507057627309) (lf 3375461))))) (node (node (node (node (node (lf 286739) (lf 3539301) (lf 286739) (lf 286739)) (lf 1908913) (lf 1728595) (lf 9298240007368016167116)) (node (node (lf 927837191354318982) (lf 16107233392) (lf 927837191354318982) (lf 927837191354318982)) (lf 11879702701) (lf 14967070875) (lf 16712130793)) (node (node (lf 117658348609670) (lf 131954281152576) (lf 117658348609670) (lf 117658348609670)) (lf 140200551866543) (lf 123709555343520) (lf 3383707)) (node (node (lf 2214830097) (lf 138552827412566) (lf 2214830097) (lf 2214830097)) (lf 12101532530700077006856) (lf 15638257893) (lf 3522881))) (node (node (node (lf 2483200005) (lf 3408241) (lf 2483200005) (lf 2483200005)) (lf 102816082649251) (lf 1531274456545771588) (lf 140203907735783)) (node (node (lf 14027071633) (lf 117658213859356) (lf 14027071633) (lf 14027071633)) (lf 12550824083) (lf 68725718556749) (lf 16980599003)) (node (node (lf 10404369013426501148690) (lf 2031683) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 1597507) (lf 57731139264581) (lf 3424537)) (node (node (lf 864779649745649808) (lf 139653412798566) (lf 864779649745649808) (lf 864779649745649808)) (lf 1925315) (lf 16712016073) (lf 3195211))) (node (node (node (lf 1237127) (lf 3416479) (lf 1237127) (lf 1237127)) (lf 8707709976289488486564) (lf 1540278906820018198) (lf 13577312605488510992432)) (node (node (lf 12013756563) (lf 123156845821996) (lf 12013756563) (lf 12013756563)) (lf 172631513325610) (lf 69825364418591) (lf 16980590780)) (node (node (lf 10478164982626875818004) (lf 139651399532616) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 55531042086981) (lf 128108474179749) (lf 3227943)) (node (lf 1351717) (lf 15906480269) (lf 68727060930667) (lf 3473749))) (node (node (node (lf 24740957888517) (lf 12483354682) (lf 24740957888517) (lf 24740957888517)) (lf 12819226795) (lf 123709622493385) (lf 2023651)) (node (node (lf 5704425477) (lf 125356808634426) (lf 5704425477) (lf 5704425477)) (lf 103916399599773) (lf 9371950412022486253726) (lf 3195139)) (node (node (lf 10805829787) (lf 16913129596) (lf 10805829787) (lf 10805829787)) (lf 56630687899719) (lf 13208337187768711561254) (lf 3408183)) (node (lf 1368103) (lf 62127843385361) (lf 132507057873125) (lf 3318163)))) (node (node (node (node (lf 1335429) (lf 3457383) (lf 1335429) (lf 1335429)) (lf 32438747504683) (lf 6107619411) (lf 1957999)) (node (node (lf 3288473609) (lf 16912539772) (lf 3288473609) (lf 3288473609)) (lf 132504104607919) (lf 53332555817045) (lf 2056315)) (node (node (lf 1261025489326342152) (lf 13422362691) (lf 1261025489326342152) (lf 1261025489326342152)) (lf 1144019321196232862) (lf 6778806307) (lf 3195149)) (node (node (lf 53330676293661) (lf 131956428636256) (lf 53330676293661) (lf 53330676293661)) (lf 8560262142083443769540) (lf 136904835915977) (lf 3227973))) (node (node (node (lf 13221568645) (lf 3539313) (lf 13221568645) (lf 13221568645)) (lf 1053944579064422562) (lf 1531274456545656852) (lf 131407411994799)) (node (node (lf 1543675923) (lf 131951865233436) (lf 1543675923) (lf 1543675923)) (lf 2523156) (lf 105180088500219139439820828) (lf 17114816699)) (node (node (lf 120407060603027) (lf 17046683715) (lf 120407060603027) (lf 120407060603027)) (lf 811075) (lf 59930430971973) (lf 3162395)) (node (node (lf 2885984291) (lf 16913465468) (lf 2885984291) (lf 2885984291)) (lf 5436448837) (lf 7449960491) (lf 3342667))) (node (node (node (lf 40133315338245) (lf 3539325) (lf 40133315338245) (lf 40133315338245)) (lf 8707709976289488437388) (lf 9076798002144061571270) (lf 13577312604388730732592)) (node (node (lf 172051) (lf 16644407340) (lf 172051) (lf 172051)) (lf 105016045559963) (lf 123710025195735) (lf 1720444884832075870)) (node (node (lf 6936696433977169445004) (lf 14362992726) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 117111747322053) (lf 8707908163813707907236) (lf 3309867)) (node (lf 6778363941) (lf 909391) (lf 68726792478765) (lf 3408215))) (node (node (node (lf 95118293082253) (lf 1597575) (lf 95118293082253) (lf 95118293082253)) (lf 16040583343) (lf 1117015867454570708) (lf 2056403)) (node (node (lf 116558702747794) (lf 138550948364346) (lf 116558702747794) (lf 116558702747794)) (lf 139101174472877) (lf 53332689952801) (lf 3285391)) (node (node (lf 10671579287) (lf 123159530176596) (lf 10671579287) (lf 10671579287)) (lf 7896134315035445444742) (lf 8781695141208057757862) (lf 3522871)) (node (lf 10847144907794593103878) (lf 101553901350691461298487312) (lf 130307900350637) (lf 3440993)))) (node (node (node (node (lf 1335443) (lf 3441003) (lf 1335443) (lf 1335443)) (lf 58827831894059) (lf 14698586323) (lf 69826572574823)) (node (node (lf 5436219409) (lf 102265050841116) (lf 5436219409) (lf 5436219409)) (lf 106114751766673) (lf 51133398294557) (lf 8389615675)) (node (node (lf 153933775536136) (lf 14362894422) (lf 153933775536136) (lf 153933775536136)) (lf 21475368992) (lf 15504023779) (lf 3260687)) (node (node (lf 87046201075363972919820304) (lf 126459138850916) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 12175328519692063703106) (lf 132506789388489) (lf 3293511))) (node (node (node (lf 13221666949) (lf 3506547) (lf 13221666949) (lf 13221666949)) (lf 59926672416781) (lf 118761551708308) (lf 8855513644349823500462)) (node (node (lf 5570224147) (lf 102266124582956) (lf 5570224147) (lf 5570224147)) (lf 2539558) (lf 1826911) (lf 1711436586065690716)) (node (node (lf 120409073868947) (lf 116561655005256) (lf 120409073868947) (lf 120409073868947)) (lf 1859779) (lf 13134568226422340206660) (lf 3326235)) (node (lf 6644129827) (lf 7315497029) (lf 15906726115) (lf 3342673))) (node (node (node (lf 9731907717) (lf 3441023) (lf 9731907717) (lf 9731907717)) (lf 7449485359) (lf 9076798002144061472918) (lf 1085498367919390896)) (node (node (lf 5704425491) (lf 12482797626) (lf 5704425491) (lf 5704425491)) (lf 9224227824150620029098) (lf 123710025162911) (lf 1720444884832075870)) (node (node (lf 846763051944411276) (lf 15302516836) (lf 846763051944411276) (lf 846763051944411276)) (lf 125907571875973) (lf 1892455) (lf 3178801)) (node (lf 11611185315) (lf 1958095) (lf 68727060930637) (lf 3359067))) (node (node (node (lf 112711552966797) (lf 14228185172) (lf 112711552966797) (lf 112711552966797)) (lf 62125695688749) (lf 1794139) (lf 1728691)) (node (node (lf 188435) (lf 109964048269376) (lf 188435) (lf 188435)) (lf 1135012671898730668) (lf 12986944728738600452128) (lf 3416479)) (node (node (lf 14966579351) (lf 16644735060) (lf 14966579351) (lf 14966579351)) (lf 40136939708425) (lf 1908841) (lf 3506491)) (node (lf 1368229) (lf 123709085556881) (lf 132507057823917) (lf 3539297)))) (node (node (node (node (lf 1089541) (lf 3285391) (lf 1089541) (lf 1089541)) (lf 102816082665643) (lf 14698569875) (lf 69826438324271)) (node (node (lf 14026940557) (lf 109961632350236) (lf 14026940557) (lf 14026940557)) (lf 16174817457) (lf 53332555767837) (lf 8255266875)) (node (node (lf 50031738724379) (lf 15302418532) (lf 50031738724379) (lf 50031738724379)) (lf 12953575585) (lf 15504007331) (lf 3490065)) (node (node (lf 106113677893777) (lf 139653278580836) (lf 106113677893777) (lf 106113677893777)) (lf 1925325) (lf 15638241481) (lf 3424585))) (node (node (node (lf 188423) (lf 3187075) (lf 188423) (lf 188423)) (lf 103915728511141) (lf 1761367) (lf 62129856946225)) (node (node (lf 12013707411) (lf 11543371820) (lf 12013707411) (lf 12013707411)) (lf 2040001) (lf 53332690001951) (lf 208915598770268)) (node (node (lf 1286173) (lf 126457259802696) (lf 1286173) (lf 1286173)) (lf 42336097181701) (lf 13134568226422339960868) (lf 3178785)) (node (lf 12013854883) (lf 14027432133) (lf 15772442795) (lf 3342675))) (node (node (node (lf 1155085) (lf 10469212167) (lf 1155085) (lf 1155085)) (lf 11142328842871013457958) (lf 136903762043093) (lf 1007699)) (node (node (lf 172037) (lf 13893058618) (lf 172037) (lf 172037)) (lf 9224227823600260169882) (lf 140202699612319) (lf 1148555359906676926)) (node (node (lf 2080595991) (lf 16107823216) (lf 2080595991) (lf 2080595991)) (lf 7822338331541218279556) (lf 56631493189671) (lf 3473717)) (node (lf 15369347237) (lf 62128917192781) (lf 68726792429613) (lf 3277149))) (node (node (node (lf 1433745) (lf 15033491552) (lf 1433745) (lf 1433745)) (lf 62125695672337) (lf 6376087635) (lf 16712130775)) (node (node (lf 712727) (lf 117660629778496) (lf 712727) (lf 712727)) (lf 106115691405471) (lf 123709958062288) (lf 3490053)) (node (node (lf 35736342749213) (lf 125358687682646) (lf 35736342749213) (lf 35736342749213)) (lf 12101532530700077023300) (lf 62129454227529) (lf 3408193)) (node (lf 1450149) (lf 132505178546321) (lf 139104127590605) (lf 3391845))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3359079) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1908873) (lf 5839167571) (lf 8855504637150434525356)) (node (node (lf 1187857) (lf 2031623) (lf 1187857) (lf 1187857)) (lf 106114751783085) (lf 14698569883) (lf 16712130777)) (node (node (lf 2214780949) (lf 16644571200) (lf 2214780949) (lf 2214780949)) (lf 140200551866527) (lf 1859683) (lf 3178761)) (node (node (lf 4362346525) (lf 139652339056726) (lf 4362346525) (lf 4362346525)) (lf 114912455614661) (lf 136905372803303) (lf 3547567))) (node (node (node (lf 4630814725) (lf 3441009) (lf 4630814725) (lf 4630814725)) (lf 129205167055019) (lf 1531274456545771540) (lf 132507192058031)) (node (node (lf 14027202705) (lf 123155772080156) (lf 14027202705) (lf 14027202705)) (lf 102266595197074) (lf 51132995575837) (lf 16980598971)) (node (node (lf 102815008792731) (lf 2031811) (lf 102815008792731) (lf 102815008792731)) (lf 565315) (lf 59930162520133) (lf 3473689)) (node (node (lf 1008911880453079184) (lf 16644964464) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 1925339) (lf 1925227) (lf 3244363))) (node (node (node (lf 1368199) (lf 3441021) (lf 1368199) (lf 1368199)) (lf 8707655931444491223180) (lf 1540282755446259734) (lf 111225344864161882050265136)) (node (node (lf 7748434236364146507923) (lf 125355869110316) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 172631513325594) (lf 105784551419033653416149022) (lf 139105000063164)) (node (node (lf 10478164982626875768844) (lf 14227767375) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 55531042021381) (lf 130307497435301) (lf 3260711)) (node (lf 3020202019) (lf 663631) (lf 62129722712109) (lf 3490133))) (node (node (node (lf 42334217805837) (lf 12885426183) (lf 42334217805837) (lf 42334217805837)) (lf 16040452267) (lf 136904298930389) (lf 2023635)) (node (node (lf 117108525670547) (lf 126456320278586) (lf 117108525670547) (lf 117108525670547)) (lf 139100906021037) (lf 1843297) (lf 3227907)) (node (node (lf 10805829783) (lf 17046683727) (lf 10805829783) (lf 10805829783)) (lf 98530627489893313900199942) (lf 131407277777095) (lf 3424567)) (node (lf 3154436131) (lf 62128917192721) (lf 139104396091627) (lf 3342687)))) (node (node (node (node (lf 1597573) (lf 3506535) (lf 1597573) (lf 1597573)) (lf 32438613270563) (lf 5839151123) (lf 62129856929895)) (node (node (lf 5435957257) (lf 17046683655) (lf 5435957257) (lf 5435957257)) (lf 12953460909) (lf 68725987057755) (lf 8523849851)) (node (node (lf 153933775552532) (lf 14227767363) (lf 153933775552532) (lf 153933775552532)) (lf 1581121) (lf 7181492323) (lf 3162383)) (node (node (lf 4362346513) (lf 16644833376) (lf 4362346513) (lf 4362346513)) (lf 8560226109437932765320) (lf 16712016103) (lf 3211591))) (node (node (node (lf 10000375941) (lf 3359091) (lf 10000375941) (lf 10000375941)) (lf 1417261) (lf 119311307530437) (lf 140203773485231)) (node (node (lf 1812111379) (lf 16644276252) (lf 1812111379) (lf 1812111379)) (lf 20669825044) (lf 105181121531399715726983196) (lf 16846250171)) (node (node (lf 120409073885339) (lf 17047249022) (lf 120409073885339) (lf 120409073885339)) (lf 1614019) (lf 59930430971941) (lf 3195163)) (node (node (lf 6644080675) (lf 17047683198) (lf 6644080675) (lf 6644080675)) (lf 6241787981) (lf 7181459499) (lf 3440973))) (node (node (node (lf 4899020805) (lf 3359103) (lf 4899020805) (lf 4899020805)) (lf 1433647) (lf 8191327264458147414166) (lf 132507192107217)) (node (node (lf 5704425491) (lf 138550008840236) (lf 5704425491) (lf 5704425491)) (lf 105015911211163) (lf 140202833862875) (lf 210015244730478)) (node (node (lf 720662262378037388) (lf 15033172047) (lf 720662262378037388) (lf 720662262378037388)) (lf 125907840344261) (lf 1044961022799544484) (lf 3326251)) (node (lf 55528357404677) (lf 1712335) (lf 68727060930661) (lf 3424599))) (node (node (node (lf 112711552868493) (lf 13422362631) (lf 112711552868493) (lf 112711552868493)) (lf 8781505959783715651750) (lf 1117012018962530504) (lf 2056371)) (node (node (lf 116558232961156) (lf 139650460008506) (lf 116558232961156) (lf 116558232961156)) (lf 139101174472861) (lf 1585320401457348688) (lf 3293443)) (node (node (lf 12819095707) (lf 125358553464916) (lf 12819095707) (lf 12819095707)) (lf 8486430125394151096454) (lf 9076843046387410583718) (lf 3359035)) (node (lf 15503515811) (lf 123709085556937) (lf 139104127639725) (lf 3473761)))) (node (node (node (node (lf 1597587) (lf 3457387) (lf 1597587) (lf 1597587)) (lf 10994736874783114616866) (lf 14295916691) (lf 62129856897071)) (node (node (lf 82209907429036952849055752) (lf 105563585773596) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 132504104607917) (lf 68725718605853) (lf 8523833451)) (node (node (lf 1269787) (lf 15033172035) (lf 1269787) (lf 1269787)) (lf 175926222913568) (lf 15772459235) (lf 3293455)) (node (node (lf 106113677910173) (lf 131956697071716) (lf 106113677910173) (lf 106113677910173)) (lf 1695949) (lf 16175145189) (lf 3342663))) (node (node (node (lf 13221798021) (lf 3539315) (lf 13221798021) (lf 13221798021)) (lf 11068532857727317475340) (lf 972894631594852500) (lf 9372026984762365821102)) (node (node (lf 10109185061857406386195) (lf 105564659515436) (lf 10109185061857406386195) (lf 10109185061857406386195)) (lf 2539542) (lf 53332690034775) (lf 208915598884972)) (node (node (lf 837756402579759250) (lf 117661166649416) (lf 837756402579759250) (lf 837756402579759250)) (lf 1613893) (lf 13134568226422340206628) (lf 3490077)) (node (lf 10699552938607316860963) (lf 7315628109) (lf 16846266603) (lf 3195219))) (node (node (node (lf 13490004101) (lf 3473791) (lf 13490004101) (lf 13490004101)) (lf 3154468903) (lf 9076798001593970114710) (lf 1085498367650955440)) (node (node (lf 1946329093) (lf 13087752250) (lf 1946329093) (lf 1946329093)) (lf 9224227824150620029082) (lf 140202833862815) (lf 1148555360443678942)) (node (node (lf 846764701413179532) (lf 15435874383) (lf 846764701413179532) (lf 846764701413179532)) (lf 125908377247941) (lf 61029942616103) (lf 3375413)) (node (lf 15369281699) (lf 1712209) (lf 68727060930605) (lf 3178845))) (node (node (node (lf 918820095555379332) (lf 14362001415) (lf 918820095555379332) (lf 918820095555379332)) (lf 62126769446959) (lf 6376104027) (lf 1126035161941164210)) (node (node (lf 5838659603) (lf 12885549120) (lf 5838659603) (lf 5838659603)) (lf 1135011022429847708) (lf 1585320401457250336) (lf 3449251)) (node (node (lf 14966841503) (lf 138552693194836) (lf 14966841503) (lf 14966841503)) (lf 44535120453641) (lf 62129454243941) (lf 3522875)) (node (lf 1450151) (lf 132505178579089) (lf 139104396091597) (lf 3309923)))) (node (node (node (node (lf 2483101701) (lf 3309935) (lf 2483101701) (lf 2483101701)) (lf 102815948431523) (lf 1744981) (lf 110620845065368920025317422)) (node (node (lf 10805715081) (lf 10469629980) (lf 10805715081) (lf 10805715081)) (lf 16174686353) (lf 68725987057741) (lf 8255135803)) (node (node (lf 50031738707987) (lf 15435874371) (lf 50031738707987) (lf 50031738707987)) (lf 12953559201) (lf 15772442787) (lf 3358995)) (node (node (lf 123705863938193) (lf 131956831289446) (lf 123705863938193) (lf 123705863938193)) (lf 1794255) (lf 136905372803273) (lf 3457353))) (node (node (node (lf 319495) (lf 3219847) (lf 319495) (lf 319495)) (lf 130304812884133) (lf 52232641470487) (lf 62129856913489)) (node (node (lf 14161191059) (lf 13892943916) (lf 14161191059) (lf 14161191059)) (lf 2031808) (lf 69825498701855) (lf 139105067180221)) (node (node (lf 51129237069845) (lf 131954818023496) (lf 51129237069845) (lf 51129237069845)) (lf 55531042054213) (lf 130307497681093) (lf 3359011)) (node (lf 12013887651) (lf 15906513101) (lf 9224444023324234498218) (lf 3375445))) (node (node (node (lf 24740152582149) (lf 10470088732) (lf 24740152582149) (lf 24740152582149)) (lf 12819243183) (lf 123709622509769) (lf 811091)) (node (node (lf 5704425477) (lf 116560715481146) (lf 5704425477) (lf 5704425477)) (lf 106115557187757) (lf 140202699579551) (lf 1148553160883421374)) (node (node (lf 6375596059) (lf 2031695) (lf 6375596059) (lf 6375596059)) (lf 8412634141899923931268) (lf 61029808136231) (lf 3506485)) (node (lf 15369281669) (lf 53331750395921) (lf 59930162339885) (lf 3211615))) (node (node (node (lf 1302663) (lf 15301640199) (lf 1302663) (lf 1302663)) (lf 62126769446929) (lf 6376087579) (lf 17114783975)) (node (node (lf 5838659603) (lf 123158187999296) (lf 5838659603) (lf 5838659603)) (lf 140200686117051) (lf 1013431976446263456) (lf 3514795)) (node (node (lf 4362346527) (lf 126458199326806) (lf 4362346527) (lf 4362346527)) (lf 12101424440460528091144) (lf 132506789404901) (lf 3440961)) (node (lf 1351817) (lf 132506252353681) (lf 139104127590573) (lf 3424613))))) (node (node (node (node (node (lf 1106053) (lf 3408231) (lf 1106053) (lf 1106053)) (lf 1044931881714614408) (lf 6107603027) (lf 9298240007368015970476)) (node (node (lf 1140957193) (lf 2031751) (lf 1140957193) (lf 1140957193)) (lf 12953460911) (lf 16846119067) (lf 16712016089)) (node (node (lf 1543675913) (lf 138551351017536) (lf 1543675913) (lf 1543675913)) (lf 864796144299262110) (lf 6913040483) (lf 3211529)) (node (node (lf 6509830173) (lf 125359358771296) (lf 6509830173) (lf 6509830173)) (lf 119311039013063) (lf 132506789404873) (lf 3178821))) (node (node (node (lf 78582687194285503361908741) (lf 3457393) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 129205167022243) (lf 1531270608053633044) (lf 140203907735727)) (node (node (lf 7674638256168252833928) (lf 125354795368476) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 20669825044) (lf 68725718556701) (lf 17114816747)) (node (node (lf 120407194837147) (lf 16912449603) (lf 120407194837147) (lf 120407194837147)) (lf 581699) (lf 59930162520101) (lf 3490073)) (node (node (lf 1335331) (lf 138554572243056) (lf 1335331) (lf 1335331)) (lf 1053962173398220994) (lf 7449976939) (lf 3260747))) (node (node (node (lf 1630343) (lf 3473789) (lf 1630343) (lf 1630343)) (lf 8707709976289488486540) (lf 119311441748167) (lf 13577312605488510795824)) (node (node (lf 1220629) (lf 126455380754476) (lf 1220629) (lf 1220629)) (lf 1414197357163397146) (lf 105785658228184424664121374) (lf 16980476092)) (node (node (lf 88521223397517) (lf 14228774996) (lf 88521223397517) (lf 88521223397517)) (lf 97926090784102505085681668) (lf 1062977070778040516) (lf 3326247)) (node (lf 6778298403) (lf 647239) (lf 68726792478821) (lf 3539285))) (node (node (node (lf 9887652997286160605188) (lf 12886007872) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 12819226791) (lf 136903762026697) (lf 2023603)) (node (node (lf 117108525670533) (lf 131953878499386) (lf 117108525670533) (lf 117108525670533)) (lf 139100906021021) (lf 53332690051153) (lf 3252619)) (node (node (lf 12819112095) (lf 17047347326) (lf 12819112095) (lf 12819112095)) (lf 98531217785703672605851654) (lf 9076870068535266394310) (lf 3473719)) (node (lf 6912532515) (lf 101553310987325458780586000) (lf 132507057873069) (lf 3375457)))) (node (node (node (node (lf 1204359) (lf 3539303) (lf 1204359) (lf 1204359)) (lf 58826892337187) (lf 102157552558725185994768402) (lf 69826572574827)) (node (node (lf 3288604689) (lf 17046757502) (lf 3288604689) (lf 3288604689)) (lf 11879686289) (lf 53332555816989) (lf 8389615723)) (node (node (lf 153933104447496) (lf 14228676692) (lf 153933104447496) (lf 153933104447496)) (lf 175926222913568) (lf 6913024035) (lf 3211535)) (node (node (lf 6509830161) (lf 138553498501216) (lf 6509830161) (lf 6509830161)) (lf 8560262138234951729288) (lf 15638257865) (lf 3227975))) (node (node (node (lf 13221601413) (lf 3391859) (lf 13221601413) (lf 13221601413)) (lf 26941055131685) (lf 119311307415701) (lf 140203773452463)) (node (node (lf 5570207763) (lf 138548935098396) (lf 5570207763) (lf 5570207763)) (lf 20669825044) (lf 105181121531399715726917660) (lf 16846119099)) (node (node (lf 102815008776339) (lf 13422420040) (lf 102815008776339) (lf 102815008776339)) (lf 1630403) (lf 57731139018789) (lf 3244315)) (node (node (lf 2886000675) (lf 139654889193596) (lf 2886000675) (lf 2886000675)) (lf 7315529805) (lf 109412288176133265261609002) (lf 3457357))) (node (node (node (lf 4899086345) (lf 3383707) (lf 4899086345) (lf 4899086345)) (lf 3288719403) (lf 9076798002144061571222) (lf 1085498367919587536)) (node (node (lf 1946329107) (lf 139649520484396) (lf 1946329107) (lf 1946329107)) (lf 102816351084699) (lf 123710025195679) (lf 210015244730462)) (node (node (lf 846764701413228692) (lf 15034081376) (lf 846764701413228692) (lf 846764701413228692)) (lf 125908377215173) (lf 1062975421309026468) (lf 3457325)) (node (lf 6778298373) (lf 1695943) (lf 62129722662989) (lf 3490135))) (node (node (node (lf 95118293049477) (lf 1695879) (lf 95118293049477) (lf 95118293049477)) (lf 1450033) (lf 1117015867454570696) (lf 1859795)) (node (node (lf 116558702747780) (lf 12885450816) (lf 116558702747780) (lf 116558702747780)) (lf 139100905906333) (lf 12986944728738600452128) (lf 3326211)) (node (node (lf 14966579355) (lf 126458065109076) (lf 14966579355) (lf 14966579355)) (lf 8486466157489704943750) (lf 9076870068535266164902) (lf 3391803)) (node (lf 15503581351) (lf 132505178579145) (lf 139104396091621) (lf 3490145)))) (node (node (node (node (lf 1597603) (lf 3309933) (lf 1597603) (lf 1597603)) (lf 10994736881380318601250) (lf 14698602707) (lf 69826572574767)) (node (node (lf 9731940489) (lf 10469531676) (lf 9731940489) (lf 9731940489)) (lf 132503030833297) (lf 53332555767885) (lf 8523833435)) (node (node (lf 32437673631771) (lf 15033983072) (lf 32437673631771) (lf 32437673631771)) (lf 175926222913568) (lf 15369789603) (lf 3326223)) (node (node (lf 123705863954589) (lf 16644866148) (lf 123705863954589) (lf 123705863954589)) (lf 1679555) (lf 136904835899593) (lf 3375433))) (node (node (node (lf 7231862348606289805445) (lf 3252619) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11068532859376786243596) (lf 117112082825364) (lf 9372022478413690945710)) (node (node (lf 10134659219) (lf 11543273516) (lf 10134659219) (lf 10134659219)) (lf 20804059158) (lf 69825498701915) (lf 208915598884956)) (node (node (lf 981871590655615122) (lf 123158724870216) (lf 981871590655615122) (lf 981871590655615122)) (lf 46734412161093) (lf 13134550210374361710628) (lf 3359007)) (node (lf 12013838499) (lf 7315496973) (lf 15906726059) (lf 3227987))) (node (node (node (lf 13490069641) (lf 3506559) (lf 13490069641) (lf 13490069641)) (lf 7449468971) (lf 123709622509781) (lf 1085497268139327664)) (node (node (lf 237589) (lf 109963645616186) (lf 237589) (lf 237589)) (lf 9224227824150619963546) (lf 140202699612375) (lf 1148555360443678910)) (node (node (lf 2214846487) (lf 15436734566) (lf 2214846487) (lf 2214846487)) (lf 117111747289221) (lf 57731273252903) (lf 3391797)) (node (lf 125905692565667) (lf 53331750395977) (lf 62129722466349) (lf 3195229))) (node (node (node (lf 9961593105864873607174) (lf 14362402902) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 35737416605713) (lf 6241869907) (lf 17114800375)) (node (node (lf 253975) (lf 13893107776) (lf 253975) (lf 253975)) (lf 1135012671898615964) (lf 1585320401323032608) (lf 3457285)) (node (node (lf 1318945) (lf 139652204838996) (lf 1318945) (lf 1318945)) (lf 57729259986953) (lf 57731273498697) (lf 3350935)) (node (lf 1368201) (lf 132506252353737) (lf 139104396091565) (lf 3342691)))) (node (node (node (node (lf 4630585349) (lf 3342703) (lf 4630585349) (lf 4630585349)) (lf 129204227498147) (lf 51132995625029) (lf 132507192090855)) (node (node (lf 14026940553) (lf 13892812828) (lf 14026940553) (lf 14026940553)) (lf 132504104607889) (lf 53332555702301) (lf 17114833147)) (node (node (lf 10404368998033204142098) (lf 16107044931) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12953460897) (lf 8634112179769926238370) (lf 3375385)) (node (node (lf 123708011454621) (lf 16644882534) (lf 123708011454621) (lf 123708011454621)) (lf 1925327) (lf 16712081641) (lf 3490121))) (node (node (node (lf 581639) (lf 3375485) (lf 581639) (lf 581639)) (lf 130303739076749) (lf 1540282755446358086) (lf 62129856913457)) (node (node (lf 10403111059) (lf 116559775957036) (lf 10403111059) (lf 10403111059)) (lf 1531963) (lf 69825364451415) (lf 16980590828)) (node (node (lf 51129505521685) (lf 16644636744) (lf 51129505521685) (lf 51129505521685)) (lf 46734143692805) (lf 130307497681061) (lf 3178789)) (node (lf 15235113123) (lf 15906480325) (lf 1941613) (lf 3391829))) (node (node (node (lf 24740957921293) (lf 11543085063) (lf 24740957921293) (lf 24740957921293)) (lf 16040468655) (lf 136904298930391) (lf 203417839222866)) (node (node (lf 696341) (lf 117660227125306) (lf 696341) (lf 696341)) (lf 106115557187741) (lf 8265145767599913156766) (lf 3162371)) (node (node (lf 6375596055) (lf 2031823) (lf 6375596055) (lf 6375596055)) (lf 8412670172895966150788) (lf 13208364209916567371846) (lf 3522869)) (node (lf 125905692565637) (lf 62128917192777) (lf 68726792233005) (lf 3244383))) (node (node (node (lf 1695903) (lf 15301927012) (lf 1695903) (lf 1695903)) (lf 11215908654132681342992) (lf 6107586587) (lf 17114783959)) (node (node (lf 5838725143) (lf 125357211287616) (lf 5838725143) (lf 5838725143)) (lf 140200686117039) (lf 123709958062240) (lf 3522821)) (node (node (lf 6509830175) (lf 131955757547606) (lf 6509830175) (lf 6509830175)) (lf 12101532526851584983048) (lf 136904835916005) (lf 3473729)) (node (lf 1908901) (lf 8265082710607389065360) (lf 130307497500845) (lf 3457381))))))
set_option maxRecDepth 524288 in
private def p2455604 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d54381876d0d162d4c4c88b6516d2250c59d84270cba14e40c8830f04620b0a5b4c461130a06445b3c0fb02192d962b98a73067a2d8e2d1894294e729cc29b4b618d3e2d5c4848b5f830a2d761558b5b8eae1bcc3bd831296b3168c3444b578d3e2d5615d89ac96a711a422f8943130a2d4619e8a7a969b126c5a5c33d08552d1606f869f169626445a688b1168a0aa43ab86f30ef61b1c1768a0112112d2e34f8b4505522d2c4d64b4d8d3e2d141548b4d13592d3e0ed8548969b03843ae86fd0f8a19a45a58991093616642a3833508552d2e3ae86fd0f8a2d2c4a185990cc21a2459d845f084e10144c24b4b8cc22d262348b478b2e1a225a2c69f135a19a40e18a3696870bac3634b418d3e24b44b38abf0bf618044cd8a07119d2cee3348335067a2cea124c2ef04912cfe06f8426849301cc0a98249022a08241634b3d8536195a59dc54713352ce630086c68f431a7c4968967157e19ac3d04b378bf6152259ac3550a9d1e9e3ed86eb87261bac3d34b3380e6092a598c7f10e4d2cbe33486be965b0d4c2a649e393c61c8a595c2e504420922582c5130b062c12594c5130d020da42c0856c964f19e42c58aea964709e42ea8b2295732ae435a4b258ae614cc29d8507039616344634b238d261ad4590c9f106212c7e01d803d056d2c7629a86590d692c6e23284389633037c1584b17909e1f2258ac35508612c4e20984369623144c1a785810a992c3e0ee83590a992c3630f85190acd2c2e265841708952846508876c961327ec57a4b07882610c2582c1d50a912136426884f0ea92c0e4f2883e85130a240414b018bc614542a34aff8a3607b42b64afd8cd21b5a54fc69f153d2bee2d086568f430d2c218429f853e0a2c04146e18dc21e841c94af98c2612e43684af787ca192a57ac68d0d692bce1578af193f61ad2577c83910892bb60b68134957b1b1c36185e50bea2af2575c369153619bc2b64ae982de120c2704ae7880a1102572c0df05552b8e34c82c295c3276429b4adf908a1f0641c87c095bb0d3c2a34adb8c26190256cc36908a92b5e3d183928e6b1bf439a4ad586060c140414ad391fe17bc4814ad189a219fc36c4acf8cd6113a566c7030eda0b12565c21d05b12b26208843295130be45444aad89721b3a0b1c16305aa0b640b38aac958f0a0c0414ac585ce1b0a561c59d0d112b063378432957f1a8455ec6a3074d2aee17686c289e711f423c84f295731b3c55bca35107d2ad617f83010105295e24c84f6900b295c4024ab3941e109a558c6770d112abe50782ae955b098c0414aab8a26151a554c5fd0a912a9e289854c954b17bc2a44aa3852217dc32b41a389f6140c0b481a295430efc35f4a9f8c461b5a54ec69f0d7d28fe51f87568f23206c3c84a9b86d21a042284a3f8de628fa54cc68d0bb61ad254bc6930d6d2a5633c867b06dd2a4e33185489523198416a4a8f9052211a546c34f0a992a1654287fe95170ab44ef853680eb090412183c300e92a2617d8082950f09740b38082950b0abc37c875a8e9f20a43a74a83850e020a411c8230ff7210c3fd4a818de61fa427b4a7f882610ca37ac6f50fd529f6250814494f710142134a7989a219fc2274a77894e1ae253ac1db040d29ce32e8426948313dc52087be94e329c41468291120529c645a829b119129be2fe86c094db0c3c153c2a714d726fc3bd4a69907a1d22487c90f0031299e1fb839094cb21cc4a380828ffb20e43fe48d591aa218c00c4a638dea1f042154a61853619422aac5550d9915662ac86cc8e8b206c3a24a5f8cf215fc3444a5d946a1f9a52dc5170a9929660b7813694af213c4104a55856a0434529c761109e1c7a528c07707261c3c41e87a2885b19bc216854c949f0c4c526c9e70569292e2c88688949311942194a4793e20c5a4f4c9e9062129163c087ef8fe21fba521c4f11082290642187e8947f1dec18b4a3d8822114251dc9ef104528e651a8820943f287c4264809907220223b5c7010ed528de2cc8548946b213c4264a33901228c641c8852945f144c2c18568817f05ac05f8100945b184c3214a2b8de628a63ab82a6944f10442274a2590a61d9641c87649447214c41c87cc9443104c33a4a1f909e1de250ec7010ebd286e208844a943319342804a17821e1d5c50ac8430e41284e2df86b49423213c41f4a0f93f21d72506c7030806282e416865e9413101425384248e0b01dc028870d10761c1238bc06b04951bc603b86f10e2d281e0e582a8837306e40f84a038b22280a502c335084d280e2f985489403064418949ff8d7227f615589fb939621124fcc6fd0f8927de2cf865693e706444f949f593e20c4a4f9c3130d6e27c63bd89ef908621024f6c41b0ce927ae427880493d30acc4f3c77913cb213c3b049e390721df24f0c00500ee1b8c41e870e8dcf0014372c6e70dc9277e3ad89dd90521ffa4edc53513b31ffc37c875b05511e0e380878293af03c415a49d590861efa4e9c07900f60c1a4e8c00507261b9441b87a4939f1df44e6c2a913971bd43ac49c987fa0a7432a49c7800a1bc437749c58d261ad24e1c12d05b127063b082b4937f210c3ab49bd85221942140c07705021d4e386883b0ea526ee0ce819701050e8e1d18018937303ec22149b783d218542b049b587b6127c27b49b3869e10c24d8c2790621) (ReplayFast.packedGroup 6 0x2af20b1c07f02c51c1601c870495d71a045754b9d8cfa2ef22a5c5830a952cae33d8b9c964f104c2444a9588c22c9a0f5c5ed165500f601e81ea881f0ca42074511865614421f4c3c507d10d2619283488c3b0f2c30e44c987921322262c3c90989131e1e484c6868f0c941a34051807201421b3c03f06cd0d9601f836487cf0f141f343eb878a0faa200c32f15290d6e196835a80b3010402c43ff879a1002130c3cd07fd040602181008207010c08141b984c206e2319c3d30c6507c602281f089c30f44270435d865a0d72318c3d30c6118d61e986348a3f0ccc28f44df87a2137a1b7c32f06dd0dae197836a8c6f0f4c31b436d865e0db25dac26517692ba61e88ae8817f010c05f45618c26141c2b04c0189a213fa5ffc68106d2159a5fec40517f703ec220466d8cda01da229c4a708a52a9e2c18aa697f3144c2a44bf783de09b25fac0fb11bd1b8e3718004909b2134155421f843e090a3bac7850ee92fce3aa876d909e1db2543c0a1150d2b1e1478ac68dbf00140e886df10761cfa5f8c3f708ba13ea5f7c499179f2f3c5474a0b909e282a5f6c11f058d1fde0f182b68ddf001428886ef0eee1fda5f5c21d05a52fa635682d290330a3c04146e5823e0014372872e8f470e4c30e87a3107a20625f3c44f0cde15a23a4c1c305591cb6259844a800720f43968749023e000c10a4be5880a25fa5f1c6ad04420b4a5f0c5f30aa12f7e2ca865697bb01dc386883b0e752f6e3408a2e977317cc0ed855095fb184c472445381c22ee2226c44d0cca114a389c68106d2114a336c81b0e250b5e3118afd17410b4616b866d05a12f6647088ed0972237a1afc32d06bd2f5e02b80a697ab18842f38652959f19fc268845d159e1b625e9c36908951d7e3c2875f05512f4634686b6979f196c3594bcd83c60aca541c1db154d152e0ed85130a951d6620284248dbb1a343ac429985322a0a36dc6dd0cc21b6a5e5c5951793178c5e3c5150a912f161e983cd0ca92f0e35b865b08452f062028442977f176c2ea8994977b07bc31785689777144c2b34bb98eb20aaa577c51317411d663ac8aef0d6d2ede07884b3089d28c6259875914621b2a5dac5b904512ece0ee85489763074c10e8240975f08740e04bad8252053a25ac40b096a10fa5d5c8450d652ea634686ce974f20ec36f80048f1720dc3c54ba584a2190a5d1c0fb021d2e8633e86230acd2e7e33e851b0ce91f362bc836306f610fc58b87968deb1bd43e64a818bea1afa420ca8110812e7622f844e973727ac41f4b9981c210145cbc2ab172b283c2124b938f060c4a5c8c33d13352e3e25086b68f571eac1c94b8d81be28a60898a15942a28a25c5c11113c60c5a5c4c0df170f1c9c089410b82161c9e39387f10eba0aaa5c2c66508612e0e06b82aa9703104422c843296ff118c21c4b7d87c20e025b9c3e50116192a55fc579067e2afc2b1855f03ce18344e84abf8a1a143c4e84a8f89321092542c30f13cf279c3ab482d8cb610923ffc0f701e6278237ec33d0df91e8625984548527167c2cc829313511d5e07d82b4852717344cd428585260a1404147538b9a14ca13fc27f0ea601da391c7230a651ca60c384f68e472a3c3ff47018e4620e43f58a408de7173435a44e390721c8a124c69f0492264437c89770cd6138c52489ac89c71a7c49689670df225dc38086c70492264455f888f0d4619ac33086f30f4210c45b783570776052407484fb016e05a4271845106da26b4381c58d0d111bce34f824913221be437989768e031a7c4968967157e09244c886f912ee19ac1df84310de711944d6443d8e021ca2124c69f135a2df42cc899b0b1a268c283859f1352168c4a183df16fe2dcc4b3892d0df225dc55f86a511da1a2c3358a85087a0cd4381843308b626141b1837b0f321bcc124470385762dc45ad8908887b1a7c37c8977135a2df42cc899b0b1a268c283859f1352168c4a183df16e61a2c3358431086e116c063898505561d543ab87030de620b439087e90cbe043421e84f48e1f1c3c03b4a858d3e259c49686f912ee2afc33585bf0c020efc46784370396031c542853496ff15cc5bec69f135a1be44bb86610d12116c4c28b73057624245bdc0fb149d1d863b0870316f31de41894b7786c62dd6283855e96e705dc34f8967125a1be44bb8abf135a0aec4848191132211945b742498eae1dbc15582a901ae070c0e5824896e3031c1554b6f8cd6140c1dd8430827305bc09c49c18e0603ec4e04b6d8b161a225a2c3bd0d8d2d063be89b0967715f42a44a4187be13da3d2c7a507251f260c283128f8b29045a547bf942a1efa37ec5070a651be634f89ad125a259c55f8661167616fc2fa85fb0c022d044d4899b119e1d543ab875b0eba072c38186f30df21bf43e487210ffe1f145b48943168a1a242308469130a264420280df01f62dae212844109d204325a2c5730b162d1429a4b69867a15ec29d4249919e09244584b6581be2d860c8810c96af03845a64b458a0e268a59dc0df0d3e2d5c48486a511da26b45a2899b0cc20aac3ad86f90ffe2d8445886c705de233c0e58b3b0d1215cc5b289430b1616744d189a90a0e174429a4b658cc2233c59d86890ae6072c5a9c2ab0eba1bf43e2875b0df21ffc19e8a729677072c155875d0dfa1f143ad86f90ffe1d5c379877b0e42)) (q (ReplayFast.packedGroup 6 0x329e35086a318411ee665387b899530fc42804ca78bde17ec00cc95b002e003400a80188f7326544a985f5002e00343dc4811902222d2652c18909ed328e6468425193632621d5c3ad075610aa650c331066619d241ac7ab0dc2271c3c388350691327e1e283c909e932763db8c9b884a0ec42134c998dd61f6c25744938dc61d02240c4070236124c6468480992f32342624c95880e282a649c329064a109a648c17d0625323e0be815f0219323620384750849322e0ac86ce97bb2f740c94c8987960f243654c8786520cac5054c858d32320e25e86ce99031a6430b86cc98ff31a429d83430f6d31f6305856896c303ec25c8b608e8b1a64189877913ca1db451a82b505662b8c1628c3f0d9e1b3407980f704b206bc23e811f007a1d143984c7b81be2d7263cc5bf0d7d31de2e787a498eb002c0764c738f5e1d6a638c4b318df184c3654c6d817203b2635c3d509e931a62e085090a69319e203848b084931964af86c70d8617942fa86a317d1318e1a685810a8d318608a84b30911317e024811298bb1a842f486c4902b003440a4c5b87ca13d2516c6c70d8616fc5168248984323dc6104c07801a301a62cc75d13f22cfa62bc03b0072043a62ac2ef181528fe51f82aa96b70aac0c88b5a98a71e3c1b282ad0abe1eb43ad47998ff61e62628c8030a6d313e078810e989b16c43194c4b832206144524b61880a2d842208c49962e1c7a623c8230c85311606c849b0849310e34c8aac9883144c2bf8548987f1a646184c3d8ace15b4134863498771b2c511843e98730cf429b4c378916125c3d54c358d320c4450f8c3098670f841eb850e9863184c3664c2f84c2026c1224b6b81f610143aa875d162e2cc44fc8b6a985b11845a34c09801a3022615c2eb185317dc3634be9801a2fa2613c86f055930364af8c151819143e25b84bd14a106d6106850f0369309620480f3016930164a382eb182a30123dcc0150f71308e20484249843005c00a800d0fa5204636186a30d8e18042f688f7182a005c4084c1f944a1b32605c8db181530762e88b6898371184344481d8cd21b523cec81d0c391c963ce8724981730546054c1981e604321edc3db14a1305e2d58005800a1d2c10a4c158d861b1c35086a30c020032609c21113a1304633c8b6c981f0da42b3866f0895303636186c70d421a8c3008be898171b0c36386a10d461804604c017002a2352603c017002a1eea602c6c30d8e1a843518601102b005c40a4c038fc213125f4c017002a1f5a5f1c20b13c12ef60878a5305692c9e19f842a95e719e433d897c95af15fc2898a918a9a15241df835a93c7278c089492d8cf21614344492980be0f84386492581e2078c54a492185c601ac120491b8cd610ca48bc987038e244e48a894d10f22782487c2750b86294238bc2e30e2d23c637887e491330d6401a86030495220e10e8be9002d21fe1518be3002921de15a8873855621be4df876290d71abc2444869889a113c340836c90bb145433a484f85460a841d04843877e10da413c6af104e0b5241ec053014d20ee2848a0a9073199c5484837896e12e43d586eb0e36271c41ac50b141520ce09282d0905320a4418c2a105b120be339843690531abc1d0882705460b622b5c56b0cc615ba413c1330741206e4a3821d0442003440ac0151015204e33982a10e7f0cb421b41d1974e1b9c39f87a50bb20742408c0150fa5058e3498af280fb01f40b14019910600623f8c87b0fe11f8e44587e28faf221c3eb47d390ce1f4a405c873121d1f3e43b87ce8f7721743dd47b990fe1ee23bbc88f0eed1fd63518b26874f21bc1d3432f808e0cba191c869064510061e78400837301140dc436f879e0dba1b5c3cf06d50db61e7836c86cf0f1c1b34365878e0d921b3c32706cd0d961938364874f21ac1d34017802e0e9a006c00d074d005600a83a68033248400c47f1922e00623f1c92900311f5e49280188fa723c400c47cf922600623ddc89900311ee648d80188eef24b400c43a187420062197c32f00310c8e191801886630cc400c4397872e0062196c32d00310cce19980188e9b1ddc3a647478eee1d1a399c7770e651c263bb870887271f8c1c940778fc601da002c7e300091e4e3f187928dd3206c374440f906e103a3a1c8370e851e3e41b878e8e3320f438c47b7907a2b5a371c83d0dc51e2641e87d68f0b20f43c4470b907a1c2a37fc83b0dfd1cae41d872a82c31e140b040278f0a009a3a8c8390ea11e6e41c879a8e7b210c39e476f90861dba386c7f10e191bb63f886ec8f6b1fc43e7479f8fe21e7a39bc8290e6d1c56414871484b720a412d40959052025237bc8290ded1ebe41488268f5b20a4405479d90521e7239cc84f0e7112064278480836b213c0da4711909e1c4205ac84f0169197e419865e8f5320d432f47519062197a39ec82f0cbd16be40985ae8e7320442d74737902a16ba288c7f50a2112063e98480881f1edc207471d8f76103a38dc7b9081d1c663da840e87731eb41dc47158f5e0ee21c9c7a90725096e3a8825a836b1cf40da41618e720582388c73702c102d638e80b4812b1c6404a470d8e36025203bc71500ed1bfe38680768df71c4403b40278dfe009a37bc6f7004d1bb637d8026800b1bb400246e98dd2001255fc337157d1ffe01d87fe8f470f2c3d14abd865a) (ReplayFast.packedGroup 6 0x2f6407d8cfc814318c447382bb11a20284470859f116619843448a010ef21dec4f289bf0eae2b9446f845b11b922ce31888e70b3e34ec46f867b15821a2446b845b11ba2b943ae875b13f2277435f85bf0bee17bc45988e303960cf459f865d0a7134ee31888e701f634ec4598cab11c635560e582a91aa71d544f282b49a9f16442a383bb0cae193c12f86369a9b16745604cfd94021de458b8a3519f3110432d8aac98b3152462acaa1181700d41ad46318142238467c88d707be0aec468863104f222cc0c88c0b11ba2b943ae87ef09ee126c62a889298170aec468863104f222cc05088e119f2235c69d88df03220f7c62c886308b6302c34482ef0b1a224c1b680d7147a03c467e4d3b8576234405088e1032203ec60582ef112633ee06b8a5499f3316405088e10b462b0434488df08ce2dbc46e4c598142238433b86790cf623b447288df19ce2be257ec3630abd18c605088e10c62235c1ef82bb11a2064467c8cfb0b7e1afc1248c590ae6163457e864899f7028447082bb11a218c446b83df032233e4325857318b133e615d8d3b11a1316667c88df0cf60aec46880a111c20644344845b18b2237267cc0a111c20aec46881911509312636a84b309ea2d8652283148c630aec46880a111c2168c56088df032218c467c868908ce237420280df01f62d8462488ed049212cc36a4cf98cee19e447688e5062a287c57c4cc1937e0aaa318c5a30c72330446e846716da1a2433086770d7e16c43184cc18576234405088e1032231666928316947f062c0708a3e94d729ac1554b6d8cf2119c5b64c1b981622ca402c8050abd302650e82b08f8b157c40688090f6a214c21f865b19f103be1ef80d9030e126c3e240eb81d600240774b6f81be2dac5724ac18cf6306a529c45b0d1108ae15b8a53021d028615d80a119ea237c11588dd08ca1a243328a49145b031c46dc0fb10ed1a0e4fc876884573534050c59911a2238c11588dd0142168c2c688d711ca31646ab88de814308ac46e88e30d0e15cc05085bf11a2236c60586c311661a8c3508c090bea0ef4473850304f205dc18b877b0efe1fec3d78b25145a0cf467d454383960ac2115c8e30d061a1c2b980a10b7e236c11585a30b1a235c47285070a860cd41df835d0a660024005803310060a945608a1d14420aa460481cb0bda22ca2a1cb1b0862031c20184110556237c3aa80fb06c63302115c8db0cd61a8c3508431077e3022050c8db0d8e150c46e84650d7e19ac33086a30d42246c218868918120d5c1e083bb16de05240d180e905e201ec0508013045607fc12245438a86238c4688d531a9e237c6aa8d5790c6154c2cf85a311ce235c1b6833d02e22b9468888ed0eba214430989f90d9a196c59f4d4f8d8e31646a74d558b1a23926a9c8e30d8e354c46b84690d12198435f4d5399ea316446f4d5194161d5262cc33d080a316444980d9030a29ec3e3843d16cd316617788b3039631626a7c5a311ad150e2a188dd0b32353667a8d4b91be352607d8b3581be21da2a1cb2f08ca1afc3358661166a10c42a1868898b3316458c4d478d461b0a624c441189204326a2c4690d1134e64db87fe966b236c35186a11a722cd46044d438cee1a7c33a4d41830e043255ec5ef0d822af469fc6690a8d34f63da880c8e0719e43814d3b9a4e0c5a69cc8db0bd217ec6044d378a2615b269ac0f1096621a2699c24919552a962ca8aa49a631d44422418183020c4a697c0df151e34b650782aa9a5706445c44d298c96349e3d7877e9a4b29ac5724d238cf6116c50d4d2184ce09a436b4d1f8dc61e341b249e381b629b418b801d13c5009606d8d0f02261c844df89d5055a009459f4d1d839e0ab2687c01d003e343a5f5c2a117d5346e151812905a934663ab8ced17f9345e070887685130a741444d158d1216142ce836c99fb19ec22d8a1b0966043467e84f482e319ec22f84d108961134335841915a205c40804d13943e30fa688c9bf15c9343e55982ac9a1b12cc0bb84fe9a1705940804d098f5a1d9a683c4311a0b10cc681c03306b93406205840d13a113062218445081a1b9c2604227844e0702260c7a509821bea67fc0f901ea278221ac34f0a9a19bc21a4a47948e1aea67ec4e30fd533ee46b858b11c933e625c86ca94771ad451d864099ef1ad44fd82a8866f10ac633833714a133d633d845f0d111efe21387bf021d33ce1fb84690a0533c616280b119df0b0c16285a9023e1ccc3d54c0188be3002676c7b50ed1298e24c8a630d6533ae1f2818f14ad33a66218ce7944a1d5a4f9c49913e5298e531884499af253466b4ce589662ea2671c4090e79338612987a299bf14242994cdd81ee0ad266dc6210d4e1b5266cc7a50a161b9a663c40917d9205e2688cc68bc317841c9881699af21e448a8a5099ab063418b4cd382fe03dc08847a78c1e1b32255c7a7095533460ad82c4999f128c2e986b2999b0f141e484ec99970ca4192842287cf1ec41f34cc998ae324c5284cc788ba13fa662c04f02252b663408ad8998718342af4cc1962e110a65fc11f058932f60c686fa9977145c1994cb98a2e153a65bc5ab042931fe6348c7f0b9e1eda65ac5cf0b8214c43d589c7196710240668426895f1f542574cb192c6005c00680150fc532be51a84ff195b12cc3674815928e2052655c5ef0d7d))) (q (q (ReplayFast.packedGroup 6 0x1f161b184b90f8a196432e8c3a9bb3257c2f485fb17d1375e4af85f50bca2fa22b7c6810b1e0da42b74dd58806196c656848884cf098c13381c09ba70e9c00a801706620cbc3e784d10cfe040422a4dcf802e373a6e8c41b017212226e7c015001a0e9c1528ca09b9b20b43594dcb8d1e171c35a4dc5884e19742994dc38a6232d420384269b7b123c25b84f09b5b1e9438d86951415366e1ef84ec99b3142466c4495892a366a6bbc5bf0d8d352e24784b709d92e9e5d38787068d2fd62198431018e0cd45454b4f867a109a54fc67d153d033e0e381cf0dc6033c1554b33838e1b9a595c57d15552bbe30f85190ad1295e1488b3291d7144c2f98b4e91d3022c046864a91cb15f457748df814223a246ec4d10da9235e311867d0daa05d436b4863824e1222420c5a10ca918c602b838c82b3210435d40a182b2028415d88d106a22cd415a8b2b13ca1de45004351820e04245ae40a191da36f405088eb10c618c4470835111ba11943e68ab111be16346bb85a301f6239446b836314ae1ad432d8bd988862e2e3e8876b0569295e4e0883e91cf28746c4463183221d843188b5a91c7104422d84328c6318c40ac48d98d1e172c35a4631820e0ad21d7c191062d0d4643187cd1a9505660ac82bb11a20d4446e8ae513960eba1a8c63111be0d442728863083a370c3e6c45f02e22ac42c68bd88c6303ec1a882bb11a205645c581770c62043c063886111ba119421984390806199419a868909fe140c2c6859f0b4612cc1ea88e511ce1f3446b4631857623440ac84e3075f1df41884351857623440ac88e103220c5c3be84e306a2028447582bb11a223840c8863102b2234c46c843b075e237422d8a5711b2234c05088eb02b20aec46888e108760ebc46e845b0c621a221d7c191062e1e043f7877d09c61dec4f784991b5a334c27b8a470d6e0ebc346868f0d221bac3f084c886a32fd4088415986a2237c33d8dc511c2117c0ac88e31b8f1664344415986a2237c6e288e102b22b943ad89dd1b8e33d26e4c5cd15e9371e2b9858d1aee168c47286fd11ad37160ac80a111d6285e24c8b9490c303ec06f8a1715c90d466a4815982b2218c43088d311b223741a888e108ca370c33b86890ae616342cf85a3057623941b688e711ae23440b8827d04ea237c2b181e701f61d5c43b876301b626fc6c44dc3965623b26c5c83f15e92cae46e88e108ca028447588d311b236fc46f84111b1621dc15580f10eaa2cac672ca3519c936fe34680fb0eae21dc3b1876501ae27bc4298af50d6e2ea43668475076a169c255444f80f601621a8c2bb11a206441a8845b089d0d4615d88d103220d44227c8df01f604444e0871e86a3139415d88d10c6205642088dbf01e2113c259835111ce37062cf8688943f2ea4487ca1f14010d4605088eb0576234443088d311b209f413a83511b82367448743519096212450e87ef06a1370635a86bb0b861a4424e8a5086a30aec468819111a6236415482ab00461ffc0d383509b7f0aec46881911b16042a564c27d121f174c487415981ee056447082bb11a229340c04a578b1a167c52b88e682b3056446f8ac902fa36f2564c0f708be042c06380df159223720acc0f713821c7c3ab87690f6a043c08880c702fe05644708d19088223742018a489b7b0aec4684dbb86c611126dcc7dd098d36de58b84449b6b05cc0804a8f9b160aaa0efc2950be6151c2a4865703be0eec1ad468381f62a3c34182b69b670cd4024838e9b6303c41b084508ac703ec1b18db10886197415b8d090ac536c63e8876b056d36be0c88dad893213c26d5c43d10b129763678a5d09e136a6208845b0cf6369e6b78432944b1b3451282b89b4b03ec1b18bc09b47043c6d0c0cd01ba1b8a6cfc49114a1307e2b6856703c6182c60f82b28f3314cc3cc837a9b271a4425a8d930d6d1c8e35d865d0e4535de05088eb0b3e16646bb88e69b3b12346cdc6910d6d366624e8d978ba61aea6cac6b70d6a0ed424687a49b2727bc3e54d7b9af613b26c8c7ad0f85363e1b184429b1b035c0c28a289b17031c2194ac388ce2b0a6c4c70f0dc6361e06582aa9b03175435d4b9581be27f406f86b715ca196c5ca4893881612fc30983631875170e2e1889291ab09d44878a5111271a3c35a4351814223ac2788d6711ae119c25088931b0210e42198351082a23526c2c6170c1e2942547c40501be2a3a521ca430d6d360e1ef857915b5360607280e711a935fe2c6856e94af23942b980a111d6218c2d1859911ae0db447185cd0a0e295c46e8a1b082212cc6b387e90ff614cc19a843094af17341ef86fd14ae1fbc4004b9b8b9a35e45cd8af49afb15e41b183809af71bd421f4b758aea184c5ba45618aea15826bcc61316ed35de2e688e29a8b16746a24a5b8b22296a4fac9f515e935d624c86ba9ae734f42224d718a2e15342a485fb06b535be228844b02e602dc0804d6d84f227a25c9cb9310b135ae61886590abd33e63b487650f6a214c67c4a45948a13d26b4c36f08c20db2605cc411816151a6b3c3df09e9359613e83169abf17f46af4d63862a349c3234d598d2a35626b0c405087d357e0ed8c409abb09d418a4c778b8231da6adc4110861356634b8a509aaf03c42264d3b8cba157a5ecc5a306d922ce34b86ca87b70f941ed46318cf6237c470867711da) (ReplayFast.packedGroup 6 0x111e2e88a36844f258c11f88cd088e268411385171adb311c4cc422792c608fc46686391cfa26640ea85990a9215341df8607044e078c15d8d6d120d3a1e2328de89cfb111c4d08963047e2334623ce11100628745034a379c2215d4623488383aa28da223c51b103219e40f6858d0ad215b415d8ac5119a241c13c88830542111c33a4883854218e44418e7d0446070c0e04447854218e42238ab11cfa070c0e08227044618d2223ce85088e263c4c1836b16de119c4ba4ac58d4a2b12742c46908be0daa2c5c58b17fd3a0606f896c9cbf25c450b898a9caf04940a84bb793aa1fec6e24acb8eb6272c4ee884516392b1e06f84991cbd2a1e4f289d68e5b27ac51a8b7518de0d8439648838d5a1aac31a483193ca28d415a8bb70d9d097e12f863487cf1b841f3481983da395a11fc21d0022002c56582e3047e220c1688073024a00445638bb08b7b091c12085bf038614d228ec997134a17344d5425d8d4a1b0a11fc011047e3a14543825d0a3a05b440c451d85c60542133c5eb1d0108fe10e801100162b2c17182a100e601ac00b8a8915aa147441886ad02da0c24133826b047e16f2742c21d0022002c56582e30542074c5d8892100e6005c28e883104ce05b40414e838c0217b400b4e818bfe005a73fc0d7030a29b273ec9cf06212b2e171812d0d5e213c5654e7b88ce26ca6e1c0df1a3a370c1564c2381be1092066c0cd184539e637c86c29cef16442a88a930cae1a241dd838904c139d632a83bd0ca139ce1b684549533272c54c4e71825a0542737c499085539b62ed81cb1cd72c241584e6985360c82733c5e50d8d3996037824a9cc71ab417c822505a52b3608a8acc9b9b27544f78dcc9cc3176c0e58e6090631ab44184e618d26397e15789fb0d71397610d82409cb7176424e86ba9cb326fc1544cb18be2178c6584e578542146c0e98bae9cab167c72a4da78822369a72ac67b0d1139463b588029c9f09dc3ff4c7d83c631f2725c12d02a538ee11085e70c3e16f25ccc49b1731389e096886a9c0b19bc2a34de997221a22651c2490d7d20de64388369927324c6514c0b8cf2302a6a7c5f11a9d331e2038cc691330d5c44c4d15809e392a200c4011a2930960668c24904f003c4134de188223782113c51d044d011602280470ad536161e783d30ad520de1e48836906b0c9441a48d584fa235219bcde9066d35fe0238e2699470f246514abf864a2afa67ec4b919f9331e32d8cc6913300bc44c4d71864a3812619c3c9186533fe1e58d8487b70f141ed469d807633fa240c69d0901143e1e4850e91d715f44754ba7864a2e9a680c00b1ae1224e34b889292530ca46804189831224a2441c2a11105301e2c18c069af315d46bc4a578bf2295a16bc67d05ad34560238d1490270a8c409421f8bd6087a413c6af104d1bf62bb86fc91bb19fc46e4b3b8a262cea6b4c6791afd089e150822698c7144c631407d80f201f2595c5ef165530b633d8c2c97d3257c5f44d0f808e35a2200c04708010dbe023836e86db011c1b6421f83ae087a661c6610cc6098c13585bc8f2b101c20489c70f2a1eac1b28cc2972319dc5c88e30984f037c61382b697232e4433b8e3b12ee19ec4c280fb080a19e44d1896501be0ab43aa875d13ca2c5c59882b717fa3694086810f191e07a40448d0f0e091ea63ab876b0f512e4633b8e3b12ee19ec4c28e511c9e168c2cc8b911285394633b8e3b12ee070c33d89850cc6393c19a854d13360cf433b89431c7625dc33d8985111e10047288e5380922182728c685071d393e2028b3f1c9b27043de4e4b87c2063c1c08e498e4a044271fc0fb1c7e38e2723c7550555391633185971519390e11082d89c8321bc3ab4e3f818e21da71ec44f040d38ee33b867b130a28b43428e398cca10ca71bc7271c691b062f686c09c6b03ec6a04e338ec20aca718c2bb121138be4fd86ba9c5b0d040e785369c5703ec714c0d7030a2952713c36d07f213ea712c97308222602711c5070aee14d2710c2ef0bda1b1a6f8c4b91a31209e09982a3002600241d288271be20b6270fc57906c634ee58b89eb1a76110a70ec0e70fad2d3e06f8b4e9c37166c2a34d378b0634da70cc5050cba28142a64c05980a22fa6e1c1c71b85385e2e88e1110462b6a605c5130ace30f41cd85b118150dae023836a9c2b0b9c3624e1385da1b1a708c1cb0ba237b23e2c5790c261f1239bc73710a9383e28d81ed0ad11ce610887389c1b105421b4c398aee141c61c4e0b85c604a40a946f58dea1112704cdcb1b29381e1f083829c0b0ce41a089d0955b12e4556865b087d2ba657484549c07016403d89c907fa18dc2d886568cbf110c3da865e9c03183410885ae9ae70d8c07d8d730abd20164028640978727544f78bc29bfb0d646fe415987be061c25081589a7b34f42214dff83b622d26fecb0f01ce37ee3378436938708a44e14df98baa2bd26fbc33507aa01241c64df591f609e44604df391f209e445f4a99908a2a626f8c263045137be641870e9bdb141c2ba85349bd70f4c1e886d49bd30ca419284289bcf19b43988a51023e1a6c1624de581b601340894de38f4a084c37d4de188ae10ca6efc4cd0d521b62015c02b06bd377634684a114852e3e3468b8e980f144c0ee81d5065e15b244fc89f180d376e4048853101a1ed421f865b0d95)) (q (ReplayFast.packedGroup 6 0x15664f28a3514161564159455593ca28d42aa82b2819f0c441898e3b011e05ec0674d6b8c2627ac51a8d6a9e87074c0f6820695332a645034f41938e1c72682cd051ab5033e38780cf05513cfe3998c369e7b23e417382ef014237cc61a4f3b8552072c4ca4f398a2a17a42a44f378c261b42559c0e3068a2acc7984cb39a5a32ca79ac4030cb620c2506ca0d10613cce07183451e62283c2154f1b81a63c6a798c0e31a392d8613c8b6114813cbe2fe82ef0d8d3c261738f089e5b076c5494e5d85063972795c1c505513ca615186749b3712e46cd4d359a6a1b3a793c9270d1a321a09bc2d3026e0b62302c3bf0c090f761ed861d0f46207c1ee86f09e4b279451a82b51a6a2ea2791c9d715352f9e3b18851056a0acc36680f103c6182c5f348f791ee0ad2790ccff1ab21b3278fc6d10d9e1a5c67f4925856a24941594f1d93ca282c15981e91ab104de0b6813693db0a8c4f64e43854604a472180149e3710245cb4d5786c2355a78cc0e116b93c5e04684f69e2b262c2c88abc9e2703841554f119d7610da787c02f06b93c362b3856b0a0a078c2998e5105653bae1518eea9e170ed429d4f09825a053a511c7c30cb2288a783c5fd12cd2ba620c8ae901893bae20c8eea9bd737ac22044478c26111a782c34f0b360e3a5d9cbb306b6151a74fc5a11e09246e48d8e9e93b719644ed4f0587f60e42781c34f0b260e2a780c2ef04853bfe4e783129dfb26a470888ce8e7f0cc439f4efb8806196c65684549df30bbc61449678d4a259a5c9c8df1726310a77bc6610d853bd61778eaa9de707644054ef18a2623fa777c4b91ac12ab651a8b17064e2ab44884eed807600fc5e08874981715fc6054cf18d1a114a668ccd119e13bae09480c49dd30f541bd4ee78daa11242b349bd8b1226f2772c8cb0bf2179c5f44ee38be2178c5f44ee18d52135c36a4edf83ba07543eb4aa983b62aa276ec5ff0bd62fa276dc5911bd1374e0068dd29db302943284ed78b1a168c1b64ed58d421a8c75d418b83162d72769c69f0da938760728e1c9da3061c44a4ecf93be14e2766c3b106f53b2e75d854c9d9312ec6b34099829e054c0b2809903493b1e17382d49d8b115c75d8d5a989f313c22a4ec3882e1222760c4a7172d3afe00a800d002e1fc275ec3e909d93aee1ac83551d730e9c00a801706593ade2fd8a9c9d6b0d542ff85509d67188c46e4acb95960aa2758c36b12fa23944bf4eaf8086011c2284d7f9afe020a756c6e30fba1322755c2490d853aa64b58b4f130d3a9e34f85fb1a86005406184889d4b09e41d74ea38c4615a2522c191148a0c4a750c60b1ac53a7e21c85418a821afa6ffc5bf0baa37fc6204db59b6a112a74ec4f708ea132274dc66f0b7e152274bc34f1c0a39ea4a7c58d19e90a66208894e80ff01fc14c4e8380fe3a0a133c07f04cd08fe03f823e9ba701fc6e94dcf80fe373a55ec07f15790a2603f8288801b01fc006401580fe005260ac07f182921fe03f887e850b01fc142401780fe005a56ac07f15a92ad603f8ab4853f01fc14f4a8980fe2a22041c07f010526ee03f89ba9cfb21145094e3b84ea0c425cfc6ab05422e7a713c4b30da136ae28983550cea1ab43578be89a4f283c5a74d03886200cc2194cf9886210cc5508d0294472774299495f806600bc0a946dd8dba0aa24abc5190d5a38ea4a7c4591365252e35086a317d1251e2658931882e389a1e9c59119e90e5606380df07290f464d5898f08be260a1e7c34f08710f3627883ad09e90e564c188e312e902064cf859f133901fe4af83cd07a202044a7807f128e119427d407f9a9201fa040c07f01f602041ca8957079e0f4c6b481e300fe0acc47bc4b919f10e5603f82bb11ee02041ca83cf079a1f1449885a30322252c4a384670722012407d81111b562be24a5c395010201fc25c8bfd14462be2411c6fd1046190203fc07f1295348e693831480ff0f3c1e88d23128e0aec47b807f1a76253a03fc67b079e0f4422f807e9a77037c5ad496785ca1b124b1c57906c603ec69d40818102258c4b3869f1cf93a5671681c71b1132961f28ca49d1b032c06d89c68103257c0408e8c9b0b119c21a495388f22b22040c08112ce1a341ca8e95172630c44ab89f51c6617340f189530b06361274ac1770322253c1e683d10a0127860d489e081030c3404086c91722257a2e9c5d309521aea747c1ab000939962ea86b49bd7196c6374adf8d4a1b1203fc07f0895040619e85cd08462b7c359407f879e01fc1e881009a4f349c324495b938e173c3d54101889a1064080439592be0e544ad83cd07a6167c3274081810201fc1e883d30db637ac3558306978b19ac22a48bd81ae0ac21cfc1d91cc90e564ad839512be0a442cf8bc4872b257c1ca895b0b3e0f341e981f50ca90e762898c1e872b22f44ad839d12c60e7c1ca86091d2e16fc4af88f70b2a020403f83d107a62f1474a826f060e27c436d8966873b256c74789570b7e0e741cf87b90a0e072c4ed81cb0ae615dc4af89311582252c74cce4105513a5647b8bc504de3a544f8c31113e22bd274bc59505362f1274ac96717221aac6f54e9381e60ada748c76f0ec53a3e6c2858512bd3a3615d88f69107145c4414e8b83aa074c3024e898b462b02223c279088d39f65c883d307a21b544b34227958a089a51bc1e313d1) (ReplayFast.packedGroup 6 0x219447788f50cb61a541558b3f169e30dc3ad852f0e12271c3d780a90fa601bc7388177170e2dcc028418b81be33043f488511a5a062a414c0df10ca23bc47a86cd0d9e183c2748c3714aa03cc4e3470d8d4a16642f48a6f0bf6308409688270fa61c34338895f0a991c362f485fb184204b43528a6f05b21c341318ec68f0f166479c43db804a241219bc02511fa23e448280df11de23d458c87550eba1db451a89f918ce0cdc481859f166a2dbc07880f701e623ec1ed849b112a2b144688699058a2b8c366811f0b563cfa1edcac111e619ec344842508562d2c77d833511fe2b4c5558d0e866f23f406f890516321d743f78755146a27e40c5849b112a125c633875b13ba2cc44f286b111de23d40d288d10d4a0b9c56f822707b616fc45a8b3516de0acc07880f711f6078c19b41a5988623ec5e681a487b723f406f890516321d743f78755146a27e40c5849b112a0bbc3ad89dd13ca1a9456f8f4d14de16fc2f688ff16d237b461088f312020f6c3accb6f11f50f6e20b84611e450cde1ed88ff18ba17ec610812d082e37542448b3f09660cdc36787870d2a1b821edcc1d1bda23cc54a8900866f1a9443288ef11fe31742fd8c21025a209c20b84890fa612cc00d8f1f0692063c6b341a590ca23bc34c8c3f0d9e1b340d2890109d2182c2b78113009e23ca0c5cc6710ca23bc47a84250eb2196c47d86cf0d9a19ec25e86170c1e062c1ed88f309ee063c19b470d8d4a31742fd89c3184106963668f510d9d062e21287590806196c47d86cf186211842598bd3120100960c58f47004a25ac4ba868d128a24344388a01143e1de43bd84b7146a26fc4f786cd15ea2f442d383b50f560aa40e181a5105207140e4870d138d20a62f081c7039e1f660e8870d81962d6a0d2c5bf0d1a30c42e6896f188225b20c5c0251a76263c06f82ab0d1a1d544e58a350efa2114366831306222bd45e88253031a05f41da85a70922335a091c1e3014b012410340618812282a012cf47004a25ac0c8806112e2048c050869906261de43bd876d146a26fc5718c430d9a095c2d589690c16062c2c885ef185a193c32880a504c20eec69f8caa83172434438896d05560aa40e381cf0196072c002412392d62b140914061804a25ac7a3806103160284091896b032204ec3a2418b85ce048a030c02500c225ac091c8a1020f035c0c54061827600944b581911e8e041c09d802512d606444a2890d10e21ac450087810fde01844b484b918b6048a030c02512d628043bd89bf00c21a947a686c50bda2054096841710d613645b881a48c3703ec47b41a5825a3c240a9806b0349048e3c087ef0ef228d41e6861b09e10186012896b027606447a38061020f1d140504061804a22fc4b58ea50ef626fc6f98f4705563a943bc89e5056a041c0c889e301ee03cc3ab89691c661e043f7877b137e28d44a2890d10e20aa40e281cb0dce1ba474087d9024624cc492896f186207a432c86950d2e1ffc6d683db00c21c32091c6a502761ac46b38a41096612dc2588c5d075220540968ec2804b3d1c69d891510f20094414898b02463be417285f7114a312c4708ae50d321d543ae89cb13ca1db451a8b310efa2b8c162830f022e046c08c826f0b3e19443058d4905661b4c4bc81af098a2b043ef89370467379437341239052262c461887b114a312c17882bf0d4a037c2cf8b351a920aac4bc875513962b044f2877d05660c3c138893701be0aac3ad89dd0eba27e439a8b3101ee03cc43c8915129a2e1c6f2804f0ffe19b40e281b10e6232ac4c38ea9067a101c29c81230466050243dc98b10f224544a6813b05ce21ec470859115ca1a643aa875d139627943b68b3113f21df457182c5041a082c59a8d4919ba25e456089371aba06343ff866d067e1cc46148b3e9abb0c3c6f28e4e9853101c204811e905330a41778828985307ac46140259a763d1c012898b1aba30a44614d5d9e2a262c06f898703960ac43ad89dd0eba27e42cf8d4912f22b0449b8ea9067a19746bb853890f7262c09d8ac511c21a6406f898703960ac43ad89dd0eba27e43aa876d130e072c48a894d0b3e2cd46a48979158224dc754833d0cba101c29c85dd19a1009669d80df10f224544a68f47105200944708ae518f61a643aa875d139606340be876d146a27e43be82c5187e320436789b108fa262437888c31e42357c3f28987098a0d0c53d4829914a312c78c4025827607ac4618d11004907ae69289b0804b1dec3b18851114a1a947a6887b056a03cc07b802502ee07ac0968e7110521b12012c6a501be21e448a894d1aba0c5413e81eb08e604b46ea8f2114de326c0128917155d07ae352823f10f63afc72181eb03b20e8a0f5c6a5047e21ec75f8e4303d601bc1d14f558bda0884121482980de08e44144f53868610aa273ccff1e423c7c13a84e71ac53d4625e8cfe9e9f33043f449cf939e26c27a6c6010d893d2e50b89aa9e931b8c38380509e8f263469d89729e8b1b44788c65b0d2a324a3edc7831401186e78584b10fb61bac34a86cf0d9a12f430d866c9e171a5c25b86ce9c5f0ca41928b3f121936de1d88f0a9977169c36643538b2e15442a48353197532ce50385db1c5d060633586af0d5a3c4207fc18101fe12ec6db877881a7034c6594aff8b1a2bfa4f0c31106260acc047825113c1)))) (q (q (q (ReplayFast.packedGroup 6 0x130c7904ae18852260a548cd4f06b611a40fe8a66941b216421e80fb141a36cc0874a0d90a2275453d417b8a922a442ff85eb0019033e512841d019e05ec506899315c226542cf8cf512f60dbc07d8a8712722e2c6d24a0d82f628942c68a0c95c305ec51280cf0c261ac427280df166a3524572835112f61d543ae8b870cf6117c79a8a350ab227e40c28f4482f72894067817b0b3e33d45708be506e20cf41b580df1a221d8c1558a0f05661d6c4be8af303c627742b685050cd21afc2df85f70a722d460e588c0941f0aac5078b5095c32894067817b0b3e33d420e855306de2b844ad8a878b3e2a1a570c5070aee0cf406f8d110ec61f2c7768da5166a2b8415980d3129224440e781c703d21b9c3ff8cbd0ac3013c5c3417b944a05ec2b08be519ea168c2c6893a97cb28944ad8469182227866a4897c8ac328942b0867b08be33d476b8be68ac3037c19e8d110e42315c3b1877b166a0aac6a480d301ee1d743ad897f129224444fc89dd0af629cc0e789e082f72894067856101be05ec22f8cf50ae6168c49e861305561d5451a8e271aad05ee283817b01421a645728755146a282c61f8be482f72b146a4887512fe2524488817b114515862a98a2506e215dc19e836d1a221dec3b188070f9636942b0867b08be2f9e688876301be0aac15a875d01e227e45dbc45108062d3a2b0c50712fe252448883110ac22b8415a827d03ce073c69c4a8788d20fdc5338d4507161984550802a87cf16cc28f40cf944a033c2cf83e7141b352467a897a924b156433d845f080620c21f3ca25019e13944928ded080a037c39d80fb0eae34643d48d170ec614241f34925819e167c5128cf50c7224924cec9cb0efa34fa4adcd49126924963468c3b01be39b4688877b0ec61f2c4288eed06220ad418986cd04a603dc6ea487d9aba0aaa15cc9e5146a0ae436681e30c1635a239dcec71a311cae6d88b74819f289406789a7132a1a3406f872b133a19e42c68d49055625fc3aa89bf08be33945f3472b81be1a3451285071a920aac4bf87550cf6117c5064697823e1cac39d40cf819e266443e891912a212be06f82ab13961df44228c508853037c1e8c68d109a30c2067ca251d5222244938961019e26841e886590cb61a5434b8429128211a4608442981be0cf42bd8b4f15661ef43e387c313ca28744ee82b5055a14cc07981c712b50f462c68679144a0f444a08469085221643b58757124a260a214c0df144a139436686cf0c16183c2598c0f1306101407d87571a2e1d8c1f3c9d519250f4633c80df12c2249c4448371067a15ec75e86cd0d9e182c25983e707a210a43b18be70eae260a214c9bf13aa370a1e8c67909ca3a141e88567080a14143d443e78cf23c34742836b176e2f9a067c0df12c2249c4448a250c2615d472180cf1a321b4442c88551d7a28743b587ad055a347415a8b75038e03cc68f40cf8d2e1a5432d85070aea184c2a980df12c2249c4448a2509ca12cc76383d113062a1c1b88d570eaa1de43de87f910420ab41f380cf0b9e14c437084af08510f9e29986430c820d0c13e83e69aaf27946b58d5705692a1e4a0836d169e113454387bc9d8f037c07d87571a2e1d8c4ea8f109c87141c2ba8961124e2224618885910a2215475e876b0e7a1eb44a082b50eae100c5ba846901e2260c1b08e429d7b0cf406f885910a228744ea87fb1b86371254ac17d15293aa62e68e8198b62bd20bdc0e11d021f1c42c8c310cb61a5434b82ab13961df4188831304fa09d40bd8a51068612942144e818f0628740674e558c2617343468af5107e28d43664e4f94d626c2519cc31146635e2721c67b08a1382e35086a3113d317662e8a5e9bdb13941e88e551305353e1cd8d4e91c323843e34dd5831a0a026cfc7831a7d30ee4a4840518753576418875498770f1c1e583c9187534fe189817719e534b6166814a997b05f465e4cd78586333e0d7803c98fb26ec0a84c5d9d0a302a62dc8e1109531463468ccf062238ec18986b70b8609f40be8d9e839b390c3568014804f018c0e6804d004e314262ccc3f11bd307633086630b2a17bc62c8c1b8b2a17bc597854694cf16845334bd38bde2cbc5524b8d89221ada5b9c0b905b52a560c6870e8837179c75f40c593ca28d41598c7d0d99026609480991c160314039866b0836390a512c30d083a00924e1c0f30dc9257e3f78c9e90f700bc1ad482984a2094c51247b38be6195a386c6c30d4a306a384c2530501062e19583250a722462012c02511fa23e40c583e9942e241a1edce8911e50eae06f849914561fa40c78f1717190de6378850f0f663af219bc601184108ce65588fe8317009447e88f910ca23bc47a83370316240c1ed83790936125c2458895158a234434c8ae50eaa1d744f2876d16622b8c16281ab166a2dbc15980f319ba23ec12a811f1a9a379c39788f3031e08ca1bcc9030386037c2cf8b6f055623ec3ae8d4d13f223cc215833d066a23fc5698550834b10ac27b8113011a0eac1bc83e900a21c243d9418b804a23f419b88f901be0f6c0c5849709161c344688ae50eaa1d744f28a3516620692386c18b093622540e186b101be1a9417382270d8a16fc38688ff038e073c0e588b51e9a17b461088291a5a21ea414c82910b2238650e8ae490f7072c45a81cf038e126c44a82e701be) (ReplayFast.packedGroup 6 0x251e2088b0b10ba3b120bdc30d004a1d7c36484e5128e237c0678945121a16641ee896908be0f4c4b88b2307a222fc4b781db0a26302c620817b008e16fc20b8f251b15251e27280cf128a24342cc83dd007e25a445083d312e2267445f81db07a225bc289894702f50f463468c3107a221643c1876b16411d7e6d8875f19ce263c30d898310fb116c43e4ce78ebe26646d8892f0396073c0e388cd19ce237c4938961007e36944d388898e8a05f40c688890eaa279451a82b519021ffa444c889124e25841558d89072a279c71d4ce78ebe26646d8892f0396233423287e296f3035c43b47e3911600fc457823f05c6374420a84110fc6260c073806f0eae05544f2817716f124be232892f11be1a64154875513ca1d5c4c184110cf620c2497c46511160a9c45782a90eaa27943ab89831bda10444d382271ba11d7e6d8875f0fb3116c30e475f8ebe24644a88e0112f51d7e6d8875f0d1a257c3ec8e171c011f663ec8e428ebf13943af892f12160f7449a475f8d1a1d7c70b89f119ce322270bc32906561ea24f8c4e507b91d7e3af81cb039e071c1b5868d1292244443a88c11b4a25fc2e68e5513e22bd44be86e7107e03cc15c4da588ca167c14886890cca10c4681835d077617e62fc86568ebf139434682a71b4a1d7c1ee82a9190e1d526d2ce1709ca1a3420e8949122225fc1548dbf0dba1d543ad897d0ab227742bb8db71b491f660e381cf0396244443a89791402287c3bd84b713de2bd46e587d892bf1a34644894d10ae06444af4e4392f2389e72c8e198ef628023afcc890ebe216201fc18501ae2d7201cc03f00720e0270bc5cd0af62b2a700cdb307b9376e07280e70fe10a9e0c280d7054e0c4a69aca3513ca1a6469a82b49bab2f9421c4dd1886610c468180e5065933f607d8cfc9b7f11944964db38972287a21fc475081610fa6d8c30d004a033c2728945121a25d44b68db312de16346d849f18b9a27c44fa8275197936ce067890d128a0c3401284e51caa25c42cf8db187ba36ae67a89689b4b2b2c36e85c708ee12aa6c9c0af0e7935961b58c1e9abb2f941ae83bf0489156e188877913ca0ad43bf87af146a184c2bc8d6b18621b44324855b0cb6057c1ec83e31e39355e67c86bf0826375a677c6130af2157a657cdab06d931ee01a832c8f4712cc27f42518d1a000c15486dd0eaa272c24884a313ca28d43be884505661b341888dcb04a21e8a62ec5b118812d265a486651cf5314633586ad0d5e2d7e75d8430952b1a641548eff0eaa05dc6574a8f94961984655487d8cf636a476b8688903f10446f0867b19ea3b5c6b747478eaa20fc1548a8f15ea070c74d461d8cf61a3420888e3018e21f2257c3bf08610c261da8cee84c727943b68a3505662b8c36682590b56335c30e8747103d07ae2ec85328007033c13188df110a25745728c7b0d3207ac3aa818502fa1db451a8ae3058a320436686cf08fa2a54307800284c72d7c25786c9061a289406788ad01be098c72788ca84c70b9c44386a5047e098c3eb806f18a20a3c14180831376395a131c887054604a468d82d904c608844dd830902a22eb40ba80731ba22fa2628c2e7110e07640378c510482092c10d8601137631745f44b5f81b22d7a469c8d30d32321a69cc00d002e3282257c639095d347e29987fd108a1bca0abc1570569335e34c8cd705652aa64df8f1282b727940ad82b48f2b160c55440d5880a1e52013c0d5004d32c62e28cb0999b1a7c55d4379999a0de21eecd491b7d009e1a0802687970f2c1ee4d178bd23a9a676c48d1b252e6e2bc8b9a99cb1a0477348238af2208a66cc32b19b132c634d8e00992715d470b4bad85c62eb2646c2ef181931761738e7098a30b947aa4c3b80ae3a7a0e6c2e30399303e2cb8e969507160c5414aff8cf22bfa5fcc67f1dc12f9e2f78cb088033a142004be587823c3a554c51315512c861898105056912be25780cf135512be06789a5019e248c442895d095d2b862c18bf89523323c6468cc8941b06346b249e1907e212c51a87830d9a18fc188499d84f22c846fc44298946176435941fb83f6195a067ca25019e10a433c8a5f1d0a34dc0f18d110ec60aca214ca25133a033c1e9842913c1267621480cf0b322894364841d19ea2f941b88c5d13c1256e18986cd02fa063467f4429819e2894364841d0aa610a41e9836f12b62f4c2f78c1b03ba2cbc548495b944a033c21483d3141a037c155899d12b528361a88983083f1d5c6768da486a3037c3468b9505562cd43aa875d06a2279451a85590aaa1e7c15986cd083e15741bf4429819e1664512842919ea037c49282ab1a92272c4bf8b41118124962fe8b2f155110a651280df085219ec22f8925134e1a3443e82ab080615643aa4925944a117c33d80df0c260f4406f8a2509ca0aac3aa875d139628d479a855913f21df43688313030a3c42214c925019e166451284290e7735244bf44298aa60dbc06f84e515c210a423483d1141a1cec618442988522502492ca2501be2f9c4d3868d1a920aac4bf89250ea92f9e2a9837106da28943098be708be037c59a82ab01e21d542268a351c4d2f9e06f80cf0b321074309857915c210141b188931ad61c7c3bc87bd1042315c4d88b3f1c5e326c19a842912c223340ed85511c3216fc2af86431012376c13e827510a6)) (q (ReplayFast.packedGroup 6 0x17dc17786bf115a1a8435180d717d20aac1f887551546194c4f585730b1202043058b76921f26044cb88cb103f072c74c479d8e8e1a64131893f12ba22140bd803f115a0bbc46581cb1dfe0aa40be818d0eaa1d6c4e5876d146a27743be82c30d9a0c44108820b046201dc711879c8f3710146938ae48e8f098c0bd803f115a0bbc465855d8396273a2adc263132e26040bd86a50d8605ec13182e505ce232c45681cb030a035c15884478eba2cc45b34263888e098c2aac45b1b521c0c1b642b988b6207a131c44702f60dac13182b90ab6237c3a38b0d0aba155449a455d8d92243c63e8caa8aab1a644a4891110ea25e44be8191140238cc3bc877d03ce07a44f28a350aaa138c3cd82b50d9a1b3c6f286190aba30cc3ff804f07011d1e1b58c5d152a1d1c55c875713ca1d943bc8853136230fc4618d5f13111d1e4bc8747032238cc33c81e31a6d1d1e4bc897d1a2628022adc6a51956156c585855b0b320dac36487470cf2144c3ca8c3d0f0e186c0e189cf11851d1e2ad87470c363c1c461455b86d60c344bf8f070ab637d433c8a371a6d1d1e4d887790f0228d43f78747032212e457c8d6712751d1e49b898906c615e46b5455b861a24d44bc897f12fa37d40c883df0af2184c69142b984c6111c0bd84650b321a243328a49018e2494364836b128e2a3c46d830d126a2524488887512fe25f46fa855b13d1098e0bd87471672237c15c86390d322a54597813b0e8a064450087790efa27943b68a35155a138c58f82c5190a1b3c6f2847d1c66098c15a81e713851d164bc89871df21d5c46187630396396215cc36b18ba2a54597813b057206443a242b98d3225e44c380fb0e8a21dc51982b902fa063406580db0eaa1de41548e3b122d2ce65628b2f965603ec30d8e2911492cae01f88a29617186c4c54a95926a186c49b4a3393120ad46848d788e8f111c0bd84650e061d1c46f8a330b3e1a24332866119f11d1e23286a50e8e33e42cf86650d1128ce232827d94661d5c13e897e94671a644f287650ef2214c3678d0d062509f64a4891110ea25ec4be803f187e30d454a874510b209f413a81cf038e05f4473474788ca1a9456286c319f20b9420186650d12163451989390e8e24f2519ca3312fe38ac4554a3384a203ec5198e29114d28ce51988a90e12231a519c3631a7a35e2128c2bf12f6094438488a292bf0f7c522444782f60c344af867b019e009422f8cf50b32167c76b858d12da25c4585896f088e00fc45f88a105de2ce4710881492bf2cac0bd86c906d6033c4b48a330b3224943ab88bf13ca1de44d8895f183a306c2f78bd3006a2cbc0f9835b1a6e353a519c0cf12d225b465d88a1158a237c519895f0eae1d8c4df876f05522b8c0e181cb041222fc14885f71e0128ce34c890d128a21c42bd8a3312de19e42c689c1183e1d143aa87790ff214140be818d055238ec74a4cbb81ae236a2dbc5b705b132be69a8778995b28d465688688a83116c67a8d5b16be1502595c0cf12652c362c8867916562c3475d8c978d4632aa63ec6690d421a8c6a78ebe98bb25fc487898a96bf19ac35086a316bd2a3e2328a8e921f243c6214ab987be12e45224a29819e25aa4afc0cf12e120de06b8a288e8f226c45c870984f2072c73f425191820b94386417b82f6248c442895d110e26ac34688370876094438489731c4a1d1c4c681911402287c25b8b5b1c4e27d471987790196036c0d48a35197607423a3c45708663c940638e4684a320dc21d817b13560944443895d110a248c4af89731c4a26744d285950e8e115c4c68191143e12dc5ad8e2713ea032c06d81c5138e177a3a3cf250e8d289622a80bf0911257e4d5895d110a248c5ca8ae50922272c3be868d13e60c4c188817d031a09c433686f10fc2177c2628ab8906f05ec4d5895d124638044c047098d1a000c688877b10a20c4c18886cd02fa06343844829891a177a3d8caf517a223641da84aa8bbf177c2e587aa8f471ab442e455988ae10446ad8caf0ab109460bd89ab110a265c128898d144a0d460c8868d0626389c4fa8a1f16b61de40e785d90b8e032c41b425189ca05ec4d589970d1a24fc443895d110a248c1ee898104a225cc71284571e4a1d543bc82a905560c4c18881cf038e04140be818d10523622128c3dd067a0d4459a80df04a2344406980f7039e071c42886e311c22ea43ee8c968ebf01cc63e46ff80d634b449043eb8dfe1ec41f5417b8ebe05ec3d1859912be19ec0678a5312e9257e4c78cfd13051e8e3af859919ea05ec3af80cf12ea1b241b58983128e1e8c4d049478b3219e42898dbf1a6e30f42b381f318b91e8e4a08363019e25d423289c10ef203ec15a83130ed205dc3da87a308891566628894682f705ec2ac87d912be36942d3c1910d1a36cc500891110ea1de43bd8e2713ea38cc51a89ef16b6008c0d486cd01961b9c2d38d949b4b257c48a83dd12f1362e2f88546861300fc3468779190e0c226b2c6af1d751c66286855e8ab305ec3af84650ab2187438c4ce79c7a18d238cc5990a2619e43468d648ab31d7c0bd859919ea11942cc84e5083a1a343a389e5146a0ad43ab8ba901ee03cc4be855908f6131438c87dc9643225c44e83dd1145280e0ed8a0286131a343bc877b0eda28d44df89ef058a2ea41558af5152e057423e80cb0611) (ReplayFast.packedGroup 6 0x920d1cdb312f505ee067897482932db41a7868906de0e3c058c1fd1c8901de03380cf00ee02c40a48597169225c41fb85ef03f62f4a0a4c0b100ce11a403b8c11019e168c67a868906de19940bd8a49018e068c0a48cf3044d068e033830d0346089e46d897e83470fdc61d81a282f711a460885a319ea0dbc54389708163019c23480771822033c18680b10b2e2d24616896f12d23cf445089c1124a06143bc8df3062902c631c806708d201dc60880b10b460ae434486651492031c0bd827d11bd05ee17388db04a102c6033846900ee3044067830d12de3cf4040c03f114101de0338469061a05ec03b808105e6089c05889a685e7168c17981db151a098e3378e7a844f0204186806702f601dc4458469044e1f8c17b4227869e168c6fe8b7f044e39ec0728330810301dc033817b09ca1a34153883f109628d43c18c8901020a6469f897f123e0f72040c68d00ce05ec03b82a7107e28d4644884b143a168c23484e5133a0d6c0ed8b71086901de033817b08d201dc04089a71bda38fc561408180ee26640bd892f039623340e381cf00ce249c4b084690fc600fc44488de80ef019c0bd868d00ee020446f826300ce11a427283091a7e247c1ee861d12fd020603b868d00ce0204131cc8912b2367c42c408180ce05ec23484e507722a641ba40778d1a019c0bd846909ca0c34040839d11be0bcc1848c91045a0c44506827507721bcc131883f0e96279458f8076877318744bd891907b9098e34685cd0de620fc4f0876d146a098c565439d810226741ba40818d1a32244a8808110a10dd61ad82e3007e1874590435b916e0f7430e88c0854f2bd42df8c0e84c72b8c36681c7196d05ee06784e500ce2514486897502f60f7401f8969114230b4171896d153222fa0bdc0cf12ea05ec4b8894500ce237c1848d3e82f71a34067890d128a1394033817b12da165c1ee83d112d22bcc4b78369073905ee34686f30b9a20fc42589e5143a0ad44fa8105055502c61fb84011e0502064f786f280cf098c491888512ba24fc1ad88df0d32019c4c6819114021de43bd877d0f021db451a89bf09c61fbc1628ae3190a1b343678de5016216ac12b84b7186613dc04081ab0551020637286e7093e1e92033c17b054e0204033826308ae0dd446583b916be29ba1dcc263054e02040338de1018e104422b843106b6237c34c8be5007e0aac5ae88ad0eaa05dc566815086eb098c0bd82a7010231944d2806708ae0dd41adc17b01020972153c08104c605ec4b98003050331944d2408184c624fc442892302f60c3404088df0d320a044c6819114021de43be876d146a138c1628ae3190a1b343678de50b56095c25b80b106b6232c00282ef03560a9c456435b845a0834178813b0dc902c606580b102190a0604088df0d32019c140841102f6098c44384571bc2340c1ad88cb05de22b407487c9016e32b43bc435b84c605ec1ad828100ce115c5af8cab134a02041bac8df0822221c65789b086b7098c04088df0f3a265a040c17b0502098c03388870d921a9417388ad030a035c1ad8375131a2804153877d0386138c08680f1010226942ca85ef154a2a4c2a88b3b0ce2145c1ac836d194228f42178ae88103098c49f817b05ce22b40c280d706ea2634500877d09c6044c02787810fde36f43bc8a3505ca232c352895d110a248c0408b61136a12f463c84e686eb0d6c131817b05ce22b40c282e511961a9403382810822221c22b8de11956340c07480b7134a0a8c43482790ab212cc18b86810ef2267c51a8f3686b7098c0bd82e7115a0b9446586a50502019c4cb81cb0e1226941ad8e2713190d6e22b8d568503098c49f895d110a05ec1868973004a000c06f89a506ea237c34c8ae50eaa1d743ad89cb0eda27e44ee877d058a0b0c1ad88cb05de22b40c28117170e0c3c027824f05010d6e46f84e512e6037c49f895d12461ac4116821105e204ec1dc899718362f4c19a8035167e10ac1ad8407075232621dcc0df03960cf45a7842b0cba101c29c85dd19310dd6131817b12e6000c4d2893f12ba248c35282e505ce232c4568375132e306c62a8bd286eb061406f800303960cf46c682b11a22013c3ae875b0e4221444fc89dd169e10ac539865b0cba101c25285770a721724536827119c22a44369406784c605ec0338c65134a0dd405acc0d1195019e13180b511be05ec4c0893f12ba248c03388cb05de22b406b81850d320a9c3e487790efa1db451a84e305861b346f28113021a095c0d5804f0d39019e033826302f60ee41ba89a519563b5460d437584c60dd21dcc26300ce26040bd89730006101457280df134a1d7460d89f914090dd64c0811d84f2279c18840b582f61a94361826302f60b9c4568263030a2dec4c0406784c62604033898d0322156c5c9408192be2632033c263132e260449f895d110a248c0bd86b109ca156c46f8699010231944d2855d00ce1de43bd876d146a26fc1618c810d9a0aac154860f0196036c0e3800480cf157401f879b0d322834648831104ea1c3c378870b0f1212fc0e781c71b121a7437180670eaa1d744e580cb081a02d408e8b17146a2cc40878a0b0886256c25685270a520dd41dc44bf8af61a6415487550eb628d44ee86cd0d9e31a431d84bf0f560ce429d408182f6098c49f8981132e1d1c4d2890f0522))) (q (q (ReplayFast.packedGroup 6 0x2e440458897113a22ac5728d490eaa1d6c45189e513ba3a24159889b03c607f422388a511520f24695408b861a010c0bd86f9072a2e441e280df083a1b0c56282ef01422b943aa875d139627943b68b17166227e43be8b1f0aae1cec1ce8e2f1a661d140c88d2b16ca319c187808b1a9223044bd80f701e609c46f385ad892e3d4a2abc043158a0e540508ae50eaa279458f89cb0efa1d744fc8b310eda05ec37c86c305de0c345c883c501be3a24179893d1316247c4ac88c9166a03dc07982b3032234ac633830f1bca022c13887ff1bce19b40d78c9b0e62331a1e2cac5032e2a7415c873a872b010c45689a502f61be418681b305e719fc5628a9d09ce17946e78bf9082e135c24486270db2049c1834197953a2b1427385e505e6373c0cb84cd1bbe0c1c3138ed2857319fc56884d10572059c769831584d60c1a179ca9d158a139c2f28dcf099a286476942b98cfe2b44268881713a63b4c280864d077a0ffa0fec63909ca1be445182b909a2336c0fe88a718f21bf20feceb7192e227a021c04303fa34ec4c741fd911635244c187cd1355042634981fc8087010c08483c502f62e4420e82f3122a253443c8b3515ca352407b875513960c544f2877d0566078c22383951cbd111e49685850c4615ac2b4844910390f161868045129e0f12022c4010b3e188c223804505ae35a44e4866903de2b541f5c8d7060d042608483dd1a923a2418a43dd88d2168c5584109883a04241ee8e5f05e624544a68879166a2b9468880f713961dec1ca43dd86da05c41e2cd25166a2b946a4803b01ee272c4a4891112fe0e5671d8394821318e408482f3126e262448a894d10f2037c59a8ae501ee03cc3aa875d13ca1e7c4fc83c905662e1c0f381e9031a244c19f83dc85e717e41e2410986da05c4179817d031a139431c80df166a2b946a4803b02121d543ae8949122224d44be89e50f3e27e40e082b3067e07a41eec42b09460fac1c1855706f90bce1b6817101be2b941e387550eba2524488893512fa27945988de50226013c0e0404387ba0bcc2d6804285e72b9459a89cb01ee1df417945ad9a9226042688bf085e7248c4d28ae51c76272c1794043808606ce6a48980808722b426880430c463acc5fc86690d4e221c5f48589173a26ec654404386da18e4186843b0cfe13442d68177195216dc46f8b35008603c45e281b28b6f134421d86ab12622b4446e83050b6d16b64ae8923127e267c06f8ae50eaa2e1c4f283c9809e01340e0431592920c544bc43c5862a0f141e48a4486ff39241bf415d8d26101421d80fb056a34643d487630ed20f24195876f13aa1ed416182c51dda05722b2c6ab15a233d422f84d102e20c1418186d5008e15946bf43518be2164c32741b389a2221c2dc40438d2627cc4c6804306a1057623e815d0b5a06cc26387dd1b4232722fcc19116f516e646e862104d60c1c4dd816d19523b0c5f4431582f6064424c89f306261a443bc877b0f02279418a87ef056a1f846d780f7099116de3108dd28b4f180454e455b954217ec55545599ace013c47884c884cb16e41328632895b0e9c25644e78bea2a7225fc407084912b600a8d38894b0ef441e429787ea0a5c2fc43098d26290a179c84505e622144ae8308873b0f241ce40438d4e1aa44d28981115a010c5f443098efa211418444478b0a2e821eeca1713190e563be884507290f46491888512ba2fa41d48a50878f037c2238ae487730a244fb404389a21b6c1e3862300860ee21e3c3f1078d0f3676e88ca878f1b6c280862713750ee626886610cd62b3c739439d878e35844a4439585e60c262e1830914a2235466a437585122f5a1adc48314b10d465688980869713241e6431593de0bcc4ea86b70d762f0c665868f07661baa184c4a31b2d0bce3488b8c857322c445288ab11523acc45142a799b214da106c20d15c509f612c86cc84a31ab42db4227878221ea100ca1d1e2507f66a882aa83ef3cac37341c185660ad40f481e70ffd05ee02080cf861a0af2058c0fb1301019e1a788870b3637f403381d51c3a383439f4067869e10b454684370a2e3872020c0670b462b04033804116da033a03bc2b513ca1de45068763137e0c4c43b82a91c7605f406580db122d010603b80cf00823bdc03a806680830104058817b0c36260a0bdc5a70792287a058cda5131d010603380cf08ce0dbc0208f05016201d62338b588083033c272806708ce0dbc2d180770d9205ec11383f71a8a299c61d838b0cc6199c332804100aa07dc10081fd0696195c32a85b10c6e182413281c11ba201d2113c9a712fe247c4ac83dc82f71394067817b12aa26844be891d07b905ee033846709ca05ec4a883b9133105ee03384671caa260c07d82b5188e1d9446688530fc63162067c0cf12d203ec0bd822711ee28a2113c0670b4601dc2348ef70d1107ee4df8b8282f7033c4b4817b03f633f451441fb819e25a4486894513e1068e33586a10d460526681843106963ae203bc0671d12068c03b806703f605241138cfd12f62cac71382ef16a1089e4bc898701f6354c113414988ce168c0a4422785520aac0e580d711860bbc45241a380ee068c4c78cfd14021dec4df83950555068e11387d900ce089c03b81a3054e36943ed884a8347089c20e80771b4a068c67e887506a1089e03b81fb861a) (ReplayFast.packedGroup 6 0x1d5c3b18769137e1ed4503898708ca0f743818cf91272264c2018d8e857325e44bd897f08ca311c381897c832f1b245c8869f061a065c3a240358012002c01a82a5040e350c690851f060e2a7a13bc45b08223a2467c41bb8d3e1afc3648b911d6e17a46e7827703223adc34f86c917221afc2f48dcf082639ec1db85bf0b322ac422d82b901f61d5c54285850ec61da413780c7137e1dbc59887b51626044429e85450092288410381bb054a345c25984410cb61cec15442b9926a25fc1ef82791d42312213bc3b70b3211cc3648ab11d0e116c4c5897904f203ec3ab8a850ec605f40c689bf0ede21e448a88770552036c06581c512261b9410582c08163010c08e869f01161b245c88945121a02c40c882b912da281c3aa875d13962794598877d0eae3a94187896912e209dc6a6839d126625bc6f281c0857306443648b910d3e010c18683b712e237cc52780fb12d23a2449983df1892182c35f85bf1ac502c602186c917221a7c186896b0d7e2b140cb83dd057225c44b48df30eae2a143b18177137e281c4b68eb7072a13346ef850113a60ffa045c11d1196022c4c686f3140e02c44cb46f38116263434f830d0eaa272c4f2877d1d4a2694179869d8eae2602058c6c9076e26943c189cf01e603dc0e280b104f2064402189731246221421d8299127e2d844af89e308ea3ab21dbc69f1955022e34f830d158a022c46f89810eae1d8c4f289bf0ede1de434f804312e61afc304892312ba221443b82a901b6032c0e281cb0dce265c6558dd9134a104c266848904f2045418782c1041632f2138c2ab019607da08ec6f3023a06440218271117e0c4c527877b01f61d1c4604271823a1bcc27282710d3a26640e582a913961df41db469d808625d40c8869d0df32dec4c1469d8b321be2138c19106261de43bd89e5137e09c434e875f0eae281c4bd469d83220c4c3bd89ef0d922e443b0845b08221a7475788df0d261ad42df88831ba11d860c883130ef2279458f87610eae2524488897f075f09e41d7476183220c4c3bc89e5163e1e043f7877b137e1b245c886391586327c15a87571c660aa407b89111d6207141d781e904ee1e2234ec6c91722116c2088eaf0d3909c60c883130ef2279458f877b137e010c4a2890d056a0aa41d780f7038a09dc13887888ebf1dec3a3c9bf16e2238a385c6c917223702091c123056d1be6364875e8d3b0a6434e46f3823a0644442895d1246232c4d583af04ee09c43b082b5062603dc3bd89bf0f390ebe0c883af0ef626fc4f782a9055623640e281c901961b9c4e38d950d22177c4e8849d148d1a7633f8411086637446b78b9f06d9047634e811d019d18ee3ab8b030de504763648043023a25d4466870b131d047602186c9031a05f40bb811d117e230c42f88b7117611941ee8c0109fe140c55887030df222e446084b307aa15cc2cc88c701f6158c46283630a0e079c0f485cd088a1e643e8834111cd04763648043023a25ac48a894d10f21d1c4bc845b0f9218ec6f447c98f0626c40828a6a8f53176c0e58e228f3b0aa40e28788823b05dc364879d1d0e30042cf85990aba047431d455d8aba25fa3cec6c900862514438890d0e8e25a40b8845f1dae37a23a3c0fb0eae21dc3b189e50196036c4df87468f130aa40e48d888f0729344d847478ef207dc188827119791c2e2328e870e06167c2cc870a8e7708bc161470b934e35b44d0469d8d3a237c38586ff8d921cec37f898f1186293c07d8b2312f21d1c3afc45b1bd11bfe39d86c91722119474385991dae369c37f87468abb15744bd47478b3e18ec464473b808622fc4ba896b149e2c8c07d863b1b551c2e021898d0c12293a34ec0cf0d3a15962b2870b118609e418b877b137e0aac06388e3023a25e2385c6c917223a1c23285991dae369c37fc6ff16f6230237fc279062e1de44f2855d0eae25ea2b2c6c91722010c45f896b0aca04744b4469d819e1b24021869d0df322fc46488c30b3e3a1a34ec0430d9218ec34e896b1bd2116c5bd89788d3b1b240218e87149e03ec6d5463b8ae6167c2cc89a7132a2efc30ec1cb159518264b980f101f62604712845714f116e60e78b32892f136c4314421892e122c21082a6836306c40d485348b6f020c4dd828f0dfd161607d8a548aaf0dcc5e041cd8d5604a468d81cd06061d7a1e4c59914e90f1602981d9006d010e0bd8043078a34ec4c843c582f6010c1e28d4913090f16021817b135a117c5728b350eba03c44fc8cf51722166476b8b63176e266a1dbca01131d0e762c2892d088e188c0fa8bf919ca39d4338851909590c5606c8a08808700fc02142cb87f62bea098c67f0d862a746eb8bf9082e135c31384890db20b2c5768131060d049e0a283b70d71022e15c8a9c8087010c0458127115a2b946a489cb11461df450088a502cf1f340238170824f05ec0b3839d17221be41868ae50eb6272c4ee877d1402049c6a48978824f2a742df86c305de2b1474483c50bf617a475f8bf9082e135c24486d9024e0c521e2c8c3126e07f44c3439d81be33043bd8c8d11963a944c641678c7205ec37c830d1cf22b141778a9d0b7e0ae4572875b13ba06cc5c883dd073a3adc1ca84cd1bbe3b4c4e9826b07fe0c1c0b38500873b3524460893503fa25ea1caceb70bd2373a0fec1cb16d1022e021817b072a)) (q (ReplayFast.packedGroup 6 0x1ec0f883c8801301dc0e680cf008e00d403e800900e3312c0388b5b01ae0c3a038c8a501ae0b6a004cab10b32080c0ff857303f21c0c272870b0d922e440218185000e002456a8245069601a41e280d70ec60cd445781bb1152229c3fd85070ea5002600386ab1bbe002436c86d700d201c426a800d0c5a020a0c2c433082a0d5c3dd818508f90d5e339866f175d01f603b81cd018e01f45ad82db989616144bc407d80ee011c067803505b603a4009807c85b7033c0238ab1040607fc38186c91722031c3858077039a00d40168009048b0aac437834a801300243558ddf0db21b5c1ad82db001a08842d8824485b70e6c3198d03043619cc16d434b8036001c56a8757010a252448881c112f901f65588599040607fc3648b9107ba1aac0748415054619d408385bb1aba10c203bc6ab039a011c0678035061a08fc171837f08ca0d2c03b8099073a001c0ec806f1cba392c03e800d044209041478ad51066020a03ec2e303b201bc72e800706ae0f14417815500fa020a1cec19108f109d60ec806f073e295c72585e700190266171809880ef11941718043061a0b0407d839d04ea01bc72583e700ee262a1f3c1d90522295c20d839e873b16646fe827486970d2c6ed437f806a033c02381cd047e1c2c1bf839d07ce0d2c0c886c91bd208140ff820308fa11fe171806f006e2264110824088fb10cc20a847996f61f3a1a5c0e706950f9e4bc898b01f601da1cec37f0e160b8c11f86ab0d922e4455883dd0e0607fc101839d08722f9472e824b02a6090462682cd0dad0e7606380e701ca236c3e7437f8b322ac21a5c191018e03942c287ce84eb0b8c11f8ddb0fe202661518098839b033c43e804682e317ac5e341078d923a1c23287030b32147a029c2a316e5011e08380c7008625d44868871128a033c01a822d008e25a407d80d701b6032c450805311be1a4c3ab87630ed226fc3b787b505520b0c16281ab03a205f41bf86e480a71b245c88043047e0b8c0b88177032225ac0298bad06060c14405800703b216da0b8c04316f625a2029c6ab0db208fc35582e31a36202c0ec806f1cba377c26a817114c9011e021810712ea24344388945019e00d4116804711be07440bb8191180225aa023c043018e035c450804700a606444b5417180de07640b840538086031c06b88a1008e25ac06580db0876243443889450d92014c4b88a01149e38cc3bd878101ee26fc4f787ef0552170c0d486e30dce1f746ca8691069627420b8c28f0e2e0f1449083bf1035014e171823f0d56167c1488a4f1c6603c40f18eeb101607640378a57040e397412080531036299420b8496808f0b8c11f86ab02e21344568804712620c0c18285b7039a3bca083c043020e236c4b44107819e010c15589cb0efa280408341ad8626036c34987710eda272c3bc883f05520c4435a82751592362420581ad0ea10c4e34982ab008a1d544e5876d0efa2114162831112a61ad20e8c69306261de43bd876d137e27bc16182c505560aa454b86b5035616a4056847901b607421bfc47f08fa1102183c341009a0dfa052c0fb0aee27042b1871f03c6029408842b98a3e0f9c1cd8bd50b7630ba12dcebb1b15059e3d08d66808b27f454b403f97222b0c22d892d06da36a201ac03f008a00d41ce8167030a096c18388c084b71b247158639172221d44a4891101ae0ae412d8709126a25ec2338b46857325e415c85991d0d0e761ce81678d92010c744813112662514438890d117e035c12d810782ce25aa01ac045007e00d402188a1020e0644098830e87d7141c2bb8afc875f035c71b439d830a010c18389688263116c5588ed71b5100fe01f80350d92010c442895d124625cc46588ad02620e744c68ea50efa138c06b87091c6a265c4c0825b053224fa12dcea50efa138c71a87810fde1dfc0c28a41136a123c6b38279022604346478559009a03cc26487df0fba1b9c3db81e5041e184412d439d830a010c3048cfa826322b40c2830d134a035c09883958b0a2602098c69f026100fe01a80cf008a0e5401f88af112e216c44e83af11210e560218107030a159437f88de820f1b244508891114a119474387030b3222a462388a6808b00d40678045020e064401a86c900862284455859f1bd2116c187cb7b1145011602186c903760614187804512e23a1c4c5404581ae0aac3ae8b31030a010c5b3830d072a0114160870a872b1b245c88395158635144b5439586da0e544b58da912f10e563648e8702e225a2187c59f1dae25c46d4897f060f03ec67d41bb9156167c0dd42c192d6116c4bc41bb91423a1c45241978c4619f416b8ba10ad62b543348d2107d504764ec8e1081630f7c13c8ea50af234a2045c7a50d22365201ac6c90086047434f808b006a22fc35f85bf0162231413b88c101f61d5c43b876313ca031c3fd8779032e280446141979d0e2c6c19a8b248163010c45f86c90b322ac4743845b118617e44604035823a022c09d80b1158a237c0dd869f04ee065c0c880350aba1d5c542876304f226fc79d4035832e064434f82770d7e16fc56286c917220c342cf8ac309ce17946e78413092e0b0407d8757150a16143b4826f018e2cc4589811106ba012401a42c186d625ec49a81cb140e1d543ad89e513ba0acc71181e312fa188c6b441978d3e09dc0cb82b901f6) (ReplayFast.packedGroup 6 0x240c26e84d70476241c5f384e7030908ee48188670512164424c842b105a0cd435c85bf0772151c32885150c4e30841fa8082819f148401f88fd06e200a4063890310ce033c480836d0a0e15dc0fa8677145a23ec6d488f901da0cf400980bd017602dc22a84dd05120aac545875d0386072c4fc88b516960ae424c8d43120d07d601f88fd018e24240128da911f60aac1b180fb0eaa2c5c11d40cf818e00fc47e83710052240c0fa8025125a0aac22d875d11f60dac5988e3515fe033c44a41f592060dc4311831106d62fe40fa8449125907d648186230cf2167c66d86d5184219a473a81f504890c464818623018e35a40f18873056500fe18988f9062200fc47f4313862223fc4818dbf120215dc2328401020e0dc401480c71b5223ec2b1859f0e16078c74386890cca198467c8907067629c42ed83128677380c1034311818e240c2c8831111f211940838a8f1d0e292c54985bf0627241c58482aa8623240c1e980ea861f107c47d4029920600a447e80c70b3e33d417bc8db11f500fe06389030b3e283c67a88fa805300a448384e5007e039c47c81ad004a241c48182f301d7352447d403f818e1c9c48180c7112a03ac71a803f11f50b6e48188ff15a616442a8403f9a9a1552014c0c7120600a447c80e7112a0aac3ae89cb1662211471a8b8f007e23ea13ac9030b221534331868908b6161447d40299206031c014859f116a00cc018827511fe176c0e582b109321d744e589f9108a2f3a13ac4990aa216fc1558d2f1396196c5d54029806600a401880c7120609d42cf88ff045a1264538820703c623843418b4b07b623ea012c0251211080610087c684eb16445f041bb81720b5204cc23f05c602640dd82750fa50b5e0c38ddc85831ab46b242719492199448d8688847b0fec32a423b897211120fcc2e115bd07863068718839b37ec2a741bb847e026407387d2835b00941244185994e1afa0afc17b008625da083c905020e074c06381c305621d6c4ee875513ca22d40ea88ff03f238444808aff02be0da40c2415f820e004c01880e9018e070c158875b13ba07540e688fe820f00c43e980e5112a041c06381c305621d6c4e589dd108a24140af890705ee076c11d823d11fe06b448185cd163a372435d857b1212128447983dd11f906b606381c30562272c422875513d6039444a86390b3e06ec5c788fd0ca2195c1fb8dbf19ea182c479890107d623ea0afc905020e00c43e9815f047a070c0ff80c705621d7459880e5112a1afc330868908b611940d6415f920a041c01887d301ca02f40f082f10d4a32ac4818e7b0d4a031c0e182b1143a02ec05e86bf0a8a14fc218867508b611945c888fb02be23f2127c2c304ae1b32083c107120909162c4867d1d45041e08381f99206070c2cf80c7055a1d544f2875711f619ec52941bb9206031c0e1803f11f6390415641ad91fa38d447d41858eae23ea083c18503aa061408388f300621f4c05e8e7b1209061601881ad030a07820d6c1c311fe041c47980c703a622d448282ad0eb6277470881ac830b23fc08388f30062070c0e987d3017a24142338185035b2db448041858a0e15d45fa4107820e24120b1c0e51129041e0c281ad120e031c0e182b11396211401881db03aa22d43e985d5017a02ec072816315ea1ad435d889511a224245c8868b09421e8c33a810711f906b60c28031018e070c2cc81d50fa602dc05e80e5112a0ac43ae8b310fde06ec0d688fc83a31b1c36186a31d05061647f83710062031c0e181ff055a1d6c4ee81cd030a22520e6c03101ca1f4c0e988b51c22240457f836b08b61c0a0c2c0c7055a1d743f78b310af604ec07480b7017a06ec47e81ad030906ee1b88867030e38d46b388fb0966116c43441ad8d8611943308688832f1f1447d418d88b60daa0c2c9070b9a2b2a0bec45b1ab5057e25c843b0fe61f44479836b1b361f146b3890102fe063c5fd867910b2200c43288ef0cb6197423b86cb0c1633fc1d883b502be14cc47f858d1775057e2b9857b1de2159a098c0e7019f03943e940a591b2365204cc0e50131027e2ca87b28103057c15a4077809a0cec1c1407184e207241544047864e0ca422140358be2195a004c0cf001200d402386c91dea04c403b80710d3e1b245c884650b4e1afc1ee85fd0bda33e42098dce80fb17dc54e404780861a7c023808080ef1a7c17286c2808f0bbc361403b8d923b6a004c035045a073400488df00fa011c04f8693007601dc0be818d0322036c0658105122a253443c897913160ad40d6876313ca0b0c4df89ef0ef20aa42e18e3b1d1d027e4c785f91305011e01a80cf008e01f403d81cd0d922e44561836b0e160a442cf830d0012237c116809f1116263c4c18999128206443ab8763137e0aa40e180a51342053616b89d3032d027e3498043007605f40c68191058203ec3ab88770ec6279406d80cb137e1dbc3bc82a905860c44127891680fb002446f81cd019e011c3648035045a010c272846515620f74385859900ee01f406b88af0376228c45386930c7501f603b80c7086610e420a841317ca01f40bb803b0df101f60a6813909fd00ee527803b01f6252448881d080ef21dc01d80fb01ee260c4bf894912220c4a004c077008e033c0048465039a01c203dc2910b3e076c50185f311d6145c32b8e77013e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c0e01880e88dff0aec481817b001226a209bc04f16f9004e009821d047e04da37cc411097e19d213ec27d0565001e0038d348de7001c63d46cb800e37421bac00706e90d4e00383528d83001c39f4289800e0a2235dc007109d0a1600382848d6f001c409432d800e0cb2199c00706650e8600383a08747001c1d14331800e0cc21cbc007072d1a7e00388688d07001c55a429f800e0a7a340c0071511020e003808280ff001c03f467d8792144c2a6467983da0fd233bc4bd191613c2339c459089518ee06b8d408c6316841fd86308c6f36d422840718d1a01c22a9c62705fe1b6a008c4990af60cf42e68723002109962a98264814b2b84052455b8ab60292319cbdb014918be38180a4818b0314052462b9c1e0292314cc11014918963ca80a48c472a9c052461f9e860292308caff0149182660580a48bcf28bc05245e39bfe02922e5c9bd014916de54180a48b17162c05245ab8e2602922d4c9570149169e56c80a48b3b2064052456f8ade02922cbcd370149164660380a48b1f23ac052458d8aa6343a2c4cc1f0149161e5ff80a48b0730f40524581955602922bfcaef014915f659d80a48ae32db4052456d98c602922b5cc41014915a65fb80a48a97152c0524567960a02922b2cb110149157657580a48ab32ca40524555953602920f7c1ef014907b60f680a486d30da405245418c4a029229fc62f014914f631480a48a3f187c052451b8c56029228cc51b0149144e2bf80a489cf19f405244bf8d02029225ac6790149125e2c480a48923160c052447d8b1a029223cc58f0149111e2c080a4885f161c05241b98aa606e220dc5530c6507c62a981f0880315c405243f58ad602921f5c56901490f9e2b680a487bb159c05243db8c4602921e9c51901490f2628980a486df154c1b743a78aa618da1b6c55306d904062be80a480230cf424c81011446108a007c17b00121dda003c007111e05ec1d38866800f0044003800f074e00243e943c58bc6193a1e0c29b17bd0ee61468320876f124425f413f827e04421d9c0db1a390e9e15d8886817302e409c439f8d2639921cec6990155008e34c802286ff0bac360435f8df629442dc8c6886b716e43d2434b8d4a0cee17086c2857317344fe86ba814b0ae448082bb133d01c603880a4857305ec15c43378b262b72189c691091a1aca188c6990d9d0bde08c8c2482f303dc0bc810c85e7012c37b42db89361ca216bc2c514221ad215cc009134509d62cb8d8484cf099c65c42718d6e20a435a42638b720aa2122c5cd0af614ca11dc187106d08ce2bd81f5804a241209cc483027100be01783c106bd07ae34c8a0a835b12846c041858d320b14571811702322f8a0b1c40d081624a46b881ea8047093c0118ae3058a1b342d581ab015a0012055c24f00460ad41598ae30d9a02ac0d48c16816f02dc68540bd817a22d20a6c3a7002e003400a832d066210c2076c043001225dc4c2887d1359026633586a30d4210dc421800d06b901f658b8a351bd501ee2cc807d11e62ac4484802514be2404309807b0af209c42a080c711f61a241b180fb1c3e29545c2879702ee0cd4774850280fb098c1a78a8d020e10e203dc8f3121223f4012890106da1f146d488fa807f1a64366403b8bfe17ac61040298d26282a012c9030b3e00a4342802511e602646a2846711f623f45b788f8804b240c2cf802906e2009447d836b0076241c01f88ff00fa23f403d88b50c362424472890106c603ec43288f511de21dc06580db056a27043b48755107e1ed40fb84430cb6029203ec0fb08ca2cd447c403f804a23ec46d803b120e009447d80fb06e20dac481859f0052219c43288ef01be035c06580db11f2225423288fd00fa242440f803f11a21a4c3ab87630ed226fc3b787b50552071c162814d12020d8c22284b509761b92075c04f031e044203ec9030b3e00a406f88f908ca23f406b889519d2234454c803f807e240a01dc02511f603ec481803b11fe21dc06b88951df2355445a403b804a23ec03e89091206167c01480eb11f2119447e84b901f60dc41b58b0d12020d8c5c58444804b240c2cf802908b6117c47c88fd004a00ec0d68ae50eba27e40768b5705e62252076c233120500ee481859f0052116c22f88f901be23f443288f511de241c24c80ed11fe01ec45a8d2f15ca330478d865b080e1d744e5876313f22114215803b0d720cd41d985bf0b962aac4e8890103ce0aca076c9030b3e00a422f88fd08b623e4483849901be23845a540cf81ae38d203ec8fb120627043aa83b711fe281c03e88b4817b17b419b4099920616742308028807703745934029805200ec34486650cee10cc012403b807623cc014890319ea24b434488fb12021994219841f11f100ee01489030132240c01d88f901be0fdc2008cf507220e2c47d8049066a03ec20287be807700a4481803b013338e4561403f916a29c404c403b95620092014c903005223cc6a680c705ed00a601f88fd06e2033c47f80bd007624240148a5f12020db40fa4029820e23fc014890308b610bc47d8a5b05b612e43e9890705ae058a01dc107120600a4063803b085e296c3e980e51da209d205ec03f11fa23e406788ff06e200a4063890301da009405e80b705562dbc33b803b0eba272c47d89f9108a061422a8d0f15ae07cc223418591f2) (ReplayFast.packedGroup 6 0x19d2243c7910fc10f1628f83c48893139c39343c7897e10443394347868e1e2c3d2437788d22d1a178c4650d11041e0bd827901430024467401990ca23bc01280190b7e17ec2f485fd1842041c47c807b0d0a119422d84670d0e23ec47980fb014215e4152c56306c6079c0f48d15045e1da43ab422f86c60f7c3cf87b51afa110c222804d081a12ec37386fa814301ec22d88fb01f6009423388f306d611941ef80030d86104c23988b511de219430883c90b2e0f745878a2103c6182c3e980c30d760adc054848901420bc43b187670ed212cc09d89bf0ede1ebc59887b5088a110432d82a90392071416282c30dca08bc66983770c89041e15283c711f6037c22488f3020e2b92224cae51c9a218407d875514f62c5c2ab43c7985a23cc33d80250b321a24324845e854b037c20e80190bf617a461085bf0006225456282ab0eaa1d6c4f287af0b32041c46d88fb0cf6105c3448877056603c40f183c708aa12242c6812b0792164433a8d0105490f1e22f88f3004a18e426b84491212360c304408981121f8a083c755162e3a2447d8bfd16d60f1c259846902ee13fa020c33503862abc21540198d7e000e35886690d161a9435086a30492006424381c300060f4402080a103b60aec2cc810711f223bc45a854707520cd436382a905e21d543ae8b3501be04ec3b689f901ee0b0c1628b3f085608442038c29109e1ccc40c43d18f760f44482408b8ec2022a147c761051d06163b081848e171d8438542718ec209c2038c76100e10d7e3b0835e82c71d840b1485b8ec231da427c761193110863b084208bbf1d842ef483d8ec227423d8c7610f610a9e3b082a683831d840e048378ec2356241ac76119b103563b080d490671d846e1427f8ec209fa417c7611bc520a63b08e08903b1d846d6481b8ec235c240cc761186d205e3b08de6902b1d846f748138ec23652405c7611b111ffe3b08cd08ff71d8449444c18ec213023f8c76119691f8e3b08bdc8fb71d8452847d98ec220d2255c76109551f3e3b08c7e8f9b1d8466443938ec20e4a370c7610dc11bae3b086ea8f6f1d843db47ab8ec21eaa378c7610de119b63b0866c8e1f1d8438747a58ec21e9237dc7610df51f263b08abe8f7f1d843ff47058ec21c123ddc17b04911ee606f89728de70fc428143d18de61ee417582ed0752006400184870386092435186a10d4a1a2c33481dd03aa0e5c05487bb11be25cc46588ad127e038415787550eb61db43b0888512460b14161820d022e046c105821107a2274402f833f05e51eee1a68e1a8de7000c24386a30d4219a400a80170de607fc2a347b98d8e000e35186a10bf600540068017049214843dc8019102a000c3e982bb1bb1121e35288df00320924351868b0cd22a9424382bb12e637644a58923110a269405283a90c26384c36388ad05d6038446587bb10b21b323ddc761143a1dd415782c5058608340e4811b0232304a324c0e107be3d3c16d4487849205ec35186a10cd224146108599166d041e0bd8c2080331a843518ebb049219ac33484870a8e153458785fb002a10dc0bd8019020d03a609d80e8890f1a843518ebb049219ac33481ff0a9e17ec00a8017001a10dc0bd87d3003303a409d86a10d463aec33480191c1617ec2a385991159006635086a31d7619a400c86390cd610dc24385470a9a17ec74582bb1c39121e35086a31d7619ac21b86690b32121c6ec854e890f075470e40198d421a8c75d866b086e19a429087b90a9e151c018859503aa22ac00c80e5072d121624284870ce9185630a82730c911ece1fc81a108691e8e2088d048d070ff43414447888e0f2456e467386d219ca051c4ff014613ea0a4c1490346179435f47a187ee195a28cc51903da1e223cec1a30d851e5627d850302d206842f1c083053e150432a42d78d260b5a127c699049d096e1cc825a80cf119c03344fd8bc600920a4c463029107f62e881fc86eb01e41ba435187de0d420d1c463034513962ca8bb888e31394238446b89ca11aa237c4e508dd0986272826089c3139427044df89ca137a21ac4fd08691406280843489ff13fc21a44fb89f610d2281c503086906860d084348333066421a44cb899610d222bc4570869117622e843489f313e421a43f387e610d21fec3fd08690fe61fc843487ef0fdc21a44d389a610d226ac4d50869133e2678434899b133421a44d189a210d21f8c3f108690fb61f68434833b067421a445f88be10d2232c4650869067e0cf843488c7118c21a456d8bf615b23c4c4bf06d20f9a3c1c1db014911a623484348eff1d6c3d786448ec3257415d88f502f600244b2418d8ae2063434443d787ae127427b40b182f6092405888b11a6626a43b088cf0bfa1afa3b0c17b1d4a1df407684e3019d02c61248ef5119e34cc35f89a90b7e02c22f0c19711e50d6e33d8ce911f50a3e1ad85e085070a3c1418082815712fc1b48d6e808b1a4c54b80450dba20fc4f2876d146a02aa0a0c05b02811d7e30584008ea7166c5964747844a020a3a2c0e11d811cee28b8332886b10d439d88fc886b0aec4c6442d869e10d421684368e7f0f2433a473b82f600244c8472787b61b52391c4590aa91c6624b829b0bca147c3284185841a061238bc6170e272e94159470b8226043c0c187fe89270acc15a803d01e6124a384c68105a9)) (q (ReplayFast.packedGroup 6 0xa1614280a091fb30ac05048f79762028247ac22d176923c65a180a080d701ac050406980d2028211cc2390141086610c80a0844308840504607845a181a2f6c5ed014117ae2f580a080df01bc050421d843a0282177c2ef01410a3614680a0845308b41144247848e0282039c073014101b603680a08bff17fc05046018c020282121c2430141092e12580a085eb08b417a45f78bee0282172c2e5014107660ec80a083a7074c050429185220282174c2e901410b8e17180a08dff1bfc4d248eb93ca0ada45bc7bb0d011e9e34984a708561f1c3e08a1d108a0abc3d3852714ed1e9e3e088450f7a071c0e7869314ee282c2e385d9116d086e10d80a084b3096415942418482028234ac6950f4d099e13380a091cf3a7427a4149882205223afc9e5146a0acc36681e30ebd239613d82368f9b132c27f45e387ee10bc2f145f18be21f3246ec463136517ce2f980a083cb079415948db8cc2199c33184b50df22602129c64b04a6190216ec5951e590a5614a82dd0641233e30488ce91af266c0bd88fe91ab101407d8bd8919f0aa4022848d1199218e34682b51d220b12016c2dd0d5e067c0968151005a01ac43148cd939621143aa876d13ca1a3454b89c5056a12743ff48cb8baa33da2bfc57f0a3e12fc1b583f483af075c05048c9863a0c7c123432f802e003400a832e8cf719ec5c8817b11f5231e06780d71429076e0ed80a08a1b143465846e187ee13ea0a4c3f70dc20522462c67b08be1a2237acbe101411ace24c86b2845f1bd46b3413786c61e7c09b856301f6079c0f4822e91870a5405043ff968a0ffa460c2dd014122fe2df85d11177259c05048a39c76228c3bc4297852e0282459c47d096a160a175c2eb01410356283833d06860352427c411109d0e0606b854282233bf44cd4091809e0e04048811089db115c50d448b8b9217743db447b891613da23bc47b08ee13b225bc4b71165122e23a84f48847122c21148b9884622de20488af880e20f2427c457000d210e34c82c5041a1e823fbced904c1181662188fa89bf09ec57b418b83aa213a033c18b013202843028905127e019c176879d199a1fdc22c84de8fef260466689ad05da186c3ce406785da31944d28ccd135a24fc3ce806711be311c4cb829919d22602033c6a51c2a24fc1768c65134a311c4cb834f1bb2019c58346058316026405082bb11e6009400c88ff188e15c204cc099031725cc15d88f8827308cc2e888b68133028404c82ed120a04e400c88fe827300941b88233039617446238a07096a1d543ad89e513ba11f429d8535066a14140be88fb06d603ec3fb83e6826310dc4578438813304c41b88139113a1b1c04c8aba827304c415d80e501ce1f5c09880a1027222744cb4139834e333456288df027215ec1404139940e1d6c4ee8755146a1db44f281cb0a4235dc0c588b71c460d0444289ad049e124a098c139014218144828131113a23fc11980251d560f7c2e88c93096a11f4315860b140e31cc32046058c0a210c36148b7839614ea421cca7077e1b1a302c4370cd61b0a062c699018904e609c86c3194e000c36385f50c0a11944824139833e1b0c12e866b0d421a8c09c8017002a053400684650fad04e63638b4510860f0c28080e50272054245acc67107922be208846e915719a436148a985f20b520b0c17f02c11ca634c82c518c20c422aac4a10e51137e20880ab14fe15520b7c48302de137a453c53313be0aaa393c63914e21c9a0b1c65d02c5155625f85549063104425f8830914b104422b84328b23118c2c848a393ca07a4159416181ee056c25e81609143013c3df47438e861bea44fc517054219d205fc0bf0d3d181636186c70cd61a843028430873b0e7415446438d1e1a443d240938c86024c320489d80061b0a39fc0030e7d155620884590aa9024e049827e8aa7154c3b085009137115c6ad451988f21462427c517109d15561b48555143605cc270489991c22d5a314c6a3082633e2050c8cb057622d40bd80a0881f11a431440b3816603ec20743fb80c6017c0c2437587f60dd244bc45714791bb6031833f009a1bb2448c5c70bb20a3a447c16b0911222e3ae875b13f227746e24485890a12222e2c5c50fb522263db8db8910f046c08b87da90f715d428385cd0d26347a011c2a900460aaa216c59b085907360ee8359039921e620a83308b571e242d581e301e20ada43ac46310e70fdc281440d8bc6140207ec40d01fa1102438c1a9056d00b60a7802d02a106ee05d81ba8ea707743a9486987921522087c003195502260868089021d18ce3758c028c3b176c30e4199892206842f1819907ee020c2a081ef07ea18cc1b5486785461c24097808290c71aec38448618932037c5638aaf1059217e3df8da30e1d09de77c88cf049234cc4cd81cb04ee2aec4844277849234cc0218977135a09dc74c8984909f166c546481981e620d23eac45f089515760f180f10ab91f362a383bb0c9d112626684488f7702140e047a995b628e461f47a18232046c41e479187320e94301478b88ba13ea3b0c1990342020a370c4cb09f50f461e88caa896312c437087d48e4f1684328468793be1ea2342c69313fd19ce2d087a08c8b015c103460989421b722f1c1a10332178a2fecbc91d95164620989b28193046406481428b1b05fc3e645579722) (ReplayFast.packedGroup 6 0xb846a3454391161d743ad89f913ba057c29c45238a8219421fac1ef07e91206265878a829305240b280dd0d462aec2108263047f32ec4c0414984c603741e8839908ae05243d1416584c60c1c11f41038d461afa06ec307001e098c06e81a8816f059405b88a502050c5e3158679097e0daa06ec26301ba15cc6eb829b0cae0fc44a586be83470a6c33940dd81ba179435086be81bb098c6eb8be904c60f444cb86c705c2237c47e81cb1c2610841d4888512460c1c00780d7055e1d543ae875b0eda27e44ee847f034625cc06e884283471b1c17088df1c26108447e826307521afc0d1893f01ae0c5c0c18560862f098c1e889970396035c157875b13ba11fc3aa876d060e003c34c888512460c5a23fc5090b9214d2224c0d909010c5e16182c50416221a149c2ed05250c1e1318a9d060e13346eb4307860e154c3418316884f098c5f443178db6193454e430784c60af212fc28303b2090211fc1a9001d075e0ec8916835305ec4824191869e16440eb418d8892003a0afc65d0a46109a0abc3930e9504460708542820f02040ab8d6681ff1a6451a88310c0902c62df85d503b62a4a033c2630dfd003e07f8067135a098c4d480b1128615ec4cd800f0386076c15489cb168238c2007c067135a098c4d480b1128615ec4cd85730af20f2458781070eee21e400789af172215ac08885eb0b6a217415188ed05762c8c4844111935a019c13189a90162250c2bc857b133615cc1e48b91031a160a076c0ed0841041e03389ad04c626a405889430af6266c2b9857907922c3c5c8888303aa07b431585b104be339a058c9ad00ce15cc05840ed90f21b2a007c6b101da003c07fc7fb12ed03b64d68b9100ce15cc13189a901da0dc42bd857913360f2415d80031212057c07f845b06d61afc2f4858281ff26b40338263135203b42bd899b057624240af85790c4a041c0c883170ef626fc15582a9018e070c53f80ff087103b603389430ae62d5448489ad02be02c62338de880cf26b43fd8977047e03b4233845b130a0dac0588111135e03ec0338421030e33ea033c5f900cd044607d8e410556361c06d89ad04c611f44d4892b111a0aa40e18111056e1d8c4f785c31b32022c0fb85b913360f240b888b2822326b45c88263125622340f181a907ce0fd437183d30e8218d4126803c81631fec4bb89ad01da116c4c280fb047e098c4d4846712860f7c495888d06c604dc2b18d150ed22034424875d1002079c0f481e1016226bc67682ab1b0e036c373880b107a204c040849d0cb635ea058c9ad08ce250c131824901620444391829397061082058c9ad057602c448440ff8f0e3aea076c23f0f4e06444d6826313522e44495888d0d1203b43178b630b3203ec1b181370ac603fc451899b060e34543ae81e7101508fe3fd8977001e1ac44d6846504c626a45c8888d0d122d8c15d8599052611f4102887d040607fc484899b130a187456580fb039e071c38b88ed1c52108411f86cb10f2039c23f400f935a38c44d68b9108ca1a242cc89ad1722119434489af04921afc13189a91336168c23e8629188e18042f6800e90530ba421047fb80861e9e71889ac8e1705e4099870b11d21c123c0c18f11d2044a3bec269040d1de62aa81fb0fd11c8e17786c28e2f0d8c28385750b9a2714349887b107e0ce44f58a0b03c21fea389c65b15e20aaa05cc0b90a011c0634988ca8c872464210443f88c6178c4394259833e1082099c2590e2504be38b827f0c9501b615182d305aa086c099812f010621fc141806d04950eb621f84ab075a3b32212c5b90849173e2f9857c8ad3104439145578a82086c2b445378d3620ea210c421115911b6151855688430aec44a800902f622c2133c7010225075e0eb826687af140c28084cb08d909de28f8a60806b0fc401a427588ae1e8a131c4210c720aec012817b04c622c406b853703221614076426388420aec13188d70a6e18e4012817b04ee26bc0c8815f125622342e787790ef627944df8d8705520aac0e180c701b609d44a188e3130a0f5c07d88710dbd173e29b86390576280401242638a6e18e415d8025084205ec13b89af1256223470c89bf1b0e26fc4f782630849167e06f84a711c210aa29bc4210c72167c15d802502f6057c5c882f089c7176c19e80df0396138c5a7865d1d9e150a271c7c7143a150a212c8291cb6190a1ebc77b0efa1e044df89ef09c61fbc6c38d9d11b237941eb81f70f49102619e8408884318e415d80090049102607087a6801f005c0074067883a019c48940d18812034421240d5868a03521bfcc690a7629cc29b85cf0842142c45c40dd868a0374539400f802a003400742dd8d420dfa050c2dd01410a5614a80a0805b00b4050422d91920282033c22d00cd0266116809892333cbc0504111845a0442083c22d020d004e00980a085070a0c05047838f0602822dbc5b70141152e2a580a08c3f187c050459d8b3a02821bfc37f014116a62d480a08b97172c05043b98772028201dc03b0141027e04f80a083a30744050447f88fe028248bce5d01410d5e1ab80a082e305c405044e589ca028248acd5d0141189631280a092273bd4050490f9d6a02822c7c58f014108fe11f80a0843f087c05045bd8b7a0282481cbeb0141209e116882683bf077c0504901982a028243fc87f0141))) (q (q (ReplayFast.packedGroup 6 0x1afc19a80c70b7e229a03ac0110b920064232807b11fe141c012857506a6184c131868900ea3b5c4798da711f635e46b9880f0966287427d80a305de0ffa00cc0110b9212d423e82f1096a006447f835300221724012813911a233a407f88fb0f2e116c1ad88f31b4e08cc1ef836106f60cd40be413982720972173c467077d04e600885c9003223fc1a9802505de1d5407f88d1027215c447940ff946a0d4c00885c901fe310c22d88fa82730f7c11982ef0eb627743ae87ef1662219417282e70396174409c8d4b0c7614d419c834110310efe20880ab11c50d6e2088569078e02ac0b98a7f09c10d4e12480110b9221f447d801911fe1d5c3b189bf0d860bbe5c182ee861f009462380110b92141c012857511de219418780bd117623441ad86890b463b5c4798da711f604dc3ae82a8861f00442e4841317e90bbe50382ee814f00442e48467014e1a2203ec4b901f601f438f80ce814f00442e480250cca2e4433d84330972031c07d8e3500fa1c7a008c025061e23fc05388f3067a08cc06f838f10ca1e6c47d88ef0022117c1a985cd120e22fc408862f11a20bbc2838ae501a62a2c3aa875d0b7227e4224885a86a7029c479830f11fe1e6c47d8025067a08cc06f838f0022117c33d83530ff220044fc8b4f0806196c462862f1dae1cb43554353861e23fc06f80a711e608cc19e879b11f600941c7801108be1bf43174011814e23cc18788ff004a0044483835310210e3e2e881cb11160ab21a9c89905dd029e1a985a315821d6202bc05707f201ac0534377907e212c50e802286a711a42d18e8911f610147268b3f066a103c1b78e53071d0c3e2308c5b077e0094187861301be0f442cc868d17a22bd425385bf0baa15442a481710a0a19a4337837706a60d34610812b055628c42444377866a0fa406f83bf0b3200944798377118a23ea1bbc36314f63644677430f87d20efc2cc8b9106ee231418788f2889701cc12543e980320fa21e8c44b004a2e440ed81c301be0f44230c019120d112e0ed81c3004a006448385d5089623cc2cc8019120e0efc3448b19083e272c47d88451aea117a225c1db004a006448385d503862c644e588451aea0dda1dfc019120e13f435383bf03862c644e588451aea103a1dfc3c90d4e1d4c25a859904c621a433e83bf0d920da423085590a32162c0f787d30b621064610863509ae112a364c33501be23ec7268a7a8d4f166425a80190d9207cc35385968d93166425a8019120e13f41e488690cfa0cd41df86c9184216c41ee86a78d4e0daa364c90701be0aac3ae89cb13f221147378b3f14f62bd420188fb0d06117c05f46ab972212ac3ea46a995ea241a353c3e911890a2614488408843189c34d42f581ae1c2a09dc13b05e904d609d81348297052c210415182a210820a9c1530841053e0a7842085df0bbc210419d833a10820cac195084101ae035842080df01bc21040e781ce10820cdc19b08410b9e173842085bf0b7c21042ed85da1082072c0e5084101ce0398420825b04b42104125824a10820a3c147084104ae0958420825304a4210430b8d920c2a270c6c909c10e9e36483a68c6b1b2431a400f8daa003a350c6d9001d1a6e36b800e8d0f1b6c00744d589aa003a29ec53d001d136e26d800e8c5b18b400743038606003a182c305001d0c06180800e85ff0bfc00744d789ae003a26ec4dd001d14fe29f800e85fb0bf400746278c4e003a310c621001d0f6e1ed800e89cf139c00746838d52003a33fc6a7001d19e633f800e8caf1aac00744c188b2289a023c0470981022662b80888c9f0cac377425f8936097a29bc69b0a6d0d1e19283468847101c211435b86b62e42315cc050b9118a635789ec80270a8400943c582020f1204fc291013d0b2e1318c64853b0a74165460584c63b922fcc2631dc502862f980a08bd7095466745e584c6375a2f1c2bb0b93002447c44f98cca13e4683425784ae305a254c93f04c624f2093c4a9024d16d6442826311010ed61da8a96899b1334007439b9246098c48f42cd94aa22845c3428392e61ee424c8684804728d43b6802284bf03640c3814484b70e6c12d4079859a097a034c079050601a40ec824a85c70b8c21045838e8600f2004c17b0012003a2b5c59108c60d3c1fb85931e062c04197825b0cde2c522b0c693190d134669886b48957134400743b5938a0ed4255409981ae037c04c84208aa71fdc327415582aa108229bc5c90e71138e159886f1e250f462ea8e6a85d31084174814e873b11742658434836f06dc70e80bb0e050c1e509857c833f199433786990ebd05961ce82aa817f132c05f848882af086c3b083b882930b0c16282150236055a07ac0db03ed016e0e58687055100b6131841d005a1ee4723402d84c624fc3b689e5067a11cc13180dd1356221449184e30086037c482859f0842067c01682e911be1a4c1558cdd058a0acc16180d30eb6045408f81af02a21cbc373805b0b72013437b40dd84c60c1c00780dd0d460f440a4899712e6154c46f8ae50eaa1d743b68a3513f203d449f8b4f08061ca207ac307001e0524131897301ba05942a988df15ca1d744fc87550d321ee41e8899708e60fdc07a85e30a0e07ac2028481130103d61b88b17110a140c280845d096626042028a7b15ce03d464d8ab30a6e1f622a9c0dd02ca) (ReplayFast.packedGroup 6 0xb960cd8082854f195c18282a68433195c1818218854f0b8c09282d4854b139c1ed809b00960872145c4d500fd098625586a0847b1bfc4cb857b127d08ce26b846e84630f2427388690c0e14f433f822f87ba05cc1b5421d87b61a6a10cc21b05a5081620c87530661080e151812905a9074e22b82591baa05520dfc0f10ad10676094814e831b10147268c2282e712ac33c800e82d712ac33c84ec822300341978017002a0ccc20040bd89ce1a6a04dc30105fe020a017c04b031a139c017404b89ce19a4341867f005f0cbc1ee402b805e00ac755402f8056139c12483db06321a6a015c04b085e00ac01785e514c100be015809b05da012c217802f053e02f432a80830222074c1fa411181ba098c0f7856f01f100be351802f02e605ac0ce87f5022100be01784130223105c088402f809606fc01741d3870a0e1c58341bf89b2169a0cec173111d00ae025851f00560fbc3268103084d00ae015804b01ba00bc0c4c45906b500be087809b05da0bac06e8263132e26040e588c68057026c176804b01ba098c015836901f100ae025813901361af42fa85410a3e043c170842f01ba098c015802f08d6062425f8dce805f18c418e802f06e90626041846b097e105c26c8a2482fb0a2c291411998be0e32088c09b02220bb2015c38b00560e42088c26301f2037204dcd47013503e64b98b991301026e088809b0096399c07c80148223012c73380f9002d026e025809b1cce003407cc3ef0bea04e204dc2630fad012e087809b01ba098c31c8923110a265c49f82cb05c20bac17688df0396012c2b980f902221a8c35f85bf140e11cc34c87550eb61db451a874f15c60b141fd820d0422082c08a8119022e08dc40d87f509661b4c67083cb093e1c52088c2630e320b2c17088df05361a6417581cb05da221449180dd0bca2fa409c865107520eec3058437018e0abc3aa875b0eda28d457182c507f6083436982110416046408d87a10a1e206c179404b821e098c4cb804b127d03e633584130bca1afa025c2cb05c2237c17581cb05da098c442892301ba281c34c87550eba1d6c3b689dd15c60b14106847f0416046408b811b103614ec2ee8231054e03e402581888137044404d817c832f0e9409688270e120b640cd822918ea053a04dc39904c6043c06e899712e60a6c0cb813901fe09840708b4d0202026c3e382eb049628743a4419784c625cc19e87b90bee072c2df8543055905f631c84a882231c640884139892e2cf2088c6390952098c4b98263021e265c1318be911fa03742fa80ff02032d5c3e38a1d022103fe17686c681f31c3c3ed848b19bd02f6217823c81630044482407b8822115c33c84ab09821a7a03ac34b0351011e0358150807712cc07885a68037040419b85528033039c43c4011802200ec3174011803623fc00c803b002217242cc8e390d1100962df85d503b6152200cc0c7003623fc00c8907004a166415589cb108a011c5c880b115e9011e01d801b1b8e23fa01bc1e90fc5006e01d801b0b4637a40128019120e17343468037107e28d4618403780321aa200dc36d002217246d488fb01f62de401280110b9223cc2ba852106da36a447d856303d2078c07d85070032241c01d88ef10ca006c03a8c4703a62e6c6f48203006e011c1ae83bb122a13ec281821909aa067404140478076006448380110b9210e421880c708060d5c08488d0806f0d8c2e685070aea0f7c68a807b19da20143cc86f10c1a0ce43d5401b80221724073801b06da23cc0128019120e17342838575007621946d48c4711f607640378363173603ec2b18de903ce07a41028037066a09143cc87f907b20f8c58b89eb03c2011a053c2e3043a004c09682d880eb00ec00885c90fa621e40728432807700442e4845b11f603ec01280110b92119423388f307be0064483845b11f6219401d80bd00ea23fc2e6861d0eae1d9c3b487af16621fbc32580eb04fe05fc76440758022172422d846706d601d428984b507920f9c0f183dd0c1602f4012846511e60f7c053864111d6208205ec075096a00442e4845b08ce0dac479823311fe165c0f180bd0eca0ada05ec0750022172422d846706d61844479823311fe0f242b98b0f0fa621e40538019120e21144e288d115ea195c236403b856a01d4053847d096a009400885c908ca119c47983df08b60dac3b1876713de1ebc129823311fe0f2401d83dd0c1609cc323403b80ea00442e4845b08ce0dac308847d07922c3c3e980a7096a006448387830076271431488d0814f006448380250b9a13f447f407b81f205fc25d822e80eb00442e4846508b623ec012846711e615e4477886501f60a9200cc0110b9200941a9801900ea01ec233845b0bc101ee1a9802500ea006400885c900f623fc18781cb01fe05f409c88fb032e104405380bd05ca23420cbc66b0d4a02f4468417d81fe006400885c906a601d40128ed70b4623cc6d38196814f03fc00c80110b9201ec1a988ff004a04e447d8411017a2344053836d1b4d02f6309803f10b221543b587ad0e560ad2053c13911f6006403a80a70022172420880ff00f623fc00c8075061e072c45d88e31a0602f407286bb025a1f4c51081bf05b104e61a9861b00e903fe1a980750c3619ea03ac01900221724012846500f623fc2ba850700ea19943308b850866)) (q (ReplayFast.packedGroup 6 0x100c01d421791fa1bfa0f2c7bb013507862ba8507055a1d743ad8b6b13f227742d68c6718d2314c3d241b586360efa0b7c9ab04c6269a080c19505c9009e32b832e80430f6c0ca819b053e0a92000c001004e0c1415380a3057626ac2508cb28003009c18281cb054e028c15d82a9124626ac3ae875b1396176c4fc874f13ba211414e841d0c3a1ad44e28e5b1b960c4c32c88df0f5614e4068874d0dfe15ec1a38001004208dc11a8273042d009e15382bb054e0924013833b11bd009e0da83050396035c157875b13ba1d743f7875513ca028c4918885020225cc4638e251302061c01382a700561bfc2e8824909ce0afc0b783870d4212cc26b86bf1b9e0ea425784590476295449f823d009a03cc1ef853509de123c41a416f860a1bfc2e88027054e026c15a808501e205bc2b4823c82030e043ae87ef13f21cd4598875513ca072c46380d7030e126c080825f17123c6c799817918ce017c046870503ca1b8a0dac2a705da3aaa0b7c1cb0552276c4e687550ee227941e582b2823b143440481e081a30a6c17e865705be0c0c19086671072066c169816f05e2088c47a405b8936036406888b4804f0c140e582a70146009c08e805b00ce38444018a1d1179016e0e5850713560aa42ed805b0942061c06b875d0eb6272c39a89f913ba21140a2829d0a721ae40318065083a0e3208ec11d057624fc02d89aa823b072c1b881b5023a1bfa0dac1cb0a0e18e4131829b0b6a26ac2ed82a90eaa1d743ad89cb13f227744228539066a0a7420e8395018e032c06d81b511be0c0c3328436836b1a4c35c849d036a2e9a1cac263138a237c17e82df06060c8433c817707290c0e32b82fd05be0d4c19086a102d20b9214ec7b917de25ca013c2a701460c1414e83eb0606072c283863909520e6c2bb8027140e08ec3aa804f07db27940e043eb860a0a9c17682cb06050a7614e8303988e1bfa17fc7b905590a760e5826306060b2c1768293118e1d544c089e50cf20bfc14e89d709810c0e31c85b50736098c12481cb0a0e1ee44b982ad0eaa1d745b589e513f226042d68c670cf20bfc14e800f0d42182c17e809b05660ad446f808503d203dc29b87da85ff092417f8420811b1c1c3ee805109920234277427984f228fa16cc70510bd0a7626b84dd0bca0a7404142298cae04a433a82d505b20c0c2dd822886ff19e44c040e3867a1f1c401842310b616e45a980e306fd0a3e2ec85c7137e396415585271b260a3a1f4c06f0fad0f4607d8dba851704b45f440bd8a7e02f205cc15501720542051c2a7014609241e8831904c20bb415d823e80ff01fc26a86a084cb099414582e887a33aac05143c7930235244b9438b808e31b40aa435b84920bac361418d930206344b940a381460ce607e82a684c319e4130426f851a0e2a07ec2bb1355028e15382bb04de08fc18282a701fa0aec051826f0672237c44289230cf21a84341867f17d20f1c49f835b0ec213fc22b840912e50f1e22e83ed09f50d6e15380fd0576028c137833911be1a4c5c189cb108a1a1c29f862706da14740b58a7712e50ce632b86a10cf208fa137c305054e03f415d80a30d0e182c491825907a2260413288df0d2635244b984ff0a02118c1ea893f04de20a42ed81cb140e016c3aa875b13960bbc4f28b1713ba211437f823d19ba0f1c63486b91b6e0d6a137c30507720c8473485db140e09bc37f823d0efd099632b82df06721a84333826487a30a9c12c80a3060a03f415d8679070a1a8449f86830cfe2fa427f84570a0225cc3dc83f115ca0cf428e823d1115028e18282a701fa0aec17e809b014606844c043cb85860b1410585eb022e1d0a0d0c0fb05fa237c349809b03420c643ab8763197621dc3b780c7077f0b1408a814e8147237c15d86931246028c06b8b79170601ec3aa89cb12e627943b68845094e0acc1618a77085239840d782550b8e0522051c085070a24fc1df845701450efe3498885124625cc3dc833d15ca2cd468880d30eaa1d744e580f70ec61db44fc884505660b0c1db842904aa205a07ec305054e0aec25583bf01f90f1e18281cb0bb603ec153893f00b61104177865d047a14d21dfc81f13010ba612c82df064103f625582a701fa0aec4c084d500fe32ec1c5413d8cd20faa07ec2a701fa0c1440f84ab05d103f6153809b03420bf446f84ab09660c1417482bb124622143ab80fb0ec61da43da80fd0882102c4df813d0552173444842e98576260209ec693137e1dbc4f782ab058a1ae40638115027a0ba21c6c6910d1e0d1a1c5c25910520c821c3c4e70cfe14f434d407b81e203ec03d8980816f115c05b413f81f604fc5d140b7895601ec05b84fe870b12ac12c845d09fd0b8e33f8be8854f0024058421985c60a9c10c808286f730243e8435d87b6172a1adc47511110d5e32b80a686a7195c1818420854b39d415242ef8536125c177433984b20bf416f8e68858f0b1c27986e482ff05fc25e8a5c860b0c1400488fe854316cc2d88586814f0a8405343378c02112a11cc12d008e0544340823905a10cce0cd87088663117425585aa836b079c0da432f85fa1a6a18ec4db09060a14023809b06410c3e1fd825e860b0aec4cb42658cae1a1c16986a104ca139a0b7c6570d0e1a6c33c816e85e701cc0aa42f18e12049404142ef87b6195473a83fd0549) (ReplayFast.packedGroup 6 0x71c0718f31020e0c4434a84e9183220f2083c69910b221443b5877519c6337424986e5107a084c16440e3860a071c06f85ad00021a64799817f019a10ac2dc852f107a1e043078695105e1cda06ac519005600f4175828d00021a940a181d903e61f5c083820281a725cc4d5888512460004182813d0dfe15d430980d5067a0f7c41180df0556034c50e80e281ab00044d5813d0dfe05ec05880d512e5057e041814b84360b4206ac0010c260c142ba8885124600f414680df03c2070c0e781c70286061c24d814b188a10ac63387f101aa203c4f5843d0ed6208417a414b8aea141c3de87c70f861f044f5843d0f5e1fac4db823a82870bac19b894b0d8504f601e800102f623f40584119857624fa083c4790f1215bc1e9826b0c6903261598c810b0500f6093803c80bf0a1c0f782250a3609b201ec0c9027a26ac08c893f00be18e411e800102f602c418285d1007a072c05c80d705520dec3ae875b1662277429d8535066a197444d898101f62e8c1b9844281730bb412c80ff0d8609744a58b45017100f608c893f00be18e411e888512460c1402f83df0002324c0e585d1055227344ed87550eba1d6c3f5882510a6279459889dd09be094c083853b0a6a20541a0850b007a1b8a09ec973023224fc02f8305039607f44018a1d05fd049e0938000823300040938119027a017c1828c4701ae32ec43b81bf1301045e18285070002184c34c876d13d628d40f582c516ea1b4c203811706ca121c26240d9830e126c06c871f0f7a1f9c089842b1bee0b6a08cc05f060a04f40e5897301c20abc3ad89dd1c2211e43aa89e5023235244c0845d09c6157415a411992e604640a1413d819200040bd80b1027a052c07e82ed0f39052e000817b01620aec0a540b9878602e20a5c00102f602c44d580ff05da017c31c830503960bfc3aa875b13ca2774708847911561a740a2c58705421e241348634827b00040bd80b1057604f420e800100be0c14623861b014726040518b80827b000409e8145024f05ec093414381be0c140e5800100be1744156838f0eaa1d743ad832513ca28d459889f913ba1ebc58f8142828b25cc3dc88851246017c00083050396174417f87550eba1d6c4f28a35166227e44ee87af0287319c29a878102661f3c32c8814827b00040bd8119024f0aec0584119860a017c2ba85730002072c1b885d1124622144b987b905fe186c3aa875d0eb6272c4c089e5146a2cc44fc87ef13ba1ebc1b485ad02be14e419a8345024e04f40a1864707aa13ac08c4127824e051431e86d0828b319c32384f50c2e183c0c7858c8287182c5e6856e827b12f4139827b0c7e143c16c8837041e16ba093c63f0da1048612c8874817b0da401dca3513ca0c4415a819f007502ae375883d0e620484612403d9d2603cc01e80eb0e85017e00080bd00ce05bc000817b03ea017c14082e111be1a6418289a50056141c06e80ab0b6a0e6c06b8293030e21dc3aa875d0eda07ac39a8ae307f60b1410881450236127c05987a480bf05bc0338305134a0374055800102f607d4015849b01c2072c1cd82ad0eaa1d744f2873504be3ccc02f81c0819f178c4b940ab815605bc064c001017b2a6418240ab800205ec0fa86ff05da0b2a051c9731302389422c80aa80d3120c0a740518d060b8a010c6790d06135c3504001846a008400082a701460c1406b84a10572035c0c384a100ce0e6c2da89a505561d543ae89cb16621cd442280cf0286260408a867900a2237c32b82fd1182240c14a835305aa1a840b482a309ae020c3eb860500d1014606b818714fa12840a1869301921a1408d81270b7e171c1ae87b70dd6141c38380290e3610245c48f33010e0142057c14705a1009e07387d6804300041538829060a08d435880210c72173405780bd11be0d5c09e819503360c7c04182190436199c15182d1004e051c316822d0482180c0ec8396827b00041ab8657054e20a414682bb027a0b5410c82d3025204b403582210fae2fa42528068827b0a9c000828d06ae20a415187d700de076412082cf02a102f61828235014617344e2884b143a0aa40e38d87076621243f788470f5e20fc2b0876d13ca1a4c1538001015e2c7c0a58177032a066c041824d0dc60c3466e870f07ca02f40498257058d02f62b9857509ce14fc0f7813d0179052e18282350b9a0a9c00080af10520ee2057c82905fa026c18d88df00d6271416b884b022a28745b8814a804300041538829060a08d418680a300ce1bfc461816711be098c14183b902ee06540cd80830c4e1a1c25980210612123424e80ae8043125c01040af942e1a4c2da839b0a0e0a24254828f1596271426881cf038e20fc38980af0dd22c5c1e8871a851f16fc14786530fd231aa144c69306e21c9c2df8acb138a13440e781c7108a1c4c057883d174e1ff466f42839186059c46f86931052026c18d806b008e055408a80c7058a2fcc15542639186059c46f8829061a15cc13183b902ee06540cd8021010615dc31384a905121c9c34385bf0c0a0a0c20984d7130216140638437071229fa131c5731052026c18d806b052e0dd4254857709ce0d741ed860500960c7400742498c4e19420b3c2fd10520c0c1dc866703360862082c0f1020a059a11dc10d01e61efc373878107ca11ec42d4235867200041ad82a68447)))) (q (q (q (ReplayFast.packedGroup 6 0x1ac4186804911b6028c08c83df000a1d543cb87e70ff220841d98253007221643b580668073000401683df0c82183c3258253009200f46428f0b007209fc25888e90762381a002c02d07be000434c803d060a27943b68a3519ba0acc15a8c81062200fc785869503c603cc259860b02221fd408a82c9035e0014064881b01b6016a051c2bb014502d605e8980815f000401683050aea15ec08c82bb19d206244c04075802600f441486c680e720a43864067856606c4249405f807a085a01cc02d007a13dc129864b031e09fc01c886c808f01ac1254023838e16e4374881c802703f40168001060a00f4023801300be019c37f85b50046230c41480a7004e02bc0ca819b0156020c3408605043604b4168405f800239541824013807a011c0168001060a017c03386ff0b6a004c011c8df119e011424688cd0046361c41f84248027230c414859d004e01d4009405f808e0aec18285cd007a00b4000888500be237c02289c5091a20fc466802280bf00f431c88290b3a009c05a8195033602ac18d80830f22017c10d8be905a201cc09481d70d8102d601e80af9052004a055c829032a066c14286810106086c057824680f3012401e862a80eb06540cd80830d02155a024c41d008f00ec016c02d0092033a016c00102f602c415d802c802705540a7807300de04a40968be900261f5a016c001009205ec058807504b200f4414826f005a237c34082fb00d6011c03c838a805b00040bd80b100ea096401e80df016a0c141558d490eaa1d6c4e5898113ca1db44ee884505662b8c6e481e304121bfc0558605005a0fdc1ce40ab800205ec058803d10520a3418281a30486091c49f802d038607fc0398c39015502d6000817b01620aec01e800102f602c403a8829016a26aa03ac00119e20364000817b01620aec00080751355036646f830501de129c07082ab0d0a1d542e385d90eda158406c40ef800205ec05880ef01f903660008699007a138c571825501b103be06e86ff007a00040bd80b105d62b943ad89dd0d320c143aa8c870eda279436385bf09c62b8c6a48b1f01de09540d78cd709261d040e7834514d214e4284821481df0c1437e811681c70c140e380010d2a20f2049c03d00020c142838613136e024a06cc1af029103564f2884f0d39004e356801280930004024806182f602c2024c06108c6012401e8001060a0aec491888501b21734071825901aa237c1bb89c481ab0a3446080a7004e0352071c30500022e0c4fd8dc881b3034c4d540d582aa10e40a7806f02520cb2030c00102f600f403080b101fa034e17582bb0169018603080b0819b029c013814f02aa04a41f4402781ca009a053c0a711ee1abc356807317d1018601e804900020c146e4883f109627ac50e80610576230449f82ab1706031c12c815505e6074c0a7806b130204b40928681010635e402f8be880c3279458f8a350eda000401e88df11a60592024c067000206a437f803d01a6019c03083f70242118c2d081a30dc2035c302843f10ea132c0bb898106de03ec1c88049021501862da839b007a000434684a900c2125c06a80cd130232ec13782590eae1d8c4df876f01b2237c2d48681008e0a5c14540d98556031c0da40cd892e033206ac49701aa2604066c457019a09d2055c57f17d10186000803d05221a34182841d0a0e15dc1b680d9130202ac0308b8301ae1d543ae875b13ca1db4505873513ba38b407188df116e39a40ab817705a216f408a814081c70ad415980e3058902ae18285770a0e0004346803d1052230405580d711be1d543ad810913ca1db44ee8b7905660b1471680e381e6079c08d8f4081b30c142bb850700021a3407d83630ac6197c0f3875713821d9c3aa87f90f5a0ecc2af861902c5035601e8cbb10510186208845700c1034e37f806701ba26aa066c3f10f2902ae5c1882880c309640e986f309fe140c27c8d6e8077049c000803b0d1a0c144b9849900c21734359883f109228d43f7867712e6173435988490fde33ac24c88450f82033442387af0ffa20fc4f2888512461ee42d68c6701a604cc1af406192e62214491803b060a1ee4055833d00c102ae01d897309320c147998001007a221449180450d1a114c3dc8a631cde171c2ec87bd0f8e28740b082ff038e149c64a80aa80c312641828f3300021a3406a85310a521acc6e6883f109621143b187210fd2214403081610f8206942dc818f04fa1bea06ac0010d1a0c144308a2b0b8e14943b1885104fa12641828f3300021a341a180d5038e14c4359883f1416018445740d589321a341d58a2b0fd22144641837881a7034c5318e6f0a5a2aba069c52f0a56218201dc00102f602c415d803a80b7013c0c7805a807700040bd80b1007a0a3418289731356034c01586ff007615ec07780df0286070c5a9405b82261c941c1403b927e11e4000817b016200ac37f8973110a248c18280df0c3626041b4803b0936036479980d5038e041c2d680e30c1e016a083c1870f8e1f0421e87eb0c76044c65280f31e91038e0008a350936037c41686cc81ab126c0c380df055a28ac3ae87210fd227e431d84f10446311201dc00102f602c401586ff0c36260423c803b01aa237a01dc973110a000418289230c3626041b484bf01be1a6401d85890e3e1d543de88210a0a0bfc2d68c671066) (ReplayFast.packedGroup 6 0xf6c10a831701b100060bf893f042e269400080c707be107415587550eba272c4f287ef108a15546ce8d990b86009c1c9808b034e0d5c09088df005202cc15a4001842e26940bf893f09ce06c40dd8113051a00040fe809d02b20144209882901b219d430f81bd00b2025c12040d990f21a0c53f83a108de04ac26b848880c30c5c1ed80d48017002c03040d5837606c4052810d0b62037c303409d821a058c0a1400b801626aa034c41305be04b4034886a8017002c04e81c301ca269406a86090246036444d823e8247125c0be8761036202bc53081390a3e0ff40a18083099e13fc22b823e81cb1a3446540d583860aa44e58845092e1d5451a81b1083a1b7457a85bf015e03543d884751751035605e89cb108a1d5451a868d0362367446686cf11be12e40b389810df206dc35b409d80161a3404e8b83139621145c780d51bf2269206acb83139621143ae8b310eaa27940b785bf0d7206c424b81d30536066406a898108ae1f3206ac0fb024604fa04ec00b02fe24fc442868d0362107404e89a50baa232c57a81c5039220fc42588490376044c0528a1d0fde04346c380df0c0e16942d88005062e282c19680e501aa237c09482a305be0942072c3df0c3611dc7a0409d8362125c08680bd03a6104c0bf829b029e07b41038059013a025c072815185be04b40a8414f8362125c08680bd03a6104c196800d01cb237c24b868d0362089441f876d146a03143308728801b0b7c413400b9356076c0058b831396211457a85bf03fd002e0bf800d029e002c0dd828d02c603920a7c17f036206ec08980250fad03960dd83170c3e113c31a402581ca07cc0dd816302860a340d88113105204ac0a781950336016404181ef040d0006012800084631cec0004205840a0002116c6430001006e00d8000844b0c1c000422384b60002110cb150001087e2b5800084370f0400042199796000210bc5cf00010016002864e806b00d40004191832200020edc1db000108562fc800084271894000420f879a0002101c54b00010286050800083ff1e0c00041fd921e00020fac8dd000107ce2db800083d7227400041e19dbe00020efc89f0001062e0c5800083bb1cfc00041d9888e0002001c0030001075e2f880008333066400041d58b2200020e9c5fd000107461e28000839f001436f41cd839a00020e5c42d0001071e3a98000837f15b400041bb892200020dac5e700010296052800083630f2400041af8b0200020d2c5670001067e2ad80008303165c000417f8aca00020bcc3cf000105c6311800082df15f40004169830200020b3c2c10001027e04f800082cb0d44000416382e200020adc4e50001055e5d9800082ab2f24000414998a200020a1cebb0001050614c8000827b087c00041339c0a0002097cdd90001049e0ef8000824b2af4000410f821e0002090c0050a21046637a8000822f21740004113961e0002088c5e9000104362a6800082170754000410983ba0002083c593000103f6002834881df17fc00040e38bf6000206fc355000103662a28000817b0d6400040af8a8e0002051c5490001024e2a7800080f3154400040758a2e0002039c5150001019e2f9800080931654000403d8bde000201dc34d000100e61a78000805b166c00040238d0613342098484802f00041e4854d06aa08c2009c2fd04c900362c78000800b1484000c001007a0184002801305d6008c6a382dd002e003401c4013800a248c009839a800b00b401d81270009008e0008061007a18044784005860a012401e800100c2019c17582810aea184c0168885000a061c06b8075130201e446f8073127e008c38f87550fce208431d8de5055a36f44da8d8301e6071c2e0883c80f3001406b8001007f213401f4075800200b403e800480e70dc40168005030e0c1401e800100c20bac14085750c2622140bd843b00e61d543ad89eb146a1ebc5ba84b706ca1e3c42d8093097a03dc0ad871080e7116420886a5000a0c1401e800100c20bac14085750a0e0ecc45d8b810862340c2df80e9066a06ec2998e51116d019e0008005005a016e02d89aa8093049c000802d00c2001402488df030e035c67482ab13021d543ae818913ca1db451a8b3102320acc1278ae31bca06bc1664049824e0004016804900bf186c4c04049800a035c01681870002018401e88c100be26ac140802b110a0c1421d8189023208f41ef80230e3e1d543f38821021a044c0bc8de5055a26d46de80f3009e071c67f883d0b821902011c02d0002018401e88c105020f7c00280d7030e22140bd89e50046290413387f30fda013c0b087af025e16fc45d4023946a2794016800501ae0c1401e849f091e22ec2df80230e4226fc1d982ad01c603cc15a402393ca00b41ef800501ae061c000830502f6012401e810d022605e46f280f3009e20d4097882b143a008c156405f80020014016805b971e212c50e8b82800b0004030803d000a248c1cd8013105223c46a381d112020b743008039802a0c8a009c30500020124486832b064a0ca419389271e4e1a342e687f90e7a14cc12287cb0aea242c4dc82e7122100160098079007a01cc02f80af00ea16fc01c80050576221201cc001005a0c1461f87a910b20f9450e876b07660702002c03d002601e4039800100be00b467480af00ea17b430085bf060a)) (q (ReplayFast.packedGroup 6 0x740218904803b26ac0008973001a009401789a5003a129c5c1859f0e8a272c19a865b108a1ae42df85d50405007600e804b00020094006897304b235244c084ab0376140403f8051077a015a03fc025001a05cc130853d01360fcc5f44057800206c40ab83bb015d0076012800d036211e400e8331070a07ec3b1401d88f20dc400087b912e6009427381b11302063420280fb1c9a128c59f88d506c20d9c1f3878d03c61e14613822b003a03f2025c025001a139c00089730d06133435082fd11be1a4c0ae8ae513021d5420b876d058a04542444025801a00940d480dd134a00a4069800112e6248c4428ae50eaa1d6c3b6804b127e0d2c46f869909c60fec1e58183009e0f8c13d8094809711e4006802501ba000c000897303621afc0a281b2808303c40444025804a26ac025868d135600044b980410baa316c35a4041841e07fa012c9ab009606ec34681a900ae009446f800112e606c45728d490eaa01044c04025874a0e6431c81bb000226ac0d880250c0e055a012c00112e623040128453012d015e4d5868d035200044b9807f00ae237c5728d49016a1d5203fc04b000225cc4d585d51d01015e00089731182114c04b81fe809706a402581bb001a269414d803517d2085413b404b800225cc02584bf0365012e0d4807f11be00344d280570096066449f800112e6248c442800d07ae2b946a48b3507aa1d543ae898101e227943b6879f0996105c22a8ae3041a0d841058493067e01341be407f9356269402b804b000225cc3578ae50eba27e403f8667097e260418a805e80ff26ac02b800d134a06640dd800112e606c431481e1021a0cd4113859f02a1015e4d2829b001a06ec000897307ee19cc10a840d090212cc68c89808093000c07186be801f139c00181bb001e067c3b0804900ae0c64361405789ce000c3508387099a373a024c00305c20bf403f8320805f06c41ed849700920fdc0b281d1005d00c60338030809706ec00081b1024d012602481b107b6075c025404989ce06c41ed822e808312fc0624033851a09bc02b809a80570b7c04b400d8152043c4d2800112e6084c019800d04f22412006c041015200044b980330936084c070802b025e003446f800112e6038424d88851e2603e45cb8cc10eaa008432d87630eda026c159808507950106054800112e600cc24d80e1005604bc00684e7036218a40f08171066a08042154033815200a415e402b8376029402081ae801b003446f800112e606c46748ae513021d5425f81bb0189003604e893f0166000405481a9005626944b9864905c2000c00086c5025e0034024812d03c21aec0b88033044e054a04ec0b3000225cc0d8837108f2027446f8699016e260425f83690b1102de34c84051886216442888570eea1cf43da8ae3041a3bbc10883670f26048204ec0a9013a26040008df112e502760d881c7097e1464102809d0fad02ce10980a99356000450b8972807700ec03c400f89ce14fc007409d85460772012c00103b60a340128202812f04b411c806183360654340815e80bf0b7c024c197025a22a2018c119004b089c125402388a2030431b400f83de06d2000c00105760042002c0bd01ce04c2000c923000206c400284e71356000c15e80290376044c0128ca30046077409784cd0d76003a014c00305da1b0a011c00509ce00044d58023057a06c40dd8113004a0774651812f1a8e0bb401480e914fe11bc18c80208053030c05d87f5046629fa012c1b10376044c2098879025e0692011c03903b205fc0978413162606dc0ee400f8d421fd40b6800e80170a8c11440058016000c109888502f606a401280230d7e1b0c05c893f025e0b8404c800511be260407d87570b0a2ef43b18183009a1dbc0c24025801605ec10980030362009449f8099037600a40e181e105621d5430d898111b61be406282a311bd00a60bd8099035200ac4d283df110a000c0d881bb02e202940898335025e017c20981b1097e1be435d88df0d3203142c487550f2e0d84158837d003a0714027802915c61ca410588590ed6124a014c7710ede1d944288cdd019100960c4805e804707640ea8463037e006e088814c800b104c22b80be8003248c35880050002002c0e182a900f61d5405b89e5056e078c273810b0212060443c81f506d5005e02486fe802300240084005857a0014000800b02fe06ec1778016800b000400582bd000a139c0d881bb0226027434184130046133435d86a109120c04007c0c3026900160bf84e7036202dc1b581bb022607cc01283e703da0cb2000c2bd0016139c0d88001038600140638031036e0ab44e5884503b6042c0138879035a06ec33a89a504460142002c1c309ce06c40ed82a91396211400288c7035a26044d2849704460f6c00d805109ae003a002c1db0386139c0d880050376044c0f0810b082a036400d89a50e02232c46f868b1e51006e0d8822307b6085400d400585521d544f28b810d39000600581b102fe24fc00081bb014a04342df80df00a200a40028061004d00a627380d70942056434289a511be0bf410e400582fe24fc44284e7036210740dd8113014a043406f80510052269406a860707be0c5c1ee85a5074621e41b580a9022e10ec15188df0e021a4c1cf81c5039221144248005138e1d443f784770e3900a60d881bb0226) (ReplayFast.packedGroup 6 0x279418682e90d0222dc59a82b3010a379407b80368017000437f8011002e003c49f8923110a002c4c0836301f600ec46f8863056a21dc05687630ed2036c3b787b5041a110c222840b09861b9201dc29b05d21a0443b83fd018e086c03482148073248c20e80cd11be170c1da403393fa37e200ec84d0039008e000868d17061d544e589e5146a21146378081004500c6000830d013607941598085006e3792009c005002500be255826101ae19ac627402d80ce005c04f80a103b60ff404d803b09aa1a8433480a2804b000405e821900b21df41d34023892a170c2e9863280430004309868d0baa00b457a83d5107e10d451a8c708037060c662401980020db422b84110442340c076813d029a132c2768661017d002e22b84111a0613fc07684cb00ea042c0e94005801e24fc186800501a600a404c8187000f000449182ab170e1d54027804d07d9001600d89ab001e24fc1ef87790002006c4d5800f127e15e44918885000e00840058137130219e400288df073e27ec00c400b9356248c44288490eba36642e182ab1b0e03d4045400580020b7c32b89ab142e25cc007893f0af2248c44281371c4a077c00580050fad0086000800f127e006c2bc8923110a001c1b681db051a20a401088df004a04dc1bf8022804b26ac3498923110a1da43b988490eba33746cc85c31b3a0aac6c382a90f563a3439981ab17d9008e4d5869300461d544e5876d108a27142df824304120b0a011c0011356285c44289230af204dc71289810fde1a4c1558d870552036c08281cf03ce06ac15b87630ede0b0a010c829000e0bf432b8021012e083a010c82912060a340ed824b00da01bc118832d0125006e0178001134a003c49f80071356248c1b6801b0942035c0c38b830b0a29545c387550eba2604078804d13ca1fbc33c81e5002e0a6c01082150ca2086c31083d517d213bc1dd84b30266115200dc9ab000e2694008800f0536034400d88de803f08540a1807880371a4c00b89a5127e285c06780250032272c42286b50b7e19440e681310c42050c06c80750216028a00cc0010d26248c44282a9055607240e28e8d0fca09c441f884b1092279421e87ef19ba07041f0818f01d603ec47340119052005c00c801a800f000400f800f127e0044018841d01a6192417684710f8a2604001836d0d8a16fc0978d83082e208400388df00be199c0114031803e00be08789a4804f02ac41483b9051a076c0238680803f3d2c008401b801e1bfc14d80268023006c0078011110a248c49f801f01a600042bc83df0c26061c06b82ab14aa2e1c3aa875d0eb603dc0278a350fde1ebc25b89b515b618542e2401f821e1bfa008c0010036000c007830d05da0044491893f12e615e41ef822d01fe001404c85bf025e2b6c410882b13ca28d450e801d0562237c0e486bb025a007a00dc01b12e5009e0ed86ff002e00c200dc01b00b60004309800f135624fc34683df0af200b44148026805b175451d40278002003c49f857907be1a3449188850c26009c46f8045003a28ec016849d10b21dac3ba87ff0569009e14680cd03b604040178147122d006e02d80170dfe00644d5868d004a009c46f82df0035009e4918885005a233401382aa805b3c2c55b8d9c804f032c06d868d119a01c40fb883f10961cbc3b68161197d00960638027055601d408589cb1cfa028a00dc00f000a04c435b80df00362fa410c8e6303c204040ce401b82d204b419980688033000414d800f1052019c0ad81db049602f4121806b03720164103400f8576000400c800f03d60b8446f802901a6006c4b980dd134a248c44280d7055632ec3aa875b139626044f2876d146a0bdc3a7850d004a0acc66e86130d3207a40f386d307f60b1408d84c50fbe1f743f086e70f6e19b40e485d711c9009600c800308ba12ac13087b30135006e00c804900060754231801b0d7d003e00c8029005a25cc24d818d0032003c014802d01a60dc421d89730936061c06b82ab198229543ae87e9172e2e2407b873513f20092016c01900520504019401185961bfa007c00f002225cc3dc802d0002126c6608b9710a2196c618402d8052006200fc8b705a9004637f800f003200f4083812501a607e41768885124625cc46f82930eaa1d743b68735061d003e01c8019005a004437f81410002260403e800e8023000c01e8a81015e040c0084019857626ac00f8019007f25cc2538b9512e5007e00f801908c607d40bc866f082a071c074401f8576006400f8033875e260200fc01f13550096203825f0856018c032808d0f0a03f200fc0010032050406b892312e6061c155859f19822e243ae8763003e1cd412f80870381006615d8018803b30fc0004019804a26ac00c801d134a1754007897315ca272c4228af5070a0f1a00ec259043e0fdc0d182150a02132c1e3401980321ee40008043134a0964019801d0c2600fc46f40198072118c0c88439003210c2021c067034500ee14f8249010500967a58024805f0b7c030401d85be00b414681db003a029c0b18be90d5e04b401782f9029500be000802d03e21914103886700aa1f5a012c00f12e500760ed802d01de00ea008c6630cd219c403984ac801f062c0138039039610dc20a81e08003000400882bb0001003634b8192800300340008025001e0af2000c00112e6))) (q (q (ReplayFast.packedGroup 4 0x7c4e284730bbd003600089e5162e23ac66e8443088a079c20584c71d1a1f92005c005134a00b4003c00f127e00141868007135603740698029013207ac4d282e111be000434c85790c26248c44282ab197621dc3aa875d139603dc079876d146a1e7c28682c5041a1b4c08d84c50c661f7c1ec80770dcd001e000800f127e248c002800702ee09645c180d70eaa1d744f28b311bca006c0e04007801e24fc4918005000e003400587b9003a00cc46f80270056083a006c0010c262e0c01189630ea9002e000800f127e15e4309800b130203ec70f8893107e37e414688290071002e007845700420a344148018800f0004358800f127e248c0038b8301ae1d543ae89e5166232ec4c0800b12e6167c00d833f0381002e00086ff0536001400b8035001e0db40058457001a04ec15a8e6901e2225c226817509960c2c10a8cc317d100360028457001a1a041fe8502801b001414d8035001e104422b88a50a06052427f8d0301d20ff405f84d300a61d1c00a400b8dfe0a6c00b800f03b6019c0ad809f14c20ff401240078dfe0a6c346800f127e248c4428005061a004400589730f722b943aa875d0eb627943b689f90e9e0edc01b88df056a001c66e82c5041a03cc08f800d0dca1ccc02e808f0392177c11b403780022b943ae8b310eaa) (ReplayFast.packedGroup 3 0x1d744c089e5166212ac33c8cdd00620984343866b0cfe106c22a824d008100360008005005226ac003801311be003c49f800b0af2248c442836d083a05ac03d898106c600542ea811d10ee00041b1869301b6003438f8797107e1ae41d687d10ed602440e04015805226ac0d0826e801700144d280dd1356002c01f801180020014003800f06da05ac11f400b800a2694003800f127e248c4428259001625cc1e38ae509561d543ae89e516623374018826100a20fc4280400b8002001c00988df000a002c007893f06da05ac03d898106c621dc00b807b134a03744d58923110a00343aa883f0552070c0e281551d1a)) (q (ReplayFast.packedGroup 2 0x25cc00589ab0006034c78987550eba107c4f2898104c207940e486ec80170004007893f002225cc006800b000a001c491888506da167c2538aa90e8a0cfc0c68f1b0ec6201c390840703ca19e43e48373005d0046008800d8002002c31c8005000e003c49f8923110a0db4186800d12e61ee4572841f0eaa) (ReplayFast.packedGroup 0 0x2405882bb00020014003800f127e248c00680d70022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2455604 : (runProg 6 (evenMask 217) (s2455604,get4 s2455604 0) p2455604).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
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
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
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
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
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
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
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
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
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
  intro h12 h26 h27 h30 h31 h44 h58 h59 h60 h64 h84 h92 h110 h122 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u76 := (R u12 Z546 12)
  have u20 := (R u84 Z970 84)
  have u90 := (R u26 Z1288 26)
  have u91 := (R u27 Z1341 27)
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have good : Claims4 f s2455604 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3782,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u92 (R u84 Z1013 84) 92),Z2060,Z2799⟩,⟨⟨(R u71 Z332 71),Z3931,(R u71 Z332 71),(R u71 Z332 71)⟩,(R Z1205 u20 20),Z2299,(R u121 Z3039 121)⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z4074,(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,Z1589,(R (R Z2485 u110 110) u128 128),Z3339⟩,⟨⟨Z768,(R Z4144 u60 60),Z768,Z768⟩,(R Z1843 u44 44),Z2676,Z3618⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3826,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1058,Z2135,Z2834⟩,⟨⟨(R u71 Z368 71),Z3971,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u121 Z1279 121),Z2345,(R u121 Z3136 121)⟩,⟨⟨(R Z623 u5 5),Z4096,(R Z623 u5 5),(R Z623 u5 5)⟩,(R Z1656 u128 128),Z2541,Z3433⟩,⟨⟨Z804,Z4160,Z804,Z804⟩,(R u101 Z1898 101),(R u84 Z2692 84),Z3661⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3874,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1123,(R (R Z2193 u44 44) u59 59),(R Z2880 u64 64)⟩,⟨⟨(R u65 Z427 65),Z4009,(R u65 Z427 65),(R u65 Z427 65)⟩,(R (R (R Z1468 u25 25) u30 30) u31 31),Z2395,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨(R Z673 u30 30),Z4112,(R Z673 u30 30),(R Z673 u30 30)⟩,Z1728,Z2579,Z3500⟩,⟨Z859,(R u101 Z1938 101),Z2754,Z3710⟩⟩,⟨⟨⟨Z263,Z3907,Z263,Z263⟩,(R u71 Z1167 71),Z2257,(R u121 Z2935 121)⟩,⟨⟨(R u26 Z459 26),Z4058,(R u26 Z459 26),(R u26 Z459 26)⟩,Z1530,Z2432,Z3318⟩,⟨⟨(R Z728 u31 31),Z4128,(R Z728 u31 31),(R Z728 u31 31)⟩,Z1765,(R Z2616 u59 59),Z3572⟩,⟨(R Z915 u90 90),Z2029,Z2776,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3787,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1023,(R u57 Z2074 57),Z2804⟩,⟨⟨(R u7 Z339 7),Z3935,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u84 Z1215 84),(R Z2325 u110 110),(R (R Z3099 u122 122) u128 128)⟩,⟨⟨(R u12 Z551 12),Z4078,(R u12 Z551 12),(R u12 Z551 12)⟩,(R Z1604 u91 91),(R u57 Z2493 57),Z3359⟩,⟨⟨Z773,Z4148,Z773,Z773⟩,Z1855,(R u84 Z2680 84),Z3633⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3830,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1072 u69 69),(R Z2142 u58 58),Z2843⟩,⟨⟨Z387,Z3975,Z387,Z387⟩,(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),Z2349,(R u121 Z3143 121)⟩,⟨⟨Z631,Z4100,Z631,Z631⟩,(R u37 (R u1 Z1677 1) 37),Z2551,Z3439⟩,⟨⟨(R u1 Z814 1),Z4164,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1905,(R u37 Z2710 37),Z3668⟩⟩,⟨⟨⟨Z141,Z3878,Z141,Z141⟩,Z1127,Z2201,(R Z2884 u64 64)⟩,⟨⟨(R u12 Z441 12),Z4013,(R u12 Z441 12),(R u12 Z441 12)⟩,(R (R Z1473 u25 25) u31 31),Z2408,Z3211⟩,⟨⟨Z690,Z4116,Z690,Z690⟩,Z1735,(R Z2589 u122 122),Z3519⟩,⟨(R u26 Z881 26),(R u37 (R u7 Z1973 7) 37),Z2760,Z3716⟩⟩,⟨⟨⟨Z285,Z3913,Z285,Z285⟩,(R u71 Z1174 71),Z2266,(R u121 Z2939 121)⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4062 u60 60),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,Z1540,Z2439,Z3323⟩,⟨⟨(R u71 Z740 71),Z4132,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1799,Z2642,Z3578⟩,⟨(R u27 Z935 27),Z2034,Z2784,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3801,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1032,(R u121 Z2093 121),Z2810⟩,⟨⟨(R u7 Z343 7),Z3961,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u84 Z1221 84),Z2335,(R u57 Z3111 57)⟩,⟨⟨(R (R (R u12 Z571 12) u28 28) u44 44),Z4087,(R (R (R u12 Z571 12) u28 28) u44 44),(R (R (R u12 Z571 12) u28 28) u44 44)⟩,(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),Z2511,Z3385⟩,⟨⟨(R u12 Z777 12),Z4152,(R u12 Z777 12),(R u12 Z777 12)⟩,Z1869,Z2684,Z3647⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3837,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1080,(R (R Z2164 u110 110) u122 122),Z2853⟩,⟨⟨(R u1 Z398 1),Z3979,(R u1 Z398 1),(R u1 Z398 1)⟩,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z2354,Z3158⟩,⟨⟨Z638,Z4104,Z638,Z638⟩,(R u101 (R u65 Z1703 65) 101),Z2560,Z3446⟩,⟨(R u1 Z827 1),(R u37 Z1910 37),(R u101 Z2729 101),Z3689⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3882,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u7 Z1135 7),Z2220,(R Z2907 u128 128)⟩,⟨⟨Z447,Z4050,Z447,Z447⟩,Z1494,Z2414,(R (R (R Z3236 u31 31) u59 59) u64 64)⟩,⟨⟨(R Z702 u110 110),Z4120,(R Z702 u110 110),(R Z702 u110 110)⟩,Z1753,(R Z2593 u122 122),Z3540⟩,⟨(R Z887 u20 20),(R u101 (R u71 Z1999 71) 101),Z2766,Z3724⟩⟩,⟨⟨⟨Z292,Z3921,Z292,Z292⟩,Z1184,(R Z2275 u76 76),(R u121 Z2943 121)⟩,⟨⟨Z493,Z4066,Z493,Z493⟩,(R Z1547 u90 90),(R (R Z2458 u44 44) u64 64),Z3328⟩,⟨⟨(R u71 Z748 71),Z4136,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1818,Z2646,Z3593⟩,⟨(R Z969 u91 91),Z2051,Z2791,Z3763⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3820,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1050,(R u121 Z2106 121),Z2817⟩,⟨⟨(R u71 Z362 71),Z3967,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u84 Z1225 84),Z2341,(R u57 Z3118 57)⟩,⟨⟨Z605,Z4091,Z605,Z605⟩,(R u92 Z1633 92),(R u121 Z2525 121),Z3395⟩,⟨⟨Z794,Z4156,Z794,Z794⟩,(R u101 Z1891 101),(R u84 Z2688 84),Z3653⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3861,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1112,(R (R Z2169 u110 110) u122 122),Z2859⟩,⟨⟨(R u65 Z418 65),Z4005,(R u65 Z418 65),(R u65 Z418 65)⟩,(R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59),Z2388,(R (R Z3183 u30 30) u58 58)⟩,⟨⟨(R Z651 u69 69),Z4108,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1724,(R Z2566 u58 58),Z3467⟩,⟨(R u65 Z849 65),Z1931,(R u101 Z2742 101),Z3703⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3886,(R Z189 u76 76),(R Z189 u76 76)⟩,(R u7 Z1148 7),Z2251,(R u57 Z2923 57)⟩,⟨⟨(R u12 Z453 12),Z4054,(R u12 Z453 12),(R u12 Z453 12)⟩,Z1498,Z2421,(R Z3260 u128 128)⟩,⟨⟨(R u7 Z714 7),Z4124,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1758,Z2607,Z3566⟩,⟨(R u84 Z902 84),Z2023,Z2770,Z3745⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3925,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1197,(R u37 Z2285 37),(R u121 Z3027 121)⟩,⟨⟨(R u12 Z500 12),Z4070,(R u12 Z500 12),(R u12 Z500 12)⟩,Z1581,Z2466,Z3335⟩,⟨⟨(R u12 Z759 12),Z4140,(R u12 Z759 12),(R u12 Z759 12)⟩,Z1831,Z2653,Z3614⟩,⟨(R u92 (R u84 Z1005 84) 92),Z2055,Z2795,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3783,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u92 (R u84 Z1014 84) 92),Z2064,Z2800⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3932,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u84 Z1209 84),(R u101 Z2317 101),(R u92 Z3087 92)⟩,⟨⟨(R (R Z544 u76 76) u91 91),Z4075,(R (R Z544 u76 76) u91 91),(R (R Z544 u76 76) u91 91)⟩,Z1594,(R (R Z2487 u110 110) u128 128),Z3341⟩,⟨⟨(R u12 Z769 12),Z4145,(R u12 Z769 12),(R u12 Z769 12)⟩,(R Z1844 u44 44),(R u84 Z2677 84),Z3619⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3827,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1060,(R (R Z2138 u44 44) u58 58),Z2837⟩,⟨⟨(R u71 Z369 71),Z3972,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u121 Z1280 121),Z2346,(R u121 Z3137 121)⟩,⟨⟨(R Z625 u5 5),(R Z4097 u60 60),(R Z625 u5 5),(R Z625 u5 5)⟩,Z1659,Z2544,Z3434⟩,⟨⟨(R Z805 u76 76),Z4161,(R Z805 u76 76),(R Z805 u76 76)⟩,(R u101 Z1899 101),(R u84 Z2693 84),Z3663⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3875,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1124,(R (R Z2194 u44 44) u59 59),(R Z2881 u64 64)⟩,⟨⟨(R u65 Z430 65),Z4010,(R u65 Z430 65),(R u65 Z430 65)⟩,(R (R (R Z1469 u25 25) u30 30) u31 31),Z2401,(R (R (R Z3207 u110 110) u122 122) u128 128)⟩,⟨⟨(R Z675 u30 30),Z4113,(R Z675 u30 30),(R Z675 u30 30)⟩,Z1729,Z2583,Z3501⟩,⟨Z864,(R u101 Z1941 101),Z2755,Z3712⟩⟩,⟨⟨⟨Z264,Z3908,Z264,Z264⟩,(R u71 Z1169 71),Z2260,(R u121 Z2936 121)⟩,⟨⟨(R u26 Z460 26),Z4059,(R u26 Z460 26),(R u26 Z460 26)⟩,Z1534,Z2434,Z3319⟩,⟨⟨(R u71 Z733 71),Z4129,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1773,(R Z2618 u59 59),Z3574⟩,⟨Z917,Z2030,Z2780,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3789,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1025,(R u57 Z2076 57),Z2806⟩,⟨⟨(R u7 Z340 7),Z3936,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1217,Z2330,Z3105⟩,⟨⟨(R (R u12 Z568 12) u44 44),Z4079,(R (R u12 Z568 12) u44 44),(R (R u12 Z568 12) u44 44)⟩,(R Z1605 u91 91),(R u57 Z2497 57),Z3373⟩,⟨⟨Z774,Z4149,Z774,Z774⟩,Z1865,Z2681,Z3635⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3832,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1075 u69 69),(R (R Z2143 u44 44) u58 58),Z2845⟩,⟨⟨(R u1 Z389 1),Z3976,(R u1 Z389 1),(R u1 Z389 1)⟩,(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),Z2351,(R u121 Z3144 121)⟩,⟨⟨Z632,Z4101,Z632,Z632⟩,(R u37 (R u1 Z1678 1) 37),Z2553,Z3441⟩,⟨⟨(R u1 Z817 1),(R Z4165 u60 60),(R u1 Z817 1),(R u1 Z817 1)⟩,(R u37 Z1906 37),(R u37 Z2716 37),Z3670⟩⟩,⟨⟨⟨Z154,Z3879,Z154,Z154⟩,Z1128,Z2217,(R Z2885 u64 64)⟩,⟨⟨(R u26 (R u12 Z443 12) 26),(R Z4014 u60 60),(R u26 (R u12 Z443 12) 26),(R u26 (R u12 Z443 12) 26)⟩,Z1476,Z2409,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z699,Z4117,Z699,Z699⟩,Z1749,Z2590,Z3524⟩,⟨(R u26 Z882 26),(R u37 (R u7 Z1974 7) 37),Z2762,Z3718⟩⟩,⟨⟨⟨Z287,Z3914,Z287,Z287⟩,(R u71 Z1175 71),(R Z2272 u76 76),(R u121 Z2940 121)⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z4063,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,Z1541,Z2444,Z3324⟩,⟨⟨(R u71 Z742 71),Z4133,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1813,Z2643,Z3579⟩,⟨(R Z940 u20 20),Z2035,Z2786,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3805,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1038,(R u121 Z2096 121),Z2811⟩,⟨⟨(R u7 Z344 7),Z3964,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1222,Z2336,(R u57 Z3112 57)⟩,⟨⟨(R (R (R u12 Z572 12) u28 28) u44 44),Z4088,(R (R (R u12 Z572 12) u28 28) u44 44),(R (R (R u12 Z572 12) u28 28) u44 44)⟩,(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R u121 Z2516 121),Z3386⟩,⟨⟨Z782,Z4153,Z782,Z782⟩,(R u37 (R Z1888 u5 5) 37),Z2685,Z3649⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3840,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1092,(R (R Z2166 u110 110) u122 122),Z2855⟩,⟨⟨(R u1 Z402 1),Z4001,(R u1 Z402 1),(R u1 Z402 1)⟩,(R (R (R (R u27 (R Z1363 u25 25) 27) u28 28) u31 31) u59 59),Z2382,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z644,Z4105,Z644,Z644⟩,(R u101 (R u65 Z1704 65) 101),(R Z2562 u58 58),Z3449⟩,⟨(R u1 Z830 1),(R u37 Z1911 37),(R u101 Z2732 101),Z3696⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3883,(R u84 Z179 84),(R u84 Z179 84)⟩,(R u7 Z1139 7),Z2221,(R Z2909 u128 128)⟩,⟨⟨(R u26 Z450 26),Z4051,(R u26 Z450 26),(R u26 Z450 26)⟩,Z1495,Z2415,(R (R Z3237 u31 31) u59 59)⟩,⟨⟨(R Z703 u110 110),Z4121,(R Z703 u110 110),(R Z703 u110 110)⟩,Z1754,Z2594,Z3545⟩,⟨(R u84 Z891 84),(R u101 (R u71 Z2000 71) 101),Z2767,Z3733⟩⟩,⟨⟨⟨Z293,Z3922,Z293,Z293⟩,Z1186,Z2276,(R u121 Z2944 121)⟩,⟨⟨(R u27 (R u12 Z496 12) 27),Z4067,(R u27 (R u12 Z496 12) 27),(R u27 (R u12 Z496 12) 27)⟩,(R Z1548 u90 90),(R Z2459 u64 64),Z3331⟩,⟨⟨(R u71 Z749 71),(R Z4137 u60 60),(R u71 Z749 71),(R u71 Z749 71)⟩,Z1822,Z2647,Z3595⟩,⟨(R u92 (R u84 Z998 84) 92),Z2052,Z2792,Z3764⟩⟩⟩,⟨⟨⟨⟨Z35,Z3823,Z35,Z35⟩,Z1051,(R u121 Z2109 121),Z2821⟩,⟨⟨(R u71 Z364 71),Z3968,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u84 Z1226 84),Z2342,(R u57 Z3123 57)⟩,⟨⟨Z609,Z4092,Z609,Z609⟩,(R u92 Z1638 92),(R u121 Z2529 121),Z3397⟩,⟨⟨Z798,Z4157,Z798,Z798⟩,(R u101 Z1892 101),(R u84 Z2689 84),Z3654⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3866,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1113,Z2170,Z2863⟩,⟨⟨(R u65 Z421 65),Z4006,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u92 (R u84 Z1438 84) 92),Z2389,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨Z652,Z4109,Z652,Z652⟩,Z1725,(R Z2567 u58 58),Z3469⟩,⟨(R u65 Z851 65),(R u101 Z1932 101),(R u101 Z2745 101),Z3706⟩⟩,⟨⟨⟨Z247,Z3897,Z247,Z247⟩,(R Z1151 u31 31),Z2252,(R u57 Z2924 57)⟩,⟨⟨(R u26 (R u12 Z454 12) 26),Z4055,(R u26 (R u12 Z454 12) 26),(R u26 (R u12 Z454 12) 26)⟩,Z1499,Z2424,(R Z3261 u128 128)⟩,⟨⟨(R u7 Z716 7),Z4125,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1760,Z2610,Z3568⟩,⟨(R u84 Z903 84),Z2025,Z2771,Z3746⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3926,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1198,(R u37 Z2287 37),(R u121 Z3028 121)⟩,⟨⟨(R u27 (R u12 Z503 12) 27),Z4071,(R u27 (R u12 Z503 12) 27),(R u27 (R u12 Z503 12) 27)⟩,Z1582,(R (R Z2482 u110 110) u128 128),Z3336⟩,⟨⟨Z761,Z4141,Z761,Z761⟩,(R Z1839 u44 44),Z2659,Z3615⟩,⟨(R u92 (R u84 Z1007 84) 92),Z2056,Z2796,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3784,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u92 (R u84 Z1016 84) 92),(R u57 Z2067 57),Z2802⟩,⟨⟨Z334,(R Z3933 u60 60),Z334,Z334⟩,Z1210,(R u101 Z2320 101),(R u92 Z3088 92)⟩,⟨⟨(R u12 Z547 12),(R Z4076 u60 60),(R u12 Z547 12),(R u12 Z547 12)⟩,Z1595,Z2488,Z3351⟩,⟨⟨(R u12 Z770 12),Z4146,(R u12 Z770 12),(R u12 Z770 12)⟩,Z1845,Z2678,Z3620⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3828,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1064,(R (R Z2140 u44 44) u58 58),Z2839⟩,⟨⟨(R u71 Z370 71),Z3973,(R u71 Z370 71),(R u71 Z370 71)⟩,(R (R Z1282 u90 90) u91 91),Z2347,(R u121 Z3138 121)⟩,⟨⟨Z628,(R Z4098 u60 60),Z628,Z628⟩,(R u37 (R u1 Z1666 1) 37),Z2547,Z3436⟩,⟨⟨(R Z809 u76 76),(R Z4162 u60 60),(R Z809 u76 76),(R Z809 u76 76)⟩,(R u101 Z1901 101),Z2700,Z3665⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3876,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1125,(R (R Z2195 u44 44) u59 59),Z2882⟩,⟨⟨Z436,Z4011,Z436,Z436⟩,(R (R (R Z1470 u25 25) u30 30) u31 31),Z2404,(R (R Z3209 u110 110) u122 122)⟩,⟨⟨(R Z678 u30 30),Z4114,(R Z678 u30 30),(R Z678 u30 30)⟩,Z1732,Z2586,Z3503⟩,⟨(R u26 Z869 26),(R u37 (R u7 Z1962 7) 37),Z2757,Z3713⟩⟩,⟨⟨⟨Z267,Z3909,Z267,Z267⟩,(R u71 Z1171 71),Z2261,(R u121 Z2937 121)⟩,⟨⟨Z473,Z4060,Z473,Z473⟩,Z1535,Z2435,Z3321⟩,⟨⟨(R u71 Z736 71),Z4130,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1787,Z2626,Z3575⟩,⟨(R u27 Z928 27),Z2031,Z2781,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3791,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1028,(R u57 Z2080 57),Z2807⟩,⟨⟨(R u7 Z341 7),Z3937,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u84 Z1219 84),Z2332,(R u57 Z3106 57)⟩,⟨⟨(R (R (R u12 Z569 12) u28 28) u44 44),Z4085,(R (R (R u12 Z569 12) u28 28) u44 44),(R (R (R u12 Z569 12) u28 28) u44 44)⟩,Z1606,(R u57 Z2499 57),Z3382⟩,⟨⟨(R u12 Z775 12),(R Z4150 u60 60),(R u12 Z775 12),(R u12 Z775 12)⟩,Z1867,(R u84 Z2682 84),Z3644⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3833,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1076,Z2145,Z2847⟩,⟨⟨(R u1 Z392 1),(R Z3977 u60 60),(R u1 Z392 1),(R u1 Z392 1)⟩,(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),Z2352,(R u121 Z3149 121)⟩,⟨⟨Z635,Z4102,Z635,Z635⟩,(R u101 (R u65 Z1692 65) 101),Z2554,Z3443⟩,⟨⟨(R u1 Z821 1),(R Z4166 u60 60),(R u1 Z821 1),(R u1 Z821 1)⟩,(R u37 Z1907 37),(R u37 Z2719 37),Z3674⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3880,(R u12 Z156 12),(R u12 Z156 12)⟩,Z1129,Z2218,Z2888⟩,⟨⟨(R u12 Z444 12),Z4015,(R u12 Z444 12),(R u12 Z444 12)⟩,Z1487,Z2411,(R (R (R Z3233 u31 31) u59 59) u64 64)⟩,⟨⟨(R Z700 u110 110),Z4118,(R Z700 u110 110),(R Z700 u110 110)⟩,Z1750,(R Z2591 u122 122),Z3525⟩,⟨Z883,(R u101 (R u71 Z1988 71) 101),Z2764,Z3719⟩⟩,⟨⟨⟨Z289,Z3915,Z289,Z289⟩,Z1177,(R Z2273 u76 76),(R u121 Z2941 121)⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4064,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,Z1542,(R (R Z2456 u44 44) u64 64),Z3325⟩,⟨⟨(R u71 Z745 71),Z4134,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1814,Z2644,Z3589⟩,⟨(R u84 Z947 84),Z2048,Z2788,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3806,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1046 u5 5),(R u121 Z2100 121),Z2813⟩,⟨⟨Z360,Z3965,Z360,Z360⟩,Z1223,Z2339,(R u57 Z3116 57)⟩,⟨⟨Z599,Z4089,Z599,Z599⟩,(R (R (R Z1631 u28 28) u31 31) u64 64),(R u121 Z2519 121),Z3388⟩,⟨⟨Z787,Z4154,Z787,Z787⟩,(R u101 Z1889 101),(R u84 Z2686 84),Z3651⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3841,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1101 u30 30),(R Z2167 u122 122),Z2856⟩,⟨⟨(R Z410 u25 25),Z4002,(R Z410 u25 25),(R Z410 u25 25)⟩,(R (R (R (R u27 (R Z1364 u25 25) 27) u28 28) u31 31) u59 59),Z2383,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨(R Z646 u69 69),Z4106,(R Z646 u69 69),(R Z646 u69 69)⟩,Z1712,(R Z2563 u58 58),Z3456⟩,⟨(R Z833 u25 25),(R u37 Z1913 37),(R u101 Z2734 101),Z3699⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3884,(R u84 Z183 84),(R u84 Z183 84)⟩,(R u7 Z1141 7),Z2222,(R Z2910 u128 128)⟩,⟨⟨(R u12 Z451 12),Z4052,(R u12 Z451 12),(R u12 Z451 12)⟩,Z1496,Z2418,(R Z3258 u128 128)⟩,⟨⟨(R Z704 u110 110),Z4122,(R Z704 u110 110),(R Z704 u110 110)⟩,Z1755,Z2601,Z3563⟩,⟨(R u84 Z894 84),Z2011,Z2768,Z3742⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3923,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1191,(R u37 Z2278 37),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u12 Z497 12),Z4068,(R u12 Z497 12),(R u12 Z497 12)⟩,(R Z1551 u90 90),(R (R Z2460 u44 44) u64 64),Z3333⟩,⟨⟨(R u71 Z751 71),Z4138,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1825,Z2648,Z3596⟩,⟨(R u92 (R u84 Z1001 84) 92),Z2053,Z2793,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3824,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1054,Z2117,Z2829⟩,⟨⟨(R u71 Z365 71),Z3969,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u84 Z1227 84),Z2343,(R u57 Z3124 57)⟩,⟨⟨Z618,Z4093,Z618,Z618⟩,(R u92 Z1644 92),(R u121 Z2532 121),Z3401⟩,⟨⟨Z799,Z4158,Z799,Z799⟩,(R u101 Z1895 101),Z2690,Z3656⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3868,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1120,Z2183,Z2865⟩,⟨⟨(R u65 Z422 65),Z4007,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u92 (R (R (R Z1443 u76 76) u90 90) u91 91) 92),Z2392,Z3193⟩,⟨⟨Z659,Z4110,Z659,Z659⟩,Z1726,Z2573,Z3477⟩,⟨(R u65 Z854 65),(R u101 Z1934 101),Z2748,Z3707⟩⟩,⟨⟨⟨Z259,Z3898,Z259,Z259⟩,(R u71 Z1163 71),Z2254,(R u57 Z2926 57)⟩,⟨⟨(R u12 Z455 12),Z4056,(R u12 Z455 12),(R u12 Z455 12)⟩,Z1528,Z2427,(R Z3262 u128 128)⟩,⟨⟨(R u7 Z720 7),(R Z4126 u60 60),(R u7 Z720 7),(R u7 Z720 7)⟩,Z1761,Z2613,Z3569⟩,⟨(R u84 Z906 84),Z2026,Z2772,Z3752⟩⟩,⟨⟨⟨(R u71 Z327 71),Z3927,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1202,(R u37 Z2291 37),(R u121 Z3036 121)⟩,⟨⟨(R u27 Z509 27),Z4072,(R u27 Z509 27),(R u27 Z509 27)⟩,Z1583,(R Z2483 u110 110),Z3337⟩,⟨⟨(R u12 Z764 12),Z4142,(R u12 Z764 12),(R u12 Z764 12)⟩,(R Z1840 u44 44),Z2674,Z3616⟩,⟨(R u92 (R u84 Z1010 84) 92),Z2057,Z2797,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3786,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u84 Z1019 84),(R u57 Z2070 57),Z2803⟩,⟨⟨(R u7 Z335 7),(R Z3934 u60 60),(R u7 Z335 7),(R u7 Z335 7)⟩,(R u84 Z1213 84),(R u101 Z2322 101),(R u92 Z3098 92)⟩,⟨⟨(R u12 Z548 12),Z4077,(R u12 Z548 12),(R u12 Z548 12)⟩,(R Z1600 u91 91),(R u57 Z2490 57),Z3352⟩,⟨⟨(R u12 Z771 12),Z4147,(R u12 Z771 12),(R u12 Z771 12)⟩,Z1849,Z2679,Z3632⟩⟩,⟨⟨⟨Z61,Z3829,Z61,Z61⟩,Z1067,(R (R Z2141 u44 44) u58 58),Z2841⟩,⟨⟨Z386,Z3974,Z386,Z386⟩,(R (R (R u26 (R Z1309 u25 25) 26) u28 28) u30 30),Z2348,(R u121 Z3142 121)⟩,⟨⟨Z629,Z4099,Z629,Z629⟩,(R u37 (R u1 Z1672 1) 37),Z2548,Z3437⟩,⟨⟨Z811,Z4163,Z811,Z811⟩,(R u101 (R Z1904 u69 69) 101),(R u37 Z2703 37),Z3666⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3877,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1126,Z2198,(R Z2883 u64 64)⟩,⟨⟨Z440,Z4012,Z440,Z440⟩,(R (R Z1472 u25 25) u30 30),Z2406,(R (R (R Z3210 u110 110) u122 122) u128 128)⟩,⟨⟨Z680,Z4115,Z680,Z680⟩,Z1734,(R Z2588 u122 122),Z3506⟩,⟨(R u26 Z873 26),(R u37 (R u7 Z1971 7) 37),Z2758,Z3715⟩⟩,⟨⟨⟨(R Z268 u5 5),Z3910,(R Z268 u5 5),(R Z268 u5 5)⟩,(R u71 Z1172 71),Z2263,(R u121 Z2938 121)⟩,⟨⟨Z484,Z4061,Z484,Z484⟩,Z1536,Z2437,Z3322⟩,⟨⟨(R u71 Z739 71),Z4131,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1788,Z2641,Z3577⟩,⟨(R u27 Z932 27),Z2033,Z2783,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3792,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1030,Z2086,Z2808⟩,⟨⟨(R u7 Z342 7),Z3938,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u84 Z1220 84),Z2333,(R u57 Z3110 57)⟩,⟨⟨(R (R (R u12 Z570 12) u28 28) u44 44),Z4086,(R (R (R u12 Z570 12) u28 28) u44 44),(R (R (R u12 Z570 12) u28 28) u44 44)⟩,(R (R (R Z1627 u28 28) u30 30) u31 31),(R u57 Z2503 57),Z3384⟩,⟨⟨(R u12 Z776 12),Z4151,(R u12 Z776 12),(R u12 Z776 12)⟩,Z1868,(R u84 Z2683 84),Z3645⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3835,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1077,Z2158,Z2850⟩,⟨⟨(R u1 Z396 1),Z3978,(R u1 Z396 1),(R u1 Z396 1)⟩,(R (R (R u26 (R Z1313 u25 25) 26) u30 30) u58 58),Z2353,(R u121 Z3150 121)⟩,⟨⟨Z637,Z4103,Z637,Z637⟩,(R u101 (R u65 Z1698 65) 101),Z2557,Z3445⟩,⟨⟨(R u1 Z823 1),Z4167,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u37 Z1908 37),Z2722,Z3675⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3881,(R u12 Z159 12),(R u12 Z159 12)⟩,(R u7 Z1132 7),Z2219,(R Z2906 u128 128)⟩,⟨⟨(R u26 Z446 26),Z4016,(R u26 Z446 26),(R u26 Z446 26)⟩,Z1490,Z2412,(R (R (R Z3234 u31 31) u59 59) u64 64)⟩,⟨⟨(R Z701 u110 110),Z4119,(R Z701 u110 110),(R Z701 u110 110)⟩,Z1752,(R Z2592 u122 122),Z3531⟩,⟨(R u26 Z884 26),(R u101 (R u71 Z1997 71) 101),Z2765,Z3722⟩⟩,⟨⟨⟨Z290,Z3920,Z290,Z290⟩,Z1182,(R Z2274 u76 76),(R u121 Z2942 121)⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z4065,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,Z1546,(R Z2457 u44 44),Z3327⟩,⟨⟨(R u71 Z746 71),Z4135,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1817,Z2645,Z3591⟩,⟨(R u84 Z950 84),Z2049,Z2790,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3816,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1049 u5 5),(R u121 Z2102 121),Z2815⟩,⟨⟨(R u71 Z361 71),Z3966,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1224,Z2340,(R u57 Z3117 57)⟩,⟨⟨Z602,Z4090,Z602,Z602⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u121 Z2523 121),Z3390⟩,⟨⟨Z788,(R Z4155 u60 60),Z788,Z788⟩,(R u101 Z1890 101),Z2687,Z3652⟩⟩,⟨⟨⟨Z87,Z3854,Z87,Z87⟩,(R Z1102 u30 30),(R (R Z2168 u110 110) u122 122),Z2858⟩,⟨⟨(R u65 Z415 65),Z4003,(R u65 Z415 65),(R u65 Z415 65)⟩,(R (R (R u27 (R Z1365 u25 25) 27) u28 28) u59 59),Z2385,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨(R Z647 u69 69),Z4107,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1723,(R Z2565 u58 58),Z3460⟩,⟨(R u65 Z845 65),(R u37 Z1915 37),(R u101 Z2736 101),Z3701⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3885,(R u84 Z186 84),(R u84 Z186 84)⟩,(R u7 Z1145 7),Z2250,(R Z2911 u128 128)⟩,⟨⟨(R u26 (R u12 Z452 12) 26),Z4053,(R u26 (R u12 Z452 12) 26),(R u26 (R u12 Z452 12) 26)⟩,Z1497,Z2420,(R Z3259 u128 128)⟩,⟨⟨(R u7 Z710 7),Z4123,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1756,Z2604,Z3564⟩,⟨Z897,Z2022,Z2769,Z3743⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3924,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1196,(R u37 Z2281 37),(R u121 Z3026 121)⟩,⟨⟨(R u27 (R u12 Z499 12) 27),Z4069,(R u27 (R u12 Z499 12) 27),(R u27 (R u12 Z499 12) 27)⟩,(R Z1552 u90 90),(R (R Z2461 u44 44) u64 64),Z3334⟩,⟨⟨Z758,Z4139,Z758,Z758⟩,Z1828,Z2650,Z3613⟩,⟨(R u92 (R u84 Z1004 84) 92),Z2054,Z2794,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3825,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1056,Z2122,Z2833⟩,⟨⟨(R u71 Z367 71),Z3970,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1228,Z2344,(R u121 Z3132 121)⟩,⟨⟨(R Z621 u5 5),Z4095,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u92 Z1649 92),Z2537,Z3432⟩,⟨⟨Z800,(R Z4159 u60 60),Z800,Z800⟩,(R u101 Z1896 101),(R u84 Z2691 84),Z3658⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3873,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1121,(R (R Z2191 u44 44) u59 59),Z2866⟩,⟨⟨(R u65 Z424 65),Z4008,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1447,Z2394,(R (R (R Z3205 u110 110) u122 122) u128 128)⟩,⟨⟨Z665,(R Z4111 u60 60),Z665,Z665⟩,Z1727,Z2574,Z3488⟩,⟨(R u65 Z856 65),(R u101 Z1937 101),Z2753,Z3708⟩⟩,⟨⟨⟨Z261,Z3901,Z261,Z261⟩,(R u71 Z1165 71),Z2255,(R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59)⟩,⟨⟨(R u26 (R u12 Z456 12) 26),Z4057,(R u26 (R u12 Z456 12) 26),(R u26 (R u12 Z456 12) 26)⟩,Z1529,Z2430,Z3317⟩,⟨⟨(R u7 Z723 7),(R Z4127 u60 60),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1763,(R Z2615 u59 59),Z3570⟩,⟨Z909,Z2028,Z2773,Z3753⟩⟩,⟨⟨⟨(R u71 Z331 71),Z3928,(R u71 Z331 71),(R u71 Z331 71)⟩,(R Z1203 u20 20),(R u37 Z2294 37),(R u121 Z3037 121)⟩,⟨⟨(R u27 Z512 27),Z4073,(R u27 Z512 27),(R u27 Z512 27)⟩,Z1588,(R (R Z2484 u110 110) u128 128),Z3338⟩,⟨⟨(R u12 Z765 12),Z4143,(R u12 Z765 12),(R u12 Z765 12)⟩,(R Z1842 u44 44),Z2675,Z3617⟩,⟨(R u92 (R u84 Z1011 84) 92),Z2059,Z2798,Z3780⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2455604 ok2455604)
