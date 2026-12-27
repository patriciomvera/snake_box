import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s2256083 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 59926672416805) (lf 52232641372183) (lf 3342673)) (node (lf 3025491222364862709779) (lf 3959857203) (lf 123710025195735) (lf 139648446742556)) (node (lf 50031738707987) (lf 139101174472877) (lf 62129856929839) (lf 139651399532616)) (node (lf 29139809902627) (lf 1486246157188972620) (lf 3162371) (lf 29139809902627))) (node (node (lf 40134925950981) (lf 8707709976289488437388) (lf 123709622509769) (lf 3219847)) (node (lf 46732801187861) (lf 101716973625493) (lf 7248314404) (lf 105564659515436)) (node (lf 8117414155484147122316) (lf 532528) (lf 62129789829168) (lf 138552693194836)) (node (lf 95119098552483) (lf 6241755149) (lf 3260687) (lf 95119098552483))) (node (node (lf 112161729937549) (lf 62125695688749) (lf 1810525) (lf 16912539772)) (node (lf 47830836387863) (lf 106115288604825) (lf 1925227) (lf 116560312827956)) (node (lf 18144022470681) (lf 5704818693) (lf 8255266875) (lf 139654889193596)) (node (lf 1384489) (lf 1712209) (lf 3227941) (lf 1384489))) (node (node (lf 1695919) (lf 97318524526761) (lf 123709890928797) (lf 138548666662936)) (node (lf 17593863929864) (lf 855787295844155546) (lf 68727060930605) (lf 139650460008506)) (node (lf 123708011454621) (lf 44535120437257) (lf 17114587327) (lf 123708011454621)) (node (lf 32438747504683) (lf 51132995625029) (lf 3350935) (lf 32438747504683)))) (node (node (node (lf 2483101701) (lf 486415151055323148) (lf 51682885550102) (lf 3244383)) (node (lf 46730922074131) (lf 417827) (lf 15101321437) (lf 105564391079976)) (node (lf 119857371906203) (lf 139100905906333) (lf 69826438324327) (lf 1835087)) (node (lf 3557072931) (lf 1794255) (lf 3227907) (lf 3557072931))) (node (node (lf 9740205152083120300036) (lf 7449485359) (lf 123709622493337) (lf 11543830572)) (node (lf 99516339658901) (lf 103366442524820) (lf 61029808136231) (lf 116559775957036)) (node (lf 2214846487) (lf 12953575609) (lf 8892402629997261095088) (lf 131955757547606)) (node (lf 1368103) (lf 15906611405) (lf 3277077) (lf 1368103))) (node (node (lf 647185) (lf 35737416605737) (lf 68725718556749) (lf 94568200896536)) (node (lf 5838725143) (lf 105565532782744) (lf 1941739) (lf 131953475846196)) (node (lf 35736342732825) (lf 1630279) (lf 68727664902236) (lf 35736342732825)) (node (lf 22542538801160) (lf 12396576851988690042896) (lf 3227943) (lf 22542538801160))) (node (node (lf 3288473609) (lf 132503030849705) (lf 139103053717709) (lf 98966515908636)) (node (lf 119309428007061) (lf 106115557187741) (lf 68726792233005) (lf 116561118134336)) (node (lf 2617548835) (lf 43985364615176) (lf 17114833089) (lf 2617548835)) (node (lf 102816082665643) (lf 50583239802948) (lf 3211591) (lf 102816082665643)))) (node (node (node (lf 4630814725) (lf 130304007577771) (lf 999917878962077846) (lf 3342687)) (node (lf 15944596496389) (lf 1482805) (lf 15101206689) (lf 117659019165736)) (node (lf 51129505521691) (lf 140200686117039) (lf 110621361578709332567638062) (lf 16107823216)) (node (lf 29139809902597) (lf 1679437) (lf 3326211) (lf 29139809902597))) (node (node (lf 110512261243017) (lf 11879702699) (lf 6376104027) (lf 13422878792)) (node (lf 98966516727957) (lf 3355754518) (lf 15638257863) (lf 131952938975276)) (node (lf 10805829787) (lf 7121298999747529801888) (lf 8187953202) (lf 16107962480)) (node (lf 3154452519) (lf 663631) (lf 3326231) (lf 3154452519))) (node (node (lf 1216014783430770704) (lf 62126769446957) (lf 12839352759550854397980) (lf 109961363914776)) (node (lf 117658348609670) (lf 67074169061402) (lf 68727060930667) (lf 109963645616186)) (node (lf 10625612834976808796176) (lf 1468229559387799623) (lf 8389492828) (lf 10625612834976808796176)) (node (lf 128105521160329) (lf 132505178546321) (lf 3244331) (lf 128105521160329))) (node (node (lf 5436219409) (lf 106114751766673) (lf 8265136760400524181660) (lf 10469629980)) (node (lf 7969714099905612644488) (lf 139100906021045) (lf 139104396091565) (lf 131954281152576)) (node (lf 225203073663139875) (lf 8560262142083443769480) (lf 16980517089) (lf 225203073663139875)) (node (lf 102816082649251) (lf 120960776315076) (lf 3195211) (lf 102816082649251)))) (node (node (node (lf 1368199) (lf 6936768500368374268044) (lf 122060220711062) (lf 3309935)) (node (lf 46730922074117) (lf 29140413874196) (lf 1925283) (lf 138549740404776)) (node (lf 121506572181645) (lf 864796144299262110) (lf 62129856946225) (lf 17047347326)) (node (lf 3557138469) (lf 5436448781) (lf 3227913) (lf 3557138469))) (node (node (lf 95118293082253) (lf 16040452263) (lf 4501428942933745877018) (lf 14362402902)) (node (lf 17044108140563) (lf 311318) (lf 128108608430249) (lf 105565196386356)) (node (lf 14966579355) (lf 5704851525) (lf 8389615675) (lf 138553901154406)) (node (lf 6912598055) (lf 1712335) (lf 3326235) (lf 6912598055))) (node (node (lf 1695889) (lf 62125695639569) (lf 123709890977949) (lf 117657945423896)) (node (lf 18143619751945) (lf 105015911211163) (lf 8389533805) (lf 15033909306)) (node (lf 106113677893785) (lf 1035945575865442438) (lf 69827176546398) (lf 106113677893785)) (node (lf 8560118005452542083208) (lf 5704933395) (lf 3178801) (lf 8560118005452542083208))) (node (node (lf 1543675923) (lf 132504104607913) (lf 69825364451359) (lf 15033663516)) (node (lf 7969822190145161560200) (lf 106115557138605) (lf 1080994218401956012) (lf 15034024008)) (node (lf 1368227) (lf 876621) (lf 139654890127552) (lf 1368227)) (node (lf 26941055131685) (lf 120960574849172) (lf 3342667) (lf 26941055131685))))) (node (node (node (node (lf 1335431) (lf 216197523944275980) (lf 51682885648454) (lf 3178845)) (node (lf 1220629) (lf 3557187619) (lf 140202833862871) (lf 94569274638376)) (node (lf 10404368998033204142098) (lf 103915996946589) (lf 69826572574823) (lf 14227767375)) (node (lf 2751766563) (lf 1695949) (lf 3187075) (lf 2751766563))) (node (node (lf 22541666230281) (lf 1433647) (lf 123709622509721) (lf 10201653272)) (node (lf 46732801122309) (lf 103915996881045) (lf 557092) (lf 109962706092076)) (node (lf 8117414157133615890572) (lf 532512) (lf 508967238280806448) (lf 139652204838996)) (node (lf 99517145063587) (lf 14832738501) (lf 3293455) (lf 99517145063587))) (node (node (lf 112161730035853) (lf 35737416622121) (lf 68725718605909) (lf 17046757502)) (node (lf 5838675991) (lf 105565532881064) (lf 7449976939) (lf 117659824472116)) (node (lf 35736342749213) (lf 11953868503918762827780) (lf 8255135803) (lf 35736342749213)) (node (lf 26940786663461) (lf 62127843418185) (lf 3309861) (lf 26940786663461))) (node (node (lf 927837191354318982) (lf 106114751783085) (lf 139103322218701) (lf 139648178307096)) (node (lf 88520954929289) (lf 103366643761306) (lf 8389501005) (lf 109964048269376)) (node (lf 106113677861009) (lf 43985364631620) (lf 140203706269886) (lf 106113677861009)) (node (lf 32438613270563) (lf 51132995624981) (lf 3178821) (lf 32438613270563)))) (node (node (node (lf 4630585349) (lf 486413501586505740) (lf 122610110881943) (lf 3277151)) (node (lf 29139004465171) (lf 417811) (lf 15101321433) (lf 11274936360)) (node (lf 119859250970779) (lf 106115691405487) (lf 69826438324271) (lf 1835215)) (node (lf 29140078370853) (lf 1925327) (lf 3252619) (lf 29140078370853))) (node (node (lf 92919001391241) (lf 3154468903) (lf 119311307448473) (lf 12080701492)) (node (lf 117108525703317) (lf 101167217803412) (lf 7382818886) (lf 117659287601196)) (node (lf 6375612447) (lf 12953575601) (lf 1007699) (lf 138552827412566)) (node (lf 25841275035683) (lf 14832738445) (lf 3211543) (lf 25841275035683))) (node (node (lf 385055) (lf 26941055115281) (lf 51132995575837) (lf 98966247473176)) (node (lf 10256777031044749778962) (lf 1531963) (lf 15906726059) (lf 138550545711156)) (node (lf 35736342732817) (lf 56630687899719) (lf 8389607532) (lf 35736342732817)) (node (lf 26391030841352) (lf 12396716465226540220432) (lf 3309863) (lf 26391030841352))) (node (node (lf 5435957257) (lf 106114751766697) (lf 121510330736797) (lf 102265050841116)) (node (lf 119307817394313) (lf 139101174472891) (lf 132507057873069) (lf 117660629778496)) (node (lf 2885984291) (lf 8560262142083443769540) (lf 17114734817) (lf 2885984291)) (node (lf 102815948431523) (lf 50583239802900) (lf 3227975) (lf 102815948431523)))) (node (node (node (lf 2508919334607006007301) (lf 95119232770189) (lf 122060287959190) (lf 3211631)) (node (lf 29139004497941) (lf 29140480991253) (lf 8302034753247350751392) (lf 15033761832)) (node (lf 414348759850500116) (lf 140200686117023) (lf 110621361574202983892762670) (lf 16912449615)) (node (lf 3557105701) (lf 5436448837) (lf 3350935) (lf 3557105701))) (node (node (lf 756688309946753158) (lf 12819243183) (lf 6241869907) (lf 1105999)) (node (lf 116558702772373) (lf 409638) (lf 1071984270166769830) (lf 138550008840236)) (node (lf 12819112095) (lf 1613893) (lf 8523849851) (lf 16913268860)) (node (lf 56628003282983) (lf 647239) (lf 3195163) (lf 56628003282983))) (node (node (lf 1187975) (lf 62125695672337) (lf 12839492372788972978204) (lf 10201194520)) (node (lf 1253401) (lf 549471593488007194) (lf 8389501035) (lf 12482895930)) (node (lf 106113677910173) (lf 127008023060679) (lf 16980484317) (lf 106113677910173)) (node (lf 6789194545579406164104) (lf 8855378520966094717072) (lf 3260715) (lf 6789194545579406164104))) (node (node (lf 10805715081) (lf 132504104607917) (lf 1826911) (lf 13892812828)) (node (lf 7969822190145161576596) (lf 103916399599773) (lf 132507057627309) (lf 138551351017536)) (node (lf 11208532131) (lf 8560262142083443753096) (lf 16980517057) (lf 11208532131)) (node (lf 129205167022243) (lf 990910679573102740) (lf 3244363) (lf 129205167022243)))) (node (node (node (lf 1630343) (lf 8707709976289488486564) (lf 123709622509781) (lf 3342703)) (node (lf 46732801155093) (lf 29140413874196) (lf 7315431461) (lf 139649252048936)) (node (lf 6936696433977169445004) (lf 1144019871287591070) (lf 62129856716849) (lf 15034122324)) (node (lf 3020201989) (lf 6241755205) (lf 3162383) (lf 3020201989))) (node (node (lf 112710479126669) (lf 1450033) (lf 14832853147) (lf 1835143)) (node (lf 1677910035) (lf 106115288703145) (lf 132506789159081) (lf 109963242962996)) (node (lf 14966579351) (lf 46734143692805) (lf 8523833451) (lf 139653412798566)) (node (lf 10847144907794660253730) (lf 1695943) (lf 3178785) (lf 10847144907794660253730))) (node (node (lf 1302663) (lf 62126769446929) (lf 139103053766869) (lf 15033630744)) (node (lf 17593863946260) (lf 855787295844155546) (lf 7584194637) (lf 126456320278586)) (node (lf 123705863938201) (lf 1646665) (lf 8523825262) (lf 123705863938201)) (node (lf 8560118009301034123400) (lf 6107619411) (lf 3211569) (lf 8560118009301034123400))) (node (node (lf 5570207763) (lf 132503030800529) (lf 69825364418591) (lf 126454307012636)) (node (lf 1269787) (lf 106115557138589) (lf 1957999) (lf 126457259802696)) (node (lf 1400995) (lf 745551) (lf 139654889996480) (lf 1400995)) (node (lf 26941055131661) (lf 990910679573102740) (lf 3178833) (lf 26941055131661))))) (node (node (node (node (lf 1327238) (lf 486415151055323172) (lf 51682885648406) (lf 3277149)) (node (lf 15944596496403) (lf 3557187603) (lf 140202833862815) (lf 98967321215016)) (node (lf 102815008792731) (lf 139100905971885) (lf 62129856897071) (lf 14228774996)) (node (lf 29140078338083) (lf 1794253) (lf 3195139) (lf 29140078338083))) (node (node (lf 40134926082057) (lf 3288719403) (lf 119311441666201) (lf 10470088732)) (node (lf 83417800140907063963435012) (lf 846777897163456660) (lf 7248314404) (lf 11543371820)) (node (lf 1302559) (lf 4362469408) (lf 62129789599792) (lf 15034138710)) (node (lf 99517413499043) (lf 15906480325) (lf 3326223) (lf 99517413499043))) (node (node (lf 253969) (lf 62125695688745) (lf 51133398294557) (lf 85772107743256)) (node (lf 2080563219) (lf 105565532881048) (lf 7315742763) (lf 15033860148)) (node (lf 35736342749209) (lf 13691846853) (lf 2072701) (lf 35736342749209)) (node (lf 22542605918217) (lf 62127843418129) (lf 3326245) (lf 22542605918217))) (node (node (lf 1187857) (lf 132503030849709) (lf 123709890863261) (lf 92369446043676)) (node (lf 119307280507017) (lf 106115557187765) (lf 8389500973) (lf 12885549120)) (node (lf 123708011454617) (lf 40136872591368) (lf 17114833137) (lf 123708011454617)) (node (lf 10994736874783114616866) (lf 46734814781461) (lf 3195205) (lf 10994736874783114616866)))) (node (node (node (lf 2483200005) (lf 486415151055273996) (lf 122609976533143) (lf 3293535)) (node (lf 46731190509587) (lf 3959840803) (lf 15101305049) (lf 13892911144)) (node (lf 1286173) (lf 106115691405471) (lf 69826438291503) (lf 15435874383)) (node (lf 24741763391493) (lf 1925339) (lf 3285391) (lf 24741763391493))) (node (node (lf 110511187435657) (lf 7449468971) (lf 123709622395033) (lf 12483354682)) (node (lf 117110136316053) (lf 103366241058964) (lf 7382818854) (lf 15033794604)) (node (lf 2080595991) (lf 12953575585) (lf 1007667) (lf 139652339056726)) (node (lf 2751782947) (lf 15906480269) (lf 3227927) (lf 2751782947))) (node (node (lf 647199) (lf 62125695672361) (lf 68725718556701) (lf 102264782405656)) (node (lf 118208171548823) (lf 67074169126954) (lf 1941613) (lf 139650057355316)) (node (lf 35736342700049) (lf 1468220762757857351) (lf 8389607516) (lf 35736342700049)) (node (lf 26391030824968) (lf 132506252353737) (lf 3326247) (lf 26391030824968))) (node (node (lf 3288604689) (lf 97318390276241) (lf 139103053717661) (lf 105563585773596)) (node (lf 119309428072601) (lf 103916399665325) (lf 139104127639725) (lf 15033958464)) (node (lf 2886000675) (lf 7969930299079227113608) (lf 17114734785) (lf 2886000675)) (node (lf 129204227498147) (lf 46734747664404) (lf 3342663) (lf 129204227498147)))) (node (node (node (lf 1122439) (lf 130303739125901) (lf 118761685827734) (lf 3244399)) (node (lf 46731190542357) (lf 3557179428) (lf 1925351) (lf 126455112319016)) (node (lf 86322065875085) (lf 140200551866543) (lf 132507192058031) (lf 16913129596)) (node (lf 2751766533) (lf 6241787981) (lf 3178761) (lf 2751766533))) (node (node (lf 1155085) (lf 16040468655) (lf 6241869851) (lf 1695879)) (node (lf 116560313385109) (lf 409622) (lf 132506789404873) (lf 139649520484396)) (node (lf 10671579287) (lf 5167980613) (lf 8389615723) (lf 17047486590)) (node (lf 6912548903) (lf 778319) (lf 3244315) (lf 6912548903))) (node (node (lf 1302673) (lf 35737416572945) (lf 123709890978005) (lf 13892780056)) (node (lf 18143619768341) (lf 549471593488007194) (lf 7315742765) (lf 13893058618)) (node (lf 123705863954589) (lf 963883583378350214) (lf 139104060407996) (lf 123705863954589)) (node (lf 8560118009301034123428) (lf 5839167571) (lf 3309867) (lf 8560118009301034123428))) (node (node (lf 11879587985) (lf 132503030833297) (lf 69825364451415) (lf 116558702215196)) (node (lf 7969822186296669536392) (lf 139100906021037) (lf 139104127393965) (lf 139650862661696)) (node (lf 11476967587) (lf 647245) (lf 16980385985) (lf 11476967587)) (node (lf 1053937981860438178) (lf 120960776315028) (lf 3260747) (lf 1053937981860438178)))) (node (node (node (lf 1122313) (lf 8707709976289488486540) (lf 119311441764553) (lf 3252619)) (node (lf 29139004465157) (lf 3557064724) (lf 884804) (lf 98967589650476)) (node (lf 8117414157133615939732) (lf 1144019321196232862) (lf 62129722499121) (lf 126458065109076)) (node (lf 3557072901) (lf 7315497029) (lf 3211535) (lf 3557072901))) (node (node (lf 112711552966797) (lf 26941189365801) (lf 14967070875) (lf 15436144742)) (node (lf 47830433718291) (lf 106115288703129) (lf 131957033582792) (lf 12080242740)) (node (lf 14966841503) (lf 4899512325) (lf 8523833435) (lf 138554572243056)) (node (lf 96218610196643) (lf 1827023) (lf 3277089) (lf 96218610196643))) (node (node (lf 1433735) (lf 91882494582086001678942224) (lf 139103053766813) (lf 126454038577176)) (node (lf 13745371906056) (lf 104466222637226) (lf 7584194605) (lf 131953878499386)) (node (lf 106113677893777) (lf 44535120453701) (lf 8523825246) (lf 106113677893777)) (node (lf 8560118009301034107016) (lf 5839151123) (lf 3260721) (lf 8560118009301034107016))) (node (node (lf 1812127763) (lf 8855301943827497287824) (lf 12913148743045081579550) (lf 131951865233436)) (node (lf 32437539397651) (lf 139101174472885) (lf 62129856929895) (lf 131954818023496)) (node (lf 1351717) (lf 876623) (lf 139654084690112) (lf 1351717)) (node (lf 59926672416811) (lf 1761367) (lf 3211601) (lf 59926672416811))))) (node (node (node (node (lf 1409359877) (lf 3984712917445207425036) (lf 47834259308566) (lf 3211615)) (node (lf 29138736029715) (lf 483379) (lf 9371954918371161129118) (lf 102265856147496)) (node (lf 120409073885339) (lf 139100905971869) (lf 69826572574767) (lf 14362992726)) (node (lf 3020202019) (lf 1925325) (lf 3219847) (lf 3020202019))) (node (node (lf 9740205143287027277828) (lf 3288719399) (lf 123709622493385) (lf 11275395112)) (node (lf 83418980732527781374738436) (lf 103366442524836) (lf 1892455) (lf 13892943916)) (node (lf 2214846491) (lf 4362469408) (lf 62129655382064) (lf 126458199326806)) (node (lf 99517413531813) (lf 13758931085) (lf 3178773) (lf 99517413531813))) (node (node (lf 385041) (lf 62126769446959) (lf 68725718605853) (lf 92369177608216)) (node (lf 5838659603) (lf 101716906541208) (lf 7449960491) (lf 126455917625396)) (node (lf 18143888220177) (lf 14228750533) (lf 68727732019293) (lf 18143888220177)) (node (lf 26391030841380) (lf 62127843385361) (lf 3211559) (lf 26391030841380))) (node (node (lf 2214731785) (lf 106114751783081) (lf 139103322218653) (lf 94568469331996)) (node (lf 119307280490633) (lf 106115557187757) (lf 7315497005) (lf 13893107776)) (node (lf 1335331) (lf 43985364631560) (lf 17114833121) (lf 1335331)) (node (lf 10994736881380318601250) (lf 51132995510293) (lf 3227973) (lf 10994736881380318601250)))) (node (node (node (lf 4630683653) (lf 97318390292621) (lf 122060287959238) (lf 3318163)) (node (lf 46732801122323) (lf 3959840787) (lf 15101272225) (lf 116559507521576)) (node (lf 18143888236565) (lf 140200686117051) (lf 110620845065368920025317422) (lf 16107044943)) (node (lf 3020234789) (lf 128657491869900) (lf 3293443) (lf 3020234789))) (node (node (lf 110512261177481) (lf 7449468967) (lf 1794139) (lf 12886007872)) (node (lf 117110136348821) (lf 3422871575) (lf 6912786470) (lf 126455380754476)) (node (lf 6375596055) (lf 12953526433) (lf 679987) (lf 15436873830)) (node (lf 56627600613411) (lf 1695823) (lf 3277079) (lf 56627600613411))) (node (node (lf 647215) (lf 35737416605713) (lf 68725718491165) (lf 105563317338136)) (node (lf 86871620378758) (lf 67074169126938) (lf 7584194667) (lf 105565599039546)) (node (lf 10625473221738958618640) (lf 1468229558850879559) (lf 68727664902236) (lf 10625473221738958618640)) (node (lf 101716168335497) (lf 123709085524113) (lf 3195179) (lf 101716168335497))) (node (node (lf 5436088337) (lf 132503030833321) (lf 139103053652125) (lf 109961632350236)) (node (lf 6789122479188201341064) (lf 103916399665309) (lf 139104396091597) (lf 126456722931776)) (node (lf 3422904355) (lf 8560262138234951729288) (lf 17114603713) (lf 3422904355)) (node (lf 129205167038635) (lf 50583239688212) (lf 3162443) (lf 129205167038635)))) (node (node (node (lf 1237127) (lf 130303739076749) (lf 999917878962077846) (lf 3285391)) (node (lf 29138736029701) (lf 3557179412) (lf 1892515) (lf 131952670539816)) (node (lf 121506572230805) (lf 140200551866527) (lf 1974385) (lf 17046683727)) (node (lf 29140078338053) (lf 7315529805) (lf 3211529) (lf 29140078338053))) (node (node (lf 42334217805837) (lf 12819226795) (lf 6376087579) (lf 14228185172)) (node (lf 1237015) (lf 3355754518) (lf 132506789404841) (lf 102266661453876)) (node (lf 12819095707) (lf 42336097181701) (lf 8389615707) (lf 131956831289446)) (node (lf 6912532515) (lf 909391) (lf 3277083) (lf 6912532515))) (node (node (lf 1433745) (lf 62126769446953) (lf 139103322218715) (lf 116558433779736)) (node (lf 18143619768329) (lf 105016045559963) (lf 68726792478765) (lf 116560715481146)) (node (lf 88521223381137) (lf 1035941177416278150) (lf 2089087) (lf 88521223381137)) (node (lf 8560081976655523119240) (lf 6107603027) (lf 3326251) (lf 8560081976655523119240))) (node (node (lf 7674638256168252833928) (lf 106114751733905) (lf 52232909938719) (lf 117658213859356)) (node (lf 7969822190145161576584) (lf 139100906021021) (lf 1135039063399416012) (lf 116561655005256)) (node (lf 1351843) (lf 745549) (lf 16175079617) (lf 1351843)) (node (lf 1417261) (lf 118761551593620) (lf 3293515) (lf 1417261)))) (node (node (node (lf 22541666164741) (lf 8707709974640019669132) (lf 119311441764505) (lf 3187075)) (node (lf 46731190509573) (lf 103916265447573) (lf 884772) (lf 102266124582956)) (node (lf 8117414157133615939724) (lf 1581121) (lf 62129789829200) (lf 131955623329876)) (node (lf 88253503491431971867082756) (lf 7315628109) (lf 3244303) (lf 88253503491431971867082756))) (node (node (lf 112160656195725) (lf 35737416622125) (lf 122060556427418) (lf 16107233392)) (node (lf 2080579607) (lf 101716973658265) (lf 131957033582760) (lf 13893009460)) (node (lf 1318945) (lf 5704884293) (lf 8523833403) (lf 139654083887216)) (node (lf 127004935774371) (lf 1958095) (lf 3326241) (lf 127004935774371))) (node (node (lf 1695903) (lf 91882494649641645491191824) (lf 139103322218709) (lf 131951596797976)) (node (lf 17593863946248) (lf 104466222637210) (lf 68727060930637) (lf 138550948364346)) (node (lf 123705863938193) (lf 40136939708425) (lf 8523726942) (lf 123705863938193)) (node (lf 1400875) (lf 1744981) (lf 3309873) (lf 1400875))) (node (node (lf 3422740499) (lf 434227) (lf 12913288357382577569822) (lf 138548935098396)) (node (lf 50031738724379) (lf 106115557073053) (lf 69826572574827) (lf 138551887888456)) (node (lf 24741763391523) (lf 876635) (lf 138554573062336) (lf 24741763391523)) (node (lf 59926403964965) (lf 52232641470487) (lf 3244369) (lf 59926403964965))))))
set_option maxRecDepth 524288 in
private def p2256083 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14c2470c62f114f0bcc3f446178c5e05dc0024215842a0b72115c22b021a22ac30b86cf025b1f0c221812c8c2f08cc31786e705e604cc031826d02ae22dc344413385e604cc09b811f041e0b8a2dac3d70a6104b629c827f056a0b34167876b052a05ac03e812d0146162e08180010b1616d2115c22b0c2e2382115c6e503ee110c22486170d9e09fc115461790061bb413f862f0dce22ac15a8617016e1fcc37a8533111611cc45348e38702143c2f886210c25229e47188a6845708ac159461785e600e40ab85d7010617760be829a8baf0bcc08f82d9043116f62ee86170b7908ae29c82cd052a152c0b5822b098a07941c085930bad239e1c381f491cb11cc20748e38846104a316c6d50c59232e1d787110e321954346809b11b6137c46548e18f861b3a46fc03101f1237629c881e91b714cc2a748d981360a5a465c4d1119521ae04d886a91af042416f48d581422242469c21911a31334467c17d093d233618782dc919721ac1f5819103020f641eb8756919311ec23a8796918f133443648c580a2166c30f85ba8f030bcc3c0821a91870fac29588be83a307441b648c18a0612b220bc353082d22fe26c85488b43185c2d048bd880212ba45dc55b117306a427d84b2916f020c43748b584fe20aa459c88b0c860c3437048b181421d72457c27f0ee122b626c855091571104454c27f0aa2225c24d829487cb0f9425148a78eda1baa452c4411125228e31e800491430ce444b489f83e60b8a44ec483081d1ef613b87bc913700ac03b489984fe1dda44bc54d0a560fa244ac3d5080d224e299854c8c5b18b403148918ffa0a5a447c0b708e6104a446c1a103d60862445c5330ab9055e01c81570245160630f85810001179e30e85e69113089c1594887844e1482442c0c301b9220e05d80dc8b3318742cc4869814221a414b488185760a922fcc5f9070121fe17682ac90fb116c21f487b85f60a9243cc09b01c121de0708299003a05f40e9487580620dba439c52b07d521c605f80bb0ecd21be0c9829a90db0ce424e486b853221a629783ea90cf030c15a42db820a0b6a432c34b095d218e138826300c516762ce805090c30d2c255485f84920c9242ec0ad0551216e05782a8827304e40854859807a087a42bc0510bf6187c2cd485589ea20da2c3c0e101b6008c2c3485387aa0faa428c2bb054d17ce2f98380909f0524191484d87aa0fa2425c3390949212626e849e908f095c193484586721eca421c33907dd21061288326907f0094070483d81360fb241dc18d039917d6302858d870216342fa4839816e1f2a41bc03d0441161e14380bb017e00042c285870b3a014441ac1b1056520ce0da84ae9063009406e482f85ea07bc10f482d85021de2415c1b5056520a62708754904f06d40e34825836a0722411c45b07f110ee21d810890430b94153481f89b2152a40ec07500c5029e00080a70b02187c2d3481b827e0c8a40cc17d052909a61348062902f125c00245ef86a6103a2c1c5830bde0e0240ac5330a95204e281874a902301a40338324890f04e421e8486901f0f54202480d86ca01ac1b1480b8a5e0fb2404c53f0599201e296855c900b1c7c2b8871a900705640ad86ec8fe309ac3f84801885a1fb23ffc1eb05b91ff6296854c8ff70d4c20c47f98be20e023fbc287059d1fd617682de8fe70c5418b80628fe306840e947ef83d60b8a3edc0ab0fb51fb60ad80f08fd70c6c16f45938b2617e2186c30b06191fa63c082dc8faf0b7c17181330fad1f9e13080628fcb02a415447e3862a0b723f0c4e50aa10c4e33c867f0623159c34041db86220c4c031417383b605cc0ee47df83d6086a3eec2f705bd1f6e23683f48fb312641c747d7846e018a3eac3050fa7069415647a5834a1e923e8c1a704de07723e7c1a70f491f3621f838e8f970d4c20a47c98a661f1e272854a8f8b11343e1c5390a991f0610c821b075a00fa186c30d00c51efe119813300c51ef613380628f77068c15347b9861e0b7a3dbc28705651ed60b280f08f670f541f645b38c4216ca3d8c63f00091ebe317874c8f5b09ac0d382bb03a509e613c826b04de1bc213cc6a104f21ac23d5c62b00091ea631480048f4f068400245cf8c42173a3d2c305054d1e8e31b870500c51e8631780048f3f18b4002479d8ace1bb22e9c5b70c2e174a1fdc0ad07f51e6e37c85750dfd1e6615e82bf0d110e8e1d183448f2f01441c0859d0c4217c23cac33307ed1e4e23083f48f23117c1fa478f88be10a41fa4135826a033a3c6c107087d1e2e124878982920c9a3c3c46d0aa91656226854c80530144014859b0c3e16523c2c0af05591e0e17782ac8f0307ac002477f888215423bec03904411dee2f685a580a2164c2d2477983160a523bbc19905291dd6166854b03fa0c823b9c2810ee3064c14a476f89ca127a3b6c3d50a611dae14082968ed3063c24f4767800201442c286210b390a6e13f829a8ecb00042c5c58b0b111d8e0cc849e8ec30a0414a475f84fe0a523aec27f052d1d6e20c80b705691d6604182ac8eaf00041c085890c3a17ca3aac5390a95164600085930b211d4e03685d980a209742cd861f0bb11d4617982d904391d3e0af815500c51d360d180048e9706d425647498186101a3a3c45d08de0e3a282c1b90a0a12b23a2c4050a5e0ad23a1c2510641) (ReplayFast.packedGroup 6 0x15624a6c28d03060f94298494b8a7e2526283855a928f251c297828d051e0fb41a0822a928f251449fc937127e128a4a2c183032a08ac4a1c3d90a61250649b84a5127f0cfc2cf493d8faa17c249dc33907d924e635981a50c4124de267849e926b13fc2678520926713c42aa427d80aa09f2498c6e7071d24be266892d8326127a495c3090aa90f2e1e585910c0124a60a48678924f14fc49149258666128a491c5030ab524862c4891f8b420d3a48ec3390945175604a867e8b6f014409985d50b6e079408182d4923700940e6491987b202ec040491787b20faa48ac4370205244e04982968ba7040c2e981e492231ce424b8620921f14fc2ad82d5045a131c486c0510c32121a485c1a5054d242632e84970c3d1e963d287b0920f1e943124905816e1442481c3c306d1240626388ff800217540f248fd82fa1d6247dc249064123e61438511056623d60d888f491ef10dc2c548f5835a21c2479c4dd0ed123c619d83ee91db06b40bf81c88ef70ecc3bd835091c7094429348e18a7e157246dc1ad056523560c781cc906b0a1c41a48cb8d161d9a459c7090ecd229e12384d10f2d073e0d482b7016e03c40e780f28efb0bcc3be48778a66222c19183210a9a04ac218847d00da1694308487584d60b04198482f89260f342bc47f985060a143b242db87520e941fc426385ce098c13882da8f9b136434b42db861a0b6c03147bf8aa2152c223844f0a6a17ca3d3c27f05691e060f481eb0bae018a3b6c76509c617ca3a8c21d09d60e3a31bc1eb0f41189631d80048c431904002461f8c46001230ec6370009183e31c80048c1b189400245f78c8600122f8c627000917ae31a838e8bcb18cc00245e1803600121acc3bb06b10d561dd835486af0eec1ab45d78c6a00121a8c3b306a10d3e1d9834e869b0ecc1a645c58bc217122dfc5e10b7d16e62f085b88b6317842d843818c1e0e02028c60f00a1000630780008b93183c30645c18c3a17222d6c61d0b81168e30e85ac8b4318742f5459f8c421fe2115c6210455166e31085e48b1f187c2c743818bee0e02028c5a300a1163e2cd80508b13167c02840018b1e00022c2c3b711c5144e276882e8a230a1c15a450f876e1442243c3b70a1d11fe1db851288fb0ed423e443b876a11fa1e4c3b107910f2e1d883ca8067005401940d1802e0342067c017019d045e08b843a87a70ef42434135802e04d21dcc8730a990b6613f88d883b70f540618404825b076c09642c786a621d20edc75d112609fc0ed41338b420142096c12d0266084410ac6810ade19e209ec09b0ed504b609e8133025a0ebc32a827f01360a6c385856f0aee1c6429982d9042a232c43382b3056a222c2ad80bb0b110856096827f027a1954099809b075e0a6c385856f0e320b642bb871103820b1a096c215021a04b413f813d11b21932163c09b0a6609fc15982b50ab6222c4338169017608bc28181bb0b12171c1f78621002208ae2c28000842b04f409982ff11560f7c148822b06620b1c1ef82910f4e0852115c2ff04560c3209ec133115604f413f83b9077a1c2c249856f08461c6438385330ed9055e19c8364827b04cc17f813d06620b040ab856f0aee229c13f85f10a660f4c3e188e90ed50f4e2eb819307a60a6a2f8c8ef0dc1175e477868685b30ad4097888a83b714cc474415785b2229c09ec13305fe22ac2f885d702ae076c09e80d30dc21a1c13f853305660ad445981ad025e064c14d80a3011e00042c286210b561db406545f1850214e43b580830b27047407d82ce863b0ce41b142d991de1b6209ec15703b6175c17f82c105b215dc2c9813d0106047407d8137063a08dc10d817d0f020f4e37086dd09b2236c1f384a4827b0bfc2eb815703b60b0416c85770b2615142f8803d0ea2018c09e8137023a0f4c2e6800503521fc23a8c2370bba086a2c9c5450be200f426682170b26020c08e80fb0ea21e061408539059d1d4640a86e08b27164c031813d026e04741e981d30e9f06a42e6c27f05650f4e01880e707a6124a2c9c1c104461dac37086d30dba09fc14d82b30a66156c46d816909fe140c221844903760e042c985cc8be3047c2f8813702160e141c684f685b31cd416c86d88be3047c10e8137046e0c720abc5d705fe015c02a8157063a020c2b7876b0db1175e17f830d0072047c3a884cd0072233c2eb407580ea1efa16cc8ed112508563c0821505b108ae01c85f08423113446a4133826622c43364133852208ac16288f10c9e22ac1ef81330f9a23cc43b86e70c5e23cc179809b053605f4108874f043d084603a82f30c5e1b9c10882e10262018c13081930d1121de17982910be11f36179864f013618bc37388ab07be0a4414d817d0f02085410c82d90e9f07a43a786ec842b0bcc10a42d985e617c2099c2f30c5e1b9c45583df05220b64119813300c600e403a85f1816a048a16cc64f05b204fc04d827f056621e414d81a9038a21dc34442d98c9e0bcc04d827f0c5e1b9c37288ab10ce0acc15a829b017e02ec0be85d7007a00e43f986f50a66156c44584730b121524266821b05b207bc3e64589845e05a4221844908fa1824303861d0c4216242e485f100020e040c88509037508ae11588e091e70bcc10782dc84cb09d4132806291c32384478c6cf11df1f0c476c53911d709fc14b88e987c6)) (q (ReplayFast.packedGroup 6 0x1bcc17c81aa86ef04f436582570f1219fc18181aa83cb07340b481ca81b3085c39086df01b21cf40f282d18de615dc39941e58cc2079418f814504fa1d042bd853f12aa157406f847308f6009439586ff084220ba13ec73d0ad61cca118c1450649079633082310cc209f41e28083012a022404c867f023a03ec39e871306ee1bcc2b687410a7e25342ad8765045217442c4824b05a2131c0f2437784aa090c1bb43c58e7a1c4c39985770ad61bcc3a08993048614fc42783c484fb198413e866108a6008c47e81cc893314fc3fb445381321c4c47c43778b4a16243b28183129a128c2a08543067e17e213ec73d0e261ccc2bb856b0de61d043c489930a7e15742ad895912da08bc28587b3038e251c23e852f128a181a06cc2170cc21c8436f80d9046304f436540d9842e03640d5c8f30d65036610b86610e42036436f86f3051e07dc3898231098206ac1228259026616242ce860b04fa1d0429f837683571bcc389827d0e8214fc4a581ab08a6020c04a80890132253433f8765023a174414380fb03ca0b52229c94b0a7e25ac21c83c592da157213ec56f0e6508c637986df0e2609f412282590e6615bc3a0853f046204cc2c4859d0c160dde4878089013225343b2428f817e144213ec6f30dbe09f4399856f0e8208c429f871303560a3c04a8438851f1c4c0d583d7129619fc01e8123010625ac1f6862112a20d040b3858684fb1bcc389857f085e1ccc2b78741035608c64aa8510835724d42c18935129606540c181010a4e08c44ca8095035508c64b583c501121d5a0d5c5890b6a02243b240b9811202e406d410189b6133c24d85f90b220f6404483ec81b3085c33086df0e42095c3c4867f0a2e0c7c2bc8557108e1c5438984f708a610bc1eb80d902fa040424c838e820300f441b8859023e08c413e810a81b3150c1bf837704ae246c0e381cd003e008c3028525079217fc2fd858f03560c9406c876501ae0a3c08080808c0b08bc02885890c3211fc0d78531051e1d92301c8570791126624c862088a7095c22989370b07246c0e381cd0046160c26d859f0bfa16741e489768b0714844a0822f0b39114e12b817d032a060c1568083132616d426d84cf0936160c1f7860308a516d629085271302181448b85b48aff1c541c744f78a2e15e42bf84cd0a4213ec26484f7070a0eb408f810b090a04dc2b14217842e195c36b89a1100a268c3608983105a1ba418086a893470bf418286e911f61aa24d0c6d70aaa268435488fb134d26864d08723099a1c0c278871f1346269e37485750e352696382838e9347252c12b832512be149c0a2858f0bf6268c48d84a507260f224d1c19511f126862b3871a933f008c0a380e0933b1c441c7490f929e15742ad895908fa13fc1ea890e932b1694300859d0a7e149c2908981079213fc41f859f0872254210bc217132a1b3c2ba86d89337060c24f499593061b742b886d89327008c4c74217842e264c4ca4999821a02ca4cac64f0aea196a4c9c9830cbe15c432d498d85020b3a4a3c95907d624ce4b8896e8b6f0a1c16a4009838e00240e545b584561d942ce85010be5085e2db85b5010602540448099042e26344c985bb126623ec4a34933926615c435887d50f6124ce39889330d5903660e680d90649264e0418995004609644c9498d92fe23ec4c642179312262c3ce8257108e0c4418381230aaa0ab44cc8217075a01940204311862219e24ccc555055a13340be85270a42246c0e383b1045e16742c780510bf618641e48379045606bc23f4997804a07224cac53f129e23e24c9c1cd132305f4156498d85fa0c1c33645b58b6a26324c7c14d01c126364c4898b13061e724c5c5690aea1cd23cec79d0de926264c289878e7e15c439a49858ace15943984847828a211a4c1c257064126061ca839307dd25fe18283070ccd18162298605026614042c6497d8bf225ee2c88979851a14c24bbc22f0a4925d611782b292e706c40e5495b803e00440e6490f92e2167a2dac53f129e25942da855d0ab6257c427895912b625b4286850b0f6611f430385b30b3e25c429783d9121d25c61f5839b07d91ece1ea87b307d60e6c4b7c58d0c0a114a4b6c9590b1e04cc301860b08fa0f543d983eb0736114a4adc53f129e252c27f859d0266256a2dac5b512d7008c070806d12ca0734143896a8b8f08ac2e3496b8a7e2514303896a8b6b16d42dd89478dda15c437845bb8aea15cc39845b592ca14fc4a7894b0b3a16ec070801f0b6a0a34147822a8b6b16d42ce45bb92ca14fc4a7894b0b1e16ec2ce8151128e10e61eb80ff088a256421c496b8a7e219c2ae896992b211f22dac5b5128d16de2db896b013625a24b5c76b12d31b342b386c492cf0514191496384860c824b0c9610dea159437849618ad215cc39f45b78a7e253c2db809b013223e44af89608b6f14fc4b285b700460374070814d017615744ac896105020a640c0819110ce08ac303847c8b6f259429f894f12c6213c47d855d0ab60a1c288882b0566256405d81b1035a16dc2ce84ff0b66243e081890e92cb14fc4a9895501b5258e3b589618d7215d4362495f84aa25760a6832492b7167c305847d10a60e6c3d9495987ae10c41f54957851e250a2c5c4370b15255629f812f0ab9254e095855c92a323140a8458b80fa162a4a7c3b7076a) (q (ReplayFast.packedGroup 6 0x17b42fc834d0b1d29ce12b81c69403008c00f8a0094e306942fb4a6f8e320e3a206c7bb0bed102e206840b06d929b618582e302ea07d2120c4dd0482148220ac0170036105251ac18914690d5600d835494d70bdc2aa4a69868a0fe2533c335067a1d5a532c3451045298e3dd862094c31dfc1fa43a387460fda52fc17d05552976286855a94b714cc4914a598f5e0a9a52bc7bb0c4929561538a5383461ea2528c2ef0551293e0d185f6949b068c3d84a4b83461892524c3a5068d291e37482510d5129160d186209487136424f4a4186060a9251fc03103b91e4620d8790903b113442946738ce60e3a098c131103928f625c83530965183e1dd83bd08311786002860f0bc2005c20c4a3b90e6152251cc3030f0928de0c98285010e0a621f1c53507c528d624d810107ae0fb2519c1a903a528c62aa84cd093928be4e983f0945b13743b14a1d943a1b62515c89103120674045876c94530ce4226889693e3111c4f849e3853a0a54045809d0a5a0a0c3fe87650a96111c22789e2944f066427289f593ea0a522f1c39d0b02178c1a14a1d943a1b3c2bb85750ade1b7436f89d70dc12896049875c944715ac36e4a218352075a50eca1d052a0a7425180830142024c19986d70c9a1b6421483f30882117c3fe86de943f022c3b244ad8452089c2564a1d833a062436983210eba022c11583230286052c2ce82270b99202e4058296943706240ce87f9045628660458296942f06243b244ef814221120aec46f09de15520a9c15d02a6018a50ac41d081d01ae034806b0a4d284e2968866942302544294a0f830a27aa506c53509ae152a453c25b09be229a505c607087528260d881ad0ecd281e0d682b68e930f543a44a058666280e26c849c940326842ce49ff8a5e101a4fec4d303061d5a4fdc089013208aa4fcc4d910d91e4e057879293ef268415b49f58a5a152a0e1c27f03860c824f9c0ab07e527c629b854c93df137c2a841c38566070c14a435f836a20941af84ae93db0a7414a80970ff127ae2ce858904561fe4043829693d3136449649e789b2149a4f2c4e10aa1278e26985f293bf13444ef49e1848e229c3cb89df8a6a152a4eec50709fe1e5a4edc50310c1276604183f493af136440a49d5815a0aaa4e9c3330939033e20a80cf081d274627a8554819f04ec06749cf8a0612aa4e6c0ad07e9271e29d89c69397064c35b49c9848e0c924e3c53d0f2d271605b84109387116c1fa49c18332212a4dfc4dd0a4126f60c984a29377066414e49b989da0e3a4dbc50510e10e8e1d183f4936b10ac1fb49b3845617a41a649b1833a0a6213dc7ff0c4109a613d8268935f069c17682a6935b0ccc1b649ab868a0fc24d4c52d0ab5269e26a876893470f6c1ee875688ef17cc23b85888183030405e876693430a24145822a932b02b443f4993836a072a4c7c4e50ed125f60d286248b730b3416784c5020616e42fc478984ae1e224bdc1a50f4125de29081c3095925ce0d287b092d7113444949458e121e5a4a0c4e50d3d24f6239888a921f14e43e34127824e0c8a219c4330a6123d600684a2919708bc11481c6824f049c16748598252037242bc2290b091ece4c884a28beb0b24153415182a200d42fa87b30dba15dc36c47b389b21eca423c9490f2d1ece40a86e10ade1b622fac5f502a21b3c32686d7006a136426984e30dba211c44987b2908f257c369844312c620ee4b387968beb054401a85f50dba20543d9c6e10ad61b622fac9830d9d054601a81510cae1ecc2fa482f8682065425147b391ba197c2bb865a8beb193c329853912c6152c2a6839f0886196c46e865f0ad6198c2ad83230642130c4a982550f2d177e261879682a300d42fa81510e3e177c2bb871a8dcb0a1c41545df8e0614e4374896312ce257c2a5854d0b4a0e7c2ef85f908621c6c2b5888b0e45177e29c83e389a6152a0a8c53907c61d542a6844d073e110c26981510112026437285770e12177a372c70f0bbf17e44a68590842f177c12f4151863e05442bb856f0e1e085c39f4151863e1c2439885f30ada054439a43e38a721ecc37886e50a961534226839f08861bb42b586f509a617e410b808901320f8c4bd42178be605460a8802301c201b40f282168fef0f5c1f44217842e255c3b241518b3e181c2fc85bf12ca054406d80e10aba007c23e83d5017a25f23d9c53912c6152c2a6839f0886134c4b387b312be1e5a3d9c3b70e121c3c2ad856b0e2d181633e83030d6117ee33c83030d5917d646e80348bab09144b944518bea11422dac44909be1522118c3b1076e147a101c8cf055907863528796806b0364343868f0d3200d42b88692806b1a6401a86890aea1a4a09ec4ff0ab500d634b86470d3204f434285b50106025404480990cca0c1c49e8123055a1a0c01a817d04a208c41928203029a07840f188ca8b6b1a5c34c868b0b6a14fc4a58965109e15744b68811131d16d634d85670d25163e27e84aa8b0f096c19245838a821d942bdc01f107515060bf81ad038d13de15988f5056913060a6858888a716841e2c34d095d085e00f8195039906ae29585410a8625c42fc40d9842e198439086df01b206ac1e289670de50f1609e86cb05f619fc04a837782820b4605f80da835706ac39e82d1035604f4365832104921acc18185d5078906ae09e86cb06ee) (ReplayFast.packedGroup 6 0x1d0c3884059822a1c54178838302160e24030805f034e016443f8471022e159c3f545c3822a1c5422f870a83231c441d786e70642091c12d8190877b2ab438c43af8e1604542ba8714822b1c4446e83af0e3204541de86e6877709ac09643af93ae1c42187c0010b86067a08ac71109b2152c29685350a6e0c3a02cc10b034e18d402f8059055a1e043f38115043d042e085868c861f1c4426c83af056a0c84191849d0aa204a412d824707361e5a16bca5f093d08761a5840283231d7c3ae800d075e0c8c3d385cd00f204a40c0c1690ecd042e38882d707160604030821d021506060c8863500be01643c0810b8322060408582e283231b545588539103e1c420c0c1810d7e2ac438882e505f21b5441486a683032ac4388838907160e0c13f830f13be1d7414a87790322060435382ff05ce19cc36a8655089e1f0a187cab1061e1b5429c87ee861f09fc5588981061e0eec3d3871911a61c1a4c0c10b05bd1fbe140810b0e222ac41c4838b0706152c26f84d10ed60a543e180830302064422086550ce604740b0870a8cab2ac41d789f10fdd17b619f849c8af70ccc25243bf89be05d6227855082170e2402f810902ea0e2c1c48383021617b417782f30d7e15ec35343bd87160e241c185ed077a0efc187856282eb0e2c1c48383021617b43888ab102ea1afc13f86550f4e260c1dd86e70e0e0c3c38c88d38a6615741ffc3ff0a6119560ba86bf0af61a9c1c583890706042c54d417582ea0e2c1c48383021617b45368aae85af260c373410b8712017c165810a82eb0e2402f810b02ea2ac4388865507120e2c1c182d711a6152c27086a705e60b9c33987890dcd234e55883bd077e14cc2b1871882eb0e2402f81750215175e50482b682eb19540ba86bf04fe2aa22bdc18b0ebd05d632a8ab30712017c0848aaf05ba03ec3888ab10c6a0ebc02f805902ea1e1438282ad0106175c3c081670d4e093427085210a4e28ec221870b123215bc38c84ff0af626043ab417580c20e2c0ba88d303e92ace5598aaf955e1b9a559cab106522084469898f0d4d2ac6558870a94db0e2402f838b057a2944410810911a629b416f4ab18e2a2abc2ba86e690bb0af442e4a8b95160a72557c9830e212ab61de83bf0ac516662cc8026955702a443d47e5860e1f9250fc0a905591c4650f87150e1615c43884aa990ce2a961dd8706953717b454cc7ff0bad2a5617882a8952306243ab4a1f943e1c2c1d78a910e3214cc190855d0ab620544498323098608a41cf843112a601b43cb4a918ad61c423c1c0af0f05296e0da82b89103069c4404a1f8dce1c442bb870a8eb7107c20743bb87760ef43ad48d3834a175a3f7ca1f0be51f9e17682e28fb3093c3cb4751899a2052279c557063508760bd81f484330a2c158411b85761eea05ac49700eb0bcc00181eb152a01d413188d280eb1f64179800303d62a54548811b00ea02d40d087e7043e041454c40b5952a02d434482f3023608ec190411b83d62a6a05ac2f3023602d43ff411b8fde1f6417981eb152a087410c84f3034a22bc36440b58fde07043ec82f3000607ac54a823b00ea02d408d821f075213cc091873701522a9c413411b84761fbc0be8751155502d6001807504761fbc3ec84fd05e607ac54a8a5b043e05f40d280b51556046c082826494b708ec27986f10e6e197c0da8aa88fdf070417987ef034a21fc15380a905911fbe52d898315491f663f787d89557209c39b4aa9864a0ae406b81ca954306541a08a8e856302ec1584a9f816e1e9a54cc3a9023d2a5e3d38a8d911e157252dc7ef14b62a344dc84eb0e792a360f58a9505e62a8252dca5b03d60bcc16e8a95062e1f9c46687ef151a26e45504a8d8de6260c34c4a5b85e607ac54a88d3047605dc17987ef03d62a5410f84cd13721d042908503092e1ce227ec49705e613f43ff47e78006223413687e691a7234c10e44fd952a0bcc0f58a9b14b60bcc00181eb152a2a5c5498167047608cc1318a9f026e1d44031806502ee087c26684fd093d296e54a82f300062234136823315322a7a27ecaa709fa0c8434444fd83261b2c35c86c714b60c94415874b0a0a06d414584fd057204a45464aa78d2e064c3644aa593d21ae23a8c1eb05e60b741718137152a000c3f782650ea12a8e34982570e612a860bb821e953f07ac17982e2953b09fc4334a9b82ee086254ac7ef15292a6609b8062952f1fbc179846d0aaa26e627a89b8952b00f43ec4751843a13cc3a84a93834a28e2548c2f30ffd2a3e26c84a4951b0edc2ce80510456186400482570a1d2a2e04e87f89513024c14e47ef85e6041c3f74a35813626c451a8298922f026c1f5430b8112245a170c30b05c10b4e14082d3052a07fc2a54a878046037a542c2810eed2a0e08382de9503132c16e4a518152294253fc19103021d92462c8c5029d29f6403882a86bf0d7c25149e1836a009441582b9104a072c144819504aa090c43848fd91fa128a275c4f309d615fa48cc0891231277612d89e0908f253c423496d876a25b24a3c3b5128d23261db89dc88ef0ed423b4543876a232221cc543087129ee179827a94f31c3c3cb40d983820362489c28112252466145891894ef02bc30e498b8152187a3cec98b0f3929d6353838e8bdb1b541c7435980360d621abc01b06ad163e1eb83d90b22)))) (q (q (ReplayFast.packedGroup 6 0x215a1d1c88b08e61ab406987090b561cbc33c83a30e4a11ec1d68a98874702b41d142c38486070c36282c30e5e13f438886ac89fb1bb4207c8fb0d250b0e37686930e12034c2d541c38dda070c34942af92fa0a9a065c5a30195090e38d86ed0d260084157873305861c94384871b0e66070c362896b0cf202a42d7888b08f6034c12181b115610b0e445847301a61c242d5872f01d21be419c840f08260d2405b84a306ca071415c42af81a61c2434986ed0e3616ac3978021055e1b14161872511f61ab418289bd010602a442284fd0cf126f634986ed11f61ab4259c7d50c490b0e25986f906720b0c56886ac855f1a4c38d81930536028415786788b5722f42d546a784fe1a9c1fb833313790e8e07483a282130b7408482e2911f0ad4447888a9537020c3ae4a8d9192271c2ad4a698abe157429e88c8941f0f541ec80ca821304dc08449c5834a18324c0c0cd082124363588903816a1ec247ec0b50f5523961a489c490c7089c114883993520aca3efc1a50fbd201e12783248e3306d452d80b708220d2425744178a7e2a3428840e986a6105c05b80e889670d4c41c80e9856a2394403402181d212cc20f842b0d261bb433c87250df222f42fd802108ea1c643998533102a156c4498321073e130c12b88568e331bb43848a7f0d8a23ec356872f0e230c14507465588b61c62010c8bd0e121d142ae88070abe032429d853d05662b3c117890d128a008419b890289671bb434980e90cf21c6c3848a7f0d8a23ec356896b0e660c14259835b084a1c9427ec4fd08f61bb447d86ad0e1229fc362896b0e660c1432a898110a519562fd8083013e023450482428bf709542bec14b064913f645e83d5100e100c159834f10c606b42f48441159a027c42944b38dda1c6c38486f911f61ab453f86c506720b0e1828863088223f41f740ed91f625fa074c0d3021a03a420f87090d261bb439280ed0e66222c47d847b0d5a0b0c36c83ad906a2ac2161c4fd0c4903b6376869301d203b416181c30d890b0e183885a81db11b4055842b01da0b0c183855502460eb453440e98dda1a4c07484b3055e1b12259c10d015216bc15442af81a61bb4384810d155e23ec54d415d8caa1a0a074c0e90e360b0c2fd84250e4a2b4c34986ed021a16bc0ae87330a6623ec35682430ab613ec1ea84b30692225415785308487264412144b3917a1cbc1ea8a7d09661b640d4887f02fa090a0aec42502ba1c92252c39f0949090e1598243100d057634986ed117a1cbc08685af02ba15f2121c2b3038e14b424f84a304aa090c2ad84c3067e150a0aec2ad02ba05f424a849f071e13343884ad38d2622f439784b50af92b2636c8a7d850e14fc29848bd836a29f445e8a5a8bf71a4c08686f90dda1c6c3d985af91f617ea2d5c1b5105629f452d874b05120a2c097850d019616ac2d78ac9045525ee350897b05592b460c784a2959f0acc15a80c7141124362ae855f0a760edc4864acd845626841ec82b500f20faa565c3390d452b26099825500111ece19c87b28bc70a7414a84a3093e0a0c142800f0bc503d607a874d80622b1a07ac0ad01ea0aac00b874c958f02b41d14ac585ea1a72561c8fb0d592b06357807580ea228a554caa90d8d29fe5608a19943229fa560c963154a0c8a55fc2f1054d2af62aa84f10de124ae236892a9577137435a4ab986460c84036823f11892ade0b488b2956b0d2c1b24ab383fa127a558c321064609544624aaf8a7e0a041918963024e23140368320955b0d2c337402d802a00b242fc9f1141a217c2fc814302961692554c4970f552a960a1814b0b1129fe53f8a3094330a1450c4a9b8d5a2a6653786d895171ab4537c0b50c4924861d989208717190c370838b0d6929b636b8a5f91a61aa2518ca8b0529283e3f388629373060c3b247e788b61f9a4c0c44110c5234e05a861c90c71554278857c8b4f028c14e4581814a25342c085a68fe70b6c27c47ef86321aca3f5c6b305fe19fa01dc03b02451f9e23487d7892a0e3a3dec6ad09da0e3a016c02d00c51e3626188568f031bbc24b87a088df13d4237855480c301843974779903e1c7a3b3c4f503e91d1e40f87308e3311a41c7436387360d8a38ac33314611c4622e85548e17159c2b5873c8e0f120c20c470587121b3a373c695092e17c236ac71b08ce19d21c4c3890d411afe04180da8d4f020c14b468d8332064c3414655816a17c231ac197141d183e05a85f680b301643a340b580b202d203ac05900e9170e02c87bc8b2301644dc44fd80b213f2098c0590261054e02c815284d30164134447180b2218a131c05904c50e3e02c838e877b01643f9426580b209921d7c0590fad0c3602c830c80c70164031438b80b202d4002438980b202d43d04383848e0c8218cc059016a18820c8c4ed14dd045e02c8681016a17da08ac0870b2101ce22c878c806701cc019410b86660dba030c4970c49017e17a855480b3018402f83af03221afc02c810b06321b541de8287056a02dc29f855d0c1e0ffc383410b822a1c54030805f05e21554085811706362a6208bc1150e2a159c385410b87061c4428b838b09f1016638883af0dce01643a186a680b3064435f810b034e045438a8305075e016436a85c30e0a1104156808310a60a1c55240598b86045438a86e7022e1a9c2a98058822f) (q (ReplayFast.packedGroup 6 0x16161618a8c8a2714cc2c24387870e144a0a8c1c102a101661848058884b0afc52c42c7884a0b1a237c30908dd12ce17a84b28fbf0bb43ef4ad581521eaa08dc2fd0235220617c888095570af455544eb89e213aa569c3a706892b161788ac495a3136c2f64ac1811e24d614282968afb118c568433784b615f20d9c1b310ee1cf43898911066e0264191838308ba0354499c9a1056924462c38149012a24444e480c3017e04cc30589690aba29a42258872866f161c168c337028a0b4219bc337126524460a4809501b521de0d9873d0cc20e8c43b891091cb10b449a48778a06273c2ad855f0a5a11cc15a84010e56108c47247d98abe273c296853d056a100423e41b394a61c3c0d981c10ea714cc2ad8753064208a443b47539126110c22485331116156c190832308f608a43ec87528b0f05342c34a538a66294c2ad4ab7857e043a539c2bf14a226bc3334a53956e152a49ac03114a5161629d853d0b0924ce2ad855d0a0e25b22c2c52b126506ce56a81b30a6624d434b889312c6205422484430b0a156a52bca570ab924d64c185330f9a152a41dcac10db5172e2e586b683672b4c41d86990e261cf412b8503105e230449a85250a4206cc0d78397124614f42f9859f02021d9422e80b914e520ee29989d70d2e1c3c52e883a95af11242718548907714cc2a5889312be0f8c271844310752b4e5698ad58d32260c39e4ad393ae1a5c38785aa938b0a9c4e2866691cb273c47282b488bb051422e4ad188ae0e3a560cac10cf52b3609588c4898305142604ac9920619f255bc51906412abe166816d0375172e2e5869c952b00940e54a7384ae29cc0e681b30c07008c012860280eb01d433d4a718ebe1e9c191875d0252032a52bc963064604ac558497392e60a9a52ac0d30165294e0ad80a901f1290601580f8937f09444df410f834e043a50dc3d50439271e221854c91af0e3446b49bd948a1a624d8c68705de19922f8c5f1120f069c52945f18be21a0a285c23f0fb10e8e18f855707be142c1d18557063e004c32d8709112611242218321064608fc0a287d88747155c18f83df0746142e28587328747155c18f83a30026196c38485330ab6259c449854b06420c8c22188a700da08a42ec445d829a16721d1c8fb063e155c00981c107be0e8c36286ad08ba1ccc3edc2c9120d117618f85570026196c299855b1126259c4b1895f0fb6152a0f6c17b0435016608c845d00b216440f6821e91fb24e415345f1834a17c245dc9af14a91d3604c874c916702d430f45cb91fa19a218cc3190cfd17262e485ca902306c4500450b936222ec28583070b47213c33c450b9176213c45d870913621514408840f137a05340a288b3066e156c2ae896d045e142c159852f128d0cde296852b066e0acc4b885a29167026404480d5056a0ae429682890ab608bc45949bd8e121514192823f049e26f4041862501c2036c0b380bf10e225b4005855d0a560fb24deca4b055924ce4998872902322ec00989b10a8a1ab425286d90a7e0a3c28887b70ab6157411789070592069c408814d01aa25b2408c2ad01060384408896c82bb057433244f7934213da46ac24911a926c61d186c49177004c32d458589861612447c2c90551211627a89308fcb0ce437147d9941a1f623edc39f0986110c4a2474d803e0382307c5e7068512de1eb83d9020512ce27681ef0435129653786788747004c1aac65b05b21c6a19bc52b0a76251a0fdc39b0949060653882a6821f02a4520401380261cd207fc60f0d69032e00687a700f2032a07ec2bf08190086010889481970c8419185cd00da089c0c040218bd20d3a009c0210dda004c39980cb01fa1b143f287250a66222c2ad847b08ea224c1908323102a01b4114839f0986251207ec0cb00261ccc376884504fe14cc3d3888b111e0ffc39240cb80261bb438d87330a661c24069896b0ab60c84191806d0452254c462401380421f6c36286ed01960afc05680130e9a206c07c4013874603f415f80ad09661ab433c86d9083e10ac39283550df2004c39780ff0e861cc207fc53f096e22ec3db4013850e14fc38487b70a222024167812714ba156c1908323036e02dc06384c703f607e407f810f049e04fc07788b30f2e007419b80128e230c84191838300da050c3884857834206fc0eb47db8dda032c42288570fb6032a42bc67904fe1d7c3d385cd06420c8c14b807902d2089c0a1806d013a22ca422c27f083e1c943d385cd018e032414b832106461d7c006822700da2ada24cc2bf14ad0e8e15f80a9060e292c15240fd857e03f2065c71b0dda008406583d507461b1415f8845010602a41f586790c4a1eec17883230db2044424c4845857e2a5456443a3908a1bb2065c6ed0042215c36282bf01961b6407ec2f114ad032e38480d30a7e0a1c3db85110ab6255411783a30cf20c8c1678aa501fa032a42bc6ed0e36211638480d304fe1e9c2e6832106460a5c113806d02520284462451389da0bd40f78513043609b401f47e5883e03d615f80f48e2316742c48a1b146116be0b481ba8b47157c11789c689fb028c4d843ad857e1eec30e43a3857e1f92161c3b7076a157a121c2bf0f9d070e3fc81850529008601086ed0486070c36282c30e661a4c47d80d30e121a4c2d585331306156c1d189f10a960c8444983e3073e) (ReplayFast.packedGroup 6 0xb0c28547a5855a2bac154468b8336127a2afc3d707d5148e33f84650e650ec61288a8a86fb05f448d427b84f61aca1bdc2c30ead044e29b8535022509a6345826886eb1f1c341404f941a142c027426986320b0c4ef811393ba013e4ae8796809b09a42af4049806a1c5c1be837b06ea013c0268049076e0ec42b5870f0a4607843d287f50ce203ec0a48095089a044a3d2c2ef0ffe1792291c25109c2148a329c14d028a194a3a9c44909d313a42a8470381f62462329c2c307c6177c3cb461b89c615422efc449067e225a2dec6b50b571ab42b586b0863311244f742c38a6e271a01ac5df064605140a4832100da0c6401a85ab0dbe14fc2ad855d04520b0c260845d011202643b285b3051a24541674319806a0c8c0a485df028a0c8403685ab06321acc11f85bc8bbf0c8c0a2832100da00d42d58533112620542ad8443089208a42ef45ab929e14cc389414b82ce1ea201ac035109e0c8412d83a3064605142b8814a83c70a340f1880885870b0c2d5414b80da0b0c2a286dd0a7e156c11485ab01aa144201ac0350a8a0e8c12d814b109e15c438786b106420c8c11f806d028a16f622e85ab01aa27ec14482b48b57144c4b6855c829707040fb85711206052c33e40358746096c1ef85ab0a8a034c4278323027e00d423385710cf916ae1d1825b0b5615c435888fb0d2d16ae1d1825b0ae2240c2cac84f0cf9157e01780768a7b291415643af8be20ab20fcc7f7094627f424e41c3820e048408e8039075d06e60b980a3032e0a720b9c1c30ec9053e0008657029e19d40b9868f037207e412ec6c10e0629c20fcc307075906e600087210a6605cc0a781b914a609720dcc001037105ce0fc800102e62bba121c257100907e6000814f0e061c842998a56829f000432b814f04861a3c38181f90d5214f453886c08a7b0c141d641f98e0607e4360819906420c8c518823f154907e6121868f075a0bc436b828703f1090e39081b914a6052a100c2bf09761f420a7c0010e062bbc0a7872102e7260c2b8871e829f17ec299854b07c60c8c4b189f109c6050c3cb410f857e2392000c10f000205cc12d82c306420c8c036814f048614b444488c482e7043c161832304862ae2087c173021e15c45774173821e00042ca825b0d2e05cc358820111621b22100c2bf0f4905ce000825b0d2e043c2ca8aef04b61c3c53886c906420c8c15f8201027e2b7c216803101ee02dc2888a4d157e1b72087c0010b2a21dc0b984870d320c8c33f871314e21b2c12182bf1572043c359414f80da156c4a98229029d121e29982c31116156c2de832082e7096c4b5869902e6052a1bfc2bf135d052e16183210646052c0a188630bb105ce4b582c314e20c8436582bf0476080437f84bb006205cc31040018ea60b0c2fd85ab0002156c2af852d0a7a0ad4159882f025e06c4099860b159e11f2000c37f0bf60b0c12d852d0a760ad4159882f036206b4243861b0c321694062800086ff15742fd82c304b6258c1918143026601442ce860b0c32121c1bf847d105e194a3fbc4430fed1d4e16189630646090c558465393422b3a2cac25b15de197c2ca85710ca507e6404832103f22aca329c6610ca6096c3a9459584b6197c57785710ca61984299859514ad08064368201123916f61148a5884bb156c1908323045201b44a9814f84ba16f40a74af18fde19fa405c33910152bbe2ab831f00260e8c32b47d180621f420dcc7c90e4106de15982b5037206dc4384aed85e21552575c1a705912ba624d88ca95cf05dc4514ae595261892571c503137d2b8633283030d050d161a2866905e61a721a2c2ef05da199a16dc2db0689132e26582e295bf1bdc12d86fc95bb0a1c4334a69815e0c1c156443f8a8629a209ac135087d1e3640a8893073e10c43c64adb88361e4a56cc39f08a1135e27484d70bf115ee1fc817d0af527fe06189fe955f2b4c1f949ff93fe219a546c2ef10b5272636487930cf9100e21883db080526a612384c092930cf41b248b9818616fc45c82b8922302d453b48d38d52234c33a48b3916619322c8c5910aa922ee1cf85b89073138c24e42d1830e127a12dc83904b6011c04c83230586035415a89a10a5a252422e425b808e161c161825b0a8a0b4241cc047058624423ecc3070aa915f62e0857c8dcf069c43f45bf9352219a12dc517036503a6016836c808f03a4161825b008e012c12385bf1391096e07482c306420c8c12d8243118918462f882a48b7f141c0a7855b0a4214942df853b0a7a0e5c2fc45ed857e2a32121c12912a614b415a40e9930603a428b81b306420c8c1c182510bda090c45886b68bdb260c1618aa50b82249c2be42438c9a1a1c121869e8afb0a1c29f8aaf0f6d0c7628381b1107103a64588321064608ec12d824704ae09440a1857d0a2e06cc1288ac5048e096c1d186e7117603a42af8a690a3217b2074cad901d214f428d855a81d311cc16185a50c221f643638ad908ea1b0c3bd842301d20c7435d4ad985861694308858508fa112c19f884c91770afc45d46e78586095c123825b0b4a184437387d98a061f64491457d8a2e06cc56283a30c96191c32481a7096615f42aa84cd09ea0e3c21785ed0b092b3617b82f50ccd2a363dd860c94b30c8c190806d1599163e1ea858e8c070ec430142d38a720b4a163c4b9058d))) (q (ReplayFast.packedGroup 6 0x175e0a38a8686fb089c15e865d01860aec34a870d141219c415b86db0a5e268417284070b3a0ab441a824506f90f76061899f06ee20c406e801f106a101c29783dd0bad20d61a789210bd206c44fb47e990c620d436d82e510ee27943f486ae90ef15bc39d8845044e0aec34a82bd0cba1104227844d088e1c7420d83f50106267c1bb89df108d20d6422822705761a5415e865d0e1a0a3c41a87c513be0efc4f8854d0e3a1e5c220841b13b2267a431c329044d1fa631e87e8908b14cc167c56f0e75089e16782f90d5e0bf439c84e505ca1d5436d4207844e1dea0f3c1e7040d20de1a08764900f069c27286ae8ff3139424e47178e2e1a523fbc035029d1d4e34a87930ea50b3e57382a682231c3403ec539050e0ad416781270646152c2a6807d086a044445d47f5850e049c3af80cb052d1f4605780a90e3a00d432e47858e720c1c3c28a1f0cb91e1639c83070dde00d43c2871c8f270694451478d9216228a3bec791015a197442785750ddd054e1788aed05c6227c0f5857109f1047e1798153023d1dd6474854c8ea7263c35747178e5e0c8412b87170e6d17d60d285f48e2f14642b5873a8e270c8c4d483208c2b068c3c24049893e12740088049036d16662cc8614810f021c49a437b95820dea0ecc0310972076221ec28111b205b629c828102d910162a8854d0a6a27c451543a7941a1d4c16185f2827310f409c4347874e0d1a1edc3dd07b6268c533883886d7101400685110f6e20242ad807902d224020e8c1d106d50b861df82e08d7b1af435041c5838a16ba387c00d13d51c2e29f855a8da706d415b46bd89da2112352c17d033209e40ee4671850e0a3c2eb4099813223c21c4c3890cd90dd60be887f06e9194e12c82450f2d18ee29a84d30a9118d62f385fe8bcb017c2f0c4cd145d1466299888b0ab60c8440a85190f19173e32488b30c89142e0c5882689bf0bec0578122898b11b453544778f061912170c9f106420c8c0a189dc82a70bcc0a981e905c110ee0f982dc881313644fa4405859a08b42ad43b5838200dc4de43a18de61a8448786ce86eb1a84112c18f0d11082e0c7891a83fb1a1c34c853906e907862a685510a7225020b9c53902db152c16682cf0a9a131421a8ad882d714e416681270642152c11281fd0bb1044e056842901f1013e09787a6806f00dc02786ab01861a942ab85e112ce15ac35885870706277c099860b0742152c2a684df080a0782027c0370aae0ed42b58408806f083401b86ad0ad6120c20d86b1082602dc027409787361272027c6a50b0e259c1c1859d009e199c3c9869d04fe0a5c3af82b7012e021c0b4822a809f277c2c386a5029227c4192817303c100de106803702d600dc21d85a2806f15ac20d8483082602dc295823f12ce00dc3a1870f08ee1b2201bc967047e14ac3c98037029219f4338859d0b9e142c1288112806f0a444b3823f0a56210406f80db0e1e272400380850b3a16944f889a10456013c26b82b702da05a401b820a8bc31ab41dac967047e14ac39280c3076914ae0a6880682d708fc19186c50e1205ac260443b8a161b64525878288130c8c0a2814d08121d0c394416b82d6065c4f64409818608fc1dac43b07660ed4204450b8a720a1c3ba443b8266169430583a10a9a152c26b840587b610c420243a18a5614dc21d8404847f08fc190420d806a1aa438d856b0e861c7a104c4d914c105ce453817482d71fe414b808702e5044e50684e10aa2152c08983a1041208340b581e688ef18d43af4231833a285a039c47703b50126145830e806b00d402480730e821c5c19181490d0208c419086e11312094407f4073809200d442786810e2e01cc19186e1028a0c8428580fe8ba726bc35a4561923e17ca25bc0951039012642780488763000c2f0427d8d5a270437c404984fa168c13e8049130a1c2411886d907620c8213ec5670093012413e82d90d9509f602484b70ad60c8c0a2827c896f0b64362427d86420b6435e827d0d9109a604d880a82bb0a243ab404980920574389867f05de08c436f415d85220574338832300e6051433587d106890576177807302b9091e3dd87b080930124123804900e714e41438072848f1c4c118c287056a0acc1478323064202ec06a8227029a11742d285b303560b3c08184b7086a0faa039c28f056a0acc16782cd06420b0c2a580bb044e05b426281fd0ba501260ae804900e61334118867f06421ccc38582510fdd08c611887090c760ef4032832306420b0c2a882470a9508c62b5832306420b0c2a8854b028a0534224852d0a6a0acc1138797046229e2123c145089214b429a88890f2d057636f86d30db20c8c190814504fa288a039c04900e6190433f83bd064208ec399815d0e1501ce03985a30e120c8c19081450ca501ce2b580730ce2091c19140738ad615841918321058605140a6823b0bca24341c1831913be095c13481e1034e01cc41b821b03de0e3a0aec25104ae1acc0ae81a70ef9194e2858a8a8bcb0b0c1288753141a08fc53c4049809219fc3388323125215ac123c3210cfa091c329404995060b740248a7b0ffe07bc2f2838f07220c8c19082c3028a2774312856b1205012601a8323064205140a680490d6616f4352827d86320b0c4ee4049847e094413e8753058628344a28049009d1f46190850b8ea6) (q (ReplayFast.packedGroup 6 0xb7430681f502921afc3d2401986f218bc23c80990c72000c00a837900a6017402d801b0f4618bc089861f018614441bc805300ba016c00d87a3003218bc00180150226187c04c8639018602cc06a810d0c6618b43c1885b008205f415d88cd0c4e190c23d88670b7e0ae4465839901be079c0e640198c5e026431c8003002a0de4029805d00b6006c3d181130c3e284c001860d00b6014c02e80990c72000c00a837900361e8c089861f0186006431989f10a9a152c22784e50f521eb431383e30266021404887570512281a099c0c30c66296c1ee40d580060b94288879e81670354059411382ca0af408940d58ade0de2059c88b0c85010602e8053000611840b0878309be084c47380408133014c02e805b00361e8c1bc841b0829006e1bc801b002e0f7c1518639013200d431184230822120c167864281330de431780030132183417d80b3010615d4156864102fa15dc202849e8167000c1bc82a30c72006c00b80b30e0e17da059c62f06f20a8c31c801b002e15d4320841901320de43198513054618e42398559016618c421080170aee18fc28187cb0c7902ce1bc857713f218fa04cc379054618e400180d50c3e016c029805d013218b41ef810d0166025420a84210c620ddc17282a9055a0aec0be8627133e20c405d80250c66081c0e483650676282206ac015002e108c0b282bd01ed0266151863906f2006c00b81e311c211cc04c8423082102661bc82a303c6238438586390032005431980030c3e025414780d5084218c43db8099045e25a43d4860b0f5a04cc4cf862683c718e400185f709060ec204cc09508720a3c14386330a221c2c470880903c602ec4b484c70c12181c3b2859f0896026206ac01b002e227420880d50c850a8e00183d5054618bc17282fd05f61e7c32087c50c190a8e1ea8379002a000c00b80350c460a8c306898b02b60c0c0778629057e23ec31342a386f20f5401a8623054619042238631089a0ce442642a38032005400b83050c520c8419188fb047604fc31382bf03a60a8c07743d587be000c1ea87a10fee12dc320800306f2159c2fb44b780060f543d08035096e18344c58379088e1ecc31844b786f2111c5148630888f00d4311801b002a18cc001842d088e1834170844d0c7e225c1e689ac888f188c00a8003002e262c40043d586f2000c1ea856f0bed0f561bc85750c8215dc31f89f906f2000c25b860d0522111c30f80c30aea190429985770c7e16d40ed847507aa101c31f85bf0c6613fc2818560896f12dc311837902ca005400b82bd01de020c40e8478896f0de425b84798aea1902223c159002a000c00b862b15aa0af40774069838e01a40e4440589b218fa1dac0251049081e012891b104a081c0e443998c6620421bec49f002212721bcc0030c490dae16088af0c4d0b3e00187f70c39011602e800305ee1e1c16e8a8315021d9c2f540018e5e0004377857500021bbc39780450e7213643978001059e1bba1b3c3e313e21d743af809d011610140c4844f0ead0b3e40a82ce8467024c26984e3010e0a5c14e8283033a1d5c113c447112105761f0853082a714fc1b5410f80ce0d9a06bc2310be5035623988e080eb13343b14023861a018c08287dc80030004363870d14e1000639780230dde000438e8035029e1cec06a85670e71000606a873900461bbc39780010ae21abc3a18736800301d406b800101aa1ce417880230dde19743d280350e3a1e3422f82a115da228c2b384f502a61ffc0f581370636015c11987c081af000406a87390046119c3c288d115d9035600080d70cf60bbc01186ef0fa20ab406a871d02ba035c33d872f02fa1d4c0878ab70df61abc272884a81ab057406b867b0e5e000406a87530f05057600080d70cf60bbc01186ef0fa2151432e80350e3a1e0c42d87a505920ed428c873a81af008c37780d70e2d044622683b8821708fc42f40d780461bbc06b871d006a113432e82bf0772154404188070555035e01186ef0e5e0354427865c81ab10a407a407580021e4c4ca400180461bbc36d81110e721cbc03a871d006a00042b3873a80eb008c37781110e720a1c03a87d1015a19ec32e88670efa1c9a03ac0230dde044439c82870f221c9c3c788670cb9008e39780230aea1ce2011c023008b15dc39b4023821619ec11382bd0cba0574061872715b61c7415d869502c2011442285b500ea1d3406a825900460734070817d0106042c33d82fb0559035638684f70b3a0c741674075844e0af432e80bb05761a5418f870d01aa035c03a85d512a101d638e822705761a5415e865d0e1a096403781e50a4e138426886af00ea054422083ef0abe256c3ab415d808a042c11382bb0d2a0af40ae865c83cf01b44a8415d863e1c3415a82b90362280406f895104b201bc4f34045821619ec11382bb0d2a0af432e870d017e01143938adb108a15bc38e85b50e76254c445855b056a02e43a6847909fe0572022c227057a19740258083008a0a2c433404b817e036c0958744808b089c15d8695057a197414780450096042c33d82fb10760ab4270824d0b0615040be85270ba217fc48d83c906f20e640f3410b844e0aec34a8517057a197438687e906b21c9c06184b70e3a0f7404180850122175c338837d0db6050417280df055a0074012817d0df6109c25f810b151d) (ReplayFast.packedGroup 6 0x1ab4270810b0cb61c2440a854b0e6a14e429a85370db2127424f85510f0600441cd871b041a1d5c3768703002d083e1ad80030d5a1cc4270870903b3127424f8551077e1efc008844d0c1d042e00186ad09ca004c362810b015a1c6c0548679089a0762085c6ad00061394085420582c62902085c0130d8a042c15f82d683b31544001410b80261b140ec867902161bb415e80030d5a1394001854b0a721b640eec2e50551042e34986ad00061c24085844f09d1076634981d915861bb20ecc0130d8a047c356800305f62aac2b6817d0e621384126854b0a721b6410281df1199047e39a80030a661f1c356407584c60d641078105023d000e03a869300061bb439985bb0f3a039e31288130195000e00186c50e66039c356831f00ea1f6c00186c503b21ccc07386ad060a02b43e9862483b31c6c01a80750e662bbc39a856515460c820bbc1770009039e207807580061b1452580e700061b1439982bf055602b403a86ed01a62bbc39a81d9060a1ab43a1898483b3000c24c86c4836f168c32d412992522102075c41d0265039e31280750dda196c01a871b00061b1439981a314d2196c33c8075109e1bb203ac0030d8a1ccc08d86248007000c0094045805603da009c8990d59000e0098733000603ac3768573008a1a4c03a86550602155427a838f04ce15cc1808555099a011434982c104d6274c41183f101ce10ac0ee81d30c4a010409440eb80061ccc00980750cb61e7407586790cb6024c37685730e621954384827f00c2140c493829b0db2017c266819d0a42147c03881b68317221c2e640ef81c203740a3887081d71ccc00180130dda15cc39880451256133424f819d0312189405a86d91296249c3db8511037602ec2e340758dda15cc022869304d61e7413b8573008a1a4c36c853f09da0c04140826b0ec205f410d81df05990116398892f0ad21cd4022881300b5011618086550aa9004e0018733008a004a027ca990cf1004e349801313061cc2009c013099a13c4346849e80271a4c02786ad002603ba027c693009e03ac36c807501df159439a40eb8546017a03ac55703b203aa027c709009e29fc075404f8d5a0924285401383160c7c2ab8013105a196c36c8a89098a19e2022c31f00061ccc02280ef0d5a09f433c833b0026196c03a804f0f0d0cee28b898484fb0c7c13e8565002509f607786ad0cb6024c4dd40ef89e209bc077805f0caa09de259826783421892077c0ef0cf2145c36c898503b30c7c00989130cb503be278892a81d724ac33c404f8e12213c19d867905ee1b62022c0030e66011402786ad0e6224ac33c87090e21013e5168730808b1cc402784cd03ee13d43de849d06662a6c41140238502028c050808f11fe23dc16a4003915e1a4c1aa8733008a1bb42dd85690f3a1c6c01185030e161b64175874f00061bb416080eb00560c341988159116219e2001c5bb0a061c2c36c82eb0e3608ec13b82670a4213342aa8003088221a433c40eb8dda0b040e9817d0536020c05086791006038e54f80ee80471d3c011404f945a1ab2011c6ed05821c6c1d181d90df20ce402786d905d609f413581d301d600ac071802284fb1ab426e827c81d70ce416081d3003a00ac1b2830d06920cc416f815901d60f4c33c841109de1c92027c94b150a238428886ad009e09ac0e9801d06ca0da420083bb878e1dea1d1c27f10310116399871b0746262451686ad07761b643b587610e1201121ddc8b1094902f605e80dc8763293441043a98692044c3a48728873309dc44d432b83d602d408441798dba1bc41cc84cd0f6205dc0bc817b01960b7424f830d06560ca455381d503a600bc0204399899a127c0be82a706520aec1cc87690d2d0e6635887ff0009008e18688748007000c011411f8006047a0e1c00303850de600183ba809b000c02642138006084a1b5c0030b8504c6001813086b3000c23842638006098a096c00302590d5e00183bc84cb000c132430d80060c32031c00300c50d4e2268550867714ac19d42d38a72152c3e182d3086a135a19dc281052a061414b8967047e1c3a002c003000900063eb800083b30764000431b91720002167c5ef00010b1e42b800085471f9c0004213902e00020f3c2c70001078e3fd8000837f28f400041338f960002094c1bf0001044e1a9800081ab145400040cb892e0002059c4b90001026625a800080bb12c4000405b892a0002029c4a706b1010625384bc8037129c1ab4019874a0ea41f8401785ca1ee2001c003003218ac3198a70802b110c2af40038c5e0064315827f06f200540018017052e020c029860d02c2006c020861c803718bc0018379003218ac13f829700a61834041801b0c3e017420d805a80bb000c04180530c1a006c30f841500b72a7431c401b8852006a029c08300ba016c0298015002e028404987a30c4610a43da404581961e9c094832280830b64311836b01dd006e00a80170fd90066029805d00b6006c3d183790082188c21480ad002a005c078881b0031010600c80990c72014c02e805b00062b74316804105de02ca020c37900a6017402d801b0f46006404c863901862b74316804100060114059c84f0c19011632080d3063e014c02e805b0f46000c53b885b0f4a0b2431480370f92190a020c0d3063e017402d800305e2159c18d804511ae))))) (q (q (q (ReplayFast.packedGroup 6 0x42c4d14451821616e2060c10b0181111e08589b68203042c080443582162542216c10b08a110a6085893e884f042c3cb438182160e02211c10b0b191086085859e883f042c2fc441d8216169220dc10b0b39014608580508833042c2f94415821616220f6c10b11f106ae085876c8233042c4384029821600a202cc0a90822046402c86890f4202d419386ce80b3046405484110f42069418181ab099a07b426c86f300b215520f6c3030f42069413c81ec835702a408c84110f4206ac37980b50d9e14e40e081670522127c24e895700220c3a0d5c0a90232193c20883030f42070405a86cf034a059c041829100b20a1c14781ab0dea14fc38588e10f6e08bc4338abd124606ec2e48968835702d436782870382059c2ab896110da032c085849d067e0d040d54119821602a4208830301060f7c1488035029e187c3318167016a193408c84cd082a19842b2865f093a21b41a0833f0bea070414380cb0357127c2c78531033e17140d544158232133405480350c3e02d43aa864c864f0a1c41580ca823302a401a861f016a193420a83270cc2046413788dd0cbd0c9e0d280590fb1046601a80a907be191c20a823b0c3e02d40d28303064e04fc0a8811902f6087a20ac0a9006a187c0d2830303d9104632480350d41103e0b280f2880b0afc4ea4401822628521bcc2cd06f1042e0858212879f095c48d439984c60fd21bcc3cf071d000616683cf0001076626c81d880ab0c7c1bc404d80aa0132102c2c10409058e0b1839887bb098c36a40038926000a0aac15500050f56240800287a7116400143cf88ae000a1e6c455000505960b28002878b106c00143bd891e000a1dbc42300050ece2108002874710b4001439f8922000a1b3c3cf00050d961e6800286b3121400143558906000a19dc48900050b5e2328002859b118c00142b18ad6000a157c4610005056e0ad800282bf057c00142a388ce000a13ec48b000509de2bb800284e7123400142678852000a131c45f0005097e2b38002836f15bc001416182c2000a0d3c57500050646213800282db15c40014117861a0b72085c3b3076e12aa073ca470e3d0186495846f032100de08b86b4804f1fbc36f40138fa60012001c06102da1b14013801300062b9433c4003800605b43628013093e13344be80370d26039c37286d881cf05b436280e70e62004c43f8625036e1f7c13986ec8007009c0b686c5034e004c0be80030db226540854003800600dc34983e3030606544f881a70e4a1c2429c854d089e1d5c14580c70da5069e01b8693036a069c37c80e7002607dc384835f02fa064c36282670cb6009454a826313c212b42ed825f00da03843db808310fe1b62133c027083e2b1c0d3c027006e1a4c20e8267116a1b1405681a684cf00dc349802706b60ff41ef865b036a20cc1a685e90b36098c251849f03920e7400f834284c706540c1822b13420ac20dbc027015e02b40db40b1821a02c2106c19313c5069e3ca8027006e1a4c0da8013094605f44ca820c8217196c01b86930e4a030c52d40e78006039c46e86d881cf042c376816d0d8a00dc349801305f218940f588cd01ce1cd20b6c037115e1a4a085c03713061a4a013c71b0006042c36c8013004e11342524027804e1cc445680028217000c29c8747004f009c33c871b006e1a4c001870902161b6429c854d058611244ab83e3105e1d5c0c1897907c2128a094c1af0bd20f12013c0030e36113401388930e69009e38d8129000611340b6835b006e1a4c38483b9112e1544161854d013e02341ce85350b3e1d5c24d85970ada1bb42fd8027035a07220b6c00311421be2094c003089a00d437688930251013e136826100c500de01b86c5009e19e4001816d0db21c2414085390a960a5c27184d3013a022c3b089f1152100de00980370dda189415d82f9121505b600980370dda09ac1738625034207ac466821b0e6a1d44001404f802604340278013006e1bb417f816d0d8a0aec157416d800605b432d810d0e1210f20b6c013006e1bb40868803156e1b1425286d902da020c3b5416d8502000c29c801305fe1f0c2208592806f05b40858003006e1cc438482e10cf1029e22688ac806f05b401b865b0026000c13186c5034e265455b82010e3619e451486f8801b1d7c0c4800d07c60d9c053855108920dea131c00302da1c241b3810b0cf105b600186d90a7200dc32d870902da0afc3fa86c4841b1edc36c416d80061b6401b865b00261c24106810d156e1b14477816c841f12ec51f420d80061b6401b865b041a19e43e2871b041e0a04131420f8db2000c33c87c50e3600dc32d89f10a7215342a5839f041a1c241f185f3041e098e4ea86c4841f19e414b8295011608c2106c267002500de0098267006a1c6c2d180370d8a04340018709021610f436c410b94de004a01bca390027000c35680130f921cd2009c10b0cb6004c37680030d5a139424f818f006e1a4a094c56d0e69047e2268a3a8027047c2b68012802f0e4c1a186350791004e312800300261b1439886ad09c2005c37c82630d26292c0948679041e21b438d412980261b1413186931496000c35684e10216196c08681290dda2144172820c84c71ab4085865b049a082a107c0030f0608363aa86d8802f000c39886ad09c2233c10786790e62000c00986c502ce) (ReplayFast.packedGroup 6 0x1d9413f81b311d2031c454869c836714d429b8418833f0f64078c83903f1031e0638683005a03c41f3815d889212744178547095607e2078c0c70d0600b416187fd112e003c0b780790569031e01680c70d42104407882e1089a1ac444b8333159600c41d1849481e3104415f81c10522020c30883450d3e0a1c29c8774818f0aec0e0802d0106031c33385f110f5031e15d802d0106077422681e0818b057424e402d895a129401680c50d620a4416181c10f52059c1f183191406106424f83410b5a067a016c02d0d62031606282b10d6903162528814805b00b420884a5102a02060db86b4805b12943418a3b089a199c2248441002a15140ad886d1542280c496899b0d460f841d183e308321224254802d0eaa1a7a016c3810c3210642d086670d3a02a43518517068a047407d8105010202dc06280c701e603c4247834d057a00b429088330d42088c0d9847e894b136425244ad8eba1a72255c28b1285129e13b86a0894b16f41ef84a7029e129435044a98a5e0a24145883707d9129e069841109b2129613b86b0872f0e741cb83688933099c4ec43bf877e27c450c89df08310d7628189cf093a0d7428f4497878a0fc2243c16d0d6111de12f86b482ef05dc3c1445383220fd2085c89312c6042a207c45b07e10f46133840e809b0f44026423d897608f2107c26f041d10d64c78740881b25c44ac83a78842282a11ec031074608f20ffc53f131903e60b2826701f103de01883a301ed075e1318554837306e41d341cf9206113433e40ed839e075a023c0130c8a030c4ff85bf057212a4109401381a6011c33481ff081a19b40098665057e00140d187bb157e25fc335846f0a7e0a1c0934013881a19b4023866903fe10d4076801311f6199a21ac0d3015a053a206c1a703fd10161d188de83ff19fc29980d3090e19b440f82770cf9011e4578665008e19fc0ff8205892619b20ffc2c102ca07fc13f829701062264333805504d60b9c33a833104ce081418641ff84fe19ac3b0876b0eaa20240ff8152808f011c1f2c16d0cf9011e06980470cea0f7413381a70cda1d0c33385e50cda19ac1c1847911c1011e0698047034e19b203ac67d0d6201d436e43b588ee195a1b0c7990c9e0aec323429f85e20bf4367429d806210ac07c425590421b7a126c615000908ce39e83070d9107ce13383f481bb09544c9406781b6019c06e41ab86660ce43918267055e27ca0b8c0c3017e114c20a416f8c7606042718419091205c40b788da82e31d940c18289035a05c20c0c63b13361274417833f091105ce5498004813f060435a409d84620a72006c00d0cc6024c14b852d0466152a006c0d313e21d743af809d011606241f181ab0019001e003809f0dea0aec20682f905ca1ad4370882901fb09dc39f409f863e001c07e809f02e607cc3704007813e198c3a083e50dea10143a080fd0e460a7c396809f0cc60f9437a800702921a041268add0dc1001e3a080fd0e46098c04f866307ca1bd414f872d13122b743708aed099a030c06d808301be1b9c156806b000e1ad40be825111c612841b083b4853f03f43918741086a098c1e283f507e20a7c38a4435813e198c1f286f5081a1016183884f0d010f9615d82fd081907ce07e872303e61a04126ca4f0f0507ce04f8663109e1bd20f3c3c507e905ce14381e702e504260f9810883cf213c33140fd813e198c01a86f501fa069c3a040fd813e198c01a86f5057603f43408095089a1f1451d86e109ca174a07ec2fb0576103204fc4990e0200c42028723057e027c1998435092a1cfc126868103ce11343a0849701fa129437a424d815209320f3c4990e0200c404f8333086a125439f84050e460d0419f83e5010617dc42983eb02ce1cb423281e687cb126438084350062027c19984950e7e0afc07c81650dea0f943a080fd094b0c143a186b4892b12ec1b28372886b12641d1870087cb154427284d90d6a080439f409f89321c0424e83e5013e1a021f2cab70d6a13943a0830701f9027e2028723057e12941f483ef07ae0f6404183e5013e05f415284950d6a0804182873f086a1d0224ac4e709aa1252252c4050e4611343a080fd060a2aec4c44499880a1c8c24c874101fa0c1435a886d09ba261a24cc4050e460ce444b844d0d022adc3fc86b4892f0bf407e4495830e1222202ca4f080910d655b82f90d020b8437a41b9958206e21dac4a1002e149a1b8c15f00c509360ad80f8801713740c7824d039a1284293806b00160d8400b424b8a7e207a11ec36506e104660da8025076a2a54476818d047a092c08c407b84620a14298807b052d035606a8528880311cc20043438686179c20c412b815a1f4a085c88b06420c8c218812b04aa109a033c0670869035e08580d6841b042c1064493821629c2006c10b0019076608581d881df042c0774233821608ca248c10b0e250b8608582e08093042c024407d821601f2169c10b05a50f6e08583da86f7042c1bd43a782160e9a247c10b0ca505ce0858172887b042c21e416b821605aa246c10b12dd07e608581f88917042c26b448982161d5a242c10b0e211176085845c8907042c26044818216144a23cc10b14b111c608585d888df042c55c446782162a92232c10b0b1d118e0858a3488c3042c533445f8216278a22cc10b13b9115e0858a0888ab)) (q (ReplayFast.packedGroup 6 0x426138802c81cb0bfc016406d85e600b2028c3030059007e17c802c80131c7c004801f0e7a0144378803b0d2e263c016807d0dba073c5648055905e044404682c302dd014632f873d00761a5c4c7802d05f20af44b9401f8e3e069c4c487f70de1002638f80090e7a00d40d386f080131c7c01d8697003e00240cf833902b9002601d869700aa06d410c874b10560ae414484af018602fc1a684770bd208a411580350e9a0024036805080ab06d43a5805501ca01a4465817114b503960da8219031a05fc11585e9057212bc061834c80ab046452d401f8e3e00d4378803b0d2e034c02a867d02c2007c2208151120600b401d898f0d2d007e01d86970e3e034c07286fd003e0ea439480fb8766033a072c03b0d2e067c38f40218112220a00fc0c310ce2254144828b069e00842f48885003e08aa02ac71f012a044201dc0550cbe03940c2873d00761b2417880fa8077061439e803b0cfa124c08488b10e3d042637880e505d60b2c0bc81090aa906160c281970d9106163d880550cbe0afc0d182ab030a015432f803b0cfa02b41a9871e830b015432f81970d9206141bf80e4832f124c378841100aa197c01d867d0eba22c4041871f112611040f94055807619f402a873d032e1b2404981e900f6205422f828509c6134c11380d683d3065c364849308221bc20cbc03b0cfa065c42786f0832f039415d83b082371f7c016405580aa1bc401d867d02362894364418589ca00b2072c0e5030a1b2415d824705f200b436e811b121e1cf20c2c6dd030a039401d867d03d2020c049865f058224141e841858dba1c7c072803b0cfa069c3e2873c822b0d0424440fb857e091a072c0e50e3e1bc43fb89890de21b740e080fa81cb0454072865e822b1bc424986c90dba070413380ad07ea098c07dc16b0e79039637880558b2a00ee08680e50cbe00ec02a86f1092600d4364871f01f62a341198605121e1b7202ac055022a1b2202ac0f300aa1c7c072865f055e1d7404181fe80ab058402a81b90059045617d80fb848e00ee12682bb0d92039432f803b05b21c7a01dc0fb049a0ba4194832f0f620b7454182df022a10ec0f8899d020a020c031846b007503ee12681a701f6020c08ac24d05761d7436440fb849a0aec36486dd0e7a09fc072865f01f600b414a876b05a606140cb811483ff2a7423c40fb849a0aec36482ff055e058408e80fb03fd11e60f3872883ff07fc208c1b70e7d093637884930d92039432f80350e3e093424986c9021a08cc30282ef08221b72072c0e5057e0b0422dc6c909261bc20f4c76b0db9039607280a915361b22072c1e90de20394079c1a70e7903960f486f102b203cc22d86c908f200b4071805501ca0f4438f447988b62264364445b83d21bc45268aaa83d3124c0f4845b0d9107a624986c900fa1b7417781e881e7056c07980b70f4e1b2423c8a510dba091c17d807d0de111e63648233048d116e11981e9949a0a9208dc11b0f610426236845b08d20bac0028109071d07560f4802c8083074c0ea8031008108be11785cc827b14ec09e441f87ae283c2d8841e842f2ab433b405180a2085a23bca95001226ca237c41d0c010c16182802c8867097c0d38663082f042c327416b850e0c8c190806d02d50c663d2802c82170c6433085330826042c23c855c882714cc52e851882170c643308413102a14cc170851906420c8c52e814300da042c238441386321f24330441191f60c84143824f849e05aa18cc909029e0f7c0b6865f0a06249c4df864d005a104420781910632276c328410b89a6138c085441185e20bd43258a2d0059103e13181d713a213342768407871e0fa624e8333081d0f5630b82a68043030c4fd802082eb0f4c0ba43bb82fa0ed20bac175059a148a0bac57f054619ca087c321049e2834237841d13e2122c0ba841e80df01bc0874381874606441c043a58d72139440a86cd05621d0c3644391835e23020cfc339105e067c1f443818d8200d43254371804a055c1dd83688303152429b818086030c04016434592262872173c2e706021b7a18cc657078a196203fc07f080d096e1eb844507d105de0aa8370818f137428f4081878e149a016c02d0d4202040bb86b1005a1a840d380c682ef00b4253414b84ce2b1a063c9d70d65028e13f807b8a66205426984e3052a224c03d8433083100b605186b3005a1aa406383190d3e05dc0a540c781461acc33389f107c6031c35a85330642224c28c832314ba113c0368143084d031e05186b30cce0b842d540a38146031c12d8476818f1ac405183df006a053c06340a3890e1aa41a28553014613241a2c3190d3e131433384850d3a098c5764319863201f4359429d815a0afc14e4319890e097c35a81dd8a7e248c10941358c761524271841e81470c6405186490d3e07742aa81350d5611dc32480c3034e05b435086b109f2161c1c887450b7e0ae423a847b045e161209ac3190d3e028c32481dd0aaa04d424b83a514e90c66051864906321a7456e86ab068a078435a43458ad21a844278667015e1f642b287f28633028c324828709261a842b486b510ce1aac0f0c3c5082d04d61e283d5026a104a0eecac5144a2b320a5c4930d39031e2b286b48147028c24c875c81471a7405681f2805b052c063869d005a1124454402d805a031c34e808f0146) (q (ReplayFast.packedGroup 6 0x3b207ec0070d9a03fc3a08517081215e40cc80fc81ff04ac071c00709261b3205ac0b5001d00ae186802b01c503f616080070d9a17340d482190bed00f600386cd033207a4131817d01fa00f41378123024207cc09840fd94ca018204fc741000e1b340068409001e10f40cc838a806f0abc0074007806e001c0954055810602bc41f8149001d001e01b8055000e06d434d40558a2e262201bc0070d361d0404f86f5131e01f4370817f006e1c8c19780070d36263c133818c806f001c34d8741013e1bd403e86e1131e0154226803680ab001c34d8741013e1bd403e86e1131e015401b409f8e82027c07f84d901f903fe07f870110da1c8a04fc0070d361d0404f874103021cfc3318a030302001c34d80ff0e02009439f84d913360ccc19e818f010602bc418883f001e02fc05d814701de09140e5418f89b21dfc1fc4181800e1a6c1818663013f263c04f40ff8302001c34d80ff086a04ae0d386f481ff1bd40d380fe813f007c04f40ff803e1d040c7812b013e1c8c003869b0cc60c0c39f81cd01fe003c22682ed02b9073639180070d361b840a887c502c30584007412b831e1d0400f85f70256198c181873f09b2071e0c88a2e831f11043a0835b031e003c0e381d90e7d071e00f81c6831f007c07f86e10a72063c0e3c3030cc6027e15e809e831f22fc39f4181831e001c34d8181036b260c39f41b1859a0a220c0c1810e46001c34d816d0e8201f437080ff001e113402a418f800e1a6c124818f03021c8c1ad898f038e209c0e687410362261c4d3818f006a13744df84a100d611fc1a085988303001c34d81810cc60c0c39f88f30302198c181873f000e1a6c3c4802d805a003a0c0c0ad085606040c681ff0e810636056807d0dc2062e114817f055205f449283088303001c34d88f30e7e263c195415d89b211340c041278cc21cac56e86de81931dcc50e400f842a003a03dc23903a50116186832d0f4e02dc0224065845e062a024c28100f5011613382c10089003e33680490d02003c3e4867f04262b8c1f24049801e19b415887430cf9003e3368127019219fc007817f02b9003e00780c9040219fa007c0c90cfe003c26c867d099a049c4e2866d00fa0b243358111008f046c002400f824e2714064867f0522084c24f875502fa19ac0da8645000a059c007868104660b241ab81c100ca0122007c00f0cea032433f849d066614cc2a48441092e011c33b40c9842615141898205031a19f406489270cd508162a2800f06260f74109805f0cd605b4493867c8403049c0078675042602b40da85ed02fa1994251835f066626d433741b5824e003c33a866d0452057603e866a825f0e6c21640c9830a097c0644127840a19a2064c67d001e19d4109868105a6273c1e28191042d0296201842d072a0d8a03cc08307ce0a94009c17d151d003e109800f0cfe085433683df0fee0c42007c013001e152c29682951582154422482310365004e334800f042a19b401a864500f219dc0298013014a15442a582c3089214b429a80c9074e203c05b882b0cca0afc11e80f70cfa04fc22c8324814b085433683df0fee003c3378aad143622542a8854b058604bc2248535074d01e633482150cda003c3aa866b006a19141db80790e321994539874302ba19f203cc47306aa222c340400f824e003c4548668801f049c10a866d006a191414884e50a9a225c29685370a6a0ee41ce8423001e16a426c80a50cfa01e415b88a1036a19bc100866482bb085433683df0fee0ac4340412789ca151c0ae866b088611244ab81270a5e0a341a7834111ea0fb21a7c4430892134c2444127842a19b4093845082bb151c10a866d006a19140ae866511d629cc334415d87be1fdc3a584490886130c210861309b20574574850e842b069c33f8215102a069c33f827709b219f2184c2a107ed08ae15d822a86070c0c0b6874106a61a6c184803502921c8c340834f0d9a263c016435382da1d0418180070d9a09dc37a8149069f1a0421e86e1144e03fa05ec0850179072e003869b08ae072a197c2c904e90cae0b68740861309dc37a430384ee0c8c37a40cf8036033a064c0c905690bfe33080350e410be632880350ded0bd601d869685e70ce40fc42ed87b202341f542eb82fe007c36742e982fe0a9a173c38d04d909d613a800483ff07fc00242dd83e20e3a16cc1f7000901663e280590cd905ce19c837082df05bc002402d82e600b2169c40f00590b1e173802c841f083c01642b98dce00b2155c91100590a264e8802c825704ac01641f7865600b2030c0610059039e0fb80e6809f013c0164275921600b2138c2c7005909be42a802c8387070c01641fd83ee07f2136c591005909ae0fb83a084030804016405f80be00b2132c4b3005909861c3802c816b02d4016424d910200b2123c4eb005908ce3ff802c84571f3c0164229932a00b2113c637005904b6096802c84432234016421f84ca00b210dc87f005908663f8802c83ff1f540164039807200b20fac275005907ce130802c808707dc02141ef83de00b20f8c4ed005907ae0f5802c83d30c2401641cf84d600b20d2c1f703e9068e10f802c807b00f401641a189ea00b20cfc21b0059065e110802c831b13c4016418585ea00b20bfc2ed005905c60d0802c82df0694016411984da00b2088c26f0059) (ReplayFast.packedGroup 6 0x116c24986b70303249c554414b80c207a44e1826c80ab052c0c08055000202bc0e981f307f20b6c2aa40558302052c00081c703e20154131823b07e907c60b689830df9071e0e38305000208fc0eb80e7071d075e0f881d6847f00041318385135608ee133884f0215071e190816d04a20bd202ac0ad00aa042a0c0c14b030200040b6803b038e2b8c10941c784c6064418285e103ad06060a580010302075c2668263038d08a6057857b055906060c0810b060a074c3c580fc8303000421580ad0731052e000823f0d32052c37f826111f6099439580ad030208ec11486de847714fc2ad832109f608ec12b873d06ca091c29488bd0131099647d82290dbe23843728400845324e411442618296000437f81910cc2213c10f4047899a011a10fc0af043d097e49c82ac829708fc34c814b0cc2009446a8001109e00b20a5c35b0296000212ec3f9049f2b4c091423f847e00040a58001047e0c8c09f8661029200dc05781e707f22b4c0918011024d08fe11f80008487004429e423f864608fc0578191043d08fe09f8149053a198211cc095023d08de36785390a9d08be29f82d50b161572113c6f102da1bca0d2c8670a5a207a0bdc2e305be08dc265822702f60692113c22705c5078e23980b703c505c60698273067605c416786ea845b08042aa40d582aa057c06a421f806e0fd210cc061006e0fca10bc23b1465006600c89aa842b07a42aa4205804a216441f407787221192017c02f06ce00e403b411d820e01b40fb87a0821b0d2408987490dd500a6049802880870434021403f821a00fa007c11d001d0146028800e83d307a4007415582aa003a0afc15f001d0806151800e83ff0b5c00741fd87a6003a01cc039001d05660ac800e83e711b400741d585ee003a0e9c307001d073617d800e815302a40074107820e003a082c105001d072e2ab8578800f158c00341c386b2001a0dbc1b7000d06ee18a8006836b0c5c00341b1803e21720bbc5330ab505d618087ea80031fdc000416f80021ba20b4c69900fa1a1a0b3c26707f5053e1168900829b05dc0074027804e003a073c469051102ae1e786fe813b07040b3849f06fa0c3a038c071000d021e1ab800680db01b4007401185de003a000c31f00221d0c000407183aa1f8a008c011031d00060388721000204aa038c31f0022063c03888dd0dad01c618f818f05c2234a008c0ed000300443e4800080230c7c00085450aae15e428b81b50299000600080110d820c7c390816d145a063a008c72103961b5c178816f0d1e0eb4085816d063e0004073818f09ba0c942908ae30a0e117424185c100220b440dd401185661a2c4d04001863e1c840b6818f000205bc34781cb0dae061404e800f0156021c36083ad120e042c1308149134a0c9421780710a3614742ad813d0a5a0acc15a849f093a02ec0b4801108c2005a043c09d001e0a4418f872102da063c043814e8157072c36b8721030a06c204ec1cb14d9000600081cd029e072c36b809d0d8205bc34782b90556295204ec001029e1c841488805013a003c043c175010d027639081cb0dae05bc347814f03a602ac11d81f3030a09bc4d281c30106021e2488087013907ce0c282e683a70a440a7823b03961b5c390837907ba09940ba85dc839b1c8418f816d01cd000639081cb0dae0c7c0b6818f039a1b042938525099a140c51681850001073618f872102da063c0b7868f03961b5c1788527099a13742aa890706f20a8c1304001800215520b7c72104ba2014005816f0e42072c36b814f04ba034c0e0831f05922afa0e5c14f0e42201429f81cb1246252c2be849083971c841218320829b1b5c29f854d0882053c069814d103605420a6c14f063e155c2a285790a2e0c8c209814d028a11c419041b5863e063c1588007029e297c427800e83570d54003418184ce0602091c123001d01d6108877300e9035610f80d500c5063e004845a826304c4007418d85fe1bca0c0c3cd07e905d604a80930d8105c6151800f08822844219415b91321ae20a3c689006a1a3a090c009024104c6086817482431b2439e88ab0e3d043e1d286ca80270fe41568333002502be057800e82070a1c23e86070b66108408184c705a903f607e868905ca1a1c17e86990a721f1c00f40fd81fa1a1c178869902fe039408740fd81fa1a3c09083c504ce1a4456e8646824303f43478121073202b4323884f021d04ae12f80068243043c34c82e102d5043e00782fb0d120c1c34c89b115c203fe1438829049e0c8207ec0ff060a2b840bf80fd0d3103fe07f83df0fee001c087825f0d31043e2a2810f001e0bbc0fe410f889a1f8207fc68905fa0bec1728699001e03f63e2868681db0ac400340e5847e0c8c4278143021d038e1388004815705c4002409f82b6003a032c705001d0186055800e807b0394007402986ee0194077800d80d600a2003c00d0cc6001c04f80350f39001e00386cd04fe0a5c14a80070d9a064c34d8723013e038c00686630106024c007803d0322270c030409f801a198c181809f0e7d038e006866306061cfc26e80070ec61b32006c0070d9a0034457869a801b001c36680ff0e820704006800f01da1c040d58a0305ea09dc07186f481db001c36680ff0e820034007815b038200c41d180fd05ea12ec13f82950eba1ddc0be80830222)))) (q (q (ReplayFast.packedGroup 6 0x1bcc01d84e50bbe09ac04e84410886280c199834107ce003437580c303b6012c03383a7010f1404120400d8dc607040d583b3000e000c0e8813f021a036c0708505017e0032003c1ab07820d9c28f84fb010e001a04ec5df09ca0c2c24e849f0c7615241a081870a6e1222046c0dd0155022e04580130016099c07a815a80f706ec003823500f5022e0b7800b002604ac07686f3007627e444c86e30d7200b422689e4802702ac0058013120e022c046864f01ee136414887a1013a0a2c05d82b4811b002c0e0879913a9004e35c80710025022e0b7800b01da00ec0538013801603b4009803a805b070404f80a90f321012009c4d90eaa0192005c00b020a002c344802d002501c63ae80e90ebe022c11889f107c61062016c0ed05c20bd2005c013001600b4038884f027101c6009800b005a01c407c898f011903e6427807d0c9902360bf832e80e322bc427864a805b04ac005802d130603b439e402d805a099c005807101da044c07c898f0119044e0568267041103a6227861a811b02b40c540718016260c076845a80d7050c191402d805a002c0768983001100b60b78013025600b403586ca805b03b40b7844d031e22840ec400b8156004c03880ed0de21364327808d005a002c3aa82eb05920f52046c44d012a230c07b4071802600b403880ad01da1bc40468441140a059a046ca4309b20dd411b4071802600b40b780ed0de2290c26c89f9044a1b8c04680e907820d9c26c844d0f8a1b3c1758071093a152431d852700c60cfc29b8125091d02362268853011a0572074c6eb0dc60e8c22687c50d9e0bac038849d0a920ccc19f81b30b420d34419811302ea03a2050c09310dd00b601680aa80d70284437402d8d720efc07b401380261a24035864709261a140a380af01fa223a009c06b002600b4124898f0272124c01a816f006e04d40b686cb015e082c22986fe826b00b40358013131e04e401a812b00161cf2016c02d015704ac379402d931e004e076806b002604d4095802d092604e40b780370e7a1b2c02880af07ea0ab40c8817d015504e62198660805b01ac009813502de00b4457845b09b21d542e54135806a04d4076865e826b0f7c01a8433031a13643aa85ce802704ac37980ed00d61bc44f486b900a204d40b78037015e004a09ac6b900a213641ef85510882290c0be813502aa057c03180710d9e0164156413587120542035c06b020a03b4095813500d623cc39e413580d60414457806b02561b2c02880a904bd0416095869880d701ac44c898f0d0a02a407e89910edd037619c87f880d701ac0b7806f84ce086410f833301da280c22d406b80de0f7c03580ed031e1f342a280dd093e05f409a816881bb1a1405ac409031206742a8854b089214d41bd406b81da0f7c037818f020a01ac05a407f80a201fa035c09f074602a4521817d00a20d6c26c82570a4e0f0409a806b08820344007406b84ae13642938521093a18ec2a4833f0a5a14dc4ba84210bfa184c1e4847f00d6037209ac0a9043502d61ef818f115e290c3d584d90eaa02d44e5410589b204140548a4302fa27e43aa821b0da101fe038807f00c5041645789f90d7501be344898f020a03dc04f86b900a202a426c854b0aa214e422086cf024601c403f806e820b1a244f480f781da1bc2068c13900050336057821f006e0fe40c8824e818f019c4a980da812f053c117407f836a01b408282de80df00e4031405380fe1a14063892300761b2c02986bb069605dc2ae85090a1a025c037832301a1031e03f868502da031a03fc9230d9205b436581770aba1424286847308ea025c06686bb0696219440681af067a11841ed807f0a6103360b686cb06ca0334068c2770d7103361c088a50bf6257c001809f0c95025e23d84750a86107427180970269014e1fe80530d0a08f4063c9230075010e3958165074600c407b80b701a2225409d834900060dbc1e081b70166140c0634041876e059415f803101ee032c066836b008206f4031836702c6010c1a383ab0816000a0bac3b7038626020acc0a90549054e01280bb017e030c0e482071292115a07cc07d0db9011637584930d8500ae1728a62804f0154015875f04fe1bcc0cc86ff052e020c022872101f219840498153004d05160ba8039061a09ea07cc6ff0de60b0401880f8808b020c46c80a10cc20564160840480570154379804504d20ce440586610946020c0508293058206640ac8175039e0cc40a9802b0dbd011613f8295028a0d6c39080450cc2066402a86f3052e020c049817500c1051639080450cc22a74395404580aa1bcc160827f0eba1ddc14a81cf02a61b7c1638165008a0cc2085c2770e79018601b83c502c22abc091405580aa0184073c4930d95018602a81c702da124c03086b7063e060422d40618002074c0f9831f08b6124c35d81d50aaa133407381070d86042c1338061013e093c10c410b8216238c1e38144820f0f1400c40e7800207cc0ea855501ce075c08389ab04fa21f20a2c13d04a226fc47183250a0e0f0c0a2843e83af039c16e41d3863e116c24986bb00021d0c13181d3030a039c4d583c50d86276c55441d3863e116c35b894b124e0c8c190846704ae15f20a5c26704c6052a0e3c055038e0c7c0b6845b0002098c0c88743030a017c0eb80e7099a101a0e3c31f02da) (q (ReplayFast.packedGroup 6 0xca411940198272002c05780130006005c00f81a70dfe0c7400c8083010a0244156817d1236265c12c8457028200ea00cc99f10620ddc0a980bb082a06544dc400b80260f7c0c9800b06b6178a005c0130032083400b802b007a09fc43782770106197c030800a805727a400940198032004c09c8017005a069c437809315e1006609c80130006005c00c8037007a058445b8053007200aa00cc0a10027000c0098019006a00c434440358032004c00181a713ae1a6200cc0130006006402289d7000600d400b80550de6098c3d0814b008207743674041802e000c02f818503d608cc0d082e3026e013c279822100ae00fa01ac041006901160228013008e000c28b85450395011e00180450032064400b80550de6098c02386b9060a019a023c019008a000c02a86f304c6105c0c880170522011c1a281e900cf155426683e90d79011e131819100be061435e89c302f602c408e40458026006c022402d800606440d386df0a7e2a5c0934019802600b4023801b0006099c00b805500c61bcc131801900be1b3c00182810a7e078428888e107fe1baa023c013005a099c07a8035803600d4057402d8026000c016803194a60152016c031008a1bcc0018139008e00b2029c01703d2098c12e404784c61b8c0018013002e017c08386eb13b6084a022c017006a02bc115806c8073051409140358006009e0d380268063004c00dc9d70005004e00b8013003600e40188013006900c600982f504ee1a2200dc01300fe1a24249868501fa005c197401385ea005c088801304ce006c25d8031047a12541a4833301c6128c0be80668037004c133807d008a2b1c00d8047000614cc24980530d85006e00d80478a32000a00dc003003624f43ad404580fe004c133807d01ea000c05186b8802701f400b82f50222004c1ad83650976084c1ef80030a6615740bb84fb0a1214a42668549093a0df4218839b0685004e03f807d002e0bd4088807b0426000c20b83df002e02ac2498045002602940238814808b0234022407b80f6084a055c6e30dd60d2c4ff40a5909e00b601686ce811b000c29986b90d760d2c4308509109e02942a6407f84ee0bd203ec07f05e901ee1e280ce80c71bcc03186b8808704f4244401780061f2400b402b8dbe07840934017802e00ac109402d95ba0784375402b80f6000c26e835c802f01ec4798017016a01ec00180d70d321bfc016872100561b7c29f8287008204e4433892300fa1caa020c165053900b606b86ff0d32005c05a800300aa01ec0168139015a02cc020808d0e55010605a82bb000602ac03e817d04a900b61ef82bb09ba145c0b2802d080a020c3108a4500821cac24e88530666110402140d7834e005a046c9ff06920c6a00bc08d002e084a046c003011a04e402a86890dc602b4059810d01f60c6c375408d8006015437980b50d121094046829e802f000c03d84dd0a06127c29080170a3d02d644c800300aa1ae4057c1a70d9502b603d800309ba140c24f837d0a42147c24e818704a60e4c1e48447126617f2046c08d042502ae424807a813b069c34c4017893a066c1298016811b01ec493800281170d443bd85e913f6081203dc07b00060154113808781e601fe001805504ee089a015c2bb005501f647081e30a2101ee3e4800280f30af400f88fc80db007c0364071816e030c075872a80df073434c806d8576298a033ca21095d018e1828424809b07a40f98555099a24b411486b8809707a4054897a807700940a980de807303f405683ae806b124c342402f80e21ae2001c1b70005004639583b3078a1bfc0b987208017219c39440038256000c01c800b007600d40058003002200e4069802f09261b2c01b80af03ce090c093403b800600e4249802f0d96034c008884f002500be00180390022002c017803b006b052401a403b8022000c01783df09ca152c29b87e1141a04bc3fc402f909e124c0698013005d00e601c86610022000c005803b1132043c07283df0382139407f849f0776193201dc00300721984008800b0382012c325890700760f7c1da864d0a72207c0b540398072004413380f5001500e601c86cb0097124c00140398006002c01c803b81da0b8401d403980de0042009c051015e0c62008c12b0026004201ac8410069004e001800b0e8600d2008c003001600440b78013006b03b401d40118016000c0b7803501da00ec01c84850d96241c15f804b0dfe00c4174801080970ce4436825b099e136c2108337070601ac20d4039801a039a01ac16f01da00ec053800d000e00be03e85ca802700d409c82e1006a04e42ef802f0c96241c0e08013007605ac088864d00da01fc0af8039009a065c46382f8805f1d7c56083e30586035a009c03502721364003807d10da192c32682f900fe057c08c802e80231b7c19082170f6d003648382bf00a20562003c4d90169000e045864f0026002c001812b01da1bcc01d84e5140615441998441092e069437540038256004c045864f02de1bcc272823900261394006800b0116193c0b7808d0dc603b43aa81b900761b3c35c85510022110403c8a0307c2000c37580c303b6012c206808700cd000e0d583b3000e000c09f815502be0384031801d0f5e01ea006c16f0116193c009800d01560254272811e801b022c00580130c9e05bc046812b01da) (ReplayFast.packedGroup 6 0xd9404c80d480330bcc044883e8027000c002800100121b3c125800d8012000c00280010d9e001c20b81c1105e002c11386f31296080406c813f077a0e7c019800d099a29244cd802d00261b8c1b6805d06e5004e012802b02ae037c060808a801b005c00581e9045900260058161000e000c0028001002e00342a2801304ee048400480750259002600486c88027006c006c1a70216001c457800c802314444aa822e801b00340d3801700f21b2a006c0af0272002c0b0800d034e005c005803d002600440fe82d880230044436879a8027005c00581450006001c18e8813105e00f426680130f36004409881ef1272068a008c017001605140018007063a204c0b0803d000a00040088123010612040634011816e02fc061801102661caa009c4cf09b60ce4012815700420da428e83c703ca022c3b28072801b000c0038139105e002c002801701b21104100830b0dbe14443db8287051e1c2c0d68096800f000c009800d000a000400c86b90d12002c00b800705ea09e4096813f013e105c04d82690dc612ec43c801d0d720b14352829a800f003400180050002006435c80070027000c00280010032089c005801700260e243678511003e000c00280010032089c09e895511c2252c29f800d0d72002c00b849d067e107c4bc8023128d007e26784db000614444aa841f14f9004e001800d000a000400c86b904fe13f404d8463093a004c19f855f005d006603f801b013a000c0068027015d004e0058003013609fc24080c4801b000c009800b002e00140008689001a105c00f82270bbe14cc13c890700a200c42a484cd033e077c00c80290d9d00664708019086e16da018c013000a002c00b800300021a240068417003e089c2ef853308860064032402982361e8200fc00300260014000868913ae000c0058017001a105c4838051000a00041c486cf0f6e1c2c56e8927003e06a427d86eb037e1b8c3ac8842803f000c002800100161edc470870b15ba0a3c493894b027a06a421884fb0dd611f424681bf0c120cfc0fd83950dc617040e28368802701fc00189d70025006656e828f0a22238438580bb0205004e0d3806f0017000c0098005006a1c84299800b04ee1de2009c00b000a004c00f80a70026002c0028019003f09dc0044019806204e404a8029105e006443982ed0abe2b4400f4019800600c409c8095005211142258019099e00e200cc44b088a000c01b835b006204e404a8029133e20bc00c4039933e0c741bb8426806f00c409c80950052267c417800b0f360ce4012891d108621b449d8369072e060c01b83d9079500de0188139005220bc00584450f3624744368183020100a6014800b034e1a6400980170016093401880051331007e001899f003e0ddc42384cf133500664cd80191192147c29083c9048a11ba017c30b005e21aa01ac1a7001500c60058005002609dc00480a70016005c00981a700f1004e009800b014e084401840298016029c03f4013801622c4057400b80060014000816f0026002c01488b10d7100be0c4801e80531a24069801705220d84483806314521b8c10780a705e9002e00280030002002c00188130f01007e02180028017000c00280010016089a00ac853002a122421081288027000c002800102de105c00986b912d6089c00f802f10da127c0ce8189005100be26d84cf08c614bc1418285122e20f42228114803f20bc4968193146e136c267846310d60a0c22284888027001400184170002005c005822700261a2400f86cf13320ae200fc00502de025400183770a7e252c21c8add0f6e2384491847d0c12181c2e085af0851004e0018417000a05bc000800b044e1bcc04a882f002611041f583ef15a21f941ad807702e1004e0018417000a05bc000800b044e02544cf882f0de6005c009805f099a1af44cd849d085e0cfc00c88c90a3e0c7430180ee8033050405c80428027000c20b816f012a267c417800103da1b3a005c003000a25ac0b74005800a00641ef8003102a224c1f184e3085a10c444540058006002c0028267082e213c0098003001600141338417078a1bac0c886e3004a02f43c08025000621844328ab50a1206bc19e8461066a115423a821c800b000c00c8013001600144528003139a00bc40a80e909a6258c2fd89f100d6109a002c003003222940058003082e213c00280cb07ea004c00580190006105c01b8017003e0bac01c89f101d20f8c041803e803f002c0018417109e004c00580190006105c01b83f50106001401a86f1003e1b3c1f180e913e2032c01c803f933e00ee4b28426807314340bb401f802e0fd413a82a1000a007c0f583f106661274266811b034607d401f4037909e00ba01ac01b0033004c0058017000601543798263006a1ae400c804c806b002c00180550de6005c1828263044e004c3d08555019613340164019802e0324497805e801700640098017001606c44578030803f0e140fb4019802e002c00c801b036202ba00cc00b0026099c353400b8032002c0098017003e09dc3d883270db9007e13b82cb003e0c7c3d8817903d6046c084811680170064005803184ee1b22016c0030a0625dc24f402b84b2020200cc01b010e002c057802d027200ac00c402d802e007c0b080cc8057004c0018017034e204c03885110dbe007c49c8621054e))) (q (ReplayFast.packedGroup 3 0x4400480050002003400580a9002e014426c818f013e003c48e86e307460d940684019832a126c4ab80f08023002c0068009000e000c0028001044e1bcc100801707121b3c02586b90502064c001894b0032266c49b84fd0532023c47f80108033005c26682148027005c1c4400d8016005c0068003001200140008388801b000c0038005001a004c452815080270024001800500020034367801700921ae402c800b00a2080c0048003000a00040038417105e00342ef813f00321b8c005814d0446004c0c786cf0a7e005c26684d3003a255c0fc849b003e0b0c244401f800614fc0d78979129a01a41eb803a803b) (q (ReplayFast.packedGroup 2 0xc390816f04ee006c38f4003800a00040d3816e8003000c00888150022000c299800715ae134c00081930b4e1dc4141837a800300240018005000200340058012801b0024001800500021b3c35c801109a614cc0038ad7001a034c0058019001e11040ff81fd1262016c48e882f12ae160400a400f8006) (ReplayFast.packedGroup 0 0x50002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2256083 : (runProg 6 (evenMask 217) (s2256083,get4 s2256083 0) p2256083).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h3 h27 h28 h30 h31 h33 h44 h48 h50 h52 h58 h59 h60 h64 h66 h73 h113 h128
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u91 := (R u27 Z1341 27)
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
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) 60) u64 64)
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
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have u130 := (R Z3330 u207 207)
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
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2256083 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1089,Z2188,Z3696⟩,⟨(R Z410 u137 137),(R u57 Z1242 57),Z2409,Z3979⟩,⟨Z618,Z1541,Z2810,Z4113⟩,⟨Z866,(R u37 (R (R Z1888 u5 5) u33 33) 37),Z3317,Z866⟩⟩,⟨⟨Z157,Z1128,Z2254,Z3868⟩,⟨Z459,Z1328,(R (R (R u50 (R Z2564 u49 49) 50) u52 52) u178 178),Z4002⟩,⟨Z703,(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4138⟩,⟨Z891,(R u37 Z1914 37),Z3386,Z891⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),Z1186,Z2329,Z3936⟩,⟨Z500,Z1437,Z2700,Z4025⟩,⟨Z759,(R u50 Z1732 50),(R u57 Z3123 57),Z4167⟩,⟨Z970,Z2011,Z3491,Z970⟩⟩,⟨⟨(R u71 Z332 71),Z1209,Z2368,Z3958⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R Z1497 u125 125),Z2768,Z4064⟩,⟨Z800,Z1831,(R u128 Z3247 128),Z800⟩,⟨Z1025,Z2122,Z3613,Z1025⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z1100 u30 30) u150 150),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3753⟩,⟨Z444,(R u57 (R u27 Z1250 27) 57),(R u128 Z2464 128),Z3984⟩,⟨(R (R Z647 u69 69) u73 73),Z1546,Z2817,(R Z4118 u48 48)⟩,⟨(R u50 Z873 50),(R u101 Z1895 101),Z3321,(R u50 Z873 50)⟩⟩,⟨⟨(R Z164 u3 3),(R u7 Z1139 7),Z2262,Z3902⟩,⟨Z478,(R (R Z1337 u89 89) u122 122),Z2613,Z4008⟩,⟨(R u7 Z710 7),(R u128 Z1639 128),Z2908,Z4143⟩,⟨Z917,(R u101 Z1939 101),Z3417,Z917⟩⟩,⟨⟨(R u7 Z306 7),Z1193,Z2346,Z3941⟩,⟨(R u27 Z512 27),(R (R Z1445 u91 91) u124 124),(R u113 (R u101 Z2732 101) 113),Z4030⟩,⟨Z770,Z1765,(R (R (R Z3179 u58 58) u64 64) u190 190),Z770⟩,⟨(R (R (R Z994 u28 28) u52 52) u148 148),(R Z2033 u48 48),Z3501,(R (R (R Z994 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u7 Z340 7),Z1215,Z2372,Z3962⟩,⟨Z588,Z1529,Z2773,Z4070⟩,⟨(R u1 Z814 1),(R (R (R Z1844 u44 44) u52 52) u164 164),(R u128 Z3294 128),(R u1 Z814 1)⟩,⟨Z1051,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3644,Z1051⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1106,(R Z2218 u105 105),Z3757⟩,⟨Z451,Z1288,(R u128 Z2481 128),Z3991⟩,⟨Z656,Z1588,Z2830,Z4125⟩,⟨Z878,Z1905,Z3327,Z878⟩⟩,⟨⟨Z187,(R u71 Z1158 71),(R u37 Z2278 37),Z3916⟩,⟨(R (R Z487 u66 66) u73 73),(R (R (R (R u27 Z1362 27) u28 28) u31 31) u155 155),(R u113 Z2623 113),Z4013⟩,⟨(R u71 Z733 71),Z1653,(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u185 185),(R Z4149 u48 48)⟩,⟨(R u27 Z922 27),(R u37 (R u7 Z1962 7) 37),Z3430,(R u27 Z922 27)⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z1197,(R Z2351 u48 48),Z3948⟩,⟨(R (R Z545 u73 73) u91 91),(R (R (R Z1471 u30 30) u31 31) u157 157),Z2755,Z4053⟩,⟨(R Z782 u48 48),(R (R Z1791 u3 3) u33 33),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),(R Z782 u48 48)⟩,⟨Z1016,Z2056,Z3521,Z1016⟩⟩,⟨⟨(R u7 Z344 7),Z1222,Z2377,Z3969⟩,⟨Z594,Z1533,Z2794,Z4075⟩,⟨(R (R Z833 u49 49) u145 145),Z1869,(R u128 Z3304 128),(R (R Z833 u49 49) u145 145)⟩,⟨Z1060,(R (R Z2164 u105 105) u122 122),Z3663,Z1060⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z1123,(R (R Z2222 u105 105) u123 123),Z3824⟩,⟨Z455,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u121 (R u113 Z2532 113) 121),Z3997⟩,⟨Z696,(R Z1600 u91 91),Z2863,Z4131⟩,⟨(R u50 Z882 50),(R u37 Z1909 37),Z3353,(R u50 Z882 50)⟩⟩,⟨⟨Z287,(R u71 Z1174 71),(R Z2299 u173 173),Z3924⟩,⟨Z494,(R (R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59) u155 155),Z2683,Z4019⟩,⟨(R u71 Z746 71),(R u50 Z1726 50),(R u57 Z3112 57),Z4160⟩,⟨(R u27 Z935 27),(R u101 (R u71 Z1988 71) 101),Z3449,(R u27 Z935 27)⟩⟩,⟨⟨(R u71 Z322 71),Z1201,Z2359,Z3952⟩,⟨Z557,Z1487,(R u50 Z2764 50),(R Z4058 u48 48)⟩,⟨Z796,(R Z1817 u97 97),(R (R (R Z3232 u59 59) u64 64) u191 191),Z796⟩,⟨Z1020,(R u57 Z2074 57),Z3545,Z1020⟩⟩,⟨⟨(R u1 Z389 1),Z1226,Z2398,(R Z3973 u48 48)⟩,⟨Z598,Z1537,(R Z2802 u114 114),(R Z4107 u48 48)⟩,⟨(R u113 (R u65 Z853 65) 113),(R u37 Z1876 37),(R u128 (R Z3312 u124 124) 128),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1077,(R (R Z2168 u105 105) u122 122),Z3670,Z1077⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z1097 u30 30) u150 150),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3742⟩,⟨Z440,(R u57 Z1244 57),Z2414,Z3980⟩,⟨(R Z621 u5 5),Z1543,Z2811,Z4114⟩,⟨(R u50 Z868 50),(R u101 Z1889 101),Z3318,(R u50 Z868 50)⟩⟩,⟨⟨Z158,Z1129,Z2256,Z3896⟩,⟨Z460,Z1331,(R (R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58) u178 178),Z4005⟩,⟨Z704,(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160),(R (R Z2883 u64 64) u184 184),Z4139⟩,⟨Z892,(R u101 Z1936 101),Z3388,Z892⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z1187,Z2335,Z3938⟩,⟨(R u27 Z503 27),(R (R Z1442 u91 91) u124 124),(R u37 Z2703 37),Z4026⟩,⟨Z761,(R Z1734 u33 33),(R u57 Z3124 57),Z761⟩,⟨Z971,Z2023,Z3495,Z971⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1210,Z2369,Z3959⟩,⟨Z577,(R (R Z1498 u89 89) u125 125),(R u50 Z2770 50),Z4067⟩,⟨Z801,(R (R (R Z1839 u44 44) u52 52) u164 164),(R (R Z3263 u123 123) u125 125),Z801⟩,⟨Z1028,Z2124,Z3632,Z1028⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z1101 u30 30) u150 150),Z2203,Z3754⟩,⟨Z446,(R u57 (R u27 Z1251 27) 57),(R u128 Z2467 128),Z3988⟩,⟨(R (R Z651 u69 69) u73 73),Z1581,Z2821,(R Z4119 u48 48)⟩,⟨Z875,(R u101 Z1896 101),Z3322,Z875⟩⟩,⟨⟨Z184,(R u7 Z1141 7),Z2264,Z3904⟩,⟨Z479,(R (R Z1338 u89 89) u122 122),(R (R (R (R Z2615 u49 49) u52 52) u59 59) u179 179),Z4009⟩,⟨(R u7 Z714 7),(R u128 Z1641 128),(R u57 Z2924 57),Z4145⟩,⟨Z918,(R u101 Z1940 101),Z3424,Z918⟩⟩,⟨⟨(R u7 Z314 7),Z1194,Z2347,Z3942⟩,⟨(R Z515 u3 3),Z1447,(R u101 Z2736 101),Z4032⟩,⟨Z772,Z1773,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),Z772⟩,⟨(R (R (R Z995 u28 28) u52 52) u148 148),(R Z2035 u48 48),Z3505,(R (R (R Z995 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u7 Z341 7),Z1219,Z2373,Z3964⟩,⟨Z590,Z1530,Z2783,Z4071⟩,⟨(R u1 Z817 1),Z1865,(R u128 Z3298 128),(R u1 Z817 1)⟩,⟨Z1054,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3645,Z1054⟩⟩⟩,⟨⟨⟨(R Z61 u130 130),Z1108,(R (R Z2219 u105 105) u123 123),Z3820⟩,⟨Z452,Z1296,Z2483,(R Z3992 u48 48)⟩,⟨(R (R Z675 u30 30) u142 142),Z1589,Z2832,Z4128⟩,⟨(R u50 Z879 50),(R u37 Z1906 37),Z3328,(R u50 Z879 50)⟩⟩,⟨⟨(R Z188 u66 66),(R u71 Z1163 71),(R u37 Z2281 37),Z3919⟩,⟨(R (R Z488 u66 66) u73 73),(R (R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59) u155 155),(R Z2645 u123 123),Z4015⟩,⟨(R u71 Z739 71),Z1712,(R u57 Z3106 57),(R Z4151 u48 48)⟩,⟨Z924,(R u37 (R u7 Z1971 7) 37),Z3443,Z924⟩⟩,⟨⟨(R u71 Z319 71),Z1198,(R Z2353 u48 48),Z3949⟩,⟨Z546,(R (R Z1472 u30 30) u157 157),(R u50 Z2758 50),Z4054⟩,⟨Z787,Z1799,(R u128 Z3198 128),Z787⟩,⟨Z1017,Z2060,Z3522,Z1017⟩⟩,⟨⟨(R u71 Z365 71),Z1223,Z2382,Z3970⟩,⟨Z595,Z1534,Z2795,Z4077⟩,⟨(R u65 Z840 65),Z1870,(R u128 Z3305 128),(R u65 Z840 65)⟩,⟨Z1067,(R Z2165 u105 105),Z3665,Z1067⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z1124,Z2250,Z3825⟩,⟨Z456,(R (R (R Z1313 u30 30) u58 58) u154 154),(R u50 Z2560 50),Z3998⟩,⟨Z699,(R Z1604 u91 91),Z2869,(R Z4133 u48 48)⟩,⟨(R u50 Z883 50),(R u37 Z1910 37),Z3382,(R u50 Z883 50)⟩⟩,⟨⟨Z288,Z1182,(R u101 Z2311 101),(R Z3926 u48 48)⟩,⟨(R u27 Z496 27),Z1431,Z2692,Z4022⟩,⟨(R u71 Z749 71),Z1727,(R u57 Z3116 57),Z4161⟩,⟨(R Z940 u3 3),(R u101 (R u71 Z1997 71) 101),Z3469,(R Z940 u3 3)⟩⟩,⟨⟨(R u71 Z327 71),Z1202,Z2361,(R Z3953 u48 48)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R Z1494 u89 89),(R u50 Z2765 50),Z4060⟩,⟨Z797,Z1818,(R (R (R (R Z3233 u31 31) u59 59) u64 64) u191 191),Z797⟩,⟨Z1021,(R u57 Z2076 57),Z3546,Z1021⟩⟩,⟨⟨(R u1 Z396 1),Z1227,Z2401,Z3975⟩,⟨Z599,Z1538,Z2806,Z4109⟩,⟨(R u113 (R u65 Z856 65) 113),(R u37 Z1879 37),(R u128 (R Z3313 u124 124) 128),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1079,(R Z2169 u122 122),Z3689,Z1079⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R (R Z1098 u30 30) u150 150),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3746⟩,⟨Z441,(R u57 Z1245 57),Z2418,Z3981⟩,⟨Z628,Z1544,Z2813,Z4115⟩,⟨Z869,(R u101 Z1891 101),Z3319,Z869⟩⟩,⟨⟨Z161,(R u7 Z1132 7),Z2258,Z3898⟩,⟨Z461,(R Z1335 u89 89),(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),Z4006⟩,⟨Z705,(R (R (R (R Z1631 u28 28) u31 31) u64 64) u160 160),(R (R (R Z2884 u52 52) u64 64) u184 184),(R Z4140 u48 48)⟩,⟨Z895,(R u101 Z1937 101),Z3390,Z895⟩⟩,⟨⟨(R u7 Z304 7),Z1189,Z2336,Z3939⟩,⟨(R u27 Z505 27),(R (R Z1443 u91 91) u124 124),(R u37 Z2710 37),(R Z4027 u48 48)⟩,⟨Z764,(R (R (R Z1761 u66 66) u97 97) u114 114),Z3158,Z764⟩,⟨Z973,Z2027,Z3496,Z973⟩⟩,⟨⟨Z334,Z1212,Z2370,Z3960⟩,⟨Z581,Z1527,(R u50 Z2771 50),Z4068⟩,⟨Z803,(R (R (R Z1842 u44 44) u52 52) u164 164),(R u128 Z3292 128),Z803⟩,⟨(R Z1046 u5 5),Z2126,Z3633,(R Z1046 u5 5)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z1102 u30 30) u150 150),Z2214,Z3755⟩,⟨Z447,(R u57 Z1253 57),(R u128 Z2473 128),Z3989⟩,⟨Z652,Z1582,Z2824,Z4122⟩,⟨Z876,(R u101 Z1901 101),Z3324,Z876⟩⟩,⟨⟨Z185,(R u7 Z1145 7),Z2267,Z3908⟩,⟨Z482,(R (R Z1339 u89 89) u122 122),(R (R (R (R Z2616 u49 49) u52 52) u59 59) u179 179),(R Z4010 u48 48)⟩,⟨(R u7 Z716 7),(R u128 Z1642 128),(R u57 Z2925 57),Z4146⟩,⟨(R u27 Z919 27),(R u101 Z1941 101),Z3425,(R u27 Z919 27)⟩⟩,⟨⟨(R u7 Z315 7),Z1195,Z2348,Z3944⟩,⟨Z526,(R (R (R Z1469 u30 30) u31 31) u157 157),Z2753,Z4033⟩,⟨Z775,(R (R Z1787 u3 3) u33 33),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),Z775⟩,⟨(R (R (R Z996 u28 28) u52 52) u148 148),Z2054,Z3506,(R (R (R Z996 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u7 Z342 7),Z1220,Z2374,Z3965⟩,⟨Z591,Z1531,Z2788,(R Z4072 u48 48)⟩,⟨(R u1 Z823 1),Z1866,(R u128 Z3299 128),(R u1 Z823 1)⟩,⟨Z1056,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3651,Z1056⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z1112,(R (R Z2220 u105 105) u123 123),Z3821⟩,⟨Z453,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R u121 (R u113 Z2525 113) 121),Z3994⟩,⟨Z683,Z1594,Z2839,Z4129⟩,⟨(R u50 Z880 50),(R u37 Z1907 37),Z3351,(R u50 Z880 50)⟩⟩,⟨⟨Z247,(R u71 Z1165 71),(R u37 Z2285 37),Z3920⟩,⟨(R (R Z490 u66 66) u73 73),(R (R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59) u155 155),Z2679,Z4016⟩,⟨(R u71 Z742 71),(R u50 Z1724 50),(R u57 Z3110 57),(R Z4152 u48 48)⟩,⟨(R u27 Z926 27),(R u37 (R u7 Z1973 7) 37),Z3445,(R u27 Z926 27)⟩⟩,⟨⟨(R u71 Z320 71),Z1199,Z2356,Z3950⟩,⟨Z547,(R (R Z1473 u31 31) u157 157),(R u50 Z2760 50),Z4055⟩,⟨Z788,(R Z1813 u97 97),(R (R Z3209 u122 122) u125 125),Z788⟩,⟨Z1018,(R u57 Z2067 57),Z3524,Z1018⟩⟩,⟨⟨(R u71 Z368 71),Z1224,Z2394,Z3971⟩,⟨Z596,Z1535,Z2799,Z4078⟩,⟨(R u65 Z843 65),(R u37 Z1873 37),(R u128 Z3306 128),(R u65 Z843 65)⟩,⟨(R Z1072 u69 69),(R (R Z2166 u105 105) u122 122),Z3666,(R Z1072 u69 69)⟩⟩⟩,⟨⟨⟨Z141,Z1126,Z2251,Z3854⟩,⟨Z457,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58) u178 178),Z3999⟩,⟨Z701,(R Z1605 u91 91),Z2875,Z4135⟩,⟨(R u50 Z884 50),(R u37 Z1911 37),Z3384,(R u50 Z884 50)⟩⟩,⟨⟨Z293,Z1183,(R u101 Z2317 101),Z3930⟩,⟨Z497,Z1432,(R (R Z2694 u114 114) u124 124),Z4023⟩,⟨(R u71 Z751 71),(R u50 Z1728 50),(R u57 Z3117 57),Z4163⟩,⟨Z944,(R u101 (R u71 Z1999 71) 101),Z3472,Z944⟩⟩,⟨⟨(R u71 Z328 71),Z1205,Z2365,Z3955⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R (R Z1495 u89 89) u125 125),(R u50 Z2766 50),Z4061⟩,⟨Z798,Z1819,(R (R (R (R Z3234 u31 31) u59 59) u64 64) u191 191),Z798⟩,⟨Z1022,(R u57 Z2080 57),Z3548,Z1022⟩⟩,⟨⟨(R u1 Z398 1),Z1233,(R Z2404 u48 48),Z3976⟩,⟨Z605,Z1539,Z2807,Z4110⟩,⟨Z864,(R u37 Z1880 37),(R u128 (R Z3315 u124 124) 128),Z864⟩,⟨Z1080,Z2170,Z3690,Z1080⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z1099 u150 150),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3752⟩,⟨Z443,(R u57 (R u27 Z1248 27) 57),Z2432,Z3983⟩,⟨Z635,Z1545,Z2815,Z4117⟩,⟨(R u50 Z871 50),(R u101 Z1892 101),Z3320,(R u50 Z871 50)⟩⟩,⟨⟨(R Z163 u3 3),(R u7 Z1135 7),Z2260,Z3900⟩,⟨Z462,(R (R Z1336 u89 89) u122 122),Z2594,Z4007⟩,⟨(R u7 Z707 7),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4142⟩,⟨Z901,(R u101 Z1938 101),Z3412,Z901⟩⟩,⟨⟨(R u7 Z305 7),Z1191,Z2339,Z3940⟩,⟨(R u27 Z509 27),(R (R Z1444 u91 91) u124 124),(R u37 Z2716 37),Z4029⟩,⟨Z769,(R (R (R Z1763 u66 66) u97 97) u114 114),Z3166,Z769⟩,⟨(R (R (R Z992 u28 28) u52 52) u148 148),Z2030,Z3500,(R (R (R Z992 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u7 Z339 7),Z1213,Z2371,Z3961⟩,⟨Z587,Z1528,(R u50 Z2772 50),Z4069⟩,⟨Z811,(R (R (R Z1843 u44 44) u52 52) u164 164),(R u128 Z3293 128),Z811⟩,⟨(R Z1049 u5 5),Z2135,Z3635,(R Z1049 u5 5)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1105,(R (R Z2217 u105 105) u123 123),Z3756⟩,⟨Z450,(R u57 Z1254 57),(R u128 Z2480 128),Z3990⟩,⟨Z653,Z1583,Z2829,Z4124⟩,⟨(R u50 Z877 50),(R u101 (R (R Z1904 u69 69) u97 97) 101),Z3325,(R u50 Z877 50)⟩⟩,⟨⟨Z186,(R u7 Z1148 7),Z2276,Z3910⟩,⟨Z485,(R u27 Z1355 27),(R (R (R (R Z2618 u49 49) u52 52) u59 59) u179 179),Z4012⟩,⟨(R u7 Z723 7),(R u128 Z1651 128),(R u57 Z2928 57),(R Z4148 u48 48)⟩,⟨Z921,Z1958,Z3427,Z921⟩⟩,⟨⟨(R u7 Z316 7),Z1196,Z2349,Z3945⟩,⟨(R (R Z540 u73 73) u91 91),(R (R (R Z1470 u30 30) u31 31) u157 157),(R u50 Z2754 50),Z4050⟩,⟨(R Z780 u48 48),(R (R Z1788 u3 3) u33 33),(R (R (R Z3183 u30 30) u58 58) u190 190),(R Z780 u48 48)⟩,⟨Z1004,Z2055,Z3519,Z1004⟩⟩,⟨⟨(R u7 Z343 7),Z1221,Z2375,Z3968⟩,⟨Z593,Z1532,Z2793,Z4074⟩,⟨(R u1 Z828 1),Z1868,(R u128 Z3300 128),(R u1 Z828 1)⟩,⟨Z1058,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3661,Z1058⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z1121,(R Z2221 u123 123),Z3823⟩,⟨Z454,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R u121 (R u113 Z2529 113) 121),Z3995⟩,⟨Z685,Z1595,Z2859,Z4130⟩,⟨Z881,(R u37 Z1908 37),Z3352,Z881⟩⟩,⟨⟨Z267,(R u71 Z1169 71),(R u37 Z2291 37),Z3922⟩,⟨Z493,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2680,Z4018⟩,⟨(R u71 Z745 71),Z1725,(R u57 Z3111 57),Z4158⟩,⟨(R u27 Z932 27),(R u37 (R u7 Z1974 7) 37),Z3446,(R u27 Z932 27)⟩⟩,⟨⟨(R u71 Z321 71),Z1200,Z2358,Z3951⟩,⟨Z551,Z1476,Z2762,Z4056⟩,⟨Z795,(R Z1814 u97 97),Z3211,Z795⟩,⟨Z1019,(R u57 Z2070 57),Z3525,Z1019⟩⟩,⟨⟨Z386,Z1225,Z2395,Z3972⟩,⟨Z597,Z1536,(R Z2800 u114 114),Z4105⟩,⟨(R u113 (R u65 Z847 65) 113),(R u37 Z1875 37),(R u128 Z3310 128),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1076,(R (R Z2167 u105 105) u122 122),Z3668,Z1076⟩⟩⟩,⟨⟨⟨Z155,Z1127,Z2253,Z3866⟩,⟨Z458,Z1326,(R (R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58) u178 178),Z4001⟩,⟨Z702,Z1606,(R (R (R Z2880 u52 52) u64 64) u184 184),Z4136⟩,⟨Z885,(R u37 Z1913 37),Z3385,Z885⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),Z1184,(R (R Z2325 u105 105) u125 125),Z3932⟩,⟨(R u27 Z499 27),Z1434,(R (R Z2695 u114 114) u124 124),Z4024⟩,⟨Z758,(R u50 Z1729 50),(R u57 Z3118 57),Z4164⟩,⟨Z947,(R u101 (R u71 Z2000 71) 101),Z3475,Z947⟩⟩,⟨⟨(R u71 Z331 71),Z1206,Z2367,Z3956⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R (R Z1496 u89 89) u125 125),Z2767,Z4063⟩,⟨Z799,Z1822,(R (R (R (R Z3236 u31 31) u59 59) u64 64) u191 191),Z799⟩,⟨Z1023,Z2117,Z3550,Z1023⟩⟩,⟨⟨(R u1 Z401 1),(R u57 (R u27 Z1239 27) 57),(R Z2406 u48 48),Z3978⟩,⟨Z609,Z1540,Z2808,Z4112⟩,⟨Z865,(R u37 Z1885 37),(R u128 (R Z3316 u124 124) 128),Z865⟩,⟨Z1083,Z2183,Z3691,Z1083⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2256083 ok2256083)
