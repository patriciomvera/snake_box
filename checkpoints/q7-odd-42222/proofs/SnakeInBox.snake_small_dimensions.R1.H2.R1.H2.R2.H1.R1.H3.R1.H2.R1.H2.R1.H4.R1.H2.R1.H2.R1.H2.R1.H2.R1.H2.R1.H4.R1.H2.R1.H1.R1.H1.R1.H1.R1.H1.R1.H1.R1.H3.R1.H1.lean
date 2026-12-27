import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2296096 : Store4 := (node (node (node (node (node (node (lf 548899) (lf 10201653272) (lf 548899) (lf 548899)) (lf 58827026571307) (lf 100344827939109294114897932) (lf 1666398938913718322)) (node (node (lf 10805715085) (lf 116558702215196) (lf 10805715085) (lf 10805715085)) (lf 8855234388183685070992) (lf 9076770979996205891734) (lf 3187075)) (node (node (lf 7969822190145161560200) (lf 138550679928886) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1531963) (lf 8265136760400524181660) (lf 3522857)) (node (node (lf 106113677893777) (lf 126458870415456) (lf 106113677893777) (lf 106113677893777)) (lf 869299194305118368) (lf 15906726059) (lf 3473749))) (node (node (node (lf 1122439) (lf 13422362631) (lf 1122439) (lf 1122439)) (lf 846773498580123788) (lf 1827023) (lf 16577781943)) (node (node (lf 46732801122323) (lf 116559507521576) (lf 46732801122323) (lf 46732801122323)) (lf 169328347856932) (lf 136903762026697) (lf 3178761)) (node (node (lf 88521223397517) (lf 131954281152576) (lf 88521223397517) (lf 88521223397517)) (lf 139101174472891) (lf 9371954918371161129118) (lf 3506485)) (node (lf 2751766563) (lf 46734143692805) (lf 7315497005) (lf 3375461))) (node (node (node (lf 110512261243017) (lf 16912449543) (lf 110512261243017) (lf 110512261243017)) (lf 16040452263) (lf 132505178546321) (lf 8255135803)) (node (node (lf 117110136316053) (lf 14362705964) (lf 117110136316053) (lf 117110136316053)) (lf 170427993604118) (lf 16846151899) (lf 3178773)) (node (node (lf 14966595743) (lf 16107724912) (lf 14966595743) (lf 14966595743)) (lf 139100905906333) (lf 1013431976714698912) (lf 3473729)) (node (lf 56628003282983) (lf 40136939708425) (lf 69826438324271) (lf 3260783))) (node (node (node (lf 1187975) (lf 123155503644696) (lf 1187975) (lf 1187975)) (lf 62125695639569) (lf 1531274456545771588) (lf 139104999932092)) (node (node (lf 963857191877664902) (lf 126455917625396) (lf 963857191877664902) (lf 963857191877664902)) (lf 136902151184567) (lf 68725987057693) (lf 3326235)) (node (node (lf 53328528777241) (lf 1753167) (lf 53328528777241) (lf 53328528777241)) (lf 7084410014100092207262) (lf 61029808365607) (lf 3162443)) (node (lf 26940786663433) (lf 12175328519692063703106) (lf 1657386792662171728) (lf 3219847)))) (node (node (node (node (lf 2483101701) (lf 11275395112) (lf 2483101701) (lf 2483101701)) (lf 10994736881380318601250) (lf 14027432077) (lf 2056403)) (node (node (lf 11879587985) (lf 131951865233436) (lf 11879587985) (lf 11879587985)) (lf 3557187619) (lf 119311441764553) (lf 3260675)) (node (node (lf 50031738724379) (lf 109963645616186) (lf 50031738724379) (lf 50031738724379)) (lf 11585104749883086422042) (lf 1826911) (lf 3309867)) (node (node (lf 123705863905425) (lf 131956831289446) (lf 123705863905425) (lf 123705863905425)) (lf 1597507) (lf 68727060930667) (lf 3277149))) (node (node (node (lf 1122313) (lf 14227767303) (lf 1122313) (lf 1122313)) (lf 3288719403) (lf 62128917192781) (lf 136905708208312)) (node (node (lf 29138736029701) (lf 131952670539816) (lf 29138736029701) (lf 29138736029701)) (lf 169328347742228) (lf 136904298930329) (lf 3195149)) (node (node (lf 8117414157133615939724) (lf 13423370312) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 103916399599773) (lf 53332689952801) (lf 3424567)) (node (lf 24741763391493) (lf 5704818693) (lf 139104396091565) (lf 3506533))) (node (node (node (lf 1155085) (lf 92369177608216) (lf 1155085) (lf 1155085)) (lf 62125695688749) (lf 1728595) (lf 16980598971)) (node (node (lf 1237015) (lf 16644407340) (lf 1237015) (lf 1237015)) (lf 7010591510958326464662) (lf 1810525) (lf 3211543)) (node (node (lf 12819095703) (lf 16913031292) (lf 12819095703) (lf 12819095703)) (lf 140200686117051) (lf 876643) (lf 3178821)) (node (lf 56628540203047) (lf 1477224663142154248) (lf 140203907735787) (lf 3375473))) (node (node (node (lf 1433735) (lf 138548666662936) (lf 1433735) (lf 1433735)) (lf 91882494649641645491191824) (lf 1531274456545656852) (lf 69827243663455)) (node (node (lf 18143619768329) (lf 102266795671606) (lf 18143619768329) (lf 18143619768329)) (lf 106115288703145) (lf 105180088500219139439820828) (lf 3440927)) (node (node (lf 35736342700049) (lf 2031695) (lf 35736342700049) (lf 35736342700049)) (lf 21475369008) (lf 1612349146650951718) (lf 3293515)) (node (lf 10920688686960707141640) (lf 1794243) (lf 1657386792527724592) (lf 3441021)))) (node (node (node (node (lf 2483200005) (lf 12080701492) (lf 2483200005) (lf 2483200005)) (lf 26941055131685) (lf 15906611405) (lf 17114800375)) (node (node (lf 1812111379) (lf 94569274638376) (lf 1812111379) (lf 1812111379)) (lf 3691405331) (lf 136904298930391) (lf 3350935)) (node (node (lf 102815008792731) (lf 16644522042) (lf 102815008792731) (lf 102815008792731)) (lf 9224227824150620029098) (lf 12913153249393756454942) (lf 3522861)) (node (node (lf 8265006124671624773784) (lf 138554572243056) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 811075) (lf 8389533805) (lf 3318163))) (node (node (node (lf 40133852274697) (lf 15033171975) (lf 40133852274697) (lf 40133852274697)) (lf 7449468971) (lf 62128917192721) (lf 8523849851)) (node (node (lf 46731190509573) (lf 100067101294636) (lf 46731190509573) (lf 46731190509573)) (lf 101167217918100) (lf 6241869907) (lf 3244303)) (node (node (lf 6375612447) (lf 14228676692) (lf 6375612447) (lf 6375612447)) (lf 106115557138589) (lf 12986944728738600452128) (lf 3359035)) (node (lf 2751766533) (lf 1630279) (lf 1080994218401956012) (lf 3424615))) (node (node (node (lf 42334217805837) (lf 102264782405656) (lf 42334217805837) (lf 42334217805837)) (lf 35737416605737) (lf 14430150867) (lf 2072701)) (node (node (lf 30238650327059) (lf 102266661453876) (lf 30238650327059) (lf 30238650327059)) (lf 9076653869361651826838) (lf 68725718605909) (lf 3408153)) (node (node (lf 18144022470681) (lf 14362935368) (lf 18144022470681) (lf 18144022470681)) (lf 140200686117039) (lf 7315677221) (lf 3260743)) (node (lf 127005875314855) (lf 114912455598217) (lf 140203773485287) (lf 3482023))) (node (node (node (lf 1140957193) (lf 98966515908636) (lf 1140957193) (lf 1140957193)) (lf 132504104607919) (lf 972894631594852500) (lf 210015244632158)) (node (node (lf 1261025489527668744) (lf 109963377180726) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 136901614280873) (lf 139103053766813) (lf 3211559)) (node (node (lf 87046201075363972919820304) (lf 16644735060) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 175926222913568) (lf 1108016365720617126) (lf 3178833)) (node (lf 97318121824393) (lf 5436448837) (lf 132507124760752) (lf 3359103)))) (node (node (node (node (lf 73735) (lf 12885426183) (lf 73735) (lf 73735)) (lf 59926672416781) (lf 778319) (lf 17114783975)) (node (node (lf 29138736029715) (lf 11274838056) (lf 29138736029715) (lf 29138736029715)) (lf 12550840499) (lf 136903762043033) (lf 3482023)) (node (node (lf 18143888236557) (lf 109964048269376) (lf 18143888236557) (lf 18143888236557)) (lf 9224227823600260169882) (lf 123710025162911) (lf 3375413)) (node (lf 6644129827) (lf 1613893) (lf 68727060930605) (lf 3440993))) (node (node (node (lf 79791760605864921497911300) (lf 16107044871) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 16040468655) (lf 123709085556937) (lf 8523833451)) (node (node (lf 83418980732527781374738436) (lf 13087637548) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 30239992635415) (lf 14967087323) (lf 3440913)) (node (node (lf 10551960966121102983190) (lf 15033983072) (lf 10551960966121102983190) (lf 10551960966121102983190)) (lf 139101174472861) (lf 123710025212065) (lf 3350935)) (node (lf 1368103) (lf 7896134315035445444742) (lf 69826572574823) (lf 3457387))) (node (node (node (lf 139271) (lf 109961363914776) (lf 139271) (lf 139271)) (lf 62126769446957) (lf 1744981) (lf 1711436586065690716)) (node (node (lf 118208171548823) (lf 12080242740) (lf 118208171548823) (lf 118208171548823)) (lf 101717107974297) (lf 68725987057749) (lf 3522841)) (node (node (lf 53328528793625) (lf 16644636744) (lf 53328528793625) (lf 53328528793625)) (lf 140200551866543) (lf 195719646969892) (lf 3424585)) (node (lf 1035927981531652230) (lf 972888033719779464) (lf 1974385) (lf 3539315))) (node (node (node (lf 5435957257) (lf 10469531676) (lf 5435957257) (lf 5435957257)) (lf 132504104607917) (lf 122610110881991) (lf 1148555360443547838)) (node (node (lf 88520954912905) (lf 123157516910646) (lf 88520954912905) (lf 88520954912905)) (lf 136902151184537) (lf 139103322218653) (lf 3375401)) (node (node (lf 123708011454623) (lf 16107880560) (lf 123708011454623) (lf 123708011454623)) (lf 106115557171361) (lf 7449960547) (lf 3227987)) (node (lf 828759099802173576) (lf 7315497029) (lf 1007667) (lf 3473791))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 10469212167) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 32438613270563) (lf 14027432133) (lf 2056439)) (node (node (lf 14026940557) (lf 14362574876) (lf 14026940557) (lf 14026940557)) (lf 1466419) (lf 9076798002144061472918) (lf 3195139)) (node (node (lf 1269787) (lf 105565599039546) (lf 1269787) (lf 1269787)) (lf 1414162721943142426) (lf 9298167940976811344028) (lf 3195179)) (node (node (lf 123705863938193) (lf 131956428636256) (lf 123705863938193) (lf 123705863938193)) (lf 869299194305052832) (lf 16040943787) (lf 3490133))) (node (node (node (lf 1237127) (lf 13422878792) (lf 1237127) (lf 1237127)) (lf 1062952877965025450) (lf 1958095) (lf 16577650871)) (node (node (lf 15944596496389) (lf 14362673192) (lf 15944596496389) (lf 15944596496389)) (lf 169328347856916) (lf 136903762026649) (lf 3211529)) (node (node (lf 103914654638229) (lf 16644571200) (lf 103914654638229) (lf 103914654638229)) (lf 103916399665325) (lf 9371950412022486253726) (lf 3522869)) (node (lf 3020202019) (lf 4899512325) (lf 139104396091627) (lf 3391845))) (node (node (node (lf 756688309946753158) (lf 16912539772) (lf 756688309946753158) (lf 756688309946753158)) (lf 16040583343) (lf 132506252353681) (lf 17114833147)) (node (node (lf 117110136348821) (lf 123156845821996) (lf 117110136348821) (lf 117110136348821)) (lf 105015777091751) (lf 14967070875) (lf 3195157)) (node (node (lf 10671579287) (lf 2031683) (lf 10671579287) (lf 10671579287)) (lf 106115691405495) (lf 1013431976446263456) (lf 3506497)) (node (lf 56628540153895) (lf 44535120437257) (lf 69826438291503) (lf 3285391))) (node (node (node (lf 1302673) (lf 126454038577176) (lf 1302673) (lf 1302673)) (lf 62126769446929) (lf 1531274456545771540) (lf 1139548160517701820)) (node (node (lf 963870386419851398) (lf 131953475846196) (lf 963870386419851398) (lf 963870386419851398)) (lf 101717107875993) (lf 68725718556749) (lf 3391773)) (node (node (lf 35736342732817) (lf 15033172047) (lf 35736342732817) (lf 35736342732817)) (lf 9371806279240076607646) (lf 1612349146651181126) (lf 3195211)) (node (lf 26940786647049) (lf 1679555) (lf 1657386792662171696) (lf 3375485)))) (node (node (node (node (lf 4630585349) (lf 11543085063) (lf 4630585349) (lf 4630585349)) (lf 102816082665643) (lf 14832738501) (lf 2056371)) (node (node (lf 14027071633) (lf 16644276252) (lf 14027071633) (lf 14027071633)) (lf 3557187603) (lf 136903762043093) (lf 3285391)) (node (node (lf 50029859659795) (lf 12482895930) (lf 50029859659795) (lf 50029859659795)) (lf 11585104749883086422042) (lf 69825498701915) (lf 3391789)) (node (node (lf 123708011454617) (lf 16644882534) (lf 123708011454617) (lf 123708011454617)) (lf 565315) (lf 8389501035) (lf 3211615))) (node (node (node (lf 22541666164741) (lf 14228185172) (lf 22541666164741) (lf 22541666164741)) (lf 3288719399) (lf 53331750395921) (lf 136905708208312)) (node (node (lf 46730922074117) (lf 16644374568) (lf 46730922074117) (lf 46730922074117)) (lf 103915996995733) (lf 136903761928345) (lf 3244301)) (node (node (lf 8117414157133615890572) (lf 1597519) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 139100906021037) (lf 1585320401457348688) (lf 3473719)) (node (lf 3020234789) (lf 97926090784102505085681668) (lf 132507057627309) (lf 3539301))) (node (node (node (lf 24740957921293) (lf 94568200896536) (lf 24740957921293) (lf 24740957921293)) (lf 35737416622121) (lf 6107603027) (lf 17114816747)) (node (node (lf 17044108140563) (lf 138550008840236) (lf 17044108140563) (lf 17044108140563)) (lf 9076653869361651925158) (lf 53332555817045) (lf 3277079)) (node (node (lf 14966579351) (lf 17047249022) (lf 14966579351) (lf 14966579351)) (lf 106115691372719) (lf 811043) (lf 3227973)) (node (lf 88859811084653856798556166) (lf 1477224663142137864) (lf 140203907735783) (lf 3408241))) (node (node (node (lf 1433759) (lf 139648178307096) (lf 1433759) (lf 1433759)) (lf 106114751783085) (lf 121510599237781) (lf 1720444884832075870)) (node (node (lf 1261025489527685140) (lf 105565330604086) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 106115288703129) (lf 123709890978005) (lf 3522847)) (node (node (lf 53328528744465) (lf 14363033684) (lf 53328528744465) (lf 53328528744465)) (lf 21475368992) (lf 135255904018630) (lf 3342667)) (node (lf 1333088032240467976) (lf 1925315) (lf 132507192107217) (lf 3473789)))) (node (node (node (node (lf 4630683653) (lf 12214255623) (lf 4630683653) (lf 4630683653)) (lf 26941055131661) (lf 15906480269) (lf 16712130791)) (node (node (lf 1812127763) (lf 98967321215016) (lf 1812127763) (lf 1812127763)) (lf 3959840803) (lf 123709622509721) (lf 3416479)) (node (node (lf 119857371906203) (lf 138550948364346) (lf 119857371906203) (lf 119857371906203)) (lf 9224227824150620029082) (lf 12913288357382577569822) (lf 3178801)) (node (node (lf 8265006124671490523280) (lf 16913465468) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 1614019) (lf 7584194637) (lf 3342687))) (node (node (node (lf 40134926016521) (lf 15033491552) (lf 40134926016521) (lf 40134926016521)) (lf 7449468967) (lf 101553310987325458780586000) (lf 8389615723)) (node (node (lf 46732801187861) (lf 102266124582956) (lf 46732801187861) (lf 46732801187861)) (lf 103366241173652) (lf 6376087579) (lf 3260687)) (node (node (lf 2080595991) (lf 1753155) (lf 2080595991) (lf 2080595991)) (lf 139101174472885) (lf 1585320401457250336) (lf 3391803)) (node (lf 3557138469) (lf 12027628456416746422278) (lf 1957999) (lf 3457383))) (node (node (node (lf 9887797112474236461060) (lf 105563317338136) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 26941055115281) (lf 14698586323) (lf 1711436586065690716)) (node (node (lf 10256524826167014998022) (lf 12080144436) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 9076653868811560468630) (lf 51133398294557) (lf 3424537)) (node (node (lf 35736342749213) (lf 123158724870216) (lf 35736342749213) (lf 35736342749213)) (lf 140200686117023) (lf 7315431461) (lf 3342663)) (node (lf 127005875364007) (lf 972891882211819716) (lf 140203773452463) (lf 3539313))) (node (node (node (lf 5435957261) (lf 100066027552796) (lf 5435957261) (lf 5435957261)) (lf 106114751766697) (lf 990909030104334484) (lf 1720444884832075870)) (node (node (lf 101715094462613) (lf 12214460470) (lf 101715094462613) (lf 101715094462613)) (lf 136901614280857) (lf 139103322218709) (lf 3227943)) (node (node (lf 106113677910173) (lf 138552693194836) (lf 106113677910173) (lf 106113677910173)) (lf 106115691421881) (lf 1108016365720617126) (lf 3211601)) (node (lf 828759099802173576) (lf 6241787981) (lf 132506990543024) (lf 3383707)))) (node (node (node (node (lf 188423) (lf 12886007872) (lf 188423) (lf 188423)) (lf 11068532859376786292772) (lf 909391) (lf 17114783959)) (node (node (lf 46730922074131) (lf 13087604776) (lf 46730922074131) (lf 46730922074131)) (lf 12550856883) (lf 123709622493385) (lf 3514795)) (node (node (lf 51129505521691) (lf 12885549120) (lf 51129505521691) (lf 51129505521691)) (lf 106115557187765) (lf 140202833862815) (lf 3391797)) (node (lf 87650737709102135901454371) (lf 46734412161093) (lf 62129722466349) (lf 3490145))) (node (node (node (lf 92919001391241) (lf 16107233392) (lf 92919001391241) (lf 92919001391241)) (lf 11745452199) (lf 123709085556881) (lf 8523833435)) (node (node (lf 83418980840616371454885892) (lf 109962706092076) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 170427993702438) (lf 14832853203) (lf 3457297)) (node (node (lf 10805829787) (lf 15435874371) (lf 10805829787) (lf 10805829787)) (lf 103915996946589) (lf 123710025179297) (lf 3375425)) (node (lf 30239321546787) (lf 8486430125394151096454) (lf 62129856897071) (lf 3162479))) (node (node (node (lf 385041) (lf 10201194520) (lf 385041) (lf 385041)) (lf 62125695672337) (lf 51132995624981) (lf 208915598770268)) (node (node (lf 118209782161559) (lf 116560312827956) (lf 118209782161559) (lf 118209782161559)) (lf 136901614297269) (lf 53332555767837) (lf 3195163)) (node (node (lf 53330676293663) (lf 138551887888456) (lf 53330676293663) (lf 53330676293663)) (lf 140200551866527) (lf 1603340847549022244) (lf 3457353)) (node (lf 1384489) (lf 972891882211819656) (lf 62129856946225) (lf 3252619))) (node (node (node (lf 3288604689) (lf 13087506460) (lf 3288604689) (lf 3288604689)) (lf 132503030833297) (lf 9076798002144061571270) (lf 1148555359906676926)) (node (node (lf 6789122479188201341064) (lf 126456051843126) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 136901614182553) (lf 139103053717709) (lf 3408169)) (node (node (lf 88521223381137) (lf 2031830) (lf 88521223381137) (lf 88521223381137)) (lf 106115288670369) (lf 7449960491) (lf 3375445)) (node (lf 101166882300040) (lf 5167947789) (lf 811091) (lf 3506559))))) (node (node (node (node (node (lf 1589382) (lf 10470088732) (lf 1589382) (lf 1589382)) (lf 58827831877675) (lf 14832771277) (lf 2023635)) (node (node (lf 10805715081) (lf 123155772080156) (lf 10805715081) (lf 10805715081)) (lf 3691421747) (lf 9076798001593970114710) (lf 3227907)) (node (node (lf 32437673631771) (lf 12482797626) (lf 32437673631771) (lf 32437673631771)) (lf 1414197357163462698) (lf 9298167940976811278492) (lf 3244331)) (node (node (lf 123708011454621) (lf 16644833376) (lf 123708011454621) (lf 123708011454621)) (lf 869299194036617376) (lf 1941613) (lf 3539285))) (node (node (node (lf 1368199) (lf 1105999) (lf 1368199) (lf 1368199)) (lf 1062952877965025420) (lf 1712209) (lf 16712122584)) (node (node (lf 29139004497941) (lf 123156577386536) (lf 29139004497941) (lf 29139004497941)) (lf 1387137825643986964) (lf 136904298930377) (lf 3227913)) (node (node (lf 121506840682645) (lf 138551351017536) (lf 121506840682645) (lf 121506840682645)) (lf 103916399665309) (lf 1843297) (lf 3359031)) (node (lf 3557072931) (lf 5704884293) (lf 139104127639725) (lf 3424613))) (node (node (node (lf 900803498022609030) (lf 17046757502) (lf 900803498022609030) (lf 900803498022609030)) (lf 1450033) (lf 8265082710607389065360) (lf 16980599019)) (node (node (lf 98966516727957) (lf 126455380754476) (lf 98966516727957) (lf 98966516727957)) (lf 105015777091735) (lf 14698569883) (lf 3227925)) (node (node (lf 12819095707) (lf 2031811) (lf 12819095707) (lf 12819095707)) (lf 106115691405487) (lf 1013430876934635680) (lf 3522881)) (node (lf 30239724199971) (lf 1477224663142154308) (lf 110620845065368920025317422) (lf 3309935))) (node (node (node (lf 1433745) (lf 131951596797976) (lf 1433745) (lf 1433745)) (lf 91880723694654925561987088) (lf 1531270608053633044) (lf 139104060407996)) (node (node (lf 1253401) (lf 16644472884) (lf 1253401) (lf 1253401)) (lf 136901614297257) (lf 51132995575837) (lf 3490077)) (node (node (lf 53328528777233) (lf 15435874383) (lf 53328528777233) (lf 53328528777233)) (lf 1581121) (lf 1612349146651181094) (lf 3244363)) (node (lf 10920688686960707141640) (lf 1794253) (lf 13577312605488510795824) (lf 3391869)))) (node (node (node (node (lf 1409392645) (lf 11543830572) (lf 1409392645) (lf 1409392645)) (lf 128654538801323) (lf 15906480325) (lf 1728691)) (node (node (lf 7674638256168252833928) (lf 138548935098396) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3959873587) (lf 119311441764505) (lf 3293443)) (node (node (lf 10404368998033204142098) (lf 13893058618) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 105016045559963) (lf 53332690034719) (lf 3440941)) (node (node (lf 123708011454609) (lf 138553901154406) (lf 123708011454609) (lf 123708011454609)) (lf 581699) (lf 7315742765) (lf 3244383))) (node (node (node (lf 40133852209157) (lf 1753095) (lf 40133852209157) (lf 40133852209157)) (lf 7449485359) (lf 62128917192777) (lf 16711876792)) (node (node (lf 46732801155093) (lf 138549740404776) (lf 46732801155093) (lf 46732801155093)) (lf 103366442524850) (lf 8265118743802991411352) (lf 3162383)) (node (node (lf 2214846491) (lf 1695939) (lf 2214846491) (lf 2214846491)) (lf 139100906021021) (lf 12986944728738600452128) (lf 3506487)) (node (lf 29139809902597) (lf 112163609419970) (lf 139104127393965) (lf 3359079))) (node (node (node (lf 24740957888517) (lf 98966247473176) (lf 24740957888517) (lf 24740957888517)) (lf 62125695688745) (lf 5704933395) (lf 17114816699)) (node (node (lf 30238247673875) (lf 139649520484396) (lf 30238247673875) (lf 30238247673875)) (lf 9076653869361651925142) (lf 68725987057755) (lf 3326231)) (node (node (lf 14966841503) (lf 13422420040) (lf 14966841503) (lf 14966841503)) (lf 106115691372703) (lf 7181492323) (lf 3211591)) (node (lf 88859811120685952352403462) (lf 110514274869385) (lf 132507192058031) (lf 3441009))) (node (node (node (lf 927837191354318982) (lf 92369446043676) (lf 927837191354318982) (lf 927837191354318982)) (lf 132503030849709) (lf 990910679573217476) (lf 210015244730478)) (node (node (lf 1261021641035644936) (lf 12214362166) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 136902151184565) (lf 139103322218715) (lf 3178785)) (node (node (lf 53330676293657) (lf 126458065109076) (lf 53330676293657) (lf 53330676293657)) (lf 175926222913568) (lf 135255904018598) (lf 3457357)) (node (lf 1333091880732508168) (lf 1925339) (lf 132507124990128) (lf 3506557)))) (node (node (node (node (lf 4630814725) (lf 12214919222) (lf 4630814725) (lf 4630814725)) (lf 26941055082509) (lf 663631) (lf 16712130775)) (node (node (lf 82814444134824463330082835) (lf 100066832859176) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 3959840787) (lf 136903762043081) (lf 3449251)) (node (node (lf 119859250970779) (lf 12885450816) (lf 119859250970779) (lf 119859250970779)) (lf 9224227824150619963546) (lf 140202833862875) (lf 3211569)) (node (node (lf 2885984291) (lf 139654889193596) (lf 2885984291) (lf 2885984291)) (lf 1630403) (lf 7584194605) (lf 3375457))) (node (node (node (lf 40134926082057) (lf 15435874311) (lf 40134926082057) (lf 40134926082057)) (lf 11879702695) (lf 101553901283135817486237712) (lf 8389615707)) (node (node (lf 46732801122309) (lf 105564659515436) (lf 46732801122309) (lf 46732801122309)) (lf 103366442524820) (lf 8255135771) (lf 3293455)) (node (node (lf 6375596059) (lf 1753283) (lf 6375596059) (lf 6375596059)) (lf 106115557073053) (lf 1585320401323032608) (lf 3440955)) (node (lf 3020201989) (lf 12027736546106338197510) (lf 62129856929895) (lf 3539303))) (node (node (node (lf 9887797121270329483268) (lf 10201096216) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 62125695672361) (lf 14698602707) (lf 208915598884972)) (node (node (lf 10256632915856606773254) (lf 13087703092) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 106115288719541) (lf 68725718605853) (lf 3473689)) (node (node (lf 53328528793629) (lf 126457259802696) (lf 53328528793629) (lf 53328528793629)) (lf 105015911309487) (lf 195720318304324) (lf 3375433)) (node (lf 819750800968704134) (lf 7969930299079227113608) (lf 8855513644349823500462) (lf 3359091))) (node (node (node (lf 2214731785) (lf 102265050841116) (lf 2214731785) (lf 2214731785)) (lf 132503030833321) (lf 990910679573102740) (lf 1148555360443678942)) (node (node (lf 88520954929289) (lf 116560447045686) (lf 88520954929289) (lf 88520954929289)) (lf 106115288604825) (lf 123709890928797) (lf 3260711)) (node (node (lf 106113677910169) (lf 15034138720) (lf 106113677910169) (lf 106113677910169)) (lf 106115691421873) (lf 7449976939) (lf 3244369)) (node (lf 101166882300070) (lf 7315529805) (lf 1007715) (lf 3408255)))) (node (node (node (node (lf 319495) (lf 1105987) (lf 319495) (lf 319495)) (lf 11068532859376786243596) (lf 1712335) (lf 17114783927)) (node (node (lf 29139004465171) (lf 109962437656616) (lf 29139004465171) (lf 29139004465171)) (lf 102266796671155) (lf 136904298930389) (lf 3522821)) (node (node (lf 10478164982626875818004) (lf 14362869824) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 106115557187757) (lf 140202699579551) (lf 3424565)) (node (lf 24741763391523) (lf 5167980613) (lf 8389501005) (lf 3514795))) (node (node (node (lf 110511187435657) (lf 2031623) (lf 110511187435657) (lf 110511187435657)) (lf 12819226795) (lf 132506252353737) (lf 8523833403)) (node (node (lf 99516339658901) (lf 11543371820) (lf 99516339658901) (lf 99516339658901)) (lf 170427993702422) (lf 16846135515) (lf 3358995)) (node (node (lf 10805829783) (lf 15436636262) (lf 10805829783) (lf 10805829783)) (lf 139100905971885) (lf 123709890961569) (lf 3408193)) (node (lf 56627600613411) (lf 8486466157489704943750) (lf 69826572574767) (lf 3211631))) (node (node (node (lf 385031) (lf 116558433779736) (lf 385031) (lf 385031)) (lf 35737416572945) (lf 46734814781461) (lf 139105000063196)) (node (node (lf 118209782210711) (lf 14362771508) (lf 118209782210711) (lf 118209782210711)) (lf 106115288719529) (lf 68725987057741) (lf 3244315)) (node (node (lf 18143888220177) (lf 14227767375) (lf 18143888220177) (lf 18143888220177)) (lf 140200551833775) (lf 195720318058532) (lf 3490121)) (node (lf 26940786663461) (lf 972891882211803272) (lf 62129856716849) (lf 3449251))) (node (node (node (lf 5436219409) (lf 109961632350236) (lf 5436219409) (lf 5436219409)) (lf 106114751733905) (lf 8191327264458147414166) (lf 1148553160883421374)) (node (node (lf 7969714099905612644488) (lf 131953610063926) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 7084382990303170461848) (lf 139103053717661) (lf 3424553)) (node (node (lf 106113677893785) (lf 16913186940) (lf 106113677893785) (lf 106113677893785)) (lf 7121298999747529801888) (lf 109412288176133265261609002) (lf 3391829)) (node (lf 1400875) (lf 7315628109) (lf 811059) (lf 3539327))))) (node (node (node (node (node (lf 872488965) (lf 11274616839) (lf 872488965) (lf 872488965)) (lf 10994736874783114616866) (lf 15906513101) (lf 2023603)) (node (node (lf 14026940553) (lf 126454307012636) (lf 14026940553) (lf 14026940553)) (lf 3959857203) (lf 123709622509781) (lf 3252619)) (node (node (lf 32437539397651) (lf 13087752250) (lf 32437539397651) (lf 32437539397651)) (lf 1414197357163462682) (lf 9298167940976408625308) (lf 3260715)) (node (node (lf 106113677861009) (lf 138553498501216) (lf 106113677861009) (lf 106113677861009)) (lf 869298094524989600) (lf 7584194667) (lf 3359067))) (node (node (node (lf 1630343) (lf 1695879) (lf 1630343) (lf 1630343)) (lf 1433647) (lf 53331750395977) (lf 16712122552)) (node (node (lf 46731190542357) (lf 126455112319016) (lf 46731190542357) (lf 46731190542357)) (lf 1387137825643986964) (lf 123709622395033) (lf 3178765)) (node (node (lf 8117414157133615939732) (lf 13422362691) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 139100906021045) (lf 53332690051105) (lf 3408183)) (node (lf 29140078370853) (lf 5167947781) (lf 139104396091597) (lf 3457381))) (node (node (node (lf 900812294115631238) (lf 85772107743256) (lf 900812294115631238) (lf 900812294115631238)) (lf 35737416622125) (lf 8855378520966094717072) (lf 16980599003)) (node (node (lf 116558702772373) (lf 131952938975276) (lf 116558702772373) (lf 116558702772373)) (lf 105015642742935) (lf 9224371956933029675162) (lf 3277077)) (node (node (lf 14966579355) (lf 16912449603) (lf 14966579355) (lf 14966579355)) (lf 106115691405471) (lf 843875) (lf 3547567)) (node (lf 56628540137507) (lf 1477220814650114056) (lf 110621361574202983892762670) (lf 3342703))) (node (node (node (lf 1302663) (lf 16644243480) (lf 1302663) (lf 1302663)) (lf 91882494582086001678942224) (lf 12544200348022960848916) (lf 2089087)) (node (node (lf 13745439023113) (lf 138550545711156) (lf 13745439023113) (lf 13745439023113)) (lf 136901614297241) (lf 68725718556701) (lf 3522845)) (node (node (lf 53330676293661) (lf 16107044943) (lf 53330676293661) (lf 53330676293661)) (lf 175926222913568) (lf 1612345298024710182) (lf 3260747)) (node (lf 1333091880732508196) (lf 1925325) (lf 1657386792661942320) (lf 3416479)))) (node (node (node (node (lf 4630618117) (lf 12080021511) (lf 4630618117) (lf 4630618117)) (lf 1417261) (lf 13758931085) (lf 137455463973042)) (node (node (lf 1543675923) (lf 139648446742556) (lf 1543675923) (lf 1543675923)) (lf 3691405347) (lf 123709622509769) (lf 3326211)) (node (node (lf 10404369013426501148690) (lf 14362820666) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 7010609527555859234970) (lf 69825498701855) (lf 3457325)) (node (node (lf 8264866511433774596240) (lf 16644964464) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 680003) (lf 68726792478765) (lf 3277151))) (node (node (node (lf 22541666230281) (lf 1753223) (lf 22541666230281) (lf 22541666230281)) (lf 3154468903) (lf 53331750363153) (lf 2056315)) (node (node (lf 29139004465157) (lf 98967589650476) (lf 29139004465157) (lf 29139004465157)) (lf 846777897163571348) (lf 6376104027) (lf 3211535)) (node (node (lf 2214846487) (lf 14227767363) (lf 2214846487) (lf 2214846487)) (lf 106115557138605) (lf 1585320401457348640) (lf 3522871)) (node (lf 3557105701) (lf 116561924366530) (lf 1135039063399416012) (lf 3408231))) (node (node (node (lf 42333143932933) (lf 100065759117336) (lf 42333143932933) (lf 42333143932933)) (lf 62126769446959) (lf 12470404363979179180050) (lf 16846119099)) (node (node (lf 30238650343447) (lf 100067638165556) (lf 30238650343447) (lf 30238650343447)) (lf 9076626847213796245654) (lf 53332555816989) (lf 3375385)) (node (node (lf 1318945) (lf 116561655005256) (lf 1318945) (lf 1318945)) (lf 140200686117047) (lf 6913024035) (lf 3227975)) (node (lf 100617059377319) (lf 119311039013063) (lf 140203907735727) (lf 3457393))) (node (node (node (lf 1187857) (lf 94568469331996) (lf 1187857) (lf 1187857)) (lf 106114751783081) (lf 990910679573217428) (lf 210015244730462)) (node (node (lf 1261025489527685128) (lf 13087719478) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 101716973658265) (lf 139103053766869) (lf 3359011)) (node (node (lf 53330676293649) (lf 131955623329876) (lf 53330676293649) (lf 53330676293649)) (lf 175926222913568) (lf 135255433986214) (lf 3539277)) (node (lf 1333091880732491784) (lf 1053962173398220994) (lf 1085498367919390896) (lf 3539325)))) (node (node (node (node (lf 78582687194285503361908741) (lf 12483354682) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 59926672416805) (lf 647239) (lf 16712130743)) (node (node (lf 1220629) (lf 105564391079976) (lf 1220629) (lf 1220629)) (lf 12282405043) (lf 119311441666201) (lf 3457285)) (node (node (lf 1286173) (lf 13087801408) (lf 1286173) (lf 1286173)) (lf 9224218816401005428890) (lf 140202833862871) (lf 3309873)) (node (lf 2886000675) (lf 1728707) (lf 68727060930637) (lf 3408225))) (node (node (node (lf 79791760533807327459983364) (lf 15436144742) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 12819243183) (lf 101553901350691461298487312) (lf 8389615675)) (node (node (lf 83417800140907063963435012) (lf 11543273516) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 1499191) (lf 104576584825608357357961242) (lf 3326223)) (node (node (lf 6375596055) (lf 15033172035) (lf 6375596055) (lf 6375596055)) (lf 139101174472877) (lf 123710025212121) (lf 3522875)) (node (lf 3557072901) (lf 127008023060679) (lf 69826572574827) (lf 3359083))) (node (node (node (lf 95118293082253) (lf 13087473688) (lf 95118293082253) (lf 95118293082253)) (lf 35737416605713) (lf 981902380739748034) (lf 208915598884956)) (node (node (lf 100615985504407) (lf 109963242962996) (lf 100615985504407) (lf 100615985504407)) (lf 101717107974313) (lf 53332555767885) (lf 3490073)) (node (node (lf 35736342749209) (lf 131954818023496) (lf 35736342749209) (lf 35736342749209)) (lf 140200551866551) (lf 195720318304292) (lf 3408201)) (node (lf 1035923583082487942) (lf 936859236700815496) (lf 9372026984762365821102) (lf 3391859))) (node (node (node (lf 3288473609) (lf 105563585773596) (lf 3288473609) (lf 3288473609)) (lf 106114751766673) (lf 122610110882003) (lf 1148555360443678910)) (node (node (lf 101715094462601) (lf 14362787894) (lf 101715094462601) (lf 101715094462601)) (lf 136902151184553) (lf 139103322218701) (lf 3326247)) (node (node (lf 123705863954585) (lf 15436791910) (lf 123705863954585) (lf 123705863954585)) (lf 106115691421857) (lf 7315742763) (lf 3342673)) (node (lf 101166412513416) (lf 6241755205) (lf 1007699) (lf 3441023)))) (node (node (node (node (lf 581639) (lf 1597575) (lf 581639) (lf 581639)) (lf 97318390292621) (lf 1695943) (lf 16577781975)) (node (node (lf 46731190509587) (lf 11274936360) (lf 46731190509587) (lf 46731190509587)) (lf 1482805) (lf 123709622493337) (lf 3547567)) (node (node (lf 10478164982626875768844) (lf 123158187999296) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 106115557187741) (lf 8265145767599913156766) (lf 3473717)) (node (lf 29139809902627) (lf 5704851525) (lf 8389500973) (lf 3539297))) (node (node (node (lf 110512261177481) (lf 2031751) (lf 110512261177481) (lf 110512261177481)) (lf 16040452267) (lf 123709085524113) (lf 8255266875)) (node (node (lf 117108525703317) (lf 116559775957036) (lf 117108525703317) (lf 117108525703317)) (lf 1396146124410372118) (lf 14967070931) (lf 3490067)) (node (node (lf 12819112095) (lf 16107044931) (lf 12819112095) (lf 12819112095)) (lf 139100905971869) (lf 1013431976714764448) (lf 3440961)) (node (lf 30239724216359) (lf 1646665) (lf 69826438324327) (lf 3244399))) (node (node (node (lf 9961593105864873607174) (lf 14362542104) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 62126769446953) (lf 51132995510293) (lf 139105000063164)) (node (node (lf 819742003801809030) (lf 123157382692916) (lf 819742003801809030) (lf 819742003801809030)) (lf 106115288719513) (lf 53332555702301) (lf 3277083)) (node (node (lf 35736342732825) (lf 14228774996) (lf 35736342732825) (lf 35736342732825)) (lf 140200551833759) (lf 1892455) (lf 3539273)) (node (lf 22542605918217) (lf 876611) (lf 62129722499121) (lf 3187075))) (node (node (node (lf 82209907429036952849055752) (lf 10469629980) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 132504104607889) (lf 9076798002144061571222) (lf 3162371)) (node (node (lf 7969822190145161576584) (lf 16644489270) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 9150418326558640242840) (lf 9298167940976811344076) (lf 3457321)) (node (node (lf 123705863938201) (lf 17047404670) (lf 123705863938201) (lf 123705863938201)) (lf 869299194305118384) (lf 16040960235) (lf 3424597)) (node (lf 32438747504683) (lf 6241755149) (lf 679987) (lf 10200743943))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x14d24cbc6070559 0x15924ccc42909be 0xab24cdc1c90b76 0x1f7c389499d865e) (w 0x17c13387138d5a 0x267e3f3871a84cf 0x1a3a4d0c7250579 0x1952347c0030d22)) (q (w 0x1a5438e49a38c6e 0x265e1998996934b 0x19724d3c3330cbd 0x1f6c3b249a989e6) (w 0x26ae00183e10d0a 0xd824d6c0970565 0x1df24d7c06300ca 0x1a7c3a249b18fce))) (q (q (w 0x26ce14282a28e8b 0x1c7c4dac7d10f4d 0x1a124dcc557136f 0x1a1e00186858d0e) (w 0x15408389bb8d56 0x1aba02ac11f023a 0xc02f86830fc2 0x1340838105137b)) (q (w 0x189a4dfc11f023a 0x1f7439f49c185b6 0x208c49480049387 0x24a63f987249047) (w 0xd9c15d89c58e76 0x1eb24e3c2510386 0x15943d087ad8fe6 0x151c0d581c30aae)))) (q (q (q (w 0x272e17886269393 0xb9c4e6c4a30c51 0x27463f387e4939f 0xdac32b89d38e7a) (w 0x275e4e9836a93ab 0x25424eac16d13a9 0xa1c15149d98922 0x277634d878293b7)) (q (w 0xa8c4efc9a50fd1 0xa824f0c2870cb2 0x184431349e3835e 0x279e176862693cb) (w 0xa824f4c2f70c4d 0x69c15049eb8366 0x17c34886b693db 0x1a8235bc7530d23))) (q (q (w 0x17c01c86ad0fbe 0x27c63ea860093df 0x195a4f9c2f90c4d 0x277439049f589ce) (w 0x1f543f987e293ef 0x1b423eac6010cae 0x27ee38d89f98fce 0x1c8a4fec45108f5)) (q (w 0x7442b747238d3e 0x1ca63ee872893ff 0x114423f4a018fee 0x28160af83709407) (w 0x1fc2503c2970559 0x1a7c39747f18fe6 0x282630a862a8e5f 0x18aa3d8c7dd0f61))))) (q (q (q (q (w 0xc9c1564a0b8c2e 0x283e3f887c8941b 0x1202508c9d10f95 0x1cf41b84a1388a2) (w 0x285e3f38796942b 0x286629787e58fca 0x1e6a50dc2f31399 0x28763a1879b8f3a)) (q (w 0x274c1b84a1f8a5e 0x288e30986269443 0x1982512c4f308dd 0x184c3124a2789fa) (w 0x28ae30382b09453 0x28b614b82db0561 0xf8435787e10ec5 0x1fcc3674a2f80be))) (q (q (w 0x28c607587258e4a 0x28ce30a848b0c51 0x18b251ac9290df1 0x1fc43ca4a3785da) (w 0x28ee179862c9473 0x1bd251ec2db1415 0x158433646f58f86 0x247419988dc8ac3)) (q (w 0x125c4bd4a3f8cc2 0x272a24bc8230956 0x17ec2ad4a418c22 0xbac17788969487) (w 0x1a543bf846885df 0x291e0608474948b 0x1c1e36f87c30e0d 0x12524c0c10569)))) (q (q (q (w 0x1e92483c907102e 0x257c03647a58fba 0xbe4316495f9056 0x2284526c4a31497) (w 0x2946255862c949f 0x12529c2990559 0x1c0a44dc89b1012 0x267c39e47038fc2)) (q (w 0x1a643d3855894ab 0x1a4c50a4a578e3e 0xa9252cc7a3142b 0x285c3be4a5b94ae) (w 0x1f743864a178a6a 0x20fc4a2800494bb 0x20ec4a08004928b 0x250652e871c9077))) (q (q (w 0x1b6a385c7e70e15 0x297636486db8fc2 0x1252fc3b70add 0x196240dc81b122e) (w 0x100c1d7491789ce 0x197a1edc3db07b2 0xccc1564a618b52 0x299614682ba94c7)) (q (w 0x1e8c34987cb0bd1 0x1f9c3d146938aba 0x12533c7cb0f47 0x1b245cc80d1172) (w 0x1f443874a6984de 0x1b9a535c7eb0e1f 0x1a6438f46e78d3e 0x29be1a582c894db)))))) (q (q (q (q (q (w 0x1b2538c6130ad9 0x1fb2539c237027e 0x181c1684a758f3a 0x73c537834b05a3) (w 0x1e9c3e8878094df 0xd1e1a3806c94ef 0x29e61c9839507b1 0x29ee1a7861d0ced)) (q (w 0x156253ec02903f5 0xa141524a7f8a8e 0x1eac39182a49503 0x200442b80049507) (w 0x2a163e887ea90af 0x29ae10e8a6b0ca9 0x2a1e30986150779 0x195a544c5f70cad))) (q (q (w 0x167c32a4a8b8c6e 0x23540024a8d8c62 0xedc30f848091ab 0xc663268318951f) (w 0x19723a8c7c30ea1 0x172c33b4a918c86 0xaa450a871a9527 0x1034205865c942b)) (q (w 0x2a5e3088624952b 0x1b8a54cca550551 0x27dc15346e38fce 0x20ae41580049537) (w 0x119254ec49510bd 0xd0c1664a9f93ee 0x2a8e54e862c9543 0x1b2552c4d90a69)))) (q (q (q (w 0x1f8a553c35106a6 0x2aae3378aa98fe2 0x2352556c8050009 0x21ec55648d59022) (w 0x20ae498882a90f7 0x20ce41989390009 0xbc4156417f82fe 0x3ee0be80fa9263)) (q (w 0x251449cc2fb14a1 0x2abe1ab82cc955b 0x18b2558c32d0cc1 0xd141a34ab385f6) (w 0x13f4228846e868b 0x23bc0024347817e 0x145c30d867891df 0x24d649a8004956b))) (q (q (w 0xa9a496c92d0009 0x1a6c3724ab7850e 0x1b963b183e08d37 0x1782063c0c70565) (w 0x17e432b4ab98b72 0x1dfe3ee877e9577 0x288432b4abd8fd2 0x2b060d788e4957f)) (q (w 0x1564561c9b70541 0x19ba562c5f50bf2 0x18f41824ac78bf2 0xa8c2ff84649593) (w 0x130c2904acb815a 0x1d41b74acd828e 0x18c0c94acf80ee 0x1f743f441918322))))) (q (q (q (q (w 0xa9c4ef86548327 0x18c432a4ad1850e 0x2b5621885e895a7 0x155a56bc7e10d05) (w 0xa1c1504ad98a8e 0x1a043b083e095b7 0x22411c806c8d03 0x9fc138806c8ec3)) (q (w 0x2a4e3218a9295bb 0xbd456fc04103f5 0x2b8e1db856a95c3 0x1b2572c9290fc5) (w 0xccc3304ae781ae 0x19fc3ef86c095d3 0x1b205cc0030172 0x2bae0a086c18112))) (q (q (w 0xe12529c31b14a5 0x2bb60c3827d05ea 0x2bbe208858107dd 0x2bc614d83430625) (w 0x7aa579c0ad0551 0x50c0894af58386 0x193e188830f0c9e 0x16cc2dc856d110d)) (q (w 0x2be60e181e695ef 0x2bee2ab85f50ca9 0x2bf600d801d057d 0x195457fc9d306d1) (w 0x2aac32a4b018c6e 0x70c15d4aab8c6e 0x297e3098a5e9607 0xf22582c0db059d)))) (q (q (q (w 0xa1c4f64b07885a 0x19642fa85569613 0x1a643f487a71617 0x1a5638e871f0d2a) (w 0x1b5a586c9c30da5 0x211400246d78f3a 0x6fc15d494b9296 0xf843458766961f)) (q (w 0x7ba3b3c7890d17 0x3d40f947898352 0x2c46321894a81eb 0x1992589c0ad08c9) (w 0xd40784b15866e 0x2c662528624962f 0x18a258dc161162d 0xe7c2344b1d8932))) (q (q (w 0x2c8624a8624963f 0x1192591c25f06e1 0x155a592c5590bf6 0x2c7a593c5470b2a) (w 0x2cae0598b2989b6 0x1572596c16d01d5 0x12ac3154b2f873e 0x2cce06d84809663)) (q (w 0x1bea59ac5470aa9 0x57c1b54b378f46 0x1d963b283e09673 0x1bf259dc42d0a69) (w 0x7bc1b789c39386 0x2cfe50e8534967b 0x1bf25a0c0a71635 0x101433246fd8fba))))))) (q (q (q (q (q (q (w 0x180c3134b43880e 0x2d1e0e882ca968b 0x1bfa4e3c28d138d 0x51c08a46998d32) (w 0x2d2606182ae828f 0x158a5a5c4a30c49 0x27ec0784b4d8a8e 0x1abe357805e969f)) (q (w 0x1b4a34fc69f0db1 0x164432a46d38fba 0x1e9e54287a68db3 0x58429a4a858ca6) (w 0x2d4e3d3855496a3 0x1c4e132871300bd 0x2d5613b826b00d9 0x19545abca110bd1))) (q (q (w 0x2d6e3d2855496b3 0x118a5aec4910c51 0x1bfa5afc659157a 0x17fc23146ff94da) (w 0x1df45b0c2a514db 0xe7c59a471b8e36 0x2cd60d78a808efb 0x2d8e06780cd1379)) (q (w 0x118a5b2c2850541 0x12943164b678bee 0x2dae26c846296d3 0x19645b6c7a70aad) (w 0xb2a5b7c5f90bfa 0x2b40784b718c06 0x2dd619882b496e7 0x11c25bbc7990a69)))) (q (q (q (w 0xaca5bcc2b10c1a 0x10bc1e44b7b8c1a 0x2df627e846e8793 0xafa5bfc6150c49) (w 0xbdc3164b81850a 0x2e162c286629707 0x2e1e07889fb0545 0x151c57c8b370aad)) (q (w 0x2e2e58683709713 0x136407889f90e35 0x6bc0f7471b815a 0xa6419182b293f3) (w 0x2e3e0568b86971b 0xf824e2c9c506d5 0x138432b476b8ed6 0x18aa5c9c6371723))) (q (q (w 0x27dc2314b958c26 0x11fa5ccc2a3172f 0x9cc1bf4b9b8922 0x2e7e30b8626973b) (w 0x10a5d0c2f10569 0x29ba021c08501f2 0x12ec57740f985ba 0x18241cb86610cbe)) (q (w 0x18642e5856a94df 0x1a963ed86a495df 0xa3a5c7db0e95 0x19ba33fc7df0cfe) (w 0xfc0fc4ba38c62 0x8362c1820c807f 0x2e96064850908fd 0x64e38e81930cad))))) (q (q (q (q (w 0x19d238ec81700d9 0x32423f4ba78b96 0x141c1f285029753 0x141e2e5856c8a07) (w 0x10b42f44bab8c32 0x2ebe2fb8460975b 0x29d432d4bb18cae 0x167c32d47838f06)) (q (w 0x108c20e85f094eb 0x2ed614289ea9767 0x19ee33e86030cf5 0xd761ae835f00d9) (w 0xf4a33ec27d14d1 0x27b2534c393072a 0x1a541504bb7850a 0xd2c0364b6f96de))) (q (q (w 0x187c5714bb9869a 0x102c20283d295c7 0x12ec25c847a9777 0x10442bf83ee8977) (w 0x64a5dec5f10be6 0x24f400241938c62 0x23be40a88ee927b 0x2efe2fd845d0ab1)) (q (w 0x2f0615286ff03cd 0x125e1c5cb0be1 0xe4c1d743e987d2 0x29a65348bbc875f) (w 0x15c25dec2851605 0x182c1874bc58b66 0x1f0c359430f862a 0x187c1db8482862b)))) (q (q (q (w 0x2f1e31886568d67 0x11f623e86050905 0xd8a241c7f31341 0xe1a1b1c06500c6) (w 0x1f7c37649a185fe 0x1182376c05f0d5a 0xd244a54bc9977e 0x2f2e311882e8693)) (q (w 0x11f238ec90d0e39 0x277c154490d81b6 0x2f3e53682a2979b 0x12f625e84b90cf1) (w 0xb325e8c60b0cf1 0x1ef25e9c62301ba 0xf842e287630fc2 0xc34286dc8ec7))) (q (q (w 0x4341844685821a 0x9ec136806c97ab 0x9ee3f989f084db 0x155a2d5c5ab0be5) (w 0x22453945f38bfa 0x1cc63f9873093e3 0xf1a39bc7470e6d 0x1a0c0014a73873e)) (q (w 0x2f5e05689da8d07 0x2b5e0018ad70d91 0x14fa18ac31500bd 0x2d9c32b4bd98a2e) (w 0x2f762a3856497b7 0x10845664bdf8b72 0x10e0108042959b 0xeea106c23f0419)))))) (q (q (q (q (q (w 0xe541dc43bb872a 0xef61ca83bc8773 0x148a28fc4210a3d 0x108c2eb45238842) (w 0xeb61c983ac8baf 0x148222bc39708ad 0x940ec45218842 0x75601281d497c3)) (q (w 0x75a2eac4230ba9 0x8ec0ec41d7804a 0x37e01180de83b3 0x382071c02301c5) (w 0x107422240e18046 0x107620e8446888b 0x11a022c0210089 0xe5454340478042))) (q (q (w 0x10862108aea888f 0x34a211c4230ec1 0x6c06a40d38036 0x10de20a843681ab) (w 0xeca219c4150865 0x7c1da43b3803e 0xde00c8036876b 0xeaa01cc0190071)) (q (w 0x106428843ab8716 0x144e20c85128a23 0x17122e3c41b0b8d 0x105421a45c58836) (w 0x113e1c7844e886b 0x7320e5c01d0395 0xa3415e41cd803a 0x2a1e30a8b9a8ec3)))) (q (q (q (w 0x2e7a528c2f914a1 0x644f74aeb85ca 0xf6e53c83da93df 0x27623b1c41b0ec5) (w 0x6c5b149d9894a 0x29a65d98a6894f3 0xa344c6890005 0x1a5c00b40038d1a)) (q (w 0x5e34e80168d1b 0x17a34bc6b100bd 0x1ad402f469d8d5a 0x1ab635d807e80bf) (w 0x25203fc6b900fd 0x1af404a46b18d7e 0x1ad63748138812b 0x66a09cc6eb0271))) (q (q (w 0x1da41f0419b8dde 0x1ae63b6840087c3 0x113a200c76f0801 0x1e1c25b444f8ef2) (w 0x1aee3dc857c896f 0x18022bec7b70af9 0x1f6430046bd8fae 0x2563f980948c03)) (q (w 0x12da0cdc7f30335 0x1fcc2be44b78fe6 0x1afe3e8875a8afb 0x1f3a374c7d10f65) (w 0x1f4434646eb8fa2 0x1ab63e886ac8d1b 0x1aea35cc7d10d71 0x1e743ae46bb8fa2))))) (q (q (q (q (w 0x1ac63ce86b08ddf 0x1af2399c7e70e65 0x1f743ac46bd8fce 0x1c463a387108eb3) (w 0x5a380c7470e01 0x1d1c09c40178e8e 0x1d1e3ef87ba8273 0x1aa234ec7df0d39)) (q (w 0x1f8436146a98fc2 0x1a0e3f086828d87 0x1d3a372c7e10dc9 0x1f6c362474f8fb6) (w 0x1bce3ed86f28d8b 0x1f02227c7db089d 0x1f0c344475b8f86 0xe3c880028d13))) (q (q (w 0xf8202fc79100bd 0x1ce436643e18f22 0x1b8639c86e08d9b 0x1237bc7390ded) (w 0xf8c00243938726 0xe5e1cb800487c7 0x121f5c3eb0009 0xe5400243898712)) (q (w 0x1ce64958004872b 0xfba002c9490009 0xe341d943ef903e 0xed61c683b48767) (w 0xed21d9c4170765 0x209c49643b5882e 0xeee20f83ba8ebb 0xef21dcc41f0771)))) (q (q (q (w 0x940ec43bd883e 0x107e20f844683b3 0xe521c4c81d0711 0x209439c4395804e) (w 0xfbe41383ee888f 0x24d239cc8371279 0x210c0024769905e 0x1db631b8ad0800b)) (q (w 0x1dbe343859d0ec9 0x11ca3bcc75d00d9 0xa1415d47878726 0x1e7614282bc8f23) (w 0x11ca3d9c1af10d9 0x164445444738c1a 0xa2414586868f6f 0xf4220808c8f73))) (q (q (w 0xa6c1ab8318807b 0x11fc30f83ba811b 0x267c393431988fa 0xa143ce82a30883) (w 0xb3431081d68f77 0xdf23e0c29b0592 0x1f023e1c27305ea 0xdf41358b5501ae)) (q (w 0xd0c18e82df0f86 0x93c2c48a2e8f83 0x258c41889bc8f9f 0x182423747d1926e) (w 0x1f660a180e28faf 0x7923edc28d161d 0x297a3eec1bb033a 0x18a23efc2bb0372)))))))) (q (q (q (q (q (q (q (w 0xccc17686610c06 0x1f9e03182808fc3 0xccc1768b450cc1 0x2c0c51488628fe7) (w 0xa341b4873b1252 0x2076425885104a2 0x29e440fc1bb0575 0x253448487db051a)) (q (w 0xac01a802f124e 0x24a436980eb01e2 0x20961b5873b0e7e 0x219a413c0a702be) (w 0x20de413881d903a 0x18fc23184e50ed5 0xc0c18284b50bee 0xa343478a7903fe))) (q (q (w 0x226a181c0cd014e 0x28a444344b5906e 0xda439d89291606 0x222c4368251051a) (w 0x12d625a886f10ea 0x20de309861512ed 0x57c4e389098c4a 0x8042c6821a9257)) (q (w 0x139426987650356 0x6fc15d85ff08c6 0x9440538a790d0e 0x242e4858905019a) (w 0x24ac485828f103d 0x26c4385873b1252 0xbc01580190e7a 0x1cfc36980eb01e2)))) (q (q (q (w 0x29c0af825106e2 0xe5c547481f928a 0x3ac46088c50192 0x1cfc49486d31606) (w 0x22cc1468b390e76 0x2074053815f103e 0x22ac5bf88a2903b 0x1f7c443481d903a)) (q (w 0x1cec4948b031106 0x21b4128828d06d2 0x207443788751116 0x6ac59344b5896a) (w 0x23fc5bf88f68fbf 0xed225ac82b096a 0x28fa20bc4170d6e 0x235a40ec6030c2a))) (q (q (w 0x247a40fc91905da 0x7aa485c8df05da 0xc0a48fc1bb033a 0xe2c29a84150036) (w 0x24b605384db08d2 0x24d62f486fd0f99 0x189249ec2550bd1 0x1b4c5bb4949903a)) (q (w 0x28fe30a897c938f 0x239c1768ad18c52 0x11a24a4c949124a 0x46c0ae8a790742) (w 0x1f6c18380f10376 0x1cdc34f89b10576 0x19bc3fe87f50e5e 0xd406483190a12))))) (q (q (q (q (w 0x1d8208dc0a7051a 0x25ea39bc0ed0e4a 0x18bc58887370236 0x25a44a186610c12) (w 0xccc0538959006a 0x264c488888b11ca 0x2e2208dc9491246 0x6ec53c4b0f8356)) (q (w 0x24a415d87db16c7 0x2dde017802b051a 0x262c3378a011605 0x25ec23f8a8f0a12) (w 0x7fc4de498b8192 0x4b408382031737 0x1b5c1838ac901d6 0xbc393872d0e66))) (q (q (w 0x262c39b87610056 0x1824301862f1622 0x25a441e89430cc2 0x239419980a7051a) (w 0x248c4c989111116 0x219a08dc11b1292 0x21a442688530fc2 0x22bc3f088b4825b)) (q (w 0x22aa39bc8c91196 0x224c44b88ad0fc2 0x24043f088ea91cb 0x239408d88cf11fe) (w 0x20ac25a812d0e6e 0x4b636e810c8237 0x19bc10184b30d09 0xa3431e8ac9060e)))) (q (q (q (w 0x14cc2658512896b 0x1a1c217878d0a6a 0x12d43ee80cf14f2 0x3bc04d80ab019e) (w 0x1244442816d104a 0x1bf43cd87db1106 0x24a439887f10da6 0xda439d873f0e86)) (q (w 0x21fc43c887d006a 0x94441388751006 0x24cc4b08b768e6f 0x1b4c07880eb121e) (w 0x57c1b8873b0e7e 0x12544418251014e 0x2ddc07547378e6e 0x1cec39f86d301e2))) (q (q (w 0x222c053815f06d2 0x1cdc4a189691222 0x279c46e473784a2 0x189a3c6c81d123a) (w 0x1f6c4df47dd9216 0x47c02587e1923e 0x1b5449486e30d32 0xd458d86cf0da2)) (q (w 0x206448a891b1232 0x20660b084db014e 0x10644f3880f0fc1 0x11a4297804b0716) (w 0x26c434c8799023e 0x1b5436989290dc6 0x29c07886cf0da2 0x189a3f0c16109b6)))))) (q (q (q (q (q (w 0x20643f08035103e 0x20743c684910fba 0x239c51f89e68fbb 0x23423eec7dd124a) (w 0x1f8648189130fe6 0x206643887f310ed 0x20643ee84950f19 0x12544be478d8fc2)) (q (w 0x1e343f0888d0fba 0x4243c785108f1b 0x1f6c183866f062a 0xa3449487310fe2) (w 0x1f86284852e8fbb 0x251240cc1bf16c5 0x1e3641587370f1a 0x19b428582050ec5))) (q (q (w 0x2076146863d1592 0x20744358b11174d 0x109c216850910ca 0x136c0b385350a5e) (w 0x19b240ec86310aa 0x124442f481f978a 0x1fc442c881d10c2 0x1cc43ed87430f36)) (q (w 0x24a458188630c26 0xa3412883690e76 0x1fcc429481d953a 0x21344238867103a) (w 0x20ac3c6886910a2 0x125447b478d8236 0x1b4c078803511e2 0x9440af83710e7e)))) (q (q (q (w 0x1fcc475481d814e 0x24044278873103a 0x20ac3c688cf11fe 0x1254460478d8236) (w 0x20964378827103b 0x22c441287f31169 0x232446588af1096 0x1e3608d882b0f1a)) (q (w 0x136c29a83c308d1 0x1254248889d114a 0x1b4c3cd80f11146 0x1cf439f87431362) (w 0x2124053815f1672 0x20943f98896904b 0x224c43688ad1156 0x46e415811b0f1a))) (q (q (w 0xaea3c6c035160d 0x24dc4b188259032 0x10541c58824904f 0x209c26d853508d2) (w 0x3c4075802b005e 0x11242324827814e 0x3241ec8a8f0732 0xedc07880eb0052)) (q (w 0x24a4581890887b3 0x21ec1468b390e76 0x11264a28857120e 0x29c58b89d9104d) (w 0x24a44d886d30f36 0x1cec39e873f0e86 0x21ec146815f1672 0x218624a887c90a3))))) (q (q (q (q (w 0x215c4158851120d 0x1d82224c449128a 0x24aa412c28d104a 0x205c40288010e6e) (w 0xadc415811b101a 0x1cde12883688237 0xda418387330e79 0x12410e480584a2)) (q (w 0x40c39e81290e16 0x2036128880506d2 0x5a435684310a21 0xc543c585c5005e) (w 0x12436f86db0eb6 0x12cc1028129021a 0x9444028ac90206 0x1ab620d863d022e))) (q (q (w 0x2c5c1e5845f0a69 0x34a22fc035085a 0x19ba40bc10d14ba 0x1cc43f8866d0d5a) (w 0x1ab639b873b0e82 0x1ab446283950add 0x33406781b9037e 0x2c0c3b08afd0576)) (q (w 0x1cdc45c46ad851a 0x2c4435689290e76 0x1ab633086030c5e 0x189a22fc16d08bd) (w 0x24a45818851906e 0x22bc17e87370e76 0xd9415b86ad067e 0x6a425a46ad851a)))) (q (q (q (w 0x1d8440680930266 0x18bc5888585100a 0xa3408b86610cca 0x1cec3f887311252) (w 0x21543ff833f0e6e 0x241c356884b109a 0x21e425a411b8236 0xc38482068353)) (q (w 0x12d62a088328007 0x19bc212816d0a12 0x1cec3fb85e906de 0x1cac49487290dd6) (w 0x148403585d68d5b 0x6e424884850ae6 0xaec06487690e72 0xe5414687611606))) (q (q (w 0x189441d825f0d5a 0x191c58885850b52 0x180c31786430c8a 0x1ab633086650c12) (w 0x2622402c429145d 0xd04356480d8ada 0x112448386ad90ae 0x1afc36a411b8236)) (q (w 0x17c3e285c48893 0xc2c118857b0dab 0x2cba3e2c63d0cda 0x46c002484d8b2a) (w 0x43438382068237 0x21ae2488a288e0f 0x220c443816d110a 0x1cf45818b3906d6))))))) (q (q (q (q (q (q (w 0x234638c899f1252 0x25b2472c0ad0545 0x1cec4948b031446 0x23944408b391217) (w 0xa1442b86ad11a2 0xadc1b2829f05fa 0x1cf44cf89ec8d5b 0x234642588818e6e)) (q (w 0x23140b6886b1185 0x2c0c39b836b1182 0x1c644cf89290e7a 0x22fc4858736921f) (w 0x1ab4468890f11ca 0xd9414f82fd050a 0x1892356c907056e 0x5b44c388d18922))) (q (q (w 0x2c0c1b5897d106e 0x1c644cf89290e7a 0x21a448980ad13b6 0x46c14286ad12e6) (w 0xdcc33b411b928a 0xc12356c5cb0c4e 0x26fc3b582030c7e 0x42402580510d22)) (q (w 0x1cc408e811f020a 0x18fe390869b0e32 0x16f415d8a010cd9 0x1124078490b837e) (w 0x198430582b2921f 0x206c3f988d49223 0x245622684628fe7 0x7ba48dc6150c4d)))) (q (q (q (w 0xea4412802f04c2 0x16cc406855d0716 0x19bc33681b90832 0x1a644da8b030f22) (w 0x1c6438f89290fe2 0x16a430181af054a 0xcdc58a86610b0a 0x2036056863d051a)) (q (w 0x230a48fcb091171 0x2a1c1d888bb0f1a 0x2304462848514be 0x5844134923906e) (w 0x12c3ee88278a4a 0x40c024812915ee 0x69c12a8307043a 0x19842c286091246))) (q (q (w 0x1bbc36b87310cca 0x1c3c390879b13ba 0x20dc3368afd0e3e 0x1d8406780c91606) (w 0x142449487910372 0x1c643f8866f0832 0x1f7631e828d123e 0xac18a816b171d)) (q (w 0x21bc08681a90dbe 0x33c0668afd104e 0xc1c25984190ec2 0x6a631e866f051a) (w 0xbc491c1a703dd 0x1c0c18a820704a6 0x6a4288878b0f1e 0xce456483070966))))) (q (q (q (q (w 0x1cc448585b70fba 0x1c843cd89dd0dae 0x19b457e871f0d32 0x1e440dd8761019e) (w 0x1fc433784191252 0xa34406891f0e32 0x209c08641a98c7a 0x12cc3c786df0a22)) (q (w 0xc1c10285c50eb6 0xa34581863d1592 0x6fc3b080cf019a 0x15b4462475b8f22) (w 0x6e42d981a90eb6 0x1e44337866d106e 0x1b5c4ee879b1606 0x1c8449487310fe2))) (q (q (w 0xa34406891f0e32 0xf620d4c82b0c7a 0x2d040b088bb092a 0xf6658188c51182) (w 0x230c3adc49117b1 0x2334460886f07b2 0x1eec5bb81ee87b3 0x21e443f8255034e)) (q (w 0x1c7c38c8699015a 0x3aa3eec28d11ca 0x12c0268161125a 0x1c6439880ad0fba) (w 0x1c843cd89dd0dae 0x95410d8203043a 0x239438f870f034e 0x1d6c44147dd851a)))) (q (q (q (w 0x1892406c885111e 0x41c58b87d113b2 0xc0a08cc119020a 0x1894248893312c2) (w 0x2bf406680cf0fa2 0x2034025804d0f76 0x87410d82030fba 0x2774056858504aa)) (q (w 0x20dc38f870f0e42 0x1cc43ed81a71606 0xa3447287191252 0x223c35688868607) (w 0xe3c31f46ad9112 0x14bc23180190832 0x2b40b084db171e 0x2394390879b13ba))) (q (q (w 0x12c02681188c7f 0x254a08cc585043a 0xac34683a1092a 0x1a323eec7d112ea) (w 0x1a5c01a86870742 0x24cc4b0882d12a2 0x1a363ee8491094a 0x80c08c82530426)) (q (w 0xc1c1828105020e 0x12444b041198e1e 0x1a3402687d114f2 0x872109c0cf019a) (w 0x84c346c2530096 0x1e4423281bb0716 0x242408c85f70f76 0x1f6c18186ad0c7e)))))) (q (q (q (q (q (w 0x2c0c41b83d9034e 0x1cc436b89dd0e1e 0x1c64390871f1252 0xcdc14680ad11ca) (w 0x19742c286610672 0x206c0d4882b1622 0x113406680948233 0x6a601581ea812b)) (q (w 0x66e101854f0335 0x46c42b81190fe5 0x3ac0178a788233 0xd40f7411b81e2) (w 0xbc0b580f08427 0x142c2878a2e8607 0x1b7c1038bd487b3 0x18fe02f83150e12))) (q (q (w 0x2512356c4410549 0x185446841198232 0x46608c89068fbb 0x159a3f9c39f1649) (w 0x12406c1c30a8e 0x16e433641198232 0x222624a862a904f 0x75a447c3970c1d)) (q (w 0x135c3b548cd8abe 0x8e42ea48d18996 0x16542168692923f 0xb84313469384aa) (w 0x28405a89aa9257 0x15ac12081d4925b 0x25a60dc856e9293 0x20ca4c5c2db140d)))) (q (q (q (w 0x1b4c22f49bf82da 0x1d0c3cd873f0eb2 0x276631e882688bf 0x28fe05384db08c5) (w 0x297606e852108f5 0xdc2543ca670bc5 0x26c4234445f88be 0x2bde30a8b20953b)) (q (w 0x117e12f816d08bd 0x3824e0c6171381 0x2c1e16582cf0292 0x2352584c1ab0aad) (w 0x4644778b159382 0x1b444d88b1e9643 0x2dde3d5855896c7 0x2d025d3c7a30ead))) (q (q (w 0x2d0605384db16c6 0x2d8e21a86810ee1 0x267c5d9c73d06d1 0x69c50a4bc593b6) (w 0x2f8e374871e97b3 0x1ee41d982a50ac6 0x29742404be58e9e 0x2f9e52a836a94bb)) (q (w 0x97c5e2c0ad1789 0x640764be9920e 0x2f144834beb8036 0x16a62d4883a978b) (w 0x16a4332834110f5 0x2f9c4ed4bed82be 0x2fb448380ad17df 0x1fcc40e88ba97db))))) (q (q (q (q (w 0x1c7c31289dd136a 0x22c44ed86170e42 0x9445f688b3035e 0x20765f480ad178a) (w 0x2d14459c2e111dd 0x24725e2c81b0cc2 0x1fcc48c8be9892a 0x1c8438f89dd136a)) (q (w 0xa1c0d7862511ca 0xcdc47589030c2e 0x24aa5e2c0ad178a 0x24644788bed8c2e) (w 0x22d45f688b09233 0x41c06586b0916b 0x1dac3438691089a 0x80c0ff82050eca))) (q (q (w 0x23ba358c0ad050e 0xd345aa4bf197da 0xb845f9c3870702 0x81434086a697eb) (w 0x2fde10e821b00a6 0x1fcc3128be91231 0x277405688eb0c2e 0x2bcc38f89b50e42)) (q (w 0x1343584be9834e 0x1a3410e821b00a2 0x2bcc38f870f0e42 0x2fc45f446b1834e) (w 0x2c4a387cbc5116a 0x1c8c4ee82a50bfe 0x22d62ac87ab0f52 0x215c590881d0e1d)))) (q (q (q (w 0xcfc33041198232 0x46608c882a8e1f 0xab240eca0f0bc5 0x19c2590c33305aa) (w 0x118a5e2c5e70a52 0x155a5f4c44b0996 0x19aa5f8c5870a92 0x4644a24bf98b72)) (q (w 0x2fee37981cc8233 0x125fec0970561 0xcdc5f941198232 0x72c37a86de97e7) (w 0x8cc0cb84b3021a 0x19bc33680cd019e 0xaec564830713b2 0x24a439887f10ec2))) (q (q (w 0x18f4146836b0e76 0x1d843928b2c8deb 0x2d7630a8b5c97ff 0x1b9208cc1191135) (w 0x30065f8855d074a 0x18f4601c5bd0cd9 0x152c5df827a980b 0x143c3374c078342)) (q (w 0x9ea605c63d1813 0x19aa606c38f0722 0x5c2607c41b0832 0x4c433741718dda) (w 0x1bb656b80d48263 0x2b5e22584af08c5 0xda2608c16906dd 0xe2c2324c138496))))))))) (q (q (q (q (q (q (q (q (w 0x2b5c25b4c15871e 0x12de225810909a6 0x1bc256bc2971641 0x10642994b218d06) (w 0x92c1b74c17882a 0xcf419f886e9833 0x306e12f836890df 0x30761f983f108d1)) (q (w 0x307e14b82d5055d 0x308600d801901dd 0x14ba611c16d06d5 0xa344764c258996) (w 0x240f64c27981a 0x59c1b5400983ce 0x5960b285349853 0x155a615c333140d))) (q (q (w 0x1ee43b24c2d8342 0x30c65888660985f 0x30ce017815d01e1 0x1192129c25303dd) (w 0x1dac347844d0136 0x30d62c985870aa6 0x2fc460085930dc9 0xac0d881ee9803)) (q (w 0x30e60b48696986f 0x206615d88190579 0x30ee0ce81bb03cd 0x1a1c3c4c02b0f11) (w 0x16d42b14c3d9876 0x3106247853e987f 0x30565f58c15145d 0x204a616c54b1859)))) (q (q (q (w 0xe2c2304c4395fa 0x10642954c45871e 0x6641854c47882a 0x1d9c274419984f6) (w 0xdf45e98b548617 0x1d9e2e0866c89d3 0x9a2624c44b08c1 0x67c34142698e2e)) (q (w 0xea40d88b248e2f 0x28ba592c7a31362 0x145c6204c039806 0x312e2238c149883) (w 0x31363b2854b0d0d 0x17262e4864b0ce9 0x313e14680cf0579 0x1d8a5eac57b17a9))) (q (q (w 0x4dc2974c51845a 0x9dc5534c53825e 0x2c22553c381070e 0x1d1439b4c558a92) (w 0x1fa43bf846098af 0x291652287e898b3 0x2afa62dc39515dd 0x2afe31b816d04be)) (q (w 0xa345818a0113b1 0x275626c89d498bb 0x47255fc4d9157d 0x9ea62fc10502a2) (w 0x5ac5524c618af2 0x97c5024aa58862 0x1afe35f8780940b 0x291626c8a450ca5))))) (q (q (q (q (w 0x2222631c6111631 0x283c2f34c658c2a 0x2a9e1978aa698cf 0x31a62cc825516b1) (w 0x112c2688c590cad 0x29c0af8b1698b3 0x15542fd846098d7 0x15ba637c39f18db)) (q (w 0x2c224a4c6131292 0xcbc1c34c718b3e 0x18542564c7384f2 0x31de4ef8a8a98eb) (w 0x6c43474c7997ae 0x11345df876b180e 0x11842ce858b0bfe 0xe7c58f8c6f18b2))) (q (q (w 0x1fa43d2877f0fc6 0x28ba603c4d90cae 0x31be2348be90736 0x31ee07880971459) (w 0x31f632a89df0541 0x178263fc591035e 0x1952508c6551422 0x167c640c9b50fd6)) (q (w 0x1b4c3cc4c8398e2 0x321e50785e0990b 0x196a43ac33110e9 0xa443414a219442) (w 0x16545c44c89851e 0x3152645c1ab04aa 0x74c5734c558b1a 0xb7c5dc82cb059a)))) (q (q (q (w 0x2b9e303856a83a7 0x1caa646c3ad08d9 0x1adc1d94c8f8dd2 0x1ade2b285630382) (w 0x1d9245ac1af1169 0xa92648c3b30e9e 0x22d42fe85fb153e 0xa6c55048b5835e)) (q (w 0x267c4d88aca953f 0xa6419182ac9543 0x185c17086289597 0x32560db82a49927) (w 0xe7c58f8a770ab9 0x2b2e1788aca992f 0x27f630a848b13f9 0xdaa64cc16d171d))) (q (q (w 0x142418c4c9b82b6 0xe4c5bc4c9d8192 0x327e4e181ec96f3 0xeb2650ca950759) (w 0x84a205c46f0816 0x181c3144ca384be 0x329e0b080ea994b 0x32a630886430c1d)) (q (w 0x22d2655c49d0c51 0x1c0410948b5815a 0x1bfc1094cad8f56 0x32be53b84608dff) (w 0x84a658c0ad0f75 0x122c3124cb384aa 0x32de13e8386996b 0xdba65cc6090cbd)))))) (q (q (q (q (q (w 0x12843124cbb82da 0x198265fc613197b 0x278a660c64709de 0x16542f14cc3850a) (w 0x331e52a82a2998b 0x33260b380b306e2 0x189a2f3c42d0bcd 0x28741b74ccb85ca)) (q (w 0x333e17d8626999b 0x24b626584d71259 0x2b62668c5ff1031 0x10c44024cd3835e) (w 0x19ae31d866a900b 0xf6420b839d0789 0x335e31d8a2e99ab 0x209c338863907b1))) (q (q (w 0x11442364cd98b72 0x3376127836e99b7 0x335a3aac7ad0ea9 0x319c3384cd78c72) (w 0xaba633c5bd049e 0x3042374cdf867e 0x338e07180fe99c3 0x1a74672c6a700a5)) (q (w 0x33a650e853299cf 0x177440286390cd9 0x52e0a580de99d7 0x283e3388a0f0bcd) (w 0x11ea663ccc71845 0x1e720a5c4810296 0x10b42994a319462 0x2f465e882cc99db)))) (q (q (q (w 0x2b4a677c14f06d9 0xbcc5984cf193ae 0x33d6173862a99e7 0x3045bc4cf78c2e) (w 0x2d362dc8b4c96f3 0x1f9632987e50a55 0x2d6267cc9d115a5 0x1afc1e54cfb8b22)) (q (w 0xdac58680ee8d7f 0x33fe3f88ba299fb 0x28ba50cca190cad 0x18aa680c5bd0b6e) (w 0x18cc32a4d038942 0x93c3e78a2f1a0b 0x16262c48d048f9f 0x22d2682c1af03cd))) (q (q (w 0x17dc5cb4d07873e 0x2b455d865711ca 0x1c8c3bf8bce972f 0x2b45cb87ef0fd2) (w 0x34261728a22972f 0x3c25abcb570cb5 0x5045e849c7938e 0x16446694bd1827a)) (q (w 0x34362f982a09a17 0x27e437d899f0f46 0x1ee2687c591035e 0x13242374d118152) (w 0x185c4e74d13812e 0x2d3e5a782a89a2b 0x18a268bc25516ad 0x18444e64d198c22))))) (q (q (q (q (w 0x9740b78370939b 0x347624c862c9a37 0x6bc1cf8ac5180d 0x2bd41e08566958b) (w 0x1d141b44c078386 0x195c2938ba29a3f 0x1ca44e887f71a43 0x3482691c6310e4e)) (q (w 0x1c644d287f10fd2 0x348c15d81dd0542 0xa82690c631050a 0x1d92691c2bb03ba) (w 0x195c32a83fd099a 0x349e31a86569a4b 0x18546674d29899a 0x15545d383c49a57))) (q (q (w 0x34b63f88826974f 0xda2697c0bf08e9 0x1d14391872f1a46 0x267c6614d23850a) (w 0x34c60e187910e4e 0x34ce69187ef0cad 0x34d641385b91039 0x34de0f68a350581)) (q (w 0x34e63fa87a30aa9 0x26aa40ec81d0cd9 0x52a69dc58b0342 0x34f6228848b0c2a) (w 0x28e63378a390a5d 0x34fe0b684d90a5d 0x182406f81490cf1 0x350628b847b08fa)))) (q (q (q (w 0x12024cec2ed1339 0xafc2b380c90762 0x34626a1c9290f5a 0x184c4444d1985da) (w 0xa8c68986569113 0x35160ef80ec9a27 0x351e0df81bb1379 0x26c426c8a8916d5)) (q (w 0x163c32a4a8993a2 0x122c237458f8c66 0x2f9c1514d4988a2 0x19da5f3c0e701d2) (w 0x172c30c8675029a 0x353628b86749a97 0xe041bf8bd10845 0x17a25e8c34f0c3a))) (q (q (w 0x15726a7c07700f2 0x6943434d51835e 0xa842fe85589aa7 0x355e04e82a29aab) (w 0x1592549c6191525 0xaa26acc22d0456 0x11b404b839914ae 0x1d241d54d5b88de)) (q (w 0x18840e9467f8cfe 0x1d2626a8d2683a7 0x3132693c5b90ac9 0x10b42954c4d8a92) (w 0x133c285852e9abb 0x30d42258464899f 0x17ec2aa4c358aa6 0x19526b0c4651abf))))))) (q (q (q (q (q (q (w 0xa926b1c6330b16 0x35960d7828b0132 0xafa6b3cb670ca5 0xa744474d459a8a) (w 0x124c06f4d6987de 0x145c30d848508f6 0xfbc1cb83950ed2 0x4ee09d86c081bf)) (q (w 0x27fa164c2d10591 0x18c45c842d1872a 0x27fe2708a188d83 0x286605980a510b9) (w 0x26944ee87e917b5 0x2b9432b4b918e42 0x2892572c28d1606 0xb40784a25890e))) (q (q (w 0x50c0704bdb8152 0x2c5e0b68b168287 0xc140ca82291379 0x17742be422982de) (w 0xe2c23345dd900a 0x1eb45ee49bd871e 0x22e26b5c5b90fc6 0xcec15a4d6d8676)) (q (w 0x18c46b586529adf 0x30243574d6b8b22 0x35ce2c88ad89ae3 0x11b26bac34306fd) (w 0x16743b54d778726 0x13243304d798b16 0x139c3c184629af7 0xcec5d04783814e)))) (q (q (q (w 0x35fe4f2894a9afb 0x34d631885911a69 0xf5a6c0c5c30cd9 0xb321ebc4250052) (w 0x32046b941438286 0x941674d838b22 0x102c2384d858046 0x361e3d3865a8817)) (q (w 0x2ec64d889d11761 0x1df2298c5090a61 0x147a6c3c4d91b0e 0x6cc1534d89829a) (w 0x1dfc3d28c6c9b17 0x2b6232cc6590fd2 0x31b62ca81b31506 0x197432f833f0a01))) (q (q (w 0x17541f383ed0afe 0x190c33c86750486 0x10b435f8b1e87cf 0x22c22246bf873e) (w 0x22e2f685f1080e 0x11161ce83a31355 0x14d22f6cd631a49 0x15b26c6c42f02de)) (q (w 0x27626c7c1d10c2e 0x29c5944d919552 0x58426d8a171b27 0x2e7619b8b9c942f) (w 0x241a593c1b3164d 0x50c5784d958c7a 0xb2a0a1c3210536 0xd5614d81cf06aa))))) (q (q (q (q (w 0x1b65dc8bd300d9 0x50a1dcc0270771 0x2ae20a1c3430c92 0x2f4e2ca8b2714ce) (w 0x276261ac1a51869 0x33523d8c7b10fee 0x14d42db85bd02d6 0x1d64375879b0bc2)) (q (w 0x1fa43f587ed0a1e 0x18c42c886530fca 0x9242f147e5885a 0x142c6484cd58b2a) (w 0xd0c14d82ca9923 0x36661cf84649b2f 0x12fe0a684bf0a41 0x17726cdc4d9172d))) (q (q (w 0x18444a545dd8bbe 0x18c01d8ce28bbf 0x367e19386609b3b 0x1e42572c63715c9) (w 0x2bc38b49c5938a 0x197a38bc2a30542 0xbc41584da18b4a 0x1e842ac4da38c0e)) (q (w 0x369e38081e69b4b 0xa1405686ad057d 0x1dac1d98c3e8d5b 0x112c226868f0ea6) (w 0x36a60b78696987f 0xef21ddc0270775 0x9c20f43bd804e 0x36ae05e8856883f)))) (q (q (q (w 0x22e24e6c2f91399 0x7c20b4dad8b52 0x15c63098570882f 0x3532599c6231665) (w 0xa4404a4d4d8c36 0x66e149819a812b 0x297262cc63518b1 0x76c08c4a5d8c46)) (q (w 0x19fe1c5867e8233 0xf62648c4191921 0x190425b43d98832 0x33461c78cd0896f) (w 0x20126a3c01d1a8d 0x106c6804805882a 0x11161c584449a03 0x17724dec9bd18dd))) (q (q (w 0x303c60145dd882a 0x1f3e13187ce9807 0xb42637c64d120d 0x114451242d18c42) (w 0x25604d8094944b 0x324220fc41f0c49 0x6ac3494c91871a 0x33ae20a8cea8d27)) (q (w 0x18926d7c29711dd 0x12a45594db18bbe 0x1e144d684649b67 0x9741258a7888cb) (w 0x2bd40f6828f0362 0x1cbc3808b030582 0x159a6dac1c3006a 0x151c0e18b3517c6)))))) (q (q (q (q (q (w 0x1ba460385589b6f 0x1c9c39587a30d32 0x151c14281c3057e 0x1c941604c07835e) (w 0x2b1c5814db981de 0x6b40cf86869b77 0xa8468885ec9b7b 0x34464cf89d10552)) (q (w 0x195c2ce84cd145d 0x36fe3188d6315a6 0x37062ce84dd0cb5 0x33fe6118cff0e75) (w 0x370e18a86cb01a9 0x2d826e2caf711ed 0x185465a4dc79362 0x37261cf8658996b))) (q (q (w 0xa641594dcb8b3e 0x5ac01780ee9b9b 0x11ce23982b29b9f 0x37462cf81ab14d5) (w 0x31e26e9c4511919 0xe7c3494c7989b2 0x30c627c8c308d27 0x7326eac5b9150d)) (q (w 0x26c48a41cd8de2 0x2c960558b249baf 0x2b464a8c350549 0x2c6c4fd82a8986b) (w 0x2bc3dc4dd9814a 0x377614c82ae9bb7 0x267c4e88abb0545 0x378601983c89bbf)))) (q (q (q (w 0x378e32f84110cc1 0x330a511c2f11445 0xee26f2c36914aa 0x15726f3c4990956) (w 0x97c4c14de98b22 0x15b41de4deb914a 0x37b63248a26877b 0x37be4c785911325)) (q (w 0x37c657c8a351779 0x1cfc3e68bc506dd 0x37ce0568866978b 0x2c1630b82e71609) (w 0x19ba11cc2390bad 0x24a43f8879d174a 0x185c1708d968baf 0x1c8c3bf8b609beb))) (q (q (w 0x136432987ef0fd2 0x341c4784b61815a 0x26d43f48afa9bef 0x37a26fcc71f134a) (w 0x2be26fdc1b10752 0x29544d94dfd946a 0x21946cd89829bff 0x2b62700c96f11c6)) (q (w 0x274c5464dd59baa 0x13645104a8d86d2 0x129424883b89c07 0x28cc68183b89c0b) (w 0x2a1e5438b269a07 0x2a1a703c49d1b61 0x6cc5614a878b2a 0x382e1428e09964e))))) (q (q (q (q (w 0x38360d78ac319a5 0xafe14880cd057d 0x21ea707c2ed0559 0x274c569412b8256) (w 0xb940fa4e1186d2 0x384e17c8d1c83eb 0x1b9412382570d5d 0x95e19f887a848f)) (q (w 0x2f82529c2e914a5 0x6bc0f54be18abe 0x350630d8d409c2b 0x1a4270bc1c30581) (w 0xc9c1574e1982de 0xa5c16c82ae9c37 0x38760d382a885b3 0x2dd270fc0bf10f5))) (q (q (w 0x2af43294b75817a 0xe7c2c88461157b 0x2f163fb8bc49c43 0x333612f8ccd19d9) (w 0x44a6edcddb0551 0x13245c24e23822e 0x38962cc8654970b 0x7ca2cbc5970cb5)) (q (w 0x10c40b24045808a 0x389e190865e82cb 0x1782714c7a3164d 0x282a533c77d14ce) (w 0xe7c5894a0b85ca 0x38b627e887a9c57 0xfce29783f30a65 0x25c444584fd1325)))) (q (q (q (w 0x27ee4fd82a49c5f 0x25f2718c6df0219 0x38ce4c989870922 0x336a59bcb370ab1) (w 0x341c4b54e358726 0x64c1504e3792a2 0x27ee4fd8b1a8327 0x15ba55ecabd16d5)) (q (w 0x26d42aa456f9a06 0x3286650846c9637 0x2cb2681c32d1bd9 0xfbc4474ded815a) (w 0x1ce41ca89489c73 0x17462e887389c77 0x252a71ec9490e71 0x26e41504e3f8c9a))) (q (q (w 0xd163ae83449373 0x29ba56ec75d15b9 0x1d741364a6f8eba 0xd763ae835c84db) (w 0x2ee24f8c75d13e1 0x1d743e04bb98eba 0x2d563ae8b548f83 0x13a25f9c75d17e5)) (q (w 0x1d740e944e98eba 0x2a9e3ae8aa683a7 0x1b25fac75d17e9 0x1d7409d406d8eba) (w 0x19f63ae867c8277 0x144a3aec48b1b61 0x6bc44847938f26 0xd045134e418366)))))))) (q (q (q (q (q (q (q (w 0x33a41b54a278c86 0xd45c34ce982da 0x11ee28b847a9c87 0x1aaa722c4f31941) (w 0x96465d4bfb97f6 0x19ec161856c84b3 0x1ce40e8856e8587 0x15be51987688adb)) (q (w 0x391e4ad8a611175 0x392601180250591 0x29ea725cd0712e5 0x9c2404a7b97a2) (w 0x124423d4bd18046 0x2af626c8abc88f7 0x3936326829b0c1d 0x2aba6fccdf90541))) (q (q (w 0x172c6a64aaf8536 0x393e21a852a9a9b 0x2e9a728c48f0a85 0x38b40024ba78b0a) (w 0xd5c14d82d29ca7 0x395e4db855a9cab 0x19d253dc64314f5 0x15d46284e598c86)) (q (w 0x397612f85e69cb7 0xb0a114c15b0451 0x2794577862508f2 0xe4c23842c38b96) (w 0x34ba72fc45117a2 0x190c33b4d2f89fa 0x26a64d488329cc3 0x189207bc0f707b5)))) (q (q (q (w 0xcac32f4e638932 0x399e3758e5c9ccb 0x1de2734c24f06d1 0x1952735c18702ea) (w 0x14410e4e6d96da 0x11e4577459b8b36 0x251223cc5cb0cea 0x36f46d44e6f8932)) (q (w 0xa84609836b1816 0x1ccc4d2873b0fea 0xa1c18387350e62 0x9445ec4da98c7a) (w 0x39c631889fe97b3 0x1fc44cf8ac713d9 0x27b639b873b0e7a 0x306c739ca5515b5))) (q (q (w 0x1c8c3d18d549ceb 0x39c273bc7fd0fea 0x56c2974e7182ce 0x26c45e48b1e9cf3) (w 0x24b25e4c39f0f46 0x2f243f985490a96 0x1e8c4d881af0ab2 0x17646d647f3873e)) (q (w 0x103e20783ac925b 0x1a5a73dc1af15b5 0x30a44414c199832 0x36f46ed82a09cfb) (w 0x54c0b186969b7b 0x2e604780b882a7 0x75a0b1c16713fd 0x1cdc46041d78476))))) (q (q (q (q (w 0x14cc12e8b628477 0x2ac21f9c36f07e6 0xb9c5cf49ff8c92 0x26c45e74ab1928a) (w 0x19247324b9f933e 0x376e251882a979f 0xad2732c4991145 0x18f43374e7f864a)) (q (w 0x17d433485649d03 0x36042df83d88cd3 0xe5c3c34e838cda 0x3a1624c87688f0f) (w 0xdaa3aac755078d 0xe545994e739ce6 0x142c6124e878c1a 0x3a26681882a984b))) (q (q (w 0x19fa299c07d0a65 0x1f5c3314e8b87f2 0x31c2746c4fd0682 0x54c1b54e8f8a8e) (w 0xa2c6ab41539826 0xc4a0a9c1531b7a 0x25940a944bf897e 0x1c8c3a288351276)) (q (w 0x355c3f786c09aaf 0x1c8c0a94d57931a 0x36f63f781538e8a 0x131422b46c18d82) (w 0x11c404b82a888af 0x1ee42f644c58e46 0x16a405f8e8c9d23 0x23042a38c829d1b)))) (q (q (q (w 0x18c44be88a312ee 0x17d44dc4e9392fa 0x2fc5be49b98bf2 0x21c473888e696fb) (w 0x3a560d982a89ce3 0xaca53fc39f14fd 0x1fc46dd4e97867a 0xea42ac4dbb9252)) (q (w 0x1ee03d85329d33 0x14ce3c085f51635 0x354258dc3fd0ab9 0x19842c284c9195e) (w 0xfc42304caf8cbe 0x1a4466b88d10a56 0x1924483452b82de 0x1a2436380b69d37))) (q (q (w 0x11840d081b1089a 0xe7c4d88bc9163e 0x335c294866e8d8f 0xf140f0842706de) (w 0x36346298417078e 0x18c426c8d328a53 0x34ce14c8e1a963f 0x2ef42dc8e670e55)) (q (w 0x259c12f8a0e9c37 0x315c3f74e678836 0xcec32b88c118af 0x25f431884d9056a) (w 0x3a144a24e9d92d6 0x3a8632486609d3f 0x36fa751c48d12f5 0x2ac44774ea584ba)))))) (q (q (q (q (q (w 0x6c00e82c09d4f 0x2ebe5d7866c9d53 0x38624ebc9d7178d 0x2cc4d94e1982b6) (w 0x34ce1798d329d57 0x14aa506c2991419 0x170c2dc83f302b6 0x19c42fb86390c76)) (q (w 0x1e429a43f38cde 0x2b3430684be8a57 0x207a25fc6b3151e 0xb0415e81b90bf2) (w 0xe9464845c38c3e 0x159c2b283f30aea 0x1cec3fb8cd30ab2 0x26c43d186e90f36))) (q (q (w 0x1cac39689290e52 0x70c5de85470e4e 0x159626b876287e7 0xedc35980c90b85) (w 0x18345d482bc8b87 0x24a42e1461f8506 0x6c474c45c38fe2 0x2b366ff836a903f)) (q (w 0x70c5ee4ba98166 0x37fe2268b9897bb 0x39fe05e82f31cfd 0x233c74cc2f30c55) (w 0x1ca43fb86709d5b 0x2840694eaf8b72 0x26c4365879d137a 0x1e5c2db83151252)))) (q (q (q (w 0x56c0b78c670f2a 0x33342168d5d141e 0x2ef26aece6704be 0x28a44624eaf9d5e) (w 0x1fcc3938bbd1d63 0x27b445e880b116e 0x3acc1f98eb09d67 0x390445b880b117a)) (q (w 0xe445d343f393da 0x132446886630716 0x16dc7338d5d1c32 0x319c20b825f141e) (w 0x33340b7815b085a 0x7469b415b9c36 0x97c0ad801b0032 0x18ec2b2852882b7))) (q (q (w 0x19bc33881bf0c72 0x1fd45de879d0f22 0x1cf439387570f2e 0x24fc41c839f0fe6) (w 0x12fa0adce6702b6 0xe5439c888901ee 0x1924530815b1046 0x20ec75780e5065a)) (q (w 0x192419683f314c2 0x56e6d6865e81ef 0x251474f80f70ed1 0xfce05e8d3281ef) (w 0x235225fc3b91291 0x251407b83f387e6 0xd0445740f79d4e 0x28a44704529867e))))) (q (q (q (q (w 0x2f417982b48acb 0x348c2948565117b 0x1d1439787371606 0xa3431e866f0ffa) (w 0x3a9c74f80f7120e 0x1ca45e240f7928a 0x27b612f8bbd0b72 0x27b44a28ab11c75)) (q (w 0x283e51483ba93db 0x14243ce80c908fa 0x2f245c2855c974f 0xe7c5d387270f46) (w 0x391c4ab4b85835e 0xa144408651170a 0x19a45df86bc970b 0x267c3d186e9166a))) (q (q (w 0x2ef42a387270e56 0x19a60d782850386 0x2e9e4628a611311 0x2e9c5dfc3b71291) (w 0xa144408b850cd2 0x2302334c649065a 0x27b4334897914c2 0x3a7c558832d0c92)) (q (w 0x19a61428881128a 0xc1c18280930005 0x1cc46068ea90ec2 0x1cec0cf81ad1252) (w 0x306c73a890b0b6e 0x27b631e82851102 0x2840cf857b0e0d 0x2d9418383051826)))) (q (q (q (w 0x267c399873b13b6 0xa1444087271252 0x6bc739419f8c7a 0x17143e38e190e0f) (w 0x205c6d445798af2 0x15e4300838f089a 0x3aa43b087db1606 0x1ff433689ed033e)) (q (w 0x19a4483863d1a46 0x106475380e5050a 0x67e07b850f0a16 0xfce0cf83f31289) (w 0x15e605e82f3055d 0x159405e82f319bd 0x159630a861f1606 0x1cdc29488bd11a9))) (q (q (w 0xa342b289290e76 0xcfc65285788a53 0x241c29488dd05e6 0x3dc284819f07e6) (w 0x20ac4a28ea71d3e 0x67e30a8e6281ef 0xfce69187fd1745 0x3a644734529800a)) (q (w 0x15e673f88d48acb 0x159426c8ae5120e 0x2804337461f8c2a 0x2f1a334c63d14ca) (w 0x13645d187f513a2 0x3a7c30a8565102f 0x3a9c07b8529128a 0x241c73f88dc917b))))))) (q (q (q (q (q (q (w 0x1592572c1c30cd2 0x205c2b2c98d0c26 0x3a7c29488bd15ca 0x14a607b8ea7128a) (w 0x34a40bcb1f0009 0x1b3415d82c10522 0x16741ec876b037e 0x143c28584190b16)) (q (w 0x1c9c3cb8d8d1b92 0x1b1e26c86310d8e 0x23843638bbf11ad 0x3a64072880f11a6) (w 0x187c2b286151562 0x3a7230fce9f102e 0x187c46e80bd05e6 0x3a9c4a28529102e))) (q (q (w 0xbcc6b7452981ee 0x348c46d80bd0c3f 0x1ff43a28737117e 0xf646f0894e8d8f) (w 0x1cec0df83b50b86 0x34941b589c50e9e 0x2f1c2ba84dd0a4e 0x25b43af87ef15a6)) (q (w 0x24bc4148d311a46 0x14244b9863112ba 0x3a6446d452792d6 0x25ac30a85270b87) (w 0x18c43638ba30cda 0x3a7c07b852912e6 0x21c207bcea7128a 0x3dc43d45279d32)))) (q (q (q (w 0x97c5638cc881ef 0x19241958a6111fa 0x2f643fe89071162 0x59c059815317de) (w 0x54e47988ed1026 0x54c294ca3b119d 0x1b1e1798a0882a7 0x54c48086c10a51)) (q (w 0x23cc47688131d3e 0x43c08e41539562 0x1cf434486e30dbe 0xdc4144828b035a) (w 0x23f412f8cc9142a 0x22c4324832b14c2 0x2cc5f78bd9120e 0x136c476881302ce))) (q (q (w 0x44e0a28112821f 0x43e30a810f1d59 0x43c48086c11d59 0x142c28788f70c2a) (w 0x23b447988f502a6 0x251474f8ab11026 0xbcc5ca410f81ee 0x54e514896c828b)) (q (w 0x2ea451d8b7f11b9 0x2cec46b452982ce 0x54a371c79b0d9b 0x30a439d8929177a) (w 0x14a44b586150b86 0x251474f80f7021e 0x43e050891481ef 0x226a0a9c44d01a5))))) (q (q (q (q (w 0x6e43c840f781ee 0x340466b866c8a53 0x3de07b881a8b87 0x241a1a3c34710f5) (w 0x13844eb475f864e 0x32745d1481782ce 0x22f649487f1057a 0x1d8c3e3842b0d21)) (q (w 0x11a402c8050b8a 0x18c0a080fd079a 0x352423884b90a42 0x32404b848108fe) (w 0x24a44cf879d1366 0x59c1b5873b0e7a 0x23bc1a3861508a2 0x2ac474f80f7128a))) (q (q (w 0x36ec5d28e16808f 0x11c46a43479252 0x11e4a28e9f0d8e 0x16c21e6c39716f9) (w 0x298447e4481881a 0xf342d283ee8a43 0x198c2068b7d08a6 0x34bc324832d09fa)) (q (w 0xf3444088b8879b 0x220446043cd850a 0x44c18b440d850a 0x18342298a6f0622) (w 0x1b22089c32b0c92 0x143c06989330e2e 0x44c23784c90a5e 0x1e744d9808f012e)))) (q (q (q (w 0x743cf8929133e 0x2714691873b0e7a 0x103443d81671852 0x44e1e6828501ca) (w 0x19b446089ed1d19 0xa144408d230ffa 0x25da18bc9070c7a 0x59c4e281c31452)) (q (w 0x3a9c08983171106 0x11c4a280f71d3e 0x23540608d328227 0x24a439d823a862f) (w 0x286a11dc28d1606 0xf3611d88dd106e 0x304179833d0569 0x241c47b83cd11ba))) (q (q (w 0x3dc5588113062e 0x11e44d8047128a 0x3a7c30a80bf1cbd 0x3a92089c0f7128a) (w 0x27441b48c9b1826 0xc5e3fe87f50e8a 0xf361b48d2106d5 0x18c4606440d800a)) (q (w 0x6b405c46c7928e 0x2e614282a11366 0x1e743c881bb0d8e 0x1cf4494899f1d52) (w 0x23dc142840d0e76 0x11c22c8ab101ca 0x44e08980f7022e 0x23cc48086c110e5)))))) (q (q (q (q (q (w 0x22320d6c81311da 0x355a1e6cc29079a 0x2ef436380b91452 0x3aa43ce87910376) (w 0x1cec39e8929133e 0x116474f80e5079a 0x6b4142894501ee 0x2e655880470226)) (q (w 0x2de2089c6151435 0x205446781ad85e6 0x2e408988d4879b 0x2312206c0f7128a) (w 0x51611d88af028a 0x241c0a2861f11b9 0x103405f87370af2 0x2e455880f7079a))) (q (q (w 0x18aa0a2ce9f128a 0xa34581823b906e 0x23741798e7f120e 0x10340a2873b1252) (w 0x251474f8ab1079a 0x21c20a2c0b901ee 0x11445e88c29035a 0x205c29341ad8c2a)) (q (w 0x6b439d83470aca 0x2ac41e684510c2a 0x2c0c5ca8976835b 0x237427082f31576) (w 0x24a44e8897d1106 0x6b473e873b0e7a 0x2ac405c8145079a 0x11c4a280f71d3e)))) (q (q (q (w 0x5163f186568173 0x132408988930bae 0x3a7c22886151a92 0x22b43188ab1112a) (w 0x251407b88a3017e 0x21b205fc0b9008e 0x11c45680bf102e 0x3542023c81b0172)) (q (w 0x2e62c886530f4e 0x3842023c0471065 0x2a1a05fc25f0b22 0x106433840f78b72) (w 0x4c5d741138836 0x1b0c18a80b70466 0x23c06986c90d96 0x8cc18a408f8226))) (q (q (w 0x17dc0a9866d0d96 0x23e089808f08c6 0x14d205bc0b51929 0x34e0b7836f00fa) (w 0x11a20a9c0a11bfd 0x2d41d480b713ee 0x6b62878e78816f 0x23e15d808f0579)) (q (w 0x25121a3c5710e71 0x251474280471566 0x2f605e887a879b 0x1e943bf8a4308c1) (w 0x2dac0098460881b 0x23c35785ff1912 0x3aa41b480d3045a 0x44c3f787451252))))) (q (q (q (q (w 0x18c43f187f10cda 0x6b43f4877f188a 0x13645e387ed0f36 0x25f4632895a811f) (w 0x103620687e88837 0x1982293c817011d 0x15843c845658656 0xa1449487f104f6)) (q (w 0x15e62cf8cf08ac3 0x2c0a1e6c3cd1295 0x295c5b2461f9bfa 0x326c12383688ce3) (w 0x20a46f687fe848f 0xfdc58d46c18036 0x24bc589885487ef 0x215a361c38f0716))) (q (q (w 0xa2c0a946c7879a 0x1b264cf8dc682a7 0x3402331c5ad0cc5 0x7440fa47178a1e) (w 0x135c214853483eb 0x22be1d284689103 0x2cb428780150dd9 0x2c4c57986c30d82)) (q (w 0x267c4d886d30cde 0xa14144828b0fe2 0x1cf439f85f90bfe 0x2b41b58cc70e76) (w 0x20cc36383cd02da 0x134461746c19056 0x1bb64cf8ddf0546 0x1d9245fc02b01e1)))) (q (q (q (w 0x26466345c18b82 0x9ea462c76f0f72 0x206a227c7b9089e 0x1c5c33746c18d82) (w 0x1ddc72747178cda 0x1c6a3bbc69107b2 0x1b243cb816b0a56 0xaba38dc0ad09b2)) (q (w 0x211a48ac29705b6 0x1b0446a495d9b56 0x275e50e836a92db 0x1b9434e86390ecd) (w 0x10d621a87730ee2 0x1d9e1c8838b0ab5 0x10d61e187170869 0x339a3b9ce9b0cc1))) (q (q (w 0x322440c49ed800e 0x287674b88b69413 0x6fc0f280e70581 0x148629088b09477) (w 0x22c64488a611151 0x26b252bc5211412 0xe2c21a4a6f8532 0x3c42348b67183a)) (q (w 0x295a21acc210226 0x170e08986af0b86 0x309414c89ad0869 0x11742ad4ab38a6a) (w 0x152433686010aea 0xae434387650c72 0x2ac08981e50376 0xbc445882b98136)))))))))) (q (q (q (q (q (q (w 0x24541578a1d0a42 0x1e407880ef012e 0x14d455984310856 0x1e6c6108c25035a) (w 0x26c43d186d30dfa 0x1cfc3a187450fe2 0x5b41b7873b0e7a 0x1482157c2990c92)) (q (w 0x120a22ec89504be 0x33c51c87950bf2 0x120e0b6850f035a 0x6c00c801d1b71) (w 0x26c436984348aeb 0x1cec39e873f0fe2 0xe221ac535184a 0x1abc1cd86a51412))) (q (q (w 0x142c11685c30d2e 0x2e0058a390cda 0x170e0b684351845 0x11a45b3838b0015) (w 0x1a7c4d8811301e2 0x1e7c3cb89290fe2 0x5b422e85c30f2a 0xa64324898b1262)) (q (w 0x2d9a005c2af14de 0x28e43cb85c39362 0x20e20d6c50f035a 0x2b2c530880704be) (w 0x3c2300c6491016 0x1dc4e3480b990a 0x6b4300800b00fa 0x2e0b682af14de)))) (q (q (q (w 0x142c4408c450e2d 0x18fa03ec63d1472 0x1abc52b800107be 0x14841468a650466) (w 0x209444d40018c7a 0x43058a1d11de 0x26c03e8ba1122a 0x10d404b80a70156)) (q (w 0x1b4c3cd866d1842 0x24a439887f11362 0x1cec39e873f0e86 0x28e4287850b0832) (w 0xecc2b340018c7a 0x1f14741854f084e 0x1ca439986e90fee 0x351c34387270e56))) (q (q (w 0x143c20c863d14ae 0x24fa03ec74f051a 0x1f2157c8b714c2 0xc5435786df021a) (w 0x142c20c824b1832 0xdbc22e8b390a1e 0x1f645882af02da 0x2c48380011845)) (q (w 0x2cfc1b7400182da 0x2872131c2630862 0x23bc15c82af0c16 0x1e6c07785350856) (w 0x1fc43d186d30dfa 0x1cf439f87430e8a 0xbc12e836f0e76 0x25c48a8ba11136))))) (q (q (q (q (w 0x1660b6826300b2 0x1b4c3cd852b01e1 0x34a1efc73f0e86 0x1641ef8acf1016) (w 0x18f451c850b0002 0x60b6800b120e 0x2e04b84c91221 0x1b1c4b689450002)) (q (w 0x1176264877280b3 0x19b460285b71829 0x26c436981131816 0x1cec39e873f0fe2) (w 0x22a290c63d1846 0x16cc46388c115ee 0x16a4332408b8cda 0x784532408b8116))) (q (q (w 0x1ff434f872f01e2 0x9144c588ef0116 0x226c31e816d06de 0xc5471887c48117) (w 0x19b433782331d06 0x1cc43f88a650226 0x334611873b1252 0xa345ff8575019e)) (q (w 0x14844c5838911de 0x5b402c845d0c7a 0x426584d709b6 0x166363896d128a) (w 0x1b84149810d0331 0x309c46887650d0e 0x2ac04d845b122a 0x132c26b84db012e)))) (q (q (q (w 0x9745c541998e62 0x272a22ec16d0606 0x117444d8d7b0c06 0x132402c8911012e) (w 0x2514363896d0002 0x1abc6228a088003 0x26c437e81131476 0x1cf439f89290fe2)) (q (w 0x2ac128836f0e76 0x166241816d0aea 0x24cc4938a5f1275 0x70c21582b90907) (w 0x79429a8d8d0372 0x15d402c802f1b9e 0x1e8c39d87f10e8a 0x1cfc37e86d30e7a))) (q (q (w 0xdbc3a1879b184a 0x35c202cc16d04a2 0x44c40c8a090bf2 0x5b40d6843483cb) (w 0x1ce20d6c7430f36 0x35ec0d641d183a2 0x5b4324825106de 0x25c498889b08ba)) (q (w 0x319215cc2991b9a 0x2264499892705e2 0x1a1c18a842f06df 0x1b7436f853500b2) (w 0x2ac04d810d0332 0x1b4c6108c0b0226 0x1d0c3cd8c250e7e 0x1fc43368233060e)))))) (w 0x24a453281970c7a 0x23bc1468ac9040a 0x5b41b5873b0e62 0xb3)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2832539043191397356939479036183341117974347812),(1,2150098839976533167854894152990724),(2,2064508),(4,1333091880732508165),(5,1139514071965212693),(11,130868728892618215167950853),(27,9740205143287027277828),(28,9740205152083120300036),(30,72845197015620544632070284),(31,7416419876731041923217),(33,92369782481033),(34,60453080175277038141374608),(35,9371954901325375021183),(42,25942680000359466078481550488527759928556655788036),(44,186341095413894987948639767863963346343084878788239381),(47,14942214005766452543494),(54,532372554352735999789439778950),(61,1585320401456996369),(62,8835088035058746996267870927743066432877447018649270516075105667176775684),(63,126940162754778232313184264),(69,131653070966142101514215077502104904292565971949379816339510861844),(70,1148520721598988442),(71,2576175533993170853821529643515928),(74,15237393441090730926099),(91,414377898519445509),(92,37783433377468486831743017),(94,99516071190556),(95,572025879736623145),(99,7822266263500544508056),(105,12987949033104771391505),(106,1252030385236402194),(111,77077655090088882575163550),(112,117658348617879),(113,117659959279767),(122,55617081717386495095152791),(123,4685981958108524970029),(124,869295345141883030),(125,58337459905374246998802568),(135,1531274456545533971),(137,25636626511),(140,66498742336049359281422377),(141,381129212263185203158231723975436505612292),(149,8117414157133011845148),(150,14610226646838981910546),(152,1720444884831445023),(156,15975303723791711158294),(157,797232802361991302),(161,626472016712384479885658611864),(162,226507784929372),(163,122610177753243),(165,74356907868128918665347224),(169,50583239565331),(173,1139548157295591468),(177,4612235510914549817373),(178,12987016787981905403921),(184,1947304459941199242945950717706246),(191,88521223381088),(200,1008911880453062808),(201,4686035995256739479588),(204,2531868974605851058313210846498004271261287422556081659910),(205,124825391170226766032961571),(207,16711868569),(212,10920657160113913798661),(214,6510967948862010402082916216766480),(229,10847144907794660253730),(230,14462706750640181534754),(232,100616656707686),(233,69822587350213885338714246),(234,100067236446375),(235,126455314186407),(236,126456052408487),(242,4259864304157792973969820081943125954356363268),(250,1121523313090625705),(262,16040427691),(265,10920801280799883427865),(276,234973840262091569683185329389895085664624758602383364),(284,1144046262788374705),(285,136903694680166),(291,53171270007002193323556708665327460358),(297,10920675176161690656776),(299,139100905971740),(300,11806425167262682292249),(305,4169401060404110819345),(307,2271823009066154195719340926566406),(308,122105640140007374858846224),(310,1085464828586475654),(317,1860053722890649650),(343,9335178504565485494316),(348,344407131358914580301265253093186013077529),(351,1396146123604959251),(353,77078208586999332232421559),(356,855785096552431766),(360,15503646889),(364,846777347407552660),(375,833265447134036008),(385,10330613552982870097937),(389,2150173130585465956269840052797468),(391,855787295844155546),(394,14794640053176776130566),(395,7768477352751079141586142163705862),(396,67103352950441143751065734),(418,869299743993495686),(419,1121527162387873894),(420,106115691405438),(426,9076640358562769789097),(430,1148522920622030982),(433,1144019321196298385),(439,1121495817849954344),(452,67),(457,1613958),(458,199),(459,1728646),(469,11953868503918762827780),(470,13691846853),(471,14228750533),(473,21878079559),(474,21878325319),(476,14362935495),(477,15436677319),(478,1108016364579774630),(484,12101501001654192971784),(486,139653010686105),(491,905332389906620425),(492,2576128492272046993798200480104454),(493,972894081235075208),(495,97019876106773050505199633),(496,14942340130748496445506),(497,1679494),(499,5172640920948847739931797361426613),(500,1794182),(501,1925254),(503,128657491853447),(505,38388006882157006476976169),(507,195719311499300),(512,130567973429475023482552332),(517,972894631594885268),(518,14056905423509674033188),(519,13423386765),(523,459406197741830160),(525,1135044007644069960),(526,1080978823225868432),(527,16711876807),(528,1004400035360940166),(529,1076457628526428294),(537,12396644407632368042000),(539,12396716473473078755344),(544,2548021),(546,262470492037462823641966329862),(547,79),(548,2695449),(551,562212435567377803188821720758345690824708),(555,117661972979867),(558,3578961106817098350609),(559,34155733455309678701781017),(562,130570925309401060453531716),(569,8117526766917590098068),(572,77078245480487479651541207),(573,77078208586990535065616582),(574,999917878962077846),(576,1080994218401898668),(577,1121487573526052931),(587,14563876936),(602,999920077515260000),(603,124834135071054884078067732),(605,9076793500193768792262),(606,1148553159742546110),(607,9187518997882446725288),(610,130874189926105633192845348),(615,12987079838376621506589),(628,35726917362247160087874104322480668806),(641,1135030266232471708),(643,1148553161084821670),(648,1576312652513886238),(649,1576329145188302878),(655,1008928926708973726),(657,1144036915530088606),(659,314474552489400738991885942808),(660,170435509936181),(664,12987512183940916576288),(665,187474987810884),(688,124826276897700969405931573),(690,1139548159443689645),(694,75264709028462819206832230),(695,16711852216),(696,1121527164602728614),(698,30238717452295),(700,572025876515233824),(702,124826092376219787239112746),(708,208915598811243),(711,208915598762029),(715,1711436585461579853),(717,90673605782061409068417053),(724,139104127131760),(725,1085481873164337325),(736,980486898604376493412441407535),(737,1878068670753316884),(738,13503521126143666995246),(739,13503584176538450182190),(740,1148553161084854494),(744,140203773485158),(746,1080995317913796782),(747,8377244298097395597152884615471157),(750,37726371512884956802973384372658518878577282498566),(751,16712130686),(755,13577312605487772540976),(758,119697676230361337695944770),(761,195720317919268),(783,3800277004654685265956),(807,57430913249737598852890775),(812,4612235516961729716292),(817,9335178522163913654445),(820,572008833682432038),(821,1720444884026638427),(824,441390150569074724),(829,140203706269886),(830,869292046204256390),(831,207996898847158477818741964804),(832,14352044320389790793794),(833,14499438098204019703812),(834,1825580282690812405835944039596036),(835,14647012050793696116740),(836,14794586003383372529668),(837,14794766178158820032578),(838,90673421170501635002310673),(839,15089733908562725355524),(840,15089787958356128956422),(841,4169401056556357099561),(842,1391681011582730276),(843,14610172612439680614406),(844,3481897),(845,3514653),(846,14351918195407746891782),(847,3547417),(850,3252489),(852,3219725),(854,25691703047370651400871958),(855,14462598659850004201478),(856,9866139701226494640779349021149481066978768789510),(857,8523395679932774949014),(858,15495688377875262816278),(859,59485184131476656649577252403049267206),(860,128452353245149422426816524),(861,128452869835063674763231274),(862,1878068121400131634),(863,34155733486841473699840008),(864,9371954912322101698613),(865,1531340431739609141),(866,3252501),(867,139653010685976),(868,15384998935372285378580),(870,871570240589225271613538598944),(873,3449113),(874,2271904730338006148787891343589382),(875,3514649),(876,208915598884977),(877,3219739),(880,3350811),(881,1062213006639173833948003729440),(882,14499618272979467206722),(883,3547421),(884,3481959),(885,3481969),(886,567611759361705387738036231617834309959684),(887,3514697),(889,3252519),(890,2576145813759862172041821817110553),(891,3350823),(894,3449129),(895,11400416626716331769881),(896,3547433),(897,3219755),(899,292766414929207328),(901,3416365),(903,1139548159443640477),(904,3547437),(905,1582186420220897410657437207363590),(907,63473212966840922012411244830859067398),(909,37782510914142569163333649),(910,837765198806908986),(913,3547445),(914,2547993),(919,3547447),(920,3383611),(923,175926222889001),(924,1884262),(930,3547457),(931,3187055),(932,208915598630941),(933,3252549),(935,3252551),(936,3285319),(938,1616832403098599432),(940,3449161),(941,9408960997608910413984),(942,136903627808894),(943,139100905971770),(944,170428262178838),(945,277332120402588647808542720046),(946,14610298737421724516418),(947,195720318050340),(948,214),(949,15053020595190753755202),(950,4612172439626294001684),(951,20771398479256600583629474769317969924),(955,263409273004556988532299134591587058890872691609436166),(956,95668115996806),(958,1603340847884705865),(959,3449173),(961,4612172453921891262489),(963,120960574455942),(964,10920688689159931633669),(966,99136086609449551411879961),(968,170427993727014),(969,1837537923575791646),(973,3514721),(974,170427993726998),(977,3416421),(978,3449189),(979,3121509),(982,3383655),(984,1616862092798517307),(985,756690502862282780),(987,1080956277935153192),(988,14647012061241271173124),(989,30240126713876),(992,58337570702943275355152518),(993,58337681405925716353351833),(999,517249969199395741771411336494911381028870),(1000,554626153516774707917492453380),(1002,4612235511464171552818),(1003,1130524467246309524),(1004,117659959255191),(1005,1396148323769245737),(1006,16711950551),(1007,1603343596663447593),(1008,1585389670891225120),(1010,172884213875435733050407075928001531289606),(1011,8855234388183685071007),(1016,3383679),(1017,8458004990782919618244763107794950),(1026,151102985252886795056965713345359145844742),(1030,1612345296145539113),(1035,572025878662881309),(1036,6287740115727451741438544630120452),(1037,1572928),(1038,4686022496006555140144),(1039,1603335349118246917),(1041,1638472),(1042,6287740115727599337909132443385860),(1043,1720444884832100455),(1045,1736788),(1049,1835104),(1051,16712130662),(1053,1966192),(1062,13134590733973237112868),(1064,16711614566),(1067,1245208),(1072,9187455948034465660956),(1077,136904701649111),(1079,1139514621720625180),(1082,7121294495048188510236),(1085,1277980),(1092,1121523315238314168),(1095,137455463710854),(1101,1376296),(1111,1531274456545730580),(1113,136902151184438),(1114,382843355278942233),(1116,1409068),(1118,68625776815248363577015079992811774002),(1119,10330361346455935025157),(1122,297082088007505207607010758142232676516540486214795268),(1126,95668787273831),(1128,123314344747336099095494722),(1130,1474612),(1138,1387155418031472665),(1143,1490998),(1155,1523770),(1156,16711876710),(1157,38387896287255459245973545),(1158,8191327264457341984921),(1159,1481701871268823048),(1163,14020088513050138288157),(1164,1121506263210393654),(1165,16711868600),(1167,1080995317913796785),(1169,10920711208807604494344),(1172,3383607),(1173,136905708019895),(1174,139104396091436),(1178,1337631218984419376),(1180,136902687924377),(1182,13577312604387119833129),(1184,2531629),(1186,248),(1188,1121523314097307816),(1189,2080894),(1198,815235105437220888),(1199,954858789118541908),(1204,135255433986087),(1206,9371954912322102132863),(1221,136901815623861),(1227,1139546508364284085),(1228,12987016787980898795549),(1229,13208377720165357772847),(1230,1121502422235496621),(1231,3416373),(1232,5030515483387007369400132094394520),(1233,208915598770235),(1234,3449141),(1235,1139548160517480629),(1236,1139548160517644384),(1237,2150158270771006118228631549427716),(1238,103366241173525),(1239,864796144299327633),(1240,3416405),(1241,169328482099220),(1242,3481957),(1243,2924853),(1244,67627213299748),(1245,9924645567924050903044),(1246,3791270979592536053018604915250385118984011782),(1247,123149664657433),(1248,16711606453),(1249,2629929),(1250,292764215905927200),(1252,4058770141604397555753),(1253,136905707921577),(1254,1148554808472903833),(1255,1121531561441157273),(1256,3416445),(1257,3121473),(1258,4612235510913945837593),(1259,23689961504),(1260,1720444884228038715),(1261,169328750534676),(1262,3514709),(1263,3121461),(1264,37783433354950488090910740),(1265,169328347856937),(1266,17114800312),(1267,136905708019893),(1268,136905708019881),(1269,169328347856941),(1270,1582216129874555527191914881294342),(1271,193140408490553001469529890820),(1272,105015240040582),(1273,136905708019865),(1274,1711436586065502237),(1275,2793781),(1276,1333094629981364232),(1277,1967574486820059665611604044750868),(1278,1121518367436087494),(1279,139102986395805),(1280,3137847),(1281,9076798002144061595798),(1282,11806425149668885504025),(1283,103366442541237),(1285,136903694672041),(1286,139100771778741),(1287,136903694811335),(1288,4612235519711716933712),(1289,9076770979996407218326),(1290,2398315446753187594260),(1291,3579051200253343801369),(1292,954846687443263509),(1293,1121531561441140889),(1295,1445708813008863264),(1296,4612172457769041264672),(1297,136904701288617),(1298,1139534415213011092),(1299,1148557007495995549),(1300,16711999704),(1301,135802035544212),(1302,136901480063124),(1303,2150158270771006118235229424582662),(1304,2029380556482165260308),(1305,136903627808952),(1306,2548009),(1307,136903694753973),(1310,136903694672053),(1311,12544222866021097381913),(1312,140204444131497),(1313,1603340846542389284),(1314,37783433354953238614933524),(1315,8117540287062857916569),(1316,959370087072440473),(1317,136903694753945),(1318,136903493427353),(1319,9187347835804684288040),(1320,136902688120985),(1321,106115422920873),(1322,2629941),(1324,196267188027424),(1325,3615868112362147184660),(1326,628941247846624910751009652919),(1328,1139548160852983981),(1329,1139516820946329778),(1330,170428262178854),(1331,34156213174254880596557897),(1332,72845935074565467380719792),(1333,37783433354926297895436300),(1334,1531274456545517588),(1336,136905171460262),(1337,1477227411921223688),(1338,208915598639149),(1339,2924885),(1340,1582191373794443236556237485244420),(1341,77078355922232001445683334),(1342,101166882299913),(1343,1603338097897578532),(1344,1387138925356941332),(1345,1607814207385141268),(1346,1607853794636169308),(1347,4169459613245775413293),(1348,1878069770600488980),(1349,208915598639163),(1350,572025876515258413),(1351,8523368657784919367830),(1352,140204713017564),(1353,1148557009375518910),(1354,139104999809221),(1355,17114800344),(1356,176475173322772),(1357,1535756613347213332),(1358,1878051627853185044),(1359,9076667381809868628118),(1360,1878047778421514265),(1361,1121506820483121176),(1362,106390084321065884673318929),(1363,77076142272406910624071814),(1364,3137917),(1365,572025879401316411),(1366,13490266265),(1367,9408947465916891193494),(1368,1499289),(1370,1148555359034204350),(1371,1387141124380196884),(1372,13577375657532561612880),(1374,37783433354953238615048212),(1375,309519165554800374005033672729),(1376,136351521775653),(1377,196266382737444),(1378,2535541386516631854452165732278278),(1379,210015244501043),(1380,1414200105942532138),(1382,292764215905878036),(1384,1135044009792045180),(1385,208915733127276),(1386,13577312604388260708369),(1387,139101174423733),(1388,195720318345252),(1389,169328750534692),(1390,1085473624947933318),(1391,905324691983769753),(1392,905329639786094745),(1393,130857387614409),(1395,130857387475123),(1396,1139548159443738805),(1397,16711606441),(1398,869299193029795985),(1399,140203907670214),(1400,9224241334949502181530),(1401,1387155418031357977),(1402,10920936392636995239944),(1403,16711868617),(1404,10920936392637465042980),(1405,1711563579860025380),(1406,170427993702407),(1407,25569009712),(1408,563009331411771440),(1409,1396172513025081385),(1410,9187446923244502040729),(1411,74356833941526190629372056),(1412,1603340847548833833),(1413,14021128846213328371748),(1414,2629913),(1415,3984960620922673668137),(1416,16980598910),(1418,16711606324),(1419,84628386370172851560062996),(1420,136905708282057),(1422,1121531561575383193),(1424,10883876259756947587076),(1425,1441214007527940128),(1426,1878047776609345541),(1427,1603343596663513133),(1428,12544222866020493402132),(1429,12544222866020493598749),(1431,1603340846676647972),(1432,1121531560635859097),(1433,7969961829224420925593),(1434,1387138925356982292),(1435,163284053950500),(1437,12987016787981905764384),(1438,2398292924906760044552),(1440,3579051196402905620505),(1441,139102248345788),(1442,16846364856),(1443,74357461157846844609806505),(1444,7859159753297432559773),(1445,136905708183705),(1446,1612358493171146822),(1447,1955517018993661739016),(1448,12986944727638283100185),(1449,209464213651524),(1450,869292046472691846),(1451,4612194984565083340848),(1452,4612235519711582486576),(1453,231454446207044),(1454,136904298913976),(1455,37783433354950489835978772),(1456,309521886043776930732528926745),(1457,2271892346101135253292025345753104),(1458,169328482099236),(1459,1531291499445788692),(1460,136904298799288),(1461,12544348973407935283220),(1462,209464213651492),(1463,563009333223661604),(1464,9261121310098747441318),(1465,10330559516384881221640),(1466,869295895300251801),(1467,237501088825380),(1468,7969952807730373927046),(1469,116011094679700),(1471,16711876823),(1472,1396146124611698710),(1473,136903694753961),(1475,1955580069388444925960),(1476,3984960620922673635364),(1478,102816485318804),(1479,3136185210800812793864),(1480,1391681010508931092),(1481,1711436584387567645),(1482,136904701575352),(1483,563000536660877337),(1484,3394583760614417907732),(1485,106179065807071620372715647736749119029252),(1486,9334921800491069710505),(1487,1878051627853062164),(1488,1121499673456353428),(1489,210015244755038),(1493,140203907670182),(1494,13577312604388260913200),(1496,1878069770264944708),(1497,27917819952),(1498,169328482099245),(1499,1387138925357015081),(1500,869299743725060230),(1501,995414278663643334),(1502,1396172513025105961),(1504,16020112000496532172603412),(1505,1148550411634475184),(1507,208915733127260),(1509,16577388679),(1510,209460522156052),(1511,139104060137645),(1512,1108004270019068039),(1513,4685981958110336950317),(1514,427441510614278955070829866640233979936786),(1515,1387155418434150425),(1517,10330505473189352775685),(1518,1612349146650828841),(1519,1612358493171146790),(1520,100067236438119),(1521,2941237),(1522,540386677644723169760013254140801493024772),(1523,2398315447851960950793),(1524,1531277205727518740),(1525,153933305774087),(1526,16711688375),(1528,195720653922340),(1529,76471679362600695548346502),(1530,75262753561000464883122310),(1531,27404360062709763976092039114932252269254893764612),(1532,14093884496544566927454),(1533,9924807708507631837218),(1534,101167217917973),(1535,29318849468126955990859796),(1536,973128469445624129426561712164),(1537,519972560624360835845756011787314062819334),(1538,1720444884227678255),(1539,3800358072197092548630),(1540,1720444884831969311),(1541,1720444883153936415),(1542,227057338966066),(1543,210015244730447),(1544,1441187618107891729),(1547,193520556695584),(1549,175929444278313),(1551,869298094457921684),(1552,153933775577095),(1553,175928370536473),(1554,12987079838376621940768),(1555,1860086709849972795),(1556,175928370536477),(1557,1139516820946346165),(1558,195720317837347),(1560,1139534413400612990),(1561,10330361344806667583505),(1562,462835196582496211405050889638077438042118),(1563,1333091880732401669),(1564,980472087565787576298069237766),(1565,10920720216006859235363),(1566,65968943047493840774076926791644233734),(1567,32702359267595289713600295000233718136685224574980),(1568,9408852908468738793632),(1569,170436516528135),(1570,186923151433795),(1571,193520556802127),(1572,1531274456948449348),(1573,462830544142487055252367311834356084015120),(1574,245139331487481008941919420420),(1575,1396148323769114649),(1576,277332120402588647808542720049),(1577,1585320401322631191),(1578,195720250761257),(1579,209461327536169),(1580,68725584339012),(1581,17114734823),(1582,4685981958108927680553),(1583,85837127659277656353087508),(1584,15237560105068705497138),(1585,140204444491977),(1586,136903627710648),(1588,4612235519709703151657),(1589,84627943648315082530856985),(1590,4169428060560391774228),(1591,17114816570),(1592,1603350193397669929),(1593,8892199939423304261792),(1594,75264745971508706415280280),(1595,169882935853115),(1596,4612122914324446879769),(1597,84633994675830989344940040),(1598,4612235516959112183844),(1599,4612235519707891253289),(1600,196271215165548),(1601,563017030207643689),(1603,1724940787072729168),(1604,14499438109751106387972),(1605,508963386433052713),(1606,8117540287063797629128),(1607,2941239),(1608,38387305919409498479984711),(1609,136903694753975),(1610,1387137825643855877),(1611,3984911097821124657172),(1612,29319587364910404303265800),(1613,175928370536479),(1614,65289927305007552445276183),(1615,1445681871416770568),(1616,76473782453572829649191112),(1617,89464679944441726964629529),(1619,10330613546385800347668),(1620,1148557009912217778),(1621,1121531562246709432),(1622,13171304057792448725017),(1623,626473224678486956190034468905),(1624,382836208453230614),(1625,89464679944430731848351769),(1626,16711868629),(1627,7121289990348245041297),(1628,139104060334268),(1629,1441205211434975257),(1630,136905708183753),(1631,136904701550793),(1632,139102919499964),(1633,169328482099241),(1634,1657386792661680173),(1637,136905707937961),(1639,136905707823257),(1640,767547912445632570012693823492),(1641,1603340847884443689),(1642,1657386792661671981),(1644,519972560441794387891579454375607220174854),(1645,990910679707459780),(1646,1441214007527989280),(1648,8117540287063797440665),(1649,534854781291855223646099546248),(1650,14315015690164528848900),(1651,1582216129874555527191914881269764),(1652,436900846270685209),(1653,519972560441779530495598480905807509831686),(1654,12987016787982039982112),(1655,175932665503792),(1656,572025879401078816),(1657,1121531560635834521),(1658,1121531561642483865),(1659,136903694672025),(1660,229256698241132),(1661,563017031214563376),(1662,292751569643028488),(1663,4686035998008270135321),(1664,2576145827663652890332513010057222),(1665,139102516633757),(1666,1333094629981364262),(1667,382846104058011673),(1668,136904701305001),(1669,13134644792563941679145),(1670,1603450799382765604),(1671,4612194954325560467464),(1672,69288544883575885248661720469967413254),(1673,7708078285741688073339318464585778),(1674,136903493345433),(1675,37783101313557162728202281),(1676,1148554808674230453),(1677,1441205211434917905),(1678,136903627571353),(1679,29058670640),(1681,1950094376470749225),(1683,13208440776058034995238),(1684,208915598680155),(1685,136903627448473),(1686,1860056473280585831),(1688,56628540252201),(1690,572025879736934448),(1692,210563725279300),(1693,170159296017521807157260203128828180086788),(1694,9187446939738518765720),(1695,106390084249006641368277017),(1696,77077323008161509486805144),(1697,68626385290013864731768331184743268390),(1698,6288240240178592523154040880807956),(1699,1582191373794258791636246970105860),(1700,1121517267924459668),(1701,1148555360108077215),(1702,9408965510005369086167),(1703,1657386792527208457),(1704,1603340845535633449),(1705,119988322805680797674160132),(1706,1603450796698411044),(1708,1612345298024538159),(1709,66498890031626623063072804),(1711,195720318181444),(1712,13135613063733839429652),(1713,25502392427),(1714,1387137825039917075),(1715,114860497212369227316109332),(1716,619044377214654560521313239220),(1717,4686036006804967358502),(1718,103915996815404),(1720,7951650389209365051927854758100998),(1721,1603350194404778020),(1722,7121289991998519304368),(1723,990910679573217414),(1724,15053106174029839581250),(1725,139104999669853),(1726,9187293795359009251476),(1727,16711614590),(1728,1720444884832018479),(1729,563017031214751780),(1730,1107986675685277831),(1731,4612172463818503004233),(1732,1008928926708973759),(1733,1387137825644060692),(1734,12986944727637813633041),(1735,1121527164602605737),(1736,1715941284600668219),(1737,12544222866020493402137),(1738,12483289211),(1739,9076667381809868628134),(1740,1531270608053674004),(1741,563003285439946777),(1742,534854781291855228594036088977),(1743,1139548159443689653),(1744,1139548160450330797),(1745,1121532109049372820),(1746,226505972547620),(1747,1950085029682266148),(1750,139104126631980),(1751,12148170806),(1752,16711876734),(1753,136904298537113),(1754,8782538397606013086299132753420313),(1755,3800344561398210437140),(1756,2029313002487754702856),(1757,15237582618667923202089),(1758,943333886424205235587289161734),(1759,63140905975317496875534738511374712838),(1760,208915598680141),(1761,193134968324319695793813585926),(1762,136902688030774),(1764,4612235516961729716297),(1765,4612235508165166833709),(1768,4612235483973226405900),(1769,8117540288163510583496),(1770,4685981960860659482660),(1771,1531274456545304595),(1772,29319144589002841736323097),(1773,136903761535060),(1774,846779546632364180),(1777,139104999809212),(1778,292764215906009129),(1779,136903761911961),(1780,1603350194404491300),(1781,8855446054062535483441),(1783,138555110064237),(1784,3800277006303952707620),(1785,1116976276176281621),(1786,1121502422638190758),(1787,60453005978409947709644825),(1788,563009330606391332),(1789,13134644792562733621253),(1792,72543814273084859612110960),(1793,37782916796572980434305056),(1794,136904298930375),(1795,136904298897534),(1796,508963386298875949),(1797,508963386433118253),(1798,486445388162023465),(1799,1121502422705283250),(1800,572025879401078832),(1801,136903627645081),(1802,1333094629511577608),(1806,1387137825308483604),(1807,117108257234972),(1808,37783433377468487972831305),(1809,119857371897885),(1810,1711436586065731629),(1811,1139548160517480635),(1812,1878063173933113389),(1813,12544168821175697711129),(1814,139103053717532),(1815,1117014211944939548),(1817,138553028739168),(1818,990910679707459718),(1819,7896161336623410520089),(1820,9224480051020600803506),(1821,136901412847718),(1822,1121505171081592934),(1823,16845856894),(1825,22064851788041319155441684),(1826,76473782476090827786043592),(1828,104465954168967),(1829,76170148613695380381835289),(1830,1148553159004086455),(1832,8302034750498034753696),(1833,121510330073116),(1834,9408947465916823945366),(1835,1391671665062608932),(1836,1148557009711120606),(1837,277332120513269112250800029745),(1838,111225344864155832655814697),(1840,1148557009711120574),(1841,136905708200089),(1842,1121515615502409768),(1844,175929444278319),(1845,869290396399902854),(1846,563017030879166500),(1847,14564384921),(1848,623976187217670478344699256884),(1851,210561040556068),(1853,169328750534697),(1855,1121499123700441241),(1856,210015244501051),(1857,63473212966837899697884726256059154438),(1859,972895729294401689),(1860,139100771557460),(1861,269896318663066720822047588356),(1863,1603350193733214249),(1864,63140865403070649336481612817177296900),(1865,9298194958723197501567),(1866,169328347815956),(1868,1121531561642467481),(1872,139102986404027),(1873,136354006212761),(1877,1387155418165714973)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2296096,get4 s2296096 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2296096 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1174018836f11a1 0x1b7c370831507be 0x164066810d01e2 0x2b241838233040a) (w 0x23bc146876114ca 0x302c08987311252 0x18f439d87f10cda 0x309439f86d31842)) (q (w 0x5b41b587430f36 0x16615c89071316 0x26e61483df0359 0x5b402c80a709b6) (w 0x2514363896d0002 0x1662168a168003 0x136c053816d0135 0x1b1c19f888b0137))) (q (q (w 0x18a215cc96d0002 0x21b463d803510c2 0x272c16d8615067e 0x18541b5873f0da6) (w 0x234405583de86df 0x1b7c3708687062a 0x65c102810d0dba 0x33456483070466)) (q (w 0x21cc146876114ca 0x220c3368c2506de 0x1cc43f8879b1816 0xdac39d87431252) (w 0xc9c483863d02da 0x200c43c887f10de 0xdbe04d8315867e 0x25b436380010572)))) (q (q (q (w 0x283448340019066 0xf7e31889d48573 0x212a206c40d0ca5 0x21a419d8bc718ae) (w 0x281c047884e8857 0x149c427408f902e 0x211c215808f05b6 0x1b0443484d9102e)) (q (w 0x251446a808f879a 0xf3442480010d82 0x19b434385c08857 0x7942fc8291051e) (w 0x10be3f889291032 0x792055c0ab117d 0x2aa0f2c25d0496 0x1cec39f842f0da6))) (q (q (w 0x313c5008c0a885f 0x32ec05581e4886b 0x24a43f887450d3e 0x132e0b687950f3e) (w 0x218c2df8bfd1379 0x16cc11682971b1e 0x34c1b48c9b109e 0x1e6c29388590cda)) (q (w 0x31943f887450efe 0x1f8c3f787e90fda 0x216c178865710be 0xf341ef87ff0856) (w 0x11644a286c111aa 0x1364318866706ca 0x10ae00d8dc281a7 0x116400080d30009))))) (q (q (q (q (w 0xdb2000c66706ca 0x211c0b3811f042a 0x25c19183251096 0x1d1414c82b1055a) (w 0x13645e387ef0dce 0x8c42bd876281a7 0xe6c56487171d06 0x1cc45b584690bfe)) (q (w 0x1e6c6c687e90efe 0x18c4336850b0fda 0x13645e387e30fe2 0x25c06989071746) (w 0x2164293884f145a 0x217c3f18c650fe2 0xf343ff8855178e 0x199c1b284590d82))) (q (q (w 0x18c44ea84d90002 0x199c1e6886681a7 0x32ea069c0d306ca 0x85622e81e3035a) (w 0x2122069c3df01a5 0xf3422c82f1011e 0x34c32883650cce 0x199c1b283cd10ce)) (q (w 0x116436088d507be 0x305a047c66706ca 0x26c44640d38f36 0xab44348323864a) (w 0x199c1e68299141a 0x1b1a1b6c08f06ca 0x6421cdc3650cce 0x6b426481190246)))) (q (q (q (w 0x28b404b8c2308ba 0x199c1e684591316 0x14ba091c08f06ca 0x1da424285091af6) (w 0x132c0648005072a 0x23bc1c48bff0aea 0x181c305860d012e 0x5b404782ad056a)) (q (w 0xdb41cd8123120e 0x33461e812c8323 0xa343b088cb060e 0x223448081e50676) (w 0x1cc4494863d128e 0x1fc4605873f0dfa 0x4b618a8c230e76 0x1e6c61080ab184a))) (q (q (w 0x308c39f87430da6 0x5b404d81230322 0xdb4483808f0736 0x217c30a89ca8247) (w 0xdbc00241919092 0xd9433383cd0322 0x226a0c8c08f0246 0xab430383159396)) (q (w 0x11a2091c1230322 0x1fc44d881e5002a 0x32ec36786d11252 0x5b410a81ad01e2) (w 0x23c002419188ba 0x3c43928a64835b 0x10bc65d81e303ba 0x309422e819109ae)))))) (q (q (q (q (q (w 0x23ba0f2c16d0996 0x1b421b6c12305b6 0x644078838b153a 0x6460b68575042a) (w 0xdb40c886491af5 0x414c82b3012e 0x22a10ac1ad0736 0x22e65d873704be)) (q (w 0x1b4c53281df01e1 0x22c39d873f1252 0x23bc0c884c90232 0x199c1e68459012e) (w 0xbc4047800106ca 0x241c0d6816d05b6 0x22e1cd8123042a 0x2ac005807d0a69))) (q (q (w 0x106406686d703ca 0x19a46dc84cb0e5a 0x97412f82af14ca 0x32ec39b81e303ba) (w 0xacc30588ef0aea 0x85448380010116 0x48c17882db035a 0x2f52005c39b02da)) (q (w 0x1f634488050dbe 0x24ec1e38ae31045 0x4661c6838b1266 0x14d422d8c610331) (w 0x16cc078811900fa 0x309406681bb03be 0x2c0c607866d0156 0x1e6c3b087db14ca)))) (q (q (q (w 0x1cc43f886d30eb2 0x1cec39f87431252 0x23bc2ba84350016 0x26c04582b30506) (w 0x410a89070c7a 0xe6c0b6812305b6 0x2e19383228003 0x2c483809b0259)) (q (w 0x1e6c61080ab184a 0x308c39f87430da6 0x48c16d808f0002 0xbc444d839b02da) (w 0x1a12000c9450246 0x11644b6400b819a 0x20cc000866706ca 0x1f60b486ae8003))) (q (q (w 0x2c22045c621168d 0x16546ea408f8a8e 0x134432b409b8356 0xe341c885628233) (w 0x16446408de88247 0xec080412d873e 0x6666af84668323 0x2dda0d6c4f70cb9)) (q (w 0x1340da802d002e 0x7764e989f4802f 0x77e6358b0d1409 0x7964e885890dd9) (w 0x8565698d2d0fc5 0x2b455083a103c9 0x2b4a0f2cb9709c6 0xfcc47942af8b22))))) (q (q (q (q (w 0xdb616d88d48647 0xdbe1c583910aa9 0xc141c4c1970395 0x2e8c25987628737) (w 0x1fc43ed83070cda 0xa3431889290e62 0xfce0ab8c3887bf 0x2032217c7dd097d)) (q (w 0x1a3c6bc44358eaa 0x16742c58c5088b7 0x12fe17e862688bb 0x1562265cd311211) (w 0x195c2fe87e90f4a 0x25da290c6310326 0xc8a293c8f71a62 0x175c38c43238832))) (q (q (w 0x38cc5bf897c8a57 0x13e44ff45758a4a 0x97409b86d48b7f 0x6fc6f2866f0cda) (w 0x330c38c89290f22 0x180612f8de48b83 0x1614146875f0cbd 0x9440d58b0f0c3e)) (q (w 0xa642df80c68c3f 0x36b433240c7864e 0x18fe39f8736864f 0x2694334c73f1835) (w 0x1a263f8866c8d0b 0x16443188ad30fc6 0xa1447246c78b72 0x1f60ab807c8dab)))) (q (q (q (w 0x272a36ec7dd11b9 0x16cc2b846df906e 0x1fc4160866d0372 0x14ac4d942c19252) (w 0x15c63ee87688a57 0x129451440018002 0x138c2ce86528dc3 0x1c5e00089448ddb)) (q (w 0x34e2310c6210e71 0x3aa394c8270a8e 0x119a396c15f014e 0x381420f47338bf6) (w 0x1cde3248e26883f 0x2aba3aac2eb16e9 0x187472a475f8c3a 0x1dce3088e608ec7))) (q (q (w 0x39323cac4f31065 0x190c330479f8c3a 0x1ffe0d78b888f8b 0x27b2402c3911899) (w 0x3924274480b80e2 0x5e1d1801689d3 0x202a3bbcc470eed 0x5bc131480b8032)) (q (w 0x26e12a809a82df 0x66200bc0a3002d 0xaf2051c3a50b26 0x24a409a8133158e) (w 0xe6c53241998fe2 0xaf2131c28d0c7a 0x4c609781310bf2 0x22a1cdc5730e71))))))) (q (q (q (q (q (q (w 0x18f4613408b85ae 0x24c21542d7920a 0x85c2ac40938266 0x1bdc3e341338efa) (w 0x8cc2bd82630b8a 0x1fc45328ac90cda 0x85e14689290e62 0x15ce00f801d0acd)) (q (w 0x20aa2e2c33d14c1 0x28ac65546f78e2e 0x94454647c78182 0x215c3e386f6908f) (w 0x215c3338365008e 0xf0c2f4404783b6 0x1bf4375855d03de 0x1cf439f87410f46))) (q (q (w 0x102a3e3c5950356 0x20245bc484b8082 0x216c6d1862a90b7 0x1bdc02380c10946) (w 0x12bc517404790ae 0x11c4a244a38b3a 0x25141798856808f 0x2db45694047808e)) (q (w 0x18c463f85910bfa 0x352404b852a90b7 0x512295c63108a2 0x114429585d70992) (w 0xf320a2c6150c62 0x17043ce452b8952 0x1fbc3fe89291ac6 0x330c05f8d230e32)))) (q (q (q (w 0x3cc50945c18c62 0x3ce30a8a33144a 0x175e30286031941 0x21ca430c815072d) (w 0x132427a86571b7a 0x204c47683230c62 0x218c4308d5a90c7 0xd941e68d150a56)) (q (w 0x6bc42b86f70cce 0x228a430c5471a62 0x34544308895028a 0x235433383650a56) (w 0x218602388570dee 0x23ec41a89650b81 0x21845148d15114e 0x235433383650a56))) (q (q (w 0x218602388570dee 0x199c1b28db30799 0x33da430c85710c2 0x218e33383650a56) (w 0x218c44d8d3111dd 0x11e023885711aa 0x28a44c680f312ed 0x199c1b283cd083e)) (q (w 0x11c1b286670a56 0x11e42b86f710c2 0x13cc5b485d70c51 0x14ac02382fb000a) (w 0x1bdc3338365079a 0x11e4a2886110ae 0x16446518cf90df5 0x19b4285845c81e7))))) (q (q (q (q (w 0xc5c67f8cf1167a 0x116a18bc16d0c62 0x33fc67880cd0a16 0xc2a1e6c16d19fa) (w 0x37e40c9858b0962 0x1f41b5430b8bfe 0x1a0c3f887451b02 0xa2c1d187e30fde)) (q (w 0x64c2908bc70512 0x20aa03ec1af0c62 0x34c42e040018002 0x11762a983c688b7) (w 0x3844678824f07e5 0x57c67e424f8b22 0x12741b6862a87e7 0x205c4ba436d8c2e))) (q (q (w 0xb6c19d8b488963 0x23747498883052e 0xcee2af81db0962 0x29741f284b91ba5) (w 0x13ce245845113fa 0xeec333836d0676 0xdaa19dc0010abe 0x23b21b6caf51386)) (q (w 0xd41c6838b086a 0x195c6c084a2886b 0x5a46dd8ad91ac6 0x1eac3f787fd02ae) (w 0x2bd46da836d0df2 0xd431888f7105a 0x1da21b6c43512c2 0x157c1dd833b1a7a)))) (q (q (q (w 0xcee023800101ca 0x237416d8cab0961 0x127451444358c2e 0x154e061887a8947) (w 0x421a88d5145a 0x17062458a3c886b 0x39c41f9cc9d07e5 0x170447084a311be)) (q (w 0x11445e88035022e 0x22ebc48b0c2e 0xe8c05d46f78b82 0x2c5c1e380cb0d8a) (w 0x1b4c3ac8dbf0bda 0x33f439e873f13a2 0x2cf4125825d1846 0x13cc46f83b102da))) (q (q (w 0x18c422c86670946 0x234c4078047006a 0x13d471a40bb91b2 0x1952065c45117a2) (w 0x1cfc4e8875908ba 0x237c1d88c230e7a 0x238405d80cb09e6 0x122c2eb86f710e2)) (q (w 0x43338617086a 0x11c01a833b0c62 0x20b418b89748177 0x128c4bb43c792c2) (w 0x24ec18b8980886b 0x252218bc83512ca 0xd4079831703b6 0x26041e688fa81e7)))))) (q (q (q (q (q (w 0x6844a4883512ca 0x10d449980f30362 0x3ce01a81db0772 0x31443b58c370d1d) (w 0x19b414782910e92 0x1fc445e89d10dfa 0xc5e39d873d0e7e 0x18c447c83f302c5)) (q (w 0x258c18b4163806a 0x16742c58831126e 0x58c678881706d6 0x58e05f863102be) (w 0xc5e44280c30815 0x5b467f8c9d19f9 0xbf40b18317079b 0x2f441dd841f172a))) (q (q (w 0x122c22886151a7a 0xd9401a80bb01e6 0x11c0ed800101ca 0x17044a840bb8676) (w 0x2e3448340f38002 0x16742c580c307be 0x308c678887d0e76 0x128c4a9816d102e)) (q (w 0x23c405f88471176 0x255446b892701e6 0x4023833b0176 0x18b417888dc8177) (w 0x230205fc49d1146 0x220c2bc80c31afa 0x237402384b1137e 0x2ec00080bf1146)))) (q (q (q (w 0x35da05dc001196a 0x2cf205fc39709ea 0x2ec00240f384a2 0x58e2a38d5a8177) (w 0x13d46ad85470e71 0x29454c836a862f 0x185c312433b82be 0x34421efc001093a)) (q (w 0x1cf420c801b1266 0x5b46118cff19fa 0x18c402380351066 0x2ec1ef8951035e) (w 0xfce251852687bf 0xc8c410845b11e1 0xd41b683c68647 0x216c19183f31266))) (q (q (w 0x402383df035e 0x282c45143238176 0x2bac453436d893a 0xa2c3b743c78946) (w 0xa8c5698d630e92 0xdac39e899f13a2 0x6940db815f014a 0x202405f87b287bf)) (q (w 0x205fc49d15d6 0x308a1b6c32306da 0x25d41f9cd110e7a 0x24cc4b08631105a) (w 0x5b4069440b808e 0x18c460789630ff6 0x17b46b188c481a7 0x1cf428589d115a6))))) (q (q (q (q (w 0x20b44ba8c2319fe 0x6940db86311266 0x11c069c40b01a6 0xc2a1b6c0bb06da) (w 0x25dc2b089b507ee 0x128c0c987190e3e 0x2584499828516ca 0x1494318845911ee)) (q (w 0x100c2d541938676 0x1894302846d075a 0xb0213ac49d04ea 0x25dc34387e3019a) (w 0x1644363824f15a6 0x220c27a827512f2 0x24cc41688c107be 0x18c445188f712c2))) (q (q (w 0x6cc0db81a50772 0x11c1b680d30326 0x34e19180bb0002 0x1f40c9c4c91ab5) (w 0xc5c40188870a8e 0x148203ec1af0946 0x64e1c583910326 0x6bc0c9833b00f9)) (q (w 0xe6466d407d808e 0x303c43f8e7709ea 0x1144245863100fa 0x1f602381af0676) (w 0x128c27a816312a9 0x1144245807d10fa 0x1f602381af0676 0x2f4401a83cd1065)))) (q (q (q (w 0x11c245861508a2 0xfcc4a9416380fa 0x58c4a689271042 0x18c402381af00fa) (w 0xe6426287ee80fb 0x356c2648521178e 0x2fa0b1c3c70a8e 0x1ff43a2836b02be)) (q (w 0x44c1ef40bf808e 0x201c44c80cb10da 0x122c02380bf1416 0x2ec069807d0c2a) (w 0x114424581630002 0x405d80d300fa 0x27447488d12817f 0xf3439e802d133e))) (q (q (w 0x227445280cb9846 0x282c44f88071132 0x2ec023807d017e 0x18542288bd10c62) (w 0x1f600080d30916 0x204c20f80cb11f1 0x34f447888f311da 0x51431880e500fa)) (q (w 0x11445e880bb008e 0x4069848b0c2a 0x294566407d800a 0x2943dd40bb82be) (w 0x32e4ea8832817f 0x284a069c6310429 0x283c69e41138c2a 0x58e1ca8d3c828b)))))))) (q (q (q (q (q (q (q (w 0x64e34e8771086d 0x3ca03ec07d1289 0x12bc72d40f38356 0x8565698bc707fa) (w 0x1b02127c71711b5 0x199c1b2824f0fba 0x9d61dd8d3c849f 0x2d3a160c0a5169d)) (q (w 0x2094478430b834e 0xb6c13a4317929a 0x42458a331452 0x63b4804701ca) (w 0x93e000824f0ed1 0x28a417e83bb09e5 0x4127848b1466 0x39433383650ae2))) (q (q (w 0x391213ac769008e 0x127431286050c06 0x220a17ec24f00fa 0x23dc46e83238176) (w 0x11645758e890677 0x5b437a88f686db 0x25e419d811712ea 0x71c00543ad83b6)) (q (w 0x12cc4e282170ec2 0x23dc605866f17b6 0x24cc3698c43060e 0x1cfc49487310fe2) (w 0x20cc0b68c230e76 0x2374143833b022e 0xeb42ec863d12a2 0xbf41b6890715d6)))) (q (q (q (w 0x9d40ed807d008e 0x58a000c001049e 0x93c0008a3305ca 0x251402380e504ea) (w 0x2e1cb8d768003 0x1da2023c61f1185 0x6000807d95ee 0x85e30b8297160d)) (q (w 0x2512127c7950cc1 0xec41ea40018002 0xbf62fe855a84eb 0xaf40e481c714f1) (w 0x2cc154433b8576 0xeb62688c4886db 0x20142ac8d3b0aa9 0x80c56443ad875a))) (q (q (w 0x18d408c42938526 0xf1e27185968233 0x311431983f90d15 0x26c432b865b1762) (w 0x250a1e6c9d10232 0x290c23343d58906 0x25ec52088a287bf 0xfe64d68a8887e7)) (q (w 0x1e7a1fec32510f5 0x12541ed440b88ae 0x28bc3e78c1087b7 0x46421ac589078e) (w 0xa5c0458738886f 0x115e000894a8117 0x3a3c0d58da70f55 0x11762488d4088b7))))) (q (q (q (q (w 0x2374241ce371145 0x1cfc3f484368947 0x12be6cd8832886f 0x12c64678d9b11f1) (w 0x10d639f87e90869 0x10d2046c40b0119 0x1fa408c882d12c2 0x10d626d811c8817)) (q (w 0x66e0ce81bd0335 0x30c20cec1ab03cd 0x1f342f244b3867e 0x160c11f85d4898b) (w 0x197c2bf8e38847f 0x198425e84f39bc6 0x83404644bd8cee 0x1dcc14d84bd0656))) (q (q (w 0x47c0388092811b 0x1a7c373872d023a 0x1a7c07880a702be 0x33c289420d814e) (w 0x1e6c15e878f1a7e 0x1cf43a18929079a 0xdac2fc86350e76 0x40b684d913aa)) (q (w 0xcae20f845c857b 0x2292290c7dd1289 0xcae52083f30656 0xc5600085df0629) (w 0x4293c5df1395 0xc5618a89448ac3 0x2cea2bcc2bd1109 0x323c406458393ae)))) (q (q (q (w 0x14843b445979606 0x105420c8ce88a43 0x1bb41d64415857a 0x1fbc2fb844d103e) (w 0x36d423287850f56 0x254c4c0839f0a8e 0x105449b89631062 0x11e451443ad8532)) (q (w 0xc9457b83ac8833 0x1b2c62980d4875b 0x26c41e6879b1bae 0xdac67e873d0e86) (w 0x23c40b684d9006a 0x2bdc1d688f311f2 0x42ef864d0832 0x241c31b80ca81ab))) (q (q (w 0xaf44ba40cb81aa 0x26aa06ac96111ee 0x4640048291051e 0x1bf45818589078e) (w 0x1cf439f892913a2 0x26041b481c30e76 0x258c41889831bd6 0x29ca004c1db126e)) (q (w 0x2bdc4a9428f806a 0x1d943a783b5051e 0x1d642c483c70232 0x157c39e873f13a2) (w 0x260c6f5800906d2 0x76c20a893712c6 0xc941fc873c8013 0x97c48383690532)))))) (q (q (q (q (q (w 0x2447e88f9157e 0x251429080d50196 0x1f742bc4009862a 0x2443f88731106) (w 0x1eac2ae4009928a 0x25144e080088197 0x327c1b34009800a 0xc4016833a8233)) (q (w 0x1c645c38929005b 0xa4636a828f850a 0x1cf44cf86d511b9 0x3c4018833a857b) (w 0x25dc49486d717b6 0x1c844b0893312a2 0x2b414286d50e32 0xeec22e88f711aa))) (q (q (w 0x64c1e5431581ca 0x7240c9c46909c6 0x277419d87910742 0x25444bb89290dde) (w 0x1c6439089611266 0x32c436a801b01d2 0x176446a80ad050a 0x55c0b488f70a4a)) (q (w 0xeec072845d062a 0x1f441d0819282af 0x2e1c0e381c902d2 0x1bbc4ee802d0f22) (w 0x33438c87211252 0xa1465886d5019e 0x24dc4b18831015a 0x10544a988df1302)))) (q (q (q (w 0x55e2ec81570962 0x25e40b4ce69086d 0x33c4d289611266 0x237465886d50036) (w 0x39422e88f7057a 0x1cf40b441938776 0x1b540f280cf134a 0x24dc4b188311962)) (q (w 0x12c420a895311be 0x3940ab81931c02 0x2bdc06a415788b2 0x2bba06ac15718c6) (w 0x39a42054157883e 0x269439f893312f2 0x1b7465886d5019e 0x7260ab886b11ee))) (q (q (w 0x6e428381691c01 0x2694494873f0f22 0x32c436a80cf0e32 0x237c49b89631062) (w 0x116407284b1082a 0x7240b4c0010bbe 0x356004894501aa 0x79621e85171ca1)) (q (w 0x2ad20c1c18306b9 0x11ec23e8609058a 0x18745ae84910a2e 0x2c6422c84a2857b) (w 0xc56575841f057a 0x1ce21aec61d128a 0x187466543a195de 0x241ae80d4875b))))) (q (q (q (q (w 0x34fc284867886bb 0x1d0c483879b06ae 0x27541b5862f0c6e 0xf1e30e88df02da) (w 0x2406a835d095e 0x32c45f38c988013 0x1206ac987050a 0x12cc43d40098012)) (q (w 0x1ce21aec0010012 0x226c6d6861f18b6 0x2514477865f1482 0x208a1e6c33f0bb2) (w 0x3cc46343f980fa 0x22a42d4816d006a 0x117c41940f39306 0x3622079c0f31136))) (q (q (w 0x26243b9867515c6 0x231c2d8861f0afe 0x23f445485a912ae 0x16cc3f086748817) (w 0x1d0c375879b0bc6 0x20cc0b68cbb0e82 0x3cc205889b04be 0x16144a285df0ac2)) (q (w 0x197c6f184c909e2 0x2c441e6833f0e1e 0xd82079c0090002 0xd7407943cd827e) (w 0x5b450f825881e7 0x28f44c2898f1192 0x183c284851f08ee 0x13cc2d185a50cea)))) (q (q (q (w 0x1324278835f1c72 0x1c3c32f8de3097a 0x187419f80011622 0x241ae80f3052e) (w 0x101c20e40f390f6 0x3ce07988d484b3 0x39642a085eb04b1 0x2ad428b8c41135e)) (q (w 0xa1c47442598c36 0x90c1b0433f850a 0x145c12c813f1cb2 0x22ba12cc61b156a) (w 0x6cc597435d89ae 0x318c460895106bf 0x239438f89b512f6 0x2a4419f858504b2))) (q (q (w 0x30c427c85bf0682 0x9660008b1106ca 0x1cfc203cc231065 0xcfc472840b934a) (w 0x101a21bc25913fe 0x9640568b9f0e7a 0x2443d84370992 0x9c0c1425981e6)) (q (w 0x13e415e8ab50eb6 0x9644a28b110ed2 0x60e43d80090002 0x23630e83570119) (w 0xaf64a98d071149 0xcb41ab829b0979 0x102c5eb44078c3a 0x245888407120e))))))) (q (q (q (q (q (q (w 0x60c12c80f30002 0x7741b5400990f6 0xd9c5868c6a81e7 0x6b62d381ac8307) (w 0x1154263830d0cc1 0x2ad41ad80df09da 0x6b430d85170b92 0x183422a8e3881bf)) (q (w 0x7940a483bb090a 0x6b406f83cd06c2 0x396412185c91a9a 0x37e55a85170c36) (w 0xdac07985c30e79 0x39419540f389ce 0x31ac3928b02835b 0x23dc4bb8951051a))) (q (q (w 0x26c45368b0283bb 0x31ac36786d11252 0x29c47b897712a2 0x11742ba84e7035a) (w 0x3940ab841f1632 0x6b629280010bbe 0x3ca0f2c0f31159 0x966004815f014e)) (q (w 0x318c12f818312b5 0x15840f282591322 0x24053815f035a 0x1c9c0164183928a) (w 0xb61428b87173e 0x24cc46e895112ee 0x57c27388f712c2 0x107c22e8575014e)))) (q (q (q (w 0x60c631800902ae 0x64a0d6c0e5128a 0x15d44a28c630392 0x60e4a28183035a) (w 0x241c07281dd0655 0x149422c80e5018e 0x2c4406f85df1632 0x31e1b281570002)) (q (w 0x25444bb828f1d55 0x23dc4b0893311ba 0x31c0c9c15f014e 0xd940ab8b1901be) (w 0x2c444a285df0012 0x2512063c0010306 0x46206fc0010a4e 0x228c0e1825f006a))) (q (q (w 0x23dc4bc895112ee 0x1f74004815f01be 0x25146318945018e 0x288c370842e818f) (w 0x64a063c945018e 0x318c00483bb08ba 0x4660728945018e 0x1c6449489690f21)) (q (w 0xee447b88dd1d56 0x31c631811910d6 0x251400085df0012 0x31c4e08944818f) (w 0x42ef83148233 0x31e08c80c7128a 0x239a08cc2871c85 0x55e46788df082a))))) (q (q (q (q (w 0x35606380d51201 0x33c018821904cd 0x3c408f877d1ab2 0x1b9c4da83670e5a) (w 0x1e043d687450d3e 0x151c594877b0f0a 0x238446788df09b6 0x57c40788d911ae)) (q (w 0x31c2ec8009014e 0x251457b8a4103b6 0x258c14888f88307 0x27746c94193926e) (w 0x1e120d6c6d50e42 0x151c5948d59041a 0xd9c0d688f30393 0x136c5cf873d0f5e))) (q (q (w 0x6b6053815f0326 0x2ca40eec9f70da9 0x29c0d6898111f6 0xd9c03b833a835b) (w 0x2e1c05b873d0e4e 0x136c106c285173e 0x249c4a6895511e2 0x57c0c181ad12a6)) (q (w 0x2bdc0638009014e 0x3cc4804183928a 0x23ec20a898c835b 0x10544ad42199302) (w 0x11a212cc95311e2 0x139c1cf8db50f0a 0x258c4c388f9114a 0x22b2133c0a7126e)))) (q (q (q (w 0x96413380f31682 0x24053815f0432 0x60c063894515ee 0x23e402388a48433) (w 0x26d40998366808f 0x22443c287810e8a 0x151c5a08b29073e 0x2c4402380a702be)) (q (w 0x2d044c040478002 0x22ea023c047114e 0x2554478889d0c3e 0x86458885c5008e) (w 0x2bdc06380090002 0x60c25f8183128a 0x42ef836501ca 0x10544be4047928a))) (q (q (w 0x29c0af81ad12ea 0xfcc30f88c08267 0x23dc0008b110b8a 0x11c004813312ee) (w 0x3540ab4133818e 0x83446e40d5818e 0x29c0af89611266 0x55e47b897509b6)) (q (w 0x4cc4bb80c70012 0x287c1b54047808e 0x261c22f89908267 0x29c07981e504b2) (w 0x77c4c1418382be 0x4ca0d6c953114a 0xf9c28481ad09b6 0x240af84590306)))))) (q (q (q (q (q (w 0x31c00089450bbe 0x25120c1c0df008e 0x4ca0c1c18315ee 0x254a099c3e70a12) (w 0xb20c9c8df0326 0x238c47e893f12ce 0x136c053815f0b06 0x23c405d88d6805b)) (q (w 0x57c57b8193005a 0x31c4a28009014e 0x23e2016c183008e 0x23ea0c9c8df0176) (w 0x60c01688e10176 0x4cc4be402d8012 0x177c22c897509b6 0xb40798001128a))) (q (q (w 0x57c05380c7008e 0x55c4bb40478012 0x31c004802d008e 0x11e0638832805b) (w 0x18bc32189d50009 0x44a285df0832 0x22a205dc047005a 0x136c0af85831682)) (q (w 0x2ec06f8af71046 0x11e4a28009008e 0xf0c34887930a59 0xd9c3c884690456) (w 0x1e5c4ee80310896 0x2e64067873d0e4e 0x32c45cf8721170e 0x259c4ab86d5050a)))) (q (q (q (w 0x447188fd1072 0x2ee26d80a702be 0x1cf43a18b9f0dc5 0x64c26d80bb06d6) (w 0x3545888af70832 0x29c0af804702d2 0x44a285df0012 0x367a023c02d018e)) (q (w 0x8dc28f83610972 0x2c445498d4b0cea 0x1cf44ba8a8912fa 0xf3c5e1824506ce) (w 0x28a42e584ad15de 0x57c22c836501ca 0x25142ef8009014e 0x31c023802d0002))) (q (q (w 0x2ac6688a3e8177 0x1cfc49489b10da6 0x5bc1b5873b0e7a 0x57c4b089791146) (w 0x25d451188f709b6 0xb44a280090176 0x2372016c0c7008e 0x136c1b5873d173e)) (q (w 0x57c023802d12ea 0xb60638009014e 0x237a023c9451382 0x366c1e340ab857a) (w 0x227c0e488a68177 0x136c053815f18d6 0x10d206ac6d10f5e 0x2bcc04987210d36))))) (q (q (q (q (w 0x22744a681e30496 0x3c403b80d511ae 0x29c0af86d10e5a 0xe7c46b409395ee) (w 0x24c4d88b9f08d2 0x24e26d8af7014e 0x1b4c46b8c6b1125 0xd9c39e873f173e)) (q (w 0x11c05584db0126 0x29c0af8aeb15ee 0xadc06389450012 0x2bdc0d64093805a) (w 0x1e6c36688e28157 0xdac39e8743173e 0x2bdc26d80a702be 0xb4416180470156))) (q (q (w 0x25142ef80090126 0x11e01680c70002 0x24e4a28b150059 0x1a6c1258c5f0855) (w 0x241c5eb87211146 0x1dc4be8b11011a 0xd9c4b0872d01e2 0x2e7c0a9873d0da2)) (q (w 0x426d80bb0126 0xadc00480a702be 0xb402389c115d6 0x25d422c8945018e) (w 0x1782004c0c7008e 0x1304291402d884a 0x260048456808f 0x20aa03bc1b71aa5)))) (q (q (q (w 0x177c655408d8012 0x6cc56c40938cce 0xbc42b740ab8b3e 0x32f424581448177) (w 0x277c4ed40c78bbe 0x199c06340d59516 0x2514072808d01bf 0x3ce24e8832811b)) (q (w 0x25141d6808d0ed1 0xb54165408d9136 0x4dc3ce4133852e 0x26540008924826f) (w 0x4520a2c3570686 0xb6c6c2411588a6 0x55e14b8945111e 0xa5c15882db1289))) (q (q (w 0x167c57d40c38186 0x5a612a819c82bf 0x16c20b7c48b19b5 0x17ca0c1c3e507da) (w 0x2be20c9c2a70f4a 0x19b20cecbdd0bb6 0xdc20d6c3050462 0xa1c4f541c982ce)) (q (w 0xc1c09a866e83bf 0x78e3248564826b 0x33ca0f2c5990cb5 0x934517420d8c26) (w 0x2d4c329421984c2 0x99e3d38e8e84b3 0x2c72147c32510ed 0x1562148c61705ce))))))))) (q (q (q (q (q (q (q (q (w 0x151c6db8af50782 0x1c7c4da8699035e 0x31d431642b1966a 0x5ac07742bd8c4e) (w 0x2cdc57a40ef8062 0x79a161c547073e 0x36c3af42cb834e 0x9840f642d185ce)) (q (w 0x16ec0e0856885e3 0x2c143068b328383 0x17f4736430d8932 0x157218acdf91372) (w 0xc962d0821d07f6 0x22e2005c3ef0015 0xcfc150432b867a 0x654048800286c3))) (q (q (w 0x2b24183866d0af6 0xad2008c1ad0022 0x167c5424091865e 0xeb60c38386832b) (w 0x2b2408281071735 0xd121ddc63d060e 0xf061c3837f030e 0x7920cac1951d1d)) (q (w 0x250410e41e589c2 0xf0e0d38255054e 0xf1e143863d04f5 0x2c2a0a3c4c3028d) (w 0x57a1e6c7a313a2 0x57e4e887a30356 0x18c45d182150cd9 0x19742c2855c842b)))) (q (q (q (w 0xe041a6867c879f 0x136c5a843e7870e 0xfce082830687df 0x3aa1fdc6071c1d) (w 0x252203c0cf02a2 0x9543c44095820e 0x10562cc893c8817 0x106631a84cd0ca5)) (q (w 0x107e228848d08dd 0xf02217c3211ae9 0x9fc1a2443585ea 0x198221bc381070e) (w 0x345a22ac6490642 0x9dc1a2445d8b32 0x1d9222fc3870702 0x97c0e4446580ee))) (q (q (w 0x11e626c8a8a88ef 0x193a23dcb911365 0x1f0418e81d702fa 0x37d454f83430536) (w 0xcdc6d041d785f2 0x12364ee8b6688fb 0x128e3f687a91615 0x12b61a1829b0621)) (q (w 0x46150863d0021 0x3892257c4e7173d 0x9f41a244b18c6e 0xbd419083c10702) (w 0x21142848ba28967 0x12fe5e58814897b 0xd0c260c0011035 0x1d8c42284bf05a6))))) (q (q (q (q (w 0x94011871d0536 0x2054034806700c2 0x361416d883e85a7 0x20fa25fc8151b5e) (w 0x9c0118a130916 0xd3c25e84848987 0xb8416782c90c1a 0x2f5c38c87f1107e)) (q (w 0x205401380250046 0x20ac16984bf1022 0x2aa423c44bd8986 0x211428488331746) (w 0x3a1c1a784850926 0xb7c16782c90c1a 0x9401184bd1002 0x20ac1698815004e))) (q (q (w 0xc3441f42cf8986 0xb3c40d80091002 0x9c01284c31056 0xb3e4178843102a) (w 0x20fa186ca611171 0x381c4af448593ca 0x18403480670012 0x20cc0b68706897b)) (q (w 0xb9442b8809097a 0x55c408848505ce 0x206c1698815107e 0x4167894b0c86) (w 0x5f443d42cf9036 0xb4e19c887a82fb 0x20fc167892b1029 0x22e2167c8151796)))) (q (q (q (w 0x2dec23742e5866a 0x12160548c94866b 0x107225ec03515e9 0x9cc17f44098812) (w 0x257a25fc3830702 0x215c004882f018e 0x20fc24c882e818f 0x19c0308db1018e)) (q (w 0xb3c15b866700d2 0x215a063c81b107e 0xb3e41584ab0012 0x22e2261c2f90c51) (w 0xbdc0fb44c7933a 0x960128021107e 0x252a0fbc4a1059d 0x31e40d8001018e))) (q (q (w 0x3884167c53308c1 0x1ce226bc39f09b2 0x15ac39c44f18b96 0x141e2af85d489e7) (w 0x1ce20ecc55f03b1 0x174c39c45218c32 0x14ce2e687388a4f 0x1ce21dbc3b70e71)) (q (w 0x74c39c4541951e 0x1586573873883a7 0x1ce22b2ca710e71 0x32fc39c45699a12) (w 0x15d644487388ad7 0x1ce22bccae30e71 0x7d439c45838d66 0x16265d5873883eb)))))) (q (q (q (q (q (w 0x8fa106c20d0e71 0x157c48f423f8abe 0x75e2af81d68b47 0x20fa14cc2991c1d) (w 0xf6c411455f8ae2 0x8417688d51a0e 0x206c44d883f004e 0x1a4033895f0012)) (q (w 0xaf2010c76900c2 0x3942af883f15ee 0x31a2010c7690042 0x34743b44061885a) (w 0x19e0108857107e 0x206c00085df1cc5 0x19c17c8769107e 0x860108857107e))) (q (q (w 0x9c011848b0225 0xbb44f24023907e 0x19e3918cc2804f 0x8601080230ed1) (w 0x860108025018d 0x135c2fb85fb04b1 0x8e26c839f0b22 0x962fc85ff16bd)) (q (w 0x26944ee87e91acd 0x2cc01282a70e42 0x2944d9402589ce 0x394c3c3406990f6) (w 0x31e0108097014a 0xd40b6830b1171 0x3144118833144e 0x2c3c384a1093a)))) (q (q (q (w 0x24046882b018e 0x32a414e8bed1036 0xfa41f588d5128a 0x394328839707c6) (w 0xaac3e241138042 0x20ac3c389451952 0x44c574881b0012 0x44e0108643072e)) (q (w 0x241c3cf814b0ed1 0x2c04b84c901aa 0xfa41f5839508e2 0x3941cb83e30726) (w 0x2441589450bbe 0x96601080011296 0x96414ec48b0ed1 0x966004882b128a))) (q (q (w 0x25c34f8b171045 0x2c3c387ef0942 0x21ec41985051726 0xb6c0618c6f0126) (w 0xf8c1f483eb02ae 0x20ac12c88d50ca2 0x252c4a285df0012 0x52a049c0210002)) (q (w 0x52e3b480c38916 0x20ac4a280010bbe 0xe541cb80e50012 0x252c04680930042) (w 0x55c0a540938002 0x2441580e5072a 0x24c00286430bbe 0x84000894b072e))))) (q (q (q (q (w 0x30c68183228297 0xfac1ca82b71ad2 0x3941cb83e307d2 0x44a586430bbe) (w 0x20ac002814b11aa 0x30e01080930012 0x11c425081191045 0x1e5427e816d018a)) (q (w 0x23bc3cf89070226 0x52c46a80c70186 0xe4c000894b011a 0x24c00280e5072e) (w 0x251401080091056 0x24e0528ca6811b 0x1de2061c4a108e1 0x841a240c78042))) (q (q (w 0x46601084208227 0x108a0a5c02115b9 0x8413641578042 0x96601083e882db) (w 0x2ee2136c02113e1 0x843e042ab8042 0xb6e0108318857b 0xe5a185c02107c5)) (q (w 0x841f543198042 0xd1601083928647 0x2fca1c9c02116a9 0x840e943978042) (w 0xf6e0108aa683a7 0x1b21f1c02117e9 0x846bb406d8042 0x4ee010813a87d3)))) (q (q (q (w 0x39aa1f5c0210cf9 0x8453d44218042 0xf0601083c08847 0x10da21ac0210869) (w 0x8422f44378042 0x75e01081d688bf 0xf9a238c0210965 0x5d41c940218042)) (q (w 0x1a421f3c45f0782 0x1d4c6ac8e15005e 0x1c7c1d987ad0d32 0x36dc5e080cf0e32) (w 0xa1405686ad1502 0x31a24ec1c30a8e 0xe0411a813d0112 0x4f601883c88113))) (q (q (w 0x1eba11ac0c1083d 0xbdc42843c99c52 0x12ce2558908883f 0xb2a26bc0d70591) (w 0xaac1c242cb84aa 0x10d6190843489fb 0x108407c81cf01e9 0x33459040f585ea)) (q (w 0x141653287610396 0x3a82149c2930775 0x9bc09d455f8f2a 0x10bc1a18af10702) (w 0x4ee16e86490642 0x52a217c4890a81 0x32b4597457182ea 0x16a60a683808b4f))))))) (q (q (q (q (q (q (w 0x372a2d5c1ab1099 0xc6c14c45bf89ce 0xbcc52445c1920e 0x17162ef89e88b87) (w 0xc522e4c2fb13c9 0x74a2e5c59f0366 0x61c0c841d3830e 0x17363108d968323)) (q (w 0x2ef22e9c3b71c79 0x4022eac7191252 0x6bc18a45d785ce 0x45c06245eb8b22) (w 0xb060d782c0818b 0x206a1f3c31d07cd 0x184e42b85ed811a 0x22b222bc4571035))) (q (q (w 0x2f7230cc9131cf6 0x20ca30fccc317c6 0x2c6441944a5894a 0x189670388328c43) (w 0x20ca24dc49b1065 0x12444194185830a 0x12a625488328923 0x20ca24fc49f1065)) (q (w 0x13e441945378a6e 0x13d627a883289f3 0x20ca21cc4391065 0x145c41944f789ee) (w 0x145628a88328a2f 0x20ca28dc51b1065 0x14e441945198a32 0x10f621e88328a73)))) (q (q (q (w 0x20ca21fc43f1065 0x10ec41944438886 0x129e25388328877 0x20ca247c48f1065) (w 0x121c41944938926 0x14ee29d8832890f 0x20ca0c5c18b1065 0x13ac419453d8a7a)) (q (w 0x13b6276883289d7 0x20ca0bcc1791065 0x634419417782ee 0x6260c48832831b) (w 0x20ca2a2c5451065 0x150c419453f8a7e 0x140e29285028a87 0x13fa28fc5250a3d))) (q (q (w 0x149428044ff8a4a 0x63e292818e8a03 0x642010c2dd0041 0x16541af419185ea) (w 0x149622387f286bf 0x4d2319c63718fd 0x18f40d641358c7a 0x128e2c884a2835b)) (q (w 0x2b1231ac2f30c4d 0x14cc2f8464f888e 0x148a299c0c70296 0x148e27685390b52) (w 0x198402381410b51 0x12a431640478a46 0x17c624886288b53 0xf4a32bc61505da))))) (q (q (q (q (w 0x10f424d83b7068a 0x1a2e252862c8cfb 0x1a3e1db848f07a5 0x1ab621f818d0a85) (w 0xe4a359c179018d 0x1b061c08387069a 0x9540d386ff1c39 0x1ae03587e68d8b)) (q (w 0x33d431482f911d5 0xde61bc85448d8f 0xaaa365ca350979 0x37cc4b846cd831a) (w 0x1b4e22389ee8d9f 0x209236ac44714f1 0x111c08d46dd888e 0x1a5e22386968237))) (q (q (w 0x1a72370c4470ec9 0x111c02f469d888e 0x1abe22386ae80bf 0x1daa348c4470d21) (w 0x111c37246e3888e 0x1a0622386808dcb 0x2fda1f0c44707c1 0x111c60046f5888e)) (q (w 0x1bfe2238a2e8def 0x2062358c4470d61 0x111c0b84707888e 0x1ade22386b682e3) (w 0x351a387c44719cd 0x111c66c4717888e 0x1c962238d708e3b 0x1112396c4470fc9)))) (q (q (q (w 0x111c1144445888e 0x1c4e22387128453 0x30fa39cc4471869 0x111c4024749888e) (w 0x1d7e223880a8eb7 0x91a215c4470855 0x111c19d4247888e 0x1d8e22389aa8677)) (q (w 0xeea3b2c44716c5 0x111c10c43bb888e 0x1276223849c8433 0x1192149c4470525) (w 0x1d40b84447888e 0x5c62548e9880eb 0x11961d5874b0dc1 0x18aa3a8c7510f1d))) (q (q (w 0x1b12315c5df0952 0x5e429946c5814a 0x2eec1d74533831a 0xedc299868f0a8a) (w 0x14ca1d7c43d091e 0x18dc0ca4533887a 0x129424883b8832b 0xdfc0c681128d1f)) (q (w 0x31a3b5c31d08be 0x18dc4f0476f847a 0x12f451a82ba8ee3 0x2ef215dc1c3051a) (w 0x1a3c71e46cb8d96 0x5e40c680c68ee7 0x13b627686608ef3 0xf961f283ed0b5d)))))) (q (q (q (q (q (w 0x204111813f0edd 0xfb428045af844a 0x4243b143ed8b62 0x6340104107820e) (w 0xfac1c2476f8556 0x4d41dd870e8f0f 0x17f40398c05001e 0x374461683250aba)) (q (w 0x6ac12a8c691906 0x1fc439886310b2a 0x16e464389d8801f 0x4d617989e480e7) (w 0xaa219dc06f0675 0xbc2009c0150026 0x6c40d44015805e 0x6c617c8b308353))) (q (q (w 0x1644251848d16c1 0xbc626c80ad035e 0x2d842fc8a9b16cd 0x330a1ddc4d9015a) (w 0x1ccc40f448d8d2a 0x1792058c0b10752 0x7442e646958b8e 0x1d407645cd85ba)) (q (w 0xfac1bf407581d6 0xb74010876f02f2 0xcc12e89f881d7 0x82e10588b884bb) (w 0x2122387c39509e5 0x2834177885305d2 0x9bc21042ef920e 0x1cce43a890284df)))) (q (q (q (w 0xa3e399831b051d 0x1cce24d843d0a89 0x1dbe0c4843f0a85 0x5de0c48177018d) (w 0x7cc07a803b09f9 0x12e428f418985c6 0x3d613780f483e7 0x35c1638aed018d)) (q (w 0xfac1ba84d681af 0x3d401082e30312 0x840e780d68043 0x10425380fe81af) (w 0xec0f884fc8083 0x8601080f505c6 0x3d40108e6f01fd 0x25ea010c2e301ae))) (q (q (w 0x31b2010c02115d6 0xd3426b403b850e 0x3d62548cf481af 0xc6459940ff8c3a) (w 0x1bfa0c4c769072a 0x35820f8c109020a 0x1c8438f89dd136a 0xaac1f5803e858f)) (q (w 0x12c201fc2dd069a 0x6341c242e39b22 0x162c2ce8446869b 0xd34359838486eb) (w 0xa4e1468292869b 0x3a223c04d0096 0x1fbc3f487110f4a 0x2422007c2af0fc6))))) (q (q (q (q (w 0x20dc4f944d7894a 0x1ace3ca8ca089fb 0x13bc32384531941 0x191e2548a4a89df) (w 0x115439b841107d9 0x1e3e0a681f287db 0x2e02201c4030a89 0x106422247938386)) (q (w 0x35946168d5117e2 0x16444cf87a313a2 0x19fc2fe8484888b 0x11142ab855d185a) (w 0x8ea222cd650f46 0x4c74544858942 0x355468682890516 0x164422240138542))) (q (q (w 0xfe0e8803e8517 0xdfa0e8c1790295 0x7441bf40898112 0x120423641d18702) (w 0x93c33286090c8a 0x12063798696888b 0x33c0cc850f0271 0x14ce29987328de7)) (q (w 0x1bca3cfc6450cc1 0x9bc23846f382b2 0x11c65f4876284df 0x84a3d3c1b30ab9) (w 0x1eee2ca87b3926a 0x2b523e0c4290e39 0x134c23047c584b6 0x112c3b144618896)))) (q (q (q (w 0x142c33544d3889a 0x1ace35980048cd7 0x252a3e7c0a51d29 0x1982211c2dd0846) (w 0x3cc31447d19c5a 0xe7c1d287488fbb 0x18542f847498a8e 0x1f9619b88b88fc3)) (q (w 0x1f9e2c285950cbe 0xcde19b8e091171 0xccc175818b0701 0x52411b80c68fe7) (w 0x5261c0838706c6 0x1fee27081671441 0x16142ca8bcf1171 0x200e264853e9003))) (q (q (w 0x22e218ec31d1171 0x16445d6427984f2 0x202626c8652900b 0x349a1cbc3971171) (w 0x2b220dec54f037a 0x13e443d454f851a 0xd1a406c0051017 0xc8c1ca8c5d0472)) (q (w 0x23bc44d883b1296 0x117c48383db18e6 0xe1c139826b03aa 0x756176832f0d82) (w 0x8e6185825909fd 0x18b2048c2ed0121 0x246176809108d6 0x49619781250569)))))))) (q (q (q (q (q (q (q (w 0x140c29e83fb0c51 0xcbc0ea8091024a 0x170c309409185da 0x27a430a885e824b) (w 0x95421687ba83ab 0x324c480430b8356 0xe5657b897c868f 0x193430743db92b6)) (q (w 0x2c0c141828d120e 0x1eb45ef85df1252 0x1eb45ef897f0386 0x178a1fdc3190386) (w 0x30b436a824d0b76 0x70c0d480150b22 0xa6466e891c88d7 0x1cbc19e87db120e))) (q (q (w 0x7b43da88dd01d2 0x151c126899b1a0a 0x70c0b488b90e76 0x1e843e4846b12fa) (w 0x3a649983fb0df2 0x68425e83b30b2d 0x1a5c36a8c890e9e 0x540d480e90d5e)) (q (w 0x6c0e183fb0df2 0x255a00ac933019e 0x31dc56d40e98b12 0x6a62cc8c7c8343) (w 0x37720f6c7731211 0x4e2147c907051e 0x143c62981990262 0x70209cc7f11252)))) (q (q (q (w 0x1adc2a683d91922 0x10b421884290a1e 0x129c35641998b72 0x17a411685e08383) (w 0x7160e28790845b 0xa661af89b703bd 0xdfa19ec28d04f5 0x165449e43fb8556)) (q (w 0x12f612a8cc488d7 0x13fe5748de30a01 0x252a134c05f04d1 0x145c4a545038c36) (w 0xc2608383088a2f 0xe361c683910acd 0x1e42110c2211171 0x9bc21a453d8466))) (q (q (w 0x25fc000891d04df 0x15363d88bde886b 0x134a1e4c3c917bd 0x245c13d858b0b3a) (w 0x6940db8637050e 0x9ee3bf87e90ef6 0x9ee13d8551122d 0x24844c78e1312f1)) (q (w 0x14fc202841c89a7 0x2ada202c4a90a86 0x1dfc39187e904f6 0x18dc27384690f0a) (w 0x31641ba867084f7 0xe7c26c81531b0e 0x90c28343758a8e 0x94e0178252883b))))) (q (q (q (q (w 0x22e2197c32f1171 0x9dc45c43298652 0x89611288b884ef 0x22e2111c2231171) (w 0x83c14045078b5a 0x9ce13988b88503 0x16c21a0c3411171 0x169445c4551841e)) (q (w 0x9ae13588b88acf 0x22e210fc21f1171 0x5b445c405780ae 0xaf615e88b882db) (w 0x22e21c9c3931171 0x13a445c45898f86 0xf8e1f188b889d3 0x22e22cbcb9d1171))) (q (q (w 0x12fc45c445f88be 0x75e0eb88b8897f 0x22e20f1c1e31171 0x1b0445c447d88fa) (w 0xf9e1f388b88b4b 0x22e2035c20f00d5 0x1dac45c45ad8b5e 0x16c633188b88b5f)) (q (w 0x60a1f6c20f07d9 0x83c2224183841e 0x24604888b8841f 0x11f2222c2530db9) (w 0x23442b447d8c8a 0x42ef8a1b0b77 0xa741f4460f9036 0x183c04884c70c1a)))) (q (q (q (w 0xa76176856e8123 0xa74048832b0249 0x49617682b48123 0x18d214ec3a90e91) (w 0x215c00082b58bbe 0x206c048882b0012 0x131a195c9e70123 0x246048832b0c0e)) (q (w 0xcae56c8d2d0f41 0xfa6606877b1889 0x27e226809f08c5 0x23bc4a582e113c9) (w 0x118e1b286671036 0x1272013c02711a9 0x2b46db801f035e 0x127657b889c803f))) (q (q (w 0x2bdc07489290a51 0x127459a801f0e32 0x37c41580ad0bb2 0x341c44d40e9856e) (w 0xadc06f882b01d2 0x215c4f282ed11aa 0x9ee059827a81d3 0x226a074ce1301d1)) (q (w 0x3aaa263c61113d2 0x7e2294cb2b13ee 0x18444f441f997c2 0x341c68e884e8c1b) (w 0x18340748bed112a 0x3a2307ca331056 0x341c42740e98c1a 0x37c41580e9112a)))))) (q (q (q (q (q (w 0x183430782e105f2 0x22cc0d786ca81bf 0x131c1df83b90742 0x37c17c885f01be) (w 0xa407d888281d3 0x273441582c30166 0x25c60380c9035e 0xee41d080e90562)) (q (w 0x3a606f84c7077e 0x6bc07486cb10bd 0x37c1dc84c70742 0x226a06fc463077e) (w 0x37c01340e985ee 0x36c2013c07d1046 0x16ec333807d8952 0x184a06fc0271036))) (q (q (w 0x7dc40d40fb804e 0x25ca0fbca97004e 0x2352158c8690012 0x379c48442c38122) (w 0x70c47643a18742 0x2d2c41543b99132 0x8a2231c0fb0c22 0x11ec1b4836b016a)) (q (w 0x1cc431b828716ca 0x1fbc39187450fc6 0x11e43f4877f021e 0x172407d40b589b2) (w 0x2d44948c428453 0x136423c83e90fc6 0x2d615b82870c6e 0x206a0cfc19f12f9)))) (q (q (q (w 0x118c06f8027016a 0xa446958894804f 0x2ac447b40b581f6 0x1c8c0138e7b016a) (w 0x37c0cf84790fde 0xdd2013c46301f6 0x254447b882d1266 0xbec55888511a56)) (q (w 0x3ec0cf846303ee 0x24cc327436b81be 0x193c44a43e99146 0x34741f4437586ea) (w 0xdac42885470ae6 0x13641cf8bb10f5e 0x118c06f80fb033e 0x151c2b9837487d3))) (q (q (w 0x13641cf8bb10f5e 0xdd41dc838c86eb 0x13641cf8bb10f5e 0x67c1f482e70742) (w 0xdac23180df01f6 0xb4426588f0833f 0x67c24b8951113a 0x7dc013890706d6)) (q (w 0xe8407d402781f6 0xdae0fb8822833f 0xcb443982911105 0xdb448385ff195e) (w 0x1eac3918e7b0542 0x34c41b5839f14fe 0x67c23180fb035e 0x228a148c0270c86))))) (q (q (q (q (w 0x2d61148291016a 0xc341a0852910d9 0xe7c05a86710366 0x67c2a38291113a) (w 0x37c01386430452 0x2352013c46303ee 0x9e07d8027026a 0x2d61c085710781)) (q (w 0x39ea013c02708ad 0x1da206fc47913be 0x44a07dc0271c26 0x2d605a83c104fe) (w 0x2d209ac39f04f5 0x246c3b440b58636 0x7de07d8856833f 0x29fc2c281b30b59))) (q (q (w 0x28cc4be42298efa 0x9fe0d38dd884f7 0xa460d98a6311a9 0xc36089818d086d) (w 0x1c8c4da82fd1b15 0x6cc2cf87850f02 0x17ec72b8d8a85fb 0x6cc17e8e2b0bfe)) (q (w 0xbf62cf839f015a 0x2b427381dd08d1 0x3a6074819e83bb 0x43608686db0d5d) (w 0x23540fb8d0701d1 0xfe4415819f05da 0x7de0b1876881d3 0x3ec0cf82e101d2)))) (q (q (q (w 0x167c1e64027804e 0x9c4a240e98356 0x67e0d7828a81f7 0x74e15e829b03a5) (w 0x1b62145c8370985 0x16ba15ec59116da 0x26d41af431b84e6 0x5de121817686d7)) (q (w 0x10841a5826b06fd 0xd2e16f87e5072e 0x1c5c682437590ae 0xe5e228842e871b) (w 0x1e420e8c30d03a1 0xc3629e85e30456 0x21ea1d0ce7b120d 0xbb46bf43b98eaa))) (q (q (w 0x6160c2887a87d3 0x69e12a81a70b35 0xfe612a85991759 0x6a614386370351) (w 0x1f72217c2e10d15 0x13d443d443785c2 0x3d62ef80f488c7 0x3c223cc6271289)) (q (w 0xc6a23dc16b1a9e 0xbec315431b85ee 0xb96172887a8987 0x115a263c0271075) (w 0x132e6ed84579496 0x13d613987e5070d 0x150c031808719c5 0x185430b8027080a))))))) (q (q (q (q (q (w 0x31a031c18b05f2 0x11c11b806b0382 0x21e0c58381070e 0x17720e0c5b914cd) (w 0x21ea202c2110a1e 0x12a422b417f82fe 0x14a62bb800288af 0x1c9c2f381e10f21)) (q (w 0xe7c21683cb0f96 0x33b20f0c5250eae 0x105c098c1370262 0x1e5c39381e10b7a) (w 0xf2c01983c50fea 0x14943ab839f085a 0x78629589088067 0x132c01184970516))) (q (q (w 0x1fc44138457000a 0x18c42c888090fc6 0x132c4a58457000a 0xbec5ee88968517) (w 0x12647098d1d0d8e 0x8a41c343c58c2a 0x24e42cb827312a2 0x1f9447b8bdd1146)) (q (w 0xf1448e82f90696 0x1fe43d186e9164e 0x16e400088270fea 0x182c12c84fe8453) (w 0x165419582910eaa 0xbcc048881b0666 0x1164000822911aa 0x206c73f83ec8453)))) (q (q (q (w 0x1c7212cc0270122 0x1eb43f882918246 0x74124825b0852 0xf245438bd30f42) (w 0x1f02195c5b9164e 0x48c6ac8ab90862 0x1eb43f887cd0ae6 0x2b646ea87a10f4a)) (q (w 0x228a1e4c5b90a8e 0x6bc2dc83c5086a 0x96446a88010792 0xa2c114863d120e) (w 0x252c00084cb08b2 0x174087876287db 0x10c4372871504ca 0x155455c85e3074a))) (q (q (w 0x26c43d187c906de 0x6941f687af0f5a 0x13241e481af036e 0x2354400832b03c6) (w 0x18f431d890704b2 0x116400082290c72 0x16e42a3828b0996 0xbe41f3405d9296)) (q (w 0x23520d2c81b021f 0x2b640d98b0905de 0x148c03141e38a8e 0x5c45748a53010e) (w 0x9c179881b0666 0x1924254894b0002 0x21ec0598e94810f 0x235426584f904b3))))) (q (q (q (q (w 0x27fc12c4265810e 0xf1404388d504ca 0x1e843d587ad0e46 0xc0440081a503c6) (w 0x16e4265800101ca 0x21e145805d1296 0x24720d2c2871c11 0x225a0f1c0011a3a)) (q (w 0xb9c17d88eb0c3e 0x191c2dc800103c6 0xa020f1c05d1296 0x8dc1b180630082) (w 0x62c1c380470292 0x5c432b87f3147a 0xbcc048881b0666 0x12a404381e311aa))) (q (q (w 0x252c000802700ba 0xf8438440478516 0x18e02381e080bb 0x20ec031804709f9) (w 0x125c11d4047804e 0x21e26c865a80c7 0x52602384ab1a31 0x22b20b8c4c71155)) (q (w 0x8c44e418b8ffe 0x78641d88ad1142 0x78e41d8d731159 0x240211bcd430df1) (w 0x248c456418b8316 0x9c433423b91ce 0xe7c6aa425990ca 0x127c0054265835e)))) (q (w 0xce4034400b8f2a 0xc1c0ff81f080d3 0x29c25b41f1860a 0x15242c685568503) (w 0x80c10287628517 0x407 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1040449),(1,2150098839976533167854894152990724),(2,2064508),(4,5704785945),(5,76473192148753621816909920),(7,314474553079610977658465492998),(8,520003635101325144764193829908785708310534),(9,107605761518393356307431430),(10,616558821264896821219909902359),(11,3615890625960828149765),(15,31132976125858645170003993),(16,106115154387097),(17,563012082338537545),(18,4612172453919945162781),(19,2040049),(22,1657439569421647980),(25,172882219810323167008558002579461862924294),(27,9740205143287027277828),(28,9740205152083120300036),(29,4169428063859127984148),(30,72845197015620544632070284),(31,7416460417374965014630),(32,60755311598650549368701024),(33,92369782481033),(34,60453080175277038141374608),(35,17047691417),(42,25942680000359466078481550488527759928556655788036),(43,86321394720812),(44,4169401056556356968473),(46,1346634568740470850),(47,1823983139865886726),(48,37783433377471235946291241),(49,1121497472553500744),(51,238047958835241),(52,93096623032126379108245529),(53,1080961228623568941),(54,64986884076261718724296848),(57,4685981960860659744827),(58,46524927122264234894378948426043916294),(59,14647012061240331747334),(61,1585320401456996369),(62,136899466346592),(63,126940162754778232313184264),(67,1711436585126076501),(68,7121298999747529728151),(69,855784546662424678),(70,532505),(71,1603340847884378153),(72,16711589932),(73,10330613559580208341014),(74,124824727087445609443172371),(77,572019281995604009),(79,1531274456545337363),(81,107606942240629460176576532),(85,1603350193733279789),(88,107606942146050016757915653),(90,8892199941072773095577),(91,414377898519445509),(92,37783433377468486831743017),(93,136903493329065),(94,99516071190556),(95,247727118509875222),(97,9187437930890198024340),(98,98966248267805),(99,11678236816),(101,237501759914020),(105,572025879736975463),(106,563000534916046868),(107,7121271975399778410649),(111,4612122914324446879785),(112,117658348617879),(113,117659959279767),(116,1878069770264617001),(117,869298094457823328),(119,10330613570575056158737),(121,136903762026592),(122,1121496922797883488),(123,4685981958108524970029),(124,869295345141883030),(125,241),(127,1148554806459310176),(131,2150123604822501335320604474130436),(134,222843110825224777774106017798),(135,1121502422637944876),(137,106115691405456),(138,959382731590189211),(140,122607426191521),(141,46524318627693205042984780128187482116),(145,196819964190787),(146,1121502422705283220),(149,8117414157133011845148),(150,4612235519710038925348),(152,63477776974471430240255601432672509983),(153,9076667383459068944550),(154,309510702188533784370894577670),(155,1396168114978594847),(156,1072180908599094366901618794527),(157,1139516821147672745),(158,12101501001654193037329),(161,626472016712384479885658611864),(162,1135012122008674428),(163,14966800539),(164,1121506821087338649),(165,132504104607902),(169,50583239565331),(171,131403519107230),(173,1139548157295591468),(175,229256563367977),(177,1121514519010918552),(178,12987016787981905403921),(180,1333127615128870950),(182,132503030710316),(183,1121517267924459716),(184,11275206696),(187,1076465325107781728),(188,106113677910112),(190,106113677860892),(191,88520954478620),(193,131957301927981),(194,106113677393948),(196,14497013913),(197,623976792123288638677351571504),(198,106113677795424),(199,5940563246247708852321),(200,7969862727489610219665),(201,15533545678125857538068),(202,4612149939770501734441),(204,59485528957200231372036462875813158918),(205,15237474508084322050083),(206,886454532808438869032983404580),(207,567642165837544080542903461665395964059654),(208,563000534916046884),(210,508963386701553709),(211,90673605782064157847527453),(212,4612194957624430927908),(214,14094726672420039966767),(216,1121531560635932825),(222,13208440776058034528291),(224,38387564223370524965339209),(226,1396146124611772451),(228,1441205211434975261),(229,10847144907794660253730),(230,14462706750640181534754),(232,8892199941622730260576),(233,7121285486197787639852),(234,1121502421429977112),(235,5050929116146165045598642045247532),(236,100067035111527),(238,37782068115724707121307673),(239,169328750534701),(240,76171182027750102031671336),(241,107603696185671422621057060),(242,14020088508101597437981),(246,1121496374048505952),(248,427414925729758034899561697378964888223750),(249,1004424227301081185),(250,1121496924341739622),(251,136903493337240),(252,55617303109844975584608359),(257,1825605051164074658084740332044292),(261,102816082649132),(262,1121506820281802854),(263,626470203545119583911759577133),(265,10920801280799883427865),(266,945901042652929926049672216625),(267,75263528306237162711728280),(268,2292174755704602402217194485432326),(271,97318255829036),(272,846773498378551340),(273,1062952877965000748),(274,1062952877964754988),(276,5132066170109535359391126357024853),(278,1657386792527724591),(282,990910129817165977),(283,49352579351132584574663128810678272038),(284,138553297895521),(285,732936672225165383824067371016),(287,131957435752551),(291,6490633545776634918179284158095366),(295,1139548158973935712),(297,10920675176161690722321),(299,139100905971740),(300,10201464856),(302,10920801290146537611281),(305,6369444227231715122959442204016680),(306,13135468935900574425129),(307,1715940184417476649),(308,277317913421027124641863434246),(309,106114751782956),(310,12819243169),(311,1139516821147558041),(313,106114751733804),(314,7969930299079092404295),(315,106114751537196),(316,132504104607788),(317,1135044009590718588),(319,29319144589005041095122969),(320,124834135071054884078067737),(325,195720250761252),(327,6789217052025824952348),(328,520010942184151174519249990877552343908358),(329,52174774864003530644472306519202906116),(332,4169347006762819428397),(334,7261382443689152683121181687300102),(341,106115691372688),(343,208915733127281),(344,1135023664531472449),(346,136901345615998),(348,139100570427450),(349,31132533345454080179601433),(350,563017031214710820),(351,1396146123604959251),(352,1955539536992067067912),(353,16710533164),(355,1391671664190193684),(356,855785096552431766),(357,10920981427534025793574),(359,4538385481475545514052),(360,9408960992109137420441),(361,139101174472732),(363,1860088912900251715),(364,846777347407552660),(365,8191327264458147430550),(369,4686036006804967088173),(370,106115556016156),(376,37783101264013716724457497),(382,4612068864531445948441),(385,10330613552982870097937),(388,3501383071578177821897209424914972315098333188),(389,4169401049957408251929),(390,111232612894837719207157807),(391,855787295844155546),(394,68726724927524),(395,51511641769218157808974749073888378884),(396,211),(397,9187347846251118592044),(398,106115557187628),(401,235),(402,13135432902703831162916),(403,1139531664621174828),(404,103916399468588),(405,4685981958111477801005),(407,106115557138476),(410,8117540287062321045652),(411,76471679385080206079729714),(413,767566651718223347744539615236),(414,15237560097920202006583),(415,102266795630643),(416,139100905775148),(418,197),(419,9298280528217038094390),(420,106115691405438),(421,1139516820878991404),(422,7121298997547969658976),(426,9076640358562769789097),(430,1531277205324800020),(431,13134590733973237178413),(432,1387210952025743396),(437,15680241416145155301421),(438,1387155418031357981),(439,23891640387),(442,1139516820878098456),(444,66498890009099285185372256),(452,10847144907794861588519),(454,49182774619265152667262660979147800580),(457,106114751643692),(458,138555176853628),(459,968391031363125350),(461,1108016363505762406),(464,169337273360425),(469,11953868503918762827780),(470,7121289990348714746001),(471,72845713686606737757225056),(473,21878079559),(474,21878325319),(475,118210990497894),(476,106115020038172),(477,37782916796572979628900377),(478,1108016364579774630),(480,7121289991998519247001),(481,279807091831205613651263389708),(483,15237582615918338859061),(486,1878069771338743844),(487,13135221328640643465252),(490,91266310799427),(491,905332389906620425),(492,2576128492272046993798200480104454),(493,138555176222792),(495,881516070650769097028815585300),(496,1824016129241743426),(497,9187347846801814454316),(498,138554573168859),(499,869297544768987180),(500,136902151151742),(501,106114751733918),(503,12986944723789992402969),(505,11585104749883086331933),(507,195719311499300),(508,111225787599524400567001129),(509,7121289990349184696464),(510,103916399665180),(512,130567973429475023482552332),(513,8117540282664878342240),(514,2531777677338124308798000946274002752234191408480288808966),(515,10330424396301230874644),(516,1080978822956974221),(517,10920981423135710715909),(518,37783433354950489835864100),(519,13423386765),(522,13577366650331427348521),(523,459406197741830160),(524,1711436585126076507),(525,1135044007644069960),(526,1080995317913477223),(527,136902151053414),(528,106114550341785),(529,9334921799391490941054),(533,1992455542037708685328),(535,1121506821087354976),(537,12396644407632368042000),(539,9187586551326631714912),(540,114912724066400),(541,114912723607648),(542,132505178546272),(543,114912455172192),(544,2548021),(545,132505178087520),(546,51513588593334089840322056672942170116),(547,6368991072266055986874060854370310),(548,2695449),(551,562212435567377803188821720758345690824708),(554,139102986444987),(557,4612149915580306366502),(558,4612194975768184725545),(559,7121289991998519115820),(560,1531273906789842973),(561,121510329843740),(562,262470492258837264976979705860),(565,1657386790648389673),(568,462801633251024664778421683349437343121412),(569,8117526766917590098068),(571,11806425167262682259485),(572,2015416),(573,911208497890863509114091372561),(574,139103993077804),(576,1328587180855132166),(577,7896161336631128137753),(578,1121513418694000742),(579,119311441764448),(582,37782916774038488817672228),(583,119311441666144),(584,136903762042976),(585,119311441272928),(587,14563876936),(589,119311307448416),(590,1121514515990118440),(591,119311307055200),(593,1927609367575363620),(594,136903761928288),(595,119310501748832),(596,136903761535072),(598,9224241334949502181546),(599,15385147554159988547604),(600,1711436585461309485),(601,136902687793254),(602,999920077515260000),(605,9076793500193768792262),(606,1657386792661655593),(607,5030515483991691649145728937426988),(608,1572991),(609,1121489226216489056),(610,15495773989154304163888),(611,2039920),(615,12987079838376621506589),(617,131951663906880),(619,136902687375456),(628,4361195967071186534164319375196204),(629,121510733455456),(630,1139548159376588896),(631,1139531116745236680),(632,140203907735654),(633,135255903748198),(634,9334921797191528087596),(635,139103053652064),(640,8154442781860312612961),(641,16577650814),(642,421967083977695079762037259926978739355652),(643,139104127393836),(648,1576312652513886238),(649,1576329145188302878),(650,140202699612256),(651,122609975935072),(652,122609976205408),(653,140202699120736),(655,1004422578033639521),(656,17114783846),(659,140203772993638),(660,2210946068787488179126735906848772),(664,12987512183940916576288),(665,72845898158551074480111712),(667,122610379333728),(668,122610378874976),(669,122610110439520),(671,999920078052130912),(672,7969961829224621981798),(674,990910679237263456),(678,572019281995718694),(679,1414200105942573098),(680,1080994218401955885),(681,117110136283164),(687,1139527816331092064),(688,130855172726886),(690,136905170927718),(691,139104127639596),(692,136901479964774),(693,136903493492838),(694,75264709028462819206832230),(695,16711852216),(696,1085473624947957913),(697,196819494387719),(698,1121514518205628518),(700,130856313757798),(702,124826092376219787239112746),(705,8191327264457543041126),(708,58337681405923516726059052),(711,208915598762029),(715,9334921800491069677612),(721,1080995317913362535),(722,7121289990349184565292),(723,32644133404876682169712665),(724,136901546942560),(725,13134590733973237112873),(727,7121285486749086908460),(728,9335178522163913654316),(733,1245249),(735,4612235504316070600733),(736,136902151151674),(737,1121513417821560985),(738,136902151053438),(739,13503584176538450182190),(741,8389042221),(742,869297544702009446),(744,140203773485158),(745,9187446933140375142502),(746,1391668913397735465),(747,75263602088697211659649160),(751,16712130686),(757,68727060471849),(758,1572889),(760,1121531561575383136),(761,195720317919268),(768,508942495712190505),(777,1573016),(780,11364329358777037848629),(784,136905708085344),(786,136903492878432),(789,1121497472553697376),(793,4612194957624430968873),(799,230901804277801),(803,136902150922336),(807,309514329408746015073130323974),(811,1121514517668733024),(812,4612235516961729716292),(820,230905025667113),(821,1720444884026663003),(829,140203706269886),(830,8892299034559366611040),(831,207996898847158477818741964804),(832,1751958535203815490),(833,14499438098204019703812),(834,169882130325545),(835,14647012050793696116740),(836,227057674961006),(837,136902688047200),(838,90673421170501635002310673),(839,136903761911904),(840,1841997538375368710),(841,4169401056556357099561),(842,61151911480016112704244389577857826862),(843,1783450743219552262),(844,3481897),(845,3514653),(846,1751925545827958790),(847,3547417),(850,3252489),(852,3219725),(854,8191327256760424734816),(855,1765436344710070278),(856,1204362756497131427831292435307499367887478790),(857,75565833678736348719054944),(858,15495688377875262816278),(860,128452353245149422426816524),(861,128452869835063674763231274),(862,1878068121400131634),(863,34155733486841473699840008),(865,1531340431739609141),(866,34154847867463557793947673),(868,15384998935372285378580),(870,869299743725199456),(871,1117009266021408789),(873,21762362033678585266511876),(874,163424709612943488351884935172),(875,3514649),(876,208915598884977),(878,767542773809922933037738360836),(879,136901345747046),(880,1783483732595408962),(881,1837526928123854914),(882,1769972933713297474),(883,3547421),(884,3481959),(885,3481969),(886,1711436586065502285),(887,3514697),(889,130881457555898974932819993),(890,3345258796717459895782673628447339088464445444),(891,118790096367874039236542500),(894,3449129),(895,262470491963644309505084358662),(896,3547433),(897,3219755),(899,767542773662326462449925095428),(901,3416365),(903,16510730342),(904,3547437),(905,158471136067117589551607054342),(907,163424709428498568361369796612),(909,37782510914142569163333649),(913,3547445),(914,970660447901533819813264228358),(916,4686022496006420881476),(918,21104030014091276007129767261493207046),(919,3547447),(920,3383611),(921,8892321552557503938656),(923,139104060186811),(924,56498437082824244556226575833967566854),(930,3547457),(931,3187055),(933,3252549),(936,2875719),(940,3449161),(941,3652860692343604428804),(942,136903627808894),(943,2804112281281264459785),(944,170428262178838),(945,262470491963644302907209203716),(946,277330608654923735874344075280),(947,195720318050340),(948,214),(950,4612172439626294001684),(951,8191327256757740380256),(952,4612172457768638652436),(955,32154452271064085514196671098464081357266514739206),(956,106114550341728),(958,1603340847884705865),(959,3449173),(961,4612172453921891262489),(963,7121298997547499782302),(964,10920688689159931633669),(966,99136086609449551411879961),(967,1004424227301351521),(968,170427993727014),(969,11437445226701668032534),(970,139103053717600),(973,3514721),(974,170427993726998),(975,139103993299132),(977,3416421),(978,3449189),(979,1603340845535633453),(982,3383655),(985,279807092827433378072276271129),(987,1080956277935153192),(988,14647012061241271173124),(994,13577312604388260683793),(995,11843318642214821011497),(999,1387137825308385305),(1000,1139548158973935644),(1002,4612235511464171552818),(1003,1130524467246309524),(1004,117659959255191),(1005,1396148323769245737),(1006,1121531561441165408),(1007,1603343596663447593),(1008,136903627571296),(1010,139101174472748),(1011,1139548157631144045),(1016,3383679),(1021,4612172460517820334109),(1024,139100771197037),(1025,999917875270254685),(1026,13577366650332568428592),(1028,14020088513050138386517),(1029,139103052759068),(1030,121504357154844),(1037,1572928),(1038,4686022496006555140144),(1039,1603335349118246917),(1041,1638472),(1045,1736788),(1051,16712130662),(1053,1966192),(1061,65289853518014216452341897),(1064,16711614566),(1067,1245208),(1085,1277980),(1101,1376296),(1114,382843355278942233),(1126,95668787273831),(1130,1474612),(1143,1490998),(1155,1523770),(1156,16711876710),(1157,38387896287255459245973545),(1158,8191327264457341984921),(1159,1481701871268823048),(1164,1121506263210393654),(1172,3383607),(1173,136905708019895),(1174,139104396091436),(1180,136902687924377),(1186,248),(1189,2080894),(1198,815235105437220888),(1221,136901815623861),(1227,1139546508364284085),(1228,12987016787980898795549),(1229,13208377720165357772847),(1231,3416373),(1232,5030515483387007369400132094394520),(1233,208915598770235),(1234,3449141),(1235,1139548160517480629),(1236,1139548160517644384),(1240,3416405),(1242,3481957),(1244,67627213299748),(1245,9924645567924050903044),(1252,4058770141604397555753),(1255,1121531561441157273),(1256,3416445),(1260,1720444884228038715),(1261,169328750534676),(1262,3514709),(1265,169328347856937),(1267,136905708019893),(1268,136905708019881),(1269,169328347856941),(1273,136905708019865),(1276,1333094629981364232),(1277,1967574486820059665611604044750868),(1281,9076798002144061595798),(1286,139100771778741),(1288,4612235519711716933712),(1290,2398315446753187594260),(1292,954846687443263509),(1293,1121531561441140889),(1302,136901480063124),(1304,2029380556482165260308),(1305,136903627808952),(1307,136903694753973),(1310,136903694672053),(1311,12544222866021097381913),(1314,37783433354953238614933524),(1315,8117540287062857916569),(1318,136903493427353),(1319,9187347835804684288040),(1320,136902688120985),(1321,106115422920873),(1322,2629941),(1324,196267188027424),(1325,3615868112362147184660),(1330,170428262178854),(1331,34156213174254880596557897),(1332,72845935074565467380719792),(1333,37783433354926297895436300),(1338,208915598639149),(1339,2924885),(1342,101166882299913),(1344,1387138925356941332),(1345,1607814207385141268),(1354,139104999809221),(1357,1535756613347213332),(1359,9076667381809868628118),(1361,1121506820483121176),(1362,106390084321065884673318929),(1365,572025879401316411),(1366,13490266265),(1371,1387141124380196884),(1374,37783433354953238615048212),(1376,136351521775653),(1377,196266382737444),(1384,1135044009792045180),(1385,208915733127276),(1387,139101174423733),(1388,195720318345252),(1389,169328750534692),(1391,905324691983769753),(1392,905329639786094745),(1396,1139548159443738805),(1401,1387155418031357977),(1403,16711868617),(1406,170427993702407),(1407,25569009712),(1408,563009331411771440),(1412,1603340847548833833),(1416,16980598910),(1425,1441214007527940128),(1426,1878047776609345541),(1427,1603343596663513133),(1428,12544222866020493402132),(1429,12544222866020493598749),(1434,1387138925356982292),(1438,2398292924906760044552),(1441,139102248345788),(1442,16846364856),(1446,1612358493171146822),(1451,4612194984565083340848),(1452,4612235519711582486576),(1453,231454446207044),(1458,169328482099236),(1463,563009333223661604),(1464,9261121310098747441318),(1465,10330559516384881221640),(1472,1396146124611698710),(1473,136903694753961),(1479,3136185210800812793864),(1487,1878051627853062164),(1488,1121499673456353428),(1494,13577312604388260913200),(1497,27917819952),(1498,169328482099245),(1499,1387138925357015081),(1501,995414278663643334),(1504,16020112000496532172603412),(1510,209460522156052),(1513,4685981958110336950317),(1515,1387155418434150425),(1518,1612349146650828841),(1522,540386677644723169760013254140801493024772),(1524,1531277205727518740),(1525,153933305774087),(1528,195720653922340),(1532,14093884496544566927454),(1533,9924807708507631837218),(1537,519972560624360835845756011787314062819334),(1538,1720444884227678255),(1540,1720444884831969311),(1541,1720444883153936415),(1542,227057338966066),(1551,869298094457921684),(1555,1860086709849972795),(1556,175928370536477),(1557,1139516820946346165),(1558,195720317837347),(1561,10330361344806667583505),(1565,10920720216006859235363),(1573,462830544142487055252367311834356084015120),(1575,1396148323769114649),(1577,1585320401322631191),(1578,195720250761257),(1579,209461327536169),(1582,4685981958108927680553),(1586,136903627710648),(1588,4612235519709703151657),(1592,1603350193397669929),(1596,4612122914324446879769),(1601,563017030207643689),(1605,508963386433052713),(1606,8117540287063797629128),(1609,136903694753975),(1611,3984911097821124657172),(1613,175928370536479),(1625,89464679944430731848351769),(1627,7121289990348245041297),(1628,139104060334268),(1632,139102919499964),(1633,169328482099241),(1639,136905707823257),(1641,1603340847884443689),(1642,1657386792661671981),(1648,8117540287063797440665),(1650,14315015690164528848900),(1653,519972560441779530495598480905807509831686),(1654,12987016787982039982112),(1655,175932665503792),(1657,1121531560635834521),(1659,136903694672025),(1661,563017031214563376),(1664,2576145827663652890332513010057222),(1666,1333094629981364262),(1667,382846104058011673),(1669,13134644792563941679145),(1670,1603450799382765604),(1671,4612194954325560467464),(1677,1441205211434917905),(1678,136903627571353),(1679,29058670640),(1684,208915598680155),(1686,1860056473280585831),(1688,56628540252201),(1690,572025879736934448),(1698,6288240240178592523154040880807956),(1704,1603340845535633449),(1706,1603450796698411044),(1712,13135613063733839429652),(1713,25502392427),(1716,619044377214654560521313239220),(1717,4686036006804967358502),(1718,103915996815404),(1721,1603350194404778020),(1727,16711614590),(1729,563017031214751780),(1738,12483289211),(1739,9076667381809868628134),(1740,1531270608053674004),(1741,563003285439946777),(1742,534854781291855228594036088977),(1746,226505972547620),(1752,16711876734),(1760,208915598680141),(1762,136902688030774),(1764,4612235516961729716297),(1765,4612235508165166833709),(1768,4612235483973226405900),(1770,4685981960860659482660),(1771,1531274456545304595),(1773,136903761535060),(1777,139104999809212),(1783,138555110064237),(1784,3800277006303952707620),(1787,60453005978409947709644825),(1789,13134644792562733621253),(1793,37782916796572980434305056),(1796,508963386298875949),(1797,508963386433118253),(1798,486445388162023465),(1801,136903627645081),(1802,1333094629511577608),(1806,1387137825308483604),(1807,117108257234972),(1809,119857371897885),(1814,139103053717532),(1815,1117014211944939548),(1817,138553028739168),(1820,9224480051020600803506),(1821,136901412847718),(1823,16845856894),(1829,76170148613695380381835289),(1838,111225344864155832655814697),(1842,1121515615502409768),(1856,210015244501051),(1863,1603350193733214249),(1873,136354006212761),(1877,1387155418165714973)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2296096 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb9e05380a511b5 0xc1c103810900b9 0xbdc3c3405d860a 0xac6158892485df) (w 0x235219cc0b3095d 0x2f3456943638f9e 0x110475543c58b32 0xbac05a43c994ca)) (q (w 0xda412586fe816b 0x127c275846e8497 0x1f1c0e4436988a6 0x57c5d943ed84a2) (w 0x1aa4029443584a2 0x114e59584968883 0x4360d6810d060d 0x2dc20d6c0a51c39))) (q (q (w 0xfd42ae44578c16 0xca443d43f587e2 0x745c088128653 0x2edc455401b8036) (w 0xbac17a88ff11aa 0x58408f446f85be 0x444ed44af814e 0x463f88731050e)) (q (w 0xa5c09980890599 0x134083408985aa 0x1dc2166c11d023e 0xb564b886cf09b2) (w 0x92e6e08d290495 0x12de47f8df11155 0x24fa265c4fb0b61 0x11fa27cc943004e)))) (q (q (q (w 0x37631180dd0a32 0x92a27dc5151295 0x263a125cd631936 0x9c41c44fd81f6) (w 0x9c4ab44ff907a 0x1814670451592b2 0x148e07d883a8a33 0xde2292c49f148d)) (q (w 0x18aa1bcc7dd01e6 0xbec2d4452b85f2 0x20e041840885f7 0xe22204c0911289) (w 0xb440234389845e 0x11e07f804685a3 0x117a06bc2df01ad 0x129c3b740ff863a))) (q (q (w 0x14f63f287d088bf 0x119200fcd07003d 0x19f41d744658716 0x12be26d84ae875f) (w 0x75a2a1c2870c65 0x2fac03a41d78042 0x67e178819e80eb 0x252a244c4891405)) (q (w 0x192c4a545778c3a 0x1486290894a8b1b 0x252a1abc3571295 0x173c4a544f189e2) (w 0xd3e1a7894a8b33 0x252a293c5271295 0xd444a5451d8a3a 0xd4e1a9894a86a3))))) (q (q (q (q (w 0x252a1adc35b1295 0x17444a5435986b2 0x146e28d894a8b37 0x252a2d6c67b1295) (w 0x19e44a545b18cee 0x173e33a894a8b93 0x21ea090c12110f5 0xcc443d41118222)) (q (w 0xc7e18f887a8663 0x21ea196c32d10f5 0x60443d417b82f6 0x15e02b887a8303) (w 0x21ea0b9c17310f5 0x35b443d43418682 0x49e093887a8ba3 0x1402094c12910f5))) (q (q (w 0x45c0c74501822e 0x63e2cc85b0822f 0x17222ccc5df0be1 0x2a0220ec5cf083a) (w 0xb1e2ca81b3058e 0x11d22eec6d50f39 0x11722f3ce1f08c6 0x123222ec4e1085a)) (q (w 0x2b0c6a8448d835e 0x15c09445f1835e 0x145c24482da8bff 0xb6e22884870a06) (w 0xe1a243c2d30cc9 0x2ca2244c2f502fa 0x182e0d980b31536 0x137c028839d0d71)))) (q (q (q (w 0x2eec28040518b42 0x1484387439d8976 0xd3c2e444bb89e2 0xd4406344df8aee) (w 0xcc41c3435186a6 0x14842d8460d830a 0x184620488d48c1f 0x173a30dc1b316dd)) (q (w 0x343230ec5170a06 0x1fa4391861f8f4a 0x269430f46238fde 0xa4c1d381f08c3f) (w 0x103e207812a8527 0x154c2e884630669 0xcb61968660866b 0x103c2f345d19c5a))) (q (q (w 0x18ce10583108c57 0x16c231ac34f0709 0x29344b9463b89e2 0x1e2c289807a8c87) (w 0x358c6e086e50dfe 0x192e28b85c880f7 0x142326c51b07d5 0x15dc2d84051884e)) (q (w 0x4441894427869e 0xd6431946638652 0xd6c33146339c7e 0x3cc107435b9c7e) (w 0x18a2107c0270f2a 0x199e2ef85cf0a6e 0x19c625a81470251 0x140233ac42d0f65)))))) (q (q (q (q (q (w 0x2ba432f8de30306 0x2d141998091004e 0x9f41a8467785da 0x19ee0c68cb68cf3) (w 0xdfc1c0826b0ef1 0x19f60c080c684d7 0x5cc0c0839307f5 0x15dc04443fb8b4a)) (q (w 0xfc0454089869e 0x11cc24d840e807f 0x22e2a9833508c6 0xe041c383530295) (w 0xcd6175833102fa 0x9aa1d6c14b0759 0x121a207c5a50d9a 0xd242e444739016))) (q (q (w 0x16961a88382890f 0xe6a354c51f0b91 0x16cc213439b877a 0xd242d843bd8bca) (w 0x1ae629387788d6f 0xcb208cc11906fd 0x1bfa196c80b1622 0x146c1c946c18c82)) (q (w 0x177c1a485c90706 0x10fc08a8c8c8d8f 0x45623185ff0876 0x118c24f8e1f0c55) (w 0x9cc16e837c887f 0x1b2e1a983928c57 0xbe41c386cd8702 0x88236dc2e502fa)))) (q (q (q (w 0x31c105830f0242 0x87c11c81288243 0xdf41c98111061e 0x4aa088c17d05ca) (w 0x482094c0570472 0xfea090c18102e6 0x4a210fc2e505c2 0xc7c18841298652)) (q (w 0xc7c1c042398692 0x1f72188c1850692 0x1be62ef837d85ee 0x1b1a387c577139d) (w 0x38fc18e86b70d72 0xb842cc46b98bbe 0x137c28b80e08e2b 0x1de40e780f908ae))) (q (q (w 0xd3c16e802102f2 0x73e2758a6881f3 0x63a22bc2f70d15 0x226a0c7ce3f06b2) (w 0x13ae41d83598bd6 0x13aa38ec5b30c39 0x11c47e44eb81f6 0x79c0df875e8e93)) (q (w 0xbcc2d4474f83de 0x23543abc9450eab 0x145c3ec44eb89d6 0x19823b5c53f01fa) (w 0x1dbe588880b0682 0x3d44ac47739322 0x1a14661826511e2 0x99612f8d1f0f56))))) (q (q (q (q (w 0x31c02b880d0255 0x241c141863306b6 0xaa456d82a1012e 0xca4483477b835e) (w 0x1dee0d78adb0ef6 0x145c2f285b30735 0x20342a2853f084a 0x24021cdccd30a42)) (q (w 0x1a143bd4781808e 0x3ec3b9881b02fe 0x1dce275840911aa 0x13ac3b9876f1159) (w 0x202c1cf83ce8edf 0x1eac4c885151622 0x9440d58d1f04ca 0xf3e12b866084cb))) (q (q (w 0x1d544c98b111016 0xa42eb477391aa 0xaa40f78901012e 0x6ac3918701176a) (w 0x16541cd45d784a2 0x3d469888fc8737 0x6e41cd898f09ae 0x1a644da86eb03ce)) (q (w 0xcb448381df0e3e 0x5fc13284a7000a 0x3d612881ab0ee6 0x26442eb85950195) (w 0x17c2065c1ab1326 0x17442c28907050e 0x1f5c1cc80cb1352 0x118c70f849f0bce)))) (q (q (q (w 0x1dbc0bf80f51056 0x206c275877301f6 0x32c03e88aa8197 0x3d604b812a8197) (w 0x23604685eb04b1 0x20ea065c0cb0c25 0x5dc2e4412b8bd6 0x2c4428b861d0a7e)) (q (w 0x16c03c869482ef 0x16e35187bd006e 0x167c1cf82cf1b95 0x240469884d682ff) (w 0x9960d7836c83cf 0x4ae46a80fb0255 0x119c2648cef0a7d 0x145c1cf85590bf6))) (q (q (w 0x1c844ee80b30926 0x26d40d789a50e7e 0x208c132871f04be 0x264a167c52311aa) (w 0x36c425b41e783ce 0x90c06380d90b06 0x79c588861d0b92 0x117c0d784930a06)) (q (w 0x1c742b140d98a2e 0x160c1d886090a8e 0x140c06d890d08fe 0x36206dc4930a2e) (w 0xb3c06d883b04be 0x3ec13287190f5a 0x4ac40d80cb11aa 0x215c3ab882b0ed2))))))) (q (q (q (q (q (q (w 0x2640d882b0012 0x2354065c4350811 0x36c44c740d98bd6 0x206c06c849f01f6) (w 0x187c33440d98012 0x36e58889a90b0a 0x264a095c1af1202 0x1804095870f01b6)) (q (w 0x2406c88d5035e 0xb1407140db9036 0xd9c0a780fd0202 0x16c40f7851b0052) (w 0x15fc3a287010b9e 0x2a542ae800b0f56 0x8d429285190732 0x165458887951352))) (q (q (w 0x10244c983690356 0x97c06d87550182 0x2406c849f1036 0x177c0bb89788017) (w 0x3ec4c8898f0f2a 0x2c00480d9093e 0x2e04688d48013 0x2640d80090b75)) (q (w 0x226a060c0471129 0x17dc0bf40098012 0x251206cc4e70b7e 0x18cc06340db85f6) (w 0x215a07ec32906b6 0x130c4a2412b81b6 0x106071804082ef 0x2630981770011)))) (q (q (q (w 0x24071c6db1289 0x216457b885e82ef 0x21742c885f1073e 0x2124434886704b2) (w 0x5de46a828502ee 0x1b6c47f82df07f5 0x87c427417f85ca 0x10240bb817f10ce)) (q (w 0x1b1c25f41778012 0x1d8a0bfce3f0692 0x30b45f88075019a 0x6bc3ed8c4f1bf6) (w 0x138c49486d7136a 0x228c499882d09a2 0x1dc438c87210e3e 0x25ac2c880ad17ae))) (q (q (w 0xadc0bf890706ca 0x240c282e501ca 0xe7c4ac407591aa 0x26d429f84911ac2) (w 0x1c8438f84c913ba 0x79e0568bd70ee2 0x228424888030919 0x12fa0f3c1e712e2)) (q (w 0x123c356835115ee 0x164403a851703ce 0xadc0bf890711aa 0x240c282e501ca) (w 0x9e44d040759076 0x392c1ed41e7804e 0x1d44568993046b 0xb940c288d503ce))))) (q (q (q (q (w 0xadc0bb80e50012 0x37dc44a40758812 0x22ac683895883cf 0x25c2121c1e7043e) (w 0x3712167c8f5043e 0x251446a8243043e 0x240bb8075059e 0x24404488fe82ef)) (q (w 0x24172807502ee 0xe4c08a85a480eb 0x5fc29f85450a36 0x22c23186db01e6) (w 0x456004818505ca 0x151409383d10ed5 0x127c70f843f0bce 0x49e2318009030a))) (q (q (w 0xbfc25f86cb070d 0xb940458115024e 0x1f3208ac009030a 0x10942f281278c3e) (w 0x37bc2d684b50b66 0x9e4560851b131e 0xe0c45582450726 0x4542bb834f086e)) (q (w 0x1d4231808b11aa 0x1d6004818505ca 0x217442c839f0be1 0x2432382851092) (w 0x2208ac59f11aa 0x315402d417794a2 0xea43e689b50dee 0x187c38f84d11a1e)))) (q (q (q (w 0x123412a8c8b0be2 0x215412c885d176e 0x4541df81771092 0x235414281b30b3e) (w 0x241c14c895a822b 0x264417c831114a2 0x2408a897310ae 0x45601388d500ea)) (q (w 0x1a041298ce50785 0xbf426883a9113a 0xa2c3d38699015a 0x26d42cf861b07ee) (w 0x5de0d989eb0e3e 0x5dc4508cb3129d 0x26d43b386991076 0x167c0d989eb0e3e))) (q (q (w 0x94c0df85dc82ef 0x6cc0b4840b185a 0x1a6438c89290b3e 0xa144f5871f136a) (w 0x5fe0138af712f2 0x9c0bf81e31211 0x27ac38f89b50ece 0x1d42cf81b3050a)) (q (w 0xa1403a8177094a 0x5fe46a8115004e 0x6e44da86eb0735 0x2cd45e084a50e3e) (w 0x392c056825512b6 0x5fc45689731322 0x240c28027022a 0x235414280750366)))))) (q (q (q (q (q (w 0x169c4a84115928a 0x16540d5885f02ff 0x20ec31484a504aa 0x177c44d87550cae) (w 0x2514415802705da 0x45603a8009022a 0x241c1418e3f0471 0xdc1cf82990be2)) (q (w 0x7f402986ab0d4a 0x87410d8071000e 0x187c4dc86ed0e1a 0x167c0d986231a1e) (w 0x1d2412c400784aa 0x1e0442b41e3804e 0x217402388f48487 0x1c06088488517))) (q (q (w 0x240f182430516 0x1e46a811500ea 0x167c0d985f302ed 0x18b41708dc48183) (w 0x1c7c4da80c1094a 0x30601381b315e6 0x304480842f12b5 0x45403a80091a0e)) (q (w 0x30641588d5000e 0xbf4170868b1139 0x30445688a1112a 0x45403a8009000e) (w 0x12ec4c7400791aa 0x1e003894480eb 0x1c198808911dd 0x1e3128009022a)))) (q (q (q (w 0x1d2c3dc83ab0be1 0x8741ff80530d56 0x1c3401780350056 0x95430d861f1a1e) (w 0x2512015c59f0366 0x35cc0f64007800e 0x330c38f89b5035e 0x962060c8d5056e)) (q (w 0xd94060811589a6 0x343a060c0270012 0x313c3578219005e 0x135448386e50fb6) (w 0xdbc5f883f70d72 0x6bc2c88d7316de 0x24a400d871f136a 0x20ec15b8cc30e32))) (q (q (w 0x235401380090182 0x145c71f84868183 0x2cc3b888a3120e 0x30445087b709ce) (w 0x23542ef80270012 0x6bc2c880248183 0x25aa08ac11502ef 0x78e0bb88f50e2a)) (q (w 0x78c47e871512f1 0x228a0f1c8d5004e 0x3040f188950e2a 0x384c4be40c18012) (w 0x7b6434800903c7 0x22b40f68d0707b5 0x235400380c112e6 0x9c0bb883a8183))))) (q (q (q (q (w 0x9445041ed9056 0x962cf81b303da 0x3020f6ca511091 0x1e00388d5004a) (w 0x215c725862112b5 0x235400388ad00fa 0x242ef89e70bbe 0x1e4a28625128a)) (q (w 0x9606482db12f5 0x14842c6859b0b61 0x69c10281f080fb 0x26e439a870d060a) (w 0x3062ca81ab0c3e 0xc5206bc8cd01ad 0x25ea0f8c1ab0b3e 0x145c004885f0c8e))) (q (q (w 0x20f409a8958840b 0x127c25489711286 0x1832020c0411b3a 0x36614c88d501b2) (w 0x23541cf81dd05c9 0x2444b5867b12a2 0x23dc37c82f708ae 0x145c00381dd92f6)) (q (w 0x8160048351040a 0x115c4b580d912a1 0x25ec26386f905ee 0x1c28d83eb0a2e) (w 0x241a48907040a 0xbbc29d862c81b3 0x3644a2851b05ee 0x18d206cc009000e)))) (q (q (q (w 0xfac06c82dd01f2 0x36600380090a36 0xbec42e829910b1 0x131c172860d11aa) (w 0x217a102c45705ee 0x372c42c40418082 0x20ac048875509ce 0x1be4102804111aa)) (q (w 0xd4c1f5859908ae 0xbdc1a8867b031a 0x1061a489070c6e 0x23544b582fd12a1) (w 0x115c37c82e50c1a 0x19ec1a983eb0b32 0x81602082f706a2 0xd4417b859903b9))) (q (q (w 0x16fc4a840418082 0x1be4102804112d6 0x18dc17b859908ae 0x3722020c349120e) (w 0x6144b5895109ce 0x163420f85a3070a 0x1042d685c90c5e 0x115c37c85df004e)) (q (w 0xbdc2cc84c70b22 0xe142c685a28083 0x3e426f85690b5a 0x9c17b8041069e) (w 0x2400380d9128a 0xe240828480800f 0x106182830703fe 0xe041bf817902ad)))))))) (q (q (q (q (q (q (q (w 0x3e60a385fe81b3 0x120a3c5cb11a9 0x140c3254007800e 0x816295894483bb) (w 0x378c6b442438012 0xbfc2ef84ed08fa 0x10241b983491622 0x14dc70489088517)) (q (w 0x15fc30e85cf12f2 0x197c3308de30aa2 0x235417f833f0bbe 0xa2c588837301f6) (w 0x2400383490486 0xa2c17689448517 0x11f46b4428b8012 0x1cdc6f18550859f))) (q (q (w 0xb762bf855085b7 0xa2c177c1dd0ed1 0x20ea145c0071622 0x120a17ec0a50076) (w 0x31c27b843b06f2 0x135c03e85271ad2 0x146c0ee80fb05fa 0x241c58885b109f6)) (q (w 0xccc46a832105a6 0xb72063c009000e 0xbba16ec65f1bc6 0x240038b11069e) (w 0x1ac44ee828085df 0x9542ca87190e42 0x263c46a897106c6 0xbf64558943107a)))) (q (q (q (w 0x263c46a86c512b1 0xbbc14543059156 0xbbe16e861c8517 0xa2c188c2f71289) (w 0xb74333428b8012 0x1c07d8b110cc2 0x202c33843298516 0x235419f80c0865b)) (q (w 0x22ac4a1883d131e 0xbbc4bd435b920e 0x9dc1948b1101f6 0xd440c6828b070e) (w 0x19820c6c009000e 0xe0406c85ad0a72 0xc8c2a840d99622 0x240c680d885df))) (q (q (w 0x120a0c6c28b000e 0x14ac3148857094a 0xa2c2ef87dd0fc2 0x3ec46a835b0012) (w 0xc8416987e50666 0x1bc1a78007031a 0x1722191c00906a2 0x3ec17e85df018e)) (q (w 0xc8416989070fca 0x90c42b8b110646 0x24003818d0666 0x126c0798304818f) (w 0x1484314894485fb 0x26a42c282fd15b2 0x77c38f89b5018e 0x23540d9824310ae))))) (q (q (q (q (w 0x1f9414580fb1622 0xc8419982d3120e 0x31e0038009031a 0xb22121c5270c1d) (w 0x2f0445540e181c2 0x9041a682450c4e 0x215c05280e10372 0x23540d98287040a)) (q (w 0xb4c48387e50516 0x7740c683210666 0x146c21385770646 0x1c58880c709be) (w 0xd4406c40c78012 0x4ac06340d98cf6 0xec290847881c3 0x1f9407d883b11aa))) (q (q (w 0xb4c1738321120e 0x18d2095c0d90666 0x3820c6c4df0c9a 0x1c14580c70256) (w 0x9405f412b8012 0x1be416988d511fe 0x31c0c680d90666 0x4ac0708b110516)) (q (w 0x2352012c009000e 0x1de41bb8243034a 0x1f941908907004a 0x31c41d80d90666) (w 0x1c58880fb0516 0xd6400240078012 0x346c1254009898e 0x330c4d2873f0fd2)))) (q (q (q (w 0x23fc4a1883d004b 0x2440d89931156 0x256a004c8d5000e 0x1a4c21a82b119e6) (w 0x177c44d80911076 0x264a063c82b004e 0x226c40d80c70196 0x29d2004c0070012)) (q (w 0x1024063c25115fe 0x322c10640d989b2 0x32c4ad82b11202 0x226c048883b0d26) (w 0xf2065c82b004e 0x198c07e816d00ae 0x1cf4614403d9c7e 0x263c01e80e18672))) (q (q (w 0xa6c1ab808d098e 0x6bc26c81a1120e 0x13fc27c864f0a2a 0xf626c80c70bd6) (w 0x2364c982d112f9 0x264404686850c31 0xf41588993004e 0x2440d882b000e)) (q (w 0x72405e8a2c807b 0x8343ef87ab0e8a 0x9c41d869312b6 0x94406c82b11326) (w 0x1c01e88d50812 0x226c004881b1056 0x13c425e883a8013 0x9c47e403d8b66)))))) (q (q (q (q (q (w 0x13fc01280c791fe 0x380a012c5eb09f2 0x1842095c2510b3e 0x20ac003812b004a) (w 0x5b640d8009029e 0x26944c8873f1645 0x23544c98cc3004e 0x6340658992831b)) (q (w 0x1c40d816d1202 0x3f2065c009029e 0x241c14d80e102f6 0x4ac46a800b01be) (w 0x36641580d9029e 0x2341b88a550c31 0x264c013899104be 0x29643ef408d91aa))) (q (q (w 0x20ec349895b041a 0x10244c98251004e 0x1c06c82b1011a 0x206c004814f1056) (w 0x2352004c89b0196 0x1c3c4a24025804a 0x2400380250016 0x1e8c638400b9036)) (q (w 0x37042fa82470e7a 0x167c2c786550832 0x170c4a1883d18ae 0x9442cf87fb07fa) (w 0x945808906804b 0x1c20482510b3e 0x215c005881b0012 0x262f6889b000a)))) (q (q (q (w 0x2e46a860111dd 0x2c012c34102b5 0x12ac411400b9622 0x25143e68cf7175a) (w 0xd0432f85850c3e 0x1c46a81af1622 0x2c44012408d84be 0x940468856804b)) (q (w 0x2e40d80090016 0x140c1db839d0cb9 0x263c4bd8d31125a 0x116458884c711fe) (w 0x145412c84530312 0x277439f8b2b08ee 0x2c1328721134a 0x206c004800711aa))) (q (q (w 0xd043e8400b8812 0x143434b40259622 0x97472e8ced0466 0xe2c14487b90ec6) (w 0x2fc40098d050b26 0x1bac3cd8d5513c6 0x267c3d186fd0c3e 0x1d0c04e80af0032)) (q (w 0x2cf439e873f0e82 0x59c12f8477142a 0x1c46a8523035e 0x2c415881b004a) (w 0x18fa005c4090012 0x148c0d585950c3e 0x4e46a881b0016 0x16c42e78d1d0f1d))))) (q (q (q (q (w 0xaca012c5df05e6 0x5340f983b70ac2 0x322c290807d0b9e 0xb64012895911fe) (w 0x2c4412b83cf017a 0x197c16e855110ae 0x95c58880071bc6 0x2c41586930bb2)) (q (w 0x9600380090026 0x2c440128e2d079d 0x2629180090026 0x82414a864107e5) (w 0x1c0c34186e50d3a 0x65c01b86a30d42 0x8c42bd804d0716 0x157419281690bc6))) (q (q (w 0x1bac346821b043a 0x1cc438587a30dfa 0x1cf439f87410032 0xdc41f68b3d0e76) (w 0x16540b381ab04a2 0x966bf89448027 0x2c40d80130011 0x286a004c523000e)) (q (w 0x17b4004400b8bbe 0x76402240099136 0x4e112822300ae 0x2d6a022ca3310bd) (w 0x196c32c87e90bea 0x1484667894480af 0x2f6588865e811b 0x25142ef8ccf0c25)))) (q (q (q (w 0x1e429640098012 0x1a8c3c580390a26 0xe0433c84888073 0x1e60be82f505a6) (w 0x269c574841105dd 0x35a065c0091622 0xd3c1c2814b04e2 0x1c8c5db846f11fe)) (q (w 0xb4c1c040d78f56 0x37e2ef81b081b3 0x22b452680871141 0x29444a240e19156) (w 0x22aa0a5c0090257 0xeb41a840df81be 0x13840ca414d86a6 0x1e943f489a282b7))) (q (q (w 0xc7c2cf80ab120e 0x59e03c84891326 0x22ac0b6c5df13e5 0x626004807902f7) (w 0x1264080809714b5 0xe7c1e5897d0052 0x21c4ad8993085a 0x1ea437785950366)) (q (w 0x151c59387a50fd2 0x21e14282f502fa 0x4064ac88051325 0x264c0b382451009) (w 0x2c9c3d287cd12b2 0x241c1a4838482cf 0x25cc40289a3048a 0x21c0b38a4d129e))))))) (q (q (q (q (q (q (w 0x1e943e687e90b2a 0x21e17a817d164e 0x2404526802311e9 0x21c0b3c94511e2) (w 0x1c0c480e10042 0x1fa42ca814b0012 0x7ea043cb270f4a 0x114435440e19096)) (q (w 0xe140ba80e10c0a 0x1c277819106a2 0x3a8c00482f51622 0x17a2070c9710296) (w 0x256421680e1048a 0x3862ca814b000e 0x3842ef8ddb0c51 0x25c059800905ea))) (q (q (w 0x1f3413789070076 0x148c0438b270f4a 0x240bd800911aa 0x264c595864281c3) (w 0x21c0f280e112b6 0x1ea43d289dd0fd2 0x240038523164e 0x22043c8d50296)) (q (w 0x1f341de40e182da 0x322c21687a511fe 0x25642ca8b2704aa 0x1c58880e109fa) (w 0x21c46a814b0012 0x264c06b80aa82f7 0x15a055c1db131e 0x264426c839f0b3e)))) (q (q (q (w 0x15e0138a4d1056 0x167c0be84e10c35 0x145402b89930156 0x5b408040ab91aa) (w 0x2c9c12a87a50f9a 0x2354043817b0156 0x21e0a58009000e 0x5341bf85710701)) (q (w 0x2419982eb0196 0x19e41c340ab810e 0xbac0be83310702 0x35e0f189928197) (w 0x1cc4028883d0611 0x6d410885b5071e 0x1f8c3f5800b0346 0x360c5ac8a110faa))) (q (q (w 0x18dc0f284e11056 0xa3406580d70046 0x16542a38a53120e 0x840b38823085a) (w 0x21c05580fb1076 0x226c00380090296 0x2d40ad89068017 0x1f341fc898f066a)) (q (w 0x25644c98e8f0f4a 0x21c055800b056a 0x2e00480070296 0x294010c03b120d) (w 0x17240a0867c80a3 0xd2418f818f0706 0x17144a240879c7e 0xdfc0a081568157))))) (q (q (q (q (w 0xc7c35b85c90702 0x2205ace3f0692 0x1adc1b040ab8156 0x142065c8d5084e) (w 0x32c16e82d30642 0x2c42481b31622 0x22ac2ef8009004e 0x5c459387ab0e46)) (q (w 0x22b2028c8d50156 0x5c42ca8051062a 0x14646a81b30156 0x109c14d823f0471) (w 0x322c0d288ff120e 0x2ae58884fd0bb2 0x109c35b833f1c19 0x177c05e82dd0b0a))) (q (q (w 0x235416980ab004e 0x2ae588800900a2 0x1c7c4da8b2709f9 0xb32065c867035a) (w 0x197448384c90336 0x2c242c285a10e6e 0x1c7c34d89b518aa 0x58405287190e42)) (q (w 0x219427c84ff035a 0x35e01388d50a8e 0x1eac39181ad10ad 0x2ac06580d7164e) (w 0x2c00480071622 0x264a005c05111aa 0x172c4c840ab8b96 0x16cc25e40cb804e)))) (q (q (q (w 0x6944838e3f0d6e 0x32c59387a50f9a 0x14400580ab0bbe 0x11c2005c00911aa) (w 0x14626d80a7013e 0x378c4d380fb05dd 0x2ae588809f8666 0x23ba06bc0090016)) (q (w 0x6041a841019916 0x241a0a5c37f070e 0xba4012414d94a6 0xfa44c940259136) (w 0x23bc0e1845b02b7 0x20ec12a83310112 0x2c06b80fb004a 0x99c0f240898012))) (q (q (w 0x9441d808902b6 0x2400580d701f6 0x7cc2e7400b800e 0x198416e8e1306a6) (w 0x1e445582f90702 0x1484003817d05a6 0x2c00480fb1622 0xbd417c88aa804b)) (q (w 0x24a4020879080f3 0x26e430f87190e6a 0x10614381b30542 0x2282044c00b0119) (w 0x37c526889d0c16 0x1c14380891156 0x96004802511aa 0x1adc1c0806b02ad)))))) (q (q (q (q (q (w 0xd2413783210782 0x148403c8025120e 0x2c00480fb1622 0x1ae1888008804b) (w 0x362044ce2f0cc1 0x9f41f5835102e6 0x24169806b0296 0xa6424e851e80d7)) (q (w 0x1adc4508353120e 0x60c71685cf0b62 0x22ac05e866105ba 0x148400382d300d6) (w 0x3ec41d8b1111aa 0x1a0a035c00b0012 0x12c01c86d3038a 0x54c05b840717d2))) (q (q (w 0x136c30584af171e 0x24a414280a502c2 0x277434d86d70e32 0xe63e787210f36) (w 0xd24190807d05b5 0x228c3ae88a08097 0x226417088950072 0x107c4248007100e)) (q (w 0x251431380090016 0x2c290802500d6 0x2c25d402591aa 0x2420f89448073) (w 0x29440f0406b8016 0x9c0048007149a 0x22b42ca831480fb 0x23540d9806b02e2)))) (q (q (q (w 0x110402d4025804a 0x8744fc8c5500e2 0xe941d48699136a 0x17c438f87cd0e1a) (w 0x6cc0ef82990c3e 0x1ada02dc2550b2a 0x148402d890705ba 0x263c1698b11004a)) (q (w 0xa14072800b01f6 0x235400482df11fe 0x1c6328808880d7 0x1ac17f82dd084d) (w 0x1c401280fb03b6 0x1ae0048b1105a6 0x16e14380e500b5 0x27741818be90de9))) (q (q (w 0x1c341d283a90dae 0x2bcc30f85f10e42 0xa1c02d88670d9e 0x116403580b5120e) (w 0x263c2ca825500e2 0x6cc29080071286 0x3ec588802511aa 0x16e00482d30016)) (q (w 0xe7c1d4831710b1 0x23d4205870680d7 0x1a64035885d12de 0x1c6438f8c271252) (w 0x6cc1b089b90be2 0x384c57b833f01f6 0xd4c1a881f300de 0x1adc2e785b1120e))))) (q (q (q (q (w 0xb742c28e2d084e 0xb4c02d80bd0cc2 0x240038b1101f6 0x9446a800b0a42) (w 0x15e02b851480b7 0x253c02980a11375 0x10b421884291042 0x2d641c8854b001a)) (q (w 0x18dc3b68c8314d6 0x15c2ca8255000a 0x293452880b5120e 0x24003894505f2) (w 0x23540d9800b0a42 0x1d2006c05b004a 0x250c16a84590056 0x15e2cf8867107a))) (q (q (w 0x18ec4c782f10055 0x15c4838e3f0692 0x250c41e899310ce 0x313c5fd402b8a42) (w 0x94c0ff875f00a6 0xc9411d81690816 0x26d4616821d0436 0x1c7c38689290d32)) (q (w 0x21a40ef861f0e32 0x9542ca81db0366 0xac065854300af 0x2354012805b001a) (w 0x1ae00480070016 0x84c21686fd0989 0x954434839512b6 0x16cc06585950bd6)))) (q (q (q (w 0x1ac4838e3f0d6e 0x1c02d800d0056 0x6cc00585210012 0x12a006c02511aa) (w 0x2c00480fb1622 0x12e01384d28057 0x24005852113e5 0x2bdc4bc405b928a)) (q (w 0x9c12c827f0a2a 0x5a400e80c080d7 0x1c6438f8c0d0d32 0xac48383a1050e) (w 0x187c4dc870d0d1a 0x6cc003806b0b2a 0x251446a800d004a 0x11744a7402b80b6))) (q (q (w 0x325c4ad405b92e6 0x16c08a84db0166 0x2934528804b0b2a 0x241b2800701ca) (w 0x14202dc0270366 0x26d44b98c2d18aa 0x1c8438f856b13ba 0x9fc3e7804d12b6)) (q (w 0x251c43481a7043a 0x187c0f2870d1082 0x9542ca81b30c46 0x2514015805b0196) (w 0x1c46a8025001a 0xe441d400d8016 0xae71f86b6804b 0x2201cc6df1289))))))))) (q (q (q (q (q (q (q (q (w 0xe2028c00d0156 0xe6006889b0016 0x16e4c980271321 0x2402889e71325) (w 0x146006800b0a42 0x14c2e387470d4d 0x1e9410d8dfb03fe 0x1fbc3f485490e22)) (q (w 0x18dc25882bd1ba2 0xf4214802b120e 0x1f2c20a87c5097a 0x2441584d901d2) (w 0x16540d5800b0a42 0x1c028803904aa 0x1374232403d804a 0x1e245f8855d0832))) (q (q (w 0x1c043d189d101d2 0x16540d587d30f96 0x313c3a7405384aa 0x57c6e887270df6) (w 0x16cc01589070c6e 0x14c20a84bd0852 0x6ac29089e710ce 0x23bc22c83bf04aa)) (q (w 0x14e1988553183e 0x494433867512b1 0xf42a983b900a6 0x3400580090662) (w 0xe412a85950356 0x360128051000e 0xeac51f803703dd 0x171c3df874b0d4a)))) (q (q (q (w 0x1574118804d0bf6 0x86c10e855717e2 0x277438887a5097a 0x1f2c21684310852) (w 0x128c3f787e90df6 0x13840f2815f16ae 0x2c0038051001a 0x9412a85950356)) (q (w 0xbdc0a5400b8072 0xb9444d8273128a 0x965f286e0801b 0x36004800b0019) (w 0xe600580e30011 0x23bc42b801f1055 0xe401ec945043e 0x1da2028c00b0012))) (q (q (w 0x20ac68388230ba6 0xe44a2821f10ae 0x2354005800900a2 0xb3a01cc00d03b6) (w 0xcec1a840518692 0x165c0c3835080a7 0x2403c889b09ea 0x175459a406b8016)) (q (w 0x38447f40718166 0x1d6004800b0696 0x1d403880e112e1 0x554360407180d6) (w 0x6fc1ea805500ba 0x241c03781b90376 0x2cc1a483510f22 0x25ea02ac28509b6))))) (q (q (q (q (w 0xe0c17c83930a3a 0x90c2e484210702 0x2c40518bf100aa 0x27744da801b1656) (w 0x1c7c49487310d36 0x2c4459a87190e42 0x14840d7834b0fca 0x3ec26984db0166)) (q (w 0x325c478405586ca 0x15447f81b10fce 0xd9405984db09a6 0x14840d7834b1622) (w 0x1ac038882b01f6 0x2c01c800711aa 0x1f9c56c40558012 0x2c44540871f136a))) (q (q (w 0x1c62e2886680d7 0x277403886c300a5 0x3aac38c87211252 0x20408b4053850a) (w 0x172411f81410442 0xbdc4bd85030b62 0x6dc02985970706 0x28643f28b1100d6)) (q (w 0x14e2ec827311aa 0x148a035c4b90839 0x14e44d88ef00a6 0x14a035c06b0a01) (w 0x1f9444d882b0846 0x14844f4894480a7 0xb8408c40719136 0x25141f184df0486)))) (q (q (q (w 0x14c0384075869e 0x23fc00f886680a7 0x159c035866080e3 0x9c2ef80bd0a0e) (w 0xec41eb406b9622 0x1e5c2b180f10a5a 0x16cc28487af0da2 0x137c36489590732)) (q (w 0x58468388b5084e 0x151c035886700e2 0x2c00487e51622 0x1c26d81af1432) (w 0x2fc410c838c80d7 0x101c6198dd717d2 0x1bec1d289dd136a 0x2dc390871f0da2))) (q (q (w 0xa1459a86c9116a 0x20f4433898f11fe 0x1c626d81af1286 0x26e41d2854900b9) (w 0x1f6c0dd85f10aae 0x79a040c1af0f22 0x1d9c040884f1b8a 0x1c7c4948731136a)) (q (w 0x241c19f8ab70e32 0x140425c85c90692 0x2f42c285070cc2 0x1f94588800700e2) (w 0x6bc0ed8a190016 0x2403580fb0a42 0x1f94588806b00ea 0x14c415800b0012)))))) (q (q (q (q (q (w 0x2401c800711aa 0x1afa029c0550016 0x9cc49c895b14fa 0x15617c84db0166) (w 0x27745958a5112b5 0x6bc035cab70e42 0x43c4838055115a 0x239c059899300b6)) (q (w 0x1c62e2899280ab 0x264c03882351159 0x25cc02a88690012 0x1c01c805311ce) (w 0x251201cc00b0012 0x1560048053949a 0x108c17b80510b2d 0x1462ef87e51622))) (q (q (w 0x14444d81af13f5 0x30c71c88230506 0x2941a283190bbe 0x1f9466084cb11aa) (w 0x2514588853d08fa 0x14f402a8857018a 0x2c00480071622 0x2f742ed855680a3)) (q (w 0x1c6438f87ad136a 0xa140d78b351782 0x155a02ac1c30a8e 0x1e8c34c86e9033a) (w 0x1c62a387270e56 0x3854228848b046d 0x1c43c980e7002a 0x6bc2a381c300aa)))) (q (q (q (w 0x1440024055850a 0x2c20440398072 0x5f436640398072 0x35145f840518296) (w 0xd745f48c4b0daa 0xbdc43340758606 0x2122040c0791092 0xb94028814b04e6)) (q (w 0x16cc303802a80a3 0x91413b85e301fa 0xae1a482e50706 0x482044c0790011) (w 0x215a046c34905ca 0x2c00480510112 0x4d456f895880a3 0x9e40b884f909fe))) (q (q (w 0x2562044c5d9004e 0x8c24b8ae10c5a 0x226044883b04e6 0x24044807d1155) (w 0xe400386510016 0x1f41f3890680fb 0x216203ec00b0012 0x219c12c80231546)) (q (w 0x20401c800700fa 0x414389407d8012 0xd941a8830700de 0x16b40a785308113) (w 0x17842d98089070a 0x253c2168cfb045a 0x251452689391052 0x1fac37587e30e62))))) (q (q (q (q (w 0x164432d87ed0f36 0x2c139800709c2 0xa1c01c86370012 0x388c1f282228113) (w 0x10840ba820b061e 0x241c1a4831d0b12 0x2c00482730112 0x2262ec80390ca2)) (q (w 0x148c0448a4f1155 0x1f603e80090102 0x20403e8d7f10cd 0x146028800911aa) (w 0x215c00482f91289 0xd94025894480fb 0x17ac01c404b8012 0x241a025c8d50096))) (q (q (w 0x177c12c80b50a86 0x11442e408990ce 0x219c12c808902ee 0x2446a807d0096) (w 0x2512022c0510072 0xe4c0a5404b85c2 0xdfa028c2e506a6 0x1441c081730726)) (q (w 0x1ec4fc405185ca 0x313c3ed86af005e 0x358c6e088ef0dca 0x1fa44a282e11a52) (w 0x2694494879b0d32 0x2b6c38c87210e3e 0x6bc0048039000e 0x13fc27c8045001a)))) (q (q (q (w 0x15dc13c8086805f 0x241c26382ff131e 0x2402280e5005e 0xbe00681db0016) (w 0xf3400d84dd033d 0x1f4c3e589290e46 0x1ee2c881af0f92 0x1ec015837b0119)) (q (w 0x150c483894505c2 0x24003802f0b22 0x11400680390016 0x36005800900a2) (w 0xc4a015c2f71129 0xa0c71f8349063a 0x40c3b882a3120e 0x1fbc39186e7023a))) (q (q (w 0x138429185910cb6 0xe400680a502c2 0x11400380090016 0x1e005840911aa) (w 0x2621c879f0aa1 0xdfc1c381810555 0x72c07784808017 0x1a006c2bf019a)) (q (w 0x604089402f8526 0x153a01cc38706fe 0x18f419e40458406 0x614231873280a3) (w 0x4095881a80f7 0x143c5fc407d800e 0x1d4c37286910c72 0x15cc14840878e9a))))))) (q (q (q (q (q (q (w 0x1e8412487ad0fe2 0x2b6407b84310852 0x16545e985b90a8e 0x23540d980070a46) (w 0x2360f688aa8113 0x2422050c07d10ad 0x24ac44a40a3892a 0x17d439240ab883e)) (q (w 0x155c23d830d0dee 0x56408d40b597d2 0x1b5c4ee89b500ea 0x1c7c0df81bb1252) (w 0x2cd45e087190e42 0x1d645a83a9050a 0x12f437b82330399 0x1bac5f482cb185a))) (q (q (w 0x1c7c4ee8699136a 0x2de0d985950e42 0x26d4375801b0169 0x24a43f886d713ba) (w 0x1c64390871f0716 0x165415b8a81058e 0x2b40d980070a46 0xae025802a816b)) (q (w 0x206c04488370155 0x1c05a89450002 0x12f2055c8d50142 0xc0c5f58be91a02) (w 0x1a7c4ee87cd1812 0x1eac3d487a50fe2 0x17e42fe85570f42 0xe2c1d280b7054a)))) (q (q (q (w 0x2d4055809b116a 0x23540d98595015a 0x20ac29180070142 0x2ae4ae8ba08143) (w 0x206c1768b45013d 0x251400280070002 0x15aa050c0a1013f 0x251446a85230656)) (q (w 0x27e04f80a1000e 0x151205ec4130659 0xb4c40584730012 0x12940c285230bb2) (w 0x1654649818a8013 0x95400380011036 0x115c26b8523115a 0x129400380011036))) (q (q (w 0x28f408084d68183 0x2445680c111aa 0x148c4a28457094a 0x1c000881b013e) (w 0x178433584048013 0x35cc5fc899b0bc6 0x18c42ca85b90a8e 0x1f8c3f887ad0a46)) (q (w 0x1fac37587e90f4a 0x2b4427409f800e 0xf1448385cd11ea 0x206c52881a916ca) (w 0x366c04640c18002 0x1fbc39180c11142 0x23540d986d91b06 0x1c31880011036))))) (q (q (q (q (w 0x27c47b408d8a46 0x35ac4c5801d1266 0x18c42ca84d91012 0x27e4b58523000e) (w 0x432060c5c11035 0x1bcc555828d0a16 0x3043f887310c62 0x1e6c4168dd7154a)) (q (w 0x1fbc3f487ed0efe 0x426c88090fc6 0xfc477896b0c62 0x226c63280ab013e) (w 0x23419882ed0292 0x24000881b0b2a 0x27e4a28523000e 0x2a9409c871702d1))) (q (q (w 0x27743cd86fb1bae 0x1fbc477838b0752 0x103425180e90fc6 0x165426c88091316) (w 0xcc429181ab0c62 0x2ae00380011036 0x24bc414800f0b81 0xbb42ba885f0156)) (q (w 0x26c52881f111aa 0x24000881b013e 0x3e4a28523000e 0xbdc5b285eb1129) (w 0x1fbc242872305c2 0x27e0d986d91b06 0xbb414782e30909 0x3c04f88d50aa6)))) (q (q (q (w 0x18c4000881b128a 0x2629180070012 0x1c2ca87e315a5 0x26c26b400f8a46) (w 0x244a284571136 0x1c000881b0a46 0x1af4374829c8013 0x1ca43fa87f9038e)) (q (w 0x18f42ca89d90a9a 0x148c2a3828d000e 0xecc3a88510813f 0x2d34339844b020a) (w 0x1eb43f88051060e 0x16e4146863d0e62 0x148a028c547000e 0x26940c940ab9c16))) (q (q (w 0x54409b86b48183 0xf8401b80d10216 0x1c24352868700be 0x315401782090e0a) (w 0x24a434c89b513f2 0x1c6438f81bf0376 0xa145e089b90be2 0x1a340d38735176e)) (q (w 0x1c3410e804d0436 0x16540d582550182 0x30ec33f402f8a46 0x2743868699034e) (w 0x187c2f8871f015e 0x16545db8285005e 0xde29182550356 0x1c2a6801d013d)))))) (q (q (q (q (q (w 0x206c2e0801d8a46 0x235400389450002 0x19dc4a389730156 0x440d80ab11aa) (w 0x17e4a28009000e 0x48c33580870765 0x1eb43f88573169a 0x1e8421884290492)) (q (w 0xefc5938bd301ee 0x1c29185470b72 0x319433b897c810f 0x17c015808711aa) (w 0x251400480011036 0x28c451405f800e 0x440d805f083e 0x25f202fc945000e))) (q (q (w 0x115c44d408798ca 0x440d805f013b 0x1dd202fc945000e 0xa9c219804d0f72) (w 0x2cc0d3868d043a 0x265c480409f84aa 0x23541768a3d0c52 0x129400380011036)) (q (w 0x23d2051c9450142 0x6b404f885719ee 0x15cc09185e50146 0x1eb439187110f9a) (w 0x27243d087ab0f4a 0x16542dc8547011e 0x9540d58009077e 0x1294003852300be)))) (q (q (q (w 0x28426b89450142 0xf6422b405f928a 0x8441f886bb1136 0x48c66a855504b6) (w 0x34d45fc85731422 0x16e42a38e8f1b06 0x2514000881b0b2a 0x1e943f187f10f5a)) (q (w 0x1b643f586eb0fd2 0x23e00386310a46 0x300c36982010af9 0x2664078804d1a02) (w 0x29c25785fb0896 0x7543c1882d02c2 0x13840b287f10c62 0x23dc09c896b1266))) (q (q (w 0xbb444d803f18ca 0xefc2ca84e1011a 0x1fbc373869f0fc6 0x2436c87ed0f36) (w 0x23c52886310a46 0x1c000881b00be 0x440d809d128a 0x19ba01fc007128a)) (q (w 0xa41ee868f07b2 0x13cc0dc81e90032 0x16cc2de83990aca 0x1d9c192855d084a) (w 0x31a43468c55097a 0x20dc01f81ab04aa 0x1c043d286eb011e 0x1fa43f587f10e22))))) (q (q (q (q (w 0x18c436c87e30fde 0x148c2ca800700be 0x226a004c9450012 0x244a284a11706) (w 0x6600380011036 0x148a01fc1a5120d 0x2512026c0070136 0x6402680090ad6)) (q (w 0x152c00686828013 0x15742ab87250746 0x26d43e2822d0262 0x1f343fb89290dae) (w 0x1c64390871f0f32 0x1654150861f1372 0x1c5e982850366 0x2f2006c523085a))) (q (q (w 0x2ac20f40199686 0x1c000881b113a 0x2122026c9450012 0x20dc4f486291cca) (w 0x2514291842d17a6 0x1c000881b0102 0x17e46a804d001a 0x20dc02f89e91131)) (q (w 0x148c026842d17a6 0x251400380011036 0x224428405f91aa 0x244a2889d05ee) (w 0x20600380011036 0x20dc4f4880700bd 0x2354040842d17a6 0x1c000881b128a)))) (q (q (q (w 0x2b4541405f8a46 0xbec20f885715b2 0x226142889d129e 0x198432280190aa1) (w 0x202c169847308aa 0x206c29185d9030a 0x228200cc0070002 0x20dc4f4871f06d6)) (q (w 0x2241428e090542 0x206c00489450366 0x148c2ca80070002 0xbdc7198ad08113) (w 0x440d808d928a 0x17c044408f800e 0x914005405f91aa 0xd7c3d287cd0bd2))) (q (q (w 0x2f4c20f88a1112a 0x165404082d3085a 0x148c02f802b11aa 0x251400380011036) (w 0x2cc09d80208017 0x22744a788f1083e 0xd7c53b8b2a8043 0x10b45e9841f1142)) (q (w 0x206c291800b0042 0x251400480070002 0x2e002805f11aa 0xb6c2c084ad11ed) (w 0x241c32487370642 0x206c29185d90076 0x120a010c0070002 0x215c50c8021083e)))))))) (q (q (q (q (q (w 0x2400c87e10b52 0x440d89450056 0x23c4564021800e 0x235402f800b0042) (w 0x201c00688488017 0x10b45e9841f1132 0x293429188d5009a 0x1c000881b0016)) (q (w 0x4ec01f400d928a 0x148c44e88f1083e 0x206c4a288d50012 0x228a010c0070002) (w 0x842168bd3083e 0x148c00588d51466 0x206c4a2800d0056 0x15b2010c0070002))) (q (q (w 0x2404216861717a6 0xac01088ad12b6 0x440d8523001a 0x2c46a8009000e) (w 0xc403f400d928a 0x111c212815d04b6 0xde444e88070082 0x107c38c8735181a)) (q (w 0x187c4dc8907106e 0x64190833700d2 0x148c2ca820f0f2a 0x206c4a281b30012) (w 0x8614280070002 0x22b401fc2f704f5 0x251400380011036 0x107c01088948083)))) (q (q (q (w 0xc8405289070076 0x324c020820f0032 0x293400680f310ae 0x440d85230016) (w 0x51c46a8945000e 0x1b7c00e814c8017 0x206c0048927129e 0x226c4a280070002)) (q (w 0x704003400d8016 0x10b436f85230b2a 0x148c005889b128a 0x740068918803b) (w 0x251400080091056 0x226c4a280bb000e 0x244a8400d8016 0x440d800d0cae))) (q (q (w 0x764a2800b000e 0x241c22684e50089 0x28346cc846911ee 0x1184053801701d6) (w 0x1cc44ee80190666 0x1ea44be882d1266 0x741cf877d0f42 0x195c17685951056)) (q (w 0x1b7c2a3875510ae 0x1c000881b001a 0x148c4a2800b1136 0x181430186b2802f) (w 0x3400b80f30fba 0x206c4a282ed0012 0x3600580070002 0x18c436f8d2d001d))))) (q (q (q (q (w 0x148c005889b001a 0x2542005c945000e 0x253c05a88591c26 0x251400480011036) (w 0x49c235400d800e 0x1654006800f885a 0x3600585230356 0x17c41cc816f12a1)) (q (w 0x208449380371c5a 0x2514004859512b6 0x1164142800b0a46 0x1654007800d002f) (w 0x36291800b0356 0x148c0058693092d 0x1c045928444801f 0x1f243e987cb1252))) (q (q (w 0x2c9436e401d8356 0x3a043fe87f50e5e 0x11ac3e2842907b2 0x242c40e85b7003a) (w 0x9542ca863d051a 0x215c15c80070a46 0x20844938629001e 0x3754349883712b6)) (q (w 0x6ac00485951056 0xbb4291800b04aa 0x206c4a2800d11aa 0x208a006c0070002) (w 0xc2c291400f8012 0x34526800f10ae 0x2c4a280011036 0x125c649400d800e)))) (q (w 0x251400380011036 0x2b405b8af2803b 0x253c478801d10b2 0x340d58009124e) (w 0x95400388d501ee 0xec5230016 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1040449),(1,2150098839976533167854894152990724),(2,2064508),(3,126),(4,1646637),(5,368680),(6,68176230932525),(7,589869),(8,1022631564423604698249911697414),(9,321259788886809154839838091806822352912412),(10,616558821264896821219909902359),(11,7858871461340172951597),(12,139094663733276),(13,170436516552711),(14,7822230203362007646253),(15,3800412115392620994585),(17,563012082338537545),(18,10049005836358099725656899762067983970336180846596),(19,2040049),(21,1121502422502916136),(22,1657439569421647980),(23,1460496916172791517977978308034566),(25,172882219810323167008558002579461862924294),(28,7121289991998519246876),(30,524944912936071740724242358300),(31,9298280526567771021436),(33,92369782481033),(35,136901479833696),(37,12953526455),(40,8376914971890400393816750170759197),(41,14295769241),(42,5050929122188063665198779597135897),(43,343034536569444434818936424344064870391836),(44,4169401056556356968473),(45,16912449648),(46,427414925729758034899561697379515650818077),(48,37783433377471235946291241),(49,1121497472553500744),(51,238047958835241),(53,2810232848323040684562013492954101830184574996),(54,64986884076261718724296848),(56,11474383777233774125092),(57,4685981960860659744827),(58,153823748461881318610667528219857057423380),(59,14647012061240331747334),(60,106115288473640),(61,8892290020762505183260),(62,1646745),(65,131955422724237),(67,1135044008785412220),(69,64382236685490218271604764),(70,1135013220311859296),(72,16711589932),(73,10330613559580208341014),(74,124824727087445609443172371),(77,572019281995604009),(88,107606942146050016757915653),(92,37783433377468486831743017),(95,247727118509875222),(99,12214730806),(105,572025879736975463),(106,563000534916046868),(109,11342651488),(110,7969961829223414095968),(121,136903762026592),(122,8117414157132474056725),(124,552187755378171936425761931292),(125,241),(127,869297544769044524),(131,2150123604822501335320604474130436),(135,1121502422637944876),(136,41874982215963110191099310230921904156),(137,106115691405456),(138,594249000925080241159874519064),(139,5940563244048148340765),(148,5111692163220063639771231480545308),(150,4612235519710038925348),(153,9076667383459068944550),(157,1139516821147672745),(158,12101501001654193037329),(161,626472016712384479885658611864),(162,1135012122008674428),(169,50583239565331),(177,1121514519010918552),(187,4612194971918082056221),(188,106113677910112),(190,106113677860892),(191,529898787090003041396180942873),(192,106113677795356),(194,106113677393948),(201,15533545678125857538068),(204,59485528957200231372036462875813158918),(208,563000534916046884),(214,11363433064927097757721),(222,13208440776058034528291),(231,596753900057039821689136218208),(232,8892199941622730260576),(233,7121285486197787639852),(234,1121502421429977112),(235,616568495623311162791795941420),(250,1121496924341739622),(251,136903493337240),(252,55617303109844975584608359),(265,10920801280799883427865),(266,945901042652929926049672216625),(267,75263528306237162711728280),(271,1121502422368616476),(272,846773498378551340),(274,1062952877964754988),(276,5132066170109535359391126357024853),(295,1139548158973935712),(300,10201464856),(305,6369444227231715122959442204016680),(308,277317913421027124641863434246),(309,7121298999747529146412),(310,12819243169),(313,106114751733804),(314,7969930299079092404295),(316,132504104607788),(320,124834135071054884078067737),(341,106115691372688),(343,208915733127281),(349,31132533345454080179601433),(352,1955539536992067067912),(353,16710533164),(363,1860088912900251715),(370,106115556016156),(376,37783101264013716724457497),(385,10330613552982870097937),(396,211),(397,9187347846251118592044),(398,106115557187628),(399,106115557187612),(403,1139531664621174828),(407,106115557138476),(419,9298280528217038094390),(426,9076640358562769789097),(442,1139516820878098456),(446,9187586551326631600224),(457,106114751643692),(459,968391031363125350),(464,169337273360425),(471,8892299027961759973472),(474,21878325319),(475,118210990497894),(477,37782916796572979628900377),(483,15237582615918338859061),(484,3136212235148765478941),(486,1878069771338743844),(495,881516070650769097028815585300),(497,9187347846801814454316),(503,12986944723789992402969),(506,195718506192932),(507,195719311499300),(512,130567973429475023482552332),(513,8117540282664878342240),(516,1482796),(519,7121289990349184041004),(523,459406197741830160),(525,1135044007644069960),(527,136902151053414),(533,1992455542037708685328),(535,1121506821087354976),(539,9187586551326631714912),(542,132505178546272),(545,132505178087520),(548,2695449),(551,562212435567377803188821720758345690824708),(561,121510329843740),(565,1657386790648389673),(573,911208497890863509114091372561),(583,119311441666144),(589,119311307448416),(594,136903761928288),(601,136902687793254),(602,999920077515260000),(608,1572991),(611,2039920),(615,12987079838376621506589),(619,136902687375456),(628,4361195967071186534164319375196204),(634,9334921797191528087596),(636,917571),(639,917511),(642,421967083977695079762037259926978739355652),(650,13422690376),(657,112),(660,2210946068787488179126735906848772),(665,72845898158551074480111712),(672,7969961829224621981798),(674,990910679237263456),(679,1414200105942573098),(687,1139527816331092064),(693,136903493492838),(695,16711852216),(700,130856313757798),(715,9334921800491069677612),(725,13134590733973237112873),(727,7121285486749086908460),(733,1245249),(757,68727060471849),(760,486426146708537385),(776,426028),(783,231454445838372),(789,58337681405931213911490604),(803,136902150922336),(811,1121514517668733024),(821,1720444884026663003),(836,227057674961006),(840,1841997538375368710),(841,4169401056556357099561),(844,3481897),(845,3514653),(847,3547417),(856,1204362756497131427831292435307499367887478790),(866,34154847867463557793947673),(868,15384998935372285378580),(875,3514649),(878,767542773809922933037738360836),(880,1783483732595408962),(881,1837526928123854914),(882,1769972933713297474),(885,3481969),(891,118790096367874039236542500),(895,262470491963644309505084358662),(896,3547433),(897,3219755),(899,767542773662326462449925095428),(909,37782510914142569163333649),(913,3547445),(918,21104030014091276007129767261493207046),(920,3383611),(921,8892321552557503938656),(924,56498437082824244556226575833967566854),(938,136901345615968),(940,3449161),(941,3652860692343604428804),(944,170428262178838),(946,277330608654923735874344075280),(952,4612172457768638652436),(955,32154452271064085514196671098464081357266514739206),(956,106114550341728),(958,1603340847884705865),(966,99136086609449551411879961),(968,170427993727014),(969,11437445226701668032534),(970,139103053717600),(977,3416421),(978,3449189),(982,3383655),(1005,1396148323769245737),(1006,1121531561441165408),(1008,136903627571296),(1010,139101174472748),(1016,3383679),(1024,139100771197037),(1028,14020088513050138386517),(1037,1572928),(1039,1603335349118246917),(1041,1638472),(1045,1736788),(1051,16712130662),(1053,1966192),(1064,16711614566),(1067,1245208),(1101,1376296),(1114,382843355278942233),(1130,1474612),(1143,1490998),(1155,1523770),(1159,1481701871268823048),(1172,3383607),(1180,136902687924377),(1186,248),(1221,136901815623861),(1231,3416373),(1234,3449141),(1240,3416405),(1242,3481957),(1260,1720444884228038715),(1262,3514709),(1276,1333094629981364232),(1288,4612235519711716933712),(1292,954846687443263509),(1304,2029380556482165260308),(1305,136903627808952),(1307,136903694753973),(1314,37783433354953238614933524),(1318,136903493427353),(1320,136902688120985),(1330,170428262178854),(1331,34156213174254880596557897),(1359,9076667381809868628118),(1366,13490266265),(1374,37783433354953238615048212),(1387,139101174423733),(1389,169328750534692),(1406,170427993702407),(1434,1387138925356982292),(1465,10330559516384881221640),(1487,1878051627853062164),(1515,1387155418434150425),(1525,153933305774087),(1528,195720653922340),(1538,1720444884227678255),(1540,1720444884831969311),(1541,1720444883153936415),(1542,227057338966066),(1557,1139516820946346165),(1558,195720317837347),(1561,10330361344806667583505),(1577,1585320401322631191),(1582,4685981958108927680553),(1586,136903627710648),(1596,4612122914324446879769),(1605,508963386433052713),(1606,8117540287063797629128),(1609,136903694753975),(1628,139104060334268),(1639,136905707823257),(1641,1603340847884443689),(1653,519972560441779530495598480905807509831686),(1664,2576145827663652890332513010057222),(1667,382846104058011673),(1669,13134644792563941679145),(1688,56628540252201),(1712,13135613063733839429652),(1738,12483289211),(1739,9076667381809868628134),(1746,226505972547620),(1801,136903627645081),(1821,136901412847718),(1829,76170148613695380381835289)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2296096 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x2c00e86931055 0x28cc4a8401d8a46 0x3400488f105c2 0x1c000881b003a) (w 0x165430f401d928a 0x11ac3e685230356 0x2c46a801d085a 0x2b5c478401d8a46)) (q (w 0x20ac349802192b6 0x34291800b0012 0x7400380011036 0x340048020806f) (w 0x1c000881b003a 0x28cc4c588f68043 0x440d82ed0666 0x105a01dc007128a))) (q (q (w 0x1bc0398c0b180a 0x4cc6cb82ab120e 0x1e3430b81e90372 0xec4348901006a) (w 0x1f343f887010eb2 0x10b423587c90fa6 0xbb401b8a4d0042 0x206c2ca800d003a)) (q (w 0x6ac4a280070002 0x36291800b04aa 0x253c00c80b3005d 0x244ad8821124e) (w 0x215a00ec00d0016 0x6436280218c8e 0x1c000881b0a46 0xbe006800b128a)))) (q (q (q (w 0x25cc2d580670f55 0x2c291801d005e 0x2cd200bc017003b 0x267c041831f01ea) (w 0x15c37d8545120e 0x1b14109818508c6 0x3cc42b8017005e 0x2354645801d149a)) (q (w 0x9540d580090bb2 0x251400685230016 0x5e00380011036 0x215c079817f1055) (w 0x5c32b8755146e 0x9540d580090b2a 0x251400685230016 0x5e00380011036))) (q (q (w 0x277448382810d61 0x1f8438c87210286 0x185c0238857035a 0x253c478801905c2) (w 0x16544ad8821124e 0x148c00582550012 0x440d8945001a 0x8200cc017000e)) (q (w 0x2c00c802f1c96 0x440d8945001a 0xbc4804019800e 0x640798c9311e2) (w 0x206c4a2800d0012 0x6600b80070002 0x5c4ad8c2b11e1 0x206c00c88d505da))))) (q (q (q (q (w 0x251400480070002 0xab414b88f68013 0x195c17680170666 0x3400380011036) (w 0x764a2801911aa 0x6e400e82171201 0x16ac3d5870103d2 0x3cc4158009006a)) (q (w 0x195c3aa8a3710ae 0x5c00c88d505da 0x1c000881b001a 0x2c12a81ab128a) (w 0x18400740098a46 0x1c31885230016 0x17ac004400d8012 0x3a00bc00b0a46))) (q (q (w 0xbb43ee882b025a 0x20dc006801711aa 0x6ac00486310136 0x440d89450016) (w 0x3652004c523000e 0x25644ad8229021e 0x440d8523155a 0x253a005c009000e)) (q (w 0x2562006c9711272 0x34005807d10a2 0x1c000881b00f2 0x22ac528889c8017) (w 0x1c000881b0016 0x8a4317865e8017 0x1400480070fca 0x10b42dc8a670b0a)))) (q (q (q (w 0x440d8945098e 0x16415800b000e 0x144a28837199d 0x22ac70988a2800b) (w 0x1c000881b000a 0x16440698006800b 0x2e0028945098e 0x2c415802300c5)) (q (w 0x206c03c8945098e 0x1600380050002 0x3582005c66b0dfd 0x1c8c4d887a30e72) (w 0x3605687fd0fea 0x3e07884490795 0x7ec42b802916e5 0x241c4ec87fd0d3e))) (q (q (w 0x24446a82730072 0x13d40a787e5000e 0x7e200bc2f70012 0x13d4042806504e6) (w 0x1fd200cc2f70012 0x4ec48389d9173e 0x45c00c84db11aa 0x24446a80171432)) (q (w 0x242cb84f5027e 0x1c000881b05ee 0xbdc04340179056 0xadc009401992b6) (w 0x299c2c283bf0012 0x4e21680070b72 0x3e018816b001d 0x346058c050015)))))) (q (q (q (q (q (w 0x1b2005c007050e 0xd5414d862b0302 0x3c0058907028a 0x161c30a80131202) (w 0x10b4533897d0b26 0x9cc1728019073e 0x21042dc881b05ee 0x21a40568007128e)) (q (w 0x2e004809111aa 0x21a400580590835 0xbdc002801712e6 0x1c26380011036) (w 0x440d841f128a 0x2e44d8945000e 0x1e5c3fa8c090eed 0x1364318871b0d92))) (q (q (w 0x11ec680866c801b 0xe942258beb1812 0x1fc434f86eb0716 0x1fbc3f58a45157a) (w 0x75440480ad0fc6 0x3e2c880070c62 0xbdc4a78c6512d5 0x2c46a8013801e)) (q (w 0x24400280011036 0x251426380070012 0x18c42dc8a10802f 0x662168591000e) (w 0x18c42f086890f91 0x762168591000e 0xc40b5890f0279 0x5640678a308043)))) (q (q (q (w 0x1d341da80210d22 0x16f42db86e30dca 0x1cb426e84cd003a 0x764148007125e) (w 0x1e82010c5911421 0x1b8403b8557089e 0x2643ad80210b6e 0x133426e801d0152)) (q (w 0x5c21680190e5a 0x24bc41485910c62 0x2c46a800f10ba 0x24400280011036) (w 0x251426380070012 0x4c00c81f4802f 0x2354007801711ea 0x9cc4a28091098e))) (q (q (w 0x1c000881b0012 0x1644d800b000a 0x2514007c617086d 0x241c16b80108027) (w 0x24a400d80070012 0xc6c4a2401191aa 0x1f8c3f787230022 0x242918007055e)) (q (w 0x2440d84090026 0x4e01f89928023 0x93c301837d1289 0x4440d80130fca) (w 0x226c06d85bb0012 0xcbc0c2808a8023 0x1e5419340138012 0x11b42018c8c802f))))) (q (q (q (q (w 0xfd402784008033 0x1742c983a707ee 0x1f6c06681bb0006 0x243b08a650a9e) (w 0x6bc5f880070c7a 0x264c0b1897c8007 0x76004831d0abe 0x7448382d70005)) (q (w 0x24a439889b50036 0xa1438c871f0e46 0x4400388ef166a 0x5a001c857014a) (w 0x6200bc9910fca 0xc23181850632 0x9c00b800f01e6 0x52001c009128a))) (q (q (w 0x1c43c980550c2a 0x440d7800309ae 0x5c00788ef10ae 0xb0c0048945004e) (w 0x17ac001c009128a 0x7444c740158022 0x4bc134401785fe 0x2461982c101da)) (q (w 0x6bc15487210dae 0x27e40f5822b014a 0xd4154871f0d32 0x13fc12c8515014a) (w 0x440d78365002a 0x76c26380168033 0x24172829f0022 0x27e200bc0150032)))) (q (q (q (w 0x1fc434c87e9042a 0xaec38c871f134a 0x31c00b890715b6 0x13e40d780070006) (w 0x5412c8515006a 0x3e425a40038022 0xe0c1a182ab0886 0xc10f898f04f2)) (q (w 0x118c1728185002a 0x1022001c0090032 0xc30840178012 0x5430840038012) (w 0xe5c4bd40198012 0x34c405f856b0192 0x6412c80c70c22 0x6e00180110012))) (q (q (w 0x16cc02182750ac5 0x16141cc85ef08ea 0x1ccc2a38cd30ab2 0x6bc24d81db0a66) (w 0x9e421e81cf087a 0x26d438c87ad0936 0x6bc05282a90e3e 0x235400a801104b2)) (q (w 0x7600480030812 0x5400e800f131d 0x2400d840911aa 0x15ac69880c6801f) (w 0x235400c898f07c6 0x1ec17281850026 0x440048003001e 0x3e0cb805c8007))))))) (q (q (q (q (q (q (w 0x1c26080530005 0x4620788ee8007 0x142009c08d1159 0x6dc37b40158efa) (w 0x5413185050de2 0x2bf418381970212 0x1cc449483c90a9e 0x1c31e8719181a)) (q (w 0x2f5c38f89b5050e 0x251401580108033 0x161400c80118fca 0x20ec3f282270cca) (w 0x24308801301f6 0x6600380011036 0x153c135802b1289 0x243f281fd047a))) (q (q (w 0x88400380011036 0x64264811f0092 0x1de41c980130fca 0x1cc4053814f02f2) (w 0x2f5c390869b0e32 0x1c000881b0c22 0x152410340198012 0x6dc1d487030ab6)) (q (w 0x65c13185050de2 0x153c57e8015045e 0x199400885850792 0x1c6460687311252) (w 0x1c7c4da82870c7a 0x440d87e517ae 0x3ec41d8009000e 0x153c117800e8023)))) (q (q (q (w 0x1c31e80090792 0x13d444a400f850e 0x1f944a2802b07c6 0x164c2c3800e8037) (w 0x6dc1d483de801f 0x65c00780150a0a 0xf242a78afd045e 0x20ec00884c90036)) (q (w 0x26d400c801301f6 0x24a43988c0d13ba 0x2f5c38c87210e3e 0x215c0538611050e) (w 0x18f4000881b0012 0x2cc06a4011800e 0x44273801711aa 0x3c25283468023))) (q (q (w 0x184402d899312b6 0x2400380011036 0x153c0dd8528801f 0xf2457e80950fb6) (w 0x303439889290012 0x4e14380070c7a 0x47c1c980490449 0x206c004814f02f2)) (q (w 0x41a00ac0070002 0xb141838541037a 0x103c06e83930706 0x25644bd88ff091e) (w 0x440d8009107a 0x23ba00cc0070c7a 0x6200dc7e507c6 0x6c4c785930b0e))))) (q (q (q (q (w 0x13240588013002a 0x1f9407d86651972 0x341c0538585001e 0x18f460687ad0e62) (w 0x440d8611050e 0xc1a007c009000e 0xa1c0538beb020e 0x30b41d283a90a92)) (q (w 0x26d400785f10aae 0x303436b869b13ba 0x1c64390871f0e62 0x18440d783a1050e) (w 0x1c31e800910ae 0x172007c9070022 0x1cc43ed8a650376 0x1c31e80091252))) (q (q (w 0x112c0124013851a 0x17bc40f83c70b66 0x9e41d7843d0a8e 0x6bc004898f12f6) (w 0x440d84ff09f2 0x31c2178515000e 0x341c4da80130a2a 0x1c7c2c2858b0b3a)) (q (w 0x1dc427c82590e32 0x235405981770742 0x4400784e7002e 0x1c000881b120e) (w 0x251418d889a801f 0x1c000881b0012 0x9ac13680fe8023 0xa7c18e82ff0b5e)))) (q (q (q (w 0x135c41140138c22 0xadc00f8013002b 0x3c0088d0703b6 0x1c000881b0c22) (w 0x103a008c8570012 0x444a288ef05c2 0x206c004800f063a 0xe1a007c0070002)) (q (w 0x52008c27305ee 0x4444d8d07003e 0x3c0c282e5128a 0x1c000881b0c22) (w 0x23ba008c8570012 0x3c0088945043e 0x2400380011036 0x1fa43918192801f))) (q (q (w 0x18c42c886530fde 0x191c4a24011800e 0x1c000881b001e 0x14001c0031056) (w 0xe94522400588b2 0xc00386310b3a 0x25c008883a801f 0x241c08881130252)) (q (w 0xc26c86510342 0x24446a81af004e 0x5f417c80050012 0x116400089451036) (w 0xb41e94011800e 0x12542bc83b70b66 0x1f2c3d28d0b10be 0x20241e683990fd2)))))) (q (q (q (q (q (w 0x8c2c880b910b2 0x408a801104b2 0xc26c80070c62 0x24446a81af004e) (w 0x460028009128a 0x13a2009c1bf0f21 0x31c170829b0686 0x1d9429a814f0026)) (q (w 0x34337850b12f2 0xc7439387970fea 0x13e427f800f0b16 0x1c6c1dd89070d92) (w 0x31e417880ad1a0e 0x24446a81af0022 0x144a280271036 0xc004863109b2))) (q (q (w 0x1c1a002c0070002 0x215a006c7191252 0xca007c907021e 0x12cc7098823105a) (w 0x140058c5d10ae 0x440d800f0006 0x24446a800708b2 0x23da008c009128a)) (q (w 0x206c4a2884f1c26 0x4600880070002 0xe2c1c882d71b49 0x206c00783010022) (w 0x23540d780070002 0x2c00489450122 0x3e0018459000a 0x1d459a82610019)))) (q (q (q (w 0x2b40d78901050a 0x235445a83a90716 0x2c00489450122 0x360018459000a) (w 0x23540ed803d1c75 0x440d80090122 0x251400780e5000e 0xc22c80050016)) (q (w 0x440d8945043e 0x74a008c009000e 0x241a009c61703ae 0x206c434801300d6) (w 0x2c0d780070002 0x2cc0018459000a 0x251404888d50022 0x3c1ba800f0012))) (q (q (w 0x1c000881b0012 0x178c1268cea801f 0x1fd43e589071002 0x24c6298d0107de) (w 0xe2c368830317d6 0x2cc3648797099e 0x440b081af09b6 0x24446a88b5074a)) (q (w 0x3c002800b0012 0x1c22c89450006 0x1b740a9842a8027 0xb8454f4015980a) (w 0x544838013001a 0x3246298199106e 0x24c5f583ef0a5e 0x1b443cb87f50606))))) (q (q (w 0xe2c1d487270f5e 0x3c45a81610d92 0x206c00884db0166 0x23540d780070002) (w 0x2c00489450122 0x20ec0018459000a 0x7da000c945004e 0x251400384c1149a)) (q (w 0x15ba001c0011056 0x1c26089450096 0x882b0006 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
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
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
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
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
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
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h31 h43 h44 h50 h52 h58 h59 h64 h66 h73 h81 h82 h113 h116 h122 h128 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2296096 := ⟨⟨⟨⟨⟨⟨(R u1 Z17 1),Z3896,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1027,Z1931,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u71 Z362 71),Z3971,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1231,Z2220,Z3318⟩,⟨⟨Z598,Z4048,Z598,Z598⟩,Z1447,Z2377,Z3515⟩,⟨⟨Z798,Z4148,Z798,Z798⟩,(R Z1655 u128 128),(R u101 Z2736 101),Z3712⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3915,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1123 u82 82),(R u101 (R u71 Z1999 71) 101),(R u121 Z3040 121)⟩,⟨⟨Z450,Z3990,Z450,Z450⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2263,Z3351⟩,⟨⟨Z680,Z4075,Z680,Z680⟩,Z1530,Z2432,Z3569⟩,⟨(R u50 Z868 50),Z1727,(R u50 Z2772 50),Z3775⟩⟩,⟨⟨⟨Z187,Z3935,Z187,Z187⟩,(R u71 Z1174 71),Z2056,(R u57 Z3124 57)⟩,⟨⟨Z482,(R Z4009 u43 43),Z482,Z482⟩,(R (R (R Z1366 u28 28) u31 31) u59 59),(R u101 Z2316 101),Z3412⟩,⟨⟨(R u71 Z740 71),Z4096,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1546,(R Z2485 u128 128),Z3617⟩,⟨Z924,Z1822,Z2821,Z3822⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3953,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1201,(R (R Z2138 u44 44) u58 58),(R (R Z3207 u122 122) u128 128)⟩,⟨⟨(R Z541 u73 73),Z4029,(R Z541 u73 73),(R Z541 u73 73)⟩,Z1427,Z2345,Z3449⟩,⟨⟨Z771,(R Z4116 u43 43),Z771,Z771⟩,Z1600,Z2607,Z3661⟩,⟨Z976,(R u37 (R Z1888 u5 5) 37),(R (R Z2880 u52 52) u64 64),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3900,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1049 u5 5),(R u101 Z1935 101),(R u121 Z2940 121)⟩,⟨⟨(R u71 Z368 71),Z3976,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u57 Z1244 57),Z2251,Z3323⟩,⟨⟨Z609,Z4053,Z609,Z609⟩,(R Z1472 u30 30),Z2382,Z3524⟩,⟨⟨Z802,Z4158,Z802,Z802⟩,Z1659,Z2755,Z3746⟩⟩,⟨⟨⟨Z141,Z3921,Z141,Z141⟩,(R u7 Z1132 7),Z2025,(R (R Z3101 u122 122) u128 128)⟩,⟨⟨Z454,Z3995,Z454,Z454⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2268,Z3373⟩,⟨⟨Z702,Z4080,Z702,Z702⟩,Z1534,Z2444,Z3575⟩,⟨Z876,(R u50 Z1732 50),Z2794,Z3782⟩⟩,⟨⟨⟨Z247,Z3940,Z247,Z247⟩,Z1186,Z2064,(R u121 Z3138 121)⟩,⟨⟨Z493,(R Z4014 u60 60),Z493,Z493⟩,Z1388,Z2329,Z3424⟩,⟨⟨(R u71 Z748 71),Z4100,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1583,(R u57 (R u50 Z2493 50) 57),Z3632⟩,⟨Z935,(R (R Z1843 u44 44) u52 52),Z2834,Z3826⟩⟩,⟨⟨⟨(R u71 Z328 71),Z3958,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1206,(R (R Z2143 u44 44) u58 58),Z3225⟩,⟨⟨Z551,Z4034,Z551,Z551⟩,Z1431,Z2351,Z3463⟩,⟨⟨Z775,(R Z4126 u60 60),Z775,Z775⟩,(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R Z2619 u52 52) u59 59),Z3668⟩,⟨(R Z993 u52 52),(R u101 Z1898 101),(R (R Z2885 u52 52) u64 64),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3904,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1077,(R u101 Z1939 101),(R u121 Z3026 121)⟩,⟨⟨(R u1 Z392 1),Z3980,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u57 Z1251 57),Z2255,Z3328⟩,⟨⟨Z628,(R Z4062 u60 60),Z628,Z628⟩,Z1495,(R Z2404 u43 43),Z3534⟩,⟨⟨Z807,Z4163,Z807,Z807⟩,(R u37 (R u1 Z1678 1) 37),(R u50 Z2764 50),Z3756⟩⟩,⟨⟨⟨Z159,Z3925,Z159,Z159⟩,(R u7 Z1145 7),Z2031,(R u57 Z3106 57)⟩,⟨⟨Z458,Z4000,Z458,Z458⟩,(R (R Z1338 u82 82) u122 122),(R u37 Z2281 37),Z3385⟩,⟨⟨(R u7 Z714 7),Z4086,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1538,(R Z2459 u64 64),Z3589⟩,⟨(R u50 Z880 50),Z1765,(R Z2802 u114 114),Z3787⟩⟩,⟨⟨⟨Z267,Z3944,Z267,Z267⟩,Z1193,(R u121 Z2093 121),Z3158⟩,⟨⟨Z505,Z4018,Z505,Z505⟩,Z1392,Z2335,Z3433⟩,⟨⟨Z759,(R Z4106 u43 43),Z759,Z759⟩,Z1588,(R u50 Z2548 50),Z3647⟩,⟨Z952,Z1857,Z2843,Z3830⟩⟩,⟨⟨⟨(R u7 Z335 7),Z3962,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1217,(R Z2167 u122 122),(R (R (R Z3236 u31 31) u59 59) u64 64)⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4038,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,Z1435,Z2365,Z3500⟩,⟨⟨Z782,(R Z4137 u60 60),Z782,Z782⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z2645 u116 116),Z3689⟩,⟨Z1002,(R u37 Z1906 37),(R (R Z2910 u116 116) u128 128),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3909,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1092,(R u37 (R u7 Z1973 7) 37),(R u121 Z3036 121)⟩,⟨⟨Z443,Z3985,Z443,Z443⟩,(R u121 Z1268 121),Z2259,Z3335⟩,⟨⟨Z654,Z4067,Z654,Z654⟩,Z1499,Z2415,Z3563⟩,⟨(R u1 Z830 1),Z1712,Z2768,Z3760⟩⟩,⟨⟨⟨Z164,Z3931,Z164,Z164⟩,(R u71 Z1165 71),Z2048,(R u57 Z3116 57)⟩,⟨⟨Z462,Z4004,Z462,Z462⟩,Z1355,(R u101 Z2304 101),Z3394⟩,⟨⟨(R Z728 u31 31),Z4090,(R Z728 u31 31),(R Z728 u31 31)⟩,Z1542,Z2465,Z3613⟩,⟨Z917,Z1813,Z2811,Z3806⟩⟩,⟨⟨⟨(R u7 Z303 7),Z3948,(R u7 Z303 7),(R u7 Z303 7)⟩,Z1197,Z2117,(R (R Z3183 u30 30) u58 58)⟩,⟨⟨Z526,Z4023,Z526,Z526⟩,Z1423,Z2341,Z3439⟩,⟨⟨Z765,(R Z4111 u60 60),Z765,Z765⟩,Z1594,(R (R (R u50 Z2565 50) u52 52) u58 58),Z3654⟩,⟨(R Z969 u81 81),(R Z1868 u116 116),Z2859,Z3841⟩⟩,⟨⟨⟨(R u7 Z341 7),Z3966,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1223,Z2201,(R Z3260 u128 128)⟩,⟨⟨Z583,Z4043,Z583,Z583⟩,Z1439,Z2371,Z3508⟩,⟨⟨Z794,(R Z4143 u43 43),Z794,Z794⟩,Z1644,(R u37 Z2712 37),Z3701⟩,⟨(R Z1021 u116 116),(R u37 Z1911 37),(R u57 Z2925 57),Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3897,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1028,(R u101 Z1932 101),(R u121 Z2935 121)⟩,⟨⟨(R u71 Z364 71),(R Z3972 u43 43),(R u71 Z364 71),(R u71 Z364 71)⟩,Z1235,Z2221,Z3319⟩,⟨⟨Z599,Z4050,Z599,Z599⟩,(R (R Z1468 u30 30) u31 31),Z2378,Z3519⟩,⟨⟨Z799,Z4149,Z799,Z799⟩,(R Z1656 u128 128),(R u101 Z2742 101),Z3713⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3916,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1124 u82 82),(R u101 (R u71 Z2000 71) 101),(R u121 Z3041 121)⟩,⟨⟨Z451,(R Z3991 u43 43),Z451,Z451⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2265,Z3352⟩,⟨⟨Z690,(R Z4076 u60 60),Z690,Z690⟩,Z1531,Z2434,Z3570⟩,⟨(R u50 Z871 50),(R u50 Z1728 50),Z2781,Z3776⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3936,(R Z188 u66 66),(R Z188 u66 66)⟩,(R u71 Z1175 71),Z2057,(R u121 Z3132 121)⟩,⟨⟨Z485,Z4010,Z485,Z485⟩,Z1372,(R u101 Z2317 101),Z3413⟩,⟨⟨(R u71 Z742 71),(R Z4097 u60 60),(R u71 Z742 71),(R u71 Z742 71)⟩,Z1580,(R Z2486 u128 128),Z3618⟩,⟨Z926,Z1831,Z2824,Z3823⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3955,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1202,(R (R Z2140 u44 44) u58 58),(R Z3209 u122 122)⟩,⟨⟨(R Z545 u73 73),Z4030,(R Z545 u73 73),(R Z545 u73 73)⟩,Z1428,Z2346,Z3452⟩,⟨⟨Z772,Z4118,Z772,Z772⟩,Z1605,(R (R Z2615 u52 52) u59 59),Z3663⟩,⟨Z982,(R u101 Z1890 101),(R (R Z2881 u52 52) u64 64),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3901,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1051,(R u101 Z1936 101),(R u121 Z2941 121)⟩,⟨⟨(R u71 Z369 71),(R Z3977 u60 60),(R u71 Z369 71),(R u71 Z369 71)⟩,(R u57 Z1245 57),Z2252,Z3324⟩,⟨⟨Z612,Z4054,Z612,Z612⟩,(R Z1473 u31 31),Z2385,Z3528⟩,⟨⟨Z803,(R Z4159 u60 60),Z803,Z803⟩,(R u37 (R u1 Z1666 1) 37),(R u50 Z2758 50),Z3752⟩⟩,⟨⟨⟨Z155,Z3922,Z155,Z155⟩,(R u7 Z1135 7),Z2026,(R (R Z3102 u116 116) u122 122)⟩,⟨⟨Z455,(R Z3996 u60 60),Z455,Z455⟩,Z1320,Z2269,Z3375⟩,⟨⟨Z704,Z4083,Z704,Z704⟩,Z1535,(R (R Z2456 u44 44) u64 64),Z3577⟩,⟨(R u50 Z877 50),Z1734,Z2795,Z3783⟩⟩,⟨⟨⟨Z261,Z3941,Z261,Z261⟩,Z1187,(R u57 Z2070 57),(R u121 Z3142 121)⟩,⟨⟨Z494,Z4015,Z494,Z494⟩,Z1389,Z2330,Z3427⟩,⟨⟨(R u71 Z749 71),Z4102,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1584,(R u57 (R u50 Z2497 50) 57),Z3635⟩,⟨Z940,(R (R Z1844 u44 44) u52 52),Z2837,Z3827⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3959,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1210,Z2156,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4035,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,Z1432,Z2356,Z3467⟩,⟨⟨Z776,(R Z4132 u43 43),Z776,Z776⟩,(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R Z2641 u113 113) u116 116),Z3670⟩,⟨(R (R Z994 u28 28) u52 52),(R u101 Z1899 101),Z2888,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3905,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1079,(R u101 Z1941 101),(R u121 Z3027 121)⟩,⟨⟨(R u1 Z398 1),Z3981,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u57 Z1253 57),Z2256,Z3331⟩,⟨⟨(R (R Z647 u69 69) u73 73),Z4063,(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,Z1496,(R Z2408 u43 43),Z3545⟩,⟨⟨Z810,(R Z4165 u60 60),Z810,Z810⟩,(R u101 (R u65 Z1692 65) 101),(R u50 Z2765 50),Z3757⟩⟩,⟨⟨⟨Z160,Z3926,Z160,Z160⟩,(R u7 Z1148 7),Z2033,(R u57 Z3110 57)⟩,⟨⟨Z459,Z4001,Z459,Z459⟩,(R (R Z1339 u82 82) u122 122),(R u37 Z2291 37),Z3386⟩,⟨⟨(R u7 Z716 7),(R Z4087 u43 43),(R u7 Z716 7),(R u7 Z716 7)⟩,Z1539,(R (R Z2460 u44 44) u64 64),Z3591⟩,⟨(R u50 Z882 50),(R Z1787 u43 43),Z2806,Z3789⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3945,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1194,(R u121 Z2096 121),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R Z515 u43 43),Z4020,(R Z515 u43 43),(R Z515 u43 43)⟩,Z1393,Z2336,Z3434⟩,⟨⟨Z761,Z4107,Z761,Z761⟩,Z1589,(R u50 Z2560 50),Z3651⟩,⟨Z961,(R Z1865 u116 116),Z2850,Z3832⟩⟩,⟨⟨⟨(R u7 Z338 7),Z3963,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1219,(R Z2168 u122 122),(R (R Z3237 u31 31) u59 59)⟩,⟨⟨Z575,Z4039,Z575,Z575⟩,Z1436,Z2367,Z3501⟩,⟨⟨Z787,Z4138,Z787,Z787⟩,Z1633,(R Z2646 u113 113),Z3690⟩,⟨(R Z1017 u82 82),(R u37 Z1907 37),(R (R Z2911 u116 116) u128 128),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3910,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1098 u30 30),(R u37 (R u7 Z1974 7) 37),(R u121 Z3037 121)⟩,⟨⟨Z444,Z3986,Z444,Z444⟩,(R u121 Z1274 121),Z2260,Z3337⟩,⟨⟨Z656,Z4068,Z656,Z656⟩,Z1527,Z2418,Z3564⟩,⟨Z833,Z1723,Z2769,Z3762⟩⟩,⟨⟨⟨Z184,Z3932,Z184,Z184⟩,(R u71 Z1167 71),Z2052,(R u57 Z3117 57)⟩,⟨⟨Z465,Z4005,Z465,Z465⟩,(R (R (R Z1363 u28 28) u31 31) u59 59),(R u101 Z2307 101),Z3395⟩,⟨⟨(R u71 Z733 71),Z4093,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1543,Z2468,Z3614⟩,⟨Z919,Z1814,Z2813,Z3818⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3949,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1198,Z2124,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨Z529,Z4025,Z529,Z529⟩,Z1424,Z2342,Z3443⟩,⟨⟨Z768,Z4112,Z768,Z768⟩,Z1595,(R (R u50 Z2566 50) u58 58),Z3656⟩,⟨Z970,(R Z1869 u116 116),Z2863,Z3854⟩⟩,⟨⟨⟨(R u7 Z342 7),Z3967,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1224,Z2217,(R Z3261 u128 128)⟩,⟨⟨Z593,Z4045,Z593,Z593⟩,Z1440,Z2372,Z3509⟩,⟨⟨Z795,(R (R Z4144 u43 43) u60 60),Z795,Z795⟩,Z1649,(R u37 Z2716 37),Z3707⟩,⟨(R (R Z1022 u82 82) u116 116),(R u37 Z1912 37),(R u57 Z2926 57),Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81),Z3898,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81)⟩,Z1032,(R u101 Z1933 101),(R u121 Z2937 121)⟩,⟨⟨(R u71 Z365 71),Z3973,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u57 Z1239 57),Z2222,Z3321⟩,⟨⟨Z602,Z4051,Z602,Z602⟩,(R (R Z1469 u30 30) u31 31),Z2379,Z3521⟩,⟨⟨Z800,(R Z4150 u60 60),Z800,Z800⟩,(R Z1657 u128 128),Z2753,Z3715⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3919,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1128 u82 82),Z2011,(R (R (R Z3099 u116 116) u122 122) u128 128)⟩,⟨⟨Z452,Z3992,Z452,Z452⟩,(R (R Z1312 u28 28) u58 58),Z2266,Z3353⟩,⟨⟨Z691,Z4077,Z691,Z691⟩,Z1532,Z2435,Z3572⟩,⟨(R u50 Z873 50),(R u50 Z1729 50),Z2788,Z3778⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3938,(R Z189 u66 66),(R Z189 u66 66)⟩,Z1182,Z2059,(R u121 Z3136 121)⟩,⟨⟨(R (R Z487 u66 66) u73 73),Z4012,(R (R Z487 u66 66) u73 73),(R (R Z487 u66 66) u73 73)⟩,Z1373,(R u101 Z2320 101),Z3415⟩,⟨⟨(R u71 Z745 71),(R Z4098 u60 60),(R u71 Z745 71),(R u71 Z745 71)⟩,Z1581,(R Z2487 u128 128),Z3619⟩,⟨Z928,(R (R Z1839 u44 44) u52 52),Z2829,Z3824⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3956,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1203,(R (R Z2141 u44 44) u58 58),(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z546,(R Z4031 u60 60),Z546,Z546⟩,Z1429,Z2347,Z3456⟩,⟨⟨Z773,Z4122,Z773,Z773⟩,Z1606,(R (R Z2616 u52 52) u59 59),Z3665⟩,⟨(R Z991 u28 28),(R u101 Z1891 101),(R Z2882 u52 52),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3902,(R u1 Z40 1),(R u1 Z40 1)⟩,(R (R Z1072 u69 69) u81 81),(R u101 Z1937 101),(R u121 Z2944 121)⟩,⟨⟨Z386,Z3978,Z386,Z386⟩,(R u57 Z1248 57),Z2253,Z3325⟩,⟨⟨(R Z621 u5 5),Z4055,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1476,Z2386,Z3530⟩,⟨⟨Z804,Z4160,Z804,Z804⟩,(R u37 (R u1 Z1672 1) 37),(R u50 Z2760 50),Z3753⟩⟩,⟨⟨⟨Z156,(R Z3923 u43 43),Z156,Z156⟩,(R u7 Z1139 7),Z2028,(R (R (R Z3104 u116 116) u122 122) u128 128)⟩,⟨⟨Z456,Z3997,Z456,Z456⟩,(R (R Z1336 u82 82) u122 122),Z2271,Z3382⟩,⟨⟨(R u7 Z707 7),Z4084,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1536,(R Z2457 u44 44),Z3578⟩,⟨Z878,(R (R Z1761 u66 66) u114 114),Z2799,Z3784⟩⟩,⟨⟨⟨Z264,Z3942,Z264,Z264⟩,Z1189,(R u57 Z2074 57),(R u121 Z3144 121)⟩,⟨⟨Z496,Z4016,Z496,Z496⟩,Z1390,Z2332,Z3430⟩,⟨⟨(R u71 Z751 71),Z4103,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1585,(R u57 Z2499 57),Z3644⟩,⟨Z943,Z1848,Z2839,Z3828⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z3960,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1212,(R Z2164 u122 122),(R (R (R Z3233 u31 31) u59 59) u64 64)⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4036,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,Z1433,Z2358,Z3469⟩,⟨⟨Z777,Z4135,Z777,Z777⟩,(R (R (R Z1630 u30 30) u31 31) u64 64),(R (R Z2642 u113 113) u116 116),Z3675⟩,⟨(R (R Z995 u28 28) u52 52),(R u101 Z1901 101),(R (R Z2907 u116 116) u128 128),Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3906,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1088,(R u37 (R u7 Z1962 7) 37),(R u121 Z3028 121)⟩,⟨⟨Z410,Z3982,Z410,Z410⟩,(R u57 Z1254 57),Z2257,Z3333⟩,⟨⟨(R (R Z651 u69 69) u73 73),Z4065,(R (R Z651 u69 69) u73 73),(R (R Z651 u69 69) u73 73)⟩,Z1497,Z2411,Z3546⟩,⟨⟨(R u1 Z817 1),Z4167,(R u1 Z817 1),(R u1 Z817 1)⟩,(R u101 (R u65 Z1698 65) 101),(R u50 Z2766 50),Z3758⟩⟩,⟨⟨⟨Z161,Z3929,Z161,Z161⟩,(R u71 Z1161 71),Z2034,(R u57 Z3111 57)⟩,⟨⟨Z460,Z4002,Z460,Z460⟩,(R (R Z1340 u82 82) u122 122),(R u37 Z2296 37),Z3388⟩,⟨⟨(R u7 Z720 7),(R Z4088 u43 43),(R u7 Z720 7),(R u7 Z720 7)⟩,Z1540,(R (R Z2461 u44 44) u64 64),Z3593⟩,⟨(R u50 Z883 50),(R Z1791 u43 43),Z2807,Z3792⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3946,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1195,(R u121 Z2102 121),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨(R Z519 u43 43),Z4021,(R Z519 u43 43),(R Z519 u43 43)⟩,Z1421,Z2339,Z3436⟩,⟨⟨Z762,Z4109,Z762,Z762⟩,Z1590,(R (R (R u50 Z2562 50) u52 52) u58 58),Z3652⟩,⟨(R Z964 u81 81),Z1866,Z2855,Z3833⟩⟩,⟨⟨⟨(R u7 Z339 7),Z3964,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1221,(R Z2169 u122 122),(R Z3258 u128 128)⟩,⟨⟨Z577,Z4041,Z577,Z577⟩,Z1437,Z2368,Z3503⟩,⟨⟨Z790,(R Z4140 u43 43),Z790,Z790⟩,Z1634,(R u37 Z2703 37),Z3691⟩,⟨(R (R Z1018 u82 82) u116 116),(R u37 Z1908 37),(R u57 Z2923 57),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3913,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1102 u30 30),(R u101 (R u71 Z1988 71) 101),(R u121 Z3038 121)⟩,⟨⟨Z446,Z3987,Z446,Z446⟩,(R (R Z1282 u73 73) u81 81),Z2261,Z3338⟩,⟨⟨(R Z675 u30 30),(R Z4071 u43 43),(R Z675 u30 30),(R Z675 u30 30)⟩,Z1528,Z2427,Z3566⟩,⟨Z865,(R u50 Z1724 50),(R u50 Z2770 50),Z3763⟩⟩,⟨⟨⟨Z185,(R Z3933 u60 60),Z185,Z185⟩,(R u71 Z1169 71),Z2054,(R u57 Z3118 57)⟩,⟨⟨Z478,Z4006,Z478,Z478⟩,(R (R (R Z1364 u28 28) u31 31) u59 59),(R u101 Z2310 101),Z3401⟩,⟨⟨(R u71 Z736 71),Z4094,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1544,Z2474,Z3615⟩,⟨Z921,Z1817,Z2815,Z3820⟩⟩,⟨⟨⟨(R u7 Z312 7),Z3951,(R u7 Z312 7),(R u7 Z312 7)⟩,Z1199,Z2126,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z538,(R Z4026 u43 43),Z538,Z538⟩,Z1425,Z2343,Z3445⟩,⟨⟨Z769,Z4114,Z769,Z769⟩,Z1597,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3658⟩,⟨Z971,(R Z1870 u116 116),Z2869,Z3861⟩⟩,⟨⟨⟨(R u7 Z344 7),Z3968,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1225,Z2218,(R Z3262 u128 128)⟩,⟨⟨Z594,Z4046,Z594,Z594⟩,Z1441,Z2374,Z3510⟩,⟨⟨Z796,(R Z4145 u43 43),Z796,Z796⟩,Z1653,Z2722,Z3708⟩,⟨Z1023,(R u37 Z1913 37),(R u57 Z2927 57),Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z3899,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z1046 u5 5),(R u101 Z1934 101),(R u121 Z2938 121)⟩,⟨⟨(R u71 Z367 71),Z3975,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u57 Z1242 57),Z2250,Z3322⟩,⟨⟨Z605,Z4052,Z605,Z605⟩,(R (R Z1470 u30 30) u31 31),Z2381,Z3522⟩,⟨⟨Z801,Z4151,Z801,Z801⟩,(R Z1658 u128 128),(R u50 Z2754 50),Z3733⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3920,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1129,Z2022,(R (R (R Z3100 u116 116) u122 122) u128 128)⟩,⟨⟨Z453,Z3994,Z453,Z453⟩,(R (R Z1313 u30 30) u58 58),Z2267,Z3372⟩,⟨⟨Z701,Z4079,Z701,Z701⟩,Z1533,Z2439,Z3574⟩,⟨Z875,(R u50 Z1731 50),Z2793,Z3780⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3939,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1184,Z2060,(R u121 Z3137 121)⟩,⟨⟨(R (R Z488 u66 66) u73 73),Z4013,(R (R Z488 u66 66) u73 73),(R (R Z488 u66 66) u73 73)⟩,Z1384,Z2325,Z3417⟩,⟨⟨(R u71 Z746 71),Z4099,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1582,(R u57 (R u50 Z2490 50) 57),Z3620⟩,⟨Z932,(R (R Z1842 u44 44) u52 52),Z2832,Z3825⟩⟩,⟨⟨⟨(R u71 Z327 71),(R Z3957 u60 60),(R u71 Z327 71),(R u71 Z327 71)⟩,Z1205,(R Z2142 u58 58),Z3211⟩,⟨⟨Z548,Z4032,Z548,Z548⟩,Z1430,Z2348,Z3458⟩,⟨⟨Z774,Z4124,Z774,Z774⟩,(R (R (R Z1627 u28 28) u30 30) u31 31),(R (R Z2618 u52 52) u59 59),Z3666⟩,⟨(R (R Z992 u28 28) u52 52),(R u101 Z1892 101),(R (R Z2884 u52 52) u64 64),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3903,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1076,(R u101 Z1938 101),(R (R u121 (R Z2945 u113 113) 121) u122 122)⟩,⟨⟨(R u1 Z389 1),Z3979,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u57 Z1250 57),Z2254,Z3327⟩,⟨⟨(R Z625 u5 5),(R Z4057 u43 43),(R Z625 u5 5),(R Z625 u5 5)⟩,Z1494,Z2392,Z3531⟩,⟨⟨Z806,(R Z4162 u60 60),Z806,Z806⟩,(R u37 (R u1 Z1677 1) 37),Z2762,Z3754⟩⟩,⟨⟨⟨Z158,(R Z3924 u43 43),Z158,Z158⟩,(R u7 Z1141 7),Z2029,Z3105⟩,⟨⟨Z457,Z3999,Z457,Z457⟩,(R Z1337 u122 122),(R u37 Z2278 37),Z3384⟩,⟨⟨(R u7 Z710 7),Z4085,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1537,(R (R Z2458 u44 44) u64 64),Z3579⟩,⟨(R u50 Z879 50),(R (R Z1763 u66 66) u114 114),(R Z2800 u114 114),Z3786⟩⟩,⟨⟨⟨Z265,Z3943,Z265,Z265⟩,Z1191,(R Z2086 u43 43),(R u121 Z3150 121)⟩,⟨⟨Z499,Z4017,Z499,Z499⟩,Z1391,Z2333,Z3432⟩,⟨⟨Z758,Z4105,Z758,Z758⟩,Z1586,(R u57 Z2503 57),Z3645⟩,⟨Z948,Z1849,Z2841,Z3829⟩⟩,⟨⟨⟨Z334,Z3961,Z334,Z334⟩,Z1213,(R Z2166 u122 122),(R (R (R Z3234 u31 31) u59 59) u64 64)⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4037,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,Z1434,Z2361,Z3477⟩,⟨⟨Z778,Z4136,Z778,Z778⟩,(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R Z2644 u113 113) u116 116),Z3679⟩,⟨(R (R Z996 u28 28) u52 52),(R u101 (R Z1904 u69 69) 101),(R Z2909 u128 128),Z3879⟩⟩⟩,⟨⟨⟨⟨Z61,Z3908,Z61,Z61⟩,Z1089,(R u37 (R u7 Z1971 7) 37),(R u121 Z3029 121)⟩,⟨⟨Z440,Z3984,Z440,Z440⟩,(R u121 Z1265 121),Z2258,Z3334⟩,⟨⟨Z652,Z4066,Z652,Z652⟩,Z1498,Z2414,Z3550⟩,⟨(R u1 Z823 1),(R u101 (R u65 Z1703 65) 101),Z2767,Z3759⟩⟩,⟨⟨⟨Z163,Z3930,Z163,Z163⟩,(R u71 Z1163 71),Z2035,(R u57 Z3112 57)⟩,⟨⟨Z461,Z4003,Z461,Z461⟩,Z1341,Z2299,Z3390⟩,⟨⟨(R u7 Z723 7),Z4089,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1541,Z2462,Z3596⟩,⟨(R u50 Z884 50),Z1799,Z2808,Z3801⟩⟩,⟨⟨⟨Z287,Z3947,Z287,Z287⟩,Z1196,(R Z2112 u73 73),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨Z525,Z4022,Z525,Z525⟩,Z1422,Z2340,Z3437⟩,⟨⟨Z764,Z4110,Z764,Z764⟩,Z1592,(R (R (R u50 Z2563 50) u52 52) u58 58),Z3653⟩,⟨(R Z966 u81 81),(R Z1867 u116 116),Z2856,Z3835⟩⟩,⟨⟨⟨(R u7 Z340 7),Z3965,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1222,Z2197,(R Z3259 u128 128)⟩,⟨⟨Z580,(R Z4042 u43 43),Z580,Z580⟩,Z1438,Z2369,Z3506⟩,⟨⟨Z791,(R Z4142 u43 43),Z791,Z791⟩,Z1635,(R u37 Z2710 37),Z3696⟩,⟨(R (R Z1020 u82 82) u116 116),(R u37 Z1910 37),(R u57 Z2924 57),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3914,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1105,(R u101 (R u71 Z1997 71) 101),(R u121 Z3039 121)⟩,⟨⟨Z447,Z3988,Z447,Z447⟩,Z1288,Z2262,Z3339⟩,⟨⟨(R Z678 u30 30),Z4072,(R Z678 u30 30),(R Z678 u30 30)⟩,Z1529,Z2430,Z3568⟩,⟨Z866,(R u50 Z1726 50),(R u50 Z2771 50),Z3764⟩⟩,⟨⟨⟨Z186,(R Z3934 u60 60),Z186,Z186⟩,(R u71 Z1171 71),Z2055,(R u57 Z3123 57)⟩,⟨⟨Z479,Z4008,Z479,Z479⟩,(R (R Z1365 u28 28) u59 59),(R u101 Z2313 101),Z3408⟩,⟨⟨(R u71 Z739 71),Z4095,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1545,(R Z2484 u128 128),Z3616⟩,⟨Z922,Z1818,Z2817,Z3821⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R Z3952 u43 43),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1200,Z2135,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨(R Z540 u73 73),Z4027,(R Z540 u73 73),(R Z540 u73 73)⟩,Z1426,Z2344,Z3446⟩,⟨⟨Z770,Z4115,Z770,Z770⟩,Z1598,Z2594,Z3660⟩,⟨Z973,(R u37 Z1883 37),Z2875,Z3866⟩⟩,⟨⟨⟨Z360,Z3969,Z360,Z360⟩,Z1228,Z2219,Z3317⟩,⟨⟨Z597,(R Z4047 u60 60),Z597,Z597⟩,Z1444,Z2376,Z3512⟩,⟨⟨Z797,(R Z4146 u43 43),Z797,Z797⟩,(R Z1654 u128 128),(R u101 Z2729 101),Z3710⟩,⟨Z1025,(R u37 Z1914 37),(R u57 Z2928 57),Z3895⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
