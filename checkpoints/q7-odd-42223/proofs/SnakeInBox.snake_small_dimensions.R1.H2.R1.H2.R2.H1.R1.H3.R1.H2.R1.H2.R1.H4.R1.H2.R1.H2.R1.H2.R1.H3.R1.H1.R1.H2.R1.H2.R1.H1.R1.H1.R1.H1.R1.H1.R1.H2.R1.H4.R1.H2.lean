import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2295020 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 117658213859356) (lf 57349) (lf 57349)) (lf 2751782947) (lf 62127843385361) (lf 132507192090799)) (node (node (lf 1187975) (lf 15435874371) (lf 1187975) (lf 1187975)) (lf 12819243183) (lf 1117015867454570648) (lf 17114816699)) (node (node (lf 711652314142883974) (lf 17046683748) (lf 711652314142883974) (lf 711652314142883974)) (lf 4501284810151336230954) (lf 69825498701855) (lf 3277089)) (node (lf 4228128799) (lf 13691822274) (lf 1108016365720617126) (lf 3187075))) (node (node (node (lf 1409392645) (lf 123156577386536) (lf 1409392645) (lf 1409392645)) (lf 468396903785332744) (lf 6107586579) (lf 132507191877809)) (node (node (lf 5436219409) (lf 15435874376) (lf 5436219409) (lf 5436219409)) (lf 132503030849709) (lf 16846119067) (lf 69827176546366)) (node (lf 7969822190145161560200) (lf 1423205656064114732) (lf 9371954918371161129118) (lf 3244349)) (node (lf 14966579351) (lf 468418346611146760) (lf 57731139051561) (lf 1105992))) (node (node (node (lf 1122313) (lf 11543543852) (lf 1122313) (lf 1122313)) (lf 102815948431523) (lf 414377900465750036) (lf 2056403)) (node (node (lf 10134659219) (lf 16107823216) (lf 10134659219) (lf 10134659219)) (lf 417811) (lf 51132995575837) (lf 3227907)) (node (lf 102815008776339) (lf 140200551866543) (lf 123709890961569) (lf 3244363)) (node (lf 123705863954585) (lf 1925315) (lf 8389533803) (lf 16644104312))) (node (node (node (lf 9887797112474236461060) (lf 131953878499386) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 97318390292621) (lf 9076798002144061571222) (lf 2056315)) (node (node (lf 10537312403) (lf 14362116182) (lf 10537312403) (lf 10537312403)) (lf 4161159206) (lf 123709890863261) (lf 3293455)) (node (lf 3394471143134332141580) (lf 811075) (lf 6778806309) (lf 3277151)) (node (lf 3422904355) (lf 14832738445) (lf 13429788193594112835628) (lf 123155503644696)))) (node (node (node (node (lf 286727) (lf 131951865233436) (lf 286727) (lf 286727)) (lf 6912548903) (lf 101553901350691461298487312) (lf 140203773485287)) (node (node (lf 1433735) (lf 16643981379) (lf 1433735) (lf 1433735)) (lf 16040452267) (lf 6241869907) (lf 8389615709)) (node (node (lf 18143619768329) (lf 139653412798566) (lf 18143619768329) (lf 18143619768329)) (lf 4501284809600976371738) (lf 69825364418591) (lf 3309861)) (node (lf 6375596059) (lf 98531217785703672605851654) (lf 57731273498665) (lf 10469212167))) (node (node (node (lf 4630683653) (lf 136350717116456) (lf 4630683653) (lf 4630683653)) (lf 101166882300070) (lf 14295916691) (lf 132507124760752)) (node (node (lf 10805715081) (lf 17046683720) (lf 10805715081) (lf 10805715081)) (lf 11879686313) (lf 68725987057755) (lf 140204578824415)) (node (lf 50031738724379) (lf 4228341791) (lf 53332555735073) (lf 3211583)) (node (lf 18144022470681) (lf 745551) (lf 66527500509225) (lf 14228185172))) (node (node (node (lf 40134925950981) (lf 138550008840236) (lf 40134925950981) (lf 40134925950981)) (lf 1053937981860438178) (lf 990910679573217428) (lf 17114800375)) (node (node (lf 1220629) (lf 16913129596) (lf 1220629) (lf 1220629)) (lf 1466531) (lf 105181121531399715726917660) (lf 3293443)) (node (lf 981886983952621714) (lf 12819308705) (lf 1013431976714764448) (lf 3178833)) (node (lf 123705863938193) (lf 5436448837) (lf 8389484589) (lf 17046757502))) (node (node (node (lf 112160656195725) (lf 589891) (lf 112160656195725) (lf 112160656195725)) (lf 11611226252) (lf 123709622509781) (lf 8389615675)) (node (node (lf 14295441557) (lf 138552827412566) (lf 14295441557) (lf 14295441557)) (lf 34088216215574) (lf 139103053717661) (lf 3277077)) (node (lf 121506840682651) (lf 1613893) (lf 1892455) (lf 3309923)) (node (lf 97867944738979) (lf 778319) (lf 69826572574827) (lf 136349643374616)))) (node (node (node (node (lf 1335431) (lf 94569274638376) (lf 1335431) (lf 1335431)) (lf 127004935774371) (lf 1008921229322190992) (lf 9372026984762365821102)) (node (node (lf 927837191354318982) (lf 17046683715) (lf 927837191354318982) (lf 927837191354318982)) (lf 1450033) (lf 6376087579) (lf 2072826)) (node (node (lf 17593863946248) (lf 138555109113976) (lf 17593863946248) (lf 17593863946248)) (lf 1126004372998078618) (lf 140202833862875) (lf 3244331)) (node (lf 3468267126628559306774) (lf 44535120453701) (lf 66527500755017) (lf 11543085063))) (node (node (node (lf 73735) (lf 11543273516) (lf 73735) (lf 73735)) (lf 32438613270563) (lf 1744981) (lf 1007667)) (node (node (lf 14027202705) (lf 14362992726) (lf 14027202705) (lf 14027202705)) (lf 11879653521) (lf 68725718605853) (lf 1148555360443547838)) (node (lf 10404368998033204142098) (lf 8523341871) (lf 53332622835744) (lf 3195205)) (node (lf 53328528777241) (lf 12175328519692063703106) (lf 876587) (lf 15033491552))) (node (node (node (lf 40134926082057) (lf 12482838586) (lf 40134926082057) (lf 40134926082057)) (lf 3288703019) (lf 1761367) (lf 17114783959)) (node (node (lf 15944596496389) (lf 123159530176596) (lf 15944596496389) (lf 15944596496389)) (lf 1507506) (lf 123709890977949) (lf 3211529)) (node (lf 51129237069845) (lf 12752191648) (lf 6913040483) (lf 3277139)) (node (lf 15100813465) (lf 630853) (lf 8389533773) (lf 102264782405656))) (node (node (node (lf 385041) (lf 14227767363) (lf 385041) (lf 385041)) (lf 4228259887) (lf 123709622509721) (lf 8255266875)) (node (node (lf 1677910035) (lf 131956428636256) (lf 1677910035) (lf 1677910035)) (lf 12416524441) (lf 9298167940976811344028) (lf 3277079)) (node (lf 720662262378037388) (lf 46734143692805) (lf 495453140528414790) (lf 3260781)) (node (lf 24741763391493) (lf 1827023) (lf 69826438324327) (lf 94568469331996)))) (node (node (node (node (lf 106663500726406) (lf 11274879016) (lf 106663500726406) (lf 106663500726406)) (lf 22542605918217) (lf 6107603027) (lf 7584210993)) (node (node (lf 3288473609) (lf 14227767368) (lf 3288473609) (lf 3288473609)) (lf 62125695672361) (lf 16846135515) (lf 2089087)) (node (lf 6789122479188201341064) (lf 68723570860077) (lf 140202699612375) (lf 3309873)) (node (lf 10671579287) (lf 468418346611163204) (lf 62129454227529) (lf 1597447))) (node (node (node (lf 1122439) (lf 13892943916) (lf 1122439) (lf 1122439)) (lf 10994736874783114616866) (lf 51132995510293) (lf 67076786634802)) (node (node (lf 5570207763) (lf 1695844) (lf 5570207763) (lf 5570207763)) (lf 8855234388183685070992) (lf 68725987057741) (lf 3162371)) (node (lf 102815008792731) (lf 12819325087) (lf 123710025212065) (lf 3227975)) (node (lf 10625756950164884652048) (lf 1925325) (lf 16040943787) (lf 15436144742))) (node (node (node (lf 83572548509830) (lf 117660227125306) (lf 83572548509830) (lf 83572548509830)) (lf 4094042157) (lf 47834259308566) (lf 16712122552)) (node (node (lf 10182981044251920580612) (lf 136353669906516) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 1507476) (lf 123709890928845) (lf 3162383)) (node (lf 51131384569877) (lf 1597507) (lf 6913024035) (lf 3342685)) (node (lf 2617548835) (lf 14832771277) (lf 8389435437) (lf 10201194520))) (node (node (node (lf 385055) (lf 15033172035) (lf 385055) (lf 385055)) (lf 4228243495) (lf 136903762026649) (lf 16980599003)) (node (node (lf 5838659603) (lf 15435874404) (lf 5838659603) (lf 5838659603)) (lf 16711622825) (lf 69825498701915) (lf 3277083)) (node (lf 990879889489035404) (lf 55531042021381) (lf 135255904018630) (lf 3285391)) (node (lf 10773096719422698307588) (lf 62128917192781) (lf 110621361578709332567638062) (lf 10469572636))))) (node (node (node (node (node (lf 155653) (lf 123155772080156) (lf 155653) (lf 155653)) (lf 56627600613411) (lf 62128917192721) (lf 140203907735783)) (node (node (lf 1302673) (lf 15436636262) (lf 1302673) (lf 1302673)) (lf 16040468655) (lf 1117015867454554264) (lf 16846250171)) (node (node (lf 1253401) (lf 131956831289446) (lf 1253401) (lf 1253401)) (lf 4501284810151336230938) (lf 69825364451415) (lf 3293473)) (node (lf 6375612447) (lf 1630279) (lf 62129454243941) (lf 3219847))) (node (node (node (lf 2483134469) (lf 11275108392) (lf 2483134469) (lf 2483134469)) (lf 468400752277372936) (lf 102157552558725185994768402) (lf 16175186128)) (node (node (lf 2951695242168969035784) (lf 16107044936) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 11879702697) (lf 9224371956933029675162) (lf 69827176415294)) (node (lf 1269787) (lf 1423205656064000028) (lf 9371950412022486253726) (lf 3277117)) (node (lf 14966841503) (lf 647245) (lf 66528037642313) (lf 1105999))) (node (node (node (lf 22541129293829) (lf 126455380754476) (lf 22541129293829) (lf 22541129293829)) (lf 129205167038635) (lf 50583239688212) (lf 2056371)) (node (node (lf 10403094675) (lf 16643981391) (lf 10403094675) (lf 10403094675)) (lf 3959840803) (lf 68725718556701) (lf 3252619)) (node (lf 120409073868947) (lf 140200551866527) (lf 123709890896033) (lf 3260747)) (node (lf 15100813471) (lf 1925339) (lf 7584178221) (lf 16912449543))) (node (node (node (lf 9887797121270329483268) (lf 136351925076026) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 96768634470540) (lf 9076770979996205891734) (lf 8523849851)) (node (node (lf 14295408787) (lf 126458199326806) (lf 14295408787) (lf 14295408787)) (lf 4161159190) (lf 139103322218653) (lf 3326223)) (node (lf 3394471141484863324172) (lf 1614019) (lf 55531981545509) (lf 3293535)) (node (lf 6644129827) (lf 1695823) (lf 13429788190295175299116) (lf 10201366552)))) (node (node (node (node (lf 286739) (lf 136349911810076) (lf 286739) (lf 286739)) (lf 3154436131) (lf 132506252353741) (lf 140203773485231)) (node (node (lf 1433759) (lf 16644595832) (lf 1433759) (lf 1433759)) (lf 12819226791) (lf 6241869851) (lf 8389369917)) (node (node (lf 18143619751945) (lf 136355548954736) (lf 18143619751945) (lf 18143619751945)) (lf 105015911211163) (lf 105784551419033653416149022) (lf 3326245)) (node (lf 4228112407) (lf 98531217821735768159698950) (lf 66528037642343) (lf 10470088732))) (node (node (node (lf 4630814725) (lf 138549740404776) (lf 4630814725) (lf 4630814725)) (lf 101166412513416) (lf 14698602707) (lf 16174940336)) (node (node (lf 11879456905) (lf 14227767375) (lf 11879456905) (lf 11879456905)) (lf 11879686289) (lf 53332555816989) (lf 140203773386943)) (node (lf 50031738740763) (lf 8523341883) (lf 53332622934096) (lf 3326271)) (node (lf 53328528793629) (lf 876623) (lf 1925227) (lf 14362001415))) (node (node (node (lf 22541666230281) (lf 139649520484396) (lf 22541666230281) (lf 22541666230281)) (lf 1053944579064422562) (lf 972894631594852500) (lf 16712130791)) (node (node (lf 15944596496403) (lf 17046683727) (lf 15944596496403) (lf 15944596496403)) (lf 1466515) (lf 105181121517887267174711324) (lf 3326211)) (node (lf 1286173) (lf 12416589985) (lf 1013431976714698912) (lf 3211601)) (node (lf 15100813469) (lf 6241787981) (lf 8389533797) (lf 85772107743256))) (node (node (node (lf 112161729937549) (lf 1597512) (lf 112161729937549) (lf 112161729937549)) (lf 11812577420) (lf 136903762043093) (lf 8523833451)) (node (node (lf 14295474325) (lf 139652339056726) (lf 14295474325) (lf 14295474325)) (lf 1515689) (lf 139103053652125) (lf 3326229)) (node (lf 86322065875085) (lf 46734412161093) (lf 61029942616135) (lf 3342691)) (node (lf 24741763391523) (lf 909391) (lf 69826572574823) (lf 138548666662936)))) (node (node (node (node (lf 1335443) (lf 102265856147496) (lf 1335443) (lf 1335443)) (lf 783718705347707014) (lf 1080978823360118928) (lf 9372022478413690945710)) (node (node (lf 1187857) (lf 17047249022) (lf 1187857) (lf 1187857)) (lf 26941189365801) (lf 6107586587) (lf 16980590812)) (node (node (lf 17593863929864) (lf 139654620758136) (lf 17593863929864) (lf 17593863929864)) (lf 1126004372998013082) (lf 140202833862871) (lf 3309867)) (node (lf 10805829787) (lf 40136939708425) (lf 66527500754985) (lf 11543830572))) (node (node (node (lf 188423) (lf 13087637548) (lf 188423) (lf 188423)) (lf 58827831877675) (lf 51132995625029) (lf 811091)) (node (node (lf 1204243) (lf 15033172047) (lf 1204243) (lf 1204243)) (lf 16174686377) (lf 53332555767885) (lf 1148555359906676926)) (node (lf 10404369013426501156891) (lf 8523341855) (lf 53332488618016) (lf 3227973)) (node (lf 53328528777233) (lf 1695949) (lf 7449960547) (lf 819207))) (node (node (node (lf 79791760533807327459983364) (lf 12482895930) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 33538124898341) (lf 47834326425623) (lf 16577781975)) (node (node (lf 46731190542357) (lf 14227898452) (lf 46731190542357) (lf 46731190542357)) (lf 12349489300) (lf 139103053766869) (lf 3326217)) (node (lf 18143888187405) (lf 12752126112) (lf 7181475939) (lf 3342675)) (node (lf 15100813457) (lf 761933) (lf 8389533741) (lf 10201096216))) (node (node (node (lf 647185) (lf 14228676692) (lf 647185) (lf 647185)) (lf 7449485359) (lf 136903762043033) (lf 8255135803)) (node (node (lf 47830433718291) (lf 136354475212896) (lf 47830433718291) (lf 47830433718291)) (lf 16711622825) (lf 9298167940976408625308) (lf 3326231)) (node (lf 990879889489084564) (lf 55530236715013) (lf 495453140528414758) (lf 3309933)) (node (lf 55528357437477) (lf 1958095) (lf 69826438324271) (lf 102265050841116)))) (node (node (node (node (lf 1409359877) (lf 13892911144) (lf 1409359877) (lf 1409359877)) (lf 26940786663433) (lf 5704933395) (lf 62129856716849)) (node (node (lf 5435957257) (lf 14362001480) (lf 5435957257) (lf 5435957257)) (lf 62125695639569) (lf 14832853147) (lf 69827243663423)) (node (lf 7969822190145161576596) (lf 68723570860061) (lf 140202699612319) (lf 3326257)) (node (lf 12819095707) (lf 360328107062231048) (lf 62129454227497) (lf 1105987))) (node (node (node (lf 1237127) (lf 116559775957036) (lf 1237127) (lf 1237127)) (lf 10994736881380318609451) (lf 50583239802948) (lf 2056439)) (node (node (lf 1812127763) (lf 15435874383) (lf 1812127763) (lf 1812127763)) (lf 1466419) (lf 53332555702301) (lf 3187075)) (node (lf 120407194837147) (lf 17114325179) (lf 123710025179297) (lf 3342663)) (node (lf 10805829789) (lf 1794255) (lf 16846250155) (lf 16107044871))) (node (node (node (lf 92368641532038) (lf 123157785346106) (lf 92368641532038) (lf 92368641532038)) (lf 4094009381) (lf 51682885550102) (lf 136905708208312)) (node (node (lf 10182981046450943836164) (lf 138552693194836) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 4228276247) (lf 139103322218709) (lf 3211535)) (node (lf 2213753419977885646860) (lf 565315) (lf 7181459491) (lf 3162463)) (node (lf 2885984291) (lf 14027432077) (lf 6778626093) (lf 13892780056))) (node (node (node (lf 647199) (lf 15033983072) (lf 647199) (lf 647199)) (lf 7449468967) (lf 1117015867454570708) (lf 16980598971)) (node (node (lf 5838725143) (lf 16107044964) (lf 5838725143) (lf 5838725143)) (lf 16711622809) (lf 53332690034719) (lf 3326235)) (node (lf 1302559) (lf 97926090784102505085681668) (lf 135255904018598) (lf 3309935)) (node (lf 10773348923200854310916) (lf 53331750395921) (lf 110621361574202983892762670) (lf 10469629980))))) (node (node (node (node (node (lf 286725) (lf 10469802012) (lf 286725) (lf 286725)) (lf 3154452519) (lf 101553310987325458780586000) (lf 132507192058031)) (node (node (lf 1433745) (lf 16107044931) (lf 1433745) (lf 1433745)) (lf 11745452199) (lf 1794139) (lf 16846119099)) (node (node (lf 18143619768341) (lf 136354877866086) (lf 18143619768341) (lf 18143619768341)) (lf 4501284810151336165402) (lf 52232909938719) (lf 3326241)) (node (lf 2080595991) (lf 56630687899719) (lf 66527500755045) (lf 10200743943))) (node (node (node (lf 4630618117) (lf 126455112319016) (lf 4630618117) (lf 4630618117)) (lf 468400752277356552) (lf 14430150867) (lf 16175186096)) (node (node (lf 10805715085) (lf 16643981384) (lf 10805715085) (lf 10805715085)) (lf 132503030849705) (lf 1810525) (lf 69826371108926)) (node (lf 32437673631771) (lf 1564735) (lf 1843297) (lf 3309885)) (node (lf 8191210140627843104918) (lf 745549) (lf 66528037642281) (lf 1695879))) (node (node (node (lf 22541666164741) (lf 131952938975276) (lf 22541666164741) (lf 22541666164741)) (lf 102816082649251) (lf 121510599237781) (lf 1728691)) (node (node (lf 10403111059) (lf 16644694136) (lf 10403111059) (lf 10403111059)) (lf 3959840787) (lf 68725718491165) (lf 3260675)) (node (lf 837756402579759250) (lf 1144019321196232862) (lf 123709622460577) (lf 3293515)) (node (lf 10805813401) (lf 1053962173398220994) (lf 8389484645) (lf 16912539772))) (node (node (node (lf 95118293082253) (lf 138550948364346) (lf 95118293082253) (lf 95118293082253)) (lf 11812577450) (lf 9076798002144061472918) (lf 8389615723)) (node (node (lf 10537345173) (lf 131955757547606) (lf 10537345173) (lf 10537345173)) (lf 3355754518) (lf 139103053717709) (lf 3195157)) (node (lf 88521223397525) (lf 1630403) (lf 6778560549) (lf 3318163)) (node (lf 3615787041520735256611) (lf 663631) (lf 1957999) (lf 126454038577176)))) (node (node (node (node (lf 9518817198302440767492) (lf 138548935098396) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 6912532515) (lf 132505178579089) (lf 140203773452463)) (node (node (lf 1695903) (lf 16912449603) (lf 1695903) (lf 1695903)) (lf 16040452263) (lf 6376087635) (lf 68727664771132)) (node (node (lf 17593863946260) (lf 138554572243056) (lf 17593863946260) (lf 17593863946260)) (lf 855786745484361882) (lf 105785658228184424664121374) (lf 3162411)) (node (lf 6375596055) (lf 963883583311200390) (lf 62129454243913) (lf 11274616839))) (node (node (node (lf 2508919334607006007301) (lf 139649252048936) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 828759099802173576) (lf 14430134419) (lf 1007715)) (node (node (lf 11879587985) (lf 14228774996) (lf 11879587985) (lf 11879587985)) (lf 16174686381) (lf 68725718605909) (lf 1148555360443678942)) (node (lf 50031738707987) (lf 69823216705583) (lf 436900847076114464) (lf 3350935)) (node (lf 53328528793625) (lf 876611) (lf 909419) (lf 14362402902))) (node (node (node (lf 40133852274697) (lf 12482797626) (lf 40133852274697) (lf 40133852274697)) (lf 1417261) (lf 990909030104334484) (lf 16712130775)) (node (node (lf 46730922074131) (lf 17047347326) (lf 46730922074131) (lf 46730922074131)) (lf 12550824099) (lf 123709890978005) (lf 3350935)) (node (lf 18143888236565) (lf 104465954111648) (lf 1013431976446263456) (lf 3342673)) (node (lf 10805780625) (lf 663629) (lf 7584129101) (lf 92369177608216))) (node (node (node (lf 139271) (lf 1597519) (lf 139271) (lf 139271)) (lf 1433647) (lf 119311441764505) (lf 8523833435)) (node (node (lf 954848893111279762) (lf 15033204832) (lf 954848893111279762) (lf 954848893111279762)) (lf 1515673) (lf 9298167940976811344076) (lf 3211543)) (node (lf 121506572230805) (lf 55530505183301) (lf 61029808365639) (lf 3195245)) (node (lf 55528088969251) (lf 1712335) (lf 62129856897071) (lf 139648178307096)))) (node (node (node (node (lf 1597587) (lf 11274838056) (lf 1597587) (lf 1597587)) (lf 1035923583015338118) (lf 1728595) (lf 1974385)) (node (node (lf 1140957193) (lf 647240) (lf 1140957193) (lf 1140957193)) (lf 62125695688745) (lf 4501428942933745877018) (lf 16980590812)) (node (node (lf 88520954912905) (lf 139654889193596) (lf 88520954912905) (lf 88520954912905)) (lf 1126002723126591642) (lf 123710025162911) (lf 3178801)) (node (lf 12819112095) (lf 44535120453641) (lf 57731273269289) (lf 12482723847))) (node (node (node (lf 319495) (lf 11543314476) (lf 319495) (lf 319495)) (lf 32438747488291) (lf 51132995624981) (lf 811059)) (node (node (lf 1543675923) (lf 15034081376) (lf 1543675923) (lf 1543675923)) (lf 132503030800529) (lf 68725987057749) (lf 1148553160883421374)) (node (lf 10404369013426501148690) (lf 11732696719070832476190) (lf 123710025212121) (lf 3342661)) (node (lf 53328528744465) (lf 1679555) (lf 8255299691) (lf 1106020))) (node (node (node (lf 79791760605864921497911300) (lf 13893058618) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 3020251173) (lf 51682885648454) (lf 1144050661371723990)) (node (node (lf 46730922074117) (lf 126458065109076) (lf 46730922074117) (lf 46730922074117)) (lf 12349489300) (lf 121510733455517) (lf 3195149)) (node (lf 33537319477269) (lf 104465954111648) (lf 6778806307) (lf 3195229)) (node (lf 8264866511433774596240) (lf 630797) (lf 7583932461) (lf 13087473688))) (node (node (node (lf 253959) (lf 14362001475) (lf 253959) (lf 253959)) (lf 4228243499) (lf 136904298930389) (lf 17114833147)) (node (node (lf 2080579607) (lf 138553498501216) (lf 2080579607) (lf 2080579607)) (lf 16711622809) (lf 1826911) (lf 3195163)) (node (lf 990879889489084556) (lf 55531042086981) (lf 468430992672604198) (lf 3211631)) (node (lf 55528088969221) (lf 1712209) (lf 69826438291503) (lf 10469531676)))) (node (node (node (node (lf 2483101701) (lf 116559507521576) (lf 2483101701) (lf 2483101701)) (lf 26940786647049) (lf 6107619411) (lf 7583965233)) (node (node (lf 3288604689) (lf 15033172040) (lf 3288604689) (lf 3288604689)) (lf 11216124826914795126800) (lf 14967070875) (lf 69826438225983)) (node (lf 7969822186296669536392) (lf 68723570745373) (lf 140202699579551) (lf 3178813)) (node (lf 14966579355) (lf 468414498119122952) (lf 66527500738633) (lf 1597575))) (node (node (node (lf 1368199) (lf 117659287601196) (lf 1368199) (lf 1368199)) (lf 102816082665643) (lf 50583239802900) (lf 2023635)) (node (node (lf 5570224147) (lf 15436734566) (lf 5570224147) (lf 5570224147)) (lf 483379) (lf 68725987057693) (lf 3195139)) (node (lf 102814874558611) (lf 17114325167) (lf 123710025113761) (lf 3162443)) (node (lf 123705863954589) (lf 1925327) (lf 137454927306922) (lf 16107233392))) (node (node (node (lf 1155085) (lf 12483067962) (lf 1155085) (lf 1155085)) (lf 3020201997) (lf 9076798002144061571270) (lf 136905708208312)) (node (node (lf 86321931657363) (lf 139652204838996) (lf 86321931657363) (lf 86321931657363)) (lf 3422871575) (lf 123709890928797) (lf 3244303)) (node (lf 3394345040695296950284) (lf 581699) (lf 106993846205060452603936802) (lf 3211615)) (node (lf 6644080675) (lf 14832738501) (lf 8389238829) (lf 116558433779736))) (node (node (node (lf 647215) (lf 819267) (lf 647215) (lf 647215)) (lf 7449600047) (lf 1008925627905638552) (lf 17114816747)) (node (node (lf 84023517438318590189256710) (lf 16643981412) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1531963) (lf 69825498701911) (lf 3178785)) (node (lf 2214846491) (lf 97926681079912863791333380) (lf 130857387475110) (lf 3342703)) (node (lf 1368103) (lf 62128917192777) (lf 132507192090855) (lf 13892812828))))) (node (node (node (node (node (lf 155655) (lf 126454307012636) (lf 155655) (lf 155655)) (lf 56628003282983) (lf 101553901283135817486237712) (lf 140203907735727)) (node (node (lf 1302663) (lf 16107724912) (lf 1302663) (lf 1302663)) (lf 12819226795) (lf 6376104027) (lf 2072701)) (node (node (lf 13745439023113) (lf 138553901154406) (lf 13745439023113) (lf 13745439023113)) (lf 4501275802401721630746) (lf 69825364451359) (lf 3178789)) (node (lf 4228112411) (lf 98530627489893313900199942) (lf 57731273498697) (lf 10201653272))) (node (node (node (lf 2483200005) (lf 131952670539816) (lf 2483200005) (lf 2483200005)) (lf 828759099802173576) (lf 14698586323) (lf 132507124760752)) (node (node (lf 14026940557) (lf 16912449608) (lf 14026940557) (lf 14026940557)) (lf 16174686383) (lf 53332555817045) (lf 572024230268092478)) (node (lf 32437539397651) (lf 4228341807) (lf 53332690051105) (lf 3326269)) (node (lf 1318945) (lf 876621) (lf 62129453998121) (lf 14227767303))) (node (node (node (lf 40133852209157) (lf 136350985551916) (lf 40133852209157) (lf 40133852209157)) (lf 129205167055019) (lf 990910679573217476) (lf 137455463973042)) (node (node (lf 14161240211) (lf 16912449615) (lf 14161240211) (lf 14161240211)) (lf 1532083) (lf 105180088500219139439820828) (lf 3285391)) (node (lf 981871590655615122) (lf 12819308721) (lf 1013431976714764496) (lf 3342667)) (node (lf 10805813393) (lf 1679437) (lf 7181475885) (lf 17046683655))) (node (node (node (lf 112711552966797) (lf 139650460008506) (lf 112711552966797) (lf 112711552966797)) (lf 96768634470540) (lf 9076798001593970114710) (lf 8389615707)) (node (node (lf 117108525703317) (lf 136353804124246) (lf 117108525703317) (lf 117108525703317)) (lf 4161060886) (lf 121510330736797) (lf 3227925)) (node (lf 88521223397517) (lf 1728707) (lf 468429893160960036) (lf 3342687)) (node (lf 11476983971) (lf 647239) (lf 62129856929895) (lf 131951596797976)))) (node (node (node (node (lf 1204359) (lf 139648446742556) (lf 1204359) (lf 1204359)) (lf 6912598055) (lf 132506252353681) (lf 8855513644349823500462)) (node (node (lf 1695919) (lf 16913031292) (lf 1695919) (lf 1695919)) (lf 16040583343) (lf 8255168603) (lf 16980590812)) (node (node (lf 13745371906056) (lf 139654083887216) (lf 13745371906056) (lf 13745371906056)) (lf 1126004372998078634) (lf 105785658223678075989245982) (lf 3195179)) (node (lf 6375858207) (lf 1035941177349128326) (lf 62129454243881) (lf 11275395112))) (node (node (node (lf 1105927) (lf 102266124582956) (lf 1105927) (lf 1105927)) (lf 1400875) (lf 8043744303020015894674) (lf 1007699)) (node (node (lf 14027071633) (lf 14362001487) (lf 14027071633) (lf 14027071633)) (lf 132503030833297) (lf 51133398294557) (lf 1148555360443678910)) (node (lf 10404224882845128286226) (lf 69823216705567) (lf 53332622934048) (lf 3178821)) (node (lf 18143888220177) (lf 876635) (lf 876643) (lf 15033171975))) (node (node (node (lf 40134926016521) (lf 13087752250) (lf 40134926016521) (lf 40134926016521)) (lf 33538393350187) (lf 990910679573102740) (lf 17114783975)) (node (node (lf 46731190509587) (lf 117661971955796) (lf 46731190509587) (lf 46731190509587)) (lf 12550824083) (lf 139103322218715) (lf 3178761)) (node (lf 33537319477275) (lf 12752191664) (lf 1013430876934635680) (lf 3227987)) (node (lf 123705863905425) (lf 6241755205) (lf 7584129069) (lf 94568200896536))) (node (node (node (lf 253969) (lf 1695939) (lf 253969) (lf 253969)) (lf 3288719399) (lf 136904298930391) (lf 8523833403)) (node (node (lf 1237015) (lf 126458870415456) (lf 1237015) (lf 1237015)) (lf 2039993) (lf 8265136760400524181660) (lf 3227927)) (node (lf 121506572230797) (lf 55531042054213) (lf 61029808136231) (lf 3244397)) (node (lf 55528357404707) (lf 1695943) (lf 69826572574767) (lf 92369446043676)))) (node (node (node (node (lf 1597603) (lf 13087604776) (lf 1597603) (lf 1597603)) (lf 1384489) (lf 5839167571) (lf 7584211025)) (node (node (lf 2214731785) (lf 1695816) (lf 2214731785) (lf 2214731785)) (lf 26941055115281) (lf 14967087323) (lf 2072796)) (node (lf 119307817394325) (lf 33539064438813) (lf 140202833862815) (lf 3211569)) (node (lf 14966595743) (lf 44535120437257) (lf 66528037642341) (lf 12483354682))) (node (node (node (lf 581639) (lf 11543371820) (lf 581639) (lf 581639)) (lf 58827831861283) (lf 46734814781461) (lf 679987)) (node (node (lf 1812111379) (lf 819279) (lf 1812111379) (lf 1812111379)) (lf 16174686353) (lf 53332555767837) (lf 9408965512754617893054)) (node (lf 87421711769747) (lf 12819325103) (lf 123710025212113) (lf 3211591)) (node (lf 10625473221738958618640) (lf 1794253) (lf 7449960491) (lf 15435874311))) (node (node (node (lf 92919001391241) (lf 116560715481146) (lf 92919001391241) (lf 92919001391241)) (lf 33538393350181) (lf 51682885648406) (lf 2039929)) (node (node (lf 46731190509573) (lf 131955623329876) (lf 46731190509573) (lf 46731190509573)) (lf 1458324) (lf 139103053766813) (lf 3326221)) (node (lf 51129505521685) (lf 12349472928) (lf 7181492323) (lf 3277149)) (node (lf 1335331) (lf 14027432133) (lf 8389435469) (lf 10201137176))) (node (node (node (lf 385031) (lf 14362894422) (lf 385031) (lf 385031)) (lf 7449468971) (lf 123709622493337) (lf 16980599019)) (node (node (lf 5838675991) (lf 139653010145376) (lf 5838675991) (lf 5838675991)) (lf 12416524441) (lf 53332690034775) (lf 3244315)) (node (lf 990878240020267148) (lf 46734412128261) (lf 495453140528185382) (lf 3244399)) (node (lf 55528357404677) (lf 53331750395977) (lf 110620845065368920025317422) (lf 13087506460)))) (node (node (node (node (lf 4630585349) (lf 117659019165736) (lf 4630585349) (lf 4630585349)) (lf 468400752277372964) (lf 5839151123) (lf 508967238012370992)) (node (node (lf 5436088337) (lf 819272) (lf 5436088337) (lf 5436088337)) (lf 11879702701) (lf 14698569883) (lf 69827176546398)) (node (lf 7969822190145161576584) (lf 1423171021246398492) (lf 8265145767599913156766) (lf 3195197)) (node (lf 12819095703) (lf 468418346611163144) (lf 66527500738601) (lf 589831))) (node (node (node (lf 1630343) (lf 123156845821996) (lf 1630343) (lf 1630343)) (lf 129204361732267) (lf 46734747664404) (lf 2023603)) (node (node (lf 3025491222364862709779) (lf 16107044943) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 417827) (lf 68725718556749) (lf 3219847)) (node (lf 120409073885339) (lf 17114325151) (lf 123709890961617) (lf 3195211)) (node (lf 10805829785) (lf 1794243) (lf 7584178277) (lf 16643981319))) (node (node (node (lf 24740957888517) (lf 126456320278586) (lf 24740957888517) (lf 24740957888517)) (lf 2213825486369090469900) (lf 8191327264458147414166) (lf 16711876792)) (node (node (lf 10268876947) (lf 123159664394326) (lf 10268876947) (lf 10268876947)) (lf 4228177943) (lf 139103322218701) (lf 3260687)) (node (lf 3394471143134332141588) (lf 680003) (lf 6778806341) (lf 3244383)) (node (lf 6644097059) (lf 13758931085) (lf 13429734147099646853164) (lf 117657945423896))) (node (node (node (lf 9961593105864873607174) (lf 1597540) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11879702699) (lf 1117012018962530456) (lf 17114816731)) (node (node (lf 118208171548823) (lf 16912449636) (lf 118208171548823) (lf 118208171548823)) (lf 34638710399027) (lf 53332690001951) (lf 3211553)) (node (lf 2214846487) (lf 97926681115943859833552900) (lf 135255433986214) (lf 3252619)) (node (lf 25841275035683) (lf 53331750363153) (lf 140203907735787) (lf 116558702215196))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x14ca48bc63f05a1 0xb8a48cc3f90976 0xb8248dc4570c6e 0x8242b9891d8c6a) (w 0x215c1b7843a923f 0x242490c85110ba 0xf120dec1c9037a 0x1b2a0e4c67d0cfe)) (q (w 0xd5a491c00d0d9a 0x1dfc3a04925839a 0x249e00683b10d82 0xf12494c0c905ad) (w 0x119a495c4d309ca 0x1b0c360442b8856 0x1b6a361c00d0d83 0x3403f86bd0f06))) (q (q (w 0x24be175834e925b 0x152a498c0e905a9 0x192432c4933881e 0x24de1778658926b) (w 0x24e60e181d30121 0x85249dc2ad06a5 0x12f4297493d83ce 0x1fc36686e2927f)) (q (w 0xb62371c73b0d9b 0x194135494185e2 0x251615e82e49287 0x251e2b9863505c9) (w 0x10f24a4c0eb05ad 0x19624a5c4170986 0x130c346494d85ea 0x2546212845c929f)))) (q (q (q (w 0x624a9c2090ae5 0x13f429749558592 0x664062810092af 0x66633d8646818b) (w 0xb4a4acc64505a9 0xb424adc2cb01c6 0x1094231495592aa 0xbd423c865c92bb)) (q (w 0x2586325865892bf 0x1a4a4b1c6750d21 0x1374224496589d2 0x1b6c3c1873e92cf) (w 0x1a8a4b4c07f0762 0xb24168496b8656 0x1e84435895492db 0x25be0ce814692ab))) (q (q (w 0x4724b8c2c905ad 0xacc312497381d2 0x25de32182d092eb 0x213e42787970031) (w 0x25e63d488ad0121 0xb42439c8730031 0x1e0c387497b858e 0xaa415988448e1f)) (q (w 0xaa4175822692fb 0x260606f82d292ff 0x1e0c37a49838596 0x110a4c2c6ed0deb) (w 0x105c21f4987896e 0x1a5c33b892a9313 0x109c224492b8d22 0xc7418b88649317))))) (q (q (q (q (w 0x263e19d8310931b 0x242151c2a30121 0x242140c281032a 0x16142b349918672) (w 0x18ec18849938aa2 0x265e334868c932b 0x1a3a4ccc2f11261 0xa1c048468f87ba)) (q (w 0x267612082649337 0x2424cfc4b50a65 0xb524d0c33d067e 0x6544cd49a381d6) (w 0x64c4cdc311062a 0x269e27e86a2934b 0xc524c8c3371321 0x194435849a98482))) (q (q (w 0x1cfc1d849ab8a26 0x26be318868c935b 0x1a8a4d8c32b05c5 0x19bc18049b38c62) (w 0xe7404d8398936b 0x26e620b8456936f 0x26ee0ce849d0a41 0x1aee35d873d0761)) (q (w 0x1cf605682830121 0x26f615b82a70121 0x1ad2152c2a50121 0x18a44de833f0a2e) (w 0xe324dfc6030c9e 0x7242bc86ad0a26 0x2420e4c6030c9e 0xbb44bd49c1815a)))) (q (q (q (w 0x271624d81469387 0x165411049c78186 0x82410f49c98412 0xd417249cb8b12) (w 0x82417049cd8066 0x169c1fe839e939f 0x17941c1858093a3 0x22a24e9c61f0732)) (q (w 0x14408749d580a2 0xa140f3824a93af 0x27664ea81128497 0x276e102832705c1) (w 0x1af435f86db00fe 0xaf407880f5001a 0x2776033826a8d7f 0x1b1e1d886c70e85))) (q (q (w 0xdbc45447438eae 0x27860f8822493bf 0x5e24f1c2b30c55 0x14408949e580ce) (w 0x110a4f4c1b113cf 0xdbc4c449eb86de 0x27be27a852c93db 0x27c62b38633087d)) (q (w 0x4324f9c4b713d5 0xf8413549f58a4e 0x1d063a083b093ef 0x1a5c06484a50885) (w 0x27e61b7864305ae 0x27c24fdc3fd0a65 0xff41d049fd86de 0x280632182d293ff)))))) (q (q (q (q (q (w 0x280e33a89f91201 0xb42502c0d313d1 0x105c21e4a0785d6 0x43402586be9413) (w 0x18ec32c4a0b8226 0x19d450188a8941b 0x283e07b82e29407 0x2372508c19d0291)) (q (w 0x23344498a031256 0xda41ce492b8cea 0x15442b84a13889a 0x285e17782d0942b) (w 0x1b6c03f4a198c86 0x286e0d885328db7 0x2876155829f0121 0x24b250fc3850ae9))) (q (q (w 0x10f2510c0f501e2 0x12d421e4a238c5e 0x289e1b7843e944b 0xe7a514c64505ad) (w 0xb1c16b4a2b87fe 0x1d1e3a383b0945b 0x1a32517c2eb05b1 0x28ce3348a31897a)) (q (w 0x113422784250901 0x28de1f08068946b 0x2a6054811500b1 0x45632786030af1) (w 0x43a51cc0f1021d 0xc941704a3b81ee 0x1cce3bf8732947b 0x1ae63c086b90019)))) (q (q (q (w 0x115251fc6630d45 0x922520c41d09ee 0x1e5c0484a438b72 0x291e331868c948b) (w 0x13c627983b709e1 0x13ce32786030af5 0xb844e781fd11de 0x292e2e988fa9493)) (q (w 0x105c22c4a4d8bb2 0x1a34317843a949f 0x1ad431d86b294a3 0xa8e15882a28d67) (w 0x1ad63c785a90f41 0x294e40c85931141 0x294c2d485911049 0x26fc20581c894a7))) (q (q (w 0x45401e836507de 0x726301864f0af6 0x22f43598325139d 0x26fe1f983f11036) (w 0x159a52ac5e50d41 0x10ea52bc633086e 0xa7c1a94a59882e 0xd5a52dc9a10122)) (q (w 0x69c1a94a5d85ee 0x298619d835294bf 0x219a531c32506a5 0xc9451f87c91322) (w 0x126424d831094cb 0xc4c321830c8933 0x100c14d861e861b 0x1b7e3bc86de8627))))) (q (q (q (q (w 0x1192533c6bb0e5d 0x187a22fc45f0c7a 0x1aba232c3f50bca 0x20c1a24a698c12) (w 0x17943124a6b810a 0x1b643c086fc94db 0x29be03f81b70dfb 0x1602538c63f08cd)) (q (w 0x13d422f4a738ca6 0xe4422a4a758f5a 0x1bf403f43918a56 0x29de30186248dfb) (w 0x18fc1668a430d5d 0x26f409c830d0622 0x29e6340833b054e 0x25a253dca570875))) (q (q (w 0x1aca53ec5090a06 0x51c1884a7f8676 0x29e653c8a609503 0x2a0e15b840f0c4d) (w 0xc3a542c3d90c4d 0x2912543c6830486 0xf841334a4590aa 0x1cfc3c187749513)) (q (w 0x1bda39fc3b10bee 0x1b06098800d0d82 0xc3a545c683061d 0x1cb43b54a8d8482) (w 0x1b2e006855d0d96 0x242547c131060d 0x1aca150c2af0542 0x188628b854b0c42)))) (q (q (q (w 0xa02548c4f50d45 0x26c1124281815a 0x167c2d288fa9527 0x2a5e1048220952b) (w 0x3254cc36f0739 0x3dc17246bd8d7a 0x1bcc396877c9537 0x16b410280fd0bee)) (q (w 0xb8417189cf09fa 0x2a763318a3f0d42 0x1a7a36fc6df00fd 0x3dc22b4a9f8b5a) (w 0x1a32551c4171543 0x15442b94aa59446 0x152a554c5eb154f 0x268428b86b308ca))) (q (q (w 0x31601d80c488cb 0x271a4ddc3f11375 0xe4054416d82da 0x271e1448a428153) (w 0x184a1c7c365071d 0xd941c6461387e6 0x147e1f8851e871b 0x1842291c3f10a45)) (q (w 0xd8c1c0461187e6 0x10be1b3842e8703 0x852290c3f10a41 0xf41094215807a) (w 0x183e1f9860e8427 0x40249ec2851279 0xfb420841018076 0x104e1f684128823))))))) (q (q (q (q (q (q (w 0x16a02cc03900b1 0xfcc39e405b8072 0x3f601980fc8e7b 0x1012204c3e50811) (w 0xdc1c3440587ca 0xe2601b8388870f 0x14a1c5c0370715 0xc402a40538062)) (q (w 0xdee1ad837a80ab 0x14321bfc35b06fd 0xfa4285450d87d2 0x143e1f4850e8a17) (w 0x17da2fdc3eb0bf5 0xd6c1be45f787d6 0x101e1f2840686fb 0x15722fcc3eb0bf1))) (q (q (w 0xd7c211455d86c2 0x26c615e89b08847 0x2692521c2ad14c1 0xfac39f49a5811a) (w 0x28860198a208e7f 0x32521ca4314f1 0x1b2400646c58d8a 0x1b2636e807e801b)) (q (w 0x1fa36cc6d900fd 0x1d141d8407f8dc2 0x1b763a884228763 0x108a370c7530845) (w 0x1dac2ae44238e9e 0x15763b4855c8e8b 0x1c323a7c7810eb5 0x1e0436c470d8f02)))) (q (q (q (w 0x1b563c186d48db3 0x1c7a372c7830dc9 0x1e0c398471f8f06 0x1d463c187548e63) (w 0x1af23a9c7830ed9 0x1e0c4d646bd8f06 0x1ce63bf87388eab 0x1bba373c77f0dcd)) (q (w 0x1dfc21146ef8efe 0x1d6e3bc87708847 0x1d8a362c7790d89 0x1d9438147638eca) (w 0x363b2800c8e07 0xec203fc76500fd 0x1cb436943b18eca 0x1b5e39686d68da7))) (q (q (w 0x1bca375c72d0dd5 0x1cb437d46f38e5a 0x1c1639687048df7 0x1c6a385c72d0e15) (w 0x1cb4393471b8e5a 0x1cae396872a8e4f 0x621b1c3630031 0xd9c00c43b5876a)) (q (w 0xf061e0801886cf 0x621acc3590031 0xefc00c436586ca 0x1cb63cc8018877f) (w 0x623b2c86d0031 0x21ac00c476990de 0x1db641980188ed7 0x623b8c8170031))))) (q (q (q (q (w 0x21fc00c47799126 0x1e063fb80188eff 0x623c1c8830031 0x222c00c479990ee) (w 0x1f563ea80188fef 0x6240bc88f0031 0x221c00c483390f6 0x5600a83c48033)) (q (w 0xf1200bc0170789 0xd741c343c58f3a 0xe261ae8388870f 0xe1a1c5c35d0715) (w 0xf9c1c4438787ce 0xe2e1f3838a8713 0xe3a3b4c7a50ed1 0xfbc1c6438f87de))) (q (q (w 0x1e7601e893c871b 0xd921acc79b06b1 0xbc3964365807e 0x1d963d187648e5b) (w 0x1daa1e2c7a50789 0x1e4c3b6476b8f42 0x1dc63c787708edb 0x1dfa3bcc7c90ef1)) (q (w 0x1e2c3c0477f8f6a 0x1e0e3dc87828f03 0x21ca3c5c7ad0f31 0x1f043fb47938f52) (w 0x1e963c387d48f33 0x20ca3eac7c5102d 0x1ef400c47b18f62 0x1fde04389a48033)))) (q (q (q (w 0x113235fc0330d7d 0x543c9481786c6 0x50e0a183be9067 0xc32435c6450899) (w 0x21b64c880910272 0x21be41185cb104d 0x248c439c5550c71 0x13f43a386c70dba)) (q (w 0x18fc4ca487789f2 0xa7c155886c90f7 0x21fe340898e90db 0x1132441c681061d) (w 0xb341df488787be 0x194c1c7488b859e 0x52447c45f08c2 0x5a449c2cf150e))) (q (q (w 0x24b249ec2411516 0x11224cac3590eca 0x167c41049a58c82 0xbbc16949ad91da) (w 0xaf410282e094f3 0xbbc50686929517 0xf9c371838a9557 0x2abe31d8692955b)) (q (w 0x2ac610081eb0441 0x288410282930445 0x2ad619589ce9567 0x19243258915120e) (w 0xdc42214ab7857a 0x3bc548888e9573 0x2af61008a209577 0x2afe00b80150f31)))))) (q (q (q (q (q (w 0x2a2a560c6f70261 0x280c3494a8b864e 0x2aac55b89369587 0x24dc5558864926f) (w 0x2ade1028abc926f 0x2742419c0171065 0x2adc1704abd80a2 0x5c00a8780958b)) (q (w 0x5c00a884e958f 0x5c00a87a49593 0x2b3616582d09597 0x26c2567c96d109e) (w 0x2b1619582bd158a 0x3f2568c2ef0cbd 0x261605d8131130a 0x1db2569c5e50af5))) (q (q (w 0x52256ac015002e 0x2b5e0bc817501c2 0x2b6600687130471 0x168454c4adb8b6e) (w 0x2b761fc89689533 0xb4a56fc0d50225 0x64570c2cb01c2 0xdc41d04ae392da)) (q (w 0x2b9e16487d495cb 0x2ba603f877b0bed 0x1a8418482770b6e 0x2a8c42c4aeb8cde) (w 0x2bbe06482d895db 0x6d4191871f0db5 0x2b7a578c1b1035a 0x190c16b4adf808a)))) (q (q (q (w 0x2bd6064869315e7 0x10f257bc92b0d25 0x3c405f4af98836 0x1141104afb8836) (w 0x8c42ac81e495fb 0x4340258a2095ff 0x169c1124b018226 0x6d40894b0380a2)) (q (w 0x100c0514b058096 0x13e42808968960f 0x8e409883089613 0x2c3633c86929617) (w 0x15d24fec5a113f9 0x2c3e10485890aa2 0x2c4636487390711 0x24de34b89371221))) (q (q (w 0x2c22589c5eb0d41 0x1d1a58ac3ff07ee 0x159a58bc4a70966 0xa0c3074b1986de) (w 0x2c763378b129637 0x10f258fc66f134d 0xe82590c0d3096e 0x248c3a64b2386de)) (q (w 0x1aec3a44b258812 0xc40874b27880e 0x5c00c4b298066 0x160445e4b2b802a) (w 0x2cbe19786a2965b 0x2cc620c84a70879 0x1dc2599c5eb0d3d 0x1d0259ac017002a))))) (q (q (q (q (w 0xb2c3b84b378b9a 0x2cee33b86949673 0x1dc459ec2cb05ad 0x206c59a4b3f92e2) (w 0x20ac5558828966b 0xdd43aa4937926e 0x18e42b1843e9557 0x7b40fa86bd0836)) (q (w 0x16fc55589f08ac7 0xde435e4aab8ac6 0xb0c1628b41887e 0x1a82555caab0c6e) (w 0x19bc1968b438bde 0x170c2ea8754968b 0x155452b8638968f 0x14045974b4983da))) (q (q (w 0xb0c5a44b4b8cde 0x12c14d8b069693 0xd7c1b08638960f 0xfac1f4869e969b) (w 0x2d462ab8754969f 0x6e25a9c0bb0d81 0x60c35146fd8dfa 0xf3c1be4b558302)) (q (w 0x1af420d843d087e 0x2d5e36c86db0e5e 0x2cbe337818d165d 0xc1a5a9c49116a5) (w 0xb0c0f581db0646 0x129c27c849483b7 0x6d45834b598832 0x2aae5988aaa960f)))) (q (q (q (w 0x2d6e20c84870879 0x4325aec18d0219 0x2d7e3378b55165e 0x18e25b0c75d0a15) (w 0x3cc1b5838b16a2 0xff41d0839f0836 0x1af439c805113ae 0x2ca436d86c916ae)) (q (w 0x2d462d28b31169a 0x149c1ad8a9f0ea9 0x2d3c21e843f0966 0xcac1814a9f9662) (w 0x106c5a381310646 0x6c454f863706be 0x1b6c37a86d90e3a 0x2d7c3378b4f168a))) (q (q (w 0x2b1254fcb311652 0x10fa5a3c113008a 0x2d1a5b1c35f06b6 0x2d6c2854a9f953e) (w 0xcac50786a3168f 0x2d6c24a4b658cde 0x2d9e20c8129095e 0x2d3c19589cf15d5)) (q (w 0x154c3aa4aeb8cde 0x2d5c21f863906ea 0x1b6c5b1800b0836 0x2dae3ae8b6496d3) (w 0x7c422183d30bc5 0x1d4c2b186bd0056 0x2d8c33780f116d6 0x8942d682bd03b2)))))))) (q (q (q (q (q (q (q (w 0x2ca42d282230c3e 0x2740878b0516be 0x178e0258113013e 0x132636387570991) (w 0x1d4e21e83cf087d 0x2c00182c516a1 0x1d4c2d7875496a3 0x2db65988b630c72)) (q (w 0x2dbe1fc84b30a55 0x76c5b8c20103c9 0xdf44c341db8262 0x1af411b81db140a) (w 0x1bd45948b3116c6 0xb7c14c822283b7 0x16c418383090646 0x43c08981b10262))) (q (q (w 0x2dbc3aa81db008a 0x2db431984170a1e 0x169455586f51662 0x2d4415e8b2916c6) (w 0x1c742d28b631556 0x1d8436d86d90e5e 0x1d520edcb290dbe 0x18bc33882378ea6)) (q (w 0x2cc45b186db03b6 0x77410f41db9652 0x11401582249557 0x2db6102822296a3) (w 0xff4111827b0c3d 0x7925b7c29500a2 0x110a0ffc23503fe 0xfa4298423587a2)))) (q (q (q (w 0x21cc1be4b7387ca 0x248c39788738586 0xc8a5bac7470d76 0x2dde39389230462) (w 0xa5413c8565043d 0x2dee1b3864696f3 0x2df61e583c90885 0x2dfe1f283eb0c3d)) (q (w 0x1de227dc4fb0a5d 0x4425c0c971167a 0x15d25c1c0330062 0x129c2974b858ab2) (w 0x2e2615e8b4c970f 0x1e925c5c0510441 0x741114b8d81c2 0x1d4c2644b8f843e))) (q (q (w 0x2e4607e89b08993 0x2b2a5c9c1b30a65 0x2b2e3ed86770cf2 0x213a5cac18b0219) (w 0x41c1114b9781c2 0x2e6610082bf05ca 0x2e6e19983310db5 0x8da5cec3250d5d)) (q (w 0x2d6c28585e9082e 0x2d8c5a786a30d42 0x2e7e1488352846f 0x44a595c8c11655) (w 0x152a5d0c04b035e 0xa5c1124ba38816 0x20ce4568832974b 0x26825d3c04b1589))))) (q (q (q (q (w 0x543ea4ba980ca 0x2fa5d5c8c9002e 0x33421f40bf825a 0x15943a389230836) (w 0xc1a096c5cd0b7e 0x17343aa4bad8176 0xca41714baf8b7e 0x2ece07a82bd1763)) (q (w 0x229a5dacb0503b5 0x2ed64638bb516de 0x2b9e16b82cb15cd 0xb9211bc32b046d) (w 0xaf436486bf040a 0x2ede02888a68d7f 0x4425dcc2bd0605 0x7641114bb7976e))) (q (q (w 0x2ef63618bbb844a 0x1d1a5dfc5a9114d 0x18bc33886730ea6 0x1140fa82249783) (w 0x2440328ad69787 0x2c8a288c5170a22 0xf540304ad780a2 0x1860f5823104be)) (q (w 0x152a12fc3870ae9 0x119452d43d58a26 0xb845e18ab6978b 0xd4c19282bd05c6) (w 0x21245e280930556 0x2324463888d0b9e 0xe744534bc78f8a 0x2adc556804516a2)))) (q (q (q (w 0x273c17182e1040a 0xd4c19282bd141e 0x1f0c5e280930556 0x1f1446488c7111a) (w 0x10fc20c87549793 0x44c022837d0b86 0x1d525e5c5d513ce 0x2f2c37e8b670b86)) (q (w 0x1b6c36687331782 0x1aca2e1c5d50d92 0x3dc14188e90a26 0x2684087809106a6) (w 0x2324049804b08ca 0x276c2e144658f8a 0x2f2442482bd08ca 0x231c44687c311b6))) (q (q (w 0x1fac5e388f50fd6 0x24545da88f5121a 0x119646d87eb121a 0x152c45383f515c9) (w 0x86c4748ab70a26 0xaf41708a0f05c6 0x76c1a988f5064a 0xa4448a88c7111a)) (q (w 0x236c232829b052a 0xb8a0edc90d0fd6 0x3d40868181057a 0x76e3f581db08cb) (w 0xa0c3278af30d5d 0x8245e282b9120e 0x268411188f506a6 0x1afc049804b160e)))))) (q (q (q (q (q (w 0x22343e18b990d86 0x24343e288c9118e 0x5e402e80d5019a 0x176069880d0192) (w 0xa641a98ba91091 0x170e3e288c90522 0x170c02e80f51761 0x34c4068179057a)) (q (w 0x236c48a81db0192 0x2a7a02ec90d0fd6 0x8dc46385e3111a 0x1b7c3b086db0cde) (w 0x231c3e18b450bc6 0x8de15e830683b7 0x1c7438983230472 0x16fc5a486b9001a))) (q (q (w 0x19bc44687c30b9e 0x34c06a80cd168a 0x170e38381fa801b 0xc0c35c822504a6) (w 0xcac5cc804b0612 0x1f0c00682bd158a 0x33433788c7111a 0xa6c562400d81aa)) (q (w 0x20340b98123001a 0x76c06480d301aa 0x2eda006c8c7111a 0x19bc0068b2f16aa) (w 0x1fac46d890d00ba 0xb8455b82e2801b 0x8045b486c280bb 0x2f042b1821f13fa)))) (q (q (q (w 0xc9c36486db0d9a 0x76e15e8bc300ba 0x94e0f58201043d 0x94c51089d716ad) (w 0xc9c1a982ad1092 0x76c15e805d064a 0x22344638b31160a 0x4c418141db8f86)) (q (w 0x1b6c3178af10dea 0x10fc4c382df03e2 0x44c087822516da 0xc0228b51171e) (w 0x1f0c5988b0503b6 0x26f2001c2bd118e 0x23a20edc3530c42 0x268450789330a26))) (q (q (w 0x1f1446481db064a 0xc0c12783088ac7 0x2f040d8829d0262 0x1b3408986f50e2a) (w 0x86c07886db0db2 0xc9417082e304de 0x2c14001829106a6 0xaf42b188f51662)) (q (w 0x1854463888d0f86 0x93e02289e08007 0x24522eac2530d86 0x2e6436140038006) (w 0xc9c1a986c90522 0x178e15e805d064a 0x8243598603120d 0x26f447482230a3a))))) (q (q (q (q (w 0x4441a980f70522 0x24c02581b51342 0xaf42b188f50bc6 0x1f0c00180cd01aa) (w 0x1f1446488c7111a 0xaf402e4003922a 0x11941a980d5064a 0xc037817b137a)) (q (w 0x1f1446488c7111a 0x6c45b240038fd6 0x1bd43b081130262 0x288436d86df008a) (w 0x2d6c4d880f115d6 0x814100866f0d46 0x119615e832b05c2 0x1af45a883a1114d))) (q (q (w 0x44c5b5809d013e 0x804232804b160a 0xcac4d882e101e2 0x231c44687c3057a) (w 0x1df42fb44658c2a 0xc0c0388b770b6e 0x2b1418489cf0d42 0x5cc09182bd0656)) (q (w 0x34c06680d5101a 0x231c44687c30192 0x11922b1c66f0c2a 0x34001856316be) (w 0x1a5c3f588db10ca 0x24dc34b8bbf126e 0xb0c2ad86388007 0x119619586a0801b)))) (q (q (q (w 0x156e00186971055 0x22dc43e87b312d1 0x1e4441889688ac7 0x2d8c4b44621906e) (w 0x1141be49379652 0x27864f381130886 0xdf254fc32b05c1 0x6141844ae596a2)) (q (w 0xaec16b4aeb8316 0x2cbe08382e495e3 0x2d8c5988a6713c1 0xd7c1ad843a94cf) (w 0xa6c0c5896896cb 0x2e6417082e5052a 0x2da63a389230402 0xa6c36d823915d5))) (q (q (w 0x1c1c0fd8b03052a 0x1b0c35c86bd0e22 0x2dbc3978ae495d7 0x2dae4b486bb052a) (w 0x2dbe1f283e90a55 0x2ca42218b3116d5 0xc225b5cb6f16ca 0x2baa5bbc18102fa)) (q (w 0x43c5dd8ae516a2 0x2daa575c04b0536 0x2dbc5828a67035a 0xca436186be94cf) (w 0x1ec235fc2bd00ba 0x25a25b5c80301c2 0x11402e8329064e 0x6141814b998096))))))) (q (q (q (q (q (q (w 0x10fc31b8b989763 0x2d8c35d872f06fa 0xb7c1814bb5808a 0x21c43d38a0a976f) (w 0x282e08980451156 0xb92263c743098d 0x1a823a1c10f0436 0x77431c4bbf8bd2)) (q (w 0x2e64100848d043e 0x14cc0898a0b0c3a 0x22ac43887a70a5e 0xa545b64bc1857a) (w 0x2db615e8b9912d2 0x42435f8421017d 0x226205fc2bd008a 0x8241028aad13a2))) (q (q (w 0x3d408844218f4e 0xb243c949d1835a 0x2e6606482d70596 0x2f1e3e3889112d1) (w 0x18e22f9c5f30d41 0x3cc5ba4bc9857a 0x11428584171312 0x279c08681130d46)) (q (w 0x2d7c49b81b9065a 0x1d543ae87470e0a 0x2d7e20c843a9313 0x4c25d6c2c51759) (w 0x2cf43d84bcb8dea 0xb2c1648018979b 0x18e25e8c2d7179f 0x106421d8bd38abe)))) (q (q (q (w 0xaf45a486c30e82 0x2f4a5eacb650f76 0x2f4e20c843b057a 0x1b403b829d0445) (w 0x1c6c4918031006a 0xec43b9471b8e8e 0x1c6414e4bd78bbe 0x2f525edc07f17b3)) (q (w 0xcac1844bd5917e 0x44c028889897bb 0x9cc5c78ac497bf 0x2f86455887104f6) (w 0x17dc5f1c2bd139d 0x1e9c5f0807f0ef6 0x2f8619585ad1156 0x28439f82090445))) (q (q (w 0x12c0da853307f6 0x1a8c27c8be100e2 0x1a2c23285ad0656 0x2f865a588710cd2) (w 0x1af438c829d1775 0x2f725f2c6db00fe 0xb243d24be7857a 0x1f8a5f4c2d70596)) (q (w 0x8e41804beb8b96 0x1bcc5c84bed83ae 0x10f41e8841b0e8e 0x1f643e984431412) (w 0x2a7605a8a9c9723 0x2fbe1bc81f513e1 0x2fc616582c9109d 0x2fce20d82c10c71))))) (q (q (q (q (w 0x2fd60648bf105ad 0x2fde5aa80f50219 0x1d545cd8b4312d1 0x2fe616f82229687) (w 0x3dc28586a30536 0x2fdc5a1804b021e 0x12d45234bfb90ce 0x2ffe1c1846697fb)) (q (w 0x2a3e31b841b151d 0x30063a085550d85 0x2ed608989e71769 0x33406a80610d85) (w 0x1b340dc8293176a 0x1d1c38286d70e82 0x8c4162892280c3 0x43c1828303008a))) (q (q (w 0x2ed40bf818102fa 0x61c18043058e8e 0x1b0c1618231060e 0x1d0418280cd01aa) (w 0x15940ff86c2830f 0x2fbc31b86330836 0xc165b2843d0886 0xb0c0f6855503fd)) (q (w 0xc1406680d50d86 0x27411241ff96ca 0x12c22181130aca 0x17fc33e86ac860b) (w 0x1b6c00686bc8daf 0xca402e400d875a 0x170a602caf11807 0x2eec2e1c2250d72)))) (q (q (q (w 0x3026025829b180f 0x2da2605c6330ae9 0x2da63a389230586 0xeb41d582bd1805) (w 0x275c0bf89e6981b 0x3046193805c981f 0x304e1d683ab057a 0x1ae260ac9331341)) (q (w 0xeb40fd870701e2 0x292652488f0875b 0x292445181c91141 0x18dc16f82091152) (w 0xeb45a8843f0742 0xeb611182251776 0xdc018839d0f3d 0x292644a89368f3f))) (q (q (w 0x304615e807d1821 0xcf44d085111265 0x1fec46585119276 0xf8c3d188b3117e) (w 0x2ecc60889370c42 0x2d3c4c4493396c6 0x2fbc5b18b291266 0xaf44ed85629267)) (q (w 0xe6444a49899766 0x1cfa4edc3e507ce 0x303c1be4c1784e6 0x2ed437f872f0372) (w 0x2d8c59487550d76 0x6e40bf810e9833 0x2ca45da8c19008a 0x30665b187550dfe)))))) (q (q (q (q (q (w 0x18dc0c0817d0605 0x306437f843f0372 0x2d8c5948755176a 0x2a3c5a8843e82fb) (w 0x2eec112823903f6 0x1c4037804b0536 0x5f438987090df2 0x12b445b83b10d8e)) (q (w 0x19a434584c3096a 0x17442e985cb0b82 0x1411c4c1996c6 0x1e46078b7706fa) (w 0x1c4c39789e10372 0x1d541d886bb0dfe 0x1cbc57540058886 0x106c45b86bb000a))) (q (q (w 0x110c18d86370832 0x30643468a67087a 0x17043348b2916c6 0x162e885d30b96) (w 0x88203ccb8916d1 0xc401a800903f6 0x1e61d8870900f2 0x170425688b71712)) (q (w 0x35406685d10b96 0x1c2633480050ba6 0x2e2406a80cd00f1 0xa5460286da80f3) (w 0x1cbc0fd837d1606 0x7ee35c86bd0e0e 0xc9436c812b0611 0xa541be83530e5e)))) (q (q (q (w 0x88410f80510522 0x18e40ef81e303ba 0x2732095c1fb0586 0x106421d812b15e2) (w 0x2e2406a80cd00f2 0x1b460440798192 0x2d3c4d08b808257 0x5e4148806506a6)) (q (w 0x1e8c3fd8b7f106e 0x1c24095807907c6 0x34c06680d51712 0x174c2e880050192) (w 0x1633485c10b96 0x27c44fe843316e9 0x2e5b1800b03da 0x24cc361804b1471))) (q (q (w 0x2d8c59487410016 0x1cc499400b97de 0x19a425a84ad0016 0x2e2ec85d70b8a) (w 0x1d040ff8bb3126d 0x10641828b631652 0x1f45244079887a 0x10641b7807900f6)) (q (w 0x2c21e8443060a 0x253a005c5d70b8a 0x2e0a03cc6690636 0x1b403ac0750372) (w 0x1d0437f8b490d86 0x2e2406a80cd0eaa 0x48c1928bb883bf 0x1fec41b81731276))))) (q (q (q (q (w 0x12d425681df117e 0x175c2e286690d16 0x87a0efc0c90bb2 0x1c6a0f1c27b04e6) (w 0x17145a48b8917a6 0x77c06a85d7019a 0x1e400586690bb2 0x76c5d4817883f7)) (q (w 0x2dbc41b88b31196 0x2d3c1f187a30ff6 0x3540ef8bd503f6 0x175c00580c9019a) (w 0x1e433485d90b8a 0xb1420d86388017 0x1b6c37a8a8e83bf 0x8da006cc13001a))) (q (q (w 0x6e437f86f50262 0x2ca400680450226 0x27423283ac801b 0x12c0878113013e) (w 0x16bc2d881df001a 0x2d8c5948bd70b5a 0xeac4c4400d9766 0x1b0a006c00d00e6)) (q (w 0x43c12a81f1175a 0x2740258bbb044a 0x2ca43a08bb502fa 0x342e488b716c6) (w 0x1a2c25a84ad097e 0x3600580790cd2 0x1b34028873506f9 0x5f66068c1317ca)))) (q (q (q (w 0x88407a826f17b5 0x1145a8802b021e 0x1a820becb2902fa 0x27411183ad05be) (w 0x2c140878113013e 0x2f5c2d6817d0096 0x106420d83d1116e 0x1a3421e84430632)) (q (w 0x19a45948b63001a 0x2bc431c400d8016 0x276c5eb417d8b5e 0x1820fdcb8902fa) (w 0x1d5437f8075030e 0x12c14b8bbc80c3 0x22dc3a0806100da 0x10d40fd85c91712))) (q (q (w 0x12d425684bf0872 0x32403c86690d16 0x178a030c0d5019a 0x8043604075981a) (w 0xd4c19282e10612 0x1bc0258c070522 0x5f431b89cd00ea 0x1d606483af0b62)) (q (w 0x178a0bec1dd0441 0x1c4458541879806 0xb8410086c30dee 0x301c1488353064a) (w 0x61c038806f0096 0xf4421d879f0c6e 0x2d9406a80cd17ae 0x1b0c100817c80df))))))))) (q (q (q (q (q (q (q (q (w 0x61c2ef804b0ede 0x27341d284190c72 0x33403a806f057a 0x1a3418c8b6501aa) (w 0x18445b80790cd2 0x156c002800b001a 0x2e0708792800b 0xa543a180f50df9)) (q (w 0x186022810e801b 0x44c192804500b9 0x36148800d06a6 0x3c435f8ab71555) (w 0x1be089810d008a 0x2ecc2548b0516d9 0x1bc19386fc80e3 0x122c00686390606))) (q (q (w 0x19a45b684b10912 0x1be0388bb3057a 0x237416f8487147d 0x2f140878223098e) (w 0x24c025829b1742 0x1a2c03888d100de 0x1ea445688710f4e 0x20ec2e885c11156)) (q (w 0x424172406f8ba6 0x1082038cbbb0402 0x2fc087822301ee 0x22ac43887a700e2) (w 0x1c65828bb3057a 0x424192842105c1 0xa443a1835301ee 0x2c145b68bc100e2)))) (q (q (q (w 0xaf445588710f4e 0x8145c740719766 0x345ef86fd1822 0xaf445588710f4e) (w 0x274c44c400d9766 0x233c46a8b510ca6 0x27c0fe82090256 0x44c11180f101ee)) (q (w 0x34025829b021e 0x1bc346831b00e2 0x17442e088710cd2 0x365cc85d30b96) (w 0x20ec037c3251275 0x19a42d885c90602 0xf4c254896900e3 0x22ac43887a70d16))) (q (q (w 0xd4c4a189a080eb 0x20ec3ff88dd055a 0x1a3418c831b17c2 0xaf45d98a8b00ea) (w 0x235c3d488ad0cd2 0x1bf205fcb0500eb 0x1e9c5ef89690962 0x2a2c5d988ab10e2)) (q (w 0x122c5db82228257 0x43c08984c7013a 0x1c4095804b1742 0x21c4334868b07a6) (w 0x2372095c2bd1156 0x5f62d686a10392 0xc243ba84911795 0x1a8c350822f0bee))))) (q (q (q (q (w 0x24c4d088dd04ca 0x23540be8a0b0dfa 0xb844e780f10402 0xab449d832505c6) (w 0x1a3418c831b1076 0xaf45d98a8b0256 0x1ea445687a70cd2 0x2fc46888d71156)) (q (w 0x9c16f8220817f 0x3c409180db0606 0x1d1c08881730dd6 0x12a402581b50ffe) (w 0x21c43348075097a 0xf4c05f80c91156 0x235c15e868b00e2 0xcac0ed88dc80e3))) (q (q (w 0x1d63d488ad064a 0x48c0a881730ffd 0x1c446880750606 0x2fc06486690d16) (w 0x17da038c8d7057a 0x8e4350870f0eea 0xc2446e82010b62 0xc944d082e1139e)) (q (w 0x5cc1a980650246 0x20ec3ff82ad02f2 0x1c434683190636 0x22b433482bd1516) (w 0x2fc06488d70f52 0x162ad8005001a 0x1fb414882ab1789 0x1e1c192832b06a6)))) (q (q (q (w 0x17143f1400d8fb6 0x1fb454e8b9080e3 0xb8c3ec878514ee 0xd4c19289cf0fca) (w 0x1f3c15e87e7055a 0x5fc0c6852e80eb 0xa42af86ca817f 0x2cc421d8639016a)) (q (w 0x19a405f80750832 0x273c17187850fa6 0xd4c19282e10402 0x1f3c15e87e7055a) (w 0x4ae53686a080eb 0x1d43f085110fda 0xd4c192868b00e2 0x1f2c5f587e7055a))) (q (q (w 0x19a418c831b0f9e 0x1c63ed87dd0f0e 0x2e34006871317d9 0x12b45f487e10762) (w 0x1e434687cb096a 0x174c3e782bd1516 0x1f4c33485d10b82 0x1bc3e7400d8fb2)) (q (w 0x19a42d885c90602 0xcac0ed87ec80df 0x1d63ed8787064a 0xb8c05d81850261) (w 0x1d1c37d80750606 0x12fc3f082bd00de 0x1e434684b5095a 0x19a4038800d0fce)))))) (q (q (q (q (q (w 0x143ec87d30fba 0xaac4d040058ab6 0x189a006c35106ae 0x144c576406f8c02) (w 0x172c42e407189ea 0x5462e2885c80eb 0x110a0bec06502f1 0x24820c3c3d117ea)) (q (w 0x5440c386c70832 0x52c18f87230d16 0x215c1268853109a 0x1741b888508393) (w 0x2e8421e84430c6e 0x7243f980d30986 0x21841568353064a 0x215c429884d00ea))) (q (q (w 0x30540ed40758fa2 0x1c642a879700e2 0x3c421f89d715c9 0x72639985d50836) (w 0x72414b8293126d 0x21420e4c74117ee 0x96412d822500a2 0x1d63e88075105e)) (q (w 0x248c1be80511561 0x7ee35d87470e5e 0x1d600280750ab5 0x2f120ffc2ab1285) (w 0x7fc5fd89a1173e 0x21543cb879517ea 0x12d442d84c30fe6 0x12b442986c70ec2)))) (q (q (q (w 0x8de426868d097e 0x152c42883f515ad 0x219c19286a309ea 0x21845eb80711276) (w 0x12fc42d8151046e 0x213434684b5095a 0x546126885710a6 0x194427813714b5)) (q (w 0x248c0bc817303ae 0x34c06687470fe6 0x10f40c380290192 0x199c344886714a2) (w 0x54431786630cca 0x21343ca88550f2e 0x2cba09bc85710a6 0x248c15f8ab10402))) (q (q (w 0x219c0e480cd01aa 0x12b442d874700e2 0x21343ca868d096a 0x17742ec85c910a6) (w 0x7ea038c5d310c2 0x294421e8029019a 0x1c431786670d12 0x20bc2e485d90bba)) (q (w 0x214c4268795026e 0x1f442ad807510ae 0x3843c14005800a 0x12d43464071900e) (w 0x16a42cf889e80eb 0x1b22002c005026f 0x2ad20a8c329064e 0xcac58f4187857a))))) (q (q (q (q (w 0x7ee2d986388393 0x8de20181b5133d 0xb1616582c90f31 0x1db2182c0e105ad) (w 0x1a321b8c7f115c2 0x1bec3a343ad895a 0xc0418185b10262 0xd5a1f1c3030176)) (q (w 0x193423e4421855a 0x1a7a219c65f0cb2 0x2e74170448989fa 0x122e10485730bca) (w 0x2b3a263c60b0d5d 0x3a4516451185de 0xabc20686268ab7 0x16be07b82e6855f))) (q (q (w 0x16c615f82c10d79 0x178e0f982991395 0x14163a085050d91 0x180620e841f124d) (w 0x44a345c6310d41 0x153a35cc04501a2 0xe1a35fc4d90816 0xbbc32d46c18dc6)) (q (w 0x15c410386c08dc7 0x1ce43a046c18ae6 0xad415246eb870e 0xb3c09e8310854b) (w 0x1bde1668a8c856b 0x1af437fc737070d 0xa2c14686ae8e0f 0x62c37880fc8517)))) (q (q (q (w 0xa3617282e10d8a 0xe02384c4e51591 0xf741c0468f8d1e 0x6c408643dd8892) (w 0x215426987088e23 0x1c6e21286468e13 0x1a4434b86770e11 0x1cd6071884e8e13)) (q (w 0x1a423a1c2091535 0xac41ab476f8cee 0x1e7e31784888f2f 0x1ea633c84d30d25) (w 0x20de1fe85a70c3d 0x1152429c3850ae1 0x24ce1c28921882e 0x18ac31182830c25))) (q (q (w 0x283c31b84568507 0x100c56e494381ee 0x2626336869e929f 0x117a4cfc6330ae1) (w 0x19b44b449d381de 0x1a943358b0893c3 0x111a505c5eb1626 0x16fc59b4a49884a)) (q (w 0x278633589e094b7 0x11740d080c10201 0xff429840c188c6 0x299e30185808343) (w 0x3ac2244a8d8c9e 0x2a76252868c951f 0x2852554c5831551 0x24fa2c1c5830bd6))))))) (q (q (q (q (q (q (w 0x105c5124aab8362 0x17bc2f48968956b 0x2b761c2845895af 0x2b9627f84f712d1) (w 0xd32575c3fd0a55 0x1d02576c325034e 0x1a32581c3d30952 0x2cbe2548b0b8cce)) (q (w 0xb9259bc0c9145d 0x32c3614b518b62 0x2db65fc811096d3 0x1af25bac0cd021d) (w 0x43c5bbc0cd01aa 0x2e060648af096ff 0x259a5c8c0c90225 0x7b4493496781d6))) (q (q (w 0x18dc22c4b998b8a 0x2ea610482e6973b 0x10ea5d6c5b10db5 0x67c3584bb5882a) (w 0x117c320842d0202 0xb925dbc51308ba 0x3dc1c284590c6e 0x3bc1c184629773)) (q (w 0x24d25dec2e50aea 0x864087493585de 0x814100892c9783 0x2f161fa8628925b) (w 0x181c313853d0d65 0x181c3124bcb9272 0x2f56605845497a7 0x2f6e04d80970a61)))) (q (q (q (w 0x193c35681a30d5d 0x7c1bf4bdf8c06 0x204c1758ace86ff 0x144443188510b52) (w 0x5c41f0806a959f 0x6ec048406b82e6 0xacc175822897c3 0x2f860e38be097cb)) (q (w 0x2fa6139826f0ae5 0x14bc050818f0d91 0xe425f5c2710a66 0x13e42954bed89ee) (w 0x5642994bf58956 0x129434b4bfb82aa 0x2c2e2588b0a9807 0x14ba2a9c5531801))) (q (q (w 0xb92600c4ab09f2 0x19442154bc19782 0xefc3c583650076 0x301618b83028857) (w 0x260616582ed1301 0x301e046808f0689 0x302633d86851755 0x10543178a910945)) (q (w 0x27060c989c09523 0x13f42b8862d0d3d 0x1ff45634c0b870a 0x2b1e16383108ffb) (w 0x8aa606c6631461 0x47a055c2290156 0x17f42c0405b80b6 0xaf419582e89823))))) (q (q (q (q (w 0xfcc1f886ac85d3 0x305607b82e89827 0x1a8a60cc3f50c55 0x306e5cd86db0a02) (w 0x307619e86070d5d 0x8b260fc4910269 0xd8a116c039007a 0xd8e224844701c6)) (q (w 0x2012610c67b158d 0x14ca611c77f01c2 0x112a612c1b1097a 0xff461243dd87ba) (w 0xd3c19e8be0984f 0x198c34f4c2986ae 0x30b602c822a9857 0x30be1b68373124d))) (q (q (w 0x287a618c3ff0741 0x5da50fc5870aa2 0xffc2984c33827a 0x30b60558c2c986b) (w 0x302a61bc0d313e5 0x1a5a2c6c58d0bd6 0xfc1c64c0b89d6 0x13f427c86ea871b)) (q (w 0x267e4cf84588dd7 0x30e646c842511cd 0x2b8461dc96d0ef1 0x5c00a877895c3) (w 0x8245dc4c3d919a 0x20b43f688a91773 0xf72179c2f305ea 0xbcc48b4c3f81d2)))) (q (q (q (w 0x1934475864b1212 0x3dc38842f38c92 0x1c4612183148c93 0x2c662a885871631) (w 0x2eb602580451759 0x99a620c13d0ef1 0x48c0b78309045e 0x1446288886282df)) (q (w 0x2fc21c7c03f071d 0x1a0c6044863858e 0x2afe4628abe97e3 0x2b52564c8551591) (w 0x3945c648399072 0x2e075800a95ab 0x2ab23fbc0830fed 0x19b45ac4aad806e))) (q (q (w 0xc16165830496b3 0x2bfa57dc2c115f5 0x199c1d64aff8586 0x28ce18d8a32875b) (w 0xa49ec2cd1279 0x232c5e34003842e 0x18061af8600971b 0x2c22375c3e90dd5)) (q (w 0x1cb44ca4b0987d2 0x2d9e3398b66932b 0x141253ec3e914f9 0xd4496450587d2) (w 0x2b961f48ae4925b 0x2b5a4a7c3e5129d 0xfa458a4ad787d6 0x2f1e1ad8c2e962b)))))) (q (q (q (q (q (w 0x2de25d6c0311759 0x2dcc5f54b798b36 0x2fb620e8bec97d7 0x2d5a5a1cb4f1685) (w 0xfa443b4b5796c6 0xf401f857c90ef 0x19f433f8ac89813 0x33457d4c2f8d02)) (q (w 0x1bae1ae86ea95f7 0xb4a43bcb4d10ed 0x16f2621c0e505da 0x2b4a622c2430bfa) (w 0x3245164ad383fa 0x14c369873a988f 0x312e02881109893 0x147a626c2c71291))) (q (q (w 0xc42627c6b30ca2 0xd5a628c685027e 0x2682629c2f90566 0x31561ab8351056e) (w 0x315e19b8247061d 0x44262cc07f0ef5 0x31760da8c5b8096 0x317e351827d0d3d)) (q (w 0x1aca095c3250255 0x21ac16b4c618bfe 0x318e25a844290d7 0x319627a8325147d) (w 0x119a0b5c16b04d5 0x319e320863b071e 0x2a4a634c6811839 0xa3c3124a938142)))) (q (q (q (w 0x31b620a843c98d7 0x220a637c3370619 0x185c29548838676 0x31c633684f90d3e) (w 0x14cc29581b51611 0x2c22639c6170bde 0x2be263ac29b052a 0x3545f74af9819a)) (q (w 0x1a1444589a898ef 0xb1c169488b827e 0x28ae0278a2a9353 0x31e600880651321) (w 0x244263dc0f71895 0x31f647e890b0b96 0x222c0338c791279 0x21b4131488b8022))) (q (q (w 0x222e00882411116 0x24f634186810c21 0xb6263cc0510445 0xbac4b64c7f81ca) (w 0x72c271854a9903 0x2a7e15e8a9e9907 0xb92642c64f1825 0x29fa643c2c101e2)) (q (w 0x1962644c3f107e6 0x2d41724917922e 0x3236175897a9917 0x2c3a647c0e9145d) (w 0xbbc48b4c91870a 0x26fc15e88549927 0x31ec3ed49bf9912 0x11a423b81a71162))))) (q (q (q (q (w 0xfb41f885470a96 0x2ede3288bb698f7 0x14ba63dc4db18f5 0x2bb627e89a715da) (w 0xb8445e81fd14e5 0x32261f783f3139e 0x215264ac4530ae9 0x8245964c97953e)) (q (w 0x18ec1f783f303fa 0xc440b682d6965b 0x188a64cc2c7011a 0x230646083ed07e6) (w 0x291a64dc64108cd 0x22c264ec4bd063a 0x84a64fcc89141e 0x25ec288421383ce))) (q (q (w 0xb2416587689943 0xb1c4d14ca3942e 0x329e33d8694994b 0x32a633d8c990d25) (w 0x14ba655c1c50699 0x24c20acc15902aa 0x31ec44b4cad85da 0x325c50148979192)) (q (w 0x31ee464867b165a 0x327c1a882ed0fb5 0xbf415e832b180e 0xbb41684c078d32) (w 0x18dc1928c88992f 0x282421e88b11932 0xb1c64b87db01a6 0xfc41f68c830ffa)))) (q (q (q (w 0x12941d983bb077a 0x225c4568c7b0d26 0x32144df4c999192 0x74464f87da937f) (w 0x215415e8c070656 0x31ec4df88cd1932 0x225e10b8897115a 0xc9419586b31199)) (q (w 0x3212456c3f107e6 0x22c458f88cd165a 0x273c1708c89117a 0x225c45a82bd115a) (w 0x22d633d8690912f 0xeec1d988971592 0x29ca1dec8c9077a 0xb9244bc3ef07e6))) (q (q (w 0xbb416c49bf925a 0x22e2596c0e5163f 0xef445cc8c10b96 0x301e1c28454877b) (w 0x206a113c059044d 0x17045a143bd877a 0x31ee0758a2e9037 0x10940a38c830905)) (q (w 0x31422f8467085a 0xeec04683ed07e2 0xeee45c88c907de 0x1914167810108cd) (w 0xfc41d98bf10622 0x40645c83ef011a 0xece15e88ad05c1 0x281a080c3bb0201)))))))) (q (q (q (q (q (q (q (w 0x22c407b82e50576 0x1f6c1d988550202 0x4060fe8657077a 0xece64089810ed1) (w 0xef2080c3bd0202 0x2c7446643b38766 0x225c32088bd0d6e 0xb8c45880ef08ce)) (q (w 0x22b41d987db141e 0xfbc1f883f3057a 0x2152080c1011182 0x40445c88c91952) (w 0xeee50383bc8203 0x1f6a080c1010c7e 0xb1c1dd43b38766 0x40434c808f068a))) (q (q (w 0x100c5c9408d811a 0x22c450783b2811f 0x304c42a8651057a 0x234466867514fe) (w 0xfc41f98101064a 0x187a046c8b91192 0x1ce41c341018136 0xeee33784648767)) (q (w 0x2360468ca31189 0x1ff21dec4510901 0xfb627484d309ca 0x203427384d51755) (w 0xf2c29843ef91b6 0x1a0c62243cb8a5e 0x134c2728abe87e3 0x6f604681bc87e7)))) (q (q (q (w 0x2642048c08d0121 0x2344cd442d811a 0x1da6046893888cb 0xa823edc08d1379) (w 0x23453242a1811a 0x225e0468a4290ab 0xa02456c08d1341 0x23400b4281811a)) (q (w 0x21b6046886c802f 0x224a458c08d1439 0x23400a4893811a 0x76e04681da802b) (w 0x32152c08d0549 0x2345f0400d811a 0x22f60468bca9173 0x3152460c08d1381))) (q (q (w 0x23461448c5811a 0xa8e04682a29193 0x143a046c08d1115 0x442445c533090e) (w 0x138c3ff48cd8316 0x24ac4b2493991a2 0xec01f846292cb 0x266e00b876a9323)) (q (w 0x268600a80170f05 0x14aa4dec93b1085 0x134c61e49c1880e 0xfb41f74a1d89ca) (w 0x165c44f43ed8862 0x16744514a438b46 0x191a521ca4311f6 0x13ac55f4a658cfa))))) (q (q (q (q (w 0x18242c04a7f89ae 0x179427a86b29727 0xe3408a4bcb864a 0x2c6058862497c3) (w 0x5c3bf4c138c46 0x29fc4054c29802a 0x31561fa83a0988b 0x320e0e681bf0121)) (q (w 0x1ada642c6810569 0x29a2644c67f0a32 0x14743584a698cfa 0x327e1c5839c9933) (w 0x1a7a1f1cbb107c5 0x1e625d8cc5f0e7e 0x29ec4f54ca381be 0xf7c1c04ca986de))) (q (q (w 0x32c60f686c2995f 0xcc01b8a4f0f55 0x293e1f38b108f57 0x17da588c4fd1241) (w 0x1d643be84cb075e 0x30d60d98c348eb3 0x116a659c0df16f5 0x1fe265ac033006e)) (q (w 0x13f422a4cb7870a 0x32e61ae835f10ea 0x14aa65dcbdb0449 0x19945eb4cbd87ee) (w 0x205e1b388168ccb 0x32fe20f80b508b1 0x2e1a660c7750bf1 0xfd42994b8789f2)))) (q (q (q (w 0x331605085309987 0x331e20b839114b1 0x88a217c49f085d 0x62c22b449f97b6) (w 0x7a611781e89993 0x472665c4150891 0x18b4599411d8072 0xb1416b4ccd8ae6)) (q (w 0x33461b78992999f 0x334e31c869b0ae5 0x20d266ac45108f5 0x159a66bc84106de) (w 0xfac5744cd986f2 0x336e2d882e095d3 0x33762f281fd0af9 0x2292662c09d1989))) (q (q (w 0x337e52989050b2a 0x1e02670c5d115ad 0xd41734ce392da 0x32cc1694ce58066) (w 0x14a659c2c70cf6 0x339e1118053971e 0xb8266cc1f519b1 0x9bc1398ce98d16)) (q (w 0x2a9e1048aa699d7 0x15dc4a3838313a5 0xb624e9c2090b26 0x1c4400a4ced85ea) (w 0x51a677c2cf027a 0x253c299419b8336 0x105c20d80fc99e3 0x2b5c4f086a099e7)))))) (q (q (q (q (q (w 0x33de1b7839899eb 0x1dfa666c5eb1999 0x1dc267cc2cb0592 0xf7267dc2cb0592) (w 0xfec3664cfd884a 0x253c2fb873f0efa 0x666166819887f7 0xc52676c0e919d9)) (q (w 0x26c20cdc30f0336 0x125255dc66f1576 0x13f45754cff883a 0x16541c28bd49a03) (w 0xfac1f486a497ab 0x250607289409a07 0x328e4b68ca305b1 0x34164b689830f25))) (q (q (w 0x25043c04d0785e2 0x2506178898312da 0x338a50ac5851429 0x342616c80df01ca) (w 0x1f52685c2f11945 0xe045244d0d9306 0x344607482d89a1f 0x1ec2370c9230dc1)) (q (w 0xb243d84d139306 0x1cdc1c44d158596 0x3466027892c9a2f 0x346e4b689830ef1) (w 0x13e43514d1d85e2 0x248c3b34d1f8cda 0x348e1ba84429a43 0x1d32692cbdb0221)))) (q (q (q (w 0x101c02a86d38da6 0x44c04d8b7d072e 0x27025bec4430a66 0x1d363668b090e9a) (w 0x32a24e0c5ad0e7d 0x25b456a4ca98b42 0x349e144861295ab 0x261c089801f16f9)) (q (w 0x960128b7c9a53 0xe2a695c20d03c9 0xe6e1cd83a10b22 0x1dc2696c2cb0ed9) (w 0x1fbc408808d01c2 0x34c607080189a5f 0x288a699c0510ff1 0xb2c07644c98992))) (q (q (w 0x34de66186269a6b 0x34e602885a90449 0x308a69dc0e10fa9 0x34f64028841011a) (w 0x21921b8c96d06e1 0x2bbc2214d3f92f6 0xb2c21880ec9a83 0x16cc39f4d4385a2)) (q (w 0x2f364b88bcc9a8b 0x2b4e54f8ad30d41 0x4d269acd3505a1 0x2a026a3c4930836) (w 0x25a21e1c3c30d06 0xd842b84a818aae 0x25b43bf4d4986ba 0x25564c189549a97))))) (q (q (q (q (w 0x17c0fb80470059 0x2340388a2c805b 0x33bc341801480bf 0x33be6978a2c80e3) (w 0x20f215ac6850569 0x4f400c4d4d81ee 0x34ec4064d4f82e6 0x8040f682209a77)) (q (w 0x201c02f88429aa3 0x354e13d873e80bf 0x1a5a6aac4e3194d 0x3b416b4d5789be) (w 0x266e00a899a9ab3 0x46a6adc2bd141d 0x33bc4094d5d81ca 0x353e0468d4e9abf))) (q (q (w 0x19b4264c62f0991 0x16c41714d618cd6 0x187c1e684049ac7 0x35962d28222880b) (w 0x338a220c6330881 0x2b544d44ce39306 0x84e142821295ab 0x2e4a142c2c91291)) (q (w 0x193c5344b938c9e 0x32263288c8894d3 0x1a4a66fc21719bd 0xdc5274d678cea) (w 0x2a9e2c48aa6949f 0x154a002c2170009 0xfac1fd455386c2 0xb61b9802c87f7)))) (q (q (q (w 0x31ca6b0c6631ac1 0x340c67a4c738bd2 0x1d365b7874c99eb 0x1fa2016c0d10059) (w 0x33a25b7c8291a16 0x1252674c2050bde 0x26cc17144958832 0x110a0c4c189030a)) (q (w 0x218c168437786ee 0x2d5431882e29a07 0x5c5bd4d0b82fe 0x10be063842e96f7) (w 0x2e22345c68b141d 0x5d2426c84d0cde 0xd42ba4d698272 0x38c3d24d6b806e))) (q (q (w 0x35be07582d89adb 0x35c616a864507b9 0x26626b9c2cb0efd 0x28a42244d758c7e) (w 0x34660248d189aef 0x2a6bcc4c50e7d 0xb9a6bdca2d011a 0x1a2e07b868b19ba)) (q (w 0xb6416882c90015 0x35f61b9839c99bb 0x115a6bfc0511391 0x256c3c04d81883a) (w 0x2e765ce8a0e9b07 0x1a7a6c2c95b0fa9 0x3dc5ce4d8794fa 0x3626326895c973b))))))) (q (q (q (q (q (q (w 0x10226c5c0e30f61 0x191a6c6c6d90e92 0x17243a34d8f8d06 0x364e2548d918bba) (w 0x259a6cac0e30f31 0x13f44a1496788d2 0x20045dc88069b2f 0x366e07b89b09b33)) (q (w 0x49428089b31809 0x12fc5eb41258cde 0x83c1068a209b3b 0x2ec26cfc2e105c6) (w 0x2d865a7875516c2 0x2d7a6d0c00f0f49 0x25ec3f94b5f895a 0xbc46d2cc7f1b47))) (q (q (w 0x36a633b8c289b4f 0x1c25cbcb970fe5 0x1c42038cc3300ce 0x2e642b347118d06) (w 0x26d25cccb5f0aa6 0x159a619c2c30462 0x198c4634dab8aa6 0x12b424a4b4f969e)) (q (w 0x3541bb44958cce 0x36b6494811286ef 0x25ba182c3050ef1 0x34c4a5496f893a) (w 0x36c6494810c9b5f 0x6f2633c51318cd 0x1384359854b0c0e 0xec63341bd8816)))) (q (q (q (w 0x144c35981bd0c06 0x2e560c08b94837b 0x36ce0ce849d0a3d 0x23d2691c4b31a45) (w 0x2dea6dac80d09c2 0x106421e4b7b802a 0x36e620b8b209b6f 0x183a5bdc3c516f5)) (q (w 0x229a144c5b90512 0x13845d1460f940a 0x1ab42ff8b7b1747 0x11fe23f854896f7) (w 0x2d026ddc5d911d9 0x82463c4b4196ee 0x7b435e4dbd8b2a 0x155c6ce868c9b7f))) (q (q (w 0x36761d6862d0aa2 0xe741cf836b1b19 0x19c433984c89b1b 0x3486690850c8993) (w 0x37060bb80a502e5 0x2a8a6e1c5b10e95 0x10e46d545058a0a 0x242259c4b3094e)) (q (w 0x1de26e2c26b00ca 0x12342864dc781c2 0x21026e4c45908b6 0x136c3494dcb8b96) (w 0x373e023839c9b9b 0x19626e8c5cb11a5 0x3dc4744dd385e6 0xb1c4a487f09bab))))) (q (q (q (q (w 0x376662688649baf 0x17e26edc0b90c71 0x259a62cc3eb18b2 0x6044664967884a) (w 0xe142c88574919b 0x3a423b81209bbb 0x135433f84a28243 0x7cc69c4ddf884e)) (q (w 0x47601d811c9bc3 0x28b26f1c64f0afd 0x9c44f04de581c6 0x251a6f3c69f0d4a) (w 0x37a62f5858f0412 0x115c22a80fb149d 0x2aee1958aba9bd7 0x31be45c823d18dd))) (q (q (w 0x224a6f6cc4d0f95 0x7f40f44def98a2 0x7a615e82e10602 0x20c28b8c610571) (w 0x37ce07581789be3 0x1aba6fac4fd08b5 0x37de340830f0512 0x37e614d829512d1)) (q (w 0x2e744cf8bcb08b5 0x165463c499f81ee 0x2ae606a8ab88b2b 0x32a44fe80cd0965) (w 0x26fa5e5c5a118ee 0x18e263cc2bd1766 0xa6c1114ca98cd2 0x15da027c04f1bf7)))) (q (q (q (w 0xc326fec5ed040e 0x19f42634dff828e 0xb840c580fc898f 0x2d436140fd85ca) (w 0x31ac641418b8042 0xacc116834f06ae 0x1802116c8d705f6 0x35d432e4c6b8bae)) (q (w 0x8b6116847905f6 0x233a32ecced11ad 0x67c02d84731922 0x207417d889906a2) (w 0xadc1538979037e 0xd5c08b8a7880b7 0xbec32f86590c7e 0xbec4b088d500b6))) (q (q (w 0x8b432e8ced11a6 0xd3c0e6842c80b7 0x19dc1f9411786ae 0xe7a116c6970d22) (w 0x1b6c1fb86bd0092 0x28421f9ca2b12d2 0x193c5324473893a 0x9f407c83f28cbb)) (q (w 0x15642ab891d05ca 0x29042bb84ff0c6a 0x8241c28bd51bba 0x82455643f38b52) (w 0x175c1b78b989423 0x14cc050822494cb 0xdf253cc1b50096 0xe144cf4bd58052)))))) (q (q (q (q (q (w 0x364c346499f8b22 0x364e1ff852a9aeb 0x2aca700ca4f08b5 0x2a6447c4ab39562) (w 0x1edc5bb87370716 0x337c55884511102 0x337e41288a100a2 0x2682621c6431885)) (q (w 0x2682701c6850d06 0x5d2702c67f0cfa 0xa6c2fb4e0798de 0x1c3c5e1807f0eea) (w 0x16dc11c8ad90e26 0x2ecc18486a101e2 0x167c54f82011362 0x1c3e19582bd0cc6))) (q (q (w 0x4923c1c2cb0f05 0x32455a4125865e 0x286e25b8a1a865f 0x1554100823103c9) (w 0x382632886ae956b 0xafc0f2825104a5 0x4345808ab70aaa 0x167c4f883791742)) (q (w 0x17ca0f2c0d303e6 0x1b6435d850f0662 0xf241be872f0e9e 0xe5c04d80f5003e) (w 0x2cc4511852f1436 0x34c089810d130e 0xcec4844251896e 0xdf6334866310be)))) (q (q (q (w 0x1a842e285cb1aa5 0x7f44bf8824872f 0x18dc04d82e100ba 0x10f42998041003e) (w 0x22ec44081130886 0x17ce06981b1096e 0x1aee33c86771341 0x23bc397cd570d22)) (q (w 0x9bc55645f38be6 0x25b43c182d08e9f 0x130c18d8a468f07 0x2ede2348bb69437) (w 0x198c1be89ab1211 0x1a044d54d538cc2 0x6a40864d578676 0x172c47c4e0b81ea))) (q (q (w 0x1cdc1028b509c1b 0x26fa707c389149e 0x383c22c8637083e 0x382c4eb810f008a) (w 0xb924dfc0f71742 0x22ec440892d15e2 0x1f9407b82eb104a 0x316a578c78305da)) (q (w 0x60c48d4c5b835e 0x2e5607a810d172a 0x6c7078cbf15e1 0x44406480510096) (w 0x1f9444087b7021a 0x1e0c175882505da 0x144c63386b095e3 0x16dc6bc4c678ca2))))) (q (q (q (q (w 0x26d43508b0b0d1a 0xc6c15e8a9f040a 0x2ddc3b18b46997f 0x16b42fb87750ef6) (w 0x32fc403896711aa 0x2a7c51f86a10402 0x22043db8bb31516 0xbac41282ed0fca)) (q (w 0x114470687830a4a 0x36323b1c85f1aa6 0x319c45680931422 0x2a2c17182e101de) (w 0x2edc02888d51766 0x24241c788a114a6 0x22ec3dc87b70ec6 0xbac41282ed0fca))) (q (q (w 0x1e0c17789050a4a 0x217c15e84511c1a 0x201c069810e8ec7 0x2edc02881bd11aa) (w 0xe3c45080ef1c0a 0xcac4848c671356 0x1f9442f8763064a 0x1e0c175882505da)) (q (w 0x26f20dece0d1206 0x44466f8763834e 0x228402882ef13ae 0xbb43f282eb104a) (w 0x34c40349ab8f06 0xd4c0d381cb0226 0x26ac16f82230522 0x1f944508a5300a2)))) (q (q (q (w 0x240c175882505da 0x1e0c17789051c1a 0xc743b149ab864a 0x130c069868d0226) (w 0x26f60288dac8ec7 0xbb43f281a71142 0x6f416382eb104a 0x31422f4bb78f06)) (q (w 0x380c1c785150622 0x2edc1a986bf0fb6 0xc944d588d508d2 0x240c3c182ed0f72) (w 0x3160de82c71c1a 0x6940d78139100d 0x275c08980ef1442 0x88c10282d70192))) (q (q (w 0x2284127825300a2 0xd4c42182910fb6 0x22ec44087b91276 0xb1c41282ed0fca) (w 0x31451f84f514a6 0x240c0de8d571212 0xbac17789051c1a 0x11a422f46bf8f06)) (q (w 0x4443b180ef11aa 0x354c1c788a100a2 0x1afc0d381cb100e 0xbac41282ed0fca) (w 0x28fc27a8e0d1206 0x6f46ab8909018a 0x2a0c21646bf8f06 0x31435085e50d7e)))))))))) (q (q (q (q (q (w 0x354c0de8d571212 0x31670689030f72 0x1c0408880d10371 0x1b7c4968bad13ae) (w 0x24240498509149e 0x81442f833b085a 0xb9c48d82c1057a 0x1ee43db8b9d141e)) (q (w 0xc9407b88bb1102 0x26820dec525104a 0x1f6c26884e11be2 0x72c1a981db054e) (w 0x31447181bd0f72 0xbb43f28e0d1206 0x3722284c78305d6 0x1afe36f8a4f0ec2))) (q (q (w 0x201c0d3893b0a11 0x20940258c5b0222 0x31447181bd01ee 0xbb43f28e0d1206) (w 0x31e2284c78305d6 0x43c37e80cb01a2 0x142435f80510222 0x1edc6ad83270652)) (q (w 0xbac41288bb1102 0x31447180f70a4a 0x24243c182ed0fca 0x268426c8d58864f) (w 0x1f6c24c8df10282 0x1da41a9893b03b6 0x31447181bd0f72 0xbb43f28e0d1206)))) (q (q (q (w 0x242443f878305d6 0x506193885f058e 0x50415388bd06a5 0x238c0de87b90296) (w 0x1f947068903018a 0x24243c182eb05da 0x201c0e588968283 0x2424193885f0282)) (q (w 0x50670689030f72 0x13d44a489b911a9 0x4e41888e031746 0x1ee40e583530fb6) (w 0xbac7068903037a 0x3dc4d8885f058e 0xbb43f280c511c6 0x26fa0dec7830282))) (q (q (w 0xb1c0de88071252 0x3dc0a089b110be 0x22043db80c511c6 0x209417687e51176) (w 0x241a062c78305d6 0x792062c0c50e5e 0x9442f988431516 0x139440388d50362)) (q (w 0xcac6cb86971816 0x19ec49586bb10be 0x1f9445d88810f6e 0x2414175882505da) (w 0x314477878305de 0x4fc4c741418d22 0xb1c44141bd858e 0xb946e1840683b7))))) (q (w 0x444065892d00a2 0x3dc32484ff18b6 0x194414488e30c2a 0x220c19d86b10d66) (w 0x22ec44087b70d02 0x79627a81b10d72 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,66498742336049359281422377),(2,66498742336049359281397801),(5,89070979162196),(6,1148519071660376198),(10,128657491853459),(11,128657491853475),(12,131952268165232),(18,18611159562527035880692046929577803789),(22,3726571090403085459461),(39,4169432575154531385361),(41,5354813648654648176182131672875017),(42,9740205152083120300036),(44,10201727113),(45,136899466231892),(46,193138595692164431928665178116),(47,1035930725477875740),(48,184661330094096389),(53,6346400623618463793296),(55,1085496716772638895),(56,66498963701488990584733843),(58,563017030140862524),(60,68725181472797),(63,14942214005766452543494),(70,102815948365981),(71,508960090381066257),(72,95668115996806),(84,10805747849),(85,101166412513425),(88,132507124768913),(95,53332488216599),(96,74356907868128918665101461),(98,15436882022),(126,10256777042040805589010),(128,4169459613795195428873),(138,140203907670214),(139,842274297200451718),(142,972878684850651271),(144,8301994201055736569992),(146,4685909876324694220829),(149,1085472525368942714),(150,153824413177338307760158205280158893522948),(155,8121032745),(160,16980426854),(161,986391133604241542),(168,14610172621787475607558),(172,436900844995321877),(181,792728652710371477),(182,121506639339669),(183,4482848329592682291645980244140082),(190,8117346603139205333137),(195,69825901060137),(196,69823149367323),(197,119988322720104708374110214),(204,1139545959749345443),(205,75565907348601459046580370),(208,508960090515644448),(222,1148555358631321757),(228,69825498636347),(237,17114292394),(239,549493036313698323),(241,499956736397221924),(242,2843658103664536636883136881452894159282348057),(244,6567775044054232301627),(253,549500184615862322),(255,11611119761),(265,11476992167),(266,126455515504802),(275,6789194545579406065808),(278,139104865656952),(282,50583239761940),(283,4612194978517299175441),(293,128655344099495),(295,3837138964855463813125),(296,16617317553994381932070259957719834630),(297,468400752545832995),(303,98531291685284252786163750),(320,105015240040582),(321,1144046812208611536),(322,14295523485),(324,131957436235947),(325,1148555360443162791),(326,1744450649112204177523799582883844),(336,1085464828586475654),(337,97318121750662),(338,1085464828318040198),(343,1085498365838729361),(346,986392784549421203),(354,16644464760),(372,69822948098070),(377,16712130686),(386,139648849649790),(390,104466155389082),(393,4169459613798483959825),(407,671105070465212501),(428,10872832067),(433,8117540287063797284998),(434,13355991186),(435,116009349562502),(440,101166612840476),(443,414377900129853445),(445,11953868503918762827780),(446,1035932926045282406),(447,11953940565911115702281),(448,1671365),(451,179226167279687),(452,179227241021511),(453,179227241136199),(454,1753287),(455,1884359),(456,29319919527919614859747397),(459,21104030036374196861831559249366859815),(461,98531918798011668768522248),(470,68725584339004),(472,14942340130748496445506),(473,218258830065735),(474,112710814679174),(477,8523726907),(478,1117015867454062679),(479,120407396073606),(480,129203489095814),(481,71031402507378471101235346),(482,128657491853447),(485,53332622811168),(490,9408852908468738850976),(494,118761551708308),(497,166072750454586686394062337280739266232343),(502,1053963823134769180),(503,9298212976966775767068),(504,1085496718316232877),(505,2454426607009606120078737112637446),(509,18445188629502782599727253331441336326),(514,831929862612931781365135179792),(515,12396716465226405969936),(516,12396716473473078755344),(520,123159329734800),(521,131955422757008),(528,132503500595360),(529,14647120165776485146642),(533,9408839397116543647830),(534,105015910989958),(535,117661972979867),(537,1121519466746151064),(544,445906946349367316),(559,999917878962077846),(562,75564763609927145485369478),(569,122608030015634),(575,614086269754247217548077826200),(580,572024230268117079),(581,631424986975536369779744325673),(586,563001636575420442),(591,31435650401695414199042065),(601,141574248110181199457729880137267545161732),(611,1148553160681832623),(612,2515323353119827304677773939015700),(632,1135030266232471708),(633,140203907670182),(637,436899747496984607),(642,65798935942198582099328728664627085318),(645,12913153249393756520478),(646,12913288357932669026334),(647,12913288357382577635358),(648,12483231802),(655,1008928926708973726),(656,1144037465621479582),(657,1144036915530088606),(681,250093812170447533423001124868),(685,14295720089),(686,14905446649199623692322),(689,32040223973968166032490512),(705,572019281996062790),(710,4685981958111478079561),(714,3800358068347996520473),(727,47832916869145),(728,1769950940862922756),(737,141574081327815601633653580674026558242820),(746,8052374124126931631161220175904774),(753,508963389520060457),(763,13503521126143666995246),(764,13503584177088541573166),(765,13503584176538450182190),(768,262469585527588075253608267780),(775,76166901865147813826109465),(776,1144046262788374702),(777,1144045712696983726),(784,425883413369146834369548369936),(804,436896994557108244),(814,1148547113099608242),(818,2535605767559735709932242915049516),(837,8523287544604859547673),(839,16980590789),(857,140203706269886),(858,92368037421161),(860,184665178854596613),(862,14499438098204019703812),(864,149741523498488979248837703033949887004678),(865,14647012050793696116740),(866,14794586003383372529668),(867,14794766178158820032578),(868,14610172612439680614406),(869,2150187987981889525463080228667396),(870,15089787958356128956422),(873,2760969),(874,3219725),(875,1148553161084854494),(876,14351918195407746891782),(877,14462598659850004201478),(878,14757800630218742456338),(879,14794640053176776130566),(880,1825629815405912092242252031639556),(881,16712122584),(882,3219733),(883,3252501),(885,38387305919409498479984711),(887,3252503),(889,3350807),(890,3219739),(891,1126004372998037667),(893,3350811),(894,237708063293524588113074192390),(895,215510050996295),(897,3318049),(898,3350817),(899,212947450041573385342862540804),(900,139102516625466),(901,3350821),(902,3186987),(903,95044101796680215532216949965869459878036247456980998),(904,1058448728716058778),(909,1126035161202991282),(911,3219773),(915,3350845),(917,3350847),(918,10872832007),(920,3219781),(921,3252549),(922,959368986084155450),(924,3252551),(926,1076457628526428294),(927,277332120402588647808542720046),(928,14610298737421724516418),(929,463918593730748441),(930,15053020601789300105250),(931,15053020595190753755202),(934,1416249784221313715604778705854924835998793734),(935,30830781559936236193562640),(936,3219805),(937,46734747738132),(938,14499618272979467206722),(940,67793143081153682580200889057141964828),(941,3285357),(946,10872832079),(949,10872832072),(950,94568872820780),(951,2072811),(952,92369849565224),(956,139648849559678),(959,10872832100),(960,89070912028700),(961,15436546150),(965,117658617004118),(969,116559105376340),(971,101166412464273),(972,136350314676344),(974,15436439719),(975,572017632325853267),(978,89070643593240),(980,16980336853),(981,14361993223),(984,123156175143008),(1002,138549337931900),(1005,132503030710406),(1019,1126002723126517919),(1022,1053962173263609884),(1035,8117526748223207784582),(1037,21104030036377521001944073963229544454),(1049,1053962173800874068),(1051,4169459609948582707241),(1052,1053962173263740972),(1062,12483289155),(1063,102265454215226),(1065,4058752127208774099017),(1066,9371806256146506563642),(1073,1466426),(1077,120960574849172),(1078,6899879515820582477958),(1079,131952670646312),(1081,6571802793738510381642197017845764),(1083,1416263395516071695166875080784786096824303620),(1085,135802438246554),(1087,140200283357338),(1089,140200283357354),(1091,8117526774615312072845),(1093,866596112242180292797012377630),(1095,8191327264458147020934),(1097,8043699254927503499411),(1099,9408924947917143515270),(1110,140200551514246),(1112,97318390186118),(1114,2072763),(1116,95668317429894),(1120,797232802361991302),(1122,1148550408479965318),(1124,1148519071861678214),(1126,34636696854536),(1163,2039992),(1164,508960089374457885),(1165,51682885484566),(1166,6644285478),(1167,495453140528119849),(1168,51682885673030),(1169,15089733908562725355524),(1170,101166882168977),(1171,2150158270771006118228631549427716),(1172,1458197),(1173,16980598910),(1174,193138594917351635189179219972),(1175,12752126121),(1176,117110337847449),(1177,463922444504834121),(1178,2089209),(1179,17614096571487847502423012084151386128),(1180,9335047913369357680668),(1181,132503903248544),(1182,1130535463905878190),(1183,563003286043754525),(1184,11342651420),(1185,51682885484569),(1186,3959734294),(1187,495453140527923222),(1188,14295646365),(1189,562997787881611284),(1190,16712122521),(1191,2292174757820739162940200003551238),(1192,9076798002144061595846),(1193,495453140528414761),(1194,12349284424),(1195,572010485164728352),(1196,14161477780),(1197,14295695507),(1198,9076770979996407218326),(1199,136905708183705),(1200,16711999672),(1201,2089213),(1202,139102516387966),(1203,123709488275613),(1204,2150158270771006118235229424582662),(1205,69827176415291),(1206,1507491),(1207,122606016749714),(1208,1335444),(1209,7969952807728494854280),(1210,16175186089),(1211,2056376),(1212,954858789118541908),(1213,1532088),(1214,97318121373740),(1215,95119098560648),(1216,1253523),(1217,12349284499),(1218,27204003916433218269806615),(1219,436895897662758932),(1220,69826371108955),(1221,990912329042010260),(1222,1135009364772757533),(1224,1108004270019068039),(1225,544992186539212836),(1226,401136700218132736694684876804),(1227,68725651243067),(1228,117109935120537),(1229,128657491853384),(1230,102816149774499),(1231,9408384469777471053849),(1232,1053968771273293926),(1233,117110337847453),(1234,1130524467246309524),(1235,572024229395619902),(1236,12550865044),(1238,1008898683628757088),(1239,68725651243059),(1240,8523309078),(1241,69825297104947),(1242,4685752250888431747114),(1243,468414498119122961),(1244,51682885672982),(1245,139653010940059),(1246,801680868598087705),(1247,2069021204715794676776979965050886),(1248,33854018585810625528086574),(1249,1532057),(1250,995382389537726610),(1251,131403183644834),(1252,463910896545333256),(1253,463926290177925156),(1254,409607),(1255,56629009989673),(1256,53328394526728),(1257,67103352950392209443446825),(1258,1143983577336324105),(1259,328785314464317460),(1260,9371513465539636961300),(1261,6979969092),(1262,112711754424477),(1263,1143983581363347525),(1264,2576170576490284032236265043787782),(1265,16174940329),(1266,8117490725474308169876),(1267,328785314934104084),(1268,3578997135614385790996),(1269,454914145604149268),(1270,454911396825079828),(1271,1004356049392238624),(1272,3837377677627759034388),(1273,3726679198787327729684),(1274,3579096243393221804052),(1275,121509793628333),(1276,1139548701212713033),(1277,508960090381426720),(1278,3726625148992582090772),(1279,4169432588350818648072),(1280,16845832340),(1281,139105066270805),(1282,3579051196402905620505),(1283,1458345),(1284,50583374045204),(1285,172882219830605574496700169146098136514566),(1286,16846364856),(1287,47832916967449),(1288,25994524766561119477415952),(1289,544758000333760900841534439432),(1290,544996034964398150),(1291,2039986),(1292,2056441),(1293,572025877857525789),(1294,9372085528807870210174),(1295,463926292795432998),(1296,193138595101796555179694358532),(1297,67626139820052),(1298,563003285440184340),(1299,454910297112125460),(1300,1728660),(1301,3837359656632314044433),(1302,1532052),(1303,1384596),(1304,563017030140657693),(1305,68725986779165),(1306,74961665948361059875356820),(1307,121506505031821),(1308,13745237680136),(1309,47830433693704),(1310,12818202662),(1311,69827377741886),(1312,53332421566534),(1313,16107118697),(1314,837765198806908986),(1315,69827377725500),(1316,990910679707459780),(1317,131949784760365),(1318,16107151405),(1319,3763460089245669244944),(1320,563000536661000252),(1321,126455112474729),(1322,131400163344446),(1323,3837377677628765667349),(1324,50583374045252),(1325,14610330268667235385410),(1326,96768365953177),(1327,12752125985),(1328,140200283340960),(1329,11812470847),(1330,170158465473148278990279285053220085350404),(1331,9408947495606859382950),(1332,140203505017022),(1333,139650796044433),(1334,16174678127),(1335,193132549993065123368197554182),(1336,8191322758108935512214),(1337,1071983719337214118),(1338,7969885235041178214486),(1339,140203907670192),(1340,31435650392684366317953041),(1341,31435797966661147397750805),(1342,2576128491667288936085706539925510),(1343,9335169522662313795704),(1344,17115818627134337308061783499775016966),(1346,1085498366912733360),(1347,1058450378587521197),(1348,995408229403304106),(1349,3959808041),(1350,1148550411634393254),(1351,990910679573217437),(1352,75565981279679744934830142),(1353,468418894219214865),(1354,131949516365865),(1355,468430988847120392),(1356,3726625148994528288776),(1357,47832111562777),(1358,121504424476732),(1359,8523309094),(1360,51682885648409),(1361,51682885672985),(1362,563000536660934676),(1363,60480052568105),(1364,572019281996062758),(1365,563003286043729945),(1366,3763523139640452431888),(1367,16980566236),(1368,468399103009906696),(1369,17281546136574678291929037214469652484),(1370,30527553886274807520329763),(1371,193138594917351632440735694852),(1372,414377899861417989),(1373,7969961829220125499451),(1374,4169401049959085973529),(1375,1117021365079736440),(1376,14610226646838981910546),(1377,139102985896021),(1378,314460346467205027742626217988),(1379,137451705688218),(1380,1053962173263855674),(1381,1139548708125474840),(1382,1507475),(1383,12483108922),(1384,2040024),(1385,9076838485606198132795),(1386,102816686514200),(1387,2576145827663652890332513010057222),(1388,2150098839976533167854894152990724),(1389,2251510887994791519974630409420804),(1390,463918595878494230),(1391,382828510462550021),(1392,139650326044798),(1393,131953744650352),(1394,2150175607069896720337866078683142),(1395,16912646268),(1396,277332120402588623616199491590),(1397,508960090515800137),(1398,55617081528211117194313815),(1399,1507349),(1400,8485961688899289071638),(1401,2056340),(1402,16980344853),(1403,16980344958),(1404,50583239335955),(1405,46730989215763),(1406,3837107435809445978117),(1407,3800295016303744548899),(1408,1582191371074175674986433171587076),(1409,119688268305301608740798530),(1410,436871705521192977),(1411,4169401032363879833612),(1412,2576128492272046993798200480104454),(1413,68725584134173),(1414,16980345051),(1415,56631627399209),(1416,572010484829167686),(1417,572024230469492798),(1418,2576128492272047016320048250077190),(1419,123314344747336099095494722),(1420,463926292661215268),(1421,1080995317913796785),(1422,572019281995743291),(1423,1253524),(1424,436895898602283033),(1425,3837377677628564643848),(1426,18611139252880031170941630281695674372),(1427,2271892346101135253292025345753104),(1428,1677885447),(1429,1080992568060772464),(1430,1286297),(1431,68725987041340),(1432,53332421550100),(1433,572024230469492830),(1434,1053962173263708200),(1435,1384469),(1436,98417566302248),(1437,16980467932),(1438,1212563),(1439,11275501608),(1440,7971237063815741353522026489462790),(1441,21103969166863673719611631572235714566),(1442,69826572148783),(1443,105784551419031454325391380),(1444,302088805383567908729929359381),(1445,69825498406943),(1446,8187830322),(1447,16912474191),(1448,14499438100403311394820),(1449,1926992330709070757955680631570436),(1450,69827175915551),(1451,136127071398036826470888273034426607255556),(1452,572010485097603098),(1453,52232909922324),(1454,427859558866821140),(1455,68725584339012),(1456,172883715394664809134922252139825038114846),(1457,5704802324),(1458,6174711875),(1459,409874299294556180),(1460,982944339723124794798035222532),(1461,1008895386972848156),(1462,31434395815928970195705864),(1463,136347495235608),(1464,3615787041520936583203),(1465,6510207008),(1466,382819713698390024),(1467,118780098020886115820675078),(1468,4169419062158102487081),(1469,42374213577184451777488465662691246237),(1470,2271870063785038429046003174899716),(1471,973046562987099060803037364230),(1472,417813),(1473,2147688455),(1474,468430990793293859),(1475,572010485097603104),(1476,8187830331),(1477,3837251552646923583513),(1478,628911625031406149845175746576),(1479,468400752277372933),(1480,81915763957768),(1481,1148547113099509926),(1482,47830836387860),(1483,837758601132458012),(1484,1393938149156030701489274671420268841783050244),(1485,14462819353826145992710),(1487,12751994929),(1488,184663529318678545),(1490,3837125451857222836232),(1491,314460346467205027742626160644),(1492,56629009915926),(1493,1135035763589218428),(1494,193138595286318047908881178633),(1495,14499649804224978075714),(1496,2576168110887181895000464695066690),(1497,3959676953),(1498,116004651442244),(1500,463918595274252313),(1501,468400752277348360),(1502,4990007617582793113798049062600742),(1503,572024230469525566),(1504,1844859075298320367636),(1505,3837377657284981891077),(1506,132507124498513),(1507,2150185509078721673959301611405318),(1508,67076786634811),(1509,2048763556028991764263686665084934),(1510,15033598048),(1511,16107593840),(1512,16107339888),(1513,140203907219631),(1514,11953940561512800755733),(1515,277330609023899150844961505324),(1516,14905473641656705450000),(1517,53332622319625),(1518,4686022466315714117658),(1519,1148555360108077215),(1520,140203907670230),(1521,56629010063401),(1522,16174620838),(1523,572024226845114394),(1524,468430992672432175),(1525,119687235224564391571881990),(1526,3579082731498989232197),(1527,3837377677625946963973),(1528,138002401026172),(1529,67076786659347),(1530,572010485097562141),(1531,572024224965926932),(1532,3837206520499141795848),(1533,436893148413927445),(1534,572025878663045180),(1535,9076798001593969721415),(1536,572010485097168925),(1537,2072669),(1538,36874525160251198638628890),(1539,463922444504809545),(1540,15973802119),(1541,16980222109),(1542,572025878662840349),(1543,328785314866995220),(1544,9076883580983415718054),(1545,16175186065),(1546,572004985391595545),(1547,277332120402588647808542720049),(1548,16174678097),(1549,970583378695953346030236467206),(1550,1148555360443703471),(1551,10404391531424638001170),(1552,139100973129882),(1553,89070441889820),(1554,563003285104205849),(1555,4612194978516493901849),(1556,128657491853412),(1557,69827377872990),(1558,101166412513432),(1559,140204578537530),(1560,3837359656632179630088),(1561,4685752250888431706147),(1562,436900845800628241),(1563,3726679198787327729689),(1564,1117008714118381652),(1565,139650325954686),(1566,1144042962843959422),(1567,118761551708313),(1568,9371788251645749715070),(1569,16845611161),(1570,9335169522662313492508),(1571,1531925),(1572,12064494896574430781444),(1573,328785314934104086),(1574,14295720093),(1575,77078134763984893653794974),(1576,986392784549593245),(1577,136905372278944),(1578,941309501624582152),(1579,1126029112009703599),(1580,311994743918519630106273644550),(1581,184663529318694929),(1582,436871705521209361),(1583,69827176415279),(1584,1148550411903025342),(1585,563003285440069652),(1586,122608365330557),(1588,1148553161084461231),(1589,2535563674273374356191549455384580),(1590,116004651442196),(1591,6899861494824130789510),(1592,572019281593335899),(1593,2576145827663911216812638955839494),(1594,21103786607843360405955800021114101766),(1595,3837377677625947004933),(1596,1582191375003184548196083315113988),(1597,14295572637),(1598,138555110064248),(1599,12349317273),(1600,1384611),(1601,95668317397126),(1602,1148522371134759059),(1603,2550341651),(1604,1148548761561784510),(1605,27490341003283),(1606,1532073),(1607,14295572633),(1608,463926292795433001),(1609,249),(1610,31435871780660140518457367),(1611,1458329),(1612,9408965512753074127007),(1613,9261373532570748764310),(1614,572025878662717469),(1615,98531291680774055216578568),(1616,12349014074),(1617,136351791128696),(1618,117110539223197),(1619,16980345019),(1620,563003834994483250),(1621,855785096082595993),(1622,14295646361),(1623,1613965),(1624,982954919004692093313122091012),(1625,76473634730983856660488326),(1626,6308945927),(1627,702618172557680668),(1628,117656267792451),(1629,31435650401695414199025681),(1630,436900847076089929),(1632,14462814868921438257198),(1633,114905475416096),(1634,53332622581777),(1635,3579091739247999885385),(1636,423386199232077855),(1637,990910679572709459),(1638,4685981958661636603942),(1639,16644210808),(1640,4464575992130372706340),(1641,314468205850267247214774861862),(1642,1117015867454554199),(1643,94563704807468),(1644,3837377684775725506565),(1645,14499438113598524669956),(1646,12349317204),(1648,2576175538829833475567915760746502),(1649,101165539991580),(1650,507911),(1651,653663775470538107444107870224),(1652,572019279244156969),(1653,69823149514799),(1654,16711852185),(1655,842265492248133660),(1656,18777495616068100017757319070585438214),(1657,10256772556582583205911),(1658,21103786568222931218296436754846187526),(1659,3837377677628564643910),(1660,1466468),(1661,12013862952),(1662,118761685950612),(1663,4501428942933745917978),(1664,4685981954812607651913),(1665,1507386),(1666,116560581828692),(1667,116559575195732),(1668,12349284380),(1669,69823149383711),(1670,1135008272040009852),(1671,990910679707459788),(1672,14295695513),(1673,1008907482473635936),(1674,15033852000),(1675,215511124738119),(1676,193140711459882176623574925321),(1677,139650326012030),(1678,139649319379070),(1679,69825498669118),(1680,20937288280170186288882598133677211652),(1681,454916894383251476),(1682,3579091706258489786385),(1683,1144045712696983723),(1684,2271870063785038429046003443376148),(1685,3800470659438259503139),(1686,98417834737708),(1687,6899838970221339934748),(1688,1080952981548081264),(1689,702584083737419785),(1690,954864286542528661),(1691,8892402597002851614752),(1692,4464440855001540362265),(1693,1134996176539451420),(1694,842255050645798940),(1695,138550814146618),(1696,101161244467268),(1697,828748103544905813),(1698,277332120255001184419984195630),(1699,10404346509174138716187),(1700,60480119693379),(1701,12349227108),(1702,963864881210269719),(1703,594277716676922830830563393648),(1704,468429889335484424),(1706,139103321940125),(1707,140202833797307),(1708,954860988007645330),(1709,47832917041177),(1710,7969822190145430036630),(1711,756636626188566556),(1712,314473947989597450677443067924),(1713,14499438113597450928132),(1714,4464620998986635198472),(1715,17114833116),(1716,8117409653534122811532),(1717,57181517660167),(1718,959355791273533464),(1719,14295695517),(1720,118761551495316),(1721,12013813860),(1722,1010196855490175707513763627053),(1723,120960776315028),(1725,102815948316756),(1726,3837377671030823256069),(1727,463910896545333273),(1728,51683154124822),(1729,959367886572584988),(1730,1135024216435081340),(1731,21103969159436033373218885481657401350),(1732,9187451444438664528022),(1733,1008923425392205920),(1735,1108014715043799218),(1736,15053106163583673712685),(1737,436900847076057105),(1738,1117009816449097848),(1739,572010484828979225),(1740,69521130536906402029600793),(1741,69824827318297),(1742,2535578530158751421427133264134188),(1743,255039224581520290294152691716),(1744,89070643503128),(1745,101165539213340),(1746,101165337886748),(1747,92919000678428),(1748,1139548709065424996),(1749,17282012691426659095524608977703845892),(1750,97858682560520),(1751,562997787881611289),(1752,97858682560534),(1753,123160269340827),(1754,9298154421375527026716),(1755,50583642480660),(1756,436896998315237401),(1757,123153691705389),(1758,463910897015136281),(1759,973051398690409051113929097220),(1760,990878240020267153),(1762,6494037635399284924550),(1763,1144003376331268222),(1765,94566389522476),(1766,139104999973077),(1767,3837251568591855362053),(1768,116556622078036),(1769,16711614590),(1770,1135024762163240983),(1771,959369536510197788),(1772,1135024214622830650),(1773,549493033964576787),(1774,4464575990481239482406),(1775,9408839397119966290074),(1776,36573732614434585961635865),(1777,140203236311206),(1778,14295720083),(1779,21103725730898245409430911948840632326),(1780,572019281995571222),(1781,30831076779917153740898320),(1782,959369535167889432),(1783,61662227405365096003903635),(1785,990909026748571788),(1786,572010484829044758),(1787,77078097879507242145243314),(1788,18777495598732707710884511605890203654),(1789,4169432557562143842312),(1790,4169432591649152032809),(1791,65893467774011899062222994),(1792,252568180981036273154440478736),(1793,1130529963998928998),(1794,1148555909125472358),(1795,66497819940297229514932358),(1796,1148555359906619582),(1797,17044376592404)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2295020,get4 s2295020 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2295020 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x184c042808b03a9 0xc9e15683530c4e 0x126633184031035 0x142631383370c25) (w 0x126448182ad064e 0x327460085011086 0xfd416381e51212 0x28cc555853310be)) (q (w 0x1edc40381b1097a 0x241c17588251102 0x1f9406288ef0282 0xf1c1dc878305da) (w 0x14261a385088be7 0x184e1dc83f50505 0x1aee2f982ad13b9 0x96c10f820512d1))) (q (q (w 0x1aec42182590b92 0x1edc5238533036a 0xbac41288bb1102 0x3144778141120e) (w 0xf1c3c182ed0fca 0x23540758a3484b7 0xf5c529825b096a 0x13e4309828307b2)) (q (w 0x50448382eb0a02 0x241417680c511de 0x17cc1dc878305de 0x35a43ed425b9212) (w 0x18941ec83db0696 0x179442f83b90506 0x96c51f8c2b0656 0x24242f987830f72)))) (q (q (q (w 0x17a12dc141120e 0x28a02fc9030ba6 0x6d4582804b0042 0x2b5c49383fb1bf2) (w 0x3c410084f90bd2 0x26c454f8a3f0d42 0x198c5d98a8b0656 0x8402f885e8043)) (q (w 0x1edc484825b1206 0xbac41288bb1102 0x3144778141120e 0xf1c3c182ed0fca) (w 0x313a12dc5f30296 0x21fc6fb82890272 0xa0e16388830676 0xae407584e713c9))) (q (q (w 0x2a8c045808311aa 0x2c6c35984f50a3e 0x3dc57881a706a6 0x2ecc1dc82eb11c6) (w 0x96c30a828310be 0x1f9406283b70be6 0x2772141c78305da 0x96c3dc851d1162)) (q (w 0x99a141c2830be6 0x1aca15cc2891636 0x19c15c825b0506 0x96e1dc85f30c2a) (w 0x19c12d834704d5 0x210a12dc5f30f06 0x504483825b0ba6 0x241c2ec88f884b7))))) (q (q (q (q (w 0x1aec42142838282 0x96e12d89030506 0x238c551894911a9 0x1abc70484f50c7e) (w 0x1e0c17687e518c2 0x96c4d085ff1c0a 0xae61a386248507 0x96c4d085ff0506)) (q (w 0xc646ba42838f06 0x24c6e286cd1086 0xd1c456833f067a 0x22ec44087b90f6e) (w 0x22e22f9c85f0cd2 0x23522ffc35317a6 0x146c18c8ddf00ea 0xab43ed88430276))) (q (q (w 0x1ee414185f30bfe 0x217c5458bb30cd2 0x3144778141120e 0xbac41282ed0fca) (w 0xc64181413b8f06 0x1f6c0d288430246 0x1ee4312834b055a 0x13d42f282b90cd2)) (q (w 0x26c451f86a101de 0x1e0c09d89090656 0x241c42f8669057a 0x1744010413b8282) (w 0x2a2c5d985f28043 0x4ec48180211212 0x23bc0a0890710be 0x1f941758825018a)))) (q (q (q (w 0x220445d878305da 0x14644d041a58f6e 0x381432884c70d62 0x238c07b8af08507) (w 0x1ee40d388b90506 0x844848bb304b6 0x241c42f813b1206 0x209406288ef0282)) (q (w 0x1e0c17687e505d6 0x6943db88811176 0x2c6c28d86b28507 0x29044a744c79342) (w 0x17ec41b861f149e 0x3dc62e86cd0efa 0x238c3288c988a33 0x22c426385ab0a32))) (q (q (w 0x69414183530522 0x210c01089091c0a 0x4ec48185a50ba6 0x1edc42f8bb31516) (w 0x209445d88810f72 0x23bc0a0890705d6 0x241417687e5018a 0x8612d878305de)) (q (w 0x1f6c42185d31205 0xc3c4d081390486 0x1ee41a38c510622 0xb1c0a089070f06) (w 0x4ee12d80211c06 0x179467086251205 0x28fc35084f90a02 0xcec21689090126)))))) (q (q (q (q (q (w 0x22e41a9832506fa 0x22043dc87b718ae 0x3144778141120e 0x96c0108e03058e) (w 0x189402f41a58276 0x4fc0de83151a4e 0x380c09d81a51342 0x241c0a58021058e)) (q (w 0xc9a010c25b0282 0xf3424c89030a12 0x1a6464e85011086 0x217c55588810f6e) (w 0x6c429983f51466 0x23bc40384bd0fca 0x7941fb88a080bf 0x2684242805f1212))) (q (q (w 0x2aac25e81b10a66 0x1f944038a3310be 0x16e4359405f91de 0x189a09dc8830676) (w 0x240c192834714aa 0xf341218499061e 0x327427c85011086 0x17c09d89090cc6)) (q (w 0x13d41fa82c71c06 0x28cc555853310be 0x8440381b1097a 0x1edc0a0890704b6) (w 0x23bc17588251102 0x1e0c17687e5018a 0x14cc0da86cc8043 0x14041fd873f0972)))) (q (q (q (w 0x17e2fb877d09f2 0x33a2062c66f12d5 0xa64127413b8662 0x6962618aa48283) (w 0x11220dec2ad0bfd 0x99a0f2c42508da 0x22e4637823d02ce 0xd5c15b842c84b7)) (q (w 0xaac216426786a2 0x187a141c35706a2 0x30d40d58ad71bce 0x340427e84bb0a62) (w 0xc420d5c3fd17ea 0xc5600982cd12de 0xc3c18682cf12dd 0x1abc3588315138e))) (q (q (w 0x3ac0b943158d02 0xdf660487b8864f 0x126607482ed0239 0xec5048a750a5d) (w 0x3243c084b7007e 0x47c08e81a7038a 0x1ec401c803b05da 0x4400784990f26)) (q (w 0x3d40d6810c823b 0x2a8c07b89f48933 0x14263208692898f 0x115c20a800b0891) (w 0x4343c089790a4e 0x3c07b8649098e 0x22404380810022 0xc9443d4519894a))))) (q (q (q (q (w 0x291431d8a910a37 0x21c0408089018a 0x17fe65387c48be7 0x314522851b147e) (w 0x257432887c91376 0x13d404480870102 0x146e01f803b08be 0x1f142848aaf1321)) (q (w 0x1ec428d8793096a 0x146e2528011001e 0x13f4309c6b10ef1 0x25e4224841508ae) (w 0x204008800f096a 0x17fc2528089010e 0x1294008800f0f62 0x21c28f83250f5a))) (q (q (w 0x213c4d886128d77 0x146406480f70d76 0xc9400787b10f5a 0x368428d80870a3e) (w 0x1f12309c011023a 0x1aee3c984b50d26 0x32425286131316 0x368428d87ad0a32)) (q (w 0x4400787b1023a 0x1f1427e8a028c27 0x26943c984b51546 0x1afe2528011001e) (w 0x3c3d884b50bfd 0x30822ffc4a50022 0x12f40a387c50676 0x25e406d898b0296)))) (q (q (q (w 0x6c36286e90bfe 0x149c3bc8a450222 0x365c15f82c1057a 0x1e6c0178a0f1286) (w 0x129404480870102 0x1ec43d680c901ee 0x1aea2ffc011001e 0x17fc309863d0892)) (q (w 0x1eb428c80c90d7e 0x3c3d884a50a36 0x1466008811d1b42 0x248c6c88721063d) (w 0xafc15e89af0d86 0x146e3cd87a3005e 0x8417582090f1d 0x1ac431f864f05a6))) (q (q (w 0xb8c17285ff864a 0x1de406680d50a36 0x1f1228dc011001e 0x13dc3bc851b12c6) (w 0x282455184f509fa 0x146400787b11b72 0x4408e8da101ee 0x51c4e2898a8a37)) (q (w 0x2914431833b0622 0x204007814b1466 0x1e3a309c089010e 0xaec1728209145e) (w 0xf145c9802105ae 0x1e046bb84e709aa 0xf44b187c50c26 0x3dc00787b1007e))))))) (q (q (q (q (q (q (w 0x25e4008811d1b42 0x20404480870a36 0xf142d583fa8c27 0x122424d84e70ade) (w 0xc443c0844905ca 0x105431b862f083a 0x291443183250362 0xcc44ab852b08ae)) (q (w 0x7246cb8df50666 0xbc30987c909fa 0x146400787b10f36 0x4408e8da101ee) (w 0x224043851b12f2 0x125c0b9449b8102 0x118a28dc9bb0a42 0x21c28d86511452))) (q (q (w 0x14bc0d88781034e 0xfc01d845f09ea 0x1ec408e8da10a32 0x126c3d6800f0022) (w 0x2824005878088c7 0x324008800f0c92 0x30463687928937 0x4401d800f12ba)) (q (w 0x17ca060c0c9007e 0x26ec290843d092e 0x1e04328800b0f92 0x13d429781b10182) (w 0x32424d87ad08be 0x1ec4043803f0076 0x4408e8da1001e 0x2bcc23140c18a32)))) (q (q (q (w 0x6d469240c18182 0x118e2cb861e823b 0xb9413c8209149d 0xef224dc0f7141e) (w 0x29c21dec0c10cae 0x1ac65282d308e6 0xec007897f05d6 0x20401f803d0072)) (q (w 0x44218800b084a 0x37cc1ef8a3480d7 0x5221efc0eb09ce 0x21c0078173145a) (w 0x2a9c010451981d6 0x2e4c2e5877b0bf2 0x13d428d807f018a 0x18fc43184671516))) (q (q (w 0xf43d1802f0076 0x25242d58087007e 0x3ac3d684250f6a 0xf1428c84e90f8a) (w 0x1ac3c781ad036a 0x120c1ef83bd0f5a 0x1ec40d887810182 0x69c0088da1001e)) (q (w 0x29c416b406b8cae 0x13540b9849d07bf 0x120c21280eb00d6 0xec0d381b10f02) (w 0x3c3d88657007e 0x1eb40088da10182 0xe0451a406b877a 0xf461643818cae))))) (q (q (q (q (w 0x3244f3878f05d6 0xedc3d0806b0702 0x8821c0c0111b42 0x14469c89c90e9e) (w 0x111424b83de876f 0x109401f803b0702 0xe061de87ad0182 0xf7a28cc051152d)) (q (w 0x1294222852f09ea 0x304212803f0076 0x3c3d883bd0f5a 0x299c3de451b8022) (w 0x119c27a85210342 0xfc01e803b0ca6 0x4400787b1010e 0x2a0424545f3884a))) (q (q (w 0x218c3c78bb31516 0x3ac4a48a2f0c86 0x1f1455584a90f02 0x14c41e583ff1ace) (w 0x119c27a85210a5e 0x1e6c3d1802f0076 0x3c3d88087007e 0x17cc01084250022)) (q (w 0xbac4f3878e8917 0x18fc16b82d10192 0x17cc01085910916 0x1ac0088da10a36) (w 0xe041de87ad0f42 0xe06328846680d7 0x120a245ca030d21 0x1ae060865700d6)))) (q (q (q (w 0x30432b84310905 0x17ce62687808a37 0x2652309cb8100d5 0x11c02686a10bea) (w 0x3c086811305b6 0xb0415f86310022 0x1aec0d885f28d77 0x1e8432980210c26)) (q (w 0x146c4bc842508ce 0xfc01d84f50a02 0x446d0800f0f62 0xaf452283bd0f5a) (w 0x21c040808900d6 0x43c02387a08a37 0x3442f989788c27 0x4744ca861301aa))) (q (q (w 0x317c351833305b6 0x368400787b10a36 0xb0415f86310022 0x22403582bd148a) (w 0x120a28dc0870102 0xaec06086570e36 0x1a041de87ad0ca2 0x44007851b0ef2)) (q (w 0x22403582bd148a 0x2c7a035c0870102 0x120e03583bd81d2 0x26610f80990441) (w 0xec07282ed0231 0x1e0428dc1c50072 0x17ce008800f00d6 0x105420b83810f59)))))) (q (q (q (q (q (w 0x119a1c0c03f0076 0x1aa309c6511452 0x195c66a406b992e 0x1de2060c4830182) (w 0x119c27a80c512c6 0x44007803f0076 0x120c06087ac8907 0x19144318a330f8a)) (q (w 0x1ec42f9806b0c7e 0x213a035c011001e 0x2b0c65380c19362 0x36bc21e87c5094a) (w 0x4400780f701a6 0xd141a84483882e 0x1f145618699194e 0x21c21e894b094a))) (q (q (w 0x46406484170112 0x74401c803b05da 0x466241878700d6 0x29643d0836f0f69) (w 0x195c23f4483894a 0x13d4228843100d6 0x72c0088da11546 0x4643c0851b0906)) (q (w 0x466035800f0022 0x2ae2209c3db0825 0x1d7436187550982 0x3c45a385b70ebe) (w 0xeec06289b51866 0x1e8c017832b1362 0x2d9c5d982bd0f36 0x1e3a23fc31701a6)))) (q (q (q (w 0x1d844bf86df1742 0x11fc13d8b470eda 0x34c5d987a1153e 0xbc008800f1b42) (w 0x149401e80390f46 0x1f1424580c50776 0x11fe035811900f2 0x13d423f847108bd)) (q (w 0x1e43e2848b018a 0x1eb4035803f0076 0xbb408f447f8232 0xe401d847103a2) (w 0x3c0a58d588907 0x120c23f88630862 0x11fe03581190f5a 0x1ad40288bf913ad))) (q (q (w 0xd4414882eb0f1e 0x1eb42418da106a6 0x443c081cb0232 0x11fc0358a3f001e) (w 0x17ce27a87a10a37 0xa441598dbd0f1d 0x17043aa46b586a6 0x17440c78b470eba)) (q (w 0x1e8c35a87bd1626 0x2d6c03585250f36 0x271c49d86108d77 0x19042c0830f0b72) (w 0x1aec3dc865308ce 0x1f142f987a10a36 0xec52288631aaa 0x21c040803f007a))))) (q (q (q (q (w 0x1eb42418da10112 0x443c081cb0232 0x1e6c6b08699001e 0x11fc03585250f46) (w 0x27c1b5839a8a37 0x1342db81130eaa 0x1b7c09887a10612 0x1d743b087390dea)) (q (w 0x3c45ad827b0ebe 0x31419583bb168e 0xaf45d989b1153e 0x1e8c3cd8d61005e) (w 0xdf22dcc06b0a4a 0xe6c1b587550be2 0x1e8c0268113013e 0x1e842f28b5b0f36))) (q (q (w 0xdf63af87390eba 0x44c13d804719b5 0x1c141be81b90dbe 0x2d1c3ae87610ece) (w 0x1e6c6b086a1005e 0x1ac3d085250f46 0xc943e28a3f17ee 0x16e4522851b1aaa)) (q (w 0x2043cd87a31ac2 0x36842928089010e 0x1ac08c87ad0906 0x3c008847f0f02) (w 0x2dec20983d48373 0x191432084a502ea 0x10ac233843d0292 0x144c3288d570702)))) (q (q (q (w 0xfc01d81b90ef2 0x4643d680870102 0x11fc3c0806b0396 0x184a0dcc00f0022) (w 0xec00787790a26 0xdf63d6803f0022 0xe0601f803d14e5 0x8458e86b50f79)) (q (w 0xeec2f287a10702 0x3c42783450656 0x1a6404480870022 0x6e4064837d145a) (w 0x3c23f87810396 0x1eb400884831b42 0x21ea08cc06b0232 0x1f140628a4510aa))) (q (q (w 0x13d44b787c91b9a 0x264422f863b0ca2 0x3c4b3842508d2 0x25e4035803f0076) (w 0x20404480870232 0x102c15686268373 0x9240108b330f7a 0x16ec3428581078a)) (q (w 0x44186887b0622 0xdf6044803f007a 0x72c00588871be5 0x1a0c0a383c509ba) (w 0x4400786410942 0x204044808712f2 0x18dc028849a8703 0x115c22d8c5b0222)))))))) (q (q (q (q (q (q (q (w 0x69c0e88da101ee 0x19521cdc06b0022 0x51c21386471812 0x17941be8381189a) (w 0x291443188550d3e 0x3c3e480c50cc6 0x4644bc806b0cae 0x6e40408089010e)) (q (w 0x251c07a8da086fb 0x8242c981d10736 0xa243c780211276 0x1acc4bf864f0bca) (w 0xf0c4b782490d62 0x1a0419d81db10fe 0xf401c8a4510c6 0x1eb404480870102))) (q (q (w 0x443c0806b0372 0x267c3d04249801e 0x1eb400881d11b42 0x1e3a1c0c06b0372) (w 0xbb41758da10e86 0xc94507439b8022 0xe6c09083511b42 0x25e401c80110702)) (q (w 0x20404480870232 0xe0603581b90f5a 0x4860e882ed0241 0x2a343de85cb0f69) (w 0xe0401f803d0f72 0xdf412482bd0703 0x37cc657844c8493 0x92426e81cb0016)))) (q (q (q (w 0x368407b8457082a 0x21c08c89790242 0xe403580810112 0x9260dc87ad0022) (w 0xaf44d883810ef1 0x6e43d680f7001e 0x4644bc81211b42 0xe40408089010e)) (q (w 0x4421bec06b0022 0x275c028838182ae 0x2f943d0878f0787 0x3dc01e85d30f7a) (w 0x4644bc81211b42 0x1ac0408089010e 0x6e43d680110072 0x2eb413e8572878b))) (q (q (w 0x8242c98ba90c6a 0x26fc0878b950736 0xbc4bd8a2d0192 0x368407b879b0f46) (w 0x21c08c89790242 0x4403580810112 0x25fc3c781b90f5a 0xbe3b68039007a)) (q (w 0x44007868d078a 0x204044837d148a 0xc74017439b810e 0x2040448a450736) (w 0x443c0837d010e 0x1cac3b3402f801e 0x63c13c850d066a 0x198c2478a0f05ca))))) (q (q (q (q (w 0x14941be802f0c62 0x25e40908da101ee 0x20404480870232 0x1eb4008803900d6) (w 0x2912017c2490372 0x4644bc802f189a 0x9e60408089010e 0xb943bc867f0bfd)) (q (w 0xaf44d88149141e 0x2c0b9827905fa 0x13d401784dd0396 0x368407b800f0492) (w 0x21c08c89790242 0xe403580810112 0xbe0dc87ad0022 0x373465380c11255))) (q (q (w 0x3dc01787c509b6 0x4400781211b42 0x4644bc806b0072 0x1eb40408089010e) (w 0x12b46db402f8372 0x3061928be280d7 0x382208cc2c710fd 0x8aa090c33b0d02)) (q (w 0xe401787c105f2 0xbbc3e0403d807a 0x15a432a4149805e 0x8ae4b080208373) (w 0x82124c569071d 0x15e401042798c06 0xe3e2bf802086fb 0x821cdc57b0041)))) (q (q (q (w 0x160401043c58afa 0x8562b4821487ab 0x82209c5690f39 0x194c010442b8c96) (w 0x11fe327802088bf 0x82241c5fd0041 0x183401044a18c12 0x14363028020895b)) (q (w 0x82108c2110041 0x29dc0104115822a 0x15e65ef80208a37 0x822bdcc110041) (w 0x2f8401043f187e2 0x15fe53480208afb 0x822c0c68b0041 0x15a46cc45b995a6))) (q (q (w 0x13ce27980208b77 0x822f9cde30041 0x15a414440218cba 0xbe01787c08513) (w 0x2bbc21f456995a2 0x5243bf836f0bfb 0x1e2c4bc876b082e 0x3c2b4846f08ea)) (q (w 0x22404380810022 0x10cc0174081805e 0x2060a481030102 0xbc17a8917005d) (w 0x3c00880810f4a 0xec2358d888103 0xf1201fc02f007e 0xbec4b940878bca)))))) (q (q (q (q (q (w 0xbc01c803b08f2 0x2ee4177822a8073 0xbc3b880390f4a 0x44040803f0f16) (w 0x44007876b001e 0xcf4359400f807a 0x13d435340118c0e 0xf543c584670bca)) (q (w 0x273c50781fd01de 0xd9c1b28a9f1362 0x3c337832b057a 0xe61758356805f) (w 0xee2808b550a5d 0x249a01ecdd111ad 0xfe63b806b15f2 0x43a040c4e90d2d))) (q (q (w 0x2265d080511566 0x285a0a4c3871709 0xa2423f42f5858e 0x24600780908513) (w 0x119217dc00f0859 0x3c3ed442d801e 0x1196007873c8867 0x225a150c00f0541)) (q (w 0x3c4564467801e 0xa06007828088f3 0xed22b4c00f111d 0x3c43643b5801e) (w 0xd9e00783668bff 0xefa1e0c00f0781 0x3c45843bf801e 0x50e00781428c07)))) (q (q (q (w 0x32152c00f0549 0x3c45c400d801e 0xd8e00783628c0b 0x2312304c00f1181) (w 0x3c464460d801e 0xa8e00782a28c27 0x32ca318c00f1905 0x3c40b464b801e)) (q (w 0x45e00781168c9f 0x31ba329c00f1575 0x3c7034655801e 0x6f600781bc8cbb) (w 0x99a12dc00f04b5 0x3c1414267801e 0x904046819a801f 0x379400c419b8026))) (q (q (w 0x88412b82228507 0x1a2e4c0801884af 0x3c08b81bf0c05 0x79607481e48d4f) (w 0x242079c0f3021d 0x100455646b5847a 0x1afe0fe83d48d77 0x2882374c2fb0621)) (q (w 0x1c06089810f035e 0x1ec202bc057023d 0x2dac0a580ed12b6 0xbac6408a2f1a26) (w 0xf12382c2eb159a 0x9e4356471b8ade 0x1cae34888f48e43 0xcac330863b0b71))))) (q (q (q (q (w 0x19d447b872f830e 0x1c14410867b10b6 0x10ca395c72b11ea 0x3454168473d837e) (w 0x4e432e474385de 0x17fe2ff860304c2 0x197623f82790d5d 0xc1a3a7c60508cd)) (q (w 0x17741f1476384aa 0xcac50d89b1075a 0x1da633182bd0632 0xcec4e782bd10b5) (w 0x73423c477d864a 0x32a20e6c60d069e 0xbac4d1460d857a 0xb2417582d48f07))) (q (q (w 0x1e1e1088be485ab 0x1e2e3958dbb107d 0xc56634874f0629 0x1754111804b0d91) (w 0x370421681728e9f 0x96e12d878a885b 0x24ba3c7c3db0821 0x1d0c479479b8552)) (q (w 0x1e3e053878e8f3b 0xdac1d686650d19 0x21e444e8a5106de 0x1cac3c5824d1166) (w 0xbb40e6436b8c2a 0x130c1b541cd855a 0x29921b5c8d10e56 0x2cc44e89eb01ae)))) (q (q (q (w 0x22cc43c87af0f62 0x26b44ce88ed1042 0x130c3a188f30e0a 0xab418d885b11a2) (w 0xdae3c5872b06d6 0x97e101873704bd 0x17141b7803f0eaa 0x10f4319806b0886)) (q (w 0x24ec5e98604807f 0xab41b588030efa 0x199638288210f16 0x37ba3a1c9dd0f15) (w 0x23403287b105f6 0x4fc276477d8f16 0x1d0c3be817102f2 0x23412d82c716d6))) (q (q (w 0xab4401872b0d0e 0x216a12dc78b06d6 0x199447b825b030e 0x1c3a332c7051042) (w 0x23b42eb83970922 0xcac51f8a9f1516 0x93445988790f5e 0x1f8438288210f16)) (q (w 0x96c42d86690cca 0x31dc02e43978e56 0x24c15e88ed135a 0x23dc1a9832508f2) (w 0x20844598879072e 0x1e2c3f082ad0e0a 0xe5e468825b10b6 0x12463c582ad17a5))))))) (q (q (q (q (q (q (w 0x2b7c4f380cd14c9 0x18e417f86a08e1f 0x291c2e2855f0bee 0x2e643ba8439086e) (w 0x167c0668b4916ee 0x44a17fc6690bae 0x20844598879174e 0xbfc47644378e0a)) (q (w 0x124447b8adf086e 0xe5c0d3860504da 0x208445988790f5e 0x200c30a872b0e0a) (w 0x19941b588d10fc2 0x96e3ce825b10b6 0xdac40180e51799 0x172c476425b84b6))) (q (q (w 0x1cac12d88f105ff 0xbfe17f872a84b7 0x7d42ca8be90e01 0x75c02885190412) (w 0x3a46c588030fc2 0x22cc43c80c901d6 0x1c14410858904b6 0xdae44e88ed0aa2)) (q (w 0x16542f282910c49 0xbfc4788209154e 0x2274382882111da 0x11b467e43978fc2) (w 0x20841cb8c9111be 0xdac44e88ed0e0a 0xe4c587436b84b6 0x1e2a1cbc9931392)))) (q (q (q (w 0x10de17f88f1055a 0x10dc313878f04d5 0xdac17f88f104f2 0xcac0f4436b8f16) (w 0x362c68a866903d3 0x96c07588030636 0xdac47b44378e56 0x26746c5436b886e)) (q (w 0x23c412d878b055a 0x96e1b5885b05fe 0x1a8434f833114f9 0x96e12d8bcc85ff) (w 0x2faa1b5c32b0b71 0x15c221bcb731606 0x18cc21cc3e707d6 0x15442c384388923))) (q (q (w 0x16a4028839e8a33 0x5c00a87648b73 0x19d434f88ca8ccb 0xfae1f483eb0cc2) (w 0x1ba430381211b65 0x1a0460e863f038e 0x119c0e586050022 0x72e0e5825a88cf)) (q (w 0x96a23ac47504b5 0x136c12d446f88de 0x11de23b825a89b7 0x96a29ac53504b5) (w 0x137412d44e389c6 0x137e26f825a89bb 0x96a270c4e104b5 0x102c12d44d989b2))))) (q (q (q (q (w 0x144e289825a8817 0x96a28bc51704b5 0x14dc12d45158a2a 0x14e629c825a8a6f) (w 0x96a29ec53d04b5 0x151412d440f881e 0x14fe29f825a8a8b 0x96a2a1c54304b5)) (q (w 0x11a412d447188e2 0x14ee29d825a88d3 0x96a0e8c1d104b5 0x133412d45418a82) (w 0x133e267825a899b 0x96a268c4d104b5 0x70412d41c38386 0x74e0e9825a8383))) (q (q (w 0x96a0e7c1cf04b5 0x151c12d454f8a9e 0x15262a4825a8a8f 0x96a2a5c54b04b5) (w 0x1494278425b8a9a 0x147e292851e89e3 0x1042290c5250a41 0x149423e44118a4a)) (q (w 0x1206292848088fb 0x13ba276c52509d9 0x14940ea44ef8a4a 0x11ee292847a83ab) (w 0x13a292c4db1271 0x163c6fe404f8b4e 0xc5619d83148a9b 0x342a2d3c1ef1569)))) (q (q (q (w 0x19a426447058302 0x9460d882508993 0x1a5a395c4db0d25 0xb2c3b2474389be) (w 0x1df6177896d05a2 0x33da1f5c3eb0d21 0x1e2e1f383e50b3a 0x16441f48491180d)) (q (w 0x10e23c7c8af0923 0x144c36b44398aa2 0x2bc2a3479d8ca2 0xfac5a747a18a92) (w 0x199416480208f47 0x38c26c84cd0eca 0x231a010c44b088e 0x22fc45b83eb0b96))) (q (q (w 0x861b480208ecb 0xfac08a8b4f1195 0x22bc44a838d0922 0x1d9423a84691186) (w 0x105401088ca8923 0xf9422a8b4f0732 0x861f583e907ce 0x151a3d6c40f08f1)) (q (w 0x10e23d7c40b09b2 0x18f41ee44398b0a 0x2b4446147b181d2 0x24412288828f6b) (w 0xb240758193028a 0x11243d084a30026 0x109c266854906c6 0x19443c740138cfe)))))) (q (q (q (q (q (w 0x4c33286d708fe 0x1ed43d787a31196 0x4e44a87650922 0x51646184750f69) (w 0x22dc44a84390041 0x3dc22d4021915e 0x8423b87d90327 0x861f483e7115e)) (q (w 0x8428987a31195 0x167444a40138026 0x51445b80130043 0x109422a88ae8027) (w 0x1fec075844d082a 0xf9429584a5097a 0x231c00983e907ce 0xda44ed401387d6))) (q (q (w 0x4e45b80210026 0x4c461846b0dc5 0x4c4af88c28043 0xfa41f38192828b) (w 0x840a288af0fb2 0x10ac28c85628043 0x1ec03988950042 0xeac1d483a300fa)) (q (w 0x22aa009c0131186 0x1df446180130f16 0x852009c895116e 0xcf417580ab12da) (w 0x131c264402188f2 0x282421f855f0c72 0x1ce00982bd082e 0xf4c34b8b991091)))) (q (q (q (w 0x20c43c8843f0836 0x1ee00984a50b3e 0x1f631a82dd0ae9 0x2882055c40b0a9d) (w 0x4c56241458026 0x8560098b008327 0x1d0216ec0130d91 0x4c55b43a38026)) (q (w 0xeae00986d88753 0x1b6a03fc01300fd 0x4c36f43e58026 0xfa600986cc87cf) (w 0x1d521f5c0130e8d 0x4c363442b8026 0xec600983b08873 0x2eba21fc013126d))) (q (q (w 0x4c5eb446b8026 0x128e00989688923 0x2d5a263c0131735 0x4c02e44c98026) (w 0x146600986fc80bb 0x4b20a8c01302a1 0x4c360412d8026 0x158e00986008abf)) (q (w 0x24b21f1c01307c5 0x4c50546018026 0x1b060098c1a8ccb 0x2f1a363c013162d) (w 0x4c5d646c98026 0x1b5e0098a6e8d9b 0x27822a9c0130aa5 0x4c6b046d98026))))) (q (q (q (q (w 0x1b7e0098d188db7 0x36aa371c0131b3d 0x4c49346fd8026 0x1d1e0098b988e83) (w 0x3672259c0130965 0x4c5e547558026 0x1df60098b268ecb 0x31e23c5c0131bcd)) (q (w 0x4c6fc478f8026 0x1ed60098a5a8f47 0xfca3dbc01318d5 0x4c12843f38026) (w 0x226009808884a3 0x17a0d5c0130355 0x4c380405f8026 0x1da600987688e03))) (q (q (w 0xfa3a7c0130e9d 0x4c387403f8026 0x1c3e04b85188027 0x1ee61bd87330745) (w 0xd4a390c47f0e41 0x23723dec1d3056e 0x57a3e0c48b12ca 0x30f20afc1270196)) (q (w 0x46a3e2c4d9099a 0x20ca08dc0e905da 0x10b23e4c6830d0a 0x1a4a216c685027e) (w 0x71c0be47d98a4a 0xf4c2d6849082fb 0x10b403887928fb7 0x1c604682c70016)))) (q (q (q (w 0xec43a0855d1bb5 0xd3c0e982fa885b 0xa94314455d801e 0x9940e186b4854b) (w 0x144c35846b58f7a 0x11e435947e18ca2 0xa1e14380908fcb 0x443fdc53d0c4d)) (q (w 0xab40e180910c0e 0x15442c385709007 0x8ac44c838511a6 0xbbc32c864d119e) (w 0x1fdc21948078bca 0x18ec31f8267069e 0x8ac1048c14902f 0x24d446e805b0fba))) (q (q (w 0x196432688cf0c2a 0x366c3ee422b85de 0x185440b885700b6 0x1934467893511ba) (w 0x151240bc2ef0cb2 0xacc3148c5308fa 0x201c32f822b103a 0x1964326861500b6)) (q (w 0x2bc314405b85de 0x215c17d8267056e 0xbbc403881700b6 0x8ae207862680b7) (w 0x341223ec1cb06a5 0xa5c0a2480785da 0x165455881f10526 0x205e10480511afe))))))))) (q (q (q (q (q (q (q (q (w 0x206e51981bd0ffd 0xab410f81f31075 0x2a9c2f286250522 0x2364104859311a6) (w 0x1a4446d482180b6 0x30c0388146904b 0x12740ce8a2d02da 0x236c33d88248187)) (q (w 0x5b651f88dc828f 0x30c08c8c6511b9 0x6ec0058170906f 0xf2278c52109e2) (w 0x14e41a9883f855a 0x1a1c08c83e109e2 0xb1c18887c90d0a 0x20dc061830d0482))) (q (q (w 0x275c70043e1828e 0x3dc1988ba11bd2 0x235c06488cf02da 0x1f7416b817b0a2a) (w 0xd4c1768603055a 0x46446e84f5001e 0x1e6c40e80c3058e 0x1c43ff8147106e)) (q (w 0x74c048416d87c2 0x8f40b684f18386 0x30c0a38837061a 0xbb455587dc82db) (w 0x5b42908197001e 0x1a141f080710ffe 0x4640a388370622 0x1c606184f5058e)))) (q (q (q (w 0x2362061c2a10c4d 0xa24359416d85ea 0xcec34086b1061e 0x251a144c071058e) (w 0x1f74104859301ee 0x1c843cd81cd103a 0x1acc2f2816d0512 0xcec3588651119e)) (q (w 0x1a9a038c0710d02 0xf40a3416d85da 0x103c2f280c28513 0xc9419c82fb0d42) (w 0x6c42f28d368543 0xab419282a10d42 0x14cc600877c85eb 0xa8425e82f487c3))) (q (q (w 0x306429942f58cc6 0xd4c0d384bd0a43 0x1f746bd87ff05ea 0x1c446e814702da) (w 0xd4c35a8289055a 0x1c446e814705ea 0xa24156816d0fba 0x1e4a038cd7b0ffe)) (q (w 0xab44fb41479302 0x9940ca828682db 0x189a143c26b014a 0x11e44e7840f04f2) (w 0x1ef44014289864a 0x18aa17ac2ad06a6 0x144c22e46a7881e 0x180c23c834e88bb))))) (q (q (q (q (w 0x1a4235ac1c303a6 0x2c69a47939432 0xbbc4b682d9028e 0x51e4e7881c8017) (w 0x146c2f286a111b9 0x19a446b82ad0c4a 0x1f266e8807110ae 0x19fc31383db1065)) (q (w 0x9ac01e865d04f2 0xcac46e883f0afe 0x1c442b87c9064a 0xbd640d82f487b7) (w 0xa1c21082eb028d 0xf6c0388857057a 0x61c46e4147855a 0x215c3cd881d05ea))) (q (q (w 0x51a17ac3db00e2 0x2c2a0a3c2f5064a 0x51c01e42f58636 0x51e1c6837c807b) (w 0x19dc33c816d1065 0xf446d86910d2e 0x2d146388cf082db 0x201c3ee81b11696)) (q (w 0x1ffc0b688d70b7e 0x20cc46984eb09be 0x19dc33c84a51256 0xf446d86970d22) (w 0x1e9c438807110ae 0xf42e7883a807b 0xa8a038c8d711a6 0xbac1a783510386)))) (q (q (q (w 0x49c094874082db 0xa8c0e98356824f 0x115a1bec33f08f2 0x341c3ee43db8ac6) (w 0x1edc5728c068f93 0x200e64988d88f6f 0x96a277c4ef03a1 0x1b8a1ecc54907b2)) (q (w 0x215c0ea82bd0126 0xc944bd8195005a 0xe466e834f0ffe 0xacc01e883b10e2) (w 0x1c4410881d05d6 0x20ea40dc7dd11a6 0x20de469803d0bb2 0x19dc33c87431065))) (q (q (w 0x20dc46d883f8d22 0x208440e8d071036 0x75240dc89900e2 0xe466e834f032a) (w 0x1df4299482185d6 0x29e40d883e0906f 0x302c3ff8d390b8e 0x19dc2528833078e)) (q (w 0x258c348869711ba 0x7cc2cf861510e2 0x20fc01e883b11a6 0x2c46c807111b6) (w 0xf8633c86908017 0x236a005c8db0016 0x2c243c5484387c2 0x1ffc2f281250b8e)))))) (q (q (q (q (q (w 0x20cc1e38c0b150a 0x1a5c46e88570cee 0x210c4b188b50d22 0x2c1488293052e) (w 0x20ec3d38871107e 0x236c4698071007a 0x18a413c83448017 0x21404180af12f6)) (q (w 0xacc4108039069e 0x2074038881b05d6 0x236c41f81030016 0x171c094873e8017) (w 0xaf418186a11516 0x1ffc40e83170656 0x20cc1e38c0b1a0e 0x24ac33b867910ae))) (q (q (w 0x1f7441286610cf6 0xf441d88710016 0x206c46980710c2a 0x1764469400b91b6) (w 0x2e01e883b0016 0xf60dd833906a5 0xd52038c2fb061d 0x214a010c2b30042)) (q (w 0x10c11240838b22 0xbc44c140438536 0xce623b83dc824b 0x1d021eec42b1981) (w 0x35c52b859183de 0x10ec22184190836 0x7bc09381609037 0x171c2c8482184ba)))) (q (q (q (w 0x106c3a045918bb6 0x20ce1758ae0904b 0x12942618ac31229 0x203a41fc0d30886) (w 0x34743f6883f1066 0x30ea419c90113be 0x20cc46e82eb12b6 0x20fe6e381709067)) (q (w 0x1802421c92b0d21 0xa6c100814516ea 0x27441128221052a 0x2cc424c843e90a7) (w 0x1d4e20d80cd0ea6 0xf9242ac04b1bf5 0x7b414a814516fe 0x31dc4e888530446))) (q (q (w 0x1b32429c59b10aa 0xb94173852f031e 0x12ce083810b0966 0x2cc469184990f45) (w 0x8742df87530966 0x166c42a8c77052a 0x2de417344b390a6 0x2cc425381070876)) (q (w 0x215416e812d0832 0x7b464386c310a6 0x166c63b84b3043e 0x166e0fa8afc8967) (w 0x90c3bc82b51879 0xad604689dd04ca 0x20fa3a9c08d1881 0xbec15a830d04c2))))) (q (q (q (q (w 0x1d4c32a808d03fe 0x6a43008220856b 0x58c0b080d10216 0x7b415f8b7082c3) (w 0x336232ac6c30aa6 0x110606b83790882 0x80411d827505c1 0x1d04389865503c2)) (q (w 0x17142eb83b10746 0x3c410086bc83c3 0x8ee2d88d6305c2 0x32c08881a90c01) (w 0x9d610087010752 0xb740a287390291 0x24020a4c0f701ea 0x136c57b470183da))) (q (q (w 0x16942cd89008ea7 0x51438082208ef3 0x224414a829b0ef2 0x1c0645480510b4a) (w 0x1d823bcc8331059 0x142c2f4883f8872 0xcac06283bb141e 0x1a82429c2bd1766)) (q (w 0x25c28c8ad70662 0x3dc5ca810d021e 0x43a42dc7890fea 0x2012387c10d0e1e) (w 0x25b46c1485f8b96 0x21e607183b490db 0xd5243fc4fd1989 0x21fc24f488183a2)))) (q (q (q (w 0x95c14e449f89fa 0x16b42fb42578446 0x1dec36c84891107 0x1b5c03f81a10796) (w 0x13f407b82df093e 0x1e243fa83f30b52 0x21a443c3310666 0xb94043c48903fa)) (q (w 0x221c22b86370c5e 0x1e243fa83f309fa 0x10a443c451071a 0x1b643a0873f0056) (w 0xfec29583a1079e 0xb8413d82010dbe 0x19b433580fb01f2 0x269c48d86a51366))) (q (q (w 0x1fd42d483f3110e 0x14aa07dc4fd0f12 0xe0c38d43cf813e 0x1794170845503fa) (w 0x269c35289b30c5e 0x344440e43fb89fa 0x1e9464087cc8e37 0x2b543e8488781d2)) (q (w 0x1f32447cda70f96 0x1f4244acc8d1386 0x22544098857191e 0x10bc44382d6912f) (w 0xb1c6108647018e 0xcac44b40c78cf6 0x15b4244442f87f6 0x31c42e456d8c5a))))))) (q (q (q (q (q (q (w 0xb7c2b68cd30b0a 0x13f44dc8b1105b6 0x6e41fd832b064a 0x105c34c865708a2) (w 0x325466940c7885e 0x18cc2b684548373 0x6e4172442f89fa 0x18dc16d84568373)) (q (w 0x164c21781b905b7 0x13f406388878412 0x15bc24440c787f6 0x115c22d82e50c5e) (w 0x13f406380f705b6 0xe0c04340c787f6 0x115c22d82e50c5e 0xfec27e80f705b6))) (q (q (w 0x132c2974087818e 0x21fc65d48978dae 0x2ac435e489989fa 0xa7610e829d03e2) (w 0x37d420f82df19ce 0x131c27e8a4f1bd6 0xcc41d587150d9e 0x14a40ad46cf8666)) (q (w 0x18c1cc816382c6 0x114c129837f0642 0xb9435e80d90caa 0x1cc436a86df003a) (w 0x4d420b871f0dca 0x36620f86f5083a 0x8c1d0832102c5 0x180401581f1004e)))) (q (q (q (w 0x16dc44b80d90446 0xa7409a85f7074e 0x105c20f841d0912 0x1bd416e84fd0c5e) (w 0xeac38a87510e3e 0x1b6206cc07f0ef6 0x14c431c86d70976 0x1af41ca81dd0a56)) (q (w 0xb7c14e8b8f0446 0x36422b845501f2 0x131c1d587150d9e 0x32e419883330656) (w 0x13f416d8cb508a2 0x14c40d984ca81b3 0x56c26541638a56 0xe9c0b1809f0a5e))) (q (q (w 0xe2439c87770bee 0x9c01183211862 0x1af409a802b03e2 0x2f6c37a871f0ea2) (w 0x1d6401589228047 0x30d46c98c31074e 0x1cdc3ba83890bee 0x107c20e84890046)) (q (w 0x26e422b845b0c5e 0x127c5ed82df0402 0xcc4199832b01b2 0x21c063868707f6) (w 0x13f465a84511972 0x37ac1e98cbc8047 0x220c244862f0db2 0x8c44c807f0ef6))))) (q (q (q (q (w 0x31c1fd83310666 0x13f465a84511972 0x37ac1e98d008047 0xcc4199862f0db2) (w 0x32d42288cb907f6 0x1b5c0d040d989fa 0x32d42288cb90356 0x12ec36b413589fa)) (q (w 0x2b5c4a783cb0a56 0x29043cf81ab8bd2 0x32e409a8a4f1bd6 0x4d627e8cb508a2) (w 0x107421c875702c5 0x26e422b85ad07a6 0x100c16f861f0a56 0x8c09a849f0536))) (q (q (w 0xfec198833309fa 0x32e404380c70d0e 0x22d4567402388a2 0x8e01183fb0656) (w 0x213a063c3cf0a5d 0x1f4464082eb1306 0xbac3e641359026 0x225409a416385da)) (q (w 0x21c1fd832b026b 0xe446f540238046 0x21e06384170876 0x6ce1fd84fd110d) (w 0x16b41fb8cff0945 0x303461a852b029e 0x198c27e84bd127e 0x3dc6c084a2829f)))) (q (q (q (w 0x14ac2d686d707ee 0xccc27e852f018e 0x2a190c3fb0662 0xf6a1bfc4b5189a) (w 0x2eec07b83d3049e 0x20ac3f5884900a2 0xd4417682910bfe 0xc941bf8353191a)) (q (w 0x12942d1802307f6 0x13f40d081a7196a 0xe4664687ee86ff 0x2d0a1bfc37f01f6) (w 0x12a425c87d1036a 0xdfc432835105da 0xfec199832b064a 0x32d42288cb90046))) (q (q (w 0x17a427e81a1034e 0xdfe1fd869b1a02 0xbb431c84811995 0x2ec465280eb0b66) (w 0x12d425484b90016 0x6cc16d8321094a 0x13f42288c8d104e 0x1eec48683fb0d36)) (q (w 0x195c1bf8809110a 0xcac1bf88610046 0x30ac486437f87f6 0x187c43f80d8874f) (w 0x16342d183fd0912 0x8c27e837f074e 0xdfe1768caa81b3 0x10cc1bf8aa10fd5)))))) (q (q (q (q (q (w 0x203416383110272 0x30ac330862f10ca 0x8c19284fd0912 0xd321bfc3fb0656) (w 0x351431c43a78566 0x12e42248415180e 0xcc419084a50952 0x32d42288cb90d36)) (q (w 0x376427e83fb05b6 0x1854011832b01d6 0xbb424080d906fe 0xf3e1fd865708a2) (w 0x107c1d080290c01 0x47422b82e50a52 0x14407b810f0222 0x20743ee83210b52))) (q (q (w 0x32d42288cb90666 0xf6e27e83fb05b6 0x21a07dc0fb0fdd 0x2a8c49987eb096a) (w 0xbac07d83cf07b6 0xfec19884fd05da 0x3ee06c837f0046 0xc8425a8d0507b5)) (q (w 0x32e407d80d906fe 0xc8627e8cb508a2 0x1fac07781c51ab9 0xc8446d8aa31372) (w 0x11ec07d802309fa 0x1faa190c4510cae 0x2bb466e8aa3096a 0xc841d382b3038a)))) (q (q (q (w 0x1a6c011832509fa 0x3ec1fd80d906fe 0x3ec6d180fb1ade 0xb6206cc3fb0656) (w 0x25b416882c70e6a 0x53e0a78c2a81f7 0x3ee1fd832b01f5 0xcc419984fd029d)) (q (w 0x236c43887a707f6 0x3ee06c802301f6 0x32d42288cb9029d 0x6c4625414f89fa) (w 0xbac3f5882b01ee 0xcc4199814f05da 0x53e06c802307f6 0x13f407d84b7198d))) (q (q (w 0x219206cc14f01b2 0x1b6431c40fb991a 0x31c295856d0792 0x12dc49080870876) (w 0x32e41988333082e 0xfec16d8cb508a2 0x15bc0dc408789fa 0xccc527842f0ad6)) (q (w 0x53e27e82db0662 0x29040d583cd080d 0x114465c80d9029e 0x1d2429781b10a56) (w 0x32d419880c70756 0x6ae1fd833309fa 0x21943f5855b11b5 0x14bc0d881ab1856))))) (q (q (q (q (w 0x8c1fd832b09fa 0x19243f541ab810e 0x38020dcc0c901d2 0x20ac07b81b3023a) (w 0xb4c17682eb0fd6 0x219446d82c70372 0x13f404381ab097a 0xfec19883330656)) (q (w 0x126a043c0d90046 0x3dc08e845b05b6 0x1e0c176882b0fd6 0x203446d82c7194a) (w 0x53c22d41ab90ca 0x47627e80f7023a 0xe2439b85ad0855 0xe8a0d9c2e50ade))) (q (q (w 0x16cc1c481b98e72 0x6cc22986390ada 0x53c06384b90952 0x114465c866301b2) (w 0x13f461583fb05b6 0x1f446f687dc829f 0x30ac08e82ed0367 0x8c06c80870356)) (q (w 0x13f41fd832b0666 0x1f4465287ca823b 0xb1c49843218fba 0xdfe63f87f30ffe) (w 0xc8407b814f1be9 0x13f40d5811d06fe 0x8c1fd83330656 0x1faa06cc08701b2)))) (q (q (q (w 0x53c08ec80d165a 0x2a8c04380231242 0x115a043c4fd01b2 0x338a06cc41f01f2) (w 0x32043c040f985da 0x53e17689830fde 0x3dc4d888b50fe5 0x37aa0d5c0f90f96)) (q (w 0x1074281813b1bd2 0x216c3f7804b00a2 0x28b40648a07021e 0x198c3f982c70ba2) (w 0x442190c0f71362 0xd4c3f781a71a66 0x202415082ad02da 0x26c433187f30642))) (q (q (w 0x6ac406808701ee 0x4420d5c0f90f96 0xa4c14b82a18a32 0xb9a190cd3900a2) (w 0x2f0436682190662 0xc8416b80c9021e 0x1fe402881110e0a 0x6ac3f88a070fde)) (q (w 0xb1c3c487f5010e 0x1f2c07b89b10fe6 0x4fc19340f981f2 0xbec207854b0a46) (w 0x13740e5803d06a6 0x10cc09c8326807b 0xf626e81cb007a 0x3ac1428b3d0c9d)))))))) (q (q (q (q (q (q (w 0x182c04841ab89ba 0x15243d086ad032a 0xd9a10cc6510a26 0x70404843218852) (w 0x194422e41c1839e 0x147a0e7c469084a 0x103c2a74327892e 0xdfe278835486cf)) (q (w 0xbac4b68d95145d 0x3dc21143899052 0xbbc42340bd817a 0xe9c20b85fc874f) (w 0x20ec66b846f107a 0xe9c32f884708ea 0x286442343a7908e 0x25dc34843c98d22))) (q (q (w 0xf6e4ad876c879f 0x32821fdcaef18c5 0x212442382ef1466 0xbbc1b883a70792) (w 0x25b41ed43a7908e 0xf6e27288388793 0x189a20ac4691491 0x105e35485170866)) (q (w 0x108e00884f10a95 0xe820a3c469028d 0x10ca214c3d1079a 0x335c221442f8386) (w 0xd44217834e88a7 0x11562d48b8a885f 0x8d222ec43306a5 0x17144204235897e)))) (q (q (q (w 0x1a84199850a88df 0x1e41b8447b8d3e 0x2044175897b105e 0x130c6d7803e86e3) (w 0x119c18a87f108fe 0xe9c2cf88310f22 0x144c13c87e4807f 0x20f45538093160a)) (q (w 0x2a2c03985f90946 0xfc4178bb300f2 0x21141d8877b0f22 0x20c46e584911096) (w 0x1ea01fc371046a 0x167c5f7845319ae 0x20c411a8491074e 0x3dc5ca870e80e7))) (q (q (w 0x20d203dc0871b5e 0x17ac30b838b0b72 0x2c142634371874e 0x1ec1b886a108f6) (w 0x10ac3c880730276 0x10e43b083a30e72 0xfc3318831046a 0x82c54f4073874e)) (q (w 0x6c40da831f0d82 0xde420d8b7d0e82 0x318c51284b500ea 0xec4392842b0f22) (w 0x1244039803f0cc6 0xfe11a88311b96 0xbac3f881cb06ad 0xfc66b84430986))))) (q (q (q (q (w 0x1cc4088dcb12fa 0xd5a01fc46f00d6 0x25f466b8c6303a2 0xfe01f87cf05ee) (w 0x335c513841b0e8d 0x20442cf8bef106a 0x1ac11a8491007e 0xfe1d388310f22)) (q (w 0xfa039c59312a5 0x20ba01fcdcb08de 0x10cc531407b945a 0xdc630987f08417) (w 0x1a24229cbf30e8d 0x119e25f855119b2 0x882237c2c11915 0x1d1a00dc01b004e))) (q (q (w 0x34b2240c41b0bae 0x32416b84898592 0x10d431c403f807e 0x20f44cf87ce886b) (w 0x125e1d3846908ee 0xe3224dc99f1079 0x9e435981150a26 0x127e2668838822b)) (q (w 0xfcc40844bb89b2 0xe9c418879105e2 0x7041b3809085e3 0x32442bc84f30516) (w 0x191431e89991022 0x20f423b89a50892 0x1eda0e0c0e903ca 0x26dc2d685d7003a)))) (q (q (q (w 0x11341b48567073a 0x83c106857112b2 0x154450f838505e2 0x20c43c881c10afa) (w 0x167442481e5107a 0x70607483a71082 0x212c04384771aed 0x79441e80e90382)) (q (w 0x269439541c1874e 0x359c425428b88ee 0xe9c145808705e3 0x3a40e081e5107a) (w 0x2694347844e8383 0x20f4011847701d2 0x8e17883a703ca 0x211401185cb1091))) (q (q (w 0x1882011c8410382 0x4441d087050802 0xe9c2d180510276 0x275c20a8d4c8383) (w 0xb1c503881113d2 0x21aa0f2c0230f9e 0x2ab20f2c1e50192 0xe841cc804d0ade)) (q (w 0x9ec2ce85ad162a 0xbc617588108517 0x9b4023804d0289 0x69c278810d0226) (w 0xf5c0eb80c90a9e 0x10541b184491a1e 0x1f3c418842508d2 0x2b743c343678046)))))) (q (q (q (q (w 0x38c3b681d70ac6 0x204402380f70f22 0x356c417444f80a2 0x17943318d868997) (w 0x9b400886271096 0xd5c278853b0a8a 0xbac16a895906c6 0x2114418879112fa)) (q (w 0x134408844f09e7 0x171401187cf00a2 0x21042e588450bae 0xd9c41e86971092) (w 0x14640688274889f 0xaf45d98a8b05ca 0x1ec13ac111021e 0x20c43c884f31022))) (q (q (w 0x113c08780c90bae 0x17141b3883d01ee 0x21042e580230f9e 0x1fc203dc6971092) (w 0x44403d81af0356 0xd9c41e80f7089e 0x20ba03dc0230f9e 0x17cc18a81fd128a)) (q (w 0xe34425899f08fe 0x1f3c228808701ee 0xdc21b3c3a70046 0x444425805105e2) (w 0x166c6df42f19362 0x30c450883b707ca 0x31ec4088051073a 0x10cc13682f101e2)))) (q (w 0x5e40d381bb0c0a 0x3ac2268369195e 0x1e445d98a330fe2 0x1f3c420859d1062) (w 0x1a5c42483a70046 0xbc61b3883d084a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,66498742336049359281422377),(2,66498742336049359281397801),(5,1736788),(6,140200081989792),(7,102816686645408),(8,140203907596463),(9,20771297054827670590681597109736775686),(10,128657491853459),(11,128657491853475),(12,131952268165232),(13,468396903785209861),(16,9408924946268480077927),(17,8117526753721100869676),(18,18611159562527035880692046929577803789),(22,3726571090403085459461),(23,74354915308974944683368473),(28,11812544672),(29,572024229395660831),(30,76775681840059911394009184),(31,94566389293100),(33,4169432557562009624581),(39,508946892819054609),(41,5354813648654648176182131672875017),(42,9740205152083120300036),(43,65288783422205408773849233),(44,10201727113),(45,136905372631124),(46,19949563645109044401799172),(47,1416267479901598589648196869684263702346539014),(48,184661330094096389),(53,68725584338964),(55,1085496716772638895),(56,1126002723126591632),(57,544996034964373545),(58,563017030140862524),(60,68725181472797),(61,8117526753717275664428),(62,468430990793400343),(63,1823983139865886726),(64,16980287645),(65,4464607518428148457545),(67,69827109331031),(68,2109551357974445804882193966858244),(70,102815948365981),(71,508960090381066257),(72,11678236816),(76,468396903785332753),(84,10805747849),(85,8892321554207039815776),(88,132507124768913),(94,14647120164676905934871),(95,53332488216599),(96,105010273148969),(97,1085498366040055966),(98,8523595835),(99,53332622934033),(108,6308945939),(121,391826912818913288),(124,702631368979046428),(125,138549807513658),(126,10256777042040805589010),(128,4169459613795195428873),(138,1148550408882143328),(139,102816686669977),(140,17114292378),(141,972894628239057046),(142,138546786828312),(144,140203706212539),(146,11342651539),(147,2150123604822501335320604474130436),(149,1085472525368942714),(150,18777394186686804703651223359893585924),(154,3892641816),(155,8121032745),(157,69826572050473),(160,4169432559761368489989),(161,120409073926299),(162,19948973277232295430979588),(163,9076870060287720210528),(164,141574579910053045044782404648479039209476),(167,85772174950428),(168,1783460091014545414),(172,436900844995321877),(175,27807507726155288311701523),(176,1159763985201967320038151547521072586272407564),(177,12415467544),(181,792728652710371477),(182,12752068704),(183,4482848329592682291645980244140082),(190,990887036314615953),(195,69825901060137),(196,69823149367323),(197,119988322720104708374110214),(201,38385830008717125638815748),(204,1139545959749345443),(205,9224353924389826568355),(208,508960090515644448),(210,562996686692261908),(213,14295474272),(217,684593326741225496),(220,1472735358306844738),(222,1148550408882725021),(224,1918036969293525025643614303051578727286906902),(225,10805829728),(228,69825498636347),(229,10805813344),(230,140203907195033),(231,1148536116775272544),(232,10805780576),(233,10805715040),(234,5940563246247708852321),(237,17114292394),(239,549493036313698323),(240,20771236180358435820247388327593951236),(241,499956736397221924),(242,544757999817427744546529574941),(244,6567775046807037902907),(253,549500184615862322),(255,11611119761),(261,132501889859647),(264,92919941062758),(265,11476992167),(266,163421989345381918547571277828),(268,631424986570230479845169029216),(275,6789194545579406065808),(277,1085498363892342880),(278,139104865656952),(282,68725181620244),(283,4612194978517299175441),(285,118779397026600764638806020),(292,1630311),(293,128655344099495),(295,3837138964855463813125),(296,247617327481424532669510918150),(297,468400752545832995),(299,6166129849513229754007018300112904),(301,999917878492004448),(303,970576426671518795110937862179),(307,132503702012064),(314,1947274747868914615827133703979014),(316,140203907735654),(320,12819243169),(321,1080981021107961968),(322,14295523485),(323,105015173030049),(324,77077913191360430185267241),(325,95043736309765795020097452175766601430592905858457606),(326,1744450649112204177523799582883844),(334,4382510233480744783493838322721027626377543686),(336,1947225221502151393064159774048262),(337,11879653534),(338,1085498366040023198),(343,1085498365838729361),(346,1144017121300422782),(348,132507124621497),(354,16644464760),(362,11342733460),(365,51682885492787),(366,1783450743219552262),(372,69822948098070),(376,596753597714719744973376806956),(377,16712130686),(378,68725584125981),(381,12819325072),(383,2576168110282718917629258481401862),(386,139648849649790),(390,104466155389082),(393,4169459613798483959825),(394,1148553161084461228),(400,14295916706),(403,1004424227301081185),(407,671105070465212501),(412,959382179619700832),(428,10872832067),(433,990910679573217442),(434,13355991186),(437,1107955335509622843),(443,414377900129853445),(445,11953868503918762827780),(446,1148522920689344608),(447,855785096082735200),(448,3431225015844542259208),(451,179226167279687),(452,136353737015336),(453,179227241136199),(454,1753287),(455,135253219131494),(456,102814806507548),(459,4464575992129567137828),(461,135255903486054),(465,1783483732595408962),(467,11543707692),(468,19948788832309556472315908),(469,1751925545827958790),(470,68725584339004),(472,1824016129241743426),(473,218258830065735),(474,13758644370),(475,20106683019793384624309872410663002128),(477,8523726907),(478,1745049),(479,14698168466),(480,15771910290),(481,3431423183024709378070),(482,130855172620390),(484,117110337798188),(485,53332622811168),(487,2072760),(490,1108016363505762406),(492,999917878290677856),(493,76473192162267170082226220),(494,311994743918519654298616873006),(495,8191322758108935274644),(496,2072795),(497,20272552540771131247189169644515852311),(498,1765436344710070278),(499,1805968741356404742),(500,1841997538375368710),(501,1837526928123854914),(502,1053963823134769180),(503,9298212976966775767068),(504,1085496715363328102),(505,299612622925977306830674927622),(509,828731057423163460),(514,831929862612931781365135179792),(515,12396716465226405969936),(516,12396716473473078755344),(517,132505178579040),(519,132505178087520),(520,114912656490593),(521,11476983911),(522,990910129817288800),(523,9408970013604459446368),(528,132503500595360),(529,9408924967162623950944),(532,57179772624904),(533,1769972933713297474),(534,1360489753783627899612408929167579705587580932),(535,132503903338592),(537,16174686366),(538,4501446957881608257557),(539,8032143720095996018362022384369670),(540,1806001730732261442),(543,2150158272886626212480041504374800),(544,31435797966661145585754117),(553,1393962649985234075551967863123984768374456324),(554,4464440851153048338457),(558,132503903142046),(559,16577650790),(561,4464621033075522535472),(562,131403519107230),(563,20771297059784267189056922913023008774),(564,119311441764448),(565,1769976782742306882),(567,2550308883),(568,119311441272928),(569,122608030015634),(570,136903762026592),(571,119311307055200),(572,17114325136),(573,105785695238774409134817366),(574,104465417085024),(575,17114783846),(576,20771297054827670959625499527681720324),(577,132507192090726),(580,12013895724),(581,16979574869),(584,33853834109362689177829420),(586,563001636575420442),(587,631415012120345684998749757484),(588,53328394526740),(589,631414103913118276400145858585),(591,70730314867715268701585452),(592,140203773485158),(593,262470491963644309505084358662),(598,140203772993638),(601,18777394204017965253664563806349762566),(605,8634071639123250905132),(611,1765480877145587718),(612,16617074130405028361817667588107321348),(613,6862963462388777844761),(614,121510733455456),(615,139103053766752),(616,121510732996704),(620,121510330736736),(621,139103053717600),(622,121510330343520),(623,139103053652064),(624,121509793472608),(625,139103053258848),(630,9298154428528259072097),(631,66801195268999681261404313),(632,11678261344),(637,436899747496984607),(642,65798935942198582099328728664627085318),(644,16980345043),(646,132507191599206),(647,12913288357382577635358),(648,12483231802),(649,140202699579488),(650,122609976205408),(651,140202699120736),(652,29015916919841163728519174),(653,140203907219558),(655,1004422578033639521),(656,1085464273729847328),(658,1139532208202743836),(666,122610379333728),(667,122610379268192),(668,122610378874976),(669,122610110439520),(670,122609573568608),(671,121510599204960),(672,121510598811744),(673,121510061940832),(675,999920078052524128),(676,999920078052130912),(677,999920077515260000),(678,508963387439702057),(679,990910679237263456),(681,30529029805961730265759748),(685,14295720089),(686,842274297200615520),(687,18278994567686642974684595030203695110),(692,999917878962176150),(701,9076883580981200863334),(703,140203504681062),(704,7305482666422590488601),(705,572019281996062790),(712,250091091201761044741119590404),(714,3800358068347996520473),(717,3837377653436489867269),(723,3726508042758155214883),(727,47832916869145),(728,1769950940862922756),(732,4464472393944773500953),(733,64683287197444554772152345),(737,141574081327815601633653580674026558242820),(746,8052374124126931631161220175904774),(753,508963389520060457),(765,13503584176538450182190),(768,19948788832312304915841028),(769,11879686302),(770,11678261405),(772,97318457319579),(774,68726054076475),(775,76166901865147813826109465),(776,1144046262788374702),(792,11678261401),(804,436896994557108244),(805,9335160489622052815001),(807,990909026882715794),(809,972895731105914939),(814,1148555360107741286),(818,21103786600415719469222205375257903110),(837,131952268222576),(851,132502963495008),(857,140203706269886),(858,1148519071660384352),(860,184665178854596613),(861,279805279660100927555956490270),(862,14499438098204019703812),(863,1108016363505238055),(865,14647012050793696116740),(866,14794586003383372529668),(867,15053020599040051159106),(868,262473817026188621641226010630),(869,2150187987981889525463080228667396),(870,19949157798725024617799689),(873,2760969),(874,3219725),(875,13903864545800483934175238),(876,314473947251642101741538902022),(877,38387933104198906747781140),(878,14757800630218742456338),(880,1825629815405912092242252031639556),(881,31132275104545097275015172),(883,3252501),(884,1126002723126460560),(885,38387305919409498479984711),(887,3252503),(889,3350807),(890,3219739),(891,1126004372998037667),(893,3350811),(894,2109620689871344523598971118075908),(895,215510050996295),(896,5152044036791599431713991579344919),(897,3318049),(899,212947450041573385342862540804),(900,139102516625466),(901,3350821),(902,3186987),(903,237698391296649339973652348934),(904,1058448728716058778),(909,828754700681248808),(911,3219773),(912,1148555360108003430),(915,3350845),(917,139104999874656),(918,10872832007),(919,137997232594985),(920,3219781),(921,3252549),(922,959368986084155450),(924,3252551),(926,132503030735001),(927,277332120402588647808542720046),(928,262470491963644302907209203716),(929,16980222048),(930,15053020601789300105250),(931,170158465473148278385631907805168402481156),(934,1416249784221313715604778705854924835998793734),(935,141568431743745191417538003266524261007366),(937,139102516133984),(938,309518863544769460622623997996),(941,3285357),(945,36874451373274903800487962),(946,250093207523047748132936032262),(948,4686035991409321271341),(949,10872832072),(951,2072811),(952,92369849565224),(956,17046683688),(958,277330608654923735874344075280),(959,10872832100),(960,89070912028700),(963,132502493880422),(965,2576138394884965890809283632824326),(967,163425918354255128197714804740),(969,2072825),(971,101166412464273),(972,136350314676344),(973,12752101545),(974,1148550411902967904),(977,2292174755704602402217194485432326),(978,89070643593240),(980,16980336853),(981,14361993223),(982,1148550410157940832),(983,8892330561406831796320),(984,135804183290009),(986,1783487581624418370),(988,262470492258837264976979705860),(990,132503903019104),(992,139654956556414),(994,9371999953267587006560),(996,116559574630424),(1002,138549337931900),(1004,1139548151121346588),(1005,33854018576805076480311340),(1008,1148555358362910816),(1019,1126002723126517919),(1021,8892402622846677033056),(1022,1053962173263609884),(1025,14228062292),(1027,14228332628),(1035,257522660704736070959030804503),(1037,144297005587174289043343684023242564280326),(1040,9683574660186297661220975304873291996140981501956),(1042,2150158272886884602024854072377348),(1049,17047036030),(1051,18611342116594985533689393480256978960),(1052,1053962173263740972),(1055,1580821749363736642),(1057,2072702),(1062,12483289155),(1063,102265454215226),(1065,314470925675070931003131781145),(1066,4169432557562143907857),(1071,85770296500252),(1073,1466426),(1077,120960574849172),(1078,117110337667100),(1079,131952670646312),(1081,6571802793738510381642197017845764),(1083,1416263395516071695166875080784786096824303620),(1084,117111747002517),(1085,135802438246554),(1088,855785096082563168),(1093,866596112242180292797012377630),(1095,828755244061261848),(1097,8043699254927503499411),(1114,2072763),(1126,34636696854536),(1164,508960089374457885),(1165,51682885484566),(1166,6644285478),(1167,495453140528119849),(1169,15089733908562725355524),(1170,101166882168977),(1172,1458197),(1173,16980598910),(1181,132503903248544),(1182,1130535463905878190),(1183,563003286043754525),(1184,11342651420),(1187,495453140527923222),(1188,14295646365),(1190,16712122521),(1191,2292174757820739162940200003551238),(1192,9076798002144061595846),(1193,495453140528414761),(1194,12349284424),(1197,14295695507),(1198,9076770979996407218326),(1201,2089213),(1206,1507491),(1208,1335444),(1210,16175186089),(1211,2056376),(1213,1532088),(1214,97318121373740),(1215,95119098560648),(1216,1253523),(1217,12349284499),(1218,27204003916433218269806615),(1219,436895897662758932),(1220,69826371108955),(1222,1135009364772757533),(1225,544992186539212836),(1226,401136700218132736694684876804),(1227,68725651243067),(1229,128657491853384),(1230,102816149774499),(1231,9408384469777471053849),(1236,12550865044),(1240,8523309078),(1242,4685752250888431747114),(1243,468414498119122961),(1246,801680868598087705),(1248,33854018585810625528086574),(1249,1532057),(1251,131403183644834),(1253,463926290177925156),(1254,409607),(1255,56629009989673),(1256,53328394526728),(1257,67103352950392209443446825),(1258,1143983577336324105),(1259,328785314464317460),(1260,9371513465539636961300),(1265,16174940329),(1267,328785314934104084),(1268,3578997135614385790996),(1269,454914145604149268),(1270,454911396825079828),(1271,1004356049392238624),(1272,3837377677627759034388),(1273,3726679198787327729684),(1275,121509793628333),(1276,1139548701212713033),(1277,508960090381426720),(1278,3726625148992582090772),(1279,4169432588350818648072),(1280,16845832340),(1281,139105066270805),(1282,3579051196402905620505),(1283,1458345),(1284,50583374045204),(1286,16846364856),(1287,47832916967449),(1289,544758000333760900841534439432),(1290,544996034964398150),(1291,2039986),(1293,572025877857525789),(1294,9372085528807870210174),(1295,463926292795432998),(1297,67626139820052),(1298,563003285440184340),(1299,454910297112125460),(1300,1728660),(1301,3837359656632314044433),(1302,1532052),(1303,1384596),(1304,563017030140657693),(1305,68725986779165),(1307,121506505031821),(1308,13745237680136),(1309,47830433693704),(1310,12818202662),(1311,69827377741886),(1313,16107118697),(1315,69827377725500),(1317,131949784760365),(1318,16107151405),(1323,3837377677628765667349),(1326,96768365953177),(1327,12752125985),(1328,140200283340960),(1333,139650796044433),(1334,16174678127),(1340,31435650392684366317953041),(1341,31435797966661147397750805),(1342,2576128491667288936085706539925510),(1343,9335169522662313795704),(1347,1058450378587521197),(1348,995408229403304106),(1349,3959808041),(1351,990910679573217437),(1353,468418894219214865),(1354,131949516365865),(1356,3726625148994528288776),(1357,47832111562777),(1358,121504424476732),(1359,8523309094),(1361,51682885672985),(1362,563000536660934676),(1363,60480052568105),(1364,572019281996062758),(1365,563003286043729945),(1366,3763523139640452431888),(1368,468399103009906696),(1372,414377899861417989),(1374,4169401049959085973529),(1375,1117021365079736440),(1376,14610226646838981910546),(1379,137451705688218),(1380,1053962173263855674),(1381,1139548708125474840),(1387,2576145827663652890332513010057222),(1388,2150098839976533167854894152990724),(1389,2251510887994791519974630409420804),(1391,382828510462550021),(1393,131953744650352),(1395,16912646268),(1396,277332120402588623616199491590),(1397,508960090515800137),(1399,1507349),(1401,2056340),(1402,16980344853),(1403,16980344958),(1404,50583239335955),(1405,46730989215763),(1407,3800295016303744548899),(1410,436871705521192977),(1411,4169401032363879833612),(1412,2576128492272046993798200480104454),(1413,68725584134173),(1414,16980345051),(1415,56631627399209),(1417,572024230469492798),(1420,463926292661215268),(1423,1253524),(1424,436895898602283033),(1425,3837377677628564643848),(1426,18611139252880031170941630281695674372),(1428,1677885447),(1429,1080992568060772464),(1430,1286297),(1431,68725987041340),(1432,53332421550100),(1434,1053962173263708200),(1435,1384469),(1436,98417566302248),(1437,16980467932),(1438,1212563),(1439,11275501608),(1440,7971237063815741353522026489462790),(1441,21103969166863673719611631572235714566),(1442,69826572148783),(1443,105784551419031454325391380),(1444,302088805383567908729929359381),(1445,69825498406943),(1446,8187830322),(1448,14499438100403311394820),(1449,1926992330709070757955680631570436),(1450,69827175915551),(1452,572010485097603098),(1454,427859558866821140),(1455,68725584339012),(1456,172883715394664809134922252139825038114846),(1457,5704802324),(1458,6174711875),(1459,409874299294556180),(1460,982944339723124794798035222532),(1462,31434395815928970195705864),(1463,136347495235608),(1467,118780098020886115820675078),(1470,2271870063785038429046003174899716),(1472,417813),(1473,2147688455),(1475,572010485097603104),(1476,8187830331),(1478,628911625031406149845175746576),(1479,468400752277372933),(1480,81915763957768),(1483,837758601132458012),(1487,12751994929),(1488,184663529318678545),(1490,3837125451857222836232),(1492,56629009915926),(1493,1135035763589218428),(1496,2576168110887181895000464695066690),(1497,3959676953),(1498,116004651442244),(1500,463918595274252313),(1501,468400752277348360),(1502,4990007617582793113798049062600742),(1503,572024230469525566),(1504,1844859075298320367636),(1505,3837377657284981891077),(1506,132507124498513),(1508,67076786634811),(1511,16107593840),(1512,16107339888),(1514,11953940561512800755733),(1516,14905473641656705450000),(1518,4686022466315714117658),(1521,56629010063401),(1523,572024226845114394),(1526,3579082731498989232197),(1527,3837377677625946963973),(1528,138002401026172),(1533,436893148413927445),(1534,572025878663045180),(1535,9076798001593969721415),(1536,572010485097168925),(1537,2072669),(1538,36874525160251198638628890),(1539,463922444504809545),(1542,572025878662840349),(1543,328785314866995220),(1545,16175186065),(1547,277332120402588647808542720049),(1548,16174678097),(1551,10404391531424638001170),(1552,139100973129882),(1553,89070441889820),(1554,563003285104205849),(1555,4612194978516493901849),(1556,128657491853412),(1559,140204578537530),(1560,3837359656632179630088),(1561,4685752250888431706147),(1562,436900845800628241),(1563,3726679198787327729689),(1564,1117008714118381652),(1567,118761551708313),(1569,16845611161),(1570,9335169522662313492508),(1571,1531925),(1572,12064494896574430781444),(1574,14295720093),(1578,941309501624582152),(1580,311994743918519630106273644550),(1581,184663529318694929),(1582,436871705521209361),(1583,69827176415279),(1584,1148550411903025342),(1585,563003285440069652),(1592,572019281593335899),(1593,2576145827663911216812638955839494),(1594,21103786607843360405955800021114101766),(1595,3837377677625947004933),(1598,138555110064248),(1600,1384611),(1602,1148522371134759059),(1603,2550341651),(1604,1148548761561784510),(1606,1532073),(1608,463926292795433001),(1609,249),(1611,1458329),(1613,9261373532570748764310),(1614,572025878662717469),(1615,98531291680774055216578568),(1617,136351791128696),(1619,16980345019),(1622,14295646361),(1623,1613965),(1624,982954919004692093313122091012),(1627,702618172557680668),(1632,14462814868921438257198),(1633,114905475416096),(1634,53332622581777),(1636,423386199232077855),(1638,4685981958661636603942),(1639,16644210808),(1640,4464575992130372706340),(1643,94563704807468),(1644,3837377684775725506565),(1648,2576175538829833475567915760746502),(1649,101165539991580),(1650,507911),(1653,69823149514799),(1654,16711852185),(1655,842265492248133660),(1657,10256772556582583205911),(1658,21103786568222931218296436754846187526),(1660,1466468),(1661,12013862952),(1665,1507386),(1668,12349284380),(1670,1135008272040009852),(1671,990910679707459788),(1675,215511124738119),(1677,139650326012030),(1679,69825498669118),(1680,20937288280170186288882598133677211652),(1681,454916894383251476),(1684,2271870063785038429046003443376148),(1685,3800470659438259503139),(1687,6899838970221339934748),(1688,1080952981548081264),(1692,4464440855001540362265),(1693,1134996176539451420),(1694,842255050645798940),(1695,138550814146618),(1696,101161244467268),(1697,828748103544905813),(1699,10404346509174138716187),(1700,60480119693379),(1701,12349227108),(1703,594277716676922830830563393648),(1704,468429889335484424),(1709,47832917041177),(1711,756636626188566556),(1714,4464620998986635198472),(1715,17114833116),(1717,57181517660167),(1718,959355791273533464),(1720,118761551495316),(1721,12013813860),(1723,120960776315028),(1726,3837377671030823256069),(1727,463910896545333273),(1730,1135024216435081340),(1735,1108014715043799218),(1738,1117009816449097848),(1739,572010484828979225),(1741,69824827318297),(1745,101165539213340),(1746,101165337886748),(1748,1139548709065424996),(1750,97858682560520),(1751,562997787881611289),(1752,97858682560534),(1754,9298154421375527026716),(1755,50583642480660),(1756,436896998315237401),(1767,3837251568591855362053),(1769,16711614590),(1770,1135024762163240983),(1771,959369536510197788),(1774,4464575990481239482406),(1776,36573732614434585961635865),(1778,14295720083),(1791,65893467774011899062222994),(1796,1148555359906619582),(1797,17044376592404)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2295020 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fc41b3c92913d1 0xb1c01187cf189a 0x1ee03d82f1105e 0xbc640882eb0791) (w 0x172c422407b80f6 0x1a5c424884100f6 0x17142eb83ea80f7 0xf260d684fa86e3)) (q (w 0xafc36186c91b9d 0x1ce464382e10716 0x1a841d1827b0bea 0x21c584833109f2) (w 0xcec417444f8b3a 0xbb407382d889e7 0xa400f811289f7 0x14040c8437b86f6))) (q (q (w 0x3592285c0f50312 0x16d40fd405380a6 0x148e01f884883f7 0x1122295c14b1bad) (w 0x1972224c42508d2 0x127c2a345458936 0x127e289879d0f5e 0x198433484f30cb9)) (q (w 0x382419386b289e7 0x147a045c08b067a 0x132a193c49d033a 0x1f3a24ec3250676) (w 0x1ae410a44cb995a 0xb9404c81488a3f 0x1af42d8827d03da 0x321c1c387370476)))) (q (q (q (w 0x167c1048aa7161e 0x16bc16d82e48ac7 0x3a423b8d7085b7 0x1ba2b6c2ed0ad7) (w 0x14e403d45798866 0x127432e457d906a 0x19f441e899f0b1b 0x20e4523884b093e)) (q (w 0x136c26c84cd1092 0x20d42be854f094a 0x127e1d3856d0f9e 0x20d424f853500f5) (w 0x14d626d8696893f 0x152c0e1857909e1 0x19f424b858c8af3 0x15e42528a471096))) (q (q (w 0x20f429a8849093e 0x20d42b687cf08d2 0x12ee25d807a892f 0x12940088a471095) (w 0x125c12d854709e2 0x14d4424849f0976 0x11e46304011906a 0x129429b8a471096)) (q (w 0x4420785351092 0x19f423c854484b7 0x125e41a83a70f3a 0x32343f883c31021) (w 0x3dc4d8882f007a 0x343a01ec84b08a2 0x1f3c01e883d08d2 0x212c52388350046))))) (q (q (q (q (w 0x96c01187cf092e 0x102c41a85351092 0x20d425d8011081e 0xf626d8b3a8023) (w 0x96e062848710a5 0x1a34425882f0ba2 0x20c4330867d0d06 0x3dc30b847a8787)) (q (w 0xda43ae81c10742 0x12c40f280510856 0x14ac50387f11022 0x174412d882f058e) (w 0x16ac4188663148e 0xf442480230f9e 0x21141d385a30976 0x126a0e0c8350022))) (q (q (w 0x7961d3857f0fc2 0x127441e84690431 0xf0c0e0884b03ca 0xf442480230f9e) (w 0x20d400888450976 0xb1c0f284ca8023 0x19a4425882f0676 0x12943468a470cc2)) (q (w 0x12ec01e88490022 0x156c4174011906a 0x8e27d87f11466 0x1fc401ec4891291) (w 0xff401187cf184a 0x126a011c8350022 0x212c18a84f30ca2 0x375a0e0c3a70cc6)))) (q (q (q (w 0x32b43e781c11462 0x21140088835058e 0x129403d40118046 0x20bc33488350d1a) (w 0x19dc1ed40118022 0x1ea011c6910d2e 0x2124011c02309a6 0x27ea008c8350022)) (q (w 0x1224168407b8362 0x7963e781c185da 0x1a4426786771071 0x20e210cc7430d2e) (w 0x1a5c26b84eb0ede 0xc5666b898684b7 0x86412d87f101a6 0x796008883b03ca))) (q (q (w 0xf0e0d683330a15 0x4441d81e50a45 0x79630082e48023 0x88c38a86190539) (w 0xb7c26383ab08aa 0x198c3518c5f0d3e 0x15a427a85131096 0x3c441e842508d2)) (q (w 0x382c08780ef01ee 0x1442d487911252 0xb1c65687cf06ce 0x4441a831b105e) (w 0x2e821b3c831074e 0x32b43e783671252 0x4418d882f058e 0x8c41a401185e2)))))) (q (q (q (q (q (w 0x463f880111092 0x1f3c06983150431 0x20ec01f88490382 0xf4008c7f10022) (w 0x8e424803f1076 0x46011825b0021 0x152a011c66f06d5 0x19bc0f4403d89ea)) (q (w 0x2c60588410807f 0x70620c84af0875 0x19bc6028c33024d 0x11a432941e9862e) (w 0xdbc5b2881a8433 0x96e2ed85c70b3a 0x14c2178c4a70875 0x13e44c44315890e))) (q (q (w 0xc5618a853286cf 0x10aa1d3c1fb0855 0xce21edc5c70bb6 0x254219cc42501d2) (w 0x19ec395445188d2 0x18e42478c068913 0x27c088448f883a 0x201204fc04d073e)) (q (w 0x20646988ff0102 0xdbc1b9836d10ed 0x3c42f487f90516 0x26c417080c50776) (w 0xaf43fa87890786 0xa2e07c832b0cde 0x85c145814f0f95 0xaa42e780108517)))) (q (q (q (w 0x2ed432942e186ae 0x1294292854106de 0x8662128218892f 0xbac34b849705c1) (w 0xa2c07c88010ff2 0xb864b1880e8517 0x2032145c8050516 0x201414584978b96)) (q (w 0x11d623a865a8517 0x202c17c8a0d0d21 0xa2e402828b092e 0xbe617681d106a1) (w 0xb7224dca790ef9 0x317c3a643b38766 0x1aec1d0449d818e 0x127e02885991532))) (q (q (w 0x512258c2ad0021 0x8244a989470ab2 0x1a0419d86ae8977 0x13ce240843a8997) (w 0x13ee02885a11645 0x16841b78c7709e5 0x131c3008b5089e7 0x31c1f2450b8666)) (q (w 0xcac4da452398be 0x20fc5a3452b857a 0x12a4638454180d6 0x1a940c0878a8a8b) (w 0x186463a829b0342 0x1441d085651a72 0x17342df85a507fa 0x60c0bf891a8a8f))))) (q (q (q (q (w 0x60e27f8cc882ff 0x1ff227fc2f71101 0x36d22adcbab09c6 0x13b22adc55b09be) (w 0xd8a2b6c3b5077e 0xbb465145798642 0x16e02d88d68afb 0x1636176896d0d15)) (q (w 0x15322ccc8b511fd 0x157c2ab8b090dd6 0x100c1fc84fd0a02 0x13f62c785eb07fa) (w 0x15c421581830dfd 0x18b4317866b0db2 0x3334352869f040e 0x100c1fc836709fa))) (q (q (w 0x60e2c785eb07fa 0x1b1c5988377087d 0xabc008437781aa 0x137c5658690855f) (w 0xdf40b643f98d2e 0x19840c3836a86fb 0x19d43f6867b0fa2 0xab44fb869686d7)) (q (w 0x190c0b182d0855b 0x35b4517436b86d6 0x1a42201c7cd1902 0x1ce43da44fd86d6) (w 0x17ac2c18367070e 0xdae31d836a8a03 0xdac349454d8d22 0x157e55387e286d7)))) (q (q (q (w 0x6c5b682710289 0x1c1a082c107020a 0x2a3a2c1c595171e 0x234c4028469084a) (w 0x1e8c1d68b0b0952 0x163e1e984a50f66 0x121c0e7869f1201 0x1d5424888d30952)) (q (w 0xf4e1e985570c5a 0xf4c40b82970765 0x23842c182710b1e 0x3dc07a83830d1a) (w 0x18b42ac85570f66 0x2a9c48f89470aee 0x164c6438d4900e6 0x144c64d43b38412))) (q (q (w 0xe0c47087e10ca2 0x15dc19280ef01ee 0x1544480891d05ca 0xf4e10485930c6a) (w 0x8520e7c249039d 0x11a435c800b01a6 0x1a7c40284f513a6 0xd4c1e981a70396)) (q (w 0xa4447083250c5a 0x3dc2bb858304e2 0x1cc2ac87b3128e 0x247c1048c8710fa) (w 0x6c4f342158b26 0x10dc39c86c3070e 0x1fc38c8256886f 0x85421b81b50212))))))) (q (q (q (q (q (q (w 0x3dc07a858304e2 0x251c2bb85590aae 0x1ecc6438073123e 0x8242c98aa710fa) (w 0xe8210ac55f0766 0xe1c110802b0c3a 0xb740a28739008a 0x3dc07a8583052a)) (q (w 0x15dc42a85590f66 0x35240398aa7128e 0x8242c98215190e 0xddc040402b8abe) (w 0x41425d83e913d2 0x3d40198aa7123e 0x14ca10ac209128e 0x8540da83ff1806))) (q (q (w 0x247c1388aa711fe 0xfa400d8b04842b 0xa5639b873b0d7a 0x9c414a8215070d) (w 0x3d42ac85570b06 0x1cc2bb803301ee 0x321c48f89471a92 0x217210ac2090b26)) (q (w 0xf4c54f82958b32 0x854553820900e6 0x2f62015c55f0056 0x9244ae421580fe) (w 0x22a1bbc46d0ca2 0xd3c31881bf08ca 0x19d46b382ed06a2 0x247c192802b0117)))) (q (q (q (w 0x270c42e41bf8b26 0xac0df8901030e 0x289446941bf954e 0xbb416c80c901d2) (w 0x23fc03986330056 0x229a039caa7037e 0x236c1bb88e907e6 0xece65b8800837f)) (q (w 0x25b21e9c2710429 0x222c298443785da 0x121e2c9891e88cb 0x10ba25dc3850aed) (w 0x155e48f832505da 0x157e2c9802b00e6 0xbb4210c4210021 0x157c472458383a2))) (q (q (w 0x82425d88a28abf 0x155c01544bb8b26 0x1cc2af84bb0b26 0x40614d81008977) (w 0x121c19282ed0699 0xac03981d10522 0x14c36984048aaf 0x15dc080861f072a)) (q (w 0x40c10485930aae 0x14e25d80730056 0x82402985570445 0xbb400640538b26) (w 0xe5619282f88203 0x10408f80ef128d 0xc941aa82910446 0x11c41048593090e))))) (q (q (q (q (w 0xbb403981d100a6 0x2cb4407402b8056 0x10603c8209153e 0x106467986f307d5) (w 0x10cc2e98808823f 0x40444085170022 0x7441768b2d0d66 0xc9401585e50082)) (q (w 0x10603c82bd139e 0x17742e483ad07b9 0x3dc40041018632 0x180c23e83558f96) (w 0x101635985130a2e 0x72c49d44718bca 0x44238880f121e 0x40603c83250202))) (q (q (w 0x1ac31c85590209 0x1fb442a8b8d0832 0xac2f382090b26 0x17442e98011080a) (w 0x179403c80410202 0xb9454f8a8b0056 0x273c19483250412 0x1063348b89057a)) (q (w 0x11a4328851308c1 0x17442514101884a 0x4442a840505ea 0x13c3eb41058ba6) (w 0x101417a85d10946 0x179c2e98011020a 0xf72027c5e50412 0xbd434685ad098a)))) (q (q (q (w 0x1f2a082c6690636 0x1acc28b843308fa 0xa5c62c43dd8fce 0x442e4874f08c3) (w 0x4141ee8c87080a 0x2a7c54585e5009e 0x273c1948325139a 0x2e2410482bd05ca)) (q (w 0x205c008404f8cd2 0xf760e588a91276 0x243c38085951151 0xf76104859307ba) (w 0x170442a85d11719 0xf7440782f5020a 0xac2c9804f0fda 0x8241728a9f1516))) (q (q (w 0xaf44e78329064a 0x46a027c6691712 0x3bc00581d108ee 0x13c082c2bd05ca) (w 0x273a020c2090082 0x1182027c2bd072a 0x37543f5411b8532 0xb94359851312c6)) (q (w 0x210c48a4395857a 0x104027839507bb 0x82454f802b0bca 0x13e15e89cf064a) (w 0x52425183fd0629 0x8242f388551232 0x2a7c1ee43958362 0x11860278a330412)))))) (q (q (q (q (q (w 0x6c429784a51acd 0x179435984f50a9a 0xaf44e783250056 0x2f12238c461009e) (w 0x13d428e85310866 0x1ae41ca890d0d66 0x223407b81b111d2 0x179423084710fd6)) (q (w 0x8241728a8b0056 0x273c1948325139a 0x164c0278a33057a 0x11865c78148872b) (w 0x215429881a10c36 0x221414e41a18412 0x88c11087190c32 0x6d4084807f07ca))) (q (q (w 0x11c601582090b26 0x121e0258cc516d9 0x12ee1ae83610ae9 0x4c40288257060d) (w 0xebc33885b7080e 0x316438c87490dea 0x68403f83ab07ca 0xaf429883cb090e)) (q (w 0x68610484bb0652 0x1c6414e861508e1 0x1fc1f282230442 0x13d40d081b50212) (w 0xac2f28c870d66 0x27341728a9f1516 0xaf44e78329064a 0x164c10484bb009e)))) (q (q (q (w 0x274111407f872a 0x331204bc6d7012e 0x1aba04ec6b309ea 0x1f2c4a4863f0c86) (w 0xac2f283250343 0xe5403f82bd139e 0x1b1c30d8532853b 0x1f7467981fb18b2)) (q (w 0x5441f486ef053a 0xac2f28223013a 0x13c19282e5153e 0xe5403f80970976) (w 0xaf44e689cf0652 0x2762c982091516 0x16b430b809b18b1 0x6843ee84b50a66))) (q (q (w 0x273454f8a8b0bca 0x15343f541a1857a 0x25c04e81a1053b 0x2734545802b00fe) (w 0xaf44e78329064a 0xe542c98209009e 0x186c1fe846080ff 0x27610488550976)) (q (w 0x1fc1ca87c1101d 0x88a0d0c209153e 0x164c0d38109173e 0x2f41d341098412) (w 0x1d7c3ae84b9096a 0x3dc2328533062a 0x12c0508b6c860f 0xc1c04e85ad18b2))))) (q (q (q (q (w 0x1fb40d089150212 0x2a7c545802b00fe 0xca419289cd05ca 0x12ec02782bd139e) (w 0x2cb403fc5930412 0x2861768aee813b 0x143c063410980fe 0x1bc437783e70ebe)) (q (w 0x2824598843d19e6 0x2a2c25b81090343 0x13c19489cd05ca 0xaf44e7807f0206) (w 0x82454f809d101e 0x2a7c1de88dc813b 0x27603f809d0412 0x6fa084c9810fa9))) (q (q (w 0xaf417280ef139a 0x164c51982090976 0xaf44e783250116 0x6fe04e807f009e) (w 0x6fc25b8aef0341 0x273c194804f0206 0x2a7c15e82e5139a 0x1fc1768a8b0412)) (q (w 0x20041f987f88343 0x3bc4e687ff06ee 0x82425d82bd05ca 0x2740d08b2d0b26) (w 0x20220dfc04f00fe 0x14cc30b8011039a 0x19a403a84b50632 0x22c0df8b2d101a)))) (q (q (q (w 0x40c04e81a1012e 0xc94194804f00fe 0x164c54589cf139a 0x1d615e802b0412) (w 0x13d428a820b0d45 0x2763358bbe812f 0x4ba0d0c5eb0055 0x53405b86c310e6)) (q (w 0xb7439886f50052 0xbc457580c70a5e 0x2d6401d85231662 0x19b41d2869f0bde) (w 0x4205bc41909f2 0x8f4008412f84c6 0x82e23c8352837f 0x4211ec2650021))) (q (q (w 0x23469841ff83fe 0x98e0698a08811b 0x1d02132cbcf140d 0x2674008432986f2) (w 0xe56494864886ef 0x7821d3c2eb1351 0x22143dd88fb06f2 0x1e418e8265104e)) (q (w 0x6940358af90886 0x69646b84c301a6 0x12d40f0c4f311f5 0x235c45188850f76) (w 0x1d1a1d5c265104e 0x33451c43af86de 0x22143dd81e08797 0x228c132882711ae)))))))) (q (q (q (q (q (q (q (w 0x2360468d4e83c3 0x140468a4d0021 0xeac0e581e1094a 0x209c08181a51012) (w 0x233416e408d84ca 0x2ea414b82930d86 0x205c2ca8ab103e2 0x69610480511afe)) (q (w 0x2a8c34e818f0669 0x18d415e8575070e 0x63e13e87290e6e 0x3d40a282970e9d) (w 0x1af413e818f05ca 0x7ac1048c8703e2 0x15d407b838683c3 0x1cdc0f0891d05ce))) (q (q (w 0x321c0f881eb0d7a 0x16c40c741e18412 0x1140a48ba905ca 0x784110809903c6) (w 0x164c643802b034a 0x18435e40458412 0xb9415f818f16ee 0x119a030c209190e)) (q (w 0x2e9204cc4f306de 0x19ec18741498096 0x234348890c831f 0xe2c54c88a2834b) (w 0x12c11d8a0f0e6e 0x218415e81930656 0x31dc0d2867b1406 0x22143dd88fb152a)))) (q (q (q (w 0x2434132882711ae 0x61c43041a5811a 0x234486867b1406 0x99441388d7034a) (w 0x236046890d0d22 0x2340d2c58d0fcd 0x12d453d8c62811b 0x9f6571880883c3)) (q (w 0x42155c2ab0021 0x19c008426b84d6 0x9a6134801080cf 0x42154c2a90021) (w 0x90c00842418482 0xa7e14f80108487 0x42130c2610021 0x194008423f847e))) (q (q (w 0xcd64bf801080cb 0x42126c24d138d 0x180c00843ab9512 0x1186449801087e7) (w 0x42006c00d0021 0x1bdc00844679276 0x5be0b7801088e3 0x420b5c16b0021)) (q (w 0x6f400844878e22 0x3e0078010837b 0x421f8c3f10021 0x1e6c00844c5950e) (w 0x7360e680108a2b 0x420cdc19b0021 0x5f40084287850e 0x14762ae801082fb))))) (q (q (q (q (w 0x42061c0c30021 0x1ad400842b5856a 0xab615680108aaf 0x2392008c4050021) (w 0x1f9c32c864d1b72 0x23448582ef0b1a 0x242c177827d0862 0x127a13ec431011a)) (q (w 0x3a46b6440586de 0x15761908646893f 0xc86320819b0641 0x1a4a2afca330a21) (w 0x3544f8457792ee 0x218c169458d86f2 0x33c21e458f85da 0x167c1d745998836))) (q (q (w 0x9961328826875f 0x82a05cc0b90db9 0x45a105c60500ca 0xbea2d2c3510e7a) (w 0x45e2d28117056e 0x99a2d2c2f31299 0x27622d7c2fb03a6 0x16ce419882d01a6)) (q (w 0xad423380c110cd 0x244c44887c7008a 0x2a6448040c19926 0x1f1c35e87370716) (w 0x20cc41680511122 0x80451e84668b6b 0x3dc2da82bf1562 0x16a402881110796)))) (q (q (q (w 0x203c0e580c11152 0x20b446e8adf0b66 0x30664989131066 0x9aa2d9c9d50221) (w 0x109422585b5995e 0x32407b88eb08d2 0x22a402889e70222 0x20cc41680c10962)) (q (w 0x3063a980c08897 0x245422585d91201 0x17641ee40c18182 0x17be12c8b2e8897) (w 0x166a225c44b1201 0x158e2cf85630412 0x1594014860108a9 0xe741c183de8053))) (q (q (w 0x237407784250052 0xffc08880c9016a 0x22a402889e70026 0x13dc47589010b3e) (w 0xc541e4852f09ea 0x20b444887c70952 0x324c48980c11066 0x1dcc2f0402987ba)) (q (w 0x185422580290762 0x63429843159122 0x279c086877d08ca 0xf2621c8761160a) (w 0x327a0c6c18d0a1d 0x36c01383731326 0x44405a818d127e 0x1ce41e488a900a2)))))) (q (q (q (q (q (w 0x10e43b083a30dce 0x224430a80c10052 0x20cc416859f062a 0x20b205acc931226) (w 0x2d206dc8330b66 0x2d648080db01ee 0x167c27981ed0935 0x2be43a08491096a)) (q (w 0x2b7c48a84b50a66 0x1f1c01480b50916 0x112c419882d1122 0x185464989130182) (w 0x24542e289008053 0x2bda06dc48b016b 0x237405a85ab143a 0xf3429940b581b6))) (q (q (w 0x2d401480c10972 0x1804111402987ba 0x2d64488833105a 0x10542a7836918a9) (w 0x32c07940c188d2 0x31dc1e5874681b7 0xdbc2798051097e 0x1f1c0d588dd1152)) (q (w 0x20b4480859f1122 0x244c42189151066 0x13cc45440f39926 0x22443e384c3031b) (w 0x2454419882d1202 0xf4c17341ab9086 0x58430080b503e6 0x5540a9814d01a2)))) (q (q (q (w 0x22443e380f7021e 0x2d606d81af0352 0x3dc05a8157021d 0x22a402880c111d6) (w 0x3cc40781ab11ba 0x24042cf81a70c2a 0x244c0148833105a 0x29ac51b40b59926)) (q (w 0x1f14135823d0486 0x1764258835309ba 0x210c48a8901034e 0x2372079c0b50052) (w 0x2d425280f3031a 0x20b448088910f8e 0x2d642189151066 0x1f1c54583e906e1))) (q (q (w 0x176415a88671122 0x203c142830481e7 0x9bc1f2410f8362 0x15941108b77044a) (w 0x1ac5af810b1692 0xad4433810f11ba 0x1f1c07986670bb2 0x6c4407859f1122)) (q (w 0x2d401481ad036a 0x324c4898843122a 0x1eca014c9010ef2 0x1ca01bc037161e) (w 0x119a039c4b114da 0x2d61928b6d034e 0x17404984790379 0x132c42882bd10d2))))) (q (q (q (q (w 0x6f2079c27908fe 0x28cc3fc80f3064a 0x132c44f885103ea 0x852079c27908fe) (w 0x331413881a71706 0x274430a80b508ce 0xc9435984f5064a 0x69c4de40b584f2)) (q (w 0x3cc32e864308ce 0x1fd415e805c8217 0x30bc390410f8fe6 0x5365558a3309ea) (w 0x53440281f5021d 0x11e404982af03fe 0x3cc02880b50216 0x4dc13c847f0996))) (q (q (w 0x2ecc5458214816b 0x1fe43f987891a72 0x185404982af029a 0x331410a40f384f2) (w 0x1e2469c8bb31516 0x13d455587f90fe6 0x185407984790d66 0x3ce13c847f0996)) (q (w 0x3cc0de81ff08f1 0x1ce0148073016a 0x2d600b8015005d 0x281c59a40f389ca) (w 0x32b427e80f30217 0x190c34b870909ca 0x19dc33c892b0c76 0xab4085410f8d22)))) (q (q (q (w 0x1a4433b86790c86 0xab405a8ac88217 0x19dc33c892b0c76 0x108205ac10b0d22) (w 0x15341768c4309de 0x1a4433c8697055a 0x85205ac0b5021e 0xffc22a8d3904de)) (q (w 0x199446684a28217 0xa6c10d85bf0b9a 0x60c1b3820708c6 0xb82087c5eb1552) (w 0x536649880b0342 0xa2c3f78c8d0fe5 0x1fca0a6c14d0fde 0x22c17c4153830e))) (q (q (w 0xb941928e0906aa 0xac15e85e5139e 0x54c4078a030412 0x22e3f98c931016) (w 0x19e433b81d50ab5 0xd3c3488a6b032a 0xacc34382eb0072 0x2024045814f0fde)) (q (w 0x22d434b8963029a 0x29840df84f08117 0x1143f984b103b6 0xbb43f787cb00fe) (w 0x202c3fa878905d6 0x53e217814d9926 0x74c03a80210fdd 0x53c19d84790fe6))))))) (q (q (q (q (q (q (w 0x86649880b029a 0x20340e885d30019 0x3601088090116 0x1143f98557001d) (w 0x1f2c3fa8789009e 0x36649880b001a 0x36006837d0fdd 0x16ec027c0611751)) (q (w 0x179419d81210022 0x10401580450fe6 0xbac17687ef0f96 0x84404858b001a) (w 0x324c40587f50f12 0x13a006c08b101a 0x1fd43c485bb06aa 0x202c01585930f96))) (q (q (w 0x6b425140219926 0x13d41e3852f092a 0x194464486b70ffa 0x8dc2f385ed0042) (w 0x76c40481230486 0x1cc340833b0232 0xac02287f30bca 0xbb43f787cb00fe)) (q (w 0x12d43fa878905d6 0x203c006808b101a 0x368a006cc931016 0x324c405800d00ea) (w 0x8f420982288043 0x843f7800d0552 0x862ec8804801b 0x36045880d001a)))) (q (q (q (w 0x1066718d4305b1 0x1fd421c8c470469 0x177c1b78562809f 0x1d6c02783a516be) (w 0x3e40d0831f0e46 0x61c01585f10fe6 0xbac3f78789008a 0x3402082ed0f96)) (q (w 0x324c405808b101a 0x2642b1404f8fea 0x13c34683ad0fb6 0x68401580f9008a) (w 0xbb43f787cb0b26 0x34331804105d6 0x1fd43c4808b101a 0x8a006cc931016))) (q (q (w 0x202c07c880108be 0x203c020c00d1926 0x13e45a87f312c6 0x1ff428b840b0185) (w 0x19742bf86b30cfe 0x13cc3fc406184f2 0xbb43e5407f8f96 0x1e241b784f307f6)) (q (w 0x13c40684b50fea 0xcec030408b8ff2 0x198c334880f0fe6 0x266027880d001a) (w 0x9e403087ad0c4d 0x26409540618962 0x17642588061101e 0x2024045804f101a))))) (q (q (q (q (w 0xbb403f4061801a 0x1fd43c48061085e 0x2024045804f101a 0x69c00987ca80c3) (w 0x1e24217835305da 0x167c027880d0fea 0x1fe3fc8c931016 0x1fc04cc5d90961)) (q (w 0x203203fc04f101a 0x28fa090c04f0bb2 0x203c01ec40f007a 0xbb40028a6105f6) (w 0xc9421881210842 0x2034649880b0132 0x4c3fc4121809e 0x4840d381d10f96))) (q (q (w 0x22c03084a500fe 0x13c40687f50f12 0x324c405859f1012 0xbec2174013900a) (w 0xdfa030c629081e 0x179428686a1064a 0x1043f9407f8cc6 0xacc006807f00c2)) (q (w 0x13c40680130fde 0x4c3f782eb1012 0x18600983908083 0x9ec03fc5ad00bd) (w 0x1fcc54f83bb018a 0x1fd43c4804100c2 0x106027880d001a 0x1043e581250f01)))) (q (q (q (w 0x3400987ef0f0e 0x146c40740419012 0x4c3f782b30082 0x203442f800d1012) (w 0x190c6d8400d809e 0x10621383208027 0x343ff80e30f01 0x186175886c809f)) (q (w 0x1f62045c5af085d 0x2032090c00d0cea 0xb92010c1210042 0x8242f281050022) (w 0xa243f0865d00a6 0x202c00682bd0042 0x6fc0ed40119926 0xcec1a985d909e2))) (q (q (w 0x86090880d100a 0x102c26c84170845 0x4433f867d0ffa 0x343ff80210fe6) (w 0x2014090880d0132 0x28540e783b28023 0x1ffc35985e504f2 0x2014649880b001a)) (q (w 0x116c65b81148043 0x13d4289880106aa 0x1fbc15984ff0042 0xbdc02b40218022) (w 0x4041aa405388ee 0xaf417180ef00a6 0xcf423c87f309e2 0x1fbc01083250676)))))) (q (q (q (q (q (w 0x4600687ff0022 0x8600680610ffd 0x1fba029c9631019 0x21b43e582eb00e6) (w 0x1a6400687ff039a 0x201400880530bb2 0x1fa008cc931016 0x3141dd81871516)) (q (w 0xbac17687ef0f96 0x185400687ff10da 0x4440787890fea 0x3e410c880080a7) (w 0x203c00687ff00a6 0x46649880b0022 0x1ffc33b83ed0d2d 0x2034348880d001a))) (q (q (w 0x14a008c01100a7 0x13a029c8050bb2 0x1fcc2588a2d06ee 0x119a008c0530022) (w 0x149434b404f89e2 0x172c4044053801a 0x1fe202bc8050022 0x15c40680530a8e)) (q (w 0x8417687ef0f96 0x20243fa878910da 0x324c40588050022 0x125c170800d0ffe) (w 0x3640280111012 0x2192008c31b132d 0x863f588e91ab6 0x32029c2ef1ba5)))) (q (q (q (w 0x22d405a4057965a 0x1fe0e5800c80c3 0xa43f682ed1a35 0xa42e5890e8053) (w 0x1202014c9151202 0x12d40f0843b03ea 0xa642180288133 0xc4a05ac4dd0019)) (q (w 0x3e63bb82dd0bf6 0xd5a073c0e70019 0x9fc04841018552 0x4561d88712820b) (w 0x39450484b70019 0x27cc00641218192 0x2202095c0c901ca 0x136459a414d8866))) (q (q (w 0x54e5198812829f 0xbbc4b68b39142d 0x20ac2ec882282af 0xcec642877082c3) (w 0x920c1c1db0482 0x57412884430b96 0x205425a80d31b5e 0x2072012c1b10f1a)) (q (w 0x60c00680250aba 0x1a0408c82410246 0x963e682c703b6 0xc9423c816f02f9) (w 0x19a443781bd0962 0x21bc258816a8233 0x28cc00682bd0232 0xca208cc0251026))))) (q (q (q (q (w 0x110c0eb8af90b8a 0x1dc425a85d700d6 0x32407580e1103a 0x28cc006878d102a) (w 0xcf4105817082d7 0x21bc0de84b10692 0x1f34519800d02d6 0x9440981191046)) (q (w 0x2072012c82b02c2 0x207c4a482d7065e 0x4641ca800c8233 0x9431f8651103e) (w 0x113a012c7cd1056 0x1bec1b8411987fe 0xcac5ee8d1f0262 0x8bc6af8663057a))) (q (q (w 0x176443784b1047a 0x252440e84b515f2 0xf0c4118815001a 0x1df404d8dac8263) (w 0x17142e585d70232 0x6c45558c251802 0x198c3c688150262 0x33ec0ab88291046)) (q (w 0x20ac3e680250052 0x3ae075800c804b 0x1b8a098cc931051 0x3b45794157808e) (w 0x136c00a82ed0d22 0x2d9a076c4e309be 0x3b434b416181a6 0x74452e40ed879e)))) (q (q (q (w 0x13c42a1806e82d7 0x5be0f98cd080df 0x208a076c76f01d9 0x7dc2c84137826e) (w 0x60e2678b0c82fb 0x8cc3a040ed81da 0x70c6ff418d8462 0x13c230847d048e)) (q (w 0x189a0d5c4b108ce 0x4520d6c40f056e 0xc0418182390252 0xaa4125812e822b) (w 0x13540064129866a 0x72e07688a6837b 0x16f20e6c4d70019 0x29fc34b41cf8426))) (q (q (w 0x76e00689110ede 0x3208bc2ed022d 0xb14168417982f2 0x7fe353890a83c3) (w 0x5aa058c0b10c45 0x17940d6416b8566 0x198c3de83250d42 0x305c26386a0835b)) (q (w 0x2da103c42b052e 0x144c01440b7894e 0x87610e8dac8417 0x2612112c2430b79) (w 0xcb43504185830a 0x1a520f1c66f03c6 0x324c444422f89ca 0x8ce64987e88463))))))))) (q (q (q (q (q (q (q (q (w 0x2b6a11acc930f7d 0x3dc16d424784ee 0x946649857c8497 0x8b2020c2c70081) (w 0xcc0c5422d9926 0x9be14082868317 0x8920cdc2cd0335 0xccc0c442258d06)) (q (w 0x9c616185a68313 0xbc213bc6630d41 0xd7c08f427f8832 0xa061ad87b8823f) (w 0x46a142c5a313fd 0x6040bf411b84e6 0x6061b086ca82ff 0x6aa139c33119d5))) (q (q (w 0x339411d41ab8772 0xa1e2d483b68477 0x148a144cb290e1d 0x2d8c2a0428b8076) (w 0x3ce26980f2855b 0xa2157c6810051 0x19f401442b58ca2 0xb1633f80288587)) (q (w 0xa2166c47f0051 0x9e401442db8d56 0xb86303802884f3 0xa2178c33b0051) (w 0xcf401442f9895a 0xc1619f80288603 0xa2189c3430051 0x128401443158682)))) (q (q (q (w 0xca628b80288643 0xa2196c6b30051 0x1ac4014432f8d5e 0xcee35680288663) (w 0x1842014c6b70051 0x1a641a2433d8d32 0x4f609e800c867f 0x320b3c1670019)) (q (w 0x5a400641398272 0x4fe09f800c82d3 0x321a0c4eb0019 0x19c006434389ce) (w 0x396072800c80cf 0x32070c0e10019 0x13a400640dd81ba 0x7160e2800c868b))) (q (q (w 0x320e3c1c70019 0x194006416582ca 0x6ee0dd800c80cb 0x321aac4d10019) (w 0x138c006436189c2 0x5ce0b9800c86cf 0x320bbc1770019 0x5c4006417582ea)) (q (w 0x1a60a58068801b 0x10b20a5c14b03a9 0xb841974171969a 0x67e0cf856883ab) (w 0xe321bec38b136d 0xc8419d83d50416 0xe4609e848686ff 0x1094234820b0ad1))))) (q (q (q (q (w 0xc245a986a2872b 0x9ec4e043098cde 0xd061a08696874b 0x18ec45a802310a1) (w 0x190c64b43ad8d22 0x2ae45be43b18d22 0x153450280d30362 0xd0460186150762)) (q (w 0xeb61d6800b01da 0x30a44cd89f90d21 0x2c21d6c00b075a 0x3b41d683b90906) (w 0xbdc0e283568163 0x2c61f080b0875b 0x2ba20e6c1cd0d2d 0xec634f8c5f186a))) (q (q (w 0x3cc59a8cc313c5 0xd1465684fd0362 0x19dc38484a509ca 0x22d434b86430c76) (w 0x1ea405880ed0d22 0x7cc4f840b18162 0x2c442140f386de 0x2e24545874e8767)) (q (w 0x1da442e43b7990e 0x8ca1dcc8ff10fa 0x23f4452882909f6 0xb141618c288467) (w 0xf26170832c878f 0xcbc29b81a30549 0x242152c2cd0676 0xd5a19dc3050602)))) (q (q (q (w 0xac41543cd80fe 0xf4e0158162879f 0x8ca1eac1870a21 0x61c43242339926) (w 0x14e41e484f087bb 0xf7e15a83308793 0xf8610582b508a1 0x1ec42bd83390719)) (q (w 0x7f469c87eb08ee 0x24442cf88a7043e 0xce60f980ed1926 0x16e42128c3f0fd5) (w 0x10564538383071a 0x4441b9817f0c01 0x14422a83a101b6 0x1ec447487eb01ee))) (q (q (w 0x167c453888d08be 0x45c432441783e6 0x7f422a87eb153e 0x14fc20a84170af6) (w 0xa4414b862707ea 0x244405a81f30672 0x2eac24188a71926 0xce607684d9099a)) (q (w 0x120c19c89751055 0x3b426c84cd1756 0x5560aa81108673 0xb0c15281cf06fd) (w 0x2eac2418339059a 0x73e07684d9099a 0x106420d817d14ad 0x16741b7843b0886)))))) (q (q (q (q (q (w 0x22343e184a5114e 0x73c46d8c931222 0x35fc45341cf81da 0x1fac0e7882b03e6) (w 0x3fc2b442a581da 0x189421285370866 0x32442f288e90c46 0x229c4158911079e)) (q (w 0x236c23b8c9301da 0x24440e788a702de 0xa94076882b1926 0x5be0758a2881ff) (w 0x5e2152c0eb1459 0x3ac0b7844d195e 0x28b4432416f816a 0xb3c09e86e88673))) (q (q (w 0x19417d84710faa 0xdfe4b68d84859f 0x42220ac1bf061d 0x9e4197410992da) (w 0x108e0288284882f 0x147c02e8b6902a1 0x7cc54582710292 0x49c3398c0484e3)) (q (w 0x17643ea44278e82 0x10b616482cb0efe 0x10ee43186691539 0xbc03985cb0031) (w 0x3ac05a8a2f0ee2 0x218c3ea843b0636 0xb24165863f0efe 0x35443624019885a)))) (q (q (q (w 0xf9c62e804b01e2 0xe2c51588a6805f 0x219439d8075016b 0x1f0c0f68a2d1246) (w 0xf9e415859f111a 0x82411d87370169 0x2d607b888d05be 0x3c405a83e70441)) (q (w 0x167c62e804b01ee 0x35f430040b59056 0x3d407b8221050e 0x3aa1f3c05101e2) (w 0x218c16b821d0362 0xea40a282231516 0x1441f381f503da 0x10ee415888d114e))) (q (q (w 0x1272079c5a901e5 0x1bcc07e44438076 0x112e39b873b0b62 0x15d431a85590519) (w 0x11bc00d844b070e 0x29f200dc5930412 0x4e4188428d8bae 0x25c459e877e8897)) (q (w 0xabc18a8414889f 0xabc189844a882b 0x112e4f3889e8627 0x1e5a228cc27113d) (w 0x256c6a5446183a6 0xee4232c8d308c7 0x22c52543b98d0e 0x10cc52643b98772))))) (q (q (q (q (w 0xc140e9835708df 0x29320e9c3b90676 0x13c20e9c1d3085e 0xee61a78351053e) (w 0x8042e085d10229 0x198c43e88fb153e 0x238208ac31b057a 0x286c50788d30432)) (q (w 0xcdc42e82bd00fe 0xcde19284f10602 0x32446985d10559 0x31404e82d908c6) (w 0xcec0bd82bd141e 0x23ec15583f310ba 0xcdc2108357001e 0x3e0e983b9064a))) (q (q (w 0xf442d68c730921 0x3244698c63096a 0xeec68f82d908c6 0x74e43e87b30656) (w 0x217219bc1c70121 0x74e00781d312f6 0x217416382af0621 0x18240dd8a330773)) (q (w 0xd3c1a8829f07e6 0x28cc0e38356885f 0xbc419d885d0556 0x74e00781d3085e) (w 0x2cbc17185dd07c5 0xc6433482bd1466 0x21f419282f110ba 0xf8e0dd846e8557)))) (q (q (q (w 0x414038442f9466 0x217416382af0fee 0xd3c1a880ad085e 0x2b60e9800f0556) (w 0x74c0078c9d07c5 0x4161a78351015a 0x2b40078bfd08c9 0x23ea1f1c1d30632)) (q (w 0x99c68f827719c2 0x24c64e81c70786 0xc941f1885d05f6 0x3c0e980ad020a) (w 0x234a007c87d0f66 0x316c13a40ad86c6 0x21f43d9889f00a2 0x1aa082c8e101ee))) (q (q (w 0x8dc251827f17aa 0x99e55e889e83a7 0x572108c2110451 0x1bec0898d47012a) (w 0x10f45a183eb035e 0x17042e88e0b00d6 0x25633184c301a6 0x6be37481390121)) (q (w 0x9642e4824f0e81 0x1ac57c8aa507a2 0x8a646984b518c6 0x25212ccc2305b1) (w 0x91c184409580f2 0x27415680d5048f 0x2ecc062820101e2 0x366c4d8832b0776))))))) (q (q (q (q (q (q (w 0x174415e8769153e 0x8042e143d1812a 0x1a3214dc8550536 0x88418f81dd086a) (w 0x5141d4871f0b62 0x354083829b07ca 0x3c404a813b0cc6 0x1d9c23d410781ea)) (q (w 0xea633183e919c2 0xb7c51f809d0559 0x41c03583a910aa 0xf442e8813b01ea) (w 0xa245aa810c820f 0xab610087408513 0x644173809d0a0e 0x6261998b550312))) (q (q (w 0x64602586cd03c9 0x6240c8829b0541 0x4ec14480cd01aa 0x35407b810681ab) (w 0x35604a86630ba2 0x23ec43e87b30ba6 0x41e00782eb1046 0x275c06d80d10a15)) (q (w 0x3dc028858118b6 0x1124470889f071a 0x208c0d0887d0f66 0x36e64988fd11f6) (w 0x30a400c84c510b9 0x129426684d90022 0x62664988fd0d0e 0x217408ac32b0229)))) (q (q (q (w 0x36c071877f06ee 0x1ac21f41918312 0x3ac58288d30b82 0x2a2c5d98a330192) (w 0x3c17588230ba2 0x2af45f6828683cb 0x2ddc30681d303ba 0x9fc59884190e66)) (q (w 0x8dc25180f907ca 0x3e603a84b50b82 0x74e16683c70c8d 0x7761a1806702f1) (w 0x64014847302e5 0x30a40e983210596 0x324c47e8687090a 0x187a014c3c7059a))) (q (q (w 0x253c0da8c5d060e 0x77401487a30946 0x3e44698a290b82 0x2ecc54585d103ca) (w 0xbf415e80751466 0xbac411887d0f66 0xa664988fd001e 0xcb419782b5064d)) (q (w 0xcf41cd41d3855e 0xc3424381bf0426 0x2c1a0eec45f058e 0x33d41d18b050316) (w 0x26c41958201013a 0x23840ee885d153e 0x68409d85450ba2 0x21f43d980870786))))) (q (q (q (q (w 0x3c175882311f6 0x77664988fd149a 0xf1c033834302ed 0x24446982f9065e) (w 0xb340e381bb01f2 0x2a2c0f280290ba2 0x21f43d980751766 0x208c64988fd11f6)) (q (w 0x774526800f05d6 0xd4a0eec1dd0772 0xc4c1f98091038e 0x227a11bc2c7082a) (w 0x234c43583690846 0xa42e8816901f2 0x21745d98a8b03ca 0x23ec43e87b3046e))) (q (q (w 0xbac4118c9311fa 0xa60ee8a4d001e 0x2b6458280270085 0x804078809d19ea) (w 0x2a7c4d8832b17ce 0x17442a2813b0786 0x59451640438cc6 0x217409c83f306a6)) (q (w 0x77409180290086 0xbac411887d0f66 0xa652688fb001e 0xd541b083211851) (w 0x2174002832d00ea 0x234c06a82370652 0x1fc1a983f302de 0x21f43d98a4d0052)))) (q (q (q (w 0x3c17588230206 0x1664988fd11f6 0x217447082af07bd 0x1e426182630652) (w 0xa643e87b3012a 0xcc42a584d9078d 0xac30f82cd07ea 0x10e194832d0bca)) (q (w 0xc340a3819d0a91 0x11c4120863b127a 0x217406d80e30efe 0x68409d81150312) (w 0xfcc01488d30086 0x23ec1a98291053e 0xbac4118c9311fa 0x208a014c005001e))) (q (q (w 0x10e00782eb0322 0x41206ac2c70829 0x1d417c832d0416 0x208c02180d510ba) (w 0x324c47e800f05d6 0x35442e404384da 0x10c469809500f2 0x1ecc014834b09e2)) (q (w 0x1400788fb10fa 0x10e03d889e8053 0x1447d84510051 0x1a0c6144005949a) (w 0x102c0d786850053 0x1ef41a9854b054e 0x324144409580fe 0x238409c80f702e6)))))) (q (q (q (q (q (w 0x13d404b843318be 0x1fc163809506a6 0x14ec02280ac812b 0xcbc196863d059a) (w 0x13c41e482e1048a 0x324c47e887d0f66 0x25e16382af061e 0x2b62f2802b04f1)) (q (w 0x74c194809708b9 0xabc18880ad065a 0x25e1638c9311fa 0x8a206dc7fb06a5) (w 0x6bc57980c901d6 0xa4415382b704a6 0x12c12e80a281f3 0x14c45848149052e))) (q (q (w 0x1794015850c8147 0x9b405183f50c4e 0x69c0e381bb0122 0x1ecc64e80f906a6) (w 0x17242ee82c710fa 0xbac4118005012e 0x28e64988fd001e 0x6bc1aa83610051)) (q (w 0xa63de82c7012a 0x1d040658089113d 0x94c014831d1616 0x13c41a98291049e) (w 0x1774331887d0f66 0x208c00280970b92 0xa6051800f05d6 0x94c2ea80cb0a3d)))) (q (q (q (w 0x82407a82e68113 0xa5c10384a3098e 0x2c2c21583a30112 0xd4c0d3807f063a) (w 0x1ecc014826d054e 0x1774331861510fa 0x208c00280970b92 0xa6051800f05d6)) (q (w 0x22614b85ef0945 0x128c3a080f118b9 0x12a427c8442812b 0x94c04a40978cc6) (w 0x1752044c089049e 0x2241498205190e 0x12e42e48bb30746 0x21f43d9868d165e))) (q (q (w 0x2f02044c3190cd2 0xedc078820902e2 0xa5c2ea81eb03e2 0xaf425183a30292) (w 0xe6a051ca8b1766 0x3c44d880ad059a 0x8240fe8c9311fa 0x3d600782eb1046)) (q (w 0x52431c84930ec5 0x82407a86010302 0x1ecc1278253076e 0xc6415e866910fa) (w 0x3c5d982eb1046 0xb7c249830281eb 0x86c3a282750c72 0xfa415e82010412))))) (q (q (q (q (w 0xcb207cca8b1766 0x2a6c05688e10416 0x3e2082c2bd153e 0x1ecc05180f5052e) (w 0x22418c866910fa 0x41400782eb1046 0x208c014885d0112 0x324c47e800f05d6)) (q (w 0xa62e485dd000a 0x10946bb85390ad1 0x34c07788d308d2 0x1444f381110192) (w 0x3c1758823113e 0x227a044c07f034e 0x238407b811100a2 0x208c1a981a70112))) (q (q (w 0xa4258800f05d6 0x12d42904089800a 0x12c41a981a70112 0x21aa051c0050052) (w 0x1044612834307ae 0x234c31583f5015e 0x227c4f380c90146 0xa42588353034e)) (q (w 0x22400282eb1046 0x9cc10a4005801e 0x22600c82d68053 0x3aa051c68710d6) (w 0x16d405180c913d2 0x180401482228147 0x9dc2f282b8815f 0x3c07ac005064a)))) (q (q (q (w 0x2c1c100818a81f3 0xe8c5828c5d10aa 0x23ec04e85d115ae 0xf0c13b8d1f01f2) (w 0xbac411887d0f66 0x2760078005064a 0x23ec5078aad04cd 0xaf403a8bb31516)) (q (w 0xcec42e80730126 0x208c04e82f10556 0x324c47e800f05d6 0x2b7a04ec005064a) (w 0xe5446980790a32 0x2a2c171805d01de 0x208c43e87b31766 0xcec049809d05d6))) (q (q (w 0x217415e8a0f11c2 0x3c002832505e2 0x3e6056822a80f3 0x3d600780f500f1) (w 0xe0c1e28213025d 0x29c44f8051073e 0x30a2053c82307ea 0x152c26684d9044a)) (q (w 0x45442e82fb014e 0x2c4c09d88d302de 0x3d447d8a4d020e 0x9dc35185e509ea) (w 0xd2404e80790cc6 0x208c0028325068e 0xbac09b800f05d6 0x1664988fd001e)))))))) (q (q (q (q (q (q (w 0x3e19683290299 0xd441ab83050865 0x1f8a03cc2ed038a 0x1dfa04ec005163e) (w 0x1f8c04e80df086e 0x12dc2324005800a 0x2bd40d8844a813b 0xbb417587e31046)) (q (w 0x1447f84a5013a 0xbb44c08d4a813b 0x29c02187e2814f 0x281a021c8fb013a) (w 0x22d442e409d99f2 0x23f404e882300ea 0x23fc02183b31926 0x10cc4924043800a))) (q (q (w 0x1442188fe813b 0x37e0028294814f 0x1f8c64080451045 0x21f43d980e51846) (w 0x2041d98c9311fa 0x3d600288ff00c2 0x208c17680450fc5 0x1ecc1648c8105a6)) (q (w 0xecc64988fd10fa 0x1447f80610102 0x45c42e410581ea 0x29c02281870fc6) (w 0x1841d9887d0f66 0x324c47e800511fe 0xbac6b982d2808b 0x3d408280451046)))) (q (q (q (w 0x11602180050102 0x2061758c8104b1 0x3d6264814513ad 0x2044118a8b01bd) (w 0xfc42e40df8086 0x5040538d3d0646 0x37c1f280f50e3e 0x75c1648499160a)) (q (w 0x3ac61187e311a6 0x1ecc22780c901ca 0x2a5447d800510fa 0x11402180811046) (w 0x36a2021cc9311fa 0x10c0c186910e86 0xcba002c00511fe 0x83457f404385e2))) (q (q (w 0xd4418283f2808b 0x9042b6408186ae 0x5d406e856c814f 0xc341208261001a) (w 0x7141a683f30272 0x13b405383aa81bb 0x5e4006813f027a 0xc540ea40a780ca)) (q (w 0xfe43f540df855e 0x4166f088a681eb 0x1d02083c2f308e9 0x107c6904115841a) (w 0x48e22c845b091a 0x4de64982510fd1 0x9aa09cc2f1046d 0x1fc0b7413f80ca))))) (q (q (q (q (w 0x51e2ec89108283 0xbbc083414d800a 0x5962788352820f 0x31f42588c190465) (w 0x14c46c81370206 0x1402989110bb2 0x28ea083c10700a7 0x239a0b4c0f70702)) (q (w 0x22941248bb907c2 0x5c606d832c82df 0x12c413c81ff0676 0x142e5816f1216) (w 0x41c488882900a6 0x17640024053826e 0x14c083814c82df 0xac1908b2a80a7))) (q (q (w 0x15242f284d9099a 0xbb40404107865a 0x8ac19d408183a2 0x5c20a6c4b106a6) (w 0x12c40a684f10602 0x1f342e587e7015a 0x53602980050102 0xb341618321065d)) (q (w 0x53404080f482e3 0x2b4176800e8103 0x142ec8080801f 0x5d62e58264829b) (w 0x2040c0c5cf0009 0x2b4219822a8103 0xc1419d8081121a 0x60e0a6882b00a6)))) (q (q (q (w 0x60c040800f1219 0x14c0a6882b01ea 0x20603f8352801f 0x1720a6c5cb0009) (w 0x2a2c10a8bc3110a 0x3e443082bd1766 0xbc4192859f19ca 0xcec049830507e6)) (q (w 0x35427840f9800a 0x2b406d40d586a6 0x21d436140db811a 0x3dc07882dd03ae) (w 0x2e840868e0b0af2 0x1ae406d8d770192 0x69c040820b1706 0x13c4136853b0a72))) (q (q (w 0x36e19483f306a6 0x60e2f2802b05f1 0x23941c781fd1535 0x2340838469071a) (w 0xcc41578861057a 0xd4c258802b059a 0xcb42f2818309e2 0x14c0a680f901b6)) (q (w 0x103c06140db801e 0x3e6194833b05b6 0x13c429e82e10185 0x12c407c83530652) (w 0xcea07cc14d04ca 0xb840b241078d4e 0x12c407c8107065a 0x5bc06d814d04ca)))))) (q (q (q (q (q (w 0x219435c878e81b7 0xd4c06a8c5b034e 0x246c06c83250102 0x82c1f988e901ee) (w 0x20ac44684f50652 0x3bc1ca88da81ab 0x17417181f50b1a 0x24c15e8a0f11d2)) (q (w 0xc94178833b10ca 0x236a02ec59f111a 0x23a423488a7080a 0x48c1c1838e81f3) (w 0x3dc54d81fd0402 0x22343e1890d01f2 0x36c415800f059a 0x2f0c1ec80ad000a))) (q (q (w 0xfcc15e817b1516 0xd4c4328bab0522 0xcc427882af058a 0xf3c166817105f2) (w 0x35402e832d0bca 0x36c41580050b3e 0x345a06ac00f00a6 0x10742b383db0d92)) (q (w 0x115c10082090c66 0x3dc06c824b08b6 0x3662cf85c703e6 0x1f0c27a820b11d2) (w 0x36c4158005111a 0x3e606a800f00a6 0x2b448682990209 0x3e4415805d065a)))) (q (q (q (w 0x14c00780db01aa 0xbac230400f800a 0x3c0b6800f0676 0x4f43d2400f9086) (w 0x1ac5d0877c80a7 0x34c50285cb0bae 0x12f40d885330b8a 0x1441f3811080bb)) (q (w 0xb3420b40d58b3e 0x2cc42e3883681b7 0x12dc50281b11742 0x7cc06989f106ea) (w 0x104c11340f98b3e 0x416135823d00ca 0x5600b80151329 0x154287809b0a59))) (q (q (w 0x1a4a02ac6d10eba 0x27419d4107868a 0x10945de409d860a 0x59625b825a8247) (w 0x2741a7873d06a1 0x210c6498146813b 0x1764453416d800a 0x142ec8d0c82f7)) (q (w 0xf6c1078cc08307 0x15442478ddd142a 0x60a0c4c5c7070a 0x59400580e905aa) (w 0x1e40bd85d90f86 0x1442182ed001e 0x60e2e7826481d3 0x3a60b6800501d2))))) (q (q (w 0x3a40c5c5d91055 0x48a074c843000a 0x23a400582b508da 0x8246488165057a) (w 0x243403c811710ca 0x5ec2f185d90f86 0x3a42c485a5028e 0x142a8800f1086)) (w 0xf3 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,66498742336049359281422377),(2,100),(5,1736788),(6,720660612707876892),(7,1032288),(8,68725651234845),(9,137990856974358),(10,4746623650768533358943263220957188),(11,128657491853475),(12,9298154425777264730137),(13,2454426603684506659755505062420486),(16,9298122885734654246974),(17,135248453877819),(18,9297992271449855631400),(20,38387527064137560246845446),(21,66527836299305),(22,3726571090403085459461),(23,545830198553894049587014005164584401420292),(27,6912548871),(28,11812544672),(29,572024229395660831),(30,596753595759243292466389712958),(31,801730352392929339),(32,117112149860396),(33,1126035162746282110),(34,463903200232374307),(39,1085471975478657068),(41,6899811951929358254104),(42,4371117577343685942157428867880360421936406532),(43,1253404),(44,10201727113),(45,136903425654868),(46,309515538777341530666057310233),(47,1416267479901598589648196869684263702346539014),(48,16980516908),(50,79724055724060),(51,112709404557340),(52,112159850864669),(53,68725584338964),(55,8892389110948283293792),(56,1126002723126591632),(57,596725184711102160631947927577),(58,66527366176809),(60,84121096085549),(61,4169401060404647665689),(62,468430990793400343),(63,10805313564),(64,104465416585244),(65,4464607518428148457545),(67,69827109331031),(68,9298154425775184355353),(69,132503702012000),(70,131955623403632),(71,508960090381066257),(72,11678236816),(74,1182071540035844929757387300300013553194156036),(75,21104030011616604854374119390912724998),(76,2535558722513586158553627894292486),(78,132503500431486),(79,3837251568588969656337),(80,1253397),(81,4320589038255030666069827419185177),(83,41874982201103597483019781765073305628),(84,10805747849),(85,8892321554207039815776),(86,1085498910292516905),(87,1416249783888377843108013113785004842677223428),(88,139104395190374),(90,41874089678505996270548743139671285764),(91,38387564173824331994382342),(92,14757800630218742456341),(94,14647120164676905934871),(95,53332488216599),(96,544758604907405215795451076616),(97,1085498366039932972),(98,8523595835),(99,53332622934033),(106,2454421647995119130965237207080976),(108,2454421654342754559788075266023430),(109,1126032410745487462),(110,5111692164127754290796168309211164),(111,1108018012035080318),(112,10000424988),(114,10268876828),(115,117108257234972),(117,14295408668),(118,2072672),(121,36573732668491525385429012),(122,83571205996568),(124,20106845316215669087773789013787516953),(125,138549807513658),(126,10256777042040805589010),(127,72845934849334901295808557),(128,101166412464172),(130,55617081717378794620551196),(131,139104999874588),(132,138550814384252),(133,164715276749269505043589932136083595927558),(135,21103948884453163779499441867626586118),(138,2150190460838804996962415229845508),(139,16174768281),(140,11602029756485432190695307541506420752190298857478),(141,311994441502340579984106831878),(142,138546786828312),(143,32039670540120756280557591),(144,689132663114227797),(146,11342651539),(147,2150123604822501335320604474130436),(148,8633913988944889970732),(149,5645374778431448457289),(150,18777394186686804703651223359893585924),(151,96768432898092),(152,11275272232),(154,3892641816),(155,983064),(156,102812793274396),(157,69826572050473),(158,102814740275228),(159,96766754390044),(160,14294974492),(161,120409073926299),(162,19948973277232295430979588),(164,3837125451857222901777),(165,5940563244048148340765),(166,1024113),(167,70730314890238214372327464),(168,1783460091014545414),(169,6862945468883338067997),(170,2250633395127130955784),(171,255037713424245772007684309001),(172,436900844995321877),(175,27807507726155288311701523),(176,409874299294556185),(177,12415467544),(178,299612018463058492315423449094),(179,88521089064988),(180,418882596047626248),(181,132502493798496),(182,8456699949),(183,1024045),(184,129205367980134),(185,990879889287708700),(186,131949784768552),(187,990876590350106652),(188,990879888884989980),(190,30528697656464971281874950),(191,5838741535),(192,925741),(193,131948173697064),(194,3320801258230648078359),(195,69825901060137),(196,20937795382504169216770673288988213293),(197,1134999471852462120),(198,1825605051164074658084740332044292),(199,1139515171880190122),(201,38385830008717125638815748),(204,1139545959749345443),(205,1126019766160744492),(207,8191327264458147356831),(208,572023680713678889),(210,16107044888),(213,72846451583385236186857516),(214,1085447233313153120),(215,9224214307853307084828),(217,684593326741225496),(220,1472735358306844738),(221,10805829660),(222,121510733455388),(223,102816082649132),(224,50033483874333),(225,10805829728),(226,10805780508),(227,10805714972),(228,69825498636347),(229,8322285640),(230,16980336668),(231,72845934651164423063601197),(232,10805780576),(233,8781505965829687066721),(237,136347764326428),(239,549493036313698323),(240,16644505720),(241,4685941401522220113956),(244,172881056208407446277950043467337009512452),(253,61030076661810),(264,828759099802148966),(268,968391026396627003),(270,6567261589164813189145),(278,16980287608),(279,139104999874765),(280,983107),(282,983047),(285,14499438113598726152196),(286,11812552748),(287,129204361715756),(288,102815814148140),(289,129205167022124),(291,95042822369422605874849095378625755881316057891258372),(294,131403116462125),(296,1253496),(299,6166129849513229754007018300112904),(301,299612018278591051578327932934),(303,970576426671518795110937862179),(306,16107044904),(308,11409653804),(309,11812306988),(311,12819111980),(312,1159776235367156213698873810316375612790456324),(315,69827377872958),(316,132507191197798),(318,131948912320597),(319,53332421550148),(320,32039855012065095822385156),(321,1080981021107961968),(322,4464621025926817808392),(323,2454384509794125036997727194652688),(325,118479416344720868509450246),(326,21104029996759813151870041613003784198),(334,10201563160),(337,11879653534),(338,14295719964),(340,11879653420),(342,2150158270166174160952600865849348),(343,16845856894),(354,16846119038),(358,16576921702),(359,76171550850009146992197660),(366,1783450743219552262),(368,132507191599230),(372,69822948098070),(376,12819325054),(378,68725584125981),(381,12819325072),(383,2576168110282718917629258481401862),(388,1416187164954275450548284808926752039459930116),(390,104466155389082),(406,130856783429758),(408,1126035161672564862),(410,92919873732652),(411,95668317437980),(412,138548398227514),(413,12818972798),(415,860289795087384703),(416,16980221980),(417,121510330736668),(418,139103053717532),(428,10872832067),(433,990910679573217442),(434,13355991186),(435,139103052759068),(437,139102986108952),(440,1837537374222630978),(443,102816149692460),(445,97926090784102505085403161),(446,98531291680774055216578577),(447,138552760795260),(451,179226167279687),(452,136353737015336),(453,179227241136199),(456,8670811985640207777820),(459,4464575992129567137828),(465,1783483732595408962),(466,33854018585810625528086567),(467,12550742164),(470,96768365895708),(471,170161290082639321332046295835908593729540),(472,172883715394664809134959163635221053808646),(473,16980516966),(474,13758644370),(477,8523726907),(478,1745049),(479,14698168466),(480,15771910290),(481,69825498177561),(485,46730922057736),(486,101166881701916),(489,833232458899841048),(490,837739357733183529),(493,1769970184934146093),(494,9297996752507615633449),(498,1765436344710070278),(499,20106683056931585618403839920205651984),(502,1053963823134769180),(503,9298212976966775767068),(504,1085496715362746412),(505,11879563308),(509,828731057423163460),(513,117108189233176),(515,12396716465226405969936),(516,12396716473473078755344),(517,132505178579040),(519,132505178087520),(528,132503500488748),(531,1182042952329055612507306158133875662343159812),(532,57179772624904),(533,1769972933713297474),(534,16912900141),(537,16174686366),(539,1335449),(540,1806001730732261442),(541,343040019959445603673264494712269998055440),(544,31435797966661145585754117),(545,172883715394664807623691199646945159692294),(553,1393962649985234075551967863123984768374456324),(554,4464440851153048338457),(559,16577650790),(560,101166412341344),(563,132503903141932),(564,119311441764448),(565,1769976782742306882),(568,1126004372997955628),(573,105785695238774409134817366),(580,139102516633696),(591,117108861214744),(593,262470491963644309505084358662),(600,16174686252),(601,18777394204017965253664563806349762566),(605,57181517406246),(611,1765480877145587718),(614,121510733455456),(620,121510330736736),(637,3726625152843020312601),(638,139104730939416),(640,314470925933374899177180954690),(642,65798935942198582099328728664627085318),(644,16980345043),(645,2576029446791042205071129763168260),(648,12483231802),(650,12752068652),(654,842274297199984684),(661,69823015378986),(666,16980287584),(667,122610379268192),(675,21103948884452559168907595572305928198),(678,16979787800),(681,30529029805961730265759748),(686,1126035161068486818),(687,837738258221506589),(689,2454426608218495019179771135467526),(693,117110337642592),(699,16980345016),(700,120960776315042),(705,132501419589676),(710,3837377677625611460613),(711,10268868666),(714,3800358068347996520473),(716,50583239368723),(717,3837377653436489867269),(753,508963389520060457),(768,19948788832312304915841028),(774,68726054076475),(775,76166901865147813826109465),(805,9335160489622052815001),(807,990909026882715794),(809,972895731105914939),(860,184665178854596613),(863,1108016363505238055),(865,14647012050793696116740),(868,262473817026188621641226010630),(874,3219725),(877,38387933104198906747781140),(880,1825629815405912092242252031639556),(881,31132275104545097275015172),(885,38387305919409498479984711),(889,3350807),(890,3219739),(894,2109620689871344523598971118075908),(897,3318049),(900,139102516625466),(901,3350821),(902,3186987),(909,828754700681248808),(911,3219773),(915,3350845),(917,139104999874656),(918,10872832007),(919,137997232594985),(921,3252549),(922,959368986084155450),(924,3252551),(927,277332120402588647808542720046),(928,262470491963644302907209203716),(946,250093207523047748132936032262),(949,10872832072),(951,2072811),(952,92369849565224),(958,277330608654923735874344075280),(963,132502493880422),(967,163425918354255128197714804740),(969,2072825),(972,136350314676344),(978,89070643593240),(981,14361993223),(986,1783487581624418370),(990,132503903019104),(996,116559574630424),(1002,138549337931900),(1025,14228062292),(1027,14228332628),(1040,9683574660186297661220975304873291996140981501956),(1042,2150158272886884602024854072377348),(1057,2072702),(1062,12483289155),(1063,102265454215226),(1066,4169432557562143907857),(1077,120960574849172),(1079,131952670646312),(1084,117111747002517),(1085,135802438246554),(1095,828755244061261848),(1114,2072763),(1164,508960089374457885),(1172,1458197),(1183,563003286043754525),(1184,11342651420),(1194,12349284424),(1197,14295695507),(1206,1507491),(1208,1335444),(1210,16175186089),(1213,1532088),(1214,97318121373740),(1216,1253523),(1217,12349284499),(1219,436895897662758932),(1222,1135009364772757533),(1225,544992186539212836),(1229,128657491853384),(1236,12550865044),(1240,8523309078),(1253,463926290177925156),(1254,409607),(1259,328785314464317460),(1268,3578997135614385790996),(1269,454914145604149268),(1270,454911396825079828),(1271,1004356049392238624),(1272,3837377677627759034388),(1273,3726679198787327729684),(1278,3726625148992582090772),(1280,16845832340),(1284,50583374045204),(1287,47832916967449),(1289,544758000333760900841534439432),(1295,463926292795432998),(1297,67626139820052),(1299,454910297112125460),(1300,1728660),(1301,3837359656632314044433),(1302,1532052),(1303,1384596),(1305,68725986779165),(1311,69827377741886),(1313,16107118697),(1315,69827377725500),(1323,3837377677628765667349),(1327,12752125985),(1334,16174678127),(1340,31435650392684366317953041),(1342,2576128491667288936085706539925510),(1349,3959808041),(1353,468418894219214865),(1356,3726625148994528288776),(1359,8523309094),(1363,60480052568105),(1365,563003286043729945),(1366,3763523139640452431888),(1375,1117021365079736440),(1376,14610226646838981910546),(1379,137451705688218),(1380,1053962173263855674),(1395,16912646268),(1399,1507349),(1401,2056340),(1404,50583239335955),(1405,46730989215763),(1410,436871705521192977),(1412,2576128492272046993798200480104454),(1413,68725584134173),(1415,56631627399209),(1417,572024230469492798),(1420,463926292661215268),(1424,436895898602283033),(1426,18611139252880031170941630281695674372),(1428,1677885447),(1432,53332421550100),(1434,1053962173263708200),(1435,1384469),(1439,11275501608),(1440,7971237063815741353522026489462790),(1441,21103969166863673719611631572235714566),(1442,69826572148783),(1445,69825498406943),(1454,427859558866821140),(1455,68725584339012),(1456,172883715394664809134922252139825038114846),(1457,5704802324),(1458,6174711875),(1460,982944339723124794798035222532),(1463,136347495235608),(1467,118780098020886115820675078),(1472,417813),(1473,2147688455),(1475,572010485097603104),(1480,81915763957768),(1483,837758601132458012),(1488,184663529318678545),(1496,2576168110887181895000464695066690),(1497,3959676953),(1501,468400752277348360),(1505,3837377657284981891077),(1508,67076786634811),(1512,16107339888),(1521,56629010063401),(1523,572024226845114394),(1527,3837377677625946963973),(1528,138002401026172),(1533,436893148413927445),(1535,9076798001593969721415),(1536,572010485097168925),(1537,2072669),(1538,36874525160251198638628890),(1542,572025878662840349),(1543,328785314866995220),(1545,16175186065),(1548,16174678097),(1551,10404391531424638001170),(1552,139100973129882),(1554,563003285104205849),(1560,3837359656632179630088),(1561,4685752250888431706147),(1562,436900845800628241),(1563,3726679198787327729689),(1564,1117008714118381652),(1570,9335169522662313492508),(1571,1531925),(1572,12064494896574430781444),(1595,3837377677625947004933),(1598,138555110064248),(1600,1384611),(1603,2550341651),(1606,1532073),(1609,249),(1614,572025878662717469),(1619,16980345019),(1623,1613965),(1624,982954919004692093313122091012),(1639,16644210808),(1644,3837377684775725506565),(1650,507911),(1654,16711852185),(1655,842265492248133660),(1665,1507386),(1668,12349284380),(1671,990910679707459788),(1679,69825498669118),(1681,454916894383251476),(1684,2271870063785038429046003443376148),(1685,3800470659438259503139),(1687,6899838970221339934748),(1693,1134996176539451420),(1695,138550814146618),(1696,101161244467268),(1709,47832917041177),(1717,57181517660167),(1723,120960776315028),(1727,463910896545333273),(1735,1108014715043799218),(1738,1117009816449097848),(1739,572010484828979225),(1741,69824827318297),(1746,101165337886748),(1751,562997787881611289),(1755,50583642480660),(1756,436896998315237401),(1776,36573732614434585961635865),(1778,14295720083),(1797,17044376592404)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2295020 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0xd4c1988197066d 0x37e15782f101be 0x44c1bc83db00a9 0x36e4069898702c2) (w 0x1560d884b7186e 0x74c0d782450499 0x18fc43d81c7061e 0xbc415780df06a6)) (q (w 0xd5c0e3833a81bf 0xb7c08840e9869e 0x15cc2b884270726 0x161c15e85510b8e) (w 0xaf40a886e28247 0x5464f7832c828f 0xa8c19d81bb06a1 0x58617580e90562))) (q (q (w 0x17643f5417b8316 0x1565d980548323 0x24c1ff833b02a1 0x48c36185e5028e) (w 0x11418b81b102be 0x6c4410802d1326 0xb42e385db062e 0x3c40eb86c8808b)) (q (w 0x324071810d0faa 0x24e3e18369089a 0x5f409380cb02b5 0x24c4c981ef04ba) (w 0x109402284a50956 0x229c0c4802d11d2 0x15400585db0b8e 0x1f0c0d88615057a)))) (q (q (q (w 0xc5c0c885d9111a 0x176441580fb02f6 0x1560758a2e808b 0x1140c140938fba) (w 0x5b400280791086 0x2ecc4324045801e 0x171c148811b01be 0x16143e187eb043e)) (q (w 0x1764104802b03e6 0x3ee2f1890c81bf 0x9c206fc0df0bb2 0x6c435c8585057a) (w 0xc4405681d28237 0x219415782f1058e 0x1f0c3f5888d0236 0x1142ec80fb01be))) (q (q (w 0x1403c884302da 0xabc0214045801e 0x11413c89748087 0x12dc12d88a680f3) (w 0x1e40c140df8f86 0x14421818b000a 0x3ee649891080f3 0x229a08dc2ed0139)) (q (w 0x7cc00781238eca 0x46c3f587c3000a 0x49e03c80450766 0xb8c06a832514bd) (w 0x378414882970876 0x167c0f98217057a 0x49c46d88a7111a 0x10c432811b0fd6))))) (q (q (q (q (w 0xb3400783b304f2 0x10e0028079008a 0x5b402188431219 0x10e0c080050bb2) (w 0x782022c2a90759 0x229a03cc13105d6 0x324002894113e6 0xbac517837f11b6)) (q (w 0x34ea08dc00f1086 0x20ac51782eb12da 0x9bc1ab41279086 0x51e15482eb0a2a) (w 0x1fac0938c37114d 0xbac1bf88db0236 0x210c00780051056 0x1fac17681088237))) (q (q (w 0x1e3a093c8430213 0x7b41e58c31028a 0x2a2c1b7876500a2 0x1f0c0a2c8a718ee) (w 0x2b9a0a8c59f111a 0x21940a8800b01d6 0x4e664989110272 0x223405a843b0f1d)) (q (w 0x4320a8c59f042e 0x167c10b8b050876 0x32c0a8833882b7 0x183c46d815b0192) (w 0x244409c81b10d72 0x210c08d81271926 0x46e021800f000a 0xc32074c4b101d1)))) (q (q (q (w 0x24c3e6412782ce 0x3a40ba409380ae 0x46c021800502c6 0x57e1b780988273) (w 0x69425880ad0c49 0x172c02181370272 0x692056c11b000a 0x276176809d0b96)) (q (w 0x74c1a785e507a5 0x2b1c09b84b101b6 0xb5a09cc2f1055e 0x172c3f34163893e) (w 0x27400887d10272 0x46c00780ad097a 0x9204ec043000a 0x92056c0e902c2))) (q (q (w 0x2b40ba402585d6 0x2740818043000a 0x2b6007811b0d0e 0x51c1a782f102a5) (w 0x1a1c08180250962 0x3c00280ad02ea 0x2b604e80430236 0x10c258813f0675)) (q (w 0x244170862481d3 0x3a41a981bb038e 0x10c649890b0962 0x2f8c13c8c1281d3) (w 0xc94178833b0a22 0x9aa09ccc931216 0xcb40cb814b014a 0xd4c0818aa70bca)))))) (q (q (q (q (q (w 0x27405680e90272 0x242c2588005001e 0x30a052c0431926 0x65c55f814b081a) (w 0x36c0b8832d058a 0x4e41a980a504f2 0x3c48584b101d2 0x27408180431926)) (q (w 0x1408d85cb015a 0x2340758bd0814b 0x2b408d804300e6 0x172c04e800f014a) (w 0xa0a06dc0050236 0x218415782f108e2 0x307a039c073011a 0x1bd4031815d0176))) (q (q (w 0x175c203874b0daa 0x27a4582810d017e 0x24fc25e80110d72 0x1ca031cc250362) (w 0x36c2e584bd0022 0x46c04e80ad014a 0x3e002800f0086 0xe8a021c22d11b1)) (q (w 0x7c6244073817a 0x7e1108387052e 0x33642e385db03d1 0x40c5b785890aa2) (w 0xcac15e800f000a 0x10c08b8511001e 0x324c11a82310766 0x327407d404380ae)))) (q (q (q (w 0x10e00780570086 0x242c676827d00b5 0x19dc62240438086 0x16e34b8c930d22) (w 0x65419f80850295 0xacc01c834f12f6 0x16c098803985d6 0x22d4288405b81f6)) (q (w 0xecc0078085830e 0x10c00780fb00b6 0x3ac500404382de 0x3ec13e800b020e) (w 0x142ec890b05de 0x1e4c07d405b8086 0x16c64e80431216 0x2cc40dc4043801e))) (q (q (w 0x2c64587801b070e 0xeec68f873e8037 0xa7202dc32b1516 0x634184409d80ae) (w 0xaf419581df1362 0x4cc57d40a58cde 0x10e43a086f9015b 0x2a7c68f81148177)) (q (w 0x2fe337832b03be 0x1d0431b818d1a55 0x19dc57c843d1592 0x7341a08c03116a) (w 0x15442c685c70d22 0x3245988b630b0a 0x2942e380ba81b7 0x36c0f781f70786))))) (q (q (q (q (w 0x176c0648b631662 0x3c2a8809d1ad6 0x29602180050b0a 0x22d405f86771591) (w 0xd6c34881cd0682 0x176c2c685c71326 0x161400785511ad6 0x28bc59f40bb800a)) (q (w 0x1405280bb03e6 0x229a052c09d0086 0x5f205dc0051632 0x2ec4538a270836) (w 0x15446b580c91662 0x223402180050b0a 0x29405d40bf814a 0x36e01282d88177))) (q (q (w 0x2fc05d80e983e6 0x2740818005014a 0x20ac07988a6814b 0x140648d3b0f0e) (w 0x3c05280b10086 0x48c05880da8177 0x2c43e18103000a 0x2ec052809d001e)) (q (w 0x29405880bb01d2 0x274081800f000a 0x3ac5798106814b 0x9205fc00b0177) (w 0x10b416988a71afe 0xa1c50941078206 0x229c1f6811580a2 0x26c443282c71b1e)))) (q (q (q (w 0x85c2cf81490876 0x41c22f83c301b6 0x21c474842501d2 0x29405f88db01d6) (w 0x10c002809d0206 0x3ac3ee409d801e 0x15c3ee40a581ca 0x142ec809c817f)) (q (w 0x6c425b8d28813b 0x5944cd40e981a6 0x1cb41e083bf076a 0x141768c811306) (w 0xc5c0c6852a820f 0x7cc2e3801a8237 0x35ac2ed811b1026 0x3c2c285990aa2))) (q (q (w 0x2cc41bc8005096e 0x21340648121130e 0x45c16c8005001e 0x41c06f82ed0766) (w 0xa7404e8043000a 0x3c25b8a468037 0x6e04e801b063a 0x145b280f901d1)) (q (w 0x6c04e84b70086 0x320424f8a2e8037 0x1c6a06fc01b0f92 0x7c4e540f985da) (w 0x8244c98397161e 0x1f3200fc58503e6 0x14043801f01f2 0x194c69f401f801e))))))) (q (q (q (q (q (q (w 0x236c474842508da 0x3c043801f0162 0x10c06f829d05da 0x19bc5e4401f8036) (w 0x19ec0cc855c81bf 0xbac1bf40f9858e 0x3c0818038820f 0x2da201cc01f013a)) (q (w 0xa0422a89e90406 0x171c4c985db0746 0x1a5c2728b34822f 0x12ec2b1411b8ede) (w 0x16142a88d6b0412 0x1a5c269811a8243 0xd6c08b411b9056 0x35ac60086b91326))) (q (q (w 0x6c400785510b0a 0x229a08bc00503e6 0x524002888d01aa 0x7cc08b859f0162) (w 0x6c401c800b0236 0x3c0218005003e 0x6e0b7801b013a 0x6c02183bd0119)) (q (w 0x109408a88a2803f 0xd1404383c311ca 0xe6132808d01d6 0x1f9c44280d51145) (w 0xe40d8800504ca 0x243400f87e70292 0x9940f98a43001e 0x1764021801b000a)))) (q (q (q (w 0x3b407d401b800a 0x1bf201cc01b003f 0x176c06b80cf095e 0x7cc3e189f104b6) (w 0x229c1b7882b0b3e 0xe40b58d09000a 0x6c07680f505da 0x10c2b5800a8087)) (q (w 0x10e00d80f505da 0x3c4f882550a55 0x229c1b7859d01a6 0x21940218039000a) (w 0x3b415983cd131a 0x27600d82eb0116 0x301424980f10dc1 0x283c06f89b11866))) (q (q (w 0xb433782bd0656 0x22343e180050aa2 0xacc1e6898d10ca 0x229c02182eb0116) (w 0x6c076800f013a 0x11a42128362805b 0xcac0e78a0f11d2 0x22c4328043057a)) (q (w 0x3b404e800b05d6 0x3c0168787000a 0x2d043a5402d8036 0x295c2ed84090aaa) (w 0x3cc1d08567019a 0x524453805106de 0x7cc021888d0f86 0x3b4016882b0b3e))))) (q (q (q (q (w 0x27601c80050036 0x3641f2850307b5 0x69c06088e902fe 0x7cc44687c301aa) (w 0x378414b829300a2 0x229c002859f001e 0x3fc415809d0016 0x6c0768043005a)) (q (w 0x2432016c039000a 0xe4016808d0a6a 0xacc1e6401b8036 0x2ddc607402d85d6) (w 0xe61c58aad0e6e 0x102c0e184330c55 0x10e2348d0f0156 0x173c00285d90035))) (q (q (w 0x131c51f401b800a 0x32044ad876a813b 0x82055c81905d6 0x86432832b0432) (w 0x1a4433c83411669 0x6c03040c18ede 0x33e13288a7019b 0x356002812b145d)) (q (w 0x79c03280590669 0x28bc69d826b047a 0x35406687eb186e 0x6c002897d019e) (w 0x184415405984ca 0x2c132801b00b2 0xc6c1bb885080b3 0x49402b876b0d1a)))) (q (q (q (w 0x12c425a800f0cc6 0xdbc1fd40658036 0x1417b8065019f 0x1daa032c05904ca) (w 0x3a408280e10f0e 0x12c43eb8a2f05d6 0x19603282650036 0x140328b3713d5)) (q (w 0x2062032c059096a 0x1417680cf819e 0x33a06ac06500b2 0x1403280d5004a) (w 0x41a012c0590d0e 0x3b4415806581da 0xf040348128819f 0x25b407188790152))) (q (q (w 0x22c016842108c2 0x99400d8a2f05d6 0xcfc14780c280d3 0x6c00781a30a6e) (w 0x2cd417d81aa8117 0x86426684d91026 0x3c00d8043035a 0x2a6067806904ca)) (q (w 0x116c10785f10519 0xe1450f8083013e 0x14007859d0aa2 0x9ec173408381ee) (w 0x13453e82ff098e 0x2c2c0b4842b1762 0x198c52385c50bae 0x20c07b8005001e)))))) (q (q (q (q (q (w 0x6fc0098070813f 0xd4c02787bd034e 0x4e163801b0962 0xc941a4803d05f5) (w 0x12c428e800f0026 0x13340a740138036 0x204c04183f10026 0x2a440f80f71b36)) (q (w 0x33c3c688150036 0x9943e68819001e 0x160a01ec0690262 0xf601e82650036) (w 0x25ec4b6831b0e69 0x13e51782eb01d6 0xb3a034c14d0079 0x1a4032407197e2))) (q (q (w 0x14d4437882a80cb 0xf6032803d0c2a 0x3c416e81f51961 0x2e844eb8e0b07ce) (w 0x4ec494859f1652 0xb1c244888d114e 0x196002803d001e 0x84395872f0e11)) (q (w 0xf407a800f00ca 0xddc3ea40658282 0x6c25884891bca 0x3a034c489121a) (w 0x14d403280690042 0xb9c160850a8043 0x32bc134406585ca 0x82034c01b088e)))) (q (q (q (w 0x9040344083829a 0x10600d85790082 0x1444eb80f1015d 0x3c00d80291786) (w 0x2142034c0050b3e 0x10442680690326 0x2ca470580291786 0x6c6bb80c91742)) (q (w 0xa6002859f001e 0x1061ac80690ed5 0x2142054c6830335 0x5c054884d00d2) (w 0x2e845948e0b0082 0x3c00d80c901c6 0x1364008801905ae 0x1a1c01484a5099a))) (q (q (w 0x4601e80210106 0x5e44280691145 0x6644d887500d1 0x3dc4eb801310a1) (w 0x382c00b80191b36 0x840418ba11652 0x44234803d001e 0x27c07b81548027)) (q (w 0x1e54428885900a2 0x175c2e2873e802f 0xbd40c38a8b0776 0x4c623884d002e) (w 0x1400780210106 0x4e0088469007a 0x4400984450111 0xfa008c0210d0e))))) (q (q (q (q (w 0xddc3e840138636 0x12c4164800f0026 0x29b401540138036 0x175c1d24017807a) (w 0x1f4417a8a9f0776 0x4c24f87d3145a 0x1f9c00d84b1002e 0x84002800f0106)) (q (w 0x2442008c1410022 0x4e0088c930a6a 0x12c451683771b29 0x324c009814d1216) (w 0x67a00bc0110036 0x8fc1a9833f0116 0x136455f823d00de 0x30e42348043099a))) (q (q (w 0x5c2888d9b11ce 0x4dc0a6890b0962 0x44218801b1926 0x119a008c00f0026) (w 0xef4008401385f6 0x1d04215825e8023 0x1d0200bca0900d6 0x2fba00cc0050b7e)) (q (w 0x7b400c402181ae 0x16640e085cd0dfa 0x142cf844106de 0x4044c187708053) (w 0x6c17681d112da 0x289c0f688248057 0x1f0c4468aef13fa 0x129425784c10d2e)))) (q (q (q (w 0xdbc01085bf1a82 0x290c176800512aa 0x4400d8583011a 0x160c04685cb0056) (w 0xae00280110036 0x382c01ec5bf1685 0x3c5d08b29000a 0x20641758576807f)) (q (w 0x17ac1be4041914e 0x2ca4705847b1686 0x18bc39c842b0eba 0x27b451385bf0f6a) (w 0x34c007859716c6 0x1304257802b01ea 0x1082021c00506de 0x20ac28a82eb04de))) (q (q (w 0x104021826501da 0x2062020c4a50036 0x1402089eb028e 0xac07a80d30036) (w 0x206406989ea8083 0x6c00281470f9a 0x10601580410986 0x4b2021c697114d)) (q (w 0x12bc02189fd03da 0x2d8c5948c77094a 0x34c00280410b3e 0x2c92021c02b01ea) (w 0x10a40f680430836 0x27f44f58a270742 0x31dc0e5836f00a2 0x167c5b18ba11652)))))))) (q (q (q (q (q (q (q (w 0x3d406980050082 0x1ae0a680438056 0x2d845d881a916b9 0x36dc4f58553002e) (w 0x2ca46d78af916ca 0x175c2e2866301a6 0x167c007806b0882 0x10c26180050082)) (q (w 0x1f5c2cc83ae802f 0x110400b87d30f0a 0x167c02184c30bae 0x5e002802b0082) (w 0x5e00b80110015 0xc9436d8b130421 0xbac1a680c91a76 0x223441582a9145e))) (q (q (w 0x3c00b807f0036 0x1061b386968057 0x20ac016802b0119 0xae00b80410022) (w 0x15bc1d24041829a 0x204c5af8399153e 0x2064009859d06de 0x179431383f5081e)) (q (w 0x205419285d704ee 0x994258802d06a6 0x1403f802b0082 0x4e00b801b001e) (w 0x2ecc1dd8201048d 0x26c454f832b057a 0xd9c57c87c310ca 0x4400d8003094a)))) (q (q (q (w 0x167c07a8c77002e 0xe002800f0026 0x2eec01c86c30a09 0xf2c1d0861d0802) (w 0x17341b780511532 0x19c038402b8b7e 0x31dc01581ca805b 0x1409d81a10b3e)) (q (w 0x329a015c00f0026 0x1f0c015403986ce 0x5c03f80030072 0xe4426400381ea) (w 0x3c00b8003111a 0xc00b80568007 0xe2c54c81ca8007 0x64c6ad87370096))) (q (q (w 0x20419283dd0476 0x2234432890d0962 0x31dc00180170036 0x4c2cf80f5001e) (w 0x34ec0064013800a 0x20409782410616 0x243400984b1005a 0x5c03f801b01da)) (q (w 0x160c486400d8006 0x3b400680030036 0x9da006c14d0007 0x12c4040832514da) (w 0x5c00d8011011a 0xe0068003001e 0x7d42b0856508a5 0xc005400d8b3e))))) (q (q (q (q (w 0x4e00f80038022 0x5e649800300f1 0x12c40028c1909f5 0xc00d868718fa) (w 0xc3f48003114a 0x9446498013002e 0xc00888030006 0x2e1c06381b68007)) (q (w 0x1c9421c870309f2 0xc25a800f0e46 0xc7c0c3805a8023 0x17142e5801b0022) (w 0xec5b2868d0bae 0x3c0028663096a 0x2a4c3be40118006 0x3c0ac8bfb09f2))) (q (q (w 0xab417240138006 0x10f431b811f139a 0x28400bcb651662 0xec2eb85c50206) (w 0x16642cf84410cc6 0xc25a800f000a 0x7e12881030022 0x9200bc013002d)) (q (w 0x10c400180050b96 0xa2a00fc01f004b 0x16840af402b89f2 0x22240128005114a) (w 0x9201cc0030f7e 0x78c18f40118022 0x29e41b88b090e4e 0x57c00680970886)))) (q (q (q (w 0x198c34685cb0036 0x2d942cf85d70b8a 0xc25a8005001e 0x9fc215400d804a) (w 0x88412b85650e2e 0xc401a806d00ee 0x1a342e58011001a 0x167c2eb85c50cc6)) (q (w 0x14007802516ca 0x5a006c003096a 0x175c2e2868d0b96 0x166401086630076) (w 0x1e1404c856502be 0x94002859f16ca 0x3400184b5001e 0xe45b2800d00ba))) (q (q (w 0x9400184b5000a 0x76c006cc93003e 0x1461b88a48023 0x324c09b80030022) (w 0x5e006811c8023 0x1f7a00fc0c90b1d 0x7c2a6402188be 0x3944d4401f802e)) (q (w 0x10dc427402585da 0x3f2018c0b3004a 0x1bb201cc201057e 0x1e52020c03908d6) (w 0x21c0208019004a 0x2d8c6918b310062 0x165c2a6801f17de 0x3c00880050006)))))) (q (q (q (q (q (w 0x1c3438e4019802e 0x2f9c18182390646 0x8042f484f9030a 0xeec062832b1362) (w 0x6c04382bd153e 0x445a2866f001a 0x6600c8003001e 0x223a00fc2ed1b49)) (q (w 0x6400f87cd05d6 0x15c01084fc8033 0x64337832b1626 0x440018087002e) (w 0xa43b54019801e 0x2d94176896d1302 0x440018019096e 0x25b43258794803f))) (q (q (w 0xdc174845f05da 0xcc01a87c30f56 0xa74007800d003e 0xbb4681401f801a) (w 0x2d2c23583e48043 0x2d9405b8021168a 0xc00c84b7011e 0x4d200cc00f000a)) (q (w 0x64019803505d2 0x3414e801f001e 0x1436187b48033 0x1be4056801f8402) (w 0xf0c09d802f0966 0x3c05b801918ee 0xc00880050b2e 0x26c4078801e8043)))) (q (q (q (w 0x2dc00c8c77153e 0x4400280030b2e 0x288c01f401f801e 0x12dc0d880d31232) (w 0x6405b801f0042 0x2d8a00fc00f0006 0x3c00f884d188e 0x2ca45c089cc803f)) (q (w 0x20aa00fc019003e 0x7c006801b028e 0x961d38cee8043 0x960128c8d1a5d) (w 0x204c5178c81172d 0xa600f801b004a 0x1afa017c01f0181 0x18fc1b285e50bd6))) (q (q (w 0xb4407083bb153e 0xbc1758a2f1902 0x86010800f0052 0x3c00280b70079) (w 0x288c48c803b0006 0x12dc0d880d3011e 0x6400780030042 0x213459080248043)) (q (w 0x3c001801b06be 0x92014c01f0032 0xba43ca8b2901a6 0xa40108033006a) (w 0x7c00c800f0036 0x2c1403488a68033 0x16400883c3188e 0x3c21880030032))))) (q (q (q (q (w 0x514432401f801a 0x142cf8017003e 0x10c4006801900b2 0x9f2008c0110006) (w 0x64001801b00c2 0x2c2008c011002f 0x443e187bb006e 0x10c4006801900b2)) (q (w 0x422008c00f0006 0x164008860f001a 0x10c400c8003001a 0x300c5b24011802e) (w 0x360068011111a 0x1c8c38f802b0871 0x1a342e2831f0bae 0x198c001801b000a))) (q (q (w 0x175c02d4011801e 0xc00785c50022 0x129400bc14d000a 0x2a7c1d283ba8033) (w 0x12a425c80530fa2 0x21ac6578177002e 0x53407589710032 0x3402b87dd0fd6)) (q (w 0x1e1200cc003001e 0x3400c87a7077a 0x6c022881c8033 0x64049401f801a) (w 0x3405f4019801a 0xe2c1b681b88043 0xff4002839f050a 0x142422640258006)))) (q (q (q (w 0x7140738179195e 0xd141b58029868a 0xbea00cc0190042 0x29417680dd014e) (w 0x1d446b88570962 0x71409b801f0342 0x34001800f0fba 0x1d42c7401f8036)) (q (w 0x6400f801901ce 0x7e0068093026e 0x4dc00680750365 0x34049801f0032) (w 0x6401480208033 0x7c05d87dc803f 0x200a00cc00d0032 0x49c097401f801a))) (q (q (w 0xfcc17d8091037e 0x333a010c1bb038e 0x7e00f80eb1926 0x193a014c00d0015) (w 0x840b9813d12e2 0x1eec1f880148043 0x1c004806d00ee 0xd0c0de80170002)) (q (w 0xf0c00d8021094a 0x640a6800f0006 0x12c405188508003 0xc00d800110c2) (w 0x17a000c019029a 0x3145458ce50b8a 0x14001832b0776 0x3ac0004007801e))))))) (q (q (q (q (q (q (w 0x600c814d000e 0x7b425484b90e81 0x321c22a85f10022 0x2a9c09080370b36) (w 0x21c00081870412 0x6400280030b3e 0x6f459a4001801e 0x9941f880210686)) (q (w 0x31413d805e800f 0x3c00183bb153e 0x142e280110013 0x2f9c05e8ac0802b) (w 0x242db81fb01e2 0x3415e83bb1362 0x3c00183c30cc6 0x5e01381128013))) (q (q (w 0x3c0da85270139 0x2e408640218006 0x28bc0034027817a 0x1c5178812800f) (w 0x54254800901d6 0x40a680030036 0x7408840078032 0xe1c1bd807d1326)) (q (w 0x3c0018087001a 0x264a004c0050b0a 0x241b98047002e 0x18e415f82c10d86) (w 0x1ccc39c8021004e 0x3421c83a30856 0x154400780870cc6 0xc25c84a9000a)))) (q (q (q (w 0x562e280048013 0x26c43068d1f00e5 0x2400885d70656 0x340038551002a) (w 0x3c00180050032 0x1c02a878c800f 0x14a408840018002 0x14461883a10876)) (q (w 0x129443588a706d2 0x1e002859f0006 0x10ec0a881f514f1 0x3c00189b101e2) (w 0x5da004c0050b3e 0x1f5409e839107de 0x24432802d058e 0x41c4b880db000e))) (q (q (w 0x6c006800301d6 0x7c01480010206 0x601480bb0032 0x3443882a51099) (w 0x2062000c001001e 0x3c331868d009e 0x1e0008003097a 0x1f345178787093d)) (q (w 0x2e0c08c8aaa8013 0x1c29983f70b8a 0x1413280090362 0x12f40a6800f0cc6) (w 0x4a003c0010006 0x32c3a081ed0216 0x14cc5c18c010076 0x6c0d880630d72))))) (q (q (q (q (w 0x167c25e814d0cc6 0xc0078001181a 0x1241ce4009800a 0xe41c587410d92) (w 0xdc41d186f30e72 0x1f5c01d83b109f2 0x12c41bb87a50166 0x1f9c3c287d1010e)) (q (w 0x28cc2e285d70012 0x1400d80070b3e 0x12f40a6800f0cc6 0x7e2003c0010006) (w 0x159c0ec811301a2 0x1df41bd85750136 0x3400d800f0dd6 0x40d880050aa2))) (q (q (w 0x1c2c1d187330006 0x24fc600811906e2 0x53433181b10a66 0xc6b58001097a) (w 0x142c2800f0aa2 0x4402787cc8023 0xc0078001181a 0xddc16381628023)) (q (w 0x243f387d10962 0x28cc2e285d70022 0x534002801b000e 0x28ba003c0010006) (w 0x1df440e809b1722 0x2aac60080090232 0x6c429985c50bae 0x53400387a70fba)))) (q (q (q (w 0x3c3318005001a 0x1e0008003097a 0x2d4300843b00c9 0x1ae40ad80c90196) (w 0x41c41583c30b3e 0x236c3e187eb0362 0x14000800d000e 0x2d0a003c003001e)) (q (w 0x1a540128661009a 0x3c04380050b7e 0x4001807b094a 0x33428082648013) (w 0x140078003010e 0x246400480aa8023 0x30041d98a4304ca 0x3c00180010362))) (q (q (w 0xcac02681568013 0x32415d87350226 0x28bc4b682d112f6 0x40d8800f05d6) (w 0x24008811b0006 0x40d88b830786 0x1c3438003001e 0x80442a40098806)) (q (w 0x24642df84a3012a 0x167c1e188a30276 0x6c46008b830d72 0xc00780050002) (w 0x28ac27a8bfe8023 0x2394057845f186a 0x2e0c35c859f0036 0x44407789e90196)))))) (q (q (q (q (w 0x21c00081b100a2 0x3c00180050786 0x140d88b830a8e 0x28a4000800f0006) (w 0xecc00889e90192 0x158a008c0030002 0xc0078005010e 0x1154163821c8027)) (q (w 0x82400988610b2a 0x44087806100ea 0x1c00081b11706 0xc00280090036) (w 0x1c343829d001e 0xef4003c00d0016 0x1c00688068013 0x323440a40078012))) (q (q (w 0x142ce839d00a2 0x21a4003835b06ba 0x1c007884d000e 0x241de87d28013) (w 0x1e006800710e2 0x12c464983770f31 0x242c6f280070036 0x324c00380050b96)) (q (w 0xc000855f000b 0x8c0074001800e 0x109422f80f90a22 0x90c55f4009800e) (w 0x63c11784710286 0xc9433d82c71842 0x239c0e48d970a22 0xc00089110012)))) (q (w 0x6c6498137001e 0x141ea4001800e 0x1c649800f0712 0xc04289108007) (w 0x1c64983890002 0x1c0068803001e 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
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
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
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
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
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
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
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
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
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
  intro h27 h28 h44 h54 h58 h59 h64 h66 h82 h90 h94 h96 h100 h113 h116 h122 h128 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u91 := (R u27 Z1341 27)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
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
  have u114 := (R (R (R (R (R Z2589 u82 82) u113 113) u116 116) u118 118) u122 122)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2295020 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3972,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u27 Z919 27),Z2030,Z2836⟩,⟨⟨(R u71 Z319 71),Z4093,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u71 Z1163 71),(R Z2274 u100 100),(R u121 Z3144 121)⟩,⟨⟨(R Z540 u91 91),(R Z4157 u114 114),(R Z540 u91 91),(R Z540 u91 91)⟩,(R Z1469 u157 157),Z2392,Z3472⟩,⟨(R u7 Z713 7),(R (R (R Z1761 u66 66) u100 100) u114 114),(R Z2646 u113 113),Z3866⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3992,(R u1 Z40 1),(R u1 Z40 1)⟩,(R (R Z994 u28 28) u148 148),(R u57 Z2083 57),Z2895⟩,⟨⟨(R u7 Z344 7),(R Z4109 u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1212,(R u101 Z2322 101),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z598,(R (R Z1522 u26 26) u32 32),Z2432,Z3601⟩,⟨(R u71 Z749 71),(R (R Z1844 u44 44) u164 164),Z2663,(R Z3916 u100 100)⟩⟩,⟨⟨⟨Z141,(R Z4011 u114 114),Z141,Z141⟩,Z1054,(R (R Z2142 u58 58) u170 170),(R u121 Z2940 121)⟩,⟨⟨(R u65 Z415 65),Z4125,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u57 (R u27 Z1251 27) 57),Z2347,Z3321⟩,⟨Z637,Z1594,Z2474,Z3665⟩,⟨Z791,(R u101 Z1899 101),(R u54 Z2755 54),Z3934⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4061,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1105,Z2219,Z3105⟩,⟨⟨(R u90 Z472 90),(R Z4141 u114 114),(R u90 Z472 90),(R u90 Z472 90)⟩,(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z2370,Z3388⟩,⟨(R Z676 u142 142),(R u37 (R u1 Z1678 1) 37),(R u54 Z2548 54),Z3754⟩,⟨(R u1 Z828 1),(R u101 Z1940 101),(R u54 Z2777 54),Z3953⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3976,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u27 Z926 27),Z2035,Z2843⟩,⟨⟨(R u71 Z328 71),Z4097,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u71 Z1171 71),(R u37 Z2281 37),(R u54 Z3166 54)⟩,⟨⟨Z551,Z4161,Z551,Z551⟩,(R Z1473 u157 157),Z2401,Z3495⟩,⟨(R u7 Z720 7),Z1788,Z2651,Z3897⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3996,(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R Z1018 u82 82) u116 116),(R u121 Z2100 121),(R (R Z2910 u116 116) u128 128)⟩,⟨⟨(R u71 Z365 71),(R Z4113 u100 100),(R u71 Z365 71),(R u71 Z365 71)⟩,(R u96 Z1219 96),Z2332,Z3251⟩,⟨Z609,(R u27 Z1565 27),Z2450,Z3608⟩,⟨Z759,(R u37 Z1879 37),Z2667,Z3922⟩⟩,⟨⟨⟨Z157,Z4015,Z157,Z157⟩,(R Z1072 u69 69),(R Z2166 u122 122),(R u121 Z3026 121)⟩,⟨⟨Z440,Z4129,Z440,Z440⟩,(R u121 (R u90 Z1270 90) 121),Z2353,Z3325⟩,⟨(R Z651 u69 69),(R u96 Z1638 96),(R Z2484 u128 128),Z3689⟩,⟨Z799,(R u37 Z1906 37),(R u54 Z2762 54),Z3938⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R Z4079 u100 100),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,(R (R (R Z1127 u82 82) u94 94) u118 118),Z2250,(R u57 Z3112 57)⟩,⟨⟨(R u90 Z482 90),Z4145,(R u90 Z482 90),(R u90 Z482 90)⟩,(R (R (R u27 Z1367 27) u59 59) u155 155),Z2374,Z3417⟩,⟨Z682,Z1712,Z2594,Z3773⟩,⟨(R (R Z859 u82 82) u113 113),(R u37 (R u7 Z1973 7) 37),Z2808,Z3957⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3980,(R u65 Z26 65),(R u65 Z26 65)⟩,Z947,(R Z2059 u100 100),Z2856⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4101,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1182,(R u37 Z2291 37),(R (R (R (R Z3206 u94 94) u118 118) u122 122) u128 128)⟩,⟨⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z4165,(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,(R Z1496 u94 94),Z2411,Z3521⟩,⟨(R Z728 u143 143),Z1819,Z2655,Z3901⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4003,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1028,Z2117,(R u57 Z2925 57)⟩,⟨⟨(R u71 Z370 71),Z4117,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u96 Z1225 96),Z2339,(R Z3260 u128 128)⟩,⟨(R Z621 u5 5),(R u27 Z1571 27),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3633⟩,⟨Z771,(R u37 (R Z1888 u5 5) 37),(R u54 (R u37 Z2710 37) 54),Z3926⟩⟩,⟨⟨⟨Z161,(R Z4053 u100 100),Z161,Z161⟩,(R u54 Z1080 54),Z2170,(R u121 Z3037 121)⟩,⟨⟨Z451,Z4133,Z451,Z451⟩,(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),Z2359,Z3352⟩,⟨Z659,(R (R u96 (R Z1655 u94 94) 96) u128 128),(R u57 Z2490 57),Z3703⟩,⟨(R u96 Z803 96),(R u54 (R u37 Z1911 37) 54),(R u54 Z2767 54),Z3944⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4085,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u7 Z1137 7),Z2256,(R u57 Z3123 57)⟩,⟨⟨(R u27 Z496 27),Z4149,(R u27 Z496 27),(R u27 Z496 27)⟩,(R u90 Z1434 90),Z2378,Z3427⟩,⟨(R Z699 u94 94),Z1727,(R (R Z2615 u59 59) u179 179),Z3814⟩,⟨Z876,(R u101 (R u71 Z1999 71) 101),Z2817,Z3961⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),(R Z3987 u100 100),(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,Z973,(R u57 Z2070 57),(R u54 Z2863 54)⟩,⟨⟨(R u7 Z340 7),(R Z4105 u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1195,(R u101 Z2310 101),Z3211⟩,⟨Z593,Z1509,Z2420,Z3550⟩,⟨(R u71 Z742 71),(R (R Z1839 u44 44) u164 164),Z2659,Z3912⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4007,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1046 u5 5),Z2135,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R u1 Z396 1),(R Z4121 u114 114),(R u1 Z396 1),(R u1 Z396 1)⟩,Z1231,Z2343,Z3317⟩,⟨Z628,(R u96 Z1582 96),Z2465,Z3645⟩,⟨(R Z782 u32 32),(R u101 Z1892 101),(R u101 Z2742 101),Z3930⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),Z4057,(R (R Z189 u66 66) u100 100),(R (R Z189 u66 66) u100 100)⟩,(R u54 Z1091 54),(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R Z3100 u116 116) u122 122) u128 128)⟩,⟨⟨(R Z464 u26 26),Z4137,(R Z464 u26 26),(R Z464 u26 26)⟩,(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),Z2366,Z3382⟩,⟨Z671,Z1659,(R u57 Z2503 57),Z3749⟩,⟨(R u1 Z814 1),(R u101 Z1933 101),(R u54 Z2771 54),Z3949⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4089,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u7 Z1146 7),Z2265,(R u121 Z3137 121)⟩,⟨⟨(R u27 Z509 27),(R Z4153 u114 114),(R u27 Z509 27),(R u27 Z509 27)⟩,(R u96 Z1438 96),Z2385,Z3446⟩,⟨(R Z704 u94 94),Z1732,(R (R Z2641 u113 113) u116 116),Z3823⟩,⟨(R Z885 u26 26),Z2025,Z2830,(R Z3968 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3973,(R u1 Z5 1),(R u1 Z5 1)⟩,Z921,Z2031,Z2837⟩,⟨⟨(R u71 Z320 71),Z4094,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u71 Z1165 71),(R Z2275 u100 100),(R u121 Z3149 121)⟩,⟨⟨Z546,Z4158,Z546,Z546⟩,(R Z1470 u157 157),Z2394,Z3473⟩,⟨(R u7 Z714 7),Z1765,Z2648,Z3868⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3993 u114 114),(R u1 Z41 1),(R u1 Z41 1)⟩,(R (R Z995 u28 28) u148 148),Z2086,(R (R (R Z2906 u116 116) u118 118) u128 128)⟩,⟨⟨(R Z360 u136 136),(R Z4110 u100 100),(R Z360 u136 136),(R Z360 u136 136)⟩,(R u96 Z1213 96),Z2325,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z599,(R (R Z1526 u26 26) u32 32),Z2434,Z3602⟩,⟨(R u71 Z751 71),(R u37 Z1873 37),Z2664,Z3919⟩⟩,⟨⟨⟨Z153,Z4012,Z153,Z153⟩,Z1058,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z2941 121)⟩,⟨⟨(R u65 Z418 65),Z4126,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u57 Z1253 57),Z2348,Z3322⟩,⟨Z644,Z1595,Z2476,Z3666⟩,⟨(R u96 Z794 96),(R u101 Z1901 101),(R u54 Z2757 54),Z3935⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4062,(R Z270 u5 5),(R Z270 u5 5)⟩,(R (R Z1123 u82 82) u94 94),Z2220,(R u57 Z3106 57)⟩,⟨⟨(R u90 Z476 90),Z4142,(R u90 Z476 90),(R u90 Z476 90)⟩,(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z2371,Z3390⟩,⟨(R Z677 u142 142),(R u101 (R u65 Z1692 65) 101),Z2551,Z3755⟩,⟨(R u1 Z830 1),Z1958,(R u54 Z2778 54),(R Z3954 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3977,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u27 Z928 27),Z2051,Z2847⟩,⟨⟨(R u71 Z330 71),Z4098,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u71 Z1172 71),(R u37 Z2285 37),(R u54 Z3178 54)⟩,⟨⟨Z557,Z4162,Z557,Z557⟩,Z1487,Z2404,Z3496⟩,⟨(R u7 Z722 7),Z1791,Z2652,Z3898⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3997,(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R Z1020 u82 82) u116 116),(R u121 Z2102 121),(R (R (R Z2911 u116 116) u118 118) u128 128)⟩,⟨⟨(R u71 Z366 71),Z4114,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u96 Z1222 96),Z2333,Z3257⟩,⟨Z615,(R u27 Z1566 27),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3612⟩,⟨Z762,(R u37 Z1880 37),Z2700,Z3923⟩⟩,⟨⟨⟨Z158,Z4016,Z158,Z158⟩,(R Z1075 u69 69),(R Z2167 u122 122),(R u121 Z3027 121)⟩,⟨⟨Z441,Z4130,Z441,Z441⟩,(R u121 (R u90 Z1271 90) 121),Z2354,Z3327⟩,⟨Z652,(R u96 Z1649 96),(R Z2485 u128 128),Z3690⟩,⟨(R u96 Z800 96),(R u37 Z1907 37),(R u54 Z2764 54),Z3939⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R Z4080 u100 100),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R (R (R Z1128 u82 82) u94 94) u118 118),Z2252,(R u57 Z3116 57)⟩,⟨⟨(R u90 Z485 90),Z4146,(R u90 Z485 90),(R u90 Z485 90)⟩,(R u96 (R u90 Z1431 90) 96),Z2375,Z3420⟩,⟨Z683,Z1723,Z2600,Z3774⟩,⟨Z865,(R u37 (R u7 Z1974 7) 37),Z2811,Z3958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3983,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z964 u91 91),(R Z2060 u100 100),Z2858⟩,⟨⟨Z334,Z4102,Z334,Z334⟩,Z1183,(R u37 Z2294 37),(R (R (R Z3207 u94 94) u122 122) u128 128)⟩,⟨⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z4166,(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,(R Z1497 u94 94),Z2414,Z3524⟩,⟨(R u71 Z733 71),Z1822,Z2656,Z3902⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4004,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1032,Z2122,(R u57 Z2926 57)⟩,⟨⟨Z387,Z4118,Z387,Z387⟩,(R u96 Z1226 96),Z2340,(R Z3261 u128 128)⟩,⟨(R Z623 u5 5),(R u27 Z1572 27),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3635⟩,⟨Z773,(R u101 Z1889 101),(R u37 Z2712 37),(R Z3927 u114 114)⟩⟩,⟨⟨⟨Z163,Z4054,Z163,Z163⟩,Z1081,Z2185,(R u121 Z3039 121)⟩,⟨⟨Z453,(R Z4134 u114 114),Z453,Z453⟩,(R (R (R u90 Z1337 90) u94 94) u122 122),Z2361,Z3359⟩,⟨Z663,(R (R u96 (R Z1656 u94 94) 96) u128 128),(R u57 Z2493 57),Z3706⟩,⟨(R u96 Z804 96),(R u54 (R u37 Z1913 37) 54),(R u54 Z2768 54),Z3946⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4086,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u7 Z1139 7),Z2259,(R u57 Z3124 57)⟩,⟨⟨Z497,Z4150,Z497,Z497⟩,(R u90 Z1435 90),Z2381,Z3430⟩,⟨(R Z701 u94 94),Z1728,(R (R Z2616 u59 59) u179 179),Z3816⟩,⟨Z877,(R u101 (R u71 Z2000 71) 101),Z2821,Z3964⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3989,(R u1 Z37 1),(R u1 Z37 1)⟩,Z976,(R u57 Z2074 57),Z2869⟩,⟨⟨(R u7 Z341 7),(R Z4106 u100 100),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1201,(R u101 Z2311 101),Z3226⟩,⟨Z595,Z1510,Z2424,Z3551⟩,⟨(R u71 Z745 71),(R (R Z1840 u44 44) u164 164),Z2660,Z3913⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4008,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1047 u5 5),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z2935 121)⟩,⟨⟨(R u1 Z398 1),Z4122,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1235,Z2344,Z3318⟩,⟨Z629,(R u96 Z1583 96),Z2468,Z3651⟩,⟨(R u96 Z787 96),(R u101 Z1895 101),(R u101 Z2746 101),Z3931⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u100 100),Z4058,(R (R Z190 u66 66) u100 100),(R (R Z190 u66 66) u100 100)⟩,(R u54 Z1094 54),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R Z3101 u122 122) u128 128)⟩,⟨⟨(R Z465 u26 26),Z4138,(R Z465 u26 26),(R Z465 u26 26)⟩,(R u27 Z1353 27),Z2367,Z3384⟩,⟨(R Z673 u142 142),(R u37 (R u1 Z1666 1) 37),(R u57 Z2506 57),Z3750⟩,⟨(R u1 Z817 1),(R u101 Z1935 101),(R u54 Z2772 54),Z3950⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4090,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u7 Z1148 7),(R Z2270 u100 100),(R u121 Z3138 121)⟩,⟨⟨(R u27 Z512 27),(R Z4154 u114 114),(R u27 Z512 27),(R u27 Z512 27)⟩,(R u96 Z1439 96),Z2386,Z3449⟩,⟨Z705,Z1734,(R (R Z2642 u113 113) u116 116),Z3824⟩,⟨(R Z889 u26 26),Z2026,Z2832,Z3969⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3974 u114 114),(R u1 Z6 1),(R u1 Z6 1)⟩,(R u27 Z922 27),Z2033,Z2839⟩,⟨⟨(R u71 Z321 71),Z4095,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1167 71),Z2276,(R u121 Z3150 121)⟩,⟨⟨Z547,Z4159,Z547,Z547⟩,(R Z1471 u157 157),Z2395,Z3475⟩,⟨(R u7 Z716 7),Z1773,Z2649,Z3895⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3994,(R u1 Z42 1),(R u1 Z42 1)⟩,(R (R Z996 u28 28) u148 148),(R u121 Z2093 121),(R (R (R Z2907 u116 116) u118 118) u128 128)⟩,⟨⟨(R u71 Z362 71),(R Z4111 u100 100),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1215,Z2329,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z602,Z1553,Z2435,Z3603⟩,⟨Z754,(R u37 Z1875 37),Z2665,Z3920⟩⟩,⟨⟨⟨Z155,Z4013,Z155,Z155⟩,Z1060,Z2156,(R u121 Z2944 121)⟩,⟨⟨(R u65 Z424 65),Z4127,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u57 Z1254 57),Z2349,Z3323⟩,⟨(R Z646 u69 69),(R Z1605 u91 91),Z2479,Z3668⟩,⟨(R u96 Z796 96),(R u101 (R Z1904 u69 69) 101),(R u54 Z2758 54),Z3936⟩⟩,⟨⟨⟨Z287,Z4063,Z287,Z287⟩,(R (R (R Z1124 u82 82) u94 94) u118 118),Z2221,(R u57 Z3110 57)⟩,⟨⟨(R u90 Z478 90),Z4143,(R u90 Z478 90),(R u90 Z478 90)⟩,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2372,Z3413⟩,⟨Z679,(R u101 (R u65 Z1698 65) 101),(R u54 Z2560 54),Z3756⟩,⟨(R Z833 u145 145),(R u37 (R u7 Z1962 7) 37),Z2806,Z3955⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3978,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u27 Z932 27),Z2053,Z2850⟩,⟨⟨(R u71 Z331 71),Z4099,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u71 Z1174 71),(R u37 Z2287 37),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z4163,(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,(R Z1494 u94 94),Z2406,Z3517⟩,⟨(R u7 Z723 7),(R Z1813 u100 100),Z2653,Z3899⟩⟩,⟨⟨⟨(R Z61 u130 130),Z3998,(R Z61 u130 130),(R Z61 u130 130)⟩,(R Z1021 u116 116),(R u121 Z2106 121),(R u57 Z2923 57)⟩,⟨⟨(R u71 Z368 71),Z4115,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u96 Z1223 96),Z2335,(R Z3258 u128 128)⟩,⟨Z618,Z1568,(R (R Z2457 u44 44) u176 176),Z3613⟩,⟨Z765,(R u37 Z1883 37),(R u54 (R u37 Z2703 37) 54),Z3924⟩⟩,⟨⟨⟨Z159,Z4051,Z159,Z159⟩,Z1076,(R Z2168 u122 122),(R u121 Z3028 121)⟩,⟨⟨Z444,Z4131,Z444,Z444⟩,(R u121 Z1279 121),Z2356,Z3328⟩,⟨Z653,(R u96 (R Z1653 u94 94) 96),(R Z2486 u128 128),Z3696⟩,⟨(R u96 Z801 96),(R u54 (R u37 Z1908 37) 54),(R u54 Z2765 54),Z3940⟩⟩,⟨⟨⟨(R u7 Z303 7),Z4083,(R u7 Z303 7),(R u7 Z303 7)⟩,Z1129,Z2253,(R u57 Z3117 57)⟩,⟨⟨(R Z488 u66 66),(R Z4147 u114 114),(R Z488 u66 66),(R Z488 u66 66)⟩,(R u96 (R u90 Z1432 90) 96),Z2376,Z3424⟩,⟨Z685,Z1724,Z2606,Z3811⟩,⟨Z868,(R u101 (R u71 Z1988 71) 101),Z2813,Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3985,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z969 u91 91),Z2064,Z2859⟩,⟨⟨(R u7 Z335 7),(R Z4103 u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,Z1189,(R Z2299 u173 173),(R (R (R Z3209 u94 94) u118 118) u122 122)⟩,⟨⟨Z583,Z4167,Z583,Z583⟩,(R Z1498 u94 94),Z2415,Z3545⟩,⟨(R u71 Z739 71),Z1825,Z2657,Z3907⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4005 u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1034,Z2124,(R u57 Z2927 57)⟩,⟨⟨(R u1 Z389 1),Z4119,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1227,Z2341,(R Z3262 u128 128)⟩,⟨(R Z625 u5 5),(R Z1577 u32 32),Z2462,Z3641⟩,⟨Z776,(R u101 Z1890 101),(R u37 Z2714 37),(R Z3928 u114 114)⟩⟩,⟨⟨⟨Z164,Z4055,Z164,Z164⟩,(R u54 Z1083 54),(R (R (R Z2191 u44 44) u59 59) u171 171),(R Z3050 u91 91)⟩,⟨⟨Z455,Z4135,Z455,Z455⟩,(R (R u90 (R Z1338 u82 82) 90) u122 122),Z2362,Z3373⟩,⟨Z664,(R (R u96 Z1657 96) u128 128),(R u57 Z2497 57),Z3743⟩,⟨Z806,(R u54 (R u37 Z1915 37) 54),(R u54 Z2769 54),Z3947⟩⟩,⟨⟨⟨(R u7 Z311 7),Z4087,(R u7 Z311 7),(R u7 Z311 7)⟩,(R u7 Z1143 7),Z2261,(R u121 Z3132 121)⟩,⟨⟨(R u27 Z499 27),Z4151,(R u27 Z499 27),(R u27 Z499 27)⟩,(R u90 Z1436 90),Z2382,Z3443⟩,⟨(R Z702 u94 94),Z1729,(R (R Z2618 u59 59) u179 179),Z3820⟩,⟨Z880,Z2011,Z2824,Z3966⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3990,(R u1 Z38 1),(R u1 Z38 1)⟩,Z982,(R u57 Z2076 57),(R u54 Z2875 54)⟩,⟨⟨(R u7 Z342 7),(R Z4107 u100 100),(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1206 u32 32),(R u101 Z2317 101),Z3231⟩,⟨Z596,Z1520,Z2427,Z3598⟩,⟨(R u71 Z746 71),(R (R Z1842 u44 44) u164 164),Z2661,Z3914⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4009,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1051,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z2937 121)⟩,⟨⟨(R u1 Z402 1),Z4123,(R u1 Z402 1),(R u1 Z402 1)⟩,(R u57 (R u27 Z1248 27) 57),Z2345,Z3319⟩,⟨Z631,(R u96 Z1588 96),Z2470,Z3661⟩,⟨Z788,(R u101 Z1896 101),(R (R Z2748 u113 113) u118 118),Z3932⟩⟩,⟨⟨⟨Z247,(R Z4059 u114 114),Z247,Z247⟩,(R u54 Z1095 54),Z2217,(R (R Z3102 u116 116) u122 122)⟩,⟨⟨Z467,Z4139,Z467,Z467⟩,(R u27 Z1355 27),Z2368,Z3385⟩,⟨(R Z674 u142 142),(R u37 (R u1 Z1672 1) 37),Z2511,Z3752⟩,⟨(R u1 Z821 1),(R u101 Z1936 101),(R u54 Z2773 54),Z3951⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z4091 u114 114),(R u7 Z316 7),(R u7 Z316 7)⟩,(R u7 Z1149 7),(R Z2271 u100 100),(R u121 Z3142 121)⟩,⟨⟨Z515,(R Z4155 u114 114),Z515,Z515⟩,Z1447,Z2388,Z3469⟩,⟨(R u7 Z707 7),Z1735,(R (R Z2643 u113 113) u116 116),Z3825⟩,⟨Z917,Z2028,Z2833,Z3970⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3975,(R u1 Z9 1),(R u1 Z9 1)⟩,Z924,Z2034,Z2841⟩,⟨⟨(R u71 Z327 71),Z4096,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u71 Z1169 71),(R u37 Z2278 37),Z3158⟩,⟨⟨Z548,Z4160,Z548,Z548⟩,(R Z1472 u157 157),Z2398,Z3488⟩,⟨(R u7 Z719 7),Z1787,Z2650,Z3896⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3995,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1017 u82 82),(R u121 Z2096 121),(R (R Z2909 u118 118) u128 128)⟩,⟨⟨(R u71 Z364 71),(R Z4112 u100 100),(R u71 Z364 71),(R u71 Z364 71)⟩,(R u96 Z1217 96),Z2330,(R (R Z3237 u59 59) u191 191)⟩,⟨Z605,(R u27 Z1564 27),Z2439,Z3604⟩,⟨Z758,(R u37 Z1876 37),Z2666,Z3921⟩⟩,⟨⟨⟨Z156,Z4014,Z156,Z156⟩,Z1064,(R Z2164 u122 122),(R (R u121 (R Z2945 u113 113) 121) u122 122)⟩,⟨⟨(R u65 Z431 65),Z4128,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u121 (R u90 Z1268 90) 121),Z2351,Z3324⟩,⟨(R Z647 u69 69),(R u96 Z1637 96),(R Z2482 u128 128),Z3670⟩,⟨(R u96 Z798 96),Z1905,(R u54 Z2760 54),Z3937⟩⟩,⟨⟨⟨Z293,Z4064,Z293,Z293⟩,(R (R Z1126 u94 94) u118 118),Z2222,(R u57 Z3111 57)⟩,⟨⟨Z479,Z4144,Z479,Z479⟩,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2373,Z3415⟩,⟨Z680,(R u101 (R u65 Z1703 65) 101),(R (R Z2565 u58 58) u178 178),Z3757⟩,⟨(R u65 Z849 65),(R u37 (R u7 Z1971 7) 37),Z2807,Z3956⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3979,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u27 Z935 27),Z2057,Z2855⟩,⟨⟨(R u71 Z332 71),Z4100,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u71 Z1175 71),(R u37 Z2290 37),(R (R (R Z3205 u118 118) u122 122) u128 128)⟩,⟨⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z4164,(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R Z570 u28 28) u44 44) u140 140)⟩,(R Z1495 u94 94),Z2408,Z3519⟩,⟨(R u7 Z725 7),(R Z1814 u100 100),Z2654,Z3900⟩⟩,⟨⟨⟨Z88,Z4001,Z88,Z88⟩,Z1023,Z2112,(R u57 Z2924 57)⟩,⟨⟨(R u71 Z369 71),Z4116,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1224,Z2336,(R Z3259 u128 128)⟩,⟨(R Z620 u5 5),Z1569,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3632⟩,⟨Z769,(R u37 Z1885 37),(R u54 (R u37 Z2706 37) 54),Z3925⟩⟩,⟨⟨⟨Z160,Z4052,Z160,Z160⟩,Z1078,(R Z2169 u122 122),(R u121 Z3036 121)⟩,⟨⟨Z447,Z4132,Z447,Z447⟩,(R u121 Z1280 121),Z2358,Z3351⟩,⟨Z655,(R (R u96 (R Z1654 u94 94) 96) u128 128),(R Z2487 u128 128),Z3701⟩,⟨Z802,(R u37 Z1910 37),(R u54 Z2766 54),Z3941⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4084,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u7 Z1135 7),Z2255,(R u57 Z3118 57)⟩,⟨⟨Z493,Z4148,Z493,Z493⟩,(R u96 (R u90 Z1433 90) 96),Z2377,Z3425⟩,⟨Z687,Z1726,Z2613,Z3813⟩,⟨Z871,(R u101 (R u71 Z1997 71) 101),Z2815,Z3960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3986,(R u65 Z33 65),(R u65 Z33 65)⟩,Z970,(R u57 Z2067 57),(R u54 Z2862 54)⟩,⟨⟨(R u7 Z339 7),(R Z4104 u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1194,(R u101 Z2304 101),(R (R (R (R Z3210 u94 94) u118 118) u122 122) u128 128)⟩,⟨Z585,Z1508,Z2418,Z3546⟩,⟨(R u71 Z740 71),Z1831,Z2658,Z3908⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4006,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1041,Z2126,(R u57 Z2928 57)⟩,⟨⟨(R u1 Z392 1),(R Z4120 u114 114),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u96 Z1228 96),Z2342,Z3263⟩,⟨Z626,(R u96 Z1581 96),Z2463,Z3644⟩,⟨(R Z779 u32 32),(R u101 Z1891 101),(R u37 Z2716 37),Z3929⟩⟩,⟨⟨⟨Z184,Z4056,Z184,Z184⟩,Z1087,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3052⟩,⟨⟨Z458,Z4136,Z458,Z458⟩,(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),Z2365,Z3380⟩,⟨Z665,(R (R u96 (R Z1658 u94 94) 96) u128 128),(R u57 Z2499 57),Z3746⟩,⟨Z811,(R u101 Z1932 101),(R u54 Z2770 54),(R Z3948 u100 100)⟩⟩,⟨⟨⟨(R u7 Z312 7),Z4088,(R u7 Z312 7),(R u7 Z312 7)⟩,(R u7 Z1145 7),Z2262,(R u121 Z3136 121)⟩,⟨⟨(R u27 Z503 27),Z4152,(R u27 Z503 27),(R u27 Z503 27)⟩,(R u96 Z1437 96),Z2383,Z3445⟩,⟨(R Z703 u94 94),Z1730,(R (R Z2619 u59 59) u179 179),Z3821⟩,⟨Z883,Z2022,Z2829,Z3967⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3991,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z992 u28 28) u148 148),(R u57 Z2080 57),(R (R Z2884 u64 64) u184 184)⟩,⟨⟨(R u7 Z343 7),(R (R Z4108 u100 100) u114 114),(R u7 Z343 7),(R u7 Z343 7)⟩,(R u96 Z1210 96),(R u101 Z2320 101),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z597,(R (R Z1521 u26 26) u32 32),Z2430,Z3599⟩,⟨(R u71 Z748 71),(R (R Z1843 u44 44) u164 164),Z2662,(R Z3915 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4010,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1053,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z2938 121)⟩,⟨⟨(R Z410 u137 137),Z4124,(R Z410 u137 137),(R Z410 u137 137)⟩,(R u57 (R u27 Z1250 27) 57),Z2346,Z3320⟩,⟨Z635,(R u96 Z1589 96),Z2472,Z3663⟩,⟨(R u96 Z790 96),(R u101 Z1898 101),(R u54 Z2754 54),Z3933⟩⟩,⟨⟨⟨Z264,Z4060,Z264,Z264⟩,(R Z1097 u150 150),Z2218,(R (R (R Z3104 u116 116) u122 122) u128 128)⟩,⟨⟨(R u90 Z469 90),Z4140,(R u90 Z469 90),(R u90 Z469 90)⟩,(R u27 Z1358 27),Z2369,Z3386⟩,⟨(R Z675 u142 142),(R u37 (R u1 Z1677 1) 37),(R u54 Z2547 54),Z3753⟩,⟨(R u1 Z827 1),(R u101 Z1938 101),(R u54 Z2776 54),Z3952⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4092 u114 114),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u71 Z1158 71),(R Z2273 u100 100),(R u121 Z3143 121)⟩,⟨⟨Z526,(R Z4156 u114 114),Z526,Z526⟩,Z1448,Z2389,Z3470⟩,⟨(R u7 Z710 7),Z1737,(R (R Z2644 u113 113) u116 116),Z3854⟩,⟨Z918,Z2029,Z2834,Z3971⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
