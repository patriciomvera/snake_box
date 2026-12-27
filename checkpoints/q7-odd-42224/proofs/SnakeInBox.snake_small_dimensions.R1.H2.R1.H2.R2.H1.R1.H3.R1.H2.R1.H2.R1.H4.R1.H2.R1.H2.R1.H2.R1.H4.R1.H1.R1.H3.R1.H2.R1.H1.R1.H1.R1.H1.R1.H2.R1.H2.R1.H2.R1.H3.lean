import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2245447 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1105999) (lf 155653) (lf 155653)) (lf 1035923583015338118) (lf 53331750395977) (lf 208915598884972)) (node (node (lf 1140957193) (lf 126455112319016) (lf 1140957193) (lf 1140957193)) (lf 62125695688745) (lf 136903761928345) (lf 3260687)) (node (node (lf 1261025489527668744) (lf 15435874371) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 1116998273120665752) (lf 9371954918371161129118) (lf 3522871)) (node (lf 53330676293661) (lf 98530627489893313900199942) (lf 7584194637) (lf 3424613))) (node (node (node (lf 4630814725) (lf 17046683655) (lf 4630814725) (lf 4630814725)) (lf 1400875) (lf 102157552558725185994768402) (lf 17114833121)) (node (node (lf 5570207763) (lf 131952938975276) (lf 5570207763) (lf 5570207763)) (lf 106114751783081) (lf 53332555817045) (lf 3195163)) (node (node (lf 10404368998033204142098) (lf 14228774996) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 139100906021021) (lf 1925283) (lf 3227975)) (node (lf 106113677861009) (lf 8560262142083443769540) (lf 1135037413930401964) (lf 3375473))) (node (node (node (lf 40134926016521) (lf 131951596797976) (lf 40134926016521) (lf 40134926016521)) (lf 1417261) (lf 118761551593620) (lf 16711950529)) (node (node (lf 46732801187861) (lf 138550545711156) (lf 46732801187861) (lf 46732801187861)) (lf 417827) (lf 123709890977949) (lf 3309863)) (node (node (lf 121506572181645) (lf 123159530176596) (lf 121506572181645) (lf 121506572181645)) (lf 483375) (lf 128108608413863) (lf 3342673)) (node (lf 29139809902627) (lf 1925327) (lf 9372026984762365821102) (lf 3375485))) (node (node (node (lf 9887797121270329483268) (lf 126454307012636) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1433647) (lf 136903762043093) (lf 3416479)) (node (node (lf 5838675991) (lf 109964048269376) (lf 5838675991) (lf 5838675991)) (lf 417831) (lf 53332690034775) (lf 3522861)) (node (node (lf 10805829787) (lf 139653010145376) (lf 10805829787) (lf 10805829787)) (lf 581699) (lf 8255299691) (lf 3277149)) (node (lf 95119098552483) (lf 14832738501) (lf 203417839091762) (lf 10469212167)))) (node (node (node (node (lf 548899) (lf 14362001415) (lf 548899) (lf 548899)) (lf 26940786647049) (lf 62127843385361) (lf 16980484317)) (node (node (lf 2214731785) (lf 139649252048936) (lf 2214731785) (lf 2214731785)) (lf 62125695672361) (lf 6241869907) (lf 3473683)) (node (node (lf 119309428072601) (lf 17046683715) (lf 119309428072601) (lf 119309428072601)) (lf 12617998490) (lf 53332689952801) (lf 3326271)) (node (lf 53330676293649) (lf 963883583378350214) (lf 62129722466349) (lf 3359079))) (node (node (node (lf 188423) (lf 94568200896536) (lf 188423) (lf 188423)) (lf 10994520702001000833058) (lf 46734814781461) (lf 17114800321)) (node (node (lf 15944596496403) (lf 102266661453876) (lf 15944596496403) (lf 15944596496403)) (lf 132503030833321) (lf 68725718605853) (lf 3391773)) (node (node (lf 120407194837147) (lf 15034081376) (lf 120407194837147) (lf 120407194837147)) (lf 106115557073053) (lf 23891640356) (lf 3424585)) (node (lf 2617548835) (lf 8560262142083443769480) (lf 69826572574823) (lf 3482023))) (node (node (node (lf 79791760605864921497911300) (lf 92369446043676) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 11068262641749675245580) (lf 52232641372183) (lf 1144050660901912768)) (node (node (lf 99516339658901) (lf 109963645616186) (lf 99516339658901) (lf 99516339658901)) (lf 169328347856932) (lf 123709890928845) (lf 3457321)) (node (node (lf 8117414157133615939732) (lf 138552693194836) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 8523309087) (lf 132506789404841) (lf 3424597)) (node (lf 3557072931) (lf 5436448837) (lf 62129856716849) (lf 3473789))) (node (node (node (lf 112161729937549) (lf 139648446742556) (lf 112161729937549) (lf 112161729937549)) (lf 7449468971) (lf 136903762043081) (lf 3522821)) (node (node (lf 118208171548823) (lf 117660629778496) (lf 118208171548823) (lf 118208171548823)) (lf 106115288703145) (lf 53332690001951) (lf 3326257)) (node (node (lf 14966579351) (lf 139653412798566) (lf 14966579351) (lf 14966579351)) (lf 5167980613) (lf 15906726059) (lf 3277151)) (node (lf 94569275629730) (lf 14832738445) (lf 136904768684216) (lf 11543085063)))) (node (node (node (node (lf 872488965) (lf 15435874311) (lf 872488965) (lf 872488965)) (lf 1333091880732508168) (lf 132505178546321) (lf 2089087)) (node (node (lf 5436088337) (lf 11543273516) (lf 5436088337) (lf 5436088337)) (lf 35737416572945) (lf 6376087579) (lf 3227927)) (node (node (lf 7969822186296669536392) (lf 117661166649416) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 106115557187765) (lf 12986944728738600452128) (lf 3440961)) (node (lf 106113677910173) (lf 44535120453701) (lf 68726792233005) (lf 3506535))) (node (node (node (lf 1237127) (lf 10201096216) (lf 1237127) (lf 1237127)) (lf 96218878664867) (lf 1531270608053633044) (lf 16980582641)) (node (node (lf 46732801122323) (lf 12080242740) (lf 46732801122323) (lf 46732801122323)) (lf 132503030800529) (lf 68725987057741) (lf 3178785)) (node (node (lf 1286173) (lf 16107823216) (lf 1286173) (lf 1286173)) (lf 139100905906333) (lf 195720318058532) (lf 3195211)) (node (lf 11208532131) (lf 876621) (lf 69826438291503) (lf 3391859))) (node (node (node (lf 900803498022609030) (lf 105563585773596) (lf 900803498022609030) (lf 900803498022609030)) (lf 11068532857727317475340) (lf 1540282755446259734) (lf 3195139)) (node (node (lf 98966516727957) (lf 117660227125306) (lf 98966516727957) (lf 98966516727957)) (lf 169328347742228) (lf 139103053717709) (lf 3195179)) (node (node (lf 1302559) (lf 131955757547606) (lf 1302559) (lf 1302559)) (lf 1581121) (lf 136905372803273) (lf 3359063)) (node (lf 29139809902597) (lf 6241755205) (lf 13577312605488510795824) (lf 3383707))) (node (node (node (lf 1302673) (lf 105564391079976) (lf 1302673) (lf 1302673)) (lf 16040468655) (lf 136904298930389) (lf 3227913)) (node (node (lf 18143619768341) (lf 16644571200) (lf 18143619768341) (lf 18143619768341)) (lf 136901614280873) (lf 105785658223678075989245982) (lf 3473717)) (node (node (lf 53328528793629) (lf 16913465468) (lf 53328528793629) (lf 53328528793629)) (lf 46734412128261) (lf 1941613) (lf 3408225)) (node (lf 6912548903) (lf 647239) (lf 8389615675) (lf 12482723847)))) (node (node (node (node (lf 2483134469) (lf 2031623) (lf 2483134469) (lf 2483134469)) (lf 8560081976655523119240) (lf 5704933395) (lf 17114718431)) (node (node (lf 14026940553) (lf 116559775957036) (lf 14026940553) (lf 14026940553)) (lf 91880723694654925561987088) (lf 14832853147) (lf 3424537)) (node (node (lf 32437673631771) (lf 16644636744) (lf 32437673631771) (lf 32437673631771)) (lf 103916399665309) (lf 15101304993) (lf 3547567)) (node (lf 106113677893785) (lf 1477224663142154308) (lf 132507057627309) (lf 3211631))) (node (node (node (lf 22541666164741) (lf 116558433779736) (lf 22541666164741) (lf 22541666164741)) (lf 102816082649251) (lf 121510330671253) (lf 16980517057)) (node (node (lf 29138736029701) (lf 123157382692916) (lf 29138736029701) (lf 29138736029701)) (lf 3959857203) (lf 68725718556701) (lf 3522851)) (node (node (lf 10478164982626875768844) (lf 16913129596) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 4362559519) (lf 196819964190758) (lf 3342667)) (node (lf 1368227) (lf 1695949) (lf 140203907735783) (lf 3449251))) (node (node (node (lf 24740957921293) (lf 13892812828) (lf 24740957921293) (lf 24740957921293)) (lf 8707655931444491223180) (lf 118761685827734) (lf 3285391)) (node (node (lf 17044108140563) (lf 16644522042) (lf 17044108140563) (lf 17044108140563)) (lf 103366442524836) (lf 9298167940976811344028) (lf 3375405)) (node (node (lf 6375596059) (lf 126458870415456) (lf 6375596059) (lf 6375596059)) (lf 12953526449) (lf 1080992019110232232) (lf 3490135)) (node (lf 3557138469) (lf 7315496973) (lf 8892402629997261095088) (lf 3506559))) (node (node (node (lf 1433759) (lf 13892911144) (lf 1433759) (lf 1433759)) (lf 1450033) (lf 136903762026649) (lf 3326221)) (node (node (lf 10330320810210796666888) (lf 1695811) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 136902151184537) (lf 140202699612375) (lf 3408183)) (node (lf 35736342732825) (lf 13691846853) (lf 8389501035) (lf 3514795)) (node (lf 96218610196643) (lf 1695943) (lf 114248139091603012690067514) (lf 1105987))))) (node (node (node (node (node (lf 286725) (lf 1695879) (lf 286725) (lf 286725)) (lf 1384489) (lf 62128917192781) (lf 208915598884956)) (node (node (lf 2214731789) (lf 131952670539816) (lf 2214731789) (lf 2214731789)) (lf 62126769446959) (lf 9150593986187843141784) (lf 3293455)) (node (node (lf 88520954929301) (lf 16107044931) (lf 88520954929301) (lf 88520954929301)) (lf 1531963) (lf 1843297) (lf 3359035)) (node (lf 35736342700049) (lf 98531217785703672605851654) (lf 7584194605) (lf 3457381))) (node (node (node (lf 78582687194285503361908741) (lf 17046757502) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 58827026571307) (lf 1744981) (lf 17114833089)) (node (node (lf 1812127763) (lf 16644407340) (lf 1812127763) (lf 1812127763)) (lf 132503030849705) (lf 68725987057755) (lf 3244315)) (node (node (lf 10404369013426501156891) (lf 14362001487) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 106115557138605) (lf 15705358498) (lf 3342663)) (node (lf 123708011454617) (lf 7969930299079227113608) (lf 1957999) (lf 3408241))) (node (node (node (lf 40134926082057) (lf 16644243480) (lf 40134926082057) (lf 40134926082057)) (lf 26941055131685) (lf 120960574849172) (lf 16175079617)) (node (node (lf 46732801122309) (lf 139650057355316) (lf 46732801122309) (lf 46732801122309)) (lf 417811) (lf 139103053766869) (lf 3375401)) (node (node (lf 121508719730837) (lf 126458065109076) (lf 121508719730837) (lf 121508719730837)) (lf 483359) (lf 16040911047) (lf 3277139)) (node (lf 2751766563) (lf 1925339) (lf 1974385) (lf 3391869))) (node (node (node (lf 95118293082253) (lf 131951865233436) (lf 95118293082253) (lf 95118293082253)) (lf 3288719399) (lf 119311441764505) (lf 3449251)) (node (node (lf 5838659603) (lf 12885549120) (lf 5838659603) (lf 5838659603)) (lf 417815) (lf 69825498701915) (lf 3178801)) (node (node (lf 10805829783) (lf 131956831289446) (lf 10805829783) (lf 10805829783)) (lf 680003) (lf 7449960491) (lf 3162463)) (node (lf 99517145063587) (lf 15906480325) (lf 16712016089) (lf 10470088732)))) (node (node (node (node (lf 9518817198302440767492) (lf 14362402902) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 10920688686960707141640) (lf 62128917192721) (lf 16980484285)) (node (node (lf 3288473609) (lf 98967589650476) (lf 3288473609) (lf 3288473609)) (lf 35737416605713) (lf 6241869851) (lf 3490067)) (node (node (lf 6789122479188201341064) (lf 13422420040) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 103366643761306) (lf 53332555735073) (lf 3350935)) (node (lf 87045020344130017658339344) (lf 1035941177416278150) (lf 8389501005) (lf 3408231))) (node (node (node (lf 319495) (lf 98966247473176) (lf 319495) (lf 319495)) (lf 10994736874783114616866) (lf 51132995510293) (lf 17114734817)) (node (node (lf 29138736029715) (lf 105565196386356) (lf 29138736029715) (lf 29138736029715)) (lf 106114751766673) (lf 53332555767885) (lf 3440925)) (node (node (lf 120409073885339) (lf 15435874383) (lf 120409073885339) (lf 120409073885339)) (lf 103915996946589) (lf 195720318058532) (lf 3457353)) (node (lf 2885984291) (lf 8560262142083443753096) (lf 62129856897071) (lf 3506545))) (node (node (node (lf 92919001391241) (lf 94568469331996) (lf 92919001391241) (lf 92919001391241)) (lf 11068532859376786292772) (lf 1540282755446358086) (lf 1135043461647171776)) (node (node (lf 117108525703317) (lf 12482895930) (lf 117108525703317) (lf 117108525703317)) (lf 169328347856916) (lf 139103322218709) (lf 3506473)) (node (node (lf 8117414157133615939724) (lf 139652204838996) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 1040431) (lf 136904835915977) (lf 3473749)) (node (lf 29140078370853) (lf 6241787981) (lf 62129722499121) (lf 3506557))) (node (node (node (lf 253969) (lf 94569274638376) (lf 253969) (lf 253969)) (lf 385063) (lf 119311441666201) (lf 3547567)) (node (node (lf 86871620378758) (lf 123158187999296) (lf 86871620378758) (lf 86871620378758)) (lf 106115288703129) (lf 69825498701855) (lf 3375413)) (node (node (lf 1318945) (lf 16644964464) (lf 1318945) (lf 1318945)) (lf 5704851525) (lf 1958123) (lf 3318163)) (node (lf 1368103) (lf 15906480269) (lf 8523849851) (lf 11543830572)))) (node (node (node (node (lf 1409359877) (lf 15436144742) (lf 1409359877) (lf 1409359877)) (lf 1333091880732491784) (lf 8855446076609906966672) (lf 8523833455)) (node (node (lf 5436219409) (lf 109962706092076) (lf 5436219409) (lf 5436219409)) (lf 62126769446953) (lf 6107586587) (lf 3277079)) (node (node (lf 7969822190145161576584) (lf 123158724870216) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 106115557187757) (lf 1585320401457250336) (lf 3473729)) (node (lf 123705863954589) (lf 40136939708425) (lf 132507057873069) (lf 3539303))) (node (node (node (lf 1368199) (lf 109961363914776) (lf 1368199) (lf 1368199)) (lf 102816082665643) (lf 12544200348022960848916) (lf 16980582625)) (node (node (lf 15944596496389) (lf 13893009460) (lf 15944596496389) (lf 15944596496389)) (lf 8855301943827497320592) (lf 53332555702301) (lf 3424547)) (node (node (lf 51129237020685) (lf 2031695) (lf 51129237020685) (lf 51129237020685)) (lf 9298023808194401632412) (lf 1892455) (lf 3244363)) (node (lf 11476967587) (lf 876611) (lf 110621361578709332567638062) (lf 3424627))) (node (node (node (lf 900812294115631238) (lf 10469531676) (lf 900812294115631238) (lf 900812294115631238)) (lf 11068532859376786243596) (lf 122060287959238) (lf 3227907)) (node (node (lf 116558702772373) (lf 123157785346106) (lf 116558702772373) (lf 116558702772373)) (lf 103916265447573) (lf 121510330736797) (lf 3244331)) (node (node (lf 2214846487) (lf 16644751446) (lf 2214846487) (lf 2214846487)) (lf 4362477601) (lf 136905372803241) (lf 3408215)) (node (lf 3557105701) (lf 7315497029) (lf 1657386792661942320) (lf 3408255))) (node (node (node (lf 1433745) (lf 11274838056) (lf 1433745) (lf 1433745)) (lf 11745452199) (lf 123709622493337) (lf 3178765)) (node (node (lf 13745439023113) (lf 138551351017536) (lf 13745439023113) (lf 13745439023113)) (lf 136901614280857) (lf 123710025195735) (lf 3506485)) (node (node (lf 35736342749209) (lf 17047683198) (lf 35736342749209) (lf 35736342749209)) (lf 5704818693) (lf 7584194667) (lf 3440993)) (node (lf 6912532515) (lf 778319) (lf 8523833451) (lf 12483354682)))) (node (node (node (node (lf 4630618117) (lf 2031751) (lf 4630618117) (lf 4630618117)) (lf 8560118005452542083208) (lf 6107619411) (lf 17114710238)) (node (node (lf 11879587985) (lf 117659287601196) (lf 11879587985) (lf 11879587985)) (lf 91882494582086001678942224) (lf 14967070875) (lf 3473689)) (node (node (lf 32437539397651) (lf 138551887888456) (lf 32437539397651) (lf 32437539397651)) (lf 139100906021045) (lf 8302034753247350751392) (lf 3178821)) (node (lf 123705863938201) (lf 1477220814650114056) (lf 139104127393965) (lf 3285391))) (node (node (node (lf 40133852209157) (lf 117657945423896) (lf 40133852209157) (lf 40133852209157)) (lf 129205167022243) (lf 120960776315076) (lf 16980385985)) (node (node (lf 46730922074117) (lf 126455917625396) (lf 46730922074117) (lf 46730922074117)) (lf 3557187619) (lf 68725718491165) (lf 3178789)) (node (node (lf 86322065875085) (lf 17046683727) (lf 86322065875085) (lf 86322065875085)) (lf 532527) (lf 196819494158374) (lf 3178833)) (node (lf 1400995) (lf 1794253) (lf 140203773485287) (lf 3187075))) (node (node (node (lf 24740957888517) (lf 116558702215196) (lf 24740957888517) (lf 24740957888517)) (lf 8707709976289488486540) (lf 122060220711062) (lf 3293443)) (node (node (lf 1677910035) (lf 138550948364346) (lf 1677910035) (lf 1677910035)) (lf 103366442524820) (lf 9298167940976811278492) (lf 3391789)) (node (node (lf 253975) (lf 131956428636256) (lf 253975) (lf 253975)) (lf 12953526433) (lf 1925227) (lf 3539287)) (node (lf 3020201989) (lf 14027432133) (lf 1007699) (lf 3539327))) (node (node (node (lf 1695919) (lf 116559507521576) (lf 1695919) (lf 1695919)) (lf 35737416622125) (lf 136904298930377) (lf 3162383)) (node (node (lf 1261025489527685140) (lf 14227767363) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 136901614182553) (lf 140202699579551) (lf 3424567)) (node (lf 53328528777241) (lf 14228750533) (lf 7315742765) (lf 3539297)) (node (lf 127004935774371) (lf 1827023) (lf 2072701) (lf 13422362631))))) (node (node (node (node (node (lf 286727) (lf 14227767303) (lf 286727) (lf 286727)) (lf 26940786663461) (lf 62128917192777) (lf 1711436586065690716)) (node (node (lf 3288473613) (lf 16644374568) (lf 3288473613) (lf 3288473613)) (lf 35737416605737) (lf 1794139) (lf 3326223)) (node (node (lf 84122774184073) (lf 2031683) (lf 84122774184073) (lf 84122774184073)) (lf 11585104749883086422042) (lf 53332690051153) (lf 3211583)) (node (lf 53328528744465) (lf 98531217821735768159698950) (lf 68727060930637) (lf 3506533))) (node (node (node (lf 1105927) (lf 85772107743256) (lf 1105927) (lf 1105927)) (lf 58826892337187) (lf 51132995625029) (lf 17114800369)) (node (node (lf 82814444134824463330082835) (lf 138550008840236) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 106114751766697) (lf 53332555816989) (lf 3277083)) (node (node (lf 10404369013426501148690) (lf 14362992726) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 106115557138589) (lf 7315431461) (lf 3375433)) (node (lf 8265006124671624773776) (lf 8560226109437932765320) (lf 62129856929895) (lf 3441009))) (node (node (node (lf 79790579942186610048679940) (lf 138548666662936) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 26941055082509) (lf 1761367) (lf 1144052860462170336)) (node (node (lf 83418980732527781374738436) (lf 105565599039546) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 3959840803) (lf 121510733455517) (lf 3408169)) (node (node (lf 6936696433977169445004) (lf 131955623329876) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 1040443) (lf 1071984270166769830) (lf 3375445)) (node (lf 29140078338083) (lf 128657491869900) (lf 62129856946257) (lf 3416479))) (node (node (node (lf 112711552966797) (lf 16644276252) (lf 112711552966797) (lf 112711552966797)) (lf 401455) (lf 136904298930391) (lf 3482023)) (node (node (lf 5838725143) (lf 13893107776) (lf 5838725143) (lf 5838725143)) (lf 319511) (lf 53332690034719) (lf 3211569)) (node (node (lf 10671579287) (lf 16644882534) (lf 10671579287) (lf 10671579287)) (lf 1613893) (lf 13355992209000642732074) (lf 3211615)) (node (lf 99517413499043) (lf 13758931085) (lf 16712016057) (lf 11274616839)))) (node (node (node (node (lf 1335431) (lf 15033171975) (lf 1335431) (lf 1335431)) (lf 1333091880732508196) (lf 101553310987325458780586000) (lf 16980353213)) (node (node (lf 5435957257) (lf 102266124582956) (lf 5435957257) (lf 5435957257)) (lf 62126769446957) (lf 6376087635) (lf 3178773)) (node (node (lf 7969714099905612644488) (lf 13893173320) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 103366643761306) (lf 1585320401457348688) (lf 3375425)) (node (lf 87046200935750735069642768) (lf 1035945575865442438) (lf 8389500973) (lf 3424615))) (node (node (node (lf 581639) (lf 102264782405656) (lf 581639) (lf 581639)) (lf 10994736881380318609451) (lf 1531274456545771588) (lf 17114734785)) (node (node (lf 46730922074131) (lf 12080144436) (lf 46730922074131) (lf 46730922074131)) (lf 106114751733905) (lf 68725987057749) (lf 3490077)) (node (node (lf 119857371906203) (lf 15436734566) (lf 119857371906203) (lf 119857371906203)) (lf 139100905971885) (lf 23891312676) (lf 3490121)) (node (lf 2886000675) (lf 630851) (lf 69826572574767) (lf 3539313))) (node (node (node (lf 110512261177481) (lf 98966515908636) (lf 110512261177481) (lf 110512261177481)) (lf 90673421184014633310388236) (lf 1540282755446358038) (lf 3162371)) (node (node (lf 117110136316053) (lf 13893058618) (lf 117110136316053) (lf 117110136316053)) (lf 1387137825643986964) (lf 123709890928797) (lf 3522857)) (node (node (lf 8117414155484147122316) (lf 123159664394326) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 1040415) (lf 136904835915945) (lf 3490133)) (node (lf 24741763391493) (lf 7315529805) (lf 1657386792662171728) (lf 3539325))) (node (node (node (lf 9961593105864873607174) (lf 98967321215016) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 7449468967) (lf 136903762043033) (lf 3178761)) (node (node (lf 117658348609670) (lf 126456722931776) (lf 117658348609670) (lf 117658348609670)) (lf 136902151184565) (lf 105785658228184424664121374) (lf 3391797)) (node (node (lf 18144022470681) (lf 138554572243056) (lf 18144022470681) (lf 18144022470681)) (lf 4899512325) (lf 16040943787) (lf 3342687)) (node (lf 2751782947) (lf 1695823) (lf 8389615723) (lf 12080021511)))) (node (node (node (node (lf 2483101701) (lf 16107044871) (lf 2483101701) (lf 2483101701)) (lf 6789194545579406164104) (lf 5839167571) (lf 8523735135)) (node (node (lf 10805715085) (lf 11543371820) (lf 10805715085) (lf 10805715085)) (lf 62125695639569) (lf 104576584825608357357961242) (lf 3375385)) (node (node (lf 7969822190145161560200) (lf 126457259802696) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 106115557187741) (lf 1585320401323032608) (lf 3506497)) (node (lf 106113677910169) (lf 44535120453641) (lf 139104127639725) (lf 3359083))) (node (node (node (lf 1630343) (lf 10201194520) (lf 1630343) (lf 1630343)) (lf 102815948431523) (lf 1531274456545656852) (lf 16980582593)) (node (node (lf 29139004497941) (lf 116560312827956) (lf 29139004497941) (lf 29139004497941)) (lf 8855301943827497287824) (lf 68725987057693) (lf 3457315)) (node (node (lf 10478164982626875818004) (lf 2031823) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 532539) (lf 61029808136231) (lf 3260747)) (node (lf 1351843) (lf 876635) (lf 110621361574202983892762670) (lf 3539315))) (node (node (node (lf 1155085) (lf 109961632350236) (lf 1155085) (lf 1155085)) (lf 6936768500368374268044) (lf 999917878962077846) (lf 3252619)) (node (node (lf 116560313417877) (lf 126456320278586) (lf 116560313417877) (lf 116560313417877)) (lf 103915996881045) (lf 139103053717661) (lf 3309867)) (node (node (lf 270367) (lf 138552827412566) (lf 270367) (lf 270367)) (lf 175926222913568) (lf 132506789159081) (lf 3424599)) (node (lf 2751766533) (lf 5167947789) (lf 1657386792527724592) (lf 3441023))) (node (node (node (lf 1302663) (lf 109962437656616) (lf 1302663) (lf 1302663)) (lf 16040452267) (lf 136903762026697) (lf 3195149)) (node (node (lf 18143619768329) (lf 139650862661696) (lf 18143619768329) (lf 18143619768329)) (lf 106115288604825) (lf 140202833862871) (lf 3522869)) (node (node (lf 53328528793625) (lf 139654889193596) (lf 53328528793625) (lf 53328528793625)) (lf 97926090784102505085681668) (lf 68727060930667) (lf 3473761)) (node (lf 6912598055) (lf 909391) (lf 8523833435) (lf 12885426183)))) (node (node (node (node (lf 2483200005) (lf 16912449543) (lf 2483200005) (lf 2483200005)) (lf 8560118009301034123400) (lf 5839151123) (lf 17114833145)) (node (node (lf 14027202705) (lf 123156845821996) (lf 14027202705) (lf 14027202705)) (lf 97318524526761) (lf 122060556427418) (lf 3490073)) (node (node (lf 50031738724379) (lf 139651399532616) (lf 50031738724379) (lf 50031738724379)) (lf 103916399599773) (lf 1925351) (lf 3227973)) (node (lf 106113677893777) (lf 1477224663142154248) (lf 1135039063399416012) (lf 3309935))) (node (node (node (lf 22541666230281) (lf 123155503644696) (lf 22541666230281) (lf 22541666230281)) (lf 1053937981860438178) (lf 990910679573102740) (lf 16712081633)) (node (node (lf 46732801155093) (lf 131953475846196) (lf 46732801155093) (lf 46732801155093)) (lf 3557187603) (lf 105181121517887267174711324) (lf 3211559)) (node (node (lf 121506572230805) (lf 17047347326) (lf 121506572230805) (lf 121506572230805)) (lf 532511) (lf 1612349146650951718) (lf 3211601)) (node (lf 1351717) (lf 1925325) (lf 140203773452463) (lf 3219847))) (node (node (node (lf 42334217805837) (lf 117658213859356) (lf 42334217805837) (lf 42334217805837)) (lf 8707709974640019669132) (lf 123709622509781) (lf 3326211)) (node (node (lf 2080579607) (lf 139650460008506) (lf 2080579607) (lf 2080579607)) (lf 101167217803412) (lf 9298167940976408625308) (lf 3440941)) (node (node (lf 6375596055) (lf 16644833376) (lf 6375596055) (lf 6375596055)) (lf 869298094524989600) (lf 7449976939) (lf 3490139)) (node (lf 3557072901) (lf 14832771277) (lf 1007667) (lf 10200743943))) (node (node (node (lf 927837191354318982) (lf 117659019165736) (lf 927837191354318982) (lf 927837191354318982)) (lf 62125695688749) (lf 123709622395033) (lf 3211535)) (node (node (lf 1261021641035644936) (lf 14362001475) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 864792845361676440) (lf 9371954918371161194702) (lf 3473719)) (node (lf 35736342732817) (lf 1630279) (lf 68726792478765) (lf 3375461)) (node (lf 127005338443943) (lf 1958095) (lf 68727732019293) (lf 13422878792))))) (node (node (node (node (node (lf 286739) (lf 14228185172) (lf 286739) (lf 286739)) (lf 22542605918217) (lf 53331750363153) (lf 208915598770268)) (node (node (lf 5435957261) (lf 138549740404776) (lf 5435957261) (lf 5435957261)) (lf 26941055115281) (lf 6376104027) (lf 3358995)) (node (node (lf 119307280490633) (lf 16912449603) (lf 119307280490633) (lf 119307280490633)) (lf 12617998506) (lf 53332690051105) (lf 3277119)) (node (lf 53330676293657) (lf 127008023060679) (lf 68727060930605) (lf 3539301))) (node (node (node (lf 73735) (lf 92369177608216) (lf 73735) (lf 73735)) (lf 58827831877675) (lf 51132995624981) (lf 17114800353)) (node (node (lf 1220629) (lf 139649520484396) (lf 1220629) (lf 1220629)) (lf 97318390276241) (lf 68725718605909) (lf 3326235)) (node (node (lf 102815008792731) (lf 15033172047) (lf 102815008792731) (lf 102815008792731)) (lf 139101174472885) (lf 23891640388) (lf 3408201)) (node (lf 1335331) (lf 8560262138234951729288) (lf 69826572574827) (lf 3457393))) (node (node (node (lf 79791760533807327459983364) (lf 139648178307096) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 59926672416781) (lf 47834326425623) (lf 1144052859925168320)) (node (node (lf 83418980840616371454885892) (lf 12482797626) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 1482805) (lf 139103053766813) (lf 3424553)) (node (node (lf 8117288054694580748428) (lf 16644735060) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 8523309103) (lf 136905372803303) (lf 3391829)) (node (lf 3020202019) (lf 1679437) (lf 62129856946225) (lf 3441021))) (node (node (node (lf 112160656195725) (lf 138548935098396) (lf 112160656195725) (lf 112160656195725)) (lf 7449485359) (lf 123709622509721) (lf 3514795)) (node (node (lf 84023517438318590189256710) (lf 116561118134336) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 170427658059798) (lf 69825498701911) (lf 3244337)) (node (node (lf 14966579355) (lf 138553901154406) (lf 14966579355) (lf 14966579355)) (lf 46734412161093) (lf 1941739) (lf 3244383)) (node (lf 99517413531813) (lf 15906611405) (lf 16711884985) (lf 11275395112)))) (node (node (node (node (lf 1327238) (lf 15033491552) (lf 1327238) (lf 1327238)) (lf 1333088032240467976) (lf 101553901283135817486237712) (lf 139104060407996)) (node (node (lf 3288604689) (lf 105564659515436) (lf 3288604689) (lf 3288604689)) (lf 62125695672337) (lf 8255168603) (lf 3195157)) (node (node (lf 7969822190145161576596) (lf 116561655005256) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12550750362) (lf 1585320401457348640) (lf 3408193)) (node (lf 88521357631641) (lf 1646665) (lf 7315497005) (lf 3457383))) (node (node (node (lf 1122439) (lf 105563317338136) (lf 1122439) (lf 1122439)) (lf 10994736881380318601250) (lf 1531274456545771540) (lf 17114603713)) (node (node (lf 29139004465171) (lf 109963242962996) (lf 29139004465171) (lf 29139004465171)) (lf 132504104607913) (lf 53332555767837) (lf 3522845)) (node (node (lf 119859250970779) (lf 16107044943) (lf 119859250970779) (lf 119859250970779)) (lf 139100905971869) (lf 195720318058532) (lf 3539273)) (node (lf 10699336765825203077155) (lf 745549) (lf 69826438324327) (lf 3359091))) (node (node (node (lf 110512261243017) (lf 102265050841116) (lf 110512261243017) (lf 110512261243017)) (lf 11068532859376786292748) (lf 1540278906820018198) (lf 3187075)) (node (node (lf 117110136348821) (lf 116560715481146) (lf 117110136348821) (lf 117110136348821)) (lf 1387137825643986964) (lf 123709890863261) (lf 3162411)) (node (node (lf 8117414157133615890572) (lf 126458199326806) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 11732696719620588290078) (lf 128108608430249) (lf 3539285)) (node (lf 3020234789) (lf 5436448781) (lf 1657386792662171696) (lf 3359103))) (node (node (node (lf 1187975) (lf 102265856147496) (lf 1187975) (lf 1187975)) (lf 909359) (lf 123709622493385) (lf 3211529)) (node (node (lf 1253401) (lf 131954281152576) (lf 1253401) (lf 1253401)) (lf 101716973658265) (lf 105785658228184424395685918) (lf 3424565)) (node (node (lf 35736342749213) (lf 139654083887216) (lf 35736342749213) (lf 35736342749213)) (lf 5704884293) (lf 1925291) (lf 3375457)) (node (lf 3154452519) (lf 663631) (lf 8389615707) (lf 12080701492)))) (node (node (node (node (lf 4630585349) (lf 16107233392) (lf 4630585349) (lf 4630585349)) (lf 8560118009301034123428) (lf 6107603027) (lf 1720444884832075870)) (node (node (lf 11879456905) (lf 13892943916) (lf 11879456905) (lf 11879456905)) (lf 62126769446929) (lf 14967087323) (lf 3408153)) (node (node (lf 1269787) (lf 131954818023496) (lf 1269787) (lf 1269787)) (lf 103916399665325) (lf 15101321377) (lf 3522881)) (node (lf 88521223381137) (lf 44535120437257) (lf 139104396091565) (lf 3457387))) (node (node (node (lf 1122313) (lf 13892780056) (lf 1122313) (lf 1122313)) (lf 129205167038635) (lf 121510599237829) (lf 16980517089)) (node (node (lf 46731190542357) (lf 117659824472116) (lf 46731190542357) (lf 46731190542357)) (lf 434227) (lf 68725718556749) (lf 3506467)) (node (node (lf 10478164982626875817996) (lf 16912449615) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 4362559535) (lf 196819964190790) (lf 3293515)) (node (lf 11476983971) (lf 12175328519692063703106) (lf 140203907735787) (lf 3252619))) (node (node (node (lf 24740152582149) (lf 10469629980) (lf 24740152582149) (lf 24740152582149)) (lf 8707709976289488486564) (lf 122060287959190) (lf 3260675)) (node (node (lf 1237015) (lf 131953878499386) (lf 1237015) (lf 1237015)) (lf 846777897163456660) (lf 139103053652125) (lf 3326251)) (node (node (lf 253979) (lf 139652339056726) (lf 253979) (lf 253979)) (lf 12953559201) (lf 136904835670185) (lf 3473751)) (node (lf 29140078338053) (lf 7315628109) (lf 16174948529) (lf 3473791))) (node (node (node (lf 1433735) (lf 11274936360) (lf 1433735) (lf 1433735)) (lf 1071953480082866342) (lf 119311307448473) (lf 3244301)) (node (node (lf 10330320810210796666888) (lf 13422362691) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 136902151184553) (lf 140202833862815) (lf 3359031)) (node (lf 53330676293663) (lf 117111747322053) (lf 62129722712109) (lf 3490145)) (node (lf 88859811084653856798556166) (lf 1712335) (lf 8523833403) (lf 12886007872)))) (node (node (node (node (lf 4630683653) (lf 16912539772) (lf 4630683653) (lf 4630683653)) (lf 8560118009301034107016) (lf 6107586579) (lf 17114833137)) (node (node (lf 1543675923) (lf 126455380754476) (lf 1543675923) (lf 1543675923)) (lf 106114751783085) (lf 1810525) (lf 3522841)) (node (node (lf 50029859659795) (lf 14227767375) (lf 50029859659795) (lf 50029859659795)) (lf 139100906021037) (lf 1892515) (lf 3211591)) (node (lf 123705863938193) (lf 1477224663142137864) (lf 1080994218401956012) (lf 3342703))) (node (node (node (lf 40133852274697) (lf 126454038577176) (lf 40133852274697) (lf 40133852274697)) (lf 1053944579064422562) (lf 120960776315028) (lf 16712081601)) (node (node (lf 29139004465157) (lf 16644472884) (lf 29139004465157) (lf 29139004465157)) (lf 483379) (lf 123709890978005) (lf 3227943)) (node (node (lf 88521223348365) (lf 117661971955796) (lf 88521223348365) (lf 88521223348365)) (lf 1040449) (lf 131407277777095) (lf 3244369)) (node (lf 24741763391523) (lf 1794255) (lf 8855513644349823500462) (lf 3277179))) (node (node (node (lf 9887797112474236461060) (lf 123155772080156) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 8707709976289488437388) (lf 119311441764553) (lf 3350935)) (node (node (lf 47830836387863) (lf 12885450816) (lf 47830836387863) (lf 47830836387863)) (lf 103366241058964) (lf 1826911) (lf 3457325)) (node (node (lf 778271) (lf 138553498501216) (lf 778271) (lf 778271)) (lf 565315) (lf 7315742763) (lf 3244381)) (node (lf 88253503491431971867082756) (lf 15906513101) (lf 679987) (lf 10201653272))) (node (node (node (lf 1187857) (lf 123156577386536) (lf 1187857) (lf 1187857)) (lf 35737416622121) (lf 136904298930329) (lf 3244303)) (node (node (lf 1261025489527685128) (lf 15033172035) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 1116998273120764056) (lf 8265145767599913156766) (lf 3506487)) (node (lf 53328528777233) (lf 56630687899719) (lf 8389533805) (lf 3391845)) (node (lf 783718705347707014) (lf 1712209) (lf 1711436586065690716) (lf 1695751))))))
set_option maxRecDepth 524288 in
private def p2245447 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xdac2934b4d86560b625a5c2cd1693177c2174a8b89be116a364ca8b0d912d1e3028b4595b210ba5a1c5530afe25ba5a0c601167f281c2ea4b3d86fe14ea4c5c2ab053e01f214cc299131601b259dc7830a4d2ce60bd8514952f17fc3c1ca970f052cde546869c8d3f15fc30046998f721a62335c66b0d3d19f633e806c966b27b40804b3386fe14da598c0cd05b52cbe06782da825f059c0974b2d80ca0972595c6610e1d199633286c8965301b439d87bb0cf51dfe2c186618cc21dfa4d6c9ad04251b1e3dc86c6964f18cc4b049ad935a1b1a592c4050a291cce39983b696471b243d4869a93d704043a3c9eb0e8d2c8654086c4963f10542164b1d8a0e03ea58dc36b0a612c660c380fa962f030458ac4af161d2c4e2c1852896230a4c1aa4b0f86d610d2586c28d06a92c2e0bd8b098086040239ac0bd086107360e682128cb30edc32c8734960f07c429d4b058ef21a72581c9ad0d312c06202839c95ff03844ab4afd805200ac173477f8efe14a257dc1f104192be60c38a150c012bde05e82d08ea31f443a8412d893204b2383c31105b1193e048820d042609ac036867b0c9e1ac439d818d00861032346c6810f361c1a062c00b018a19343dd868c95eb13cc22942a3854601f2579c51f001d09c604d827100f92bc620585d495df17ac3004aed85720b3c575c9c30c012ba63dc87c695cf16a44be4ae582ce126c2804ae3882a1132570c39b011a0e6256fc5dd15bb14b44d0c9a105912b6e0e988be95b31f1c3a4c7b90e912b1e1528ac695af08d41834ad58bba180a569c221060d2b462d485cc959f15c43074acd870e116a398c731076d2ac60678ab08d5b0c5c18446678cce1ab2565c2b9059d2b261a288f4958f078410a4ac5824e0c32561c0cb1561276e4ed830682c305841844ac1957e0b423c0c0c905b5198e33187810a592afe4c986aa957b16343034abb819604322afc24904a6157c11749858aae2612245c491091614420d8c21d0362087a55cc4ad0a2928865108788956b11e455a4ab793d210c255ac0cb02212ace11a82569563135421f4aaf93d20b3a556c635110d2aae1968aa983ca0b7a527c1e5149d1aa63e286a8954f0aa410f4a0985a21bb650486ec86f70dec1d14aa5846a0c3a551c38708b128263308a08954317ac2c68600937b26f429849b5936a14ea54fc4b9153b17c43014a9b8bb6180a549ca9314e12a661298a870c012a5e3d487c8952b11d42f44a9387520e9c1bb8412952318d448d41a3834611fc0894a59856e2962033c25504ae0fac0334a8f8f061ea43a54a8d8ef21f2a545c6650de12a261fb83f907511abe33586ae950f1f2436fc7a90dbd2a16150807c95071e8c540c7c50efd29fe0f182d894fb14c43bf86610f46175251bc58d146d29ee33087710a2929e61778a77890229d62ab85e894e712042f44a7187520e9c1ed837a94df198c3b94a6d896a04e2535c2f90bd129a60d981e894cf13d422b4a6589721812350c7bd0d41298e38786db8f8a1b6a530c817001d297e3fb898894bb206c0074a0b94161d1a52dc49f087d26f64de877e94b329541664a578fde003a52ac6f10cca1e0c2964a53893e10ea528c98f0e1d1fae3f5800e8da31ef43684a4f865a0b62526c9bd0d51292e17d82ef117d29262408477128d291e17d82f511e12916403892100f9290e3fb800e94831ee43c04a3f8fe6003a51ec62111d528ee3318749086928e6157821c946f094c36e8a358cc61e042974a339156230431a88be946325044a58627128d28be17982ef110928b6240846b12a528ae30b87cf0edd28a64d886c2944f059c0964a2587c20de2511c1b505b128863e887a08def1bdc3e88694943f16ac2d28a1d80da0edc33e87bd0e61286e1e184da94331c5c1aa4a1786ca110250ac9bb06a91dde3bc877694270bcc508c4790bd1283e2878a0d8f86282e3e2877094131c3c1aa4a0793721e8a502c7cf0f411e363dc878c8e0319ac3804a03895e06042874a018c1a0b6a3e7c7d10f9d27fe3c687b90fa927f63c4853893f7059407549f9825612724fbc4e70a1d27d60bc835493e7137c30b46fb8f721bea4f8c7b90ea91bd633586f493df03f44f6c6ed13d71f1434b47af8bc2180c3d787d10f8127a64e086f293cf12e430149e58f5e17824f1c06d009219ec3dd866c93c3033c16f49df86320b7a4eec2bf05cd276e11a800e93b3127c2ff46858e46197e036865f0d09275e25a850e93ab072c16449d383b20b224e8c1b70401273e37e86650f1e14e24e6c2b91397074c16449c98b1a14a24e3c46d1221271615c86050596270e4c987c69383199c3a649bf85720b2a4dec7c50e1d26ee38789b98f8a1f0a4dbc1cf03e214a429c89b58efa26ce3e8878893631f4437b49af836a148a4d6c7b90e2126ae09c813500b6046c08c89a9801601b432887bd0cf9269e15b82ce8cab002c329c6550ca5269616489a38a522686378899f8f521e0a4cec7830cca1bc44cdc2b70591266615b82ca8e2f19ac38b49978f8a1d1a4cac00b076e194c3db87329327198c37749918be2180232ec00b0cbe19724c7c7c50dd92636036829b131719ec3dd86e29313078c0074987910622f44c2c2f10bd1260e46488cf13030dac216497f8366003a4bec1f10a7125ee0fa85ab0a7125e620184b30a2925de25284e10a1d) (ReplayFast.packedGroup 6 0x1a6c39585d4987f138c2758a1c987b00f40c281009877010c1094c398072083a33fc41901b619fa61bc28700b2094a61ac419085d30ce31a861d11e9307623488e097f730745fd4c31817a0b2a617c583163530b6312896c9857259c28f87b09853079416c4c278d6e1a6a612c69b0d6e0e6a115c4031439002e2b1800b0daa08aa610c1871841308e0de82d89843010c2028b09073e10ac28a4c1f866a236a60ec33511b6187460dc33f11b930665cb850e982f010c5804c15882a139c5c64c138c6a18cc4754c118c6a223a601cc0311e225c446c8623068a25ca601cc03182223cc314834512e9304631a861d1591303e3a2876f086a14541b283ff075530362d48c0b8b0626da604c1cf0a51301e0e78b20980b18d44334c03918a18d446d4b638d322d8a600c2890ba92ffe2ea86c70f491a161f8868507092c4e0e78b1297fb0a342ea4bfb866a23625fcc33510592fde2c185d495db073c1094ac5896a060409a416582ca03b24e8c2830aea2872403c65f0ed9200e15282f506b91f8e4c786f88f7f0aec15e865485570f9c1f18442853f0c4c14f82ab0f7d1f4627184e70cb210844f247c58afe220a3dfcac500f91ef63038601095212ec2f687328f770454085846301d91ee632a858b0e651ede11a8a428c9f055432747b58be22bb23d9c80f001d1ec640f800e8f531f7c00747a7900e003a3cdc80b001d1e5e3f1800e8f2b208c007478f8fce003a3bcc7fd001d1dae400800e8ec70094007475d806a003a3acc7f9001d1d0e01989d0871b0fe41c6438987f20e221c5c3f907151c2e401800e870b0fc41c2438387e20e0a1c0c3f107010e161b0838487070d841c1438186c20e02384c70b0e111ba638586e88daf1c2c36b46a78e161a9a33cc70b0cf10ede3b583b680db1dac036400b8ed6002a32bc79b0cad1afe3db86be8d231edc34847218f6e1c82398c7bd0e6119463de86508d1f1ef434746758f7a19d2334c7bb0cd11b3e3dd86ce8e331eec3b141af8e3206ba011c71900451b3638c86cc8dc31c6437046b58f721ad2343c7b90d0d1ca63dc87288d671f1435944958ef2125233dc7790cf51cde3bc87588e5b1de4396468b8f521a2a341c7a90d051cae3d487a68d731ea43c746b78f521caa2b2c7d10ac919fe3e8867e8bf31efc2fc45e18f6a178235ac7b30bc11ace3d885e08acb1e542b2468b8f2e159224ac75d092910863a18420876f1cdc1db41af8d7206ba344c6b7035d1a1e35981ae8d071ad40d740a58d12029233fc687014919ee34580a480db1a0c03646698cf601b232dc67f00d9008e33480228017196c00546578cae002a327c3ef0c9d2ef61498bbc96a700a45a949e3804e278a2dac4691545068e17c81a283ef00ac0fb442186c610822d9c3f50b65103e1f7840e89e30fd42da44ef87e613c2276c3f309d90dd61af83748093009c0244047804e011a022c02700890e160168384870700b41c14381805a0e02206c3ef0819104e1f984ee81cf00a4073427187fa09c2029c02f00a50146017805087ef0fdc20940ed806203b2075c03101d5274613989d08b7f0ff42df41ff806607fa100c033040114061fd85008b830ff42e044ff87f613fa27ec3fb09f904b609e812c95cb0fec57249fb806227ea5facb550c052fce20a8bf181c21132340c68100d92e7625c8b9c97df100c2e64bed857a0aec0e8865497d7038446846518ca2002a5f4c5cd0baa169c14a8a1c97cf168c29c4be589be186a5f1c99f0a611c0e3e8870293cb1f444f24be18fee2f7e18e89da97bb1fdc329c1b5001d0486090800b0ca61a8a5edc4df08a52d265a482ca97b3180c5ebc9c305a12d165a286028f131f443c4853695d323345744bd5809e04525e9c2550ae206f42944bd1975e10b25e7c37d08b12f3626f8bcb8b46186a5e4c1eb04392f1e020818a8d631ac403643918a1a0e44225418b80da062c358c67b0f761ac25cec0c117392f162d48538978711544924bc18bd6180a5dfc57f0bfd2ef614082950d1b0d3c346806c8d031e6c3404145828a0fa40344bbb89320c225dcc5250bfd2ede46988dd09ce23425dac5eb056e2e724fec7d113f92ece16686c904192ec62ed85fe975f10a42964bad882a10ba5d5c3fd07f215125d4c813001d1bbe2f586ee974f125c2294ba5856e2752542c2ad15092e8e15b89d2951b0764294474d8e9a2a343034ba18c06176c2164b9f882a113a26ec4050ba9136626e83bb09b12e7637782ca9737035c22b4b99806200d422d4ae98fe601f2377c6ef15d2180a5cbc0d709be115a5cac41b09c2112a326c7bb0c9a002a38ec7b70e392e4e0b585149723013c10e46718f6e19c25c7c4810aae013c1d54b8d81c205ec2268a6f8a1e1d56537875494f70adc05a8b6e8f8729ec3e14b8b93661f025c4c53b13661b0a5c3c2cb170b27a42174b838be22e0625a86028e731ce41db4b7f817a2dca5bec31705bd2dee2f485510c8d2de607f8b7796060d52590cafb164214a25bac1d304252dce34e810096e30adc0708b6f8d3a03e25b6c2b705cd1a7634e87790de60b2a5b5c40707392da6053810096cf2d5c56c860296cb0cd446e4b638ee614525b0c32505ad2d7e2ee860516bb1e0c2944b5b951e149a5acc4810aae013c1d34b57895a10ba5aac5db085d2d4e06e80db13512d460e989a6969f)) (q (ReplayFast.packedGroup 6 0x3726202851281d7116407584529b8f166c30740eb82d203aa6e2c5a90a6d370e334867300bd370614b835486cf12ac1b38cad1417282c2164db38be636ca6dfc415089536f61cc853713661c926b3cd67073132762b98c9c9b7714942ea4a1994321dea6dcc36d0f7d36de0c483549b6b2a0c2934db38bea28726d8c3690a4d36be2738c3f0d0a0da41cc4dad8c3a237431a8dab867e23126d4c0a7019a032c454884f03a606045044da7898610fa6d2c5f50c2d368e46a837d0a6d08ae205822a9b43076458d4d9f86fa114252ac1d314aa364234ec69d01f5360e15b8d829b3b06042884d9b9b12174a6ccc4050ba5365e0c080c106aa29441654d958b06173a6c9cd9103021bb26c8c2b71395363e3d18a81169d36364cb842e9b1716a45688d89944214da585c2d113da2c2a6bcc1d90b0635e2515c5a91455361e29b87910f1a1cdc3ea844b1b0b176c6984d83817a360a37bc2e70dee03f26c1cb1d186136064cb87529aff0dac63d4d7d93821bfa603c285180d35ee547842c9af3268c1684d778f0e149a6bac36508752f8e5f186f09ae71e1c3668c3a98f702f463d4d7186d626764ce852c8e8f05e4217874701f535be20a8423130535b62f1843a98a712bc202818118a531662268c5901f5273e0f885a9139e0b9a6b5c97b16a535a60bd80fa9647010c1098b2301fd321e6438d3098a7145462985d49acf1adc3ba4d65852630ea6b1cd5b06a92896512843e935b26b41aa4d618d6a1f1a6afc9e9059535760c38b7e9ab71cac3894d59937618026abc46108a509ce1788d56836f09cc0db42b183ba0b320dbc1b704790a8e15882a29aaf079c18b82d89aab04d409c815700c219d433e4d5387021c843994c7b83a631ea6a8c6f318332c143bb8c189a9f058c0754d4d819610fa6a5c6b90df930261bc843a8af715ec6044d49883610744ca4d47839e0a242c18b209a8b0b0416186509a8717fc2f685ef0e7129be5378bf2942b28543034d41864a213a69fc405008615fc1b5852718c20e7a502c617140a173269ec99f0f92181a68cc5eb0a9623542bf85ff0f821f1c3e489b314821cac68c85289a772bbc50385ce96c710145b18b089a731a643b94d378afe181a69acd2b0b1a34ce4cf87c90c0134c627386169a5f180450385cc9a5b15fc0e98d118c02270c1644ca18afe34425d7c4ad0c061f1c52087490f820dac5878b4f1a4a10b42c585790bbe10645d787391942075432e4a3b816e12e451d8a9e9a5716346044d298e8e03f2693c1e50f65349620b84a71a1a180a691c58705122d02515ca2b0a1934862568a3b0bfd347e35b874a93eb0a4c4fa416d8816061455c4119823205b409a4a1f8baa173c2058403143d3476256841509ce2d5c22680f10a1d346e0f28a429a3316a42e782050a71345e457854b117534560f28a609a270d0c1a0865a9a2317c41498af8947728ec3e34d0f9372180a686c7c70e9210b2677c92719dd342e1428af89a13061c2568515085a0f242074d0783da03cc1734d05883210c2681c03901f934063f08853143933fe172821099fb1cc46644cfb850a334a67cc37303aa14b267bc5790c0133d663c8521148533ce4108909143933c640a8903143933be40688ff143933b61488ceb83060d52674c86306562282673c17501ba03fa672c3250646212a671c3ef07e61432670c36306be10b266fc3ef07ea173263acc751952287266ec8950fd2224450e4cdb851a21aa66cc5a50a6d073601c81cc837f06fc0f6820c99af060c32d4cd5807207541094cd3830e0d52668c5810ae6149439c865d083202b42184b298b9e17541368b290819333e1438212999b24c41e24ccb85120a4c4474cc9869a0d2c33e4cc7838614a2662c1a7147d330e01e81830201330609880d2997f05fc28a4c4d8baa3134205867c997b12842874cbb8052009c07f4cb9837a0b7a65bc6230c76258251eca3d11e932d61f783f50ba532be1408cae9967056c07d42c58e72197416289e499630fbc1f98512995f09bc2e7852504d60832656c40309561432655c42f07a210c2654c36306be10c20aec17302ba03ea653c417090e10ba652c3f507e6185a651c36313c932860e18baf13c931362ea85cf0806313264fcc8d0a5a0dbc3984c9d8b021cca64dc1dd0a59326637a8c9783b20b3a610c293030e30841aa4c95914a07943d84c938526061c6364c918e561bc2647c5a90c2d32362b985289917035c07d4c89882e128421742b580f201c415a4c87940a173a642c51f14b9320e0e585831349320652882c898ff102c2894c7d816a05e46364c7b8a5a1e1c3c286f513820b342ef87348cef1c7433b4c7991ca0f1263bc8eb08ca23a263ac029004e03f2639c1d30a5131c60218b7498df1b241094c6d8dda26fa635c3310c1d31a6582877708d2306660c80fa98cf17741664c658d721bc2631c1cb14113186540872698bf1e1c2964c5d91660f122acc5330ab1316e0c3817910bd31663a886948eff073c3bf4c579506173a62acacf0a51314e3bb87aa98a302dc257842e98431c543bb87110e521a646104a7d8512160c2028a7c989f12842558738989b169c3984c0388d2152c2f44bfb97f6300a625c65b0e420e0a58ec0e1082a1bac3798751160a27045f98b1d085d31260e98c4786d614b2622c32505b5310e1ff85d49883) (ReplayFast.packedGroup 6 0x306c35d8dad11b615fc4c146bb8d76260e31288d68d77396c4378983119220b435d8ddf1152074c4d18d909cc7032c21e46bb9cba23146d688db1cb621bc149898311921fc446388cb0a96235431388d31a1e1aec3c9878b0e2e26e41aa850b0c0d1aee46588c70fe236b446d8e5b10de39744628293105a2c840e988a905e6343c20183ff03e2260c46484810a7214ec2d2837d1cc6149c1b286bb0746233c01b84ad0422181c4dc86c49cc71e1c52087170f8e36dc730c4a30c0d39766e68e5b10de260c4648dad11b617ac72e85510a96235c46a857f03e216a429c878b1372180272ec82d05f2260c53988c89cb7260c464882d1be3155c6d4c2fb14e5260e416898310de0bec1c78dad11b61fcc3f888c7119637c431386250c52234c46b88c5080a0cf472d88cf08f217a42a68e5111aa0e2c6878e5d11a236a46ab860709be397e3e5877706a6144272ec283052e196c338840506fe31841b4836d008a0e7439287270ea226e45ca8e0a98c3149c63083989cb736b446d8df10c4a235c3138e5911a538b62f78b951c5a180a72cc57f1caf0dac2568e559676181a729c629118939265a785270a521aec4674df185f636b446d88dd1be2394c5778e491b55394e6f882fb0bd239466d68e5111b539263e4872b1c9139462a98e4c9c9f18fc726c57f11ad392e0f581bd042d37c66d688db08da11fc23c8df1119d39262f48e490a9a2352724c63f0c82235c46984051bce2b42723c54d0bd139160cc80cb021d390e2518e418bde180a71fc4b11c7b16143034e3b8c0618041eb8e3989461cca4c1c82d13060be44628deb9bd60a4c71bc8d71c63189460d4deb9b5a236c3f888c711960cfc46e86270c4a234c46b84050afe343a6d8c70f131e36426cdc72d0739343e2ea8b3f16821eb425184b10bda1c5c6db4a2b932e10b24c1c98311ae189431f8d0e930720b44c18d9b11a623442368dad11b636a43f888c7119610142bf8b3f0c0e09e4149829505020a243e387c90f9623144468a410e561ddc31485cd11ba169c2f58db1187e37ac1918a2b115137ae2888de582d60d72503c5eb0bfe281c5684db786aa0cf419d8189143936a62568de5119d28ae15b8d2c9307366c51588d51b6e36b446d88d31306233c2f4854711ae15fc2028deb0c5223141498da9167e175424f87a3087a2a046e74deb945623542228db70bd2151c46b8dad11b615fc46e85eb1bd5260e4698dad11b610544c18de311ad36de2228dad11b611fc23c88d3119e10544c188d71b5a236c3128df09b3719046b7c6271a1f306c4624b01852236da515cdad11b628ac46281f106fe38c46b788dd0c4e234c3f888c71196189446b840505262cfc2c285751a1e10141bf85db0a76366c3c8872d1601343e29d8d0f0f1538c651588c51b5a236c71888cf095a234c3138c1a9c6336b446d84791ade23743138de511a535be6d58a2b9b5a236c6b78e31119e19044698de50c8218a446984451b5a236c46e8bb70bd618fc46b8405145538c67188e358c82234a718c41506fe11142818e310eae112c719c629176d35be23f88d308f2233c6d688db071e07c41bf84ad1add38c61bf81f11c5f1ae429d4e2d93721d4a580c37f080a2c042d580411c5637a66f4850c9c5713a42708a1c9adf35bc29d86b90e9538a620284b5167d389e1448b3e966b2cd41684e25814e296a711c2d1059202e43df4e218cfa196c32887bf01560b2a70fca811c3b15fc6394e1b86aa1c4c395857f0ba92cfe59f86069c33161c3034b5b895a2e124c1c36b071e15fc21184ad16b6260a5c2c0bd170a1f343e386f50e922d225c2c0bd15aa180c61885db1709385e2bc87329c2b154446b4da38f9e26cc46a8dad11b617ac2d486171b462f6a709c1d30a622b7c6994e1183a608326facdad11b615346fa4c45988a213a707c475087d38362ab8a949c1315d47044e0b8506274450e8e098bda1802703c5ad0b4e28725f6c2d117da0b2a5b3c415095a2d9a702c415017a2d5a507ca0f0c05362e6d688db0afe15342ab88d5119210141bf8d8a9c0710145684e0182f6275a6ffc54d0a89347e68f839e9b1b36343b84dfd8afe2d0253ac46914e937ee6d688db0fe6155c464838b0afe2ae4467845309be37243b88a811372149c303836514a52ae62bf8405169e2ae43bb87849bf32bbc6fbc783169d37d65c588d493ff27fc29e4b8b8afe2ccc5c58aee9a6f1f1c69b4df386fe0e726f8c8d1082a234c25688dd176e17ac30187c10f8e1f2c3a887491bdf1ddc1c8842c9bdb17fc506850c9bd7234c2028dad11b61fc446388cb0c0234bc5a087c90f96099c149872b0eee231431488dd176e372428681550962128c5f44de98eaa112a6f3cdad0afe236a6f2c49f096a10fc065884e9bc7151c2f44b338b522cca6f0c3bb092e3022588c1871621377e1798a729bbb34f42944ddb893e36b446d864111a634c425684b511a2233c42784611bb3033c21f4dd78afe2bba35dc1bd05ba029c06680cf105a28fc42781a70a4a05e46d688db118e232c19f88dd0c4a189c46b88d3096a008450a8607052e0a0c3e68b530cd603ea0efca1505260a5c14181df0d760cf43344dd5819a0b726e9c37d006e0ffc1ca88c908f637461d18dcf86ca149a6e6c62911b9372e28f8a3e977317844f286f50e8a1f041678bb90865))) (q (q (ReplayFast.packedGroup 6 0x17a43138e511bf223723c1c78315dd35f635d8cc516e223446be88c51b961a5c1a981009b971d0443782f114ea23246d688db15022a6c46984650bd239447244a9b9372265c2568a9a9afb33145b888d10e8221bc1788a751192190469488d295372a6c5ab4d299b5a236c31f8e5911ad2dc666286bb01c22dc446289ef115227cc69489f3082a36b446d8b571c6927ce3a0886f05ee27cc35d49ef81c20adc05e89ef18612dc671b828d111a331435d80e104f21d044378353067e03fc46e86950d2e26c44dc8b711152079c6be88c91b96374a6bec74110de0bc435d80e11b5a236c2ab898508f6085c46981eb095a2b541734b71817a2dc2662c8cf198a234c3138d7c9b4702e405586509afb237446788d31afa368c46884710bd21d0443785530aae235c6fa88c89b4711c43a0886f1b5a236c2f4863d0a9a394446b8da30f822bba6bec74110de342617b8daa998b1fcc35d80ef0e8221bc6628d7d118a352c706862904f2140c35d88d111921fcc1c480e11a861d0443780ef1b5a236c3f888c7119623745db82651bb623542a6863f11ae34246f5844d0bbe0b9c0f5821d1bfe14742e0807300a137ae2f5875313e226e43ea8aef0b8e34c26edc5eb06fe11443ad875313e219ac4dc87d501fe180c6988185094612c42d78a1c9bb319ac07f4d8b8e8221bc2f486290c7e23746c588d69a9711846a54d7d998a1d044378e0d1192372c46884611af9372e35d8dad11b6061c6a187f1118e232c07080ff0d2e1a644dc877306760cfc46e862511ae0a5c6e48dd909c22742662cd430e8221bc35d87f1118e232c17b82f1118a22a40c382b7198a118423a8b7311a2232405c80ab01c203fc34a86970d3626c44c786b705ce0b2419d81a90ca2388435e80931be607da662c74110de0bdc4628d431b9638dc3a0886f1b5a236c17b88c50fe2231c4658297050633146ec8e4313a133163e686f51989376630086071c1217bc2588a1c998b1d0443782f111520adc35d88c711960b24165801d198a2d4a6e5c6bb0e8221bc17b88c505e222a415b81871a862dbc053843f093e372c34b80fe9b970adc6d688db0fe2231c465898f13722e2430385eb0bde237431288d71b030a5c4e8c58513a135f63a0886f0d7603bc3f98d4b9c1a17a42a6838b1cd5037606e815501fd350e19e834d1b9a231268cc4a309621cc2620c185052a310407f49a983de07b44d447418e82372a684c5eb0dfe1bec58287370eee1f5407f844d1a62061420d85a71c0e08ac258850c98a31d442284c45840e03f25c4c2cb1c4a180a4f9c0a7016e31123a0c741118a1aec6d688db03e22e244f9847b08ea11a446988cf11a2105425680e11a1222a41768c510e8a1d4468c4c51885e31440538c449a3338cc2264d0981c20adc7028d7d05cd27ce5c48741118a27cc454862911ba342470a8b891b5a236c2f581f10e8223142d48d190a721e343ea8dda9a131d0446282ed0bd127ce6a18d0911ae0adc3a088c51b5a236c31488dd0bd616a40f889cf0a72035c3c684570faa27ca6a1cd0911ae0adc0f886bb1b5a236c46880e105ce387c37c4d098e8218fc4624bcf936226cc173853b01ae2f3a5c4c741118a2e24683c63f11ad2e2635d81f1119227ac4688dad11b62e242308465119e34fc4694b898d7623240f889eb11a214cc3f9838b01de03aa4f5c0e106fe27ac22785df05ce352c29d49eb9c5e1d5a3a0c35104061aec0778dad11b62e246f588c9067e237431388d30e82233c23a85e905fa27ac19f88dd0d76189446b82930c4e234c0c38dad11b6303e2bf8a1493d7127c25a8dd9109d1d063f888cb067a0cec684865f0e46231c6d688db0d7637ac19f88dd0c4e234c0c3867d13d61d042568d07181e260a683c0e105ce07c40f683831cce2e7c6c08bac981f0a4c3f888cb067a0cec684865f0e46231c6d688db0d762e246f588c9067e237431388d3030e19f44f58741095a23441c084691a8638c401b8d071632303c06b82e513662a8c29d88d49a0f341c7334d43895a061c34b869913721dcc6a185149c6311a435d80ff01ae0b9455188d519fe1e4c29d4d098d760cfc46e862711a6061c6d688db052200f471888d702da33fc3bd47418d7637ac19f88dd0c4e234c19e833b1b5a236c3f888c711961bfc3bb874102da260a3a0c187095a1bfc3bb85150df226e432f87411a12350e201857f1a8534260c384ad0dfe1ddc28a86f91372265c684840f0bb60f342ff49eb8bbe0b046a28e67007227ac5ab4e718afe149a737c4ad0a1d39b66a2867c984b309407f4e6b88c203aa734c0e106fe2e7a6e5cdcb11a9399e05680bb0ca12e2635d8dad11b62e2446a854b0a8e232446b857f067e23746e982930086061c20285d50f5a33fe33586cd19fe03fa732c0a90ca939762bf8b4e971338dc35d829303e22e24464804304221b0c4d98ae711ba1b1c3888c1b8d760d540c38dd297130a4c0f886bb1b5a236c3f888c711960e3c2bf8b2103aa070c19d8c1b0dfa1f245c482e71cb717743004b8983e2036c0708b530ca200f438f821107022e2260dc33d067636b446d857f052607c435d87f1118e232c332899f0e56306c10885270baa17b42f7803d079228726e9c62711a5306e6d688db0afe0a4c0f886bb0cca267c35c872b042214ec2ea8dd315f2234a35dce5d118a) (ReplayFast.packedGroup 6 0x282e505850c99cf176c30b4cd186fe139c6c34cc583e227aa622cc4505cd2fae5aa85fe976f0cac4f04b8583a60af405582cc96e317b467b4b4d8a4a334420b843094b310142864a078b062a324f9cb5d1541260e2548e4091b30b4416480af017e177415d8ad50caa180425484bb1c2d23460ec858d1cb60b22467c4a509c61432326c64d0e360dd20b1c11502c60442465c43f0876029c1b28a589193099428a850f0126057c32d46bf8d7e196a131c26704c614e2463c1c903ba1efc32888a9815e0b2a3f8c1d30fe11fce0e486548fe3076414d47c383a614c20a2c14502911d06045808d0ba91aee06388d88d1f02340448512825304a424e42ad950234aa0efc7c30c0d031e3a0886f018e3424063874110de077c2a685531ca2155c2f188d511ae23246d5874110de1aec0778dad11b61fcc32088d31b1610144688a071a9612b446741df9b5a236c0ef82ad1c9e2312156c33f018d0a8623085e883bf031c6d5874110de0a8401b81df04f2087c0de8dad11b6031c2f586010f9a1bd43e086bb01de1fcc32088d3055a352c4678af71a5222a4464846913090ab64698dad11b6031c2f586110d7623445db80e11989077e6d688db018e17ac30087cb0eee1f2439587c70e921f043a882a10e8221bc35d833f118a190431f88d311ae0ab44678d1d095a23445c288a913e629d469088c9072e2cfa063c8dd1ca6374c5b88279054200dc3a0886f0d7636b446d87f11196061c06382b7058222a4178862511ae0a3444681e7169a087c4278e510aae12d44648b5f0076077a063c8cb118e1fc46d688db0e822dc4150808b0d76061c3478279006e21bc063833b067a274433e87cd0f9619d437a86af0eee0b2c45482f10c4a235c146888d03ce2d3410f884f0aae12d44648139007625e4030468f8df226e44e840c78542004c35d818716e2022c3a087f111962fac3e087cd0f961bd43bb833d0676197c33e89e3018e1454202898281e7071471040c78d1e1aec15080f30026029c6d688db0fe2231c465849f095a12d425184b1119e1ce42f68c1b11a20b9c4f2841d018e19440d482c89837118421f4beb854236b446d808b0e821fc446388cb13a30cec19e865f0cd21b8c4e884a30962382c39c829b179317b42be860093a319a437186030c0e17b42f789d1143a164414d4b8997920b9a5b8c2a10e821aec6d688db1196306c3878715132e26e43bb862711a6061c5b888cf095a2a6c30185150176176c046842d06760cf41cb89e296e336b446d862711a61aec60d87150eee1c3c4dc82a10fe2231c4658b7108c211d446888c9067a00fc4c181871c1210146e4851509c212c419d8a1c96e3189c4698b711b5a236c60d870f1372263c38689b105421d0443786bb0fe2231c46585e90c4a0bc446b88a91c120adc16482cb003a02ac079857f15f2181c2f784b105ce1ccc0d4865496e31d044378dad11b61fc446388cb0aa639442ab88d71a1e101446443938726278a150cb71054235ba5b8c2a1118a2dc435d88d3030e0d54388869917d636b446d82a1118a234c35d81870e8221bc5b888c71196111467388cf08c22e242a685531bf6235a5c4c8cb118e36b446d86bb16e20a84462874110de234c2228ce7119e11840c383550e1e26e44c785e905e222a415b82cb1712029c2f5843f11ba127c3128e4d1429339e0c383550e2a1ddc38886990e1e26e42568e6f19ce145450a8603079a17ac2f685ef0cb2341e3b484ee85433734150863f1bce235a662c9b10ea21f3c22684511a62177c1be85a305ce07ac29a854511a90a8671a8dad11b617ac30087cd0cd61aec6738d071b5a236c15085eb0c021f3437a86110e8221bc17b86bb0fe2231c4658cc51a8606140bd884f064a0ca4454888d056e0b2c16480b9038a0d2c7104d438a061f2c3bb874110de143c28a8bb7080a29d44644cc59b5a236c2f586010f921cac3e6866b0e8221bc17b8b710d7603bc3f987f1118e232c25684a30962233c6a18d4b17d72fac07f42a18e8221bc17b86bb01de36b446d87f30fe2231c4658cc5055e0a9446b888d0b0e18a446e85eb0c82234c15088cf1a9623445db80e11afa1e843d687a30ea21f3c33589b9089a34c407f85ff0836169c0c284b119f935f63a0886f0542233c6d688db198a0abc46b82a5111a161c5b882ac9a8706142858e070ba10ab63a0886f0c820bdc4698e0d09ba2322150c64111a636b446d874110de331415788d70fe6233431488dd0bd60ab4150807d02a20a94446858716e21aec3f888c7119612b42ff87c10f9a1f1c3e487cb0f9e19ac3a4872b0eee05b46be80bd1a8535f60808c891afa185c6568e069afb185428485d09a8727cc4544cc59b9a1fcc35d80ef0e8221bc32082f7198a233c6a588d11a8603844698dad11b61fc446388cb0bd6139c1a5835d0c7e05ac46b80ff0d2a1a643a887cf0ee6113469885130836169c1154cc58c82234c3a0886f05ee1aec6d688db095a18a431f88dd11ae17ac1ae816b198a2e144544cc58d7636b446d89f31bce040459b85fe96e335f44698cc50d762dc445482b71862264c3e38dad11b618f431388d71bae23726beccc50d762dc44548dad16b6236a5b8cb7111a233143a0886f05e229d46be89f3118a372c4698dad11b6232472c8e369b971d0443782f114ea23246d688db08ca)) (q (ReplayFast.packedGroup 6 0xcfc49e4f4d837a37527a5c93d1e930fec1fe861a93bf033c4ef4f458312197a662c37f09dd2eae0e7820c8e1707943854931926224d20ffc47908ea20dc662890c80f701ec5d5851f03fd24c67a289309e8f074c10749b586fe26d45a74e91895a3a427a2c625127a18fc19f88e49e87027c1734f418516287279fc73104f60a2c33e4f3d83b2269279dc1e30e153ce614281cb04953cde17682d89e6b0b0c06d82e69e67074c4d08c729e630ba453f4f2f8c6a2392792cf2506423cb60dd83069e57187449e4f29940e07644d04c578b06315a792cf2511823bfc4528f27940e1e1c37a8ba29e4b0c6478f4c5798ae281a54ac2a1152a0e22791cb1b14821e9420285cc9e4312b450a4f1f85e229fa774cee90a513c764a288bd10822d6c4ad4f1b8c4e21fa78cc62712b53c5e31389588d9307c415b86c91d993c560e988ba9e2707541b98efc93db27b407d4f118c4e257a787c9b30f9e3714647837d17b53c362188f0b93d22d42740c5a91d012f4e5e9825a9e13220c0e988bc9e0f25ac2bf89709e0b0a4c6874f03917a0a4c4364f0191d623bc47088f519a223b25dbc1e5176d3bfe18e8ad69dfb15fc2984efb816a05e45044ef99146189c4534ef79042189c4064ef591ea189c4754ef39186189c45c4da392e605364ae862b12d5025677080fd1b4619f2034c149029a02540344ef1931e26e456a82ca94370ef450d4eef817e1efa585c0b516152d3605e82b1169a0b32776c0bd085d3bae0568c348beb17d427186170b8a1432774c5a918ad3b9e1b58a7c9dcb264c3e38aa09dc709bc30b4ee1830a00f407f4edf80da1e7276ec58d1d212fae4cb89b917d53b6e4cb8b4a9db304ac1844ed78ad20c1a76ac58b1d3b12c430346b1819239ea0e8c551152907060e881c10ca90636358818c98cb07c45a88c650a75382e25780c1082a2e1a3e8cca30fa12ca60158b28988300f46204747816e1d1a53ec1cf14f9309e01f8c269aa70d846a9467f815a19fa1c1c4ad0bd6180c3e087cf1a621d4420a84e708961f1c3a4842d0f961ddc1c8826f15c6056c1fa80290a1e1434048865b0e420e0c1e486690e7616a420747d187e61f42162c35f0589361e14b8e0a99fb329467e4be999be2fa265ac3ef1b0d2ca665a8b289883102c6204a1f996a287a464ccb1119139b60138e6c9c570d7c74e4d4b85ee352a703c3f51c0d08ae1f7822a987f0fcc71549a9805626a2549c3f3187d2a265448a929aa70fcc6a9464d86be19326a4c3631a9133ce49d8cf299e324bc6784d0190ae3402692c5ef1a4919fe161867e9b570bec6d54685805a1a126f3ce2f1bcd3b4e06787a6996f03243d44a3d996e28f2768c93507890e3601a838c871700d41c54ecf882e106432e87230e720e0466c4eb7864a3ada766c293041939b601e80391cd91d1e25c87468d931b24164439b86fe10541b5852d0efa1e143a8872d1382113c1cd843101ae00dc05381109d9728ac3934c27880e06141ce8c2701fd3b260538a16861b08dc1864d6981c235a2763c40507313b162bf89a29d8707943ca4ec19386181a75fc071009603b40894c9b86da326a75ec587012d3aee49e83c49d7322bc66888b69b0f172c6c34eb785e23ad653f87949d6732144b24eb1860e08d452e4d5389ce138c6a94eaf8b0609f42e74daf880a17ac2bf85ff1bda1f1c3e487cb09d61ca439587770b9a14542d385ad030a36ba756c5eb0afe12c42518e0714093aae018803508b13aa64fe876e969b07245a64ea78b06281c5418ad0871300d41c44ea58642183a668c5a919a1025e4dc860680a3025c0284ea3880e062428a4ea1880e144a3aac75508a13a7e5b88e3a9d3b0da41b6899480a3014410d4e9b8bd6185a748c36b1d213a0e18c8e829d33105425c80b7168d347e1b584051a3e2c3a74bc7370f093a5653f87b09d2710147464e91967618126c4cd890b99077e25a818103bd2e864cb89b917413a3e0de8e869d073a0c3004e55888210fc1b2849f1ca9289651284409d1b05ec25a81de9d1706f416e4e898bb6113a743c57f1a6637e2510ca210b9d3a160e28654990f16a46434d8d830212bc6c64e838be2031a52fca5f05b12e3620a8b8c9d0315fc69d4e7f950614a273ec1e30f3539ee18c82da9cf302dc25c874d085d39de0f187949ceb0c6c1844e7383c6298272dc1e30f65394e4b6861d12dd3946726828d1c9f30cc4794e4d914a18744534e4991ce0a3444c4e4191da0a3444f4e3793821f1c5f54e358afe1e0e3c18df89c6738cc31f863512d938ce477863111e538c66f588f50c4a23ba717c63d0c8223ba712c8e70c6a252270fca431c2f18fc5304c139826257a70ac6f5159537ee0f187b09bf315fc2944df58bfe1f1c520852f08521eba6c6cd8d0a1d08060d882008b9317ac2738df51a6217242e38dec9beb1f4c3ec89b90eee17fc2e5850c9b9715fc2f58dca9bd718a431f896e9bcf23ac31f895a9bb7239c6e9c63f1289372e6e585fe9b9b0cac16b4b8d895e2e326e5c5a91b5b27f43e04d8589ce16a429c87910f1a1cdc3ea8d85089936ae2ab8d8b809e087a6c3c22b0b9215926bec187161135be06584770879014e02981129a8729042944d298de6264c4e087c717e9348625c8bac812f085c04b821a9a13030405a883899ef12d45074b818bd62e0242cc8590789) (q (ReplayFast.packedGroup 6 0xa760f08215053a0a9c03e4eb99d7222f27e2c1e30f4d35ee1b58d7b0a593e8e25c8fa29f8710042864fc190ca11e442d4b49931e265c5a44fbf92a611e449f4fbd9dc6143c28681551f7702440c5436386c20d8c47e84e708953ee6274845098a30dfc6284fb7811206327dac28506a93ece25780c117593ec628f8a569f5f17c44f24ea182fe3a827d6c16f02fa196a7d5c1c101293ea6148804116e936fe2738dbe98970fc46254fa7904623745ef88a69f4b36d444c4f9b805200b45cf8808812b02541644def89863e6a6daceff0f4d2f46280845a961f0dac540899717a22c3a5f4c38311e52c6e47a88e910e223ac47388e1070623cc1988631111e3b9c4774a2b9b6a17523ecc36b14550d9e20a87d30fb2265c39b8dee82a7239c20a84e711c21fd446f863111de10141b381d306d6282c24f84a10c1e15c47918b1b0b5a1df43c28a410ea21ddc3d28ae31b92054c5f44cf78bd633da631c28518c53e8e06085eb173a177c5a24fa183c6297262ec4c509a631727cfca7f14b936360608d8c98932a046244f9d9dfe1eca7cdc4d10a3a0f127ccc58900ba094a7cbc6bb1f2b3e444514b5d96ba18027c9c4f90c353e4664088649f1f06840ca807c9f1b15fc6994f8b898e21927c4c01b1aa93e1e1b58c609f0b0cd435d4c43837a149c6d5836504f2310c5c74f8385f629d27c0c10f022a03a4025807c9eff127c25a8c1b0196214278cc6251e313df60658a249cc713547314f7b9796174238cc7190ce53de60278a709eef0a4c6cc4f758a9a155c1c54051837a01427b9c08b15253dc64768f6f8a3e290a7accf590f993db677f87a889af166c26b860e8cef19dc1ba4f6b8b2a3b4263fcc7f12b1131e26384d71da13da61bb83c49ecf13a46e44f6586ca15c46304f639d56003a3c0c4ad0f013d861c584529ebf24742ab88889ebb3bd4320862912c134b6696887e9e573cac35d4b279eba2c9c4ba4f5d8c3a3c427adc94b0c3a25227acc6f513a93d5e1468cd29e6715fc7994f4f83b2074c4354f4b93261f1c34f4f499dfe1e3a079c1d701e53b164b78a8583a63b146c8407b80f62a12151c07b0545262e03d898a853f01ec14f43c580f60f1203ec07b00f93cee2ca8eba9e5f25a428f87949e5721a4782ceff0f293a461b2843c8f7307243dc4dc181f62e5c6e44d8f8986134476846ed851a1bb461847818f022d5a04cc099013a087265fc54d0a9621d2377c6ef0591320677f8a5c98ff147c3d94ad992ca14747684a83929e306c4a1493d99020d5249cc94710ca13544b849358a1e0f2c289493186d61cd2496c54d05f62842494c46d08a5249654185cc91f3363c2e648cd9502281a03dc935119a01ec49c833f1e5d239618f860e919b01ec79589389167005c4f148978392388243cc1891b811ffe2058cbe87fb066440143fb815602e432e43f9809e28921f6c415124101ee03d8934813f15fc748407b90f22b6447282f7126223e43ff83f907da0fec1fe8f05116601ec4968dff03d615fc15b8629127a190457789290f821f343e589b10dea1ddc1a282e71332274c16488cd01ae027c00e889703920c4c22d8651054a0d744928cc902d6139c63f407b9e0a22cc56c88e500f618a449e407b926215fc56c807b0ffe0fb42f58aef0b5238d474087c11a5e07644d987cf0126098c647815f05313c167828f3b10f13c1656c88e50c5224f443c8ad911ca0bdc383834511993bbe0db8306827704ec12e487980f621e2747ce8b0a5134ee1bf844a9a4706a417343b98be20ee25e1c36f0a4d24361b28530906f1614385c4bb0c0d11564d482e68773161c30040959dde0b4203dc93500f624e431a861d1e9d01ee69d8929040624c447c87ff07da0254496807b0a9615fc486840507723c1447243b98c5224f438588b3056e348c498409588aa1e843618e8f11ca0ee4498870b116618a449e83450d760c542d481f1056e273c4728629127a34ec494870b11660fe41fd80d71e9220dc04a80e117853d2669d8929077224c417c819906ba09e41088d99006e2434240811288ab24c474788e50c5224f42d485eb03e234ec494870b11660adc1fc83fb13621f3c1738d3101ae249422a846d012a20da747c5fb1a7624c42e183511e92191a69dc70b11660adc49886330c4e24e449e8d238bd634b250cc5db191d21660c38293143237221e0c2b91a590efe5af82ce87731c2c45983b9077e0f0442c8d23127224c447c87ff07da074c2bf89a316ba2362691c3b9077e0f0442c870b116624c43198635125223940c082931b620d525b0c671008d1c2e38588e515b30cfc7a5470b8c5224f431a89390bd61904494820312622b64496807b0a9624342028d23112e0c8c3854ad98c5224f431a89390bd624c456c889706463a3c79b4ad98b520a242c38d3a9453101450c85148e171c2c79b492186d615fc216878195b217fa37bc0c916c107fe1978780812b0d341a58095008624342348475124a360c4904095856e080c49888f90ffe0fb47ab80e109ce07fc496807b0a9624340e98a2903da025434a86970ea22a042268c8d0a52326c29683d31a9107fe07082b703fe07c449080bd0ded3d5e1fc83fb124a355c2348f57124128a61738a29041d3d5e6bf890c9e9f3d3c472442b885614b27aac31b05b53d4e02386710cb53d464dc88d09e9f) (ReplayFast.packedGroup 6 0x263c5d1409982a6026419f88f1148e383404c833f118e054c4788a4707b623a44968c4d1e013b9677289d2918f0cfc04c81531eb223a47f8847905f624b43188fe9118e3c027b7c2e50a753d6604c815308c63fc417d86729a3f0bec3238c4d8aa628421edc3db054130267ef885c82230bbc0884b1788f22b0a463c2fb00e711e4027855716b20ea41bb80728ce73fa453a8d5708b205a428083bb0986302204ac67d0cb6231c04a45498a2a232404980950d0219a43528673024a04d409b80bf079e09140304099975e02640a98ff105f60cfc479838311d211b42a44a5f88da0bec2a4c5e907b7154c32342018a92259204cc099175d02764c9899a81330cfc04e8f5901323134455409d867e3fc40a982fb14be22ac7ac8099867e054c7f882fb0c62391c58b88e9071a3c04027855716b20ea41ed807387ee01cc04e820101312c5e19f81531fe20bec31888ef1c8e23b42d487f511be29d4470840511f23a9c2b98581111e3dbc42884af01822c5c68f87450e961d244d9872b0ee625ec2e98f7314b13dbe0a98dbf0c253d6619f8ff108da120447486311ede3c025fec583080a2ff27a2c8b714ea22ba785c85514ea2172754c4df141536fe17d85e91eea11640188bde9a4f06a40fb4ab781860dcc55b8cf493d3030c1b98cf513d210d2682c2b7156702c45594cf581860ac2632c2ef14fe1e9a626c31b0c252f1e7d082d6977702c46824baf867e239a5cec33f111d2b762d48c56820f041c16e44478f7e0714164442b9a4e0b620a9cff902a610ac19f88711fe2111c4798add1bc60bcc45582b7178e10fc24f81d30ddd2b7619f844708563fc4438815315ba22ac066843f08820f8447985eb068a231473d84db17760c5c7f04b9b85e603345cd8b9c95bb0cfc43888ed03e2111c2158ff102a60adc56e88e9175e2f1e47980cb178e12d44284add91e60adc7bf8bc708820d940e98adc978f029c5da49ff93862662223c42b1fe20cfc22388ab1402184e1a288c4888f0cfc7b7833f13fe0adc474887111da07c45e380a716a2319437589b10c26111c1734bc7867e21c447681f102a610ac4ff82b711d22ebe220836503a614b43be89b11366184c1738447160d2b962738a588c2726cc4f2861312f927fe2158ff1067e21c44ff88ab068a23145d780a71486147c0dd88ed061e3194572837d1aad2ebe60d84c309a233d25cecc1b0882378c5bd83e10716136c24b8d5697370bcc5bd8f7c940303347de49ff819a0bcc5008c1a93fb06d43c7453d8f8e2e02215c33f11ce21c43fa88df11c63fc40a9842b11e617ac5d7833f056e239c21588f30bd62e744288345118a21c42568be111e6223c7ac860288570cfc7f885fb1c660cfc473853d11d2139c7f88345118a3ff4455887106960d3407789fd071e3c2c0e9834d06960d14462842b0fea237c4718851064227fc24f84a10c1e15c480187530f4636fc6268295189527fe273834b069a3d147dd87510ef62b8c6df86cd05ca312c14a820c93fb21c447388e90fea238c470840506d631247e587270ee20e7c5e38dc88857139c3fa88df11c607c44fe86eb0efa10ac7a2453d867e3fc41a288710fee054c75489ff0c2a2bcc47681f109be23147fe88ab1736403429e4b9b89be0adc3c9870117360b9a807cbe110a13aa62fd8e3293ff111419f88e7068a2314438834b069a1fdc80787f511be238c0f885a91d5227f43d089ff0ba6332c809c31f15ae290a4ffc5a90816100c32d8db30e42323c1c089fe9e8b1dbc3a286eb0a1a3eec2058f450cb527f62d489fc9d5316a42028ea9093e12bc42883210c1e15c447c4ea98b523aa452c4baf91560bcc5bd8baf11c140462e18646a01f2bcc476500d86fa114a765c36b1d960e62805c4150832039a61ac0b1186940260f287969e1b030c1b98f0c9ec314cc7b0500791423bfc53050058a96377a52bceff14ad400e4c78a81085540060648fff85e60b6a73dc0c905e639ea559c419170d0d9e0f28ab2811b023428a415386ce054a5f4c1f11679054e7fc8153067e239c42888f108da23a47e588ab068a23145f48ffd85e60c6c16c83070366290a7e5c8e710e23c2e7d980c11e153ef61798f549e8b03045a5842f0832070258dc0c113311f660bb8f4482a7054c1b3c4791fe1054e7fc815303ff0cfc43841539fe21204236813101de0cfc47187f511ce23a4470841509ce054c47985eb095a0d9c7de87d90ee1054e7f884811f960cfc236815303fe22aa0a9c8e91636054a7a4cf4910d510ae0e9842b16a13eee2878fbb0a1914c61eb85309ff702440c64ff9867e23aa7e5c5e71fe1023e0478fca9fef183c4794ff5911e346c16f4ff3867e23b27f8c33f11e13fbe7068a249fdb14a42e385369a33346433e4fcd85a20b24296852905760af400f8fcc93133c1446e41118222013c7f14111819a044416e803113113fae0d28112954f154c5534fe99eea17a27f3c57f12b5286650c844c9fcb00bc08849a58bba26927f1c0cd14493f8669a888e9fbf21844318cd110a9378e6f186469fbb226c4498cd111413f6e0ad844c9fb30c5c4524fd7913e3ec677f8ba89f573ec445d48a99f560af44544fd5896a3bc27e9c31b05b13f4664088a29f9f139c2264c6b89aa31aa7e6c3d30c993f2e04985129f9324d43994fc78522196a153c57f012d))))) (q (q (q (ReplayFast.packedGroup 6 0x105469d4f5f894e180a7a4cfa111093d06569824a90df21bc18c88489e7f032416e4493892610640924f3986363f625bdc27b16f53c360c1867c949b061c05b84af14993c1618c8e94956702ec5594edb94ae2132763c6a90d2d378e00d84349aff3d24424408d8e221c5434c8777011a0402657cf1f04e61faa63dc0111b85315611d8a5c949b0d545268134983b0d7c2974c199f420b7a5f4c28515d92e6e65b882496970c0416d4af785e20b6a298c33f11ce14c404c88eb105e2d6c4794531867e17ec2988e331fe1192613585388a6314c404c833f0c92184c475882f11ce02f457b885102f612bc0e981dd1692238c34b877101f6040428a815b081610141a589e295ef17ec57b8b9b10e12bde3fb81cb17be223a324c5c30c9117d62cd8c788a6317ec19f85311c6623c2298c33f11d6239c29884af10a223c42fa8b4b10e117d604c833f105e239c4758af70de2267c3798b050a6212bc42884a1093e02f43fa88df11c630f462a88c5068e0d2464f867c8a630cfc475809911ce20bc05e853111e21dc457b86f313822eb447485f510e230745a5c5fb068a2fa22fac099105e23ac05e85310d2e30f43e987a30ee21b143fa88df11c635fc63d88e106e60dbc6578b4b0e9e1d2c37a899f059a32343df85290bea1cca5a5c8f1017a1fd446f88e319122d2c5d686f30de223a44cf8469193e30640ba867c983b21440bd85151832101460e4db186d6238268fc6a10cf931561908c5497d323145cdcf2514852dee5e48f408d1f1a3c07f4ab38072040252fc335018d296e4638f569303076477d46a59f3a217a2aec36f086914c64c78eda86cf0f442984099813223d42ae897512e60d9c23c8d1f11121a8c46182f317362dec6f18957123a25a45f4878b15023b0469588a68d47026447a855d12e60d9c68f888912c224ec4848821056e1a8c3e686f5067a274c19d8335114e2374782886903023d62351c55d013225cc1b3897511ea258455986a3096a296c43446a391ea2acc453893b1212208454e86030c0e23742f685ef1302222452f83cd07b23c1443481810d4a1c3c38a86a9131e3bc43bb8137115202bc28881590d460492352c181067a0d5419d82910d02196c35288a90de6199c09c8137015e049252fcdb1067a24ec484882114bd2ace15b893b121220845e48ab30962128c731870f131e274a731c33d1cc52ace5e482b71276242441086030c0e17bc2c889811112275414289930e2236da52dc0990aba25cc1b384790196296c5594ec388f210fa559c975153a3e9a52fca4f1b6d260617d8b4314210d9e04c896111ea15744ba897312962acc46183670f8e1d243e6871705e612b476088a7066a237473d886903020d54142828d111225bc52f855312ae377c20a898112393b0619a88dd062e373676182d8972703246e6436785e612b430185f111ba39ec4348181095a180c2f888dd0bb6181c1b3870f132e2d5c05382db062e16344534367895a180c2f888dd0c0e15c42f7893b121220847608355114e09e418b83669567157404c897512962584256897311ea2acc387898f13722e844cd8b8f8a4a181a559c2b7095a27a4559893b1212208419e8b8f0f9a1f2c37a87771336072432a833b0cb606244648354971f0cf415b84ad13d22acc49d890910422dc430186070bb617bc2c58b870e7236dc053865d0392266c56f86f306ca0dac3bb891d0902293c44482fb171e013c1ff8b930229293e1488a4e9d830cf4256860717921644731cf3f1b6d382e7d388688ce719cc4534dbf93a616347604dbd81422792527c27f19e5157604c88f512c215744618f7f05e6293c4a58479019a2cc46cdc60d087d293e5278dbd1111293e6cd82f3200221a40c08fff014e1e5452782d9114e06f414283550e1e1c444cb86c7162a2bec48e900512d136f66c98d9b86362d926c9c2ef1d692b0e16f81b30f2919ce56b879486cf0d9c3ca455d813223d44b0893b121220840778f7f0aba11e4561820305f618c44968673142225bc4b489571ebe0dfc2028f27114e364c43481811b760a0c14b8dbd03ba0cf432d80950ce21bcc0228d9a9b7b266c4ce86eb0de20da43a8899f067a2e546468a1c9b7710141aa870f0e221c4c4c787290e56266c6dd8ec69b27398c7b28c6a95873ce4444847911ea0a4c5618d9310d1157604c8f7f11ea0adc4b0893b121220844a58dbd1c16080c17d86310bd2391c4b78f5f12d20dac79388a7133a07746af81c90cba15744ab8f0d1b2e21a419a8dbf11b93c3614182971e19357e0588d5f17753c3632a8ecb867a196a705c94b11ea0adc4b088891c163b2c4348f0d1e7318c44b74f0d8526365a765c98911e9382e44488f512c2229c15b89d513261c44378899f0dbe1994142893b104218c44b78e1110f2160c19e833b03da01b419a857b1e721b541174dbd9c1623d22aec36b080a10541bf8ecb1b7a31842ae8c4e9c173c34318896f056e252c23689571c1621a42fd833511ba3c943ca4f0d856e252c23689571c1621a4240833d066a23747b988891296255c20a891d056e24ec484828513aa1bcc4e08f0d06d62eec7dd4ecd83e23b327ddc1d318921b14109820d008226a27bfc09912e53dce78288a69eb31c5c37a835511523f1a4c4c33513113c0625c885e813302647fc4c4d9e3e1eca463c70f07b7) (ReplayFast.packedGroup 6 0x3bdc5bd8ab306120c1c08b82210cfe1ad40d38239142a180c35685910bb6265405d805708660084124423986e20c1c5bd86b5047200341848699084e01fc03e81270727217c313886484a302b4142826505160a3419f833d16aa2cdc3e087cd0f8e1d44335874904a210540708bad089e10b407f80bb072509465de8250966f3d7c59b85910c0d2ef63e687c70f9619ac3a4877719763384737865f0cfa1db42778c890bde105c4f3c0bb1a8a1eba356cef704a22acc32f8f5f208d0dc618c886910c6189443242518f963bdc4f38ab30cbe0c243b68117082608b48228b7b13ce0c1c5598ef70f8e1d243e6825106e21ab25bdc96112de18f44b9437181760dc2356c7c113ce0c2408b867f1dee19f45598651034e1ad2128c2210dc219ac12880a70176370c3564b55867a02b4132828b051a0cfc25384b7166e1f343e3866b0dc2109e2568ef70cbe19f425b84a7095a279c55983070e7241142f6842704a3088407d810118f6094400a81c716a51ad63d9862714b9109e05d842720fa1ad259bc28b051a2f246798cf120ee2dec581c62510312ace47f89090c56240a4f3c31910d2218c315885e8d5b32e412840ad815a1ab438789e704ca0d52356c0b7067e2a6c35649e7802202b2356c4b90d5204d408b86ad0e8f3be444e4011897202dc008868986aa1c3c4cb89b916aa279a008c687005212e405b86890f9a1f1c33586af0e92040409c8435011600441ea8d548d131a1c01484b9016e279c3038b550e9e19ac35781010272022c00883d91aa91a1e59b85db0e8d12565818d7e815b0cec19e80ac85c72a6c3b88e6e845b17bc2538494815b02b419f8b031afe2ef411688191042189440a422d815a2c0c6bf81af20a608b43e687c70e2e19ac3a4835501f604045598ca905ca0b8c1048b5315a61a1a116c0ad067e2c0c6bf8bbd035e3d7c11683550d121c3a116cf5f045a32bc07d422d9ebe2c0c6bf830305ca0b8c1168caf8d2e1a264cb8ca916e2287425b8bf4845b3d7c03686d502022acc104907b16a62dc41168a1d096e180c5aa89c10d112ef60d7829306aa1c3c388899713721a647af8e091c7a31d2581d053195e3e520d7ccc3160633b2056c33d20ea0cfc05390731afe02ec0568cdd0f821f343e387170cd61d241aa8cbb00da19f436a8bbd075a12dc4d48d45035e399a5dec66b177a33843358cbb0cfa399c05d8d45015a26a403686d5035f0c0c0e181af045a17b42bc8df4977b32ec33e8303177a02ec25684a7084e41e44f2907d9a8a41ee48289090c4a240a83cc5ed19e633bc3158cf099bb337425b858b0c0d33767af907520a641e430185ed060e337411a87630eb2287283cc4ad067e41e477bcef7103141e62568f5f067e41e47048a1d19e633bc3138904a0f32dc46788a1d19e641de3128904a0eb029c8398d7f19da1c443638291007a414c1058b7887a726e47af89970c06181c5d08ce10bda0f4c32c420b85ca32e41055073a0a62bdc7ca4e3d896e38f27afc5ef1ebd329665285eb126d41c60f182dea0df14841e2506d8186075c1684447888e1952835c8bb070e22da834c3d70a4d419e0688da6a0cb0c6c3074eb19d621aea831c31715ad41860da8ba894c7334c531824aa0bf0f14290800ea0bb021409c505b8f8e073c6a15059851a220a528ca511f69415e0538998a0ab414c426831d1115414e18c831710954146432904f9f42277a155c44305560de2637c1d318de273259ac0b5166926061468980a09b116c825c9fb093941262519044a08f181c822c5910afa1ce2758c3171d612d1625384171689410e28f838a93e707644f9503f97be21925f6c1cf207d276e18b89da8383388c0e080ab17d941060538a24a07f0a144d6503d9bc214027b1c4611dfe3d8a81dc3450d7540e618c8b2e9c270da42c58e129a17163468549f38b1a27ca769ceff1da540de05086b2a06b0f941bc83e304b106c62aa82a3036140ce3e78ee2828f0f940a34e91814e3a42818ca51115140be44c8db59b6a216a816c47f01313db67ba80ea905b3db4416502b8b06073c38787110e262a04363872b0a56084c1cb85d4a05317ac69a5027805a00ac29d50258b16149a66dc17913ea336c1aa456f8ade06ec2914f8d9f1a149a1b8c3710869408e6a286b2892b105c24a5021910a210c80d88bea03f29fc3cb4ecf882a3b3a011c0b3004540762bf8d4298f7009c63d454984ca1522011c36d004538b62518e2c811b06140464ffb87de3fea63dc08118f532161398c849e0b0bc47824d5f857a357a80dc2ef1f3d0a76006829c89af0cc426b4c4b805a312a798c3271e611bde17586f687cb0f941bc4bc38b022f0a058c0b120330af41655017852e40560be8354a01b3ac44514ca782f202dc07d415d82ba329c63a4b9385de2e4a7dbc0271f6d2da65b482dea0130b64804884aa0070bec178882a9fff109c4cc4f0d82e63c32618c2b7186133a66748f1f14c1198e30186630f8d2cde0bc80b7166e279a66bc17319ad3ff61af85269ff3161450a4fe99f62218268acd1505b13f8673d8860966f2cdc07d4fdf830600fc5bc4c5f9a2a2282011c05b03b600ec0118c5e9fb302144c64fcb9e920b727e3c32b15ed012e02581149dfb0a346ca4d3386d615fc6998efc9f7b0dbc2164b9383ce2e4a7ddc4b70e613dfe1b085369ecb)) (q (ReplayFast.packedGroup 6 0x1aec045867d0cbe1a843b6812509de0e4c289893510ca0c84013808b0cd21cec3718c31060e088400b840f0fe235c21d7c2390c4225720d7cdc9007e06ba11cc057002208e419f83af1b062c9a1d7c0571862264c38886f30eee270458286eb056e0cf419d8335067e08e40088937103a02f41d781871aba0d54045862512da1bb4046c2930119005e0c386f30eee270458286eb017a0cfc1498016892b0cd446943718816145211dc5d3179a144a0d7c80709dd015e02b81af06e208ea249c4d7078909d62b682750b7d0dc61b880e10c3a18844ae833506760cf435d8e7506360c1c08b82210922219476c8c5510ca061c49984c71da241941e384d70ae2228c7ab828d0e1e2de436d8c7b049d12460c380b7194e3b1c1c94371867e004430f8370835f0044460805712e20cfc0088937103a0cec070862512da2c9c0c381af10ce02dc65384af0d2e1a6435489970e221dcc09c84351eae21e44bc8f88835f061c008833511b60cf419d8907126e3c1418c888706120a4c08b8cd316f206bc38680391cda26c433f845480af0cd402b4431882e10ba1d7c95f0c4e25c202bc057047722fc00882298c3a230202bc0570d75023603686d50d021da432d86710202322400b84ef04523724001804880af004402b89550c3a254a02bc057075e023430e823b084f061c4ae423b80ae023418d861d060e0d44077823b06023f4c0d98a5c8477015c046861d075e08ea00bc6810ed232240808ca909de144c6e489e3002e10c42ed8cb48477080c73a811712ba24cc19d833d047602dc25783930d561aa434c87490e1e1dc4080843510f2104e59288b2847724cc101831b060e088473a8865092a3b6460c81271eae0a340538a5d025a1c3c388823b078a2b3c36d8699078e093c63d8100811b0ebc008881d126e257c19d833d030e104c79c83191eae0a3443387110e2a02dc2578a4d0d321ddc58c808d0a1e028c2488d1f0249104e008895f030e0cf419d8937103a03bc184811713f6104c213888718420a4c0d7891b19a6196c2da870d0e42259c4d98381160d109e782827310ce22941468a4c8827170c1a8864a875f0044313862112e10e4e257813480af004419f805706e3394c4b540578c4a015a11cc01112e1015e008861f12e1004619f801112e60cfc008805711862d6c4b089091276208419d833d1862264c11c863d12dd0d860af8370848f3bc4387422d82aa32ca008c33500ae091c19e833b0726004421180ef0c4a3c741b08b5b1862249c47f880d13261c443e3822c86c317bc2f688b10fda22b445c8187095a08ac28a877b0ee21c5c4dc822d9c7a08b2008c247067a0cec1b0801116b630c449388ff101a264c38887c71c1238f47af8d8719d633ba008c36100ae091c19d86bb116222e40c384ad0c061f3438b8f571116004476d436180ae091c1b04393917e2d6c4ae436181de108c78e836116b63c644ae43618c4a22fa116c5ef0bda08b2123c361048d0dc60aa815b18b10d8602b833b067a189c4828819126622fc618899304731c443e3823885c702f4618825181c227b2123c62b0c4e25aa11ccf5f1c1238f4116ca1d1b0e33aa02bcf8500ae0fcc499822d124e061c11c8857016e0b8a11cc933045a249c18c8307030e20041f982e3014e25fc16f422d867e189c49d420b8936289a0aecad70f65015e19f805702f2061c0ae90530ce6414c3a38f9515ae189c3d94019849e092c00c805e82bb015c0bc8353030e060c0b9833b045a082c2c3815d1ebe2f2471e86011a021ab42ee83190eb61d4c183866b0e021b844cb822118ea2bf412780bb1b85057607084450676061c0c18173067e1f043a88bf31f362e7c34083610ed213b41d783b502b9082e02b8353067608b40708445067e05e41b88309060e045c110858d0415057620a84450676061c0c187c10f9a1f1c3a8866b0e922fcc7cd86ad02ba3c342f784a713cd082e19f907b030605cc1058f5f1792181c25b8a1d19e22c0c679420b8f821f344d887510dc23e6c127824b19ae3c3400c820b1a8a348a116c33f02f2061c0c181731dee335c7868ef70cbe1a043b48413045a161c1c9842706120c1c08b82210472091c7af8bc91c7a1cc2123c0030b0e1f34370824f1b8612dc1e78b3e845b3bdc1b8907b16f60c2418386b5022e08840d38239208a3d7c11687ca8473082c7af8bc91f76181a105c7c10f9a19fc3708655049e006412540ad84de173a02bc057097202dc0568303067e08e454d82e30d0e1c3c0af802906aa0a2c132820b166d08e602b84b9016e1a2405682650516015c25c8303067e3bdc1058b3702b61a1a105c265097202dc3e686af026a04e40ab82470cfa1a842498e7880af02b4128820b00ae161c79082388d5b0cfc19e8bf301c213b45cf876506c21cc211cc33f0471109e48288ff0c4e242211cc3550e1e1b6c1c987110d320cec19e823887270c641c9886884730c1c110824f049631ec0de8b68841712dc2c88a14835f00f41aa87110d8e06bc5bc80a70415015e056825106aa1c3c4dc8bc90e1a1d4402b823907a71634790423993723d7c19f833d17e603842768b9f0eca1da41b08731096e0f4a02bc25106aa1c3c4dc8f5f0e2a1ddc19f833d00ae12b473783d31a0d015e19e833b067e0dc4056825106aa1c3c4dc8bc91ebe265c36d87110e1a) (ReplayFast.packedGroup 6 0x197c02c81aa80af25c4451858d01e621944b5814d096a181c3e5877700ae25942dc861b081f137c700405781e6228c4b8814d10ca163425a86070f9a0cd435d8179142a09ec145881912660cf4334873b0cb61f2c3bb87c714821abc335827912d6241400880ef0a66202444b840f01c235a407f80b300ad103e48c896b128e254c22f840f0c36115c2db89fb0a4606ec187440f89be186428883ff081e17641e385670b41225e2c684b50c0e1f1c52087cd0cd605e450a827b051614a401181df0a4e071c1cb8b5301fd202648288190aaa149c294891906da071c1228655015204e2099c17906aa1c4434c870f0db61c344d88b7901f63f7c01d80a9026619f46a286511a46094a403c5f11d0d1b8e2c686e28fe31ccc2f78e3a82e71efc0b94395872a103a100c587051a3d5c57c870f0bba17bc4c789b9059602e410040f381e61874079888511461fc445f8ba30c4225744c987111eae1fce30f896a8fe300444a3904f1f0908065e486010c0e177425882008dc714a44d18a410f8e2342100c73302e70b2c055844681e703cc452817304021b8c445889511221fa431288a10edb15fc3b4c6ed0e1e263c4dc899913362dc434f8607017202ac3a3c1c90bde12c44ca46ed867a0cec43c86a10f9a1bd44cc899b0172225a350ccd310f22742079c17304021b8c07988c103b2266c4c987111eae30b2079c6ed01e61fc43b640f3867a03bc2308eab0c4a03cc3a387690b1a1c343878713051a127c25189b1131e1cac57c8c1b0d42177405380eb070e2bf44cc88bb115a287a3f8c0e10c4a03cc3a387690e1a1c3c3898587051a1d444dc872b0c02176c22684df0a0a3dea3b6c92311fa22dc40486d28ed303cc3a38ebd0e1d1d1e45e8903125e205436940f39eae334c45e8903125e205407946ed8022247c40288fb0da622d2371c011066a1aec33f831910f60c1c53489e0840305cc40c8933120a228c4b88201117e1b4e07981870d6b334c387898f1372266c4cc8bc9038a075c05586550cba38ec2f79045132a12c450a40f3867a0cec14589d1138603ca350c00f208603aa100c011128e3e14827888482e708043508f1b1f0a184459381730307189c44e4173802219fc31388b9101a249c47f818302e60cec07986f1133e1ab62c68a8c8357093c12981ab045d03ce079899a8d5706b411746a19f0a22144b888a30022251c82788bf05ff0adc17f468983b23a1a100c2011f0919ce0088a30840308043398f1b002219fc1e5c62712be22e447f8927101a22742c3828d142a0d543878713131e26e4395899b1332382430081c503ae02ac2f7899507961752343c0e11d1119fe18c82f105b22cbc7e246739e32080217fc58d1e790946128899884032214008895d0c16228c4b88947120a24cc40c83030ce60804146858706aa2de438780130db6263c4dc904f117e02ac4cd84471c120cec19e81c50da6196c1178081049d0806339801112ba182c4518971128e0d44077896b209e22fc17f80ab01720cec19e820106aa1c3c4c78f50840324cc40c82790516196c15b89051032111c32a86eb0de626c458282e701fe07ac0f9803704020872339c01112ba182c451814d01f60a345bb460b928e035c070895308ba299a302c1dd0fe516d627c84568adb2c3c3b8455d85e20cbc75a45499eea1162276c63112e9131e2c68e56896f26ec30344a78d2e265c248c0b71a410f6609c83d90c09109e255855c882713e482643af97fa246a1b0c2ad0e1d08e63e3813d948234aa046ca7f14c1005e71e8f5f1b0d004609e83af067e00445938239095e02dc0bc808d082a0cfc00b8909127620844618eed1a0a2d245c38d8d06c21d3c38787710572138437a86af0a920d5211cc017067e2d9409e808d067e004400b89751cea045c0708490827b005c19f8869075e02340088975027a182c59386311ca608e44348b650ae239d41838ed7025608842098ebb1112166c14988a7039e298a09ec3af011a0cfc0088017164e04f411ccd83118504f619f8017002225d4197860f027a2d92046c011067e005c4ba83af0c62394c5938239118602f419a833b067a30c437586f313262c144e087770e220232209c2f105c739dc7e94239867e004400b8975075e2c9c3188e53047212bc05b8187067e004400b897512760cd419d833d0d7639d408b82e284730cfc1d78017047221a419f8011164e005c4ba86311ca6182c2b88351066a1aec76c83071dae3aec110859b114e394453181bd039e3f4c17888888473005c19f8413118602f4008897512e62c9c3188e530472183c24f8b490e1e1a5c3b8822d066a0cec61886eb0de627040464239867e00445938187002e25d43188e53118602f41a8823910d212bc5a4870f19a60cd4728831f11b9104e19f8011075e2c9c0c3801712ea18c4729893b066a0cec19e86bb1cea419408b849f027a21a405b82e385c61aac35486990e921c3c3b88101086a21e44fa8412827b25d418d83071cea04f456143af802e0cfc4b942e382f202dc09a423986420cc446e88a7051a31b2046c187067e24ec4108f5719a621e4046405781160a144f14017802e187411c4017802e061c1d7401780ae0b8c11c8621084e0ebc11c8057066a0cec19e80bd18621bcc58280fb01b6270464489930e221ddc33382b716e6009c19f83551266))) (q (q (ReplayFast.packedGroup 6 0x234614b8283031922ce26a8ea4912f06041aa40c59b7a031244ac0571085215e05b8d6890130cfc4a58011108d1fce216874513620b9c0ad861b04563aa23edc11b0c991afe35f81f68edb3a1c4d18c668ed70eec1e1859e8ed32904589476388c210ea3aec44d08960394625475985122eaa3a3c61704ca36ca39dc4e70ef61d6c4708ae51b9205d40c28bf10fb61e1c3fa88df0bb6122430b8e0707a241a2386c8f50b86379c7178b8101321f34417870b8dea0eba376c33f1822228a2b6c181095e15b459246d788f23fba369c477087d1a8610180568ce700c47f2460b839e21c22dac1cf0b1a26f467d4499850a4162242c5f11a69116e1fa8edf0b6506be0dd820b061d05ce0b981d71c45060e15b8afc80af06bc30e8f850266221c0d7805710da189c43f87e510e621dc31288830f8a1da202bc13300ae1f9c4ed41339f0a121422d8499035e18943138c5b030604cc05a80b90156219c42987e110ae218c2bf82b70dda1c3c4c789b90592382434f87470c0d060e42f80b50305166e2bf8e548307316c128894c82670adc0c1813312a9116e242845b035e015c77f859b0b6a182c53087590ed61d8c3b687b08c1718940d745b588e23e722cdc057035e189431385b50b363bfc3ae800f005e01bc544459b88b6121424c80571dfe06bc3138f9d0b3628922dac057035e116c24284991dfe189c7ce859b0aae28920c1c1870d0e266401480e11326254449188fd0305166e0c380a704a21e6a24cc4991f09159e27c904b0b6912660d780ef0c22116c31384610c4a121402b82411ec6316c2b3859b071e126405380eb0c160df41c3893712da219c4b382b705960cec19e86eb0de2264c4d9899f0e2214dc29d835510f2171c172852914f607744f1449988c2306c2208a1b07c21262305c0a70c1619cc25a869d9332264c69b460b90c620544978999096a0cec19e86f31326199c38881391fb20d522cdc611035e121422d84610c4a189c02b8f630ace316c2cd896d10ce246c05a89990de62c143bb8dc08b37166c30580b50ce7214c3f088570ed9182e15b89990dd61bcc4c989b1160a1ddc3888afd1b82242c47b86ec8b37218c05a84b51aa226622b3cc5b164e23fc493880d12b6159c42f4485890a3e12291c4610b35121629181af08b6015c13988c1090a295c42680b3035e189c45c88b7067a0cec0bc80e1116206bc31288bd079615fc25a8e8d0c0e102c3e689e31bb1148e02b8523103e12dc46045238a463e122cdc2f10a873db41504523835e116c02b824104e61fb445888ad090a22dc52b884d02f2189c45c8d69096a1a5c34c86a913721c443b9833d0272181c1aa8977010a0cec6c0898c890b09cc23086250c4e121460d844107c2295c50d849989b613e47c984991aae0c3c2a182330b7d121613980ef14ae034222dc011090a21ec0d780571f0a0044077845b1a1236d2242c0111292015c0d7801110f6116c4cc89930f8e1c4447d8805123e1214350862512891216313894088b7004445a82731f0906be02b8523117e06bc05a8672835f182c310895d00ae148c0d78953117e061c12841af917e3e146408865016a0c7c00889470c4225740c3861f12d603bc19d833d035e363c11b851d061627ec10584570d3a116a0d7c31f088a24cc40c861101de183c2cd848509f212744cc89fb0de616d4582877708be04040d789188a47148c02b459b8b363daa34ec45f0715182e02b860b02f219ce4328c811f09182e4b8860b12ba015c29188bf066a1aec3398057066a1aec4828933103620644cc86f31326199c38887c706aa27440428a6d207d182e02b80110a4622fc19a86bb0c1619cc343c9ed133119ce05a8f908b4317c47a589be8acf02d44cc833d13261c443e38355130636043858d868a470cd475844b7866a276c35d43af816a26620c1c7110a45053654e89c3137d03ce07d8b971c01015e02b80f3110e187444240f381e6015c424886b110a05342c38cdb0e1e26e430384b51e35053644286251105015e02b861d00ae03cc45188650fe605344c088be829b18844ae8f570e221a64146814d12a635a419a80a70d760c6c16f81bd0b062b4c531414d8c4225747ab87130e561c3c5408011128e160c5fe891908be05340538dcf088105360c18f570e221a640a641838022251c7ab87130e562ff448c845f0e1a26cc06b845915460df47b78964829b05e407d413381c21a7202bc0f300ae05340998183096e22941d7898111810ebe7ab87130e5600444a482f11c1a0eba25bc4b50356225444887e9096e222c15b80b505963bc44c9870f0a471f1c35044b7896a06ac008889905e2383444983cb8afe3a4a0d5c587096e3d5a0c1c01110b6219c42987e110ae212c1008f57109a1c4c178872b1c1a2ff442a413383563c440c1817907960bc4291858702f20a341aa870f1372181c38687511c1a189c48988ff124e20342b382a1129a038419d833d0265159e48980ef1eea153473589590d3e25341bf86868a47184433941ab8c4e217a0a6c057185a015c0a686251141053602b8f19029a148c0088625128a2054481892f0da6261c23a81aa8a47154c2ab8903125e06ae44b8916829b03cc312886280af03cc451886512e2015c2c68179120a24cc40c828d066a0d5450a870f097612a436d89b916e21ce436b833b067a) (ReplayFast.packedGroup 6 0x6ac34e88ba8dc7074c37149a383a62d7c4d189d49403118c21f497f96e623b431f89648ca7010c59a44c983560adc45d42d5931a070432d412b83c22ea2034c12b00d106d67048e3d1ebe36da0d5c965163223b419f8969035618944b141ab959e2c6447681b51286004441f82f303560b6c18b833f12d2189c4ac88130ca6259c73d88611c822b4a0d5cb1911da06d44a18011107e204c56782f305aa0b6418b889f10262c644768acf067e25a40da8943002220fc32989670c4e256473d8861095e18944b18e4103550b5616a84c88ca70bcc18d8fd3099325fc18341b5963223b419f89690c3a06d225fc1871a1e285457c8403067a0cec25185ed143906d64b381b5163223b419f8969097e132443084b51e2d132656788130ca6277a25fcb1911da0cfc4b48f17097e163458c88ed159e15bc30387cd0f8e1c5c3578a41060e0c3c18c811710c22b140c08137112e029c122890c897f227c56783170ade0c1a0dac813036a12fc4ac41b592ce127c5678b1911da0cfc4b484c9129e204c00781b513be21840c08a01014e033441f8a9b1ad21a643888cfb096e227a500cb1911da0cfc4b48acf05ba2df4179889f153616341428a148357161c58c88ed0c0e1f3438b8acf0356225c7f0883e89932da44b38b1911da2b3c19f8969135e20fc3138959030e2a6c3128963052615fc50084c910c212d450a4a01963223b419f89690c4a258c2bf84611ca926be17980cd0c4e39ec50082dd1836286c4d74b7b8c3a25925bbc61d12cd2dce4b2833f0c4a25a25b4cb1916bb23b419f861d12d12b3e58c8ace921b24342214b1996320bb44b24b558b0e30025a4c28903992cee0708fce96332c644b4862912c92c6658c8311068a235242bc74910ad2cde2c685269633418416c4b0f87da253a581cff312d12bf611c8a6895eb0dac092c57f024a181a569c4b50302303a567c8d5066a23b2561c33d0129132606780c91286004441f44bf899212fc82f473d8c6a1cf2559c33f00ae25a2551cfd711a92a864b488810aae36a454dc057107d2a5e2f58bc120661f0253dc60320921802537c6cd041a084c0aa826b1f6d1b063028e2289f3054c229c2b719050b3626983771add081e0559018825f054c478408988a62bd427c86a280db126c097401581c202f415b87450e9e26c43a886f50cd60b9c5cf82cd01fa03ec116826b188a005404489e300da0dfc360820694d312d470c4a6788da1162531cd2b0b1a2a5a52bc8a10646317c16b4073925a01ca526c41d08363524715902481cf0b9c0ad80e6944f074c4f04a19950a21c24f6ce09130620dc50e8d872029040e0818d4e93cf3da422049bf8f8a395239dc5f5111d1afe21d837720dd163e2c7825307aa14aa309c04318dd081e1038d2689271d443e78a18836f140c308853108ea26fc1c485e311c2054c4748cd111da170c323882f0e761c0433586f50926184c0db85711bde183a309c2c905a20ae405a88c506422142249c15319a220bc3fa88e303a6072415b80e1069a0d2c17389bd0d7d06de0a98cd111da139c24981b70c25124e2ee85db059a14a43be87850ea21ddc22680f11b9106de2028a050b46151428e85290f0a1ddc6e4817b060e0c2442881b70256124a4f0c9a516b90a5614a821093b7173c2ea85a9080a3d722f0c1f10bc1274e319861d0a6126fe23084650a6126f601f818501fd26ee05a8d6888971d4c393844b0a0a0e722fac5950be9115615f834308a917862f0870105cd215e3b989f68a6314c447a44a7894e215a386c00110a1054e0a98e310e1a22ac3099063148526065db8a428e1b38c41a288c502a623bc3128e330e1a403a4a6c4ad0bd6139c20a8a6f17e60d341a581850ea619f44cb8b570176408a0acc31910a1054e4a68e2f11de18940ac888f1c6238cc6f38aa10f8e2604428831902a6261e78f8a4282a729040a9888e93032a843e587770f8e290404c882f000212d40bd88e713ee23a4291815292bf270c4e9494d915638c444789f31c651d960bd8cf682b323141a28e3082a734ac43840a382a6028c31e88ee81471cf447980a311ce11e4066859a82a7028c47380cd08f21cf447980990c22166c71840f9852a0a0450e40a385e61fd447188df02b20e3c53c900510e223b439e88f30eca23ac25681530c4a23bc2bf80f90f821f1c4d98a411a563c4c2938cc7111e0dbc0518ecf118a17c415f87ae82a7054c47a4765a00a23b4313863d11ea23bc71a8e810b52375c1028dac8e7b1874319809882b31cf40ac863311e5056647081590e7a189c47a82f30bd638bc7458d328e7b238447580990c220e544798e591c610e5630e809882b3029c064885102b223ac58a87490f8e0e544798c330c2202621cac0f9170215fc7184159819221441b5862711ea18cc47984b91c5e2f04092c57f167503e65778ef50c02181c2f884b5118a39ec42840a3862e346c16c40878bda15e42ff400182f612e405b88e311be24d43a986970ee214544eb894d0e9e1d2435787c7072604e454f8b811ebe181c3018159010e0f3c2ed85ed0e721cc433c86a70e7a1d9409284ef0002028c03080f9089e161c1ca494d816e12e421a893509222534478473f8e3a1cfa4a6c17b0ee2275c26f8697016e322c474845708d236c249ac99713722fd247ec4e708a120b6414882d1049)) (q (ReplayFast.packedGroup 6 0x10145cc880b01c2139c1a68635103e15fc6d78c411d59068e40d882300ea00bc006803103461ecc28084051732202c273858508f21e9c1b58415141612b42ba4585801a206c018802f03461ecc17c8113072a066440f87970bd615fc25a8dec887310e441145758c6a207a223c07709fa0ef42e080350066151404c8823102e10e60f88bc50f162a043c986cd103601dc03a806f001a1d641a287eb15d218d4189881f1bf238740de8f370fdd10de0068447087210dc52144fd8b86206c006843910460cfc70f44d98f4e120400887a8899329543f744479036154c019802f05ee28e221cc625103510de19f882285630614347421f81720ac2100cd5b19a5026604c8964836b3a441cf41ab86260d7204cc09912b219043138b02813302640d5896712fe22020d5c9650402111c41f409992ca080441f8099119d04ae21b8439022902660da849f12fe258c04c88d50be2080441f8965025611e4240846d12862c3c48a412b835622ec0da849f0132235454e87c7057229040a685f1014e25fc4b181b5093e1ebc738842906ca11044a14099840220fc04c8df112c9026648a897f12c6026409581b5093e227c2c386070f961ddc3e4872b0f8e2904100883f035622ec10f8da11285087e4b2897f12c6087c5fe88ec843f11e40da84c505f6140c31484c91c8a05a4280412b836a127c4bf8963113e161c30387cb0eee1f3438b85fb040220fc281886109b204ac17a89650c5211e410f84c90716125c280816908b213f2264c2f5036a127c4bf89630a0618a44b4821f071624546ab8ae5129d087e2ab8a9500e504ae4bf896311da390444b409982560264100883f05f62592095c1ab1176080441f812b11da25fc4b181b5093e24ac4808811009e2454202857f0c0e2cfc3e68fb1052e0a0c37a8ac310c102660958585035622ec100883f0a06026430888ed12fe258c0da849f0afe181c3e687cb0dea1ddc4b28575154224542028b3f04f2087c26482cb014e14540b585e3022915d60d588bb12fe15d44b1458592fe258c0d588bb037a15d62bf89e08257080441f857502560a94189881304ae08cc7c788028aeb17ec0da897f0a060f9c7d88a1b0b39080610088ed12ca06d424f897f12c606ac45d892b1202204419f8ab3159e25a4387861d131e26e44b38607038216142ba86030bde1cca100ca83128603bc0da849f035622ec55180b5017202ac100886112ce134c26283c512ca156c31489690bd62f043e087cb0ea21ddc3e8818502ea03c452c838f16ba253c27388fd152e312a5aec97f1026352c4404a59836a127c4bf89630716245452c8ae509be355c4a747d192d206d424f897f12c606ac45d892b1202204428a850f0806138c4ca82bb0fa12a8e0da849f035622ec4b286350c52259c5da8968950706ac45d801116b623b44b3863512c916863c28528840306ac45d80b5017a250c26a8860836b2a8c4b3897f11022a8c4b381b5107e06ac45d8965040218a44b485a112fe258c5ad8a83128617ac480881105ee15fc3008b5d1c1a24525aec5eb0f821f3c69887cb0eee139c5728dc90962128c58cc18502ea381a440c9630afe2202100c97f12c62a8c4b381ab117606d441f892b120220444768ab304022b3c44f870f131e26e40e08e091c7617742f882cb11aa02d47f44aa392ca18d45ae41b592ca16840da8ec3128506d64b281b5119f259c223c503072906d60d588bb056e12b40da896516d2218458c86ef068a235418a88ce836b06ac45d897f12c624ac480881111da2d9c4b384ad1a0a2da44308b730186005c4c9899b036a1c3c4dc8b8f174106d64bf8963035622ec4958901102221e419e833b0cb60cd42238aa2802f1c443e3833d002e06d25b9cd2913312da60608d2916352d9e2818b7b01312d7e2568a9c968b187431a86a2910306ac45d88811e2a2782550c1ab1e2a2a82467c1ab1176076478a889f07fa2202259c405119e2b9427384b30a263a840b88e070e8e174a19bc339066e346454e4b358526225a538c04f05ea087a49ac6050e6524a670387470b9d1a760aa8dc88b4325942d089430d3a24a424089350aae013c7c1838d14e124d64a181ab1176140c1ca8967095a029c59a88d505722a743e686f512692cd644081ab1176140c1ca8967128612b4053897f12c62cd47d8889f0b0e072c5eb8606966b06ac06a493583560b2c45d4929835622ec281839512ce12b405389290bba176c5c34929895a24544bf8963080a24d43b8850d09be0e2c5b38929129d2b4e2f78b449537161c713469d8b42250c41f81ab002223b431a896716b622ea1cac635072916864b2869d11aa1684476833f12d22ddc05381ab11762a6c0658861096a053254dc97f12c606ac45d883f19262a6a2d0c69d11aa029c4bf8963035622ec2d083450c4625a22d0c5a112cd2b3e4bf896316222aca506cb83141a2c9234ec1ab11761a7444f8ad312ce25fc4b18587159e20fc053892b120220444cc820112ca264c47687c715de2c66314896895a71a7456780a7113e20fc4b281ab117618d4476818718c62aca567c69d113e029c4bf8963035622ec065886112ca2b4c567896695a727fc5344acf835622ec15b85030c3a1a8c44f81ab117621844bf89630c6a259c5348c990f991a764b28fb110c206ac068873d12ce12d4053897f12c6) (q (ReplayFast.packedGroup 6 0xc627581550a1d00be23a8440804b2dc41038ad50c06181c164821f0bde1ee2007c00d001d005e25c80c1002e0b3c37989931c6d005e2ee85df168d0036006881b002e080c01787a909b2290c01280330345009640d85e3004900be40d80250bc6005c40d82fb001a00942ab87790d3606943d9807700ea01bc0178031022605ac0198795087218740f387b115722912019c00d002e206c01285570ef2042c34d81a50f6600d40188cd10219009608580170d3600340d287b3103600d4018809d08721e5401280330ef233443d74033804a027c0d2806f002e10dc1fb881b006a00bc24083a8804b003404e8017006600bc40d82f7043a0a943f5869b08721e5431a87b10bd6161c012823b0ef1009600680171036027417b86350f621ea421c8795086e06943d9807700ea01bc3fc8801004a111c706879b129a291211dc00d034a1ecc00b869b021616a401a8031080a33443cd8a8b1409027600b8437040600340d2809d0f65042e00b8437040600340d287b3103601dc01a80330a9615b42b585c108720276521809d09b21ea200bc1a5103601bc01a802f001a005c085877908ea08ec19f8a4306f2151431f8a8886f3003411d833f148606943d9801706f61e6c273881b0f1e07c41bc86350b521ec474d87d70d722f1211dc00d1036005c11d837b0f3606943d987a901c21e3c3ca87f9100200941bc86290c3a290c3d882930afe310425f423b801a1e540858779002e069440d86291486079c31285e50991042e006801706f61e6c0d287b310360de408587b10c6a0e5411d87a886f3206c0068a611c3e189419f87948217005c006838f06f61e6c40d81a50f66027c01a8033080a042c52186290f2a17ac66884e706f215fc6f6849f140a168c6b684fc86f7206c01a803108c21162085c00d034a1ecc202878f002e0a4c0858e1a821b11643cd410b801a06943d9881b005e00c40b58181030e1e5c3d484791575005e006878f034a1ecc40d807700ea01bc0178031148a0dec3bc83ed14860cfc00887950f52187431287b114c212b414987430f36105400b810d0bce1e9c0854017801a1ec40d287b3095a290c3fc8801004a029c2178749002d04360068a43034a1ecc0178031021a1e9e0b58a288e87003452180110e861ea21f6c81b006a003401883510c5218d470f87950f621e9c3d483ed0f5f299c3cd43ed8bd600340d287b3095a0fb23d3c00d103618d43d881a50f660d4469f8e1e86f701bc03b8075148a00340d287b310361fe440080250f4e290c31486350c7e1e543d8837b08d212043cd894d0f510dee04f81a500de0fdc01a802f06f51e9e037807700ea29140d2881b013e00d4017800d067e00443ca87a90c4a12041fb837a8e87206c01a803114cd1a6e21b88168a6714cc4d7456f8a6615ba13ac53304e9026680280988d1f321404c46739c8e02622dfc533181116f657980988b7732fc04c45b9925a02622c2cacd013115d660180988adb37fc04c41fd83fa02622a0c541013107ee0fd8098870f0e1c04c454f8b7a02622a6c5bb0131147e28f80988a7f14fc04c454b8a9a02622a3c54f013115162a580988a3b14cc3a144fd8a8a02621f3c5b901310f7628e8098871b14cc1c6438b8a660e2a1dec54701310ace1f183e7087508ee0068a4309b20a4c021823a834718a43ca409f877a206c03b800d09fa205c0d187e7034a1ecc1ee8a43067e1e5426c87df05f602742a68557013216fc3fe861d103e079c04f87a683cf206c03a806f005e00c423c8ab51fd5027e1b584050ff20094256857f013e318447c85dd0bb617bc2f685ab0a6a1fca04ec81b05f60034521833f0f2a205c03b806f006600bc3fc8801004a284410e821b0c3a1e9c15981bd03ce207c3f7809d002d1366006833f00ae1e52264c81b00de00d4017800d151211d426c43dd801a06943d981a30fce13f440d806f006a00bc3fc8801004a0f7440584c90ffa155c544847509021e9c3d48439104625342ba44c9834a0f7440581a30fce206c00687b309fa0ef43148817103601dc01a8033104617046688dff10250f7640d862907b9111e40d806f006a00bc2ab846915110f760d283bb00ea00d40188bd0834b206c0d286410fed0696006881b067e189c3ca41a389fa206c00681a314860cfc3ca81a50c4e206c0068a4307ba1f7c24083bd00ee01bc01a802f00622a242a585bf08b20eec26443dd903601dc03a806f006a00bc0088a4506ee11d41d183dd0875069640d800d0346290c19f879509fa205c149803500621ff40d28043088e01bc03b80750022291440d800d08e211843d9823b1015111e22c880b0476189c407423b81c20cfc0068795080a061c07f869b0d321cac3b9823a834b00340d18a43067e1e5427e881b00ea01bc01780310fbe111c2b6862705e6044c3398cb7034915b627e88170fde0adc2b68f33103d15b600681a314860cfc3ca861d1035111e40b84470ff91326006807509fe290c19f861b0f29111e006881b08fe1ecc236847910161e9c77387eb0992206c179800d1486111c18b8e7b05b21e5c0de856c888f0034521833f0f2a206c51f84470c3a207a264c36b0991111e20a84ad0be224820d1c1a3087318a440d41a389fa205c1dd881b088e10e4409854b0ffa190400681a30f52208c40d80750ff2200401287b30a02) (ReplayFast.packedGroup 6 0x39ac4ab837f00d6023c3b7877b0ee21d443c486f515022e542e3820703cd01ae2b985a51b1100fe202803f0ae632342d28924807f0a0c14b81871212208401f886909aa01ac0538c1b12ae0dfc047876f0ee226cc5408fec811f10146e48b25187e0f441eb8c6080d70a0c14b818705a21bcc3788b050eee267c07d8dc9164a056c243836719e500fe1418297030e02d416886f3160a1ddc1168b2512f212946794025804a12dc096833f0d46202442389730bf6191c21588a70b8600340c3803f0ca60cd4795403f8d4604b419f884713c20034410893b076a21a41e08f84804b01ac25b812d067e1a8c404884712e617ec323842b0b862424410893b001a074c0e481dd04ca00fc3bd87710dea26e401284b1085d00fe0c38909104224ec200803f0536263437386e50f7e1954398820701b202ac08f841f0cf61bca01fc18708020e3c1c58909104224ec01f808f1d46137c2518d57132a255c103841d06fe263c22543b5896a02d477886970ee209941168ea3131901ae25b812d067e1a8c404884712e617ec323842b0b860034484882109f20ed45b881d30f9a1f1c3e586f50e521ddc13282070d821b9c3b3829b00d6023c662837889f315e44f044c9896a02d45ec44b7825a0cfc3518847001a061c669870f0e2a263c4dc877708022dc4217c6a3025a0cfc42382071212208449d800d0d821fc2200c40109621452215c847001a061c484882112761ad41c7838b12122084423893b001a10ac735895688570a2c13d818706fe38b421581730cb6037c27484510ea61d444dc876f17923f22215c2850516264c3e389d0878316347b941b7950a25d2096c12d11e240440a9415d83b238d2096c8f5207617ec4788153025a2f84007888f1e4a13e4438412d836e14c447888f50d460b1c006885102ba04b439d41b78a62404c44788b310a20576351882f016a23c46bc8152825b06dc83340d18262034201ac5f10781003601a887f096e10bc49388ff101a10ac4ad84c911a60574475895d001a22e409686a482bb1324469815d096d1326217869b11720ae42f8842b12b600d4696442b92ba170c21544958bd63c3a21cca8f1ce100d64ae8439006a18447ae443992c210e425b803511d60576189815c806b12543a1895d10be00d434d88b9099220f4217873f12b6249c47f880d0b7211e42bf89e103ba07243d787c10f9a26cc38b86f512f6405c56147af885e15fc49388ff101a38244c188370c02181c4ca85dd093e02bc16586f1133e35d473840358d3622e421789410f5e1ecc42f80350f9a1bd458d47b38e8612523d7c42f1fce1cfe39f895d099220f41a886250d451e9e2aa8d8a8f370b2c1648765815e18123a1cf9d096f12dc39fc8b90d3700344ae440d87920dd439f840c8bcb0afc7d7404b8342012a25bc89d05fe10ba219c5450bd10b7617a8b9080d30eec2628068801b003441e82f305ba0b64006883d05ba15244a08c4d05e610bc0de87b320020b6c614885f014e227425c858d0866244c04c842b1c6a12da219c36b0a561e1452089c10f8e2ec4219454985e62cc216ec7b30a3e10ac006883d05e6152443f8e5b05ba03344a0842f0192217c25c8941001a20f42178a790afe244c2decd3d169d1526006883d05e610ac2de8941019a152416e45bd885610bc2bf85bd0f8e2904695889d062e179406345bd885e16f430345e5913a0c8c19a88ea8b7b3a0c7804549885e06f471a8e5b096f10bc6fc87870d9a21fc7668f5c8857379c78c84b6801b31fc0068961067e23ac17685490b7a3034215889c8b7b0cfc475887f189a0c442b5c345018d15260068961072b0cfc6f3400d8c220e5463f862911d61a8443f8d47113a0034475453385e219ca215c3230855136615686c489930cfc3508960885f10bc4ae44bf839e30ba25bc33f12c1111e1c380ea88730d1446944378f1637120a2c165028910be593833f18250fb6466878a872b3c644b0412d867a0cec09687cd1c12260c41b89ed20621cca096c6f51eb222a47d6409f88c2082c339809f025a082e10182f705f623bc420833f00ae25ba096c46105420a8c7ba80eb1aae03a4096896f067e38bc81e412d88c20a847ba80eb054603a445e8d570c2238c4729812d1836232c0658a6103b20cd41058395114104b615b849f1b7e2284512812d066a29841cacaa511ad027e1c58d5708c211640b484df05e2027c477833f12de394c78c85230a66033446b8a0107f217c424f87bb02d6283a04fc2e91aae1904151862902d2140404f8497019a28021bdc37f173e3a5c5a7407385ee108c06b8073054611e41bd895086f300fc5b54073928a0bdc06b82a30ce625441a88e331c6238bc6f3807306f2218a151c4610a920a82039c445071a0a8c039837a8547139c2f5891706fe0e543e78ee30c2e16bc15143958f822e021bcc37906f70384420437988f23912167ce730e0d0a8e25a84e719ee2e04716815502fe1f2c67887771f850a7e0f882b705ce056c57d8f4704ca022c7a94271816a27fc5c0423b89ce1d9210ecad7001d079e715852682c301bc0b0835c801b003425b41b1801a06c20d2c00d17bd068e00685bc821b00347c7410b801a3e0203dc00d00f5027e0068d4a813b0034151407d801a262a03bc00d053d01d6006827080df003403e40358972181a019c57f1289)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b42f3800c827f133c2908c7881370ed42cc859318f101d609d83c114860794064882f065601d41dd816b1dfe231405388ef013617d447985f1095a1e0472c88f10bfe105447087cb18d223a203ac13f14863bfc46281e50656064c0cf806f0462095403a8ac90a2e186a09dc0f504ba0f044388a431dfe23140d388df019220bc3fa80a702760fc447985f1095a23c40a983c38f0210642ff8beb0f8e1a5c5208343068230f433e8f130ca104ee5218eff07de04ec1ddc5c3025d04ee47484f309820f0c1dd8a4303ca0cac28f856f093a167409d425d94863bfc46283f311e617c420a8871019220bc15f80e10bc2147a04dc13f04be026c12e43f394860fc677f83ef8bf62fea1e0ca4303ca0cac2b883c11fee15fc09743b59486079419582b58a3e15bc2908b2d0789026e15a809b07690f5e0648133025a0cac5218f1f11e104ce064813302590f060a081bb04b90ed6118806e8267032400887a900223bfc5fc412d9052004444740f5926603d448f83b5126e0fd4099890b025a0f5c256848719c621dc3b787750f9e1cac652893b0c5218944718f77125d04b609680f5123e0ed449b84d7089620d2099c133116203d448f83b5126e0f0426b8ddf10690f062a883c10a8904b609988b101ea247c17682f30c8103d61f983f107ae172c4858643124624cc1da8653106a191c2988451126e107c1f7839d008603d443b8cb1025a171a329c5cb126604cc458864b819a191623c8a248c8724cc23085cb121604cc45883d707e20fbc32180cd1402110424f83651ace338a321c933026622c441a86430a4621da321c5cb1216010c2e5890b12660ed449b83f107de107c1ce45cb926604cc45885cb106a0bcc32180988b97172c49186450c8f0f5c499813311620fcc1f882ed11c6061c0708755196119164998475086624cc321c1d107830f0449745cb81de24cc23a81331162261443b864312660ed449b83f307ea0fc458383c10f1a24bc3ea86250b95190e4998475088d0f5e49985d3096e0f5a24bc2ef1ba910be24b843a87830ed449b83f507e20fbc21743b592660ed419f83c08c83238c00888348c7b0f744f3463b99be24a2079c17b01e502b613280ac8b4315fc2d04487890e152a025c2f5009518de23a89848c6713144fc40218c720082281c5030c8d18be281864489b7140c26d44838a06120a28dc5030c950fde28183f68a03140c28044ff8a0613fa006c51b0019064e0c9800c89e713cc00644c18982003228cc5190019117622e800c88cf119c006447d88fa003228bc517001913de27b800c89eb13d400644cf899e0032315c62b00191336266800c8337066c006419f833e0032313c6430019188631e800c88e711cc00644cb8996003223fc47f00191846310800c8ba7190400644f98c5e0032232c465001911c6238800c896f189c006447b8c760032237c46f0019008630f86370041107e20f800d07e60fd439287290f9e1dcc74d84f91961079e23d800c8267079c099892f0c4a24ec19f863f11c504ce0998a8510ed04ce09981e686cf187431a8633004104ce10185fb06ce0bec17b883511c60cfc099893a86cf0d9c25b85c71069172e74d893a8b8f17ec2e384d7123d171e2a583f307e20a84491842b0a63107c006875113e21dbc3ea8cb1194a13e60c3893b0c52238a26bc41f001a17ec00884ad11c6338c314876f12761f3c65244b786ce152c225c4b70bd10d9e1b383f507e20fbc22589330c7a18fc3128020896f0fcc1f883ef08f211b423f891f1246003425684151bd1121e1fa83f107de154c225c92f085f15fc6c4442b81c2114220fc9330c4e19041ebc93b067e238a1e0c63511c50ef63198b44876b187449d43679266079e49b81e7050718cc006412d825a1dba116c38b1cd5079e49989370a0618d430e8020825b26cc1f883f50a6d047e65888c9096238e206cce491289023e2a583bd1d8a2222035c5150a1e024c61f4025840e1b02010c12d0042009201fcc6b09ae3cea012c33f1e5d0086096833f12e6009448e86a3101200844b7863112ea074401f85790b161634096833f001a1a8c423818710420b1c49d82fd040601ac3878cd3067a099419a898d0d7602141e08869016a29b455f8998807f04b419f89730d4600844b7863112ea00344238187144e00fc6698a1515f21c3c25885ed00d7263c4dc842e807f04b419f8909104224ec006803f13261f1c4e8860713220a2c25a8e0a807f04b419f8ba3114e04b4351833f108e266405a8869025a0cfc4c44021825a0cfc4b986a3101200940068847030e2424410893b0b86191c2fd803f1ca20a5c149828300d60084103899b0c0a3b2a010c2b70de2267c2938529067a00840e4867d13c619445a980ab16dd01ae1418297030e15c42c085730b9631ac43480b513320cf43798cf30cce1ddc24584a5026900fe2fd8187084620841aa870f0e26263c540872b140e081c726803f0ae231ac1d78868807f17542938529080600840e4864c804b003409686a3067e211c4b9802512ea18c44b78a5b067e25cc4ba863112de003420288471012061c21189091276393401f8a2906aa127c38987150e561ddc2ea85d31b9215c41eb85a5090e239432c86bb0ec231b405a84bc807f0cfc4b9880905060a5c0068405071e0e2c42381871212208449d803f0392) (ReplayFast.packedGroup 6 0x228c17d880b11261204339480b914616e444c88010ffa229472c87f31141200645187f1896e174c3f847fd91461fe630e86ed114d1fde19f86a1114d1fce312863f0fe32e7445347ef910a0ba47cf47eb8af21f9e2c586808fbf1bc44cf85268fb33ecc0608aae890b121435d47d19a1a2d7a3dec57f0be23e323ddc1bd1a8509de13b810c88fb28b44e389188227013c23e81128f73251442d89490afe1ece25a86068ed709043b544cb8996183a3d7c0af0c0a23223aec47d17a9172e19f88508a1f172c698418b8122062c2874483890610fa0acc75d062205623aecd4111890e460488415085a0e443ae40918122143a3c6c1eb05ca367c27e4789808e08423c0c31b064e23123bac5eb0bee183223bc04f08ee045237bcf31001d183644388f31bf61c1c46d409181221432224c97508922c9a2e2c9e10af2263c54089b9059214b46dc80f484e72ff42c182730f4511262248889020e15761b388c2889318c44b78c330aba1714461860d114e112440482f31b991126461860d114e1bdc14984050a92211c02186130baa1dd4397877b182e0e7c592851306ca149424f8763164611244ab477580860a4c67f46138526358a306cee717fa073c4a587ad0a921b346b288468b8b1574461863112de30cc1c7832d0c1a229c773894b0b8a211c09ec2f3027915763ba8c330c6225bc2ae873d108d15760e9829310b23bec309855d09be21a446e88a70c6600fa3bacc330e7a20223b0c087198e149c67c836f0c811d1e0ea8c388def1d1c423880902f21bdc434474785e63b0237bcbb7001d17160838889050a010c0c385c510d2033c60d89570c8703845bc45c5830e041c44482850086225c5bc87110d3235f40538c1b15fd0a5601e829485c718c44b9427395022a32083c107108e1bdc4a582e304e623d417485c51d6a21a419188a712e63d746f58e0d0b0e3a4c48e4273820e211c3a382e30dee252c484882112e60bc4291895701c20cd446e903904e621a4453876106760cf41aa8279089e0a2c4b7825d033e154c31084b50eea1f1c3b9860712ee190a3bac6990df603ec07f80b3006e35145c44761820e211c37b894b0a46255c07082f11c1a1d1c171870f0e2226e434c80fb014e289423884b515791d1e37b894b0ec221a42e2874711e91d86083884702f205ec3b047478e8e2d92171c97505c60bc44b942e38eea23d41718b648eeb0ba41938eb48e8f39dc4ef46f78dee0dac48e8973020e211c00888f505d218d475b8f5d14ea25d443484a712ad1bde083884700221bdc4ba8c3312e51bde3a387490f8e1bdc4348775020e211c00888f5147623744b98deb04e629a44534775820e211c3b3c0110ec323d42e989728e8f041c42380110dee21a405b8435097212bc51e89748def041c423801111ea171619282e91d6916f61ff85c51ba1041e4b9874712960bbc53c891d1b2639dc2de88a717260cb4434897509722bd44b78aa70aa6041c2f445bd8b7a23d453c82ef027916f673b8d930e8e29e448e894b0dee0c9c191886912ea229c25c858d0b791d1e73b84968e870cf4580833b027d104e5d384128e7f1cac4cf852b081a175239dc6431d391ce638381bd1c691cde80e87c68e6725f450f85a501f11cc62f889c48ddf3824730822a8dcb2f8c4cd46a58ba62ebc51842bd896a1bba050c605057a279405082ca8d47126c280411b823602a409a455d8396131e144840518761b1c3d28bf6827b24742ae86210c621a944ba88dd0b1a39ec43484c7096a252c303847902221f1c09e88888abb24741a886a30a06157443484c71296152406684791b351a8e48e896f164e11fc3518fe312951a8e26386a310d206f43588d330be223722aec96f0a062c5c2ae894b1dce2222352c63112ea16342f886010f8e2904352894b1426154c35acd2b11111a962c6836b0d4606f451a46a3898e3cfc43444c7898e25bc146858318a62c9c25c85bc898f188431884c712e91a6e1ba871d0295113e19f8293051a015c453403b86fe101439687371be6113c228803b083a13a4346c655027d03d607a87f08d0303d449a429f81ea0a7a33ec0f514f50b5607a82d4896703d4259467b81ea29ba19bc0f5066d19a607a894c8cbf03d4526401581ea005232dc0f511a1196607a8c9c81f303d407c445581ea1152329c0f50e8d191e07a89ec8c8703d4822464181ea265204ac0f5012917d607a898c8bcf03d473145e181ea31ea2e5c0f51b65171e07a87d8831703d40c5418d81ea06322ccc0f51d9d164e07a8b4c853303d414c453181ea3a7a290c0f51c55145e07a88d889e703d462744d781ea36ba267c0f51d59130607a8d0e893b03d471d448781ea26a2225c0f51c41107e07a8dc287eb03d46db43f381ea27421f8c0f50d190fbe07a8d6a87bf03d468943d781ea33221e1c0f514390b1607a82c4878303d464f43b781ea0eda1ddc0f50cb10ed607a8730856b03d439c425d81ea197a118c0f50d01067e07a867c832703d4334414b81ea1cca09fc0f50cb504ee07a87bc826703d45a9409b81ea278a03ac0f5135501b631a89d2801b0324096832b0266290c0f283d705b203d44388a431dfe23140d388df019220bc3fa80a7078204ec1f888f30be2026c477800d095a0f0a006c32b1486079403a813b11e204fc15a8eff0a420f141f583df0296)) (q (ReplayFast.packedGroup 6 0x41ac62e833d0676156c716822a84530d8467d421181d622ac19f88c30c4a22f411488af01d622ac19f88c30cbe170c78182108bef12d42fb421181d622ac457833f1186197c436857f042210ba32fc5570d42400c2f4421181d622ac19f88c30b56197c2f48ef3042221b402b9002842322ac45687ed04060bf4077857f164207540f884c1067a1bbc20587cd027e1b34108465f8b5616942bf80eb11560cfc46188af115a1fb42ab886d03e22c840ea84b709820cf4377840b04561f3409f85ef0d9a19c457c878884232d8410845f783022852217ca2112f903ae31f8351146622f421782f710da03ac6a380690afe07c432f88b50bee2a0429383650ec21aec31485d31186372c25a8eda8ec326e42f889d9087517de3c58ae70bed197e45e842f05ee21b407581f10cbe372c2fb465f895a174a075c0eb0bef18a44614451895a265c54089b91dd639843b040eb86a228cc21782f9105622bc07588bd05ee21b445687ed0afe174c2f580e109ce0d2c1a68c41189611443a9875713e226e439587d50bfe3984258863a81d70be445b906b01d510be4578433117a18a446185a906a228cc2f585d3115e10bc45e88b71e8a21b40f8857f15ce372c3c5849f095a2a0445a852706ca1d8a217cd310fae1ae42f4855715ce21b21a3c20305ee17dc2bf85f106a21e642e982b91322201c3e087c70f9207240ee89b30f9e328c4f28a410e56409c293836508360d1c4a58e0d071624742028d2f0b4a197c4ab82a31aae11840b4842f0a010d1e70183468f330d1446145f7868a17c434488c28a1b3474434434986922192246c62910d1106e1b5836f0b310d26314834510d10d1e81383490bee16a41a38dc509c634c409683810e42196206fc37f1a76114420d80df0785122624684890a19138e2718da4831305dc0c4819e8943128421644198832105c320464984de192222dd0270a7614dc1368a930b66116c3cc84e507691fa6719833f1ca61894224474192e2221c29988c08ddb0a3c57846a38b520e0439187210d462b442e78093069a0972351c5770b12354c6d2814a89070e3c241463d83d62db22f1cbff1875113e0fe82dc877f14142e6439d896a2ce20b3c49b02ce13fa0b8c17f02e20a621b8c18906e1025637a8717202e0cec19e80948587059c3514045880a1734133839d0e820824022866d032603947dc42a78392190200ec5ed0bde052a009c013003a083a138c2c31e8504b62e7812d0b9908165408fcc825b024c14c40699146081407788010ffa22941df88a104e20b1c3768629111e04b43fb844f113221ac153884b019e15fc2f18ca111261aec23a89df20aa01a40de8b210c790a9e10288a30dda18a444787f710d60efc45088010ffa229425a89f5054e1c3a3ddc7070d751bb613888a30ffa20041df850305da229c45286ed10961eec256889920720d1444647bb8ffa22941df88a104e2228c400850305da1bb4672857f1096229c2f5820511221fa42ff87c10f8e1f2c3e7874914821ddc59782d905b622640de80a7084e10c40b68c8d19f91bb63768205100205ec3fe88a5096a09c445183bf0a060bb445388a10f821f2c4d98777164a27dc449889b14ea15d4573886a8ddb20043fe88a5096a0efc45385eb177e2282138c7fd114a200410288a311161eec31486ed114e09c442547bb840a1ff445283bf1142200444887e9111e140c0c3844f00ae334c387898f1372070470480f509623fe2376c8a30dda0bdc1df88a111161ff43f888a48ddb0814445880101de228c376886b0f76202c44c880f045a2032407c3bf11421eec449880b11321ff4452857f114620042028629114e17ac339854b08c22a5444d84e7068a281435d85a3062a13f41ee8eee901720043fe88a50f76224c1df8e5911411eee3fe88a51146081440087e9101622643dd8a751135202e70688a28ddb0efc37688a08ff311d421947f3987a34e40b647f1950a21aa3ddc0151c0917262f585c9190d1bb644587fd150a2292309c57f131e2a044dc8b85198e1f0c6468e610a41178e10287f710d60a4c40081870ffa22942bf859b8c261372123c0151261081645187f10dda228c2cd888f0c52229c2f5882905f2091c44c84ad077e22842f1886b0afe39642ff88930f821f1c3e484811366290439584330b522f146fc82050b9d166e41485e310d61bb41df88a10526091c44c84ad114615fc19a86bb150a285444581811cf6212a123c82911461bb41df88a1048e11e42cd46ed914622943768e4c877f1fcc45142478196212c066888b014e228c2f1886b048e223c31485d3114e12d45c087cd0dea3d3c2bf83be848f228c19f88a7096e12d41238b348bc7228c3dd85530aae228444987f9114e18a425b8e4d0bc610142bf8e591132202c72c859b1131202e44780cb03be212a3fcc80b11461eec2ab85531eea0cfc44785d3114216a444984051fba11b431a88a50afe17ac5ed8a048f77228c3fc88a305f6200440588a5101e223c31488a70bd61eec44c847905422a5431f889b101a2284273804f0afe16a450283ff07511eee31488a705f61eec31f88a08f7712b42f58e590afe372c44985ff03d6013c3e387bb0435203e45288a305f6200419f88a70c4a284445088991cb215fc25688930c0e1f1c3e48a410e56310c294480d8c7e18a47ee88a69017) (ReplayFast.packedGroup 6 0x2dc105801111de174c719849112a229d458a8916883323bc4b58e331f4637aa1fece33170237aa1f6c7490f8e1d140e481dd0be20ae453289e50af2162c20c423387da2f120cac2f500f2065408541a1846601a2033c3fd10060684033425584aa01a2397c0cd1556003a377c6ef10890a7e19a8ac8802707c44be81d30f261bd438086cd16a2004c14f46ef8c6a210a321c61d0c6a190a196c32d00d11b5e1448d948d2b160c600467d981a068a32fc61108f6190e423833f105d145e25a818103be14542c585790ef61dc437a89b91de2145c3b280f48c1b10142bf81de8b931f74418857f0c0e28543e68293104e0254801459b97ba0b62133c5d504ce173222fc45f088d164e0ac82da834b0694034456b92de0cfc0a942bd856e0af22adc5871a21150e0c38642805f00bc034450f979219f42f7873b07e9131e2f88ca3066d124e41d8011127d10be0f88747052a15fc6638133050216ac2e743a98b5210ba170c1cf098d06d6222838d06a218fc2e986291c6625d466881b485630d2c1a680e109ce16a45f9849313e21a543b787d5195a0ac428741b59236155c1708949036a12047bc41b5908a06d42b542e1923611141bb82e110890dde23a855716b2013c1bb83a907ee068475f41b589ce241c40e8b8d0a8606d478288668a8702f4273841501c22fcc15b8015163a0d3462c875713e232ac2c98c89030a1cac3ea863a85c3246c2ab8203120e20743fc82a112aa174c1a280e109ce0d341a58d85092607cc17086950dd61dbc158854301d6087c225454386a21832289c90f095a246a283c57f0b911406280863f108114061c1883b05ee29d472c883289d311842a144139eea0a821f0c057104d08b61798dd4805f00bc10e8a5e805f08b447980a3105e0874063802f10e20bc41f08851019e3f1a1f0ce0d11c20f2c0a9421d862e0872017c22d11e6054c2bf85f1093e17fc3e6866b0f8226cc2e18503014620bc4c088510796238401784751caa20bc0538d69001e23a428f841306fa2c1a017c0a3105e23cc0a9857f0be2127c2ff87c90e561f34357866b0f8226cc46f87f510a2136c0bd83cb078e0f844708475005e029c6b48135023223a408e8733088d10e6051882e845b0c8c1768c29001d055627481550a2508ae2748fda824b03ac45f40919dc602440cf40eb81d61d8c45e40eb8206230c19f88ab0ba610e4115882b01d6049423c822c8873040c461833f146508ae08188c3067e28cc075822b045b396445a422b845a22dc0708103118603ac19f88ad0fda28cc2f5822b0e4a1cbc39487cf069a19ac3b989bd045a140445b422d88c20492115c103118617ac07580ef067e22ac45687ed0872305c43682f7045a19cc23088b709ce23f41a6822b0ea227c40c2876f0faa14065728d310962128c703422d8b8603ac1c78103118608b475c44398b8603bc075838f0206230c1be8fab1cd63ae21bcc4ad0bfd06d608188c3067e22ac2e9810311860cfc45588ad0fda19a431a88c081d7040c461833f146603ac4578469116e11d445a83791056079c08188c3115a1fb43344103836a20ac08181b510560de430e88c10c4a22f472c84b686f322bc24080ea820722d423c8102836b18a40da4313855a1e8a115c7551b9100ee1bf872d06f227ac07081f303ea00ea06fc37f19b2098c61f80de838715fc26e41b59156004445a812508ea22bc0b284708357070c1074169862601a2092c12501d6197c3b188bd0afe040c41588ad0fda396445a8165115618a446185eb0456135c25884a302d221b417b867282d3127c0758405115a1fb4021816903562c6450241ab808610146e4877b0ee619ac39481b5161105a624f80eb09be139c45b85071aae115c21d837d01ae0d9461241658cbe1d8c45e857f0bf60d440c385030d4221b4781859a828f10541b584390859040e08181258ba612dc3b0410381d6197c3b181030c5222ac0b284df024a051c07588bd1cb222d420281690ee206ac42680cb0dad06ae25a8d9c82d3396445a857f150226e473883650c0e127c25a855b0879049607588bd080a15fc077812482cb040c31488ab01d61d8c45e84050cbe15fc0778165024b400c0924165820618a4075865f0ec622f472c88b5080a15fc2f481470ce63dd46ab88b706fe2f2c6c4414791561bbc45e410381d6197c3b188bd1cb222d4202857f0bf60e3c46185030bd608ac17c867310da014c08188b709ce37b424f84b5109a066472280cb02ca051c21e410385f217ac0758e59116a10142bf8457068a03a435d8103093e17fc3e487cb0e561ddc2e684dd16aa185413c80690a220c4c6f24103887e10ec081836514fa01a403e81aa80a7014c038cde10a01014e038819502d2014a3b1c63f0c4a1d86455833f11851bbe2bf84050249197e460861d14660cfc224455b81962132115c8bd01d60e3c7018eb904233c3c3d041258b8622b43f68f03098103ae07588ab067e084468b8ef311861874460822b116a12b4457865f0c4a3c0c45e88ad0fda15fc2608607142a04941ff833b0f821f1c3e5850906ca0e843a887490eee0e44835422b915e03ac455833f1186197c108843305fa345c30e88c11de6189478188bd10da15fc19a86bb0bee21342bf88ad0fda13041158365024a142c0d2835506c201a2115c3ff115a1fb41d08d6f06fa))) (q (q (ReplayFast.packedGroup 6 0xfd22e3c2851f6a0cec287c5c70a1d1c1631285c30c4218fc3188153067e2474444870501d604f4006470592ea36440e98e130de2264c4f086650f8e15e47d4833d0676390c679409f86d6027a358d02d0bd1141632a80f487ab02d47ea439b908a00444a44247908a20e425684150e9a10b210ec8330022243a0f2c4b514c506ee62387850e5a1df43a8836b06fe0e6c20a8f6508fe0e642828d7a81a71054123409f8182027a017c07b1105003610e802f03ca034c17982ed0376187431282c10d6220e421c8845001a12b41ea88248d630794017821d01a60bb40dd861d0c4a0b04382894905e221ec47382f31982216c3588ca10d751c1601780d305e60bb4382821c8e77215c5d640d381a61aec18b874a81a7034c39d833508711cee16786290d1e0d143ca42d395222382069c0ef043a00bc06983230e95087616982ed04391c3635d85c9862e1afa2b3cb2b16210b4e2b382d288370dcc20d45678e5e1afa1eac1810b910b4e01781e50872239c7fa832d06461c34479402f83ca1d142b38317065a0b3c19186bb11e6054c21c885102f612d40178a0d11c100be2b3832d03ca00bc7078567059e1d1439d88e108ea1d142b382cf0e76238452181a705a60cb447981e50646214425a843902f60c5c35d85e90aae0f54438473b8e8a159c167832310a210e40a9832d11e60f2c0f243d5814e17c43fa815308460e3c2bf869f1d0e1f343e381d50d5e290409c81350a4e0f543ed456783ca159c017861d0375159e35f81bb0c3a15243a281e5014e033c3aa8629001e054c21c88f310a23c7c0bd84b510e22d8c470873b1ad223a42b384468e771a5c4dc8b830e751d5606780a70e8a079423a875502a610e44798a4310a223842028f1f02f60e744388d3916111d5623a80cf0a92079417687550d1e402464a87a90ef20f2c70b41bb801e1d143ab832d186606ec1a28761860e1aea3abc0690e8a07943aa81530b86140a3aac2cf1e6d1d163978745001d1d2e347800e8e8b0cd439dc5170d751afe322800e8acf1184735838b0ace1afa399c68f0e5f0c5c7c247078526303a0f2c4b703c910be21782e6843b0b3c16d41e583ca087435d4705801a034a0f2c5d3053d01a60f2800e80cf019c03446b78e5e01a210ec21d00d11ac676980688483371c034403f807e01a206cc24101b11a3e61480688c8b2aa4034430d861a01a22cfd03500d1165e4728068853b0a74034459598d601a22b5ceff00d114f65e980688a2f2b5c034445b8482332a21ac7b700d10ff6401806880fb01f4034407780ee01a21f6cac700d1018e0318068846f08dc03443d38b2a01a21e6c2410b3d08d611a806886630cc403442a5854a01a20f4c24103d108f6120823c84b30964034425b84b601a2032c06500d1095e12b806884bf097c034433384820cca195c59700d10c7e18f8068862f0c5c03441e183c201a20f2c1e500d10aa6154806886530ca4034431d863a01a2191c32b00d10b3e1918068858325ac4a2896d04160b044b7856b12d640ec176870718be17ac25682ce858325ac31482c0859f01ec5318882858325b4477896b128a004442082f3041601ec1608d15059e01a4431849906ef16342fb42c180f6251410582c110c6060419a86bb062e01a424c83d2858325ac4a2801105822102167c96b05830bcc3588f84841725ac25b896b0ba615aa0cac03d199d05160f88f3505ce0b040a28e671a0619420a2c26f0e0a1c7c00882bf0a760e045f9861502be0d3a03dc04b12d501ce76c8ccc809701cc02588ef0ad61a84420820b0406240c40a8a77122e01ec4a284b70c9622f40a280a70196218c0c084b5056e145c77882cb080e1c3c4c983550f8e0fca0a2c04b11de082c2b586a1108229dc03d8645128901ee105804b0ad623bc350884114ee245c25b807b0ce611b44a8841500e612b4481881506d610b43a787490dea1f1c0438145117a266c69286071abe1f9a0a2c4ad085a1d243e386070fa2163435d868f00d101ee025856b096e082c47786a1108229dc48b8073095a240c40a838b00f611b41b5808d117a395c5d0858d0ee233a45ed8a02811b0dac2568d051cae34943f5899c80f7240c039804b0ad612dc4a8891706fe1054256836b085a1d143a587490ea226cc35b899f0f8e3d945708399169e021c1e6845a80e7012c477833f1ca5012e1a8807300f6012c4318419117a02340a2896c811b01cc03d884106a2012c4318419117a29e42fd807300f60d440258863083222f410582031bd61dd448b836b09720d4420c88bd011a10d40538edd14ad02363a58749133e1f1c6238a9f037a1eea03dc07b117a01cc077808d0a7a218a04fc4b9086a1d3c37a83ed159501ee2e98073017a0d4471984ad16e501ce1a8820b1ba6027c4a8807b0d760b3c45e82b71c6637ac2e980730476218c77281a480e737ac6e9809f12a2174c273820b06a201cc420804b0b72218c1c683fd06ee1f046288916828b3cc4530409f841629d404f404b80960c5435d807b868a37aa025c3510ba638cc314896f0bd6023445e804b10820adc0cc820b095a0d1435d90070706180c4a887cd08da1bd464b80a7032a01ec1ae404b908206641058dd3019611e423b804b021e027c4018144811b082c192808c8a7b25ac42080111c6623bc2e98deb0e661d2429e47339082) (ReplayFast.packedGroup 6 0x230c0db83018e7a25ca17ec2890b0e13720fec0251d8907360c08c6283970a240e58f98827b069406e4107820e22244b98025001a25bc0e6884705fa028c2c1813d180e026209ec973001a073442382fd027a028a0e6c1fd12e63d744b9802512de041c444800d039e07f4144882100220a0c4ba82ad0e1e1b143d18ced06aa27d46b281cd16aa193c20683cf146d07f60778973004a25bc006810711120c0447a8809069203740fe89750892247423a8ab086930c0447a8107111225cc012896f001a242441083378512225c389872b0e221b1c3878a810db61aa400881cf0b062ff466a858f0a561d6436b824b186e0dd413681ad0ac61c6c326869b0d9e064c05484a5023208ba180c97305c625cc17680dd064a288c3ca42fd8ba60b8c06e832520010b8e1a882e3186625d2171c00d004a25bc53487c71482003408386b483a305a40e883fc84e705a4184423583b60f441ba869b0e3a1d7c5e484bc82e705cc09f421189c232f206ec0dd10c90746086815b83420c1a06ec0dd10ce18d430e85cb10d10376012886303a203ac00680dd1092073c0ad8df90f0e1b3460688690c523b34428415b81ba2124012886303a203ac00685870512056c412809910aa0844428833f10d20ab425b87a309b908460e880eb001a03744248629205221a20adc0dd10920744075800d039e0094431858702b6214c3f0821110aa1fe4219857510b6079c42e801108a221442d087530ee218a44e0850c8423037442481d101d600340e7802510c60a2426c8c3a841338742568d3c82c31204219415b82c20be417980eb10a20cfc434861d02b508160e9818700220a4c58889ad0e1e010c4c7820482b70374424802502b6218a0b0c161104a0374424802510c618a425b861d10a20bf4433800d03fb15fc0e7856683a30adc06e8849004a3ccc431416190d20cfc42882ed01d6009443180dd10920cfc428863502b72a1443340dd81ba0bec17b882510a21a8419f88688207266c05880f38c0a04fa06ec0dd10a20cfc43486a1104a058423c80f30222040a079c15b004a218c06e8851067e0584706885510d21a84412861d10ce15fc23c827303fa07443de8527109e29043e387a50c0e137413c8a5301e6167a0fec1e10f2d07461b288670afe294c0b2c6070f9a1bd482b8e5482c30374428815b067e21a4350882510b6058453b885482c300944318e590c3a219a0adc0dd10a20cfc25b886881bb174c602848d01ba215401288631cb2216c2bf85eb02b620947e085b90b7e0844701415b86a20094431834901ba215472c885b02b6213c42987e101de0594152816902c213a442e41618bd615fc202844519a2139c1c484d7140a0d342d184cf0ada01fc0fe816082b7056480f40dd980a056c3fc885b14ea18a453b886901ba20920adc02510c630142bf8557071e3c2c31488690bd616a40ad8d3104f21f4c3eb8a810d7214a47258bc482cb27cc075415b8bd615fc643411f86ba0be431740f3846a1e5a063c3010e95022e1288956804b18942e1863f02a60cfc0458869004a154442380c711120bc407583af0de61ddc58280b50c42061c404825112ae118431880f312e9031e2a8863f0406009406382fc81ef056c0ab80f7158a082456040c78c4a170c31f8153067e022c43486210aa2211c276800d096a33ec38789b91579022e31085c30c7e054c312833f05c625d42a88847030e242441080250116047c44482f101d605943878355066a0994063828b034905964c7820703a1047e404833f12ae11844ba8847023e0594075800d019e285c2da416592ea24244108400823f0cfc4ba88470e1e1dc467d8ced067e2084484800d01d6074c14d818713c215e408f8e2313261f1c19b81648803263c5c281d08537061c6698a090e1e02ac0e8408b82a60cfc4238975030e038404580eb020e003444482850b1a342c2a18a150bde17b401e84b106760cf4679408b92ea211c0c3890910420b1c34382fd0156080c0e8870f0d2e0d5407f808b04cb0cf419d82b70bea257c1f941d1931e26e436081c082cb069406340258b86009435840dd90ba1f844298668804b1544312833f1012211c0e8891d0c4200940b280430e0a0cfc484882103821f3438b866b19a633b406e827f027d059601286210c4a0cfc2a8880903a2247442389090b8622242a9810705421fa4075895702ca1c3c4dc81c18a623b5400e41658dce061c48488210b86334c13282ff053603844de86970d3226e43b98b71023d0096312833f0aa220240e8891d108e18840c389090b8605940e088890aa6041c01282a10fd203ac37986f11326255c5828777133e1f1c66984011c862dc413282b50dd21d34356829a8e9b03844de41c182ca189419f85511012074448e88470c42242441080430e0a33ec00680eb03a6070470989e10de6264c6698ced0af22c143e3827f01ba390c1e147058c4a0cfc2a8880903a2112448e41658c4a0cfc2a8880903a22474423890910421c3c388898f0d8e0094444804317d200340e080ea804b189419f85511012074448e8847121220840838621004a05922a8c5c30aa20cfc358c63f02a515462e18e310c4a154417d855306a21ac22a8c6250b861c1431f855102a60cfc4448ddf01d600844ba8d9113261c443e38625067e2424410862116e20cf476a8e43149e)) (q (ReplayFast.packedGroup 6 0x1cc48d84051dce1d042d488f880e701cc006408f801a0e0c038807394f20264606888680e3111408a8c2a80a70e0c4a84029807e01cc038808f0052014c0754115923633444aa4053804a03bc19f84390a920c9c4b6800d05120bcc2c1864b07521fe2014c08f0052014c1c784791ef9014e01f903b01ba00a41c7808f08f201c401f833f00e61cf447985d3004a25b4483881d00a6255408a904116a1045637586f30de21f3c3bb872b0965014e01280730e7a25b401f8029071e023c23c807104060cfc47985d3080a0be402982a108ae355c07485590a7e150408a807d02d2059408f4115822a1a52014c08f00e600fc014833f05a61fe417c873d11e504566488ba4805301c4039803f01de0adc08a85a9139e00a40094115867e38ca047c073007e0cfc712407180e600fc19f8e2500e600fc19f808f00e20ef447940718c6a01cc44385b905f211e403985d3036a255453a82a3019603a4038408f88f20cfc07780eb145e10e42a480cd064e221c1fc8357022901ce01f802500e6120423c846d08fe243c4a28fbf19a2068a039c03f067e01cc1ca808f11ce00fc19f80a3115617ac2bf8dd70f821f1c3e489b30f9e29043958c73067e028c45587f510e216e42d48c8f140e192407ac15f0259023e2e980738bf600fc012850300e601dc35d80f5067e376c0478203100a0be401285eb0066375c3e087c70f9226cc3e78a410e5619cc2d48c8f140e041e4bd84eb025903d601f85fb004a140c039833f1bb601dc35d887b011e009401981d30f05023e17c873901d501de1a2803e80e717ec0128503007e17ac07a8107011e00bc0db80730d76298c5e0800d0f9a03ac78486f515963b243314073804a00fc0d480eb13e605a407a8f0900ee0b0c15e830d01ba0b3403941b78bf6009428180f505f200fc02983450d7601de03b80eb03530c442a44077804a00bc08382f903a60adc6df82bd02d203740cc8d4d0c66134c1ae8ccd046e01da047c5fb004a140c07a803f011e06a407582f90afe17ac08385ff0f961ddc3e686f50ff206dc0b581f7080a34bc30a8510836f17ec012850301ea00fc04781a901d60be42f581070afe17fc3e4872b0f9a1bd40db87f903ee070c13c835c83ef364443a41b78bf60094281803f011e06a407582ff02d240ea0d4c2f90ff23f8a0b2c10d034209da083c49f096a353406e40f5804a00fc03d808f0b71032e2098d56811f16a42f5857f011e149c3be8a410f9e1f1c3d28617077e17fa047c0cb0afe16a42f5836506be023c2ff8dcb0f821f243e5802b13661f3c39587770a0e00c429b861709c6173450f83810a121c8446440cb8afe17ac70187a3150226e473885ff06ca023a022c40506fe31841b2836d011e181c59f87c10f8e1f243a8872914821cac0228528811f127c25a843d0117032c06e403f92e6041c461829f12960c0401f847508f2118448e884712ae0e24045808f06ce25d2047c0e112e600944b781071186242441080f51332081c05c808e81eb038420286eb0de6264c4d88b050eee1f1c5b689bd1c12390c71f826b02aa0f0a047c973004a041c461808f12de0adc4848821059205945b686f91372382471f860501e905964b98025020e230c484882103d606a427e865107ba1af42e081d304c207da045c29f129625cc01f8479108e11844ab80e1060200944b78475123a101408388c3121220841bf803b13d6309c3c887cb0de607cc0fa8cd9011625d47168999040e02e432a844b0c8212740af84b10bb637a2045c973020e157201fc165108e0c040db8187053e252c4b9802512de041c46181fd04a2296c4b98975108e041c461803f0892247422f808a84a30a7c4a58165108e25cc012896f03fa25d408388c3056e3ca401f8165108e041c46181b7060226643758187056e0944343895705ca2f3a01fc1071186029c05a8da7007e03720fec301036e0d444b980250bf6140a0dbc29f12960c040b2884712e600944b78107118623d46198975036e222417b8e0d0bd219cc48e8b43080a3a3417f83471c1506de4b98c3303fa25d20b2c165111225cc01281b712dd05961808973053e252c012896f020e230c15b82fb0b72383448e84490bf615fc2818f29068e23747b980dd096a0592180c973004a25bc08388c3056e242441083011eba129406e84cd1326266416480af097a1c3c4dc8e09130620dc34044bd904224244b9802512de041c46184bd099f02543e644cd8e221f1c25ec33b067a191a252c10711860c0425288dd05fe0692252c973066a3d72180cb2712e50a7e4b98301164e25cc180829f1eb90a9e19480dc853f041c4618301094a25cc012896f12122084153870f053e0cec19e84bc854f25cc012896f020e230c15b89091042263c4dc8999059202c471e8f5f1c12030c153429f81ba1c3c14f833d09990a7e1a88973004a25bc1aa828d053e3e9a266c973004a25bc19d87a301ba0d44410865b1ff6175414f85871f4d12f658d89c30c8d07f608388c303fa25ca180c4a5108e25cc012896f020e230c18085fb097a24742bf82ff150a278444481bd1b560a9428144bd860225cc0128e5912dd0c064ba84a50602211a252c973002223d43b384a50c6a25d2252c10716b6230a246c56b01b9103619e813e8803133406e43cf8afe1db21a4c5df0bb62bac16541b7820e) (q (ReplayFast.packedGroup 6 0x14a455e8e43020e08d2019c947004a0a7c41c833f007e01c44a48033096e0a8419f803f128e00944a2800d01d601c44a48a8510f637c448784050c36137c166807112920b0c7c242cd8c0e397c59f42c3896a40ba150c947067e00fc25b829f107200944a28071001a03ac4a48a8510f60bec2d182a1057b29dc48742a1928e00944a28949006610142e68d2f0f4617c44dc86bb1f4a1ee2038c071128d0a7e19f803f100a03bc4a380250d420034075894507c22a1413bc205164d095e19f80e882e705cc16a42518be20ae465142379ac21802119c4f5007d019e10a851d00cd08b64e689930f8e1c4437582b916e22c0426341ff933204920fec2852056225a0fbc1f705d623c4397900d03ee0bac7c288f083ef29740fe81f711e107f63998a5c829f053c06e41f987ea09fc1e141f7859e1a3a094c0dd098a04a20f4c1a50d7506de26280dc836b0e6c479413b856e17ec40c890511e206bc4b58f07066a1aec09d81d913360a346df855b0dca1bc419e833b127a17bc2f683d10dbe0f0c0418252827723c40d7896b0bf63c1c15b8819120a06d43e68fd101ba133409d89930f3506d640c8905012a3e520d7c0250b86189c7f88da2835321c4008887a831705441aa85dd1ab105962c384ad1345058648185c712d90576470815d11e5057e142845b11dd057617e88ee82a329444ea4115910a0356012802e819f033c06e407d910a01ce03982f3021d01ce08a887b00ee003403e8025005e054443880d500e6221c25686070f8e29046118df880e701cc0a8c077144605440f4800c82a301dc79b411580ee152408789fd05b1043e176811480fb00940178587110e187431a81ff007d01de442807710e20cfc01f807d0c3a221a03ec10f110a0094017807d10f605440ae86bb0be23d34743415d910a01dc438833f00fa21ec0a8803f096e0034012802f060621bc1168a69037a1cda0a8c077022b21c419f83e1007d043e03b8871067e00fc44282f307c101de44283110d7618a403b410b8c5200fa083c9b913062f24540858d157a272425d81db0d36149a074c611007d01f6442807d01aa174c43840d5910a0cfc048c4b7007d01f6442800d004a00bc03e88870b0e12b430387c70f922904395809110e2004424c8827145e173c2d18df9037a035479f80dc81ab2214438833f007e003409883330c3606bc0074091812221d4442802500fa221c006802f0b0e12b430387c70e921f0417683250622037435d85f10082209c248887d08d215d43148f0f05c50106314804081232214012807d110e3964017407d80fa2212047c4ad0c0d01f6193807390e201c619f80538c3a00fa014c62b007d004e01f8025067e00a4009802f00f623bc02080eb1e1218d44b685eb1bce12b4531833f004a23bc20c80dd03320be4194805300fa0d72029c025067e23bc20c863512da379c25685eb102a00bc077815100a61204236891712a2312427387710fa60352029c025067e23bc20c80dd0c6a25b46f384ad00e203a40294071867e0094477819905f2043c0538e1f178215ac3e68e150d75010601f833f004a004c4778029084618d416040138052108c01f833f002601b431a80a301d5004e014803f067e01cc075808f002617ac2bf83790f821f1c3e489b30f9e290439580410b52281c70e9027020e323a020c03f011e004c2bf80290bd60de43e587770f8e29043a487c10f9e1d4472c84ad00e603ac020810b00e215142dd8ffd0ff624447898cc709ce30d401886510121042e19f80ef08fa3e6c01884e71f660356771818a80e3023c53580250a05010601f808f002600a403980eb004a0104281846d14d501062bf85eb06f21f1c5208e5918e616ea009c03f011e00a419f88f305f2004c06a8041110e3b9c0b0891a8083035419f88f305f20574038804081ab01cc07581d90b060cfc47985a90466303462b8f2303d6221c13c891b0aae0b72009c03f067e23cc17c8907103a023c014807301d6004c61585a902ca057c2ab891b022a10141b588f90ae215cc2c080d5006e0e7c3d887250e4e069c3e789971502138c5dd8c9b0c81035621182a50f6207841f6851d03f2095c086810b065203520b2c48108da04520afc33f14d623ca020c95508da19ca009c03f067e23cc17c801314e601020aec33f11e603e617c81608083221c483881d011e00fc014807301d6246c624878b15ce0102009c887007e241c40e808f005201cc07580130a8a246c020cc490e4e0dac202839f00820e643b880f90b5a169c0ae825d0d0a13cc572415d82be1a7207ccc490fa61e8c0e98f231b32138c2b98581069a03e2009c887103a009407785a90ab20e3c009408f807e0cfc04785d3007e00a40ae816500e603ac01f8dd70f9a1bd419f8d9110e206a40da81e1001d06d623f8dab04f23a0433941a9807e0cfc6eb87c7148200a472e88e082cb01cc075833f05f60be450c415d807e0594014807302ba03aa0cdc19b01b9059601f833f011f174c4794073867e03bc21c85d3001a160c03985eb06f21f043e387c913661f3c520872b011e02642d4852915a2323c8138f7f0c92138c2e7811f848613ac65a408f801a160c03985eb06f21f2439587c714821f040478e5908fa0bcc2f4811f162616ea08fc7fb11ee1f3c4d98dc50c921a8a039c08f001a160c163895508da) (ReplayFast.packedGroup 6 0x11947ae806d11e639c42f58f0f0ef903ce05d80011156005447081530a960d9c4798e5908ca17a205dc01511c2000445581530fea23a4069882f01e202ec47940e583760dfc1bd89b51f0e038c07281f5081203ca05dce590025005600088ab002a03c44798df1017503c600088ab084601b205dcb5b105d005600088ab03ce004c41785570fea02ec4748415002a1cd41b28f71071a0e9c01b89ee8177000445581e7056e004c2ab842302a601b47ae88f3088e15fc2f585a91e1e1df43d087c10a4e17342ff836507fe10941d086b306fa10da000cf71000202ec4c38870817710e40a4838f001a009446f87f50406057c05d88e903e20384078860b041903c60f886c30d9626c43a889b3160a051429c4001800202ee0a4846905c50006474841508720b9400681530fea0ac44798587095a023c00087c10f8e1f243e581590ea21d243bb85f116ae3bac21680bb058a089c10884e101e22b8a162c8e9082a161c04787c70e9212b47de4227858a089c2d2868a85630ac46194301981a21c2158c2e502a616a421c8149001a237c3fa82b111d211a44c28c0b10e10b960a481e705c700340a989851a8e21c20a4c14911c2054c7ae8e591c9d05264708439001a054c2c18b4f02921df452087510f4a39a470188e905061254479414982a6160c5a7877d148226cc3d28b331c0631da022c0ef008904c609884da81bb052406e42dd8646037216cc33101b9063e0c780dc8323064406e406380c603720a0c14101b9050e0a180dc833b067406e4197832e03720ccc19901b90b5626a80dc85a70c8406e42cd862a0372161c32f01b90af619280dc8193032406e406580ca0372150c4d301b9049e09380dc807f186c01f429f89ee00fa14dc4f9007d0a462a6803e84ff13ec01f42778a9e00fa12cc5b7007d095e1f3803e846b186401f422d8c5a00fa102c61f007d07e6311803e818f0034063400180220002003c4af000d07de1af869a83d3105c25041a5801a3e52009c4b70025043e178810e831b0c4479b4033806638920c5c00d03ed05ce31480128097009402541658066239a041c99b13261c4419d87c70de21b7c15b8057051a094c49e833d0106143c0c6400380660b1c0b2881d0005002e134800a82a321e40a6c33b0819000e00187e31749015e0fc805681ef096448c4057867e00fc02b820504ae05440f480dd016a0f5425a80f70e1e05345888cd319da1aec0b0823d04fe05cc0d2823512d5054612b8187040a0cfc01f8057050a33ec631815103161c3c05c80ab057616442be85871372058411e850483d308b40f44259804a245a116c257040a0cfc01f8057150a08f41164257840a0cfc01f84b7035e0cfc01f805704932a144b5424189760f6211ec819004a205203ccb71067a01e20d2c33f007e061c02b8c63004a264c38887c719a633b4721827f16e23b540d28cf101ba03de1ea870f19a61a5c0c3833f007e03dc02b423590320cfc01f8057058e2b6c0d782d1053613243798993052209fc2f685ef0cce1f1c5628ed502ae0f0a102c971067e00944b6881d007e09dc02b41d797ca00fa061c2050186130c19f803f00ae075c2ca85970c3e037430e86bb12d60a4c63e41d7840a0cfc01f8057065618740eb8610840b0cfc0b3c167007d030e0618bf903f3095c010833f007e187402b81d7903208144b541c59086009442041678c3a210a0b0c905004a240a061c31f0042030c1e283d309960cfc01f861d108620644b582051129030e268824080f33b5472181f8801302fc0578640800f02dc0bd8138800b13fc0b38079047a0c3a001c125118e0094019812500120adc19a833b067a000c4c78ba504b200bc43c813e80070094092833f007e000c0178ba513261f1c30e816080070a34019812500120d5419d82b7067a21e409f825913261f1c28786f10dbe1bcc4e086eb0f46365c12e819f0cea08d435d833f000600140eb8d050ca9001615b833b067a21e409f82590de21b7c37989c1051a365c1aa825d033e19d411a86d10abe00140618de2800b067c368855f0492107c1d8822e80070cec19e813f0d220adc1468d97007e1dc43a9878b0022000c00381c5049208840d68225061e2db4073900b088a27940b380050c362f9c1c84249849609242c4841e84b341b40588e85059108d615b84ab09e6142c2bb85d10ac6158400c86d90dba27944c98ffe80130cfc01f890507b61c3c19a82b7004a240c1468d9707660eb4004833b10f20d540c486750da208bc30e8907095a161c3038a87003100160048005091e17e411883bb09560dc2083c51d04b1036618e80dc80e30c6406e4033867e00fc1a88033128e00944a280d9053e22d47ad861d096e01c44878bfd080a08d43d18dfd039e26e42f8887b0f7219fc35d4071928e0cfc14f8f5b007e12dc01988fb071e01c4362810710f61a848018a771071041e0198947020e00944a281cf1d990a7e0198947004a3c9c4a24107928e0cfc01f861d0066251c0128945067e00fc4a4810703b22a1443d86a110720bec35282bd046b160c73f8bfc820f251c01289450066160c19f803f116a12dc083887b0d4214cc41c848118ca243c5fe860d0f4603744dc8e82820f251c19f803f096e22d40198025128a160c1a880d9039e0ab42b387a31072070c04c890e80e326e4540858d166e))))) (q (q (q (ReplayFast.packedGroup 6 0x24620acc057150a07120abc001084600440da8843038a00345428124829305240aac01301d225c2000c00111e103d60ad80f500dd03ce0a7815b01ea03ca0a4c149024a062c00988f1110a03bc0a9c285039e34ac3c387170cf60d520a4c1af012209244424145842608340f785e0828717c415c857f0f7a08dc214834882831c443e3889705160fca098c5f1046d049e0cb818f00de03640ad412388160614090c30509160482087c19d0322056c037410781920b6a032c2a100ca053a07ec4050bc503d606c8127061103ce031806e81b708c4770803d01b6195c0f681aa80eb0d041ef8e6500e903c6227810c81bf0c4474a40d1859a0d7205dc3c903ed029606782aa8147033c16d4089819e41c40074051992a0b7a026c0250b86071400888f0808b07640608aaf162900ee09283272041007e22e823308ad0076235838c800300047b8401583a626843e14001802a23cc01d88ab003e00040b281530afe01140288df1105e0bfc0448f5d003a1f343e387c90dea290439583af1bf2149c0de8365009a0f1c20185d504f210ec22081b70282050c63c853d0ad2097a026c153002a23cc2bf803b115600743e38a410a4e37e40e480450002014415b8df1105e1f3437a821f071e1fd4103864c803b022402280510aae000400f8f5d02a600544798df1105e0e3c2bf803b1156009446f87f51322398405d85db0bda01342d580a30ea226cc068801d0a7607cc0528df90a4e07740fb40a5856a0fec35382b70f0e267c37a83af043e190406d80a502ae048a068c153002a23cc0448e3f1eb9028e00a88f3017617b4000816502a60114028857f007622ac4c888c50112007c7ae8e61056e37c417f882f071e1bac3be87a101460ebc6fc8527080603640de83650baa09e421d8441028210d412a404d8bda0adc1c7857f009a1e845f780a2809b0e3c2bf8751136625ec29b837d003a0f1c20185cd0f462a042938365074e0e8402683f6803b17b42ed801d056a1c84384838104560d3a05dc153002a1a7c47940a38dd61df410f81f70a4d02260a9803b11560054479805105fe080c2bf87f50bd602242d487c10f9226cc3e7872b12f603d46474089802a2bbc479405190e2054c00a88f300762a14455404582a60054479803b11562864521803b11560e2c4708153002a23cc2bf801f000205943fa80510146180474387c70f9206f40ec8a410e56289429389db01a20d9413c8013148e011421d88e901121164098810505660fa40838214814701441c588e102a60054479857f003e00040b287f50bd63d7420284b50796181c59f882f0f8e09e45238045148223a46fc8459037a289408281b90429014601d88ab056e054c00a88f30afe007c000816500a208dc2f888c505fe1232028ca25014e0d2201dc03b10e2007c051898511c200040b2852311d214cc21c801511e6054c51280cf17160f2c7ae403b801a054c6a381a2803f00040b2846108f223a441780e10076054c000816508e211d44708405002a23cc23c882f08c223a41c487f500a215fc00f88710a96037c45582ff01e202ec37e86ff0e562c143bb85d5137a0a640ba8f668177152c2028b6d03d615b42d185cd0f421eb43d580bb0cd61ddc4de815507e103c62f889911a5e1f042d189b10c7a13f206fc00d021e034c3e087c90f9626c439587770b9a0e742d180cf09fa164c0f589dc81a70ee453480bc803f0054479800102ca11c423a8025003e0494006831302b902f60678592803f00040b28479105e11d4470804302a60054479857f08e2101446f87f503a6310430986970d8a1c9c07e80ff041e0e7c00f80ab02ea121a028c1530002059423a88e108f220bc028887100860a0405e87ad0d9a034c0928aed0019034e000816508f220bc23a8c7111c102f60a9800102ca11c423a88e1002a070c479405181a6014417888ab04d62db2028c0d30002059423c882f002a11d423880bd11c223cc0a9805103d62db409283410b363a4c0ac40d3817a054c000816508e211d447084050dfa1cac13340518002059423c847508e200ec05e854b02a6238420282670f462a040288528817b0054479857f02a500ee000816508e21184474815308ea23841bf801511e611e441788df0fea03844f5803b184e07d43c887cb0f561e1466c857f038639c4730836901be30fc1e1875102ea1dbc6e44015802a0d9c45540bb8f9e1d4407084e7017611342d18ce681771d444d880e109ce1e345b64015814630cc05d810f068a005205dc0bb050610e400682e102a502ee1418153001a160c21c80a3186600040b2802511c211d405d853310e2182c0af80bd088e23a205ec0e1068a0d341a58c41118a1e04625830711fa08843ad86e1049502ee61981530002059423a800d130a0c0200ac7810b35000605d801510e20004455815301e223cc2bf820881770054438815308460004455806d11e6074c71a8f5c802b054c00088ab084600542bf80f2802b0054470800111561fd405d8a47105e034c474815306d602f40a282b711be1f7c4d38cf5039205243be87850e5a27044988bbb0bb61974328872308ca3d7478783d7070a2b820a4c015169e23820a2c423000222ac00a88e1028a054a05dc423000222ac00a88e102a602ec0a2ce5901e701b447940bb81e602ec00a88e106d60004455842302a6) (ReplayFast.packedGroup 6 0x1e1c52086cd0f4a084c34a85cf006e0ffc2d183dd079a0fac1f1814f02120e8c28f8387000a00fa06ac00100a2000c06a8013024a03cc06081cc81ab000402880030026049403981cf050a160c6a187110f4a1b741aa86950dae094c0bb840304de17845ba88cd0d890146001800100a2059406a86b702ae2fe206ac00300a2059400080d50006004c09280f380e6074c0c08293166a28244d6870f0e221c4c38a80af017e009c4c78a810d8e350c39587770a5a272c6468fcd1c2216041af82bb0f7e19047d48f771b9209b4272813e81ab0b6416a860f0ae2014c16a801300e6210c56d82930116350c21f87a51492137448c4051803e004c000800300a201ce029820512d5014609281d30d92014c149812503a6241440c82b71b221bc44c9833b067a19944cf872b0e22084c6468b010e86067c12e867107821e7c20b84f11b322adc023403d824e03ca001c003007a21c402b807d10d900f6001801300e623cc40e8907007a014419b80c792da00944b8405180e6000c4798057118203bc06388f2807b01cc00188f3002603bc0da805101aa25c201ccb11135a1c3c01e80390db62a04129852b0b1e19dc02f40d5804a073c4b68583050a015c46080cf01aa14ac3c387171ead03560e7802512da160c07e891b08ea285a028c8f301de06d402b88c1019e0b7402840738006004c000807301aa0a141bb40d580ae049407780d481db103c01f40d582ae3e12039c00300e6000205dce610a2a021c05d852680e7004c114801102ca015c09280cf05ba1afa001c07300fa01cc43680010026221c3f28873110a009406a87c5000612d426786068007000c0398885104e11e40458887004a26fa074c9e103ba0724062c2b90be226443e087cd0dea0314165407380e62114001800101d2004c00f8971004a25b41798549039e0a1460f8071112e07f4388891b0d8e3b343fc40e9802623046c889930e221bc4395899f03a620744b8802512da0cf45808b350d92323419d825d183e1e7c27886d7027901e625a905b157901ce0398001002603a43ee8831003e071414281cf0b1a01e426085f70f9a100c37086cd067a051412940e980e600040018013003e1214142858d0bee073c0388549120a206403c87cd0dc2092c110809880f316345e48e611daa0d842f340738002004c0928a8502c208f403c4003800600040098073110a05940098971095a007c14281cf0b1a2af419a85f70f9a1b8412582210d760266038830680e705940128073001a0b047738103123606d46a380988007004c000812501d2004c0b28001024a009400180ed005d000e012801300020494001896d1206205403c40038026059400080030249040e149801f039e160c25682ad157a1c1c2fb8a9b0d8a1f340bb84030eb2084c370826b0bc2094a074c971110a241440c80799b22264c38887c7160201e2001ca5f004a03b414982b70006365c07440ed90e61f9444387c5011e0cec19e87cd0e2e1bd443c810281d3123454287b080270a6c00940918c0a14b203bc2ff02490166188830680870bfc4b840298dc625c200fc00d0316210a009c0e9002601dc00080430466007c4fd8029066a1aec01f830f04ea068a021c013008601dc00080ed0262049404889711086254c0af80e10b1a20644828335051a1aec82884cd02f21bec50a835506760cf425d84a90e1e1b6c4dc8b710c020f0c1db85dd00b21b5417386ab049d04c602b82b71e520712095c057022503b600080ed02271d1409240ed81220522009c077008611cc0098149024a292c066843f08820fe428c812a80ef03a4000816502aa059409d80ed0466010c009800112e205240928a4b02262464098815f097201da098c19b01921d72089c23308ce0e3c7b081a281db03b4009897081db057c000858d00860a3479381251496004c4a981310972051c48c80ed00ef2af43e4872b00ee3bf2076c29f01da05ac50a40ed81da044a098c4150026163406481590d760afc098415980e22f1a0aac01102b104ee000816500220244421818b12e204ec0924153933602c45b88f5f0d0103d606c80f4829304ec4b840778b4600fa02ac1eb04e1010e02180911109010e02a800100ee056c0ae81790292055421180c7008603a40a940c782ae031c1968c1e8087160c14281cf17da0d5401e804300721cfc389416f801a031c196897082b70154000807702b6057e0488da282b7055419a86bb02ae0ab438789f502b302444214157862e031a0aac15502ba015c092415582b204920a9c02912d901de0aa800100ee062c142818b0b1a073c59081a28293000402a8165002205240e2801102ba197c0ab84b9157a1da43e3414982920594000805501d200a41608013031625c42c68285039e12e43838e19055a05f40b787cd0f8e1b143d186e1148208342c784bf1651052604880e912e201de0488125150a368a02ac05510e20524413805710da01cc0d480cf00ee2d2a02ac0e900aa02444b84055829200040ac812502b6054c0b280cf0802163414281cf066a1aec038805502d60d5438786db1e8101562c68285039e053c16f80551532003c2f881b30ec1054e008815282bb197c422415b829203a40d7800102b6049402b81591089056e0ab81650802000406782dd001a10fc16f8443108625ac783846f037a0d94149852b1ae6)) (q (ReplayFast.packedGroup 6 0x6d2010c38f0302080c03d804b02c208f40e2804d12e216343d984b50bee0cd40a087cd0f921f2c13d828b0d7629043578777067a04fc0cf802104ae03b2010c71d004204dc09c8117016602a41878d450caa08840e381f30d05008602d805d048a0dd4297400f800a003c14680130b0600b400c8011000629e400ec5f712e1003e001804f00320bbc03d801d02ca292406681630362003a00ec013000a00b4001804b12e2163400887b30f8e1d243e686af096a01ec2aa804f003200e40d1807b0aaa013c1778021013a175c0b1801d145a0d9458f40218096008403d403985de06040538a5d0726078c08b821b03f6147419a830f0d7500b600c83350d760c6c013cf2d001d00761d5801d074900861778fa10f4d00660928011000a000c00980191e4e012c0b0823d004e25c200cc12503b206044cd89930e222c34092802100f5004600c8003000200b41618039002202240b2403985860b1c10190211e3e003a016c019040a00040028003040600bc1468583024a076400c8ba3066a1bc435d86df05a63d0200cc0050006004c000801900f6012c0b0823d12e2009c016804d02ca033c19a86bb00e23062016c013000a000c00c80010096058411e8971004e00b4025897102c208f480d8026806f080c51780c9178d009e0928ba3056e264c6df87110f8e12c42518b710bcd006601380010026170c00180190a36033c0168af68057152480d4019804e0b1c0008005051a160c009800302ca0044015884510861f740478e5920061f3410e8a750e2e1b84249833b10f20d5419a824703121aec1b786750132088400c402b804e0004015802d80e23e12015c0270006080c5178106804f00140018013024a076400080570b062e8c37586f11362267c3958183183a2ff4041891b12e237c4422400580020014013831f1f09009e0008005004e00ac0618112805705940088166804f00040028f850a2e1cf452e40098b4a1482002c0010256007c002897101d600044228003001200ac009818105f6383448d804b0b72241c40e833b012a1dec3c9802706fe37244bc8dbb19b20a5c61f402785f6255401380cb054609fc3d8810503720a72015c9710116009e23c82fb1fdd002600080050006004c0b2801f12e203ac42282fb0096241c40e80090056009c48d402b86d610146af899d03ba072430286570d2600ac016871702a100ae15b8b4f1f0e039447c877d0a6a26c4073400992e20bec0258907103a152c013891b06d600246af802d0e2e1bd443c802a805b0dac3a7878703d2024432c40279be225c2004c36b080a002413c8a2a80130dac483881d1aee1c5c0048150800b00040018013004e0012004c6f50e0226644cd81bd0c0a015410b4005805a05940e28009093e12d40028f84801300b402880470b1615e400f8125040608f40b081c500721f343e587170dea1abc3bb899b1332072401e8181112e00241328093006d00e603d80f70aaa013c2c585790ae2059402582b7047a05841548a9d1c86180c0e086bb076e1c843ce80530302006c0de81c90d02086400481eb1de21c3c37c878b07ea2db4071803880370b2456f86f303ee199c05f801b14d9014e00282a1036e3b4412c85d9082203d2028c0470b1615e400f8125047a058402884b5094617f40a5806b00a61f043e686f50142266a035c58b0af20adc4c785c5133240dc340405384061c3c1fa83f3066a01fc07a86ba80a3011c2c58579003e04940258203047a058402887cd0f961c5c37a86af0eee266c4cc81c9007a060444b800904ca101c01bc085006d01462c58579047a0584721805100a63bc42e281c90011014e721870f0ee20fd475183f280a32a747cb4047803e049411e816113c2011c30387cd0f961bd43bb8999007a06043d785f6808f12d401ec04b066a3e5a016c4ad003e049415b823d02c2071403d82a9011a03dc0278555005a15e42c5803d0f821f343e389b10dea1d244cd80b119ea06f40e485250cae086458f869303d6039a01ec4ad047a05840a98e4303821bac3798993076e1c844d987770e221e741fa803906a60cec03540398702068c29b82630b6500b625689e10c0e07740e487cd0f961bd43bb80b10c0a194419d818911922852015c99b0c0a0532013c0130002007c09280270afe12d430387c714823ff43e687c11362060c04a4027803e0494009857f004e108c01588310fba03a4416402b8026000c013801f024a15fc4f081c903ba108c01c86bb13221f044d98251018a00b401588190a7616e201cc08b0afe123452e84791ca9009e00f81250afe059404787cd0dea2c6c0b2801f024a04f40a186ba800b0364045803c800700144428053000500160018073000a000400981870526011c0e785830072225c5f6870f004e2a0460e8336807300042c18293039e03f40c380110071011e0008005000617ec02b812501de05ba01bc48b026d001600180730002014400280130b0606040e7828506aa07f44d6870f0e221c4c01386db0d8e1cac61b824b04a61d642e782690ac6016c0d680470cde19b43688193067208ba002c00300e6000c06a82c3000a0b54067860f00a6210c36980a4800b0004009800301aa0b0c02881651dce014c42189191a8e0cd435d80050c1e0f747c540058c1203242c182c3039e3d5429485c30ed6160c00981cf050a) (ReplayFast.packedGroup 6 0xc008800b003600740078905003e1aec2b78058803f0afc0108b82803305ec2bf85c3001a206448280b71cb2129c3f984511232254c34b877101f6275c4bc80d709be006435d8059007e09d42c2400f803a006c0058005001200340088013001e008c4a3400f800a002406785c9000a002400680cf00060b3c014835b00ca0d6432280130022002c00d801d003e170c2fd802b007e09dc0078291047e018c2ce825a8057033c032800d15b206dc24d80dc805301a416b40238046069435d40238afe12b404b877102da003440c89050be20de43e3874914823bac7898cc70caa0f7a00fc00d0046251c00f80cf0e19008e0f8857f095a025c37c878b0d8a1d1c14a81f11e6a00344828a5d034a069c35d83ef08a9007e0068947019e0afc2f8857f103224141a080210bfe398424f844306ca007a010c1f10f821f343e387c913621b34520872b085d007e15f81f10a4e1df43c389b113ca19ac366834305ce3cd43a380db01c2108200dc003000a0024167800d0fdd00662568beb0ee238042f88b8314762b4c74c87cd06e61abc08c800709de1c64030400b800a007c004c1250012002c00880130006001400c81d3161602d416889930f8e05ec25a8b5b056e260c30180871daa006a00cc4b5003215fc303870b0f99006605a817b096a058411e81ff0dd61bcc4c98b050cce1f1c4dd8135022e006413986ba803302d40bd8a6d096a04d415b85f102361cc408e82410af20ed41dd866f0bca108404f8b7f13d20204024400b8032001400182a700120044009802100161aec0158022801708b4017857f054e0d442f889910f821f343e487cb0e06094437a872b0eee008c0b58191033a01bc085881904c20ae40ff8343015602e416481c90016112a011c35d02160a944424021801200b401086bb000a12343c78005091a000c17b8a5c8017102c096800b02410086008857f13221f044d881830022004c2bf89910f9a1bd410382b90592072410f87c104a219443e587770f921cac38185f1000600141a88343015a04b40cf800b0245003e11a8277052201bc0948ed0801300240018043024a074c0088013003212d4007857f1bb9003e0018173001d006600880050006042c116896b006a3e5a007c023000500260148003024a010c0078003001200e40108005000600640e886ba8033000c0028013002212d42bf86070f961ddc3e4872b0bf60d4408588190032246401e840504ce17342d1817103ae144200cc947054a12d42bf86070f8e29040278a4900320d5c02282a51bf206f40334019809e20642f882a5096a15fc30387c714821f3435787c113660d4423b80a714ba07841f6801903d614ec29c897b06fa16f41a18b41053205fc82e40458a8e03c2007c003001e010e0858842801f03040088013096a17ec0028003001e1aec0b4810b045a221478383fd0c0e05ac08687cd03421abc18581170725003e0088013000a000c021800f1109010e116802f0afe023c3e38a410f8209444d980c10f6a07240ee81bd1cb20ae42f884b5054a042c48c8bc30216006440c8599177100a60028029000500ae153810e80530a9c004810b110a210c152819906b90026004882705ee210a00cc54714e10046001810b0021005e0ec8017056e00643ec846912a900660ec8045002e246a007c1730005002617a82f9110900160d18019001200140018013001e00a40e7810b120a210c4b88f0712d634ac57e82890f0e290437086cd0f8e1e941dc8e610dae1bb42ea86bb0b4a100c02c82b5044219e41268b4900bd00a601780290216210c01586bb06221fba015c17b0b06241440c897114d212d42f887cd0f923a1c357872b038e076c376807480530af408587ee8013000c00c810b00860492002c0030026001400c8009005224644b88d2b14821e9417e80228053042c0014009805201f40098003000a00a400c822d005e160c1758351008e1014085881912e239644a3802b019a034c1888e550f821f1c3e487cb0d76118c4d985e514821cac3bb8953167a149c2e68489083a07cc004404782162462014c003008e006409281730051011e0928003002600b45038a410f8e011c534801902e625c2023ca0714821e943e38583000a000c00981990032008417a810b123225c40e1899104f2034435d403d9232070c4b84039845a00ba01bc58d00f100b6007802e804708b44b54005800a000c00e8d47004305cc442401d800608b4085896a803307e400140058406003c01785830026000c002810b05ea03bc48288190032049401d897114d21f043e389b3148214a429381bd038e125c4a3841b0bca1eea00cc10b000a281c52087c714d200460fc8970801f08b4001400583f2080c17a8199045a00bc0858971000a049415e8036800b160c0ec8a0714820f3c3e380a7011e11dc4a340038002006400880050026000c016800f003a160c1468021004617dc1468845123608045fe40238046059423c811080470a342c18c530bee246a010c9191c5225c200ec1810096058407b89710b1a1ecc25a87cd0f8e1f2c3358a410eee00740e281df1d460cec29485270046071c1cb813301fd007602589710b1a1ecc3e38a4101ee0bbc00e8165019a3a3a00ec58d1bee1eca007c02d003200440098181000a000c00780210b060a3401c81650c6e007201cc4231e42))) (q (q (ReplayFast.packedGroup 5 0x25c4001833f0002007c19387ee801f000c19f8001001e174c008400f800a000c00785eb067e000400880230d120494067802880470014001867d00220014001800f067e00042c18077057a0bb4020807d14fe29d4011802d005f0d1435d8fc5031900b62f5833f06f21f043e387cb0ea21d243bb8d1d068a000435d8e7d03190046001800f2052003c001833f0002004403b402580061f2439587c714821f043e789b3000a17ac2c185a91bf2323c4bd85cf0b9a138c08f400f80060cfc000800f0ba60092015cd4700090096001833f000225c423d800f80060cfc000800f003e033c012802985da0d142c9402580060cfc000801f057a003c0678423000a170c4b889390c1e1dac1a286bb0b263b5c1ad8ed107d6053a010c7f905ee2ab200fc01b0249003e010803300060cfc0008005001e0084020802500fa1bbc1768c0d0aea18d44aa84150006007c002402580060cfc00082ed057a29fc3d88003067e1bdc000402397362bda010c00500060cfc000800f0cfa004200fcb3b0efe1d4a00ec2c7003a01043218844803b00ec4b8401b9e4e001200cc3671291003e1c781a3024a076400180050b063a9c2d4852915ba102c201877d04fa1d444d987cf1b8a409c7bf84e300160e042738d310ca6176c115400b8e3e1c8c1da825d0be613ac647400580160014105400b800a06ba004c2e901bd0016001800b005e001400485eb03c900260058003067e0022002c005001625ac001833f025e0bb415e80090bf6028c160400b801e002c01b8003004a0cfc0978005001b1fbc188903a8017000c00785eb0b1a009400681c5047a058419f812f000a00640e7800b128e033c00d8239132217fc2c9849f003a1df4486401d804a251c0678003039e17ac3a887cf1a561e1c366834d032a007422284e708563b8c2418c4a803b00944a380cf057a254c22f844307ca0d6c0a7401b839e000c2f5858d1a5626dc5908a410b6216bc143834d0f8e09742ff8e6109620ad2005c0190006002c0074019800a000c19f812f004a004615e87ee801f000c19f812f0c72031a006c003067e04bc006817312d5003600780c7001a0042009c345000500460028003067e04bc08a800f018e0abc2c6802505d600444a380cd1f9500460128e5712323d243d3400f80060cfc31c812e800b049417f8004801b40a4001400b8bd612b453140099c6625aa002c003067e031c7198003067e04bc31c896a8007004c005800f002200740028009001a006c00182cf0032007c35f817b096a15fc07780a716c624640108d690d2e1a6454089b90cc21dcc0ea80ba8043251c22f8952803f0024002800d0026) (ReplayFast.packedGroup 4 0x160c03b82ed00fa29d41a68007107208ec49f40078ea20d8c25a87ff0f9e17ac2808e791f3605ec05b8007082e25e4080805b1c0e33f404d82230ac9005e00185eb000a1a7c3e4872b0f8e29043e087cf1366003419f80010b0616a47438e81191e409c6978f7f1d5e149c147824307921a2c54985d280230034001833f0002174c0068033001a000c19f8001000a004460680f9001e12bc00c812505da18d4377857502f602dc00b4019800a114c008c00d00060cfc00080110ba5005e39d895480230034001833f0002003c00882ed00fa007431a8a75129225542578c1480230034001833f00020044002800f0b06049400c801700da221a00bc2f706ce005c219400b83b2281c7538add0efa102c201827d13661f3c8138dc51efe138c0058381134a34c2008c00d00060cfc0008635120e006c0928003000a16a4006838f067e00042c180130d7606340de8ee90a5209f4147877d148226cc3e787a5204e37142718ad10806002c1a6838109ce18ea006c003002240a4001833f0002003400f4011800600440e780050b060a247748eb2802b001414481cf0b062e9415b80231a86005437880bf015e1b7433281cb037e1932011c0050b06073c1448d430dba092c61b8003174a0adc5d986f103de07b44cf857b002608bc36883d68023)) (q (ReplayFast.packedGroup 3 0xcfc00082ed004a19cc018800b106605b477580130d76063418882db037a029c51a842708620dcc7038cfd0aca088c112868c80170e0c23e4009803e01f40068003067e0024000400780060cfc0008005001a001c00585eb002e1a243fc82ed0249002e005802b0016001c211800d001e0e3c001833f00021fe431a82ed103a0054092400b801a000c19f80010ba6000c19f8001000e0034010800b00fa002631a80092075002e00180050b520e3c2c1800b0249001e0028003002217ac34f87c7148234ac001800d067e00042e9800d00060cfc0008011002e03e42f58005001e1a7c3e587770f9a1abc33587c1071e) (q (ReplayFast.packedGroup 2 0xc00f800d067e0004176800b01a61f24395817300fa001c2c18523001e380c0d1400f867e00040b982ed106624441a2823b0179002e00280090016396400f807d001a000c19f802f0001002e00485fb000e243c28980050b06000c00485eb06f21f2c3bb87c70e921f043e7800711ee1fec00f807d001a) (ReplayFast.packedGroup 1 0x18001000640ec0028169004d000619f8000800b000c003867d0009001e0068003067e00042e98009000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2245447 : (runProg 6 (evenMask 217) (s2245447,get4 s2245447 0) p2245447).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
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
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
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
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3407 := (m.bitC 8 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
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
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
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
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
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
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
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
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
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
  intro h27 h28 h30 h31 h44 h50 h52 h58 h59 h60 h64 h66 h73 h113 h128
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
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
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
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s2245447 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3919,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z969 u91 91),Z2022,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨(R u7 Z335 7),Z3994,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1189,Z2269,Z3386⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4093,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,(R Z1445 u91 91),Z2432,Z3579⟩,⟨Z774,Z1787,(R u50 Z2765 50),Z3778⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3937,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1023,Z2086,(R u128 Z3293 128)⟩,⟨⟨(R u1 Z396 1),Z4013,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1213,Z2330,Z3443⟩,⟨⟨(R Z621 u5 5),Z4115,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1536,(R u121 (R u113 Z2532 113) 121),Z3645⟩,⟨Z801,Z1865,(R Z2804 u114 114),Z3826⟩⟩,⟨⟨⟨Z160,Z3956,Z160,Z160⟩,Z1076,(R (R Z2167 u105 105) u122 122),(R u128 Z3309 128)⟩,⟨⟨Z459,Z4032,Z459,Z459⟩,(R u57 (R u27 Z1250 27) 57),Z2359,Z3505⟩,⟨⟨Z696,Z4133,Z696,Z696⟩,(R u31 (R u27 Z1564 27) 31),Z2630,Z3696⟩,⟨Z866,(R u101 Z1896 101),Z2856,Z3873⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3975,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1129,Z2252,Z3331⟩,⟨⟨(R u27 Z503 27),Z4067,(R u27 Z503 27),(R u27 Z503 27)⟩,(R u31 (R u27 Z1352 27) 31),Z2383,Z3534⟩,⟨⟨(R u71 Z733 71),Z4152,(R u71 Z733 71),(R u71 Z733 71)⟩,(R u37 (R u1 Z1672 1) 37),(R u37 Z2714 37),Z3746⟩,⟨Z891,(R u101 Z1936 101),(R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59),Z3897⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3923,(R u1 Z17 1),(R u1 Z17 1)⟩,Z982,Z2030,(R u128 Z3198 128)⟩,⟨⟨(R u7 Z339 7),Z3998,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1195,(R u37 Z2281 37),Z3407⟩,⟨⟨Z591,Z4101,Z591,Z591⟩,(R (R (R Z1496 u89 89) u95 95) u125 125),Z2444,Z3612⟩,⟨Z778,(R Z1813 u97 97),Z2769,Z3784⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3941,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1044 u5 5),Z2126,(R u128 Z3297 128)⟩,⟨⟨Z441,Z4018,Z441,Z441⟩,Z1221,Z2339,Z3452⟩,⟨⟨Z629,Z4119,Z629,Z629⟩,Z1540,(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3654⟩,⟨(R u1 Z814 1),Z1869,Z2811,Z3830⟩⟩,⟨⟨⟨Z164,Z3960,Z164,Z164⟩,(R Z1097 u30 30),Z2188,(R u128 Z3315 128)⟩,⟨⟨Z478,Z4053,Z478,Z478⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2366,Z3512⟩,⟨⟨Z701,Z4138,Z701,Z701⟩,(R u31 Z1569 31),Z2680,Z3710⟩,⟨(R u50 Z873 50),(R u37 Z1906 37),Z2869,Z3877⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3979,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R u7 Z1145 7),Z2257,Z3338⟩,⟨⟨Z526,Z4071,Z526,Z526⟩,Z1431,Z2389,Z3551⟩,⟨⟨(R u71 Z749 71),Z4161,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u50 Z1724 50),(R u101 Z2736 101),Z3754⟩,⟨(R (R Z913 u66 66) u114 114),(R u101 Z1940 101),(R (R Z3102 u122 122) u123 123),Z3901⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3929,(R u1 Z36 1),(R u1 Z36 1)⟩,(R (R Z995 u28 28) u52 52),Z2056,Z3211⟩,⟨⟨(R u7 Z343 7),Z4003,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1199,(R u37 Z2291 37),Z3425⟩,⟨⟨Z596,Z4106,Z596,Z596⟩,Z1527,(R Z2459 u64 64),Z3616⟩,⟨Z787,Z1819,Z2773,Z3791⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3946,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1050,(R (R Z2141 u44 44) u58 58),(R u128 Z3301 128)⟩,⟨⟨Z450,Z4023,Z450,Z450⟩,Z1227,Z2343,Z3469⟩,⟨⟨Z652,Z4125,Z652,Z652⟩,Z1546,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3663⟩,⟨(R u65 Z840 65),(R u37 Z1876 37),Z2824,Z3835⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3965,(R Z189 u66 66),(R Z189 u66 66)⟩,(R Z1101 u30 30),(R (R Z2195 u44 44) u59 59),Z3319⟩,⟨⟨(R (R Z487 u66 66) u73 73),Z4057,(R (R Z487 u66 66) u73 73),(R (R Z487 u66 66) u73 73)⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2372,Z3519⟩,⟨⟨Z705,Z4143,Z705,Z705⟩,Z1606,Z2690,Z3716⟩,⟨Z878,(R u37 Z1910 37),(R Z2883 u64 64),Z3881⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3984,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u71 Z1165 71),Z2261,Z3353⟩,⟨⟨Z547,(R Z4076 u60 60),Z547,Z547⟩,Z1435,Z2408,Z3568⟩,⟨⟨Z762,(R Z4165 u60 60),Z762,Z762⟩,Z1730,Z2753,Z3759⟩,⟨(R u27 Z926 27),(R u37 (R u7 Z1971 7) 37),(R u57 Z3112 57),Z3907⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z3933 u60 60),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1019,(R u57 Z2074 57),(R u128 Z3245 128)⟩,⟨⟨(R u71 Z367 71),Z4008,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1203,(R u101 Z2311 101),Z3434⟩,⟨⟨Z602,(R Z4111 u60 60),Z602,Z602⟩,Z1532,(R u128 Z2477 128),Z3620⟩,⟨Z796,(R (R Z1839 u44 44) u52 52),Z2795,Z3820⟩⟩,⟨⟨⟨Z155,Z3951,Z155,Z155⟩,Z1060,Z2161,(R u128 Z3305 128)⟩,⟨⟨Z454,Z4027,Z454,Z454⟩,(R u57 Z1242 57),Z2348,Z3486⟩,⟨⟨(R Z678 u30 30),Z4129,(R Z678 u30 30),(R Z678 u30 30)⟩,(R u31 Z1556 31),(R (R (R Z2616 u49 49) u52 52) u59 59),Z3670⟩,⟨(R u113 (R u65 Z853 65) 113),(R u101 Z1889 101),Z2837,Z3861⟩⟩,⟨⟨⟨Z261,Z3970,Z261,Z261⟩,Z1125,(R (R Z2220 u105 105) u123 123),Z3324⟩,⟨⟨Z494,(R Z4062 u60 60),Z494,Z494⟩,(R (R Z1336 u89 89) u122 122),Z2378,Z3527⟩,⟨⟨(R u7 Z720 7),Z4148,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u128 Z1650 128),(R Z2696 u114 114),Z3722⟩,⟨(R u50 Z882 50),(R u37 Z1915 37),Z2908,Z3885⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3989,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1182,Z2265,Z3380⟩,⟨⟨(R Z568 u44 44),Z4082,(R Z568 u44 44),(R Z568 u44 44)⟩,Z1439,Z2420,Z3574⟩,⟨Z770,(R (R (R Z1761 u66 66) u97 97) u114 114),(R u50 Z2758 50),Z3763⟩,⟨Z944,(R u101 (R u71 Z1997 71) 101),Z3129,Z3913⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3920,(R u1 Z6 1),(R u1 Z6 1)⟩,Z970,Z2025,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨(R u7 Z336 7),Z3995,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1191,Z2274,Z3388⟩,⟨⟨Z573,Z4095,Z573,Z573⟩,Z1447,Z2435,Z3589⟩,⟨Z775,Z1788,(R u50 Z2766 50),Z3780⟩⟩,⟨⟨⟨Z61,Z3938,Z61,Z61⟩,Z1027,Z2117,(R u128 Z3294 128)⟩,⟨⟨(R u1 Z398 1),(R Z4014 u60 60),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1215,Z2332,Z3445⟩,⟨⟨(R Z623 u5 5),Z4116,(R Z623 u5 5),(R Z623 u5 5)⟩,Z1537,(R (R u113 (R Z2537 u97 97) 113) u114 114),Z3651⟩,⟨Z803,Z1866,Z2806,Z3827⟩⟩,⟨⟨⟨Z161,(R Z3957 u60 60),Z161,Z161⟩,Z1077,(R (R Z2168 u105 105) u122 122),(R u128 Z3310 128)⟩,⟨⟨Z460,Z4033,Z460,Z460⟩,(R u57 (R u27 Z1251 27) 57),Z2361,Z3508⟩,⟨⟨Z697,Z4135,Z697,Z697⟩,(R u31 (R u27 Z1565 27) 31),(R u113 Z2632 113),Z3703⟩,⟨(R u50 Z868 50),(R u101 Z1901 101),Z2859,Z3874⟩⟩,⟨⟨⟨Z287,Z3976,Z287,Z287⟩,(R u7 Z1135 7),Z2253,Z3333⟩,⟨⟨(R u27 Z509 27),Z4068,(R u27 Z509 27),(R u27 Z509 27)⟩,(R u31 (R u27 Z1353 27) 31),Z2385,Z3545⟩,⟨⟨(R u71 Z736 71),Z4158,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u37 (R u1 Z1677 1) 37),(R u37 Z2716 37),Z3750⟩,⟨Z892,(R u101 Z1937 101),(R u128 Z3095 128),Z3898⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3924,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z991 u28 28),Z2031,(R u128 Z3199 128)⟩,⟨⟨(R u7 Z340 7),Z3999,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1196,(R u37 Z2285 37),Z3408⟩,⟨⟨Z593,Z4103,Z593,Z593⟩,(R (R Z1497 u95 95) u125 125),Z2450,Z3613⟩,⟨Z779,(R Z1814 u97 97),(R u50 Z2770 50),Z3786⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3942,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1046 u5 5),Z2135,(R u128 Z3298 128)⟩,⟨⟨Z443,Z4019,Z443,Z443⟩,Z1222,Z2340,Z3454⟩,⟨⟨Z635,Z4122,Z635,Z635⟩,Z1543,(R (R u50 (R Z2564 u49 49) 50) u52 52),Z3656⟩,⟨(R u1 Z817 1),Z1870,Z2813,Z3831⟩⟩,⟨⟨⟨Z184,Z3961,Z184,Z184⟩,(R Z1098 u30 30),(R (R Z2191 u44 44) u59 59),(R u128 Z3316 128)⟩,⟨⟨Z479,Z4054,Z479,Z479⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2367,Z3514⟩,⟨⟨Z702,Z4139,Z702,Z702⟩,(R u31 (R u27 Z1571 27) 31),Z2681,Z3712⟩,⟨Z875,(R u37 Z1907 37),Z2875,Z3878⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3980,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u31 (R u7 Z1146 7) 31),Z2258,Z3339⟩,⟨⟨(R (R Z540 u73 73) u91 91),Z4072,(R (R Z540 u73 73) u91 91),(R (R Z540 u73 73) u91 91)⟩,Z1432,Z2392,Z3563⟩,⟨⟨Z758,(R Z4162 u60 60),Z758,Z758⟩,(R u50 Z1726 50),(R u113 (R u101 Z2738 101) 113),Z3756⟩,⟨Z917,(R u101 Z1941 101),(R u57 Z3106 57),Z3902⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3930,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R Z996 u28 28) u52 52),Z2061,(R u31 Z3226 31)⟩,⟨⟨(R u7 Z344 7),Z4005,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1200,(R u37 Z2294 37),Z3427⟩,⟨⟨Z597,Z4107,Z597,Z597⟩,Z1528,(R (R Z2460 u44 44) u64 64),Z3617⟩,⟨Z788,Z1822,Z2783,Z3792⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3948,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1051,(R Z2142 u58 58),(R u128 Z3302 128)⟩,⟨⟨Z451,Z4024,Z451,Z451⟩,Z1232,Z2344,Z3481⟩,⟨⟨Z670,(R Z4126 u60 60),Z670,Z670⟩,Z1550,Z2594,Z3665⟩,⟨(R u65 Z843 65),(R u37 Z1883 37),Z2830,Z3837⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3966,(R Z190 u66 66),(R Z190 u66 66)⟩,(R Z1102 u30 30),(R (R Z2217 u105 105) u123 123),Z3321⟩,⟨⟨(R (R Z488 u66 66) u73 73),Z4058,(R (R Z488 u66 66) u73 73),(R (R Z488 u66 66) u73 73)⟩,Z1326,Z2373,Z3521⟩,⟨⟨(R u7 Z710 7),(R Z4144 u60 60),(R u7 Z710 7),(R u7 Z710 7)⟩,(R u31 Z1614 31),Z2691,Z3718⟩,⟨(R u50 Z879 50),(R u37 Z1911 37),(R (R Z2884 u52 52) u64 64),Z3882⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3985,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1167 71),Z2262,Z3372⟩,⟨⟨Z548,Z4077,Z548,Z548⟩,Z1436,Z2409,Z3569⟩,⟨⟨Z764,(R Z4166 u60 60),Z764,Z764⟩,(R u50 Z1732 50),(R u50 Z2754 50),Z3760⟩,⟨(R u27 Z932 27),(R u37 (R u7 Z1973 7) 37),(R u57 Z3116 57),Z3908⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z3934 u60 60),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1020,(R u57 Z2076 57),(R (R (R Z3263 u95 95) u123 123) u125 125)⟩,⟨⟨(R u71 Z368 71),Z4009,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1205,(R u101 Z2317 101),Z3436⟩,⟨⟨Z605,Z4112,Z605,Z605⟩,Z1533,Z2483,Z3632⟩,⟨Z797,(R (R Z1842 u44 44) u52 52),Z2799,Z3823⟩⟩,⟨⟨⟨Z156,Z3952,Z156,Z156⟩,Z1067,(R (R Z2164 u105 105) u122 122),(R u128 Z3306 128)⟩,⟨⟨Z455,Z4029,Z455,Z455⟩,(R u57 Z1244 57),Z2349,Z3488⟩,⟨⟨Z683,Z4130,Z683,Z683⟩,(R u31 (R u27 Z1558 27) 31),(R (R (R Z2618 u49 49) u52 52) u59 59),Z3689⟩,⟨(R u113 (R u65 Z856 65) 113),(R u101 Z1891 101),Z2843,Z3866⟩⟩,⟨⟨⟨Z264,Z3971,Z264,Z264⟩,Z1126,(R (R Z2222 u105 105) u123 123),Z3325⟩,⟨⟨(R u27 Z496 27),Z4063,(R u27 Z496 27),(R u27 Z496 27)⟩,(R (R Z1337 u89 89) u122 122),Z2379,Z3528⟩,⟨⟨(R u31 (R u7 Z722 7) 31),Z4149,(R u31 (R u7 Z722 7) 31),(R u31 (R u7 Z722 7) 31)⟩,(R u128 Z1651 128),Z2700,Z3724⟩,⟨(R u50 Z883 50),(R u101 Z1932 101),(R u57 Z2924 57),Z3886⟩⟩,⟨⟨⟨(R u71 Z332 71),Z3990,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1184,Z2266,Z3382⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4085,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,Z1440,Z2427,Z3575⟩,⟨Z771,(R (R (R Z1763 u66 66) u97 97) u114 114),(R u50 Z2760 50),Z3764⟩,⟨Z947,(R u101 (R u71 Z1999 71) 101),Z3158,Z3915⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3921,(R u1 Z10 1),(R u1 Z10 1)⟩,Z971,Z2028,(R (R Z3183 u30 30) u58 58)⟩,⟨⟨(R u7 Z337 7),(R Z3996 u60 60),(R u7 Z337 7),(R u7 Z337 7)⟩,Z1193,Z2276,Z3390⟩,⟨⟨Z574,(R Z4097 u60 60),Z574,Z574⟩,(R Z1472 u30 30),Z2437,Z3608⟩,⟨Z776,Z1791,Z2767,Z3782⟩⟩,⟨⟨⟨Z88,Z3939,Z88,Z88⟩,Z1030,Z2122,(R u128 Z3295 128)⟩,⟨⟨Z410,Z4015,Z410,Z410⟩,Z1219,Z2333,Z3446⟩,⟨⟨(R Z625 u5 5),Z4117,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1538,(R u50 Z2560 50),Z3652⟩,⟨Z808,Z1867,Z2807,Z3828⟩⟩,⟨⟨⟨Z162,Z3958,Z162,Z162⟩,Z1088,Z2170,(R u128 Z3311 128)⟩,⟨⟨Z462,Z4050,Z462,Z462⟩,(R u57 Z1253 57),Z2362,Z3509⟩,⟨⟨Z699,Z4136,Z699,Z699⟩,(R u31 (R u27 Z1566 27) 31),(R Z2645 u123 123),Z3707⟩,⟨Z869,(R u101 (R (R Z1904 u69 69) u97 97) 101),Z2862,Z3875⟩⟩,⟨⟨⟨Z293,(R Z3977 u60 60),Z293,Z293⟩,(R u31 (R u7 Z1137 7) 31),Z2255,Z3335⟩,⟨⟨(R u27 Z512 27),Z4069,(R u27 Z512 27),(R u27 Z512 27)⟩,(R u31 (R u27 Z1358 27) 31),Z2386,Z3546⟩,⟨⟨(R u71 Z742 71),(R Z4159 u60 60),(R u71 Z742 71),(R u71 Z742 71)⟩,Z1712,(R Z2722 u49 49),Z3752⟩,⟨Z895,(R u101 Z1938 101),(R u128 Z3096 128),Z3899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3925,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z992 u28 28) u52 52),Z2033,(R u128 Z3200 128)⟩,⟨⟨(R u7 Z341 7),Z4001,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1197,(R u37 Z2287 37),Z3412⟩,⟨⟨Z594,Z4104,Z594,Z594⟩,(R (R Z1498 u89 89) u125 125),(R (R Z2456 u44 44) u64 64),Z3614⟩,⟨Z780,(R Z1817 u97 97),(R u50 Z2771 50),Z3787⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3944,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1047 u5 5),(R (R Z2138 u44 44) u58 58),(R u128 Z3299 128)⟩,⟨⟨Z444,Z4020,Z444,Z444⟩,Z1225,Z2341,Z3456⟩,⟨⟨(R (R Z647 u69 69) u73 73),Z4123,(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,Z1544,(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3658⟩,⟨(R u1 Z823 1),(R u37 Z1874 37),Z2815,Z3832⟩⟩,⟨⟨⟨Z186,Z3962,Z186,Z186⟩,Z1099,(R (R Z2193 u44 44) u59 59),Z3317⟩,⟨⟨Z482,Z4055,Z482,Z482⟩,(R (R Z1312 u28 28) u58 58),Z2368,Z3515⟩,⟨⟨Z703,Z4140,Z703,Z703⟩,(R u31 (R u27 Z1572 27) 31),Z2682,Z3713⟩,⟨Z876,(R u37 Z1908 37),(R (R Z2880 u52 52) u64 64),Z3879⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3981,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u7 Z1148 7),Z2259,Z3351⟩,⟨⟨(R (R Z545 u73 73) u91 91),Z4074,(R (R Z545 u73 73) u91 91),(R (R Z545 u73 73) u91 91)⟩,Z1433,Z2406,Z3564⟩,⟨⟨Z759,Z4163,Z759,Z759⟩,(R u50 Z1728 50),(R u101 Z2742 101),Z3757⟩,⟨(R u27 Z919 27),Z1958,(R u57 Z3110 57),Z3903⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3931,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1017,(R u57 Z2067 57),(R u31 Z3231 31)⟩,⟨⟨(R u71 Z362 71),Z4006,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1201,Z2299,Z3432⟩,⟨⟨Z598,Z4109,Z598,Z598⟩,Z1529,(R (R Z2461 u44 44) u64 64),Z3618⟩,⟨Z790,Z1825,Z2788,Z3801⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3949,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1054,(R (R Z2143 u44 44) u58 58),(R u128 Z3303 128)⟩,⟨⟨Z452,Z4025,Z452,Z452⟩,Z1233,Z2345,Z3483⟩,⟨⟨(R Z675 u30 30),(R Z4127 u60 60),(R Z675 u30 30),(R Z675 u30 30)⟩,(R u31 (R u27 Z1554 27) 31),Z2613,Z3666⟩,⟨(R u113 (R u65 Z847 65) 113),(R u37 Z1885 37),Z2832,Z3841⟩⟩,⟨⟨⟨Z247,Z3968,Z247,Z247⟩,Z1123,(R Z2218 u105 105),Z3322⟩,⟨⟨(R (R Z491 u66 66) u73 73),Z4060,(R (R Z491 u66 66) u73 73),(R (R Z491 u66 66) u73 73)⟩,Z1331,Z2374,Z3524⟩,⟨⟨(R u31 (R u7 Z713 7) 31),Z4145,(R u31 (R u7 Z713 7) 31),(R u31 (R u7 Z713 7) 31)⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2692,Z3719⟩,⟨(R u50 Z880 50),(R u37 Z1912 37),(R (R Z2885 u52 52) u64 64),Z3883⟩⟩,⟨⟨⟨(R u71 Z327 71),Z3987,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u71 Z1171 71),Z2263,Z3373⟩,⟨⟨Z551,Z4078,Z551,Z551⟩,Z1437,Z2414,Z3570⟩,⟨⟨Z765,Z4167,Z765,Z765⟩,Z1734,Z2755,Z3761⟩,⟨(R u27 Z935 27),(R u37 (R u7 Z1974 7) 37),(R u57 Z3117 57),Z3909⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3935,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1021,(R u57 Z2080 57),(R u128 Z3291 128)⟩,⟨⟨(R u71 Z370 71),Z4010,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1209,(R (R Z2325 u105 105) u125 125),Z3437⟩,⟨⟨Z609,Z4113,Z609,Z609⟩,Z1534,(R u121 (R u113 Z2525 113) 121),Z3635⟩,⟨Z798,(R (R Z1843 u44 44) u52 52),(R Z2800 u114 114),Z3824⟩⟩,⟨⟨⟨Z158,Z3953,Z158,Z158⟩,(R Z1072 u69 69),(R Z2165 u105 105),(R u128 Z3307 128)⟩,⟨⟨Z456,Z4030,Z456,Z456⟩,(R u57 Z1245 57),Z2354,Z3500⟩,⟨⟨Z685,Z4131,Z685,Z685⟩,(R u31 (R u27 Z1559 27) 31),(R (R Z2619 u52 52) u59 59),Z3690⟩,⟨Z864,(R u101 Z1892 101),Z2850,Z3868⟩⟩,⟨⟨⟨Z267,Z3972,Z267,Z267⟩,Z1127,Z2250,Z3327⟩,⟨⟨(R u27 Z499 27),Z4064,(R u27 Z499 27),(R u27 Z499 27)⟩,(R (R Z1338 u89 89) u122 122),Z2381,Z3530⟩,⟨⟨(R u7 Z723 7),(R Z4150 u60 60),(R u7 Z723 7),(R u7 Z723 7)⟩,(R Z1653 u95 95),(R u37 Z2703 37),Z3739⟩,⟨(R u50 Z884 50),(R u101 Z1933 101),(R u57 Z2925 57),Z3895⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z3991,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1186,Z2267,Z3384⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4087,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,(R Z1441 u91 91),Z2429,Z3577⟩,⟨Z772,Z1765,Z2762,Z3775⟩,⟨Z950,(R u101 (R u71 Z2000 71) 101),Z3166,Z3916⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3922,(R u1 Z15 1),(R u1 Z15 1)⟩,Z973,Z2029,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨(R u7 Z338 7),Z3997,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1194,(R u37 Z2278 37),Z3401⟩,⟨⟨Z587,Z4099,Z587,Z587⟩,(R (R (R Z1495 u89 89) u95 95) u125 125),Z2439,Z3610⟩,⟨Z777,Z1799,Z2768,Z3783⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3940,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1032,Z2124,(R u128 Z3296 128)⟩,⟨⟨Z440,Z4016,Z440,Z440⟩,Z1220,Z2335,Z3449⟩,⟨⟨Z628,Z4118,Z628,Z628⟩,Z1539,(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3653⟩,⟨Z811,Z1868,Z2808,Z3829⟩⟩,⟨⟨⟨Z163,Z3959,Z163,Z163⟩,Z1092,Z2185,(R u128 Z3314 128)⟩,⟨⟨Z465,Z4051,Z465,Z465⟩,Z1288,Z2365,Z3510⟩,⟨⟨Z700,(R Z4137 u60 60),Z700,Z700⟩,(R u31 Z1568 31),Z2678,Z3708⟩,⟨(R u50 Z871 50),Z1905,Z2863,Z3876⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3978,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,(R u7 Z1139 7),Z2256,Z3337⟩,⟨⟨Z515,Z4070,Z515,Z515⟩,(R (R (R u27 Z1365 27) u28 28) u59 59),Z2388,Z3547⟩,⟨⟨(R u71 Z746 71),Z4160,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1723,(R u113 (R u101 Z2732 101) 113),Z3753⟩,⟨Z901,(R u101 Z1939 101),(R u128 Z3097 128),Z3900⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z3926,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97)⟩,(R (R Z994 u28 28) u52 52),Z2034,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u7 Z342 7),Z4002,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1198,(R u37 Z2290 37),Z3413⟩,⟨⟨Z595,Z4105,Z595,Z595⟩,(R (R (R Z1499 u89 89) u95 95) u125 125),(R (R Z2458 u44 44) u64 64),Z3615⟩,⟨Z785,Z1818,(R u50 Z2772 50),Z3789⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3945,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1049 u5 5),(R (R Z2140 u44 44) u58 58),(R u128 Z3300 128)⟩,⟨⟨Z446,Z4022,Z446,Z446⟩,Z1226,Z2342,Z3458⟩,⟨⟨(R (R Z651 u69 69) u73 73),Z4124,(R (R Z651 u69 69) u73 73),(R (R Z651 u69 69) u73 73)⟩,Z1545,(R (R u50 (R Z2566 u49 49) 50) u58 58),Z3660⟩,⟨(R Z833 u49 49),(R u37 Z1875 37),Z2817,Z3833⟩⟩,⟨⟨⟨Z187,Z3964,Z187,Z187⟩,(R Z1100 u30 30),(R (R Z2194 u44 44) u59 59),Z3318⟩,⟨⟨Z485,Z4056,Z485,Z485⟩,(R (R Z1313 u30 30) u58 58),Z2370,Z3517⟩,⟨⟨Z704,Z4142,Z704,Z704⟩,(R u31 Z1577 31),Z2683,Z3715⟩,⟨(R u50 Z877 50),(R u37 Z1909 37),(R (R Z2881 u52 52) u64 64),Z3880⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3983,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u31 (R u7 Z1149 7) 31),Z2260,Z3352⟩,⟨⟨Z546,Z4075,Z546,Z546⟩,Z1434,Z2407,Z3566⟩,⟨⟨Z761,Z4164,Z761,Z761⟩,(R u50 Z1729 50),(R u113 (R u101 Z2745 101) 113),Z3758⟩,⟨(R u27 Z922 27),(R u37 (R u7 Z1962 7) 37),(R u57 Z3111 57),Z3904⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3932,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1018,(R u57 Z2070 57),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u71 Z366 71),Z4007,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1202,(R u101 Z2304 101),Z3433⟩,⟨⟨Z599,Z4110,Z599,Z599⟩,Z1531,(R u128 Z2471 128),Z3619⟩,⟨Z795,Z1831,Z2794,Z3806⟩⟩,⟨⟨⟨Z141,Z3950,Z141,Z141⟩,Z1058,Z2154,(R u128 Z3304 128)⟩,⟨⟨Z453,Z4026,Z453,Z453⟩,(R u57 (R u27 Z1239 27) 57),Z2346,Z3485⟩,⟨⟨(R Z676 u30 30),Z4128,(R Z676 u30 30),(R Z676 u30 30)⟩,(R u31 Z1555 31),(R (R (R Z2615 u49 49) u52 52) u59 59),Z3668⟩,⟨(R u65 Z849 65),(R u37 (R Z1888 u5 5) 37),Z2834,Z3854⟩⟩,⟨⟨⟨Z259,Z3969,Z259,Z259⟩,Z1124,(R (R Z2219 u105 105) u123 123),Z3323⟩,⟨⟨Z493,Z4061,Z493,Z493⟩,(R Z1335 u89 89),Z2375,Z3525⟩,⟨⟨(R u31 (R u7 Z719 7) 31),Z4146,(R u31 (R u7 Z719 7) 31),(R u31 (R u7 Z719 7) 31)⟩,(R u128 Z1648 128),Z2693,Z3721⟩,⟨Z881,(R u37 Z1913 37),(R u128 Z2905 128),Z3884⟩⟩,⟨⟨⟨(R u71 Z328 71),Z3988,(R u71 Z328 71),(R u71 Z328 71)⟩,(R Z1177 u95 95),Z2264,Z3375⟩,⟨⟨(R Z567 u28 28),Z4079,(R Z567 u28 28),(R Z567 u28 28)⟩,Z1438,Z2418,Z3572⟩,⟨Z768,Z1749,Z2757,Z3762⟩,⟨Z940,(R u101 (R u71 Z1988 71) 101),(R u57 Z3118 57),Z3910⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3936,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1022,(R u57 Z2083 57),(R u128 Z3292 128)⟩,⟨⟨(R u1 Z389 1),Z4012,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1210,Z2329,Z3439⟩,⟨⟨Z612,Z4114,Z612,Z612⟩,Z1535,(R u121 (R u113 Z2529 113) 121),Z3644⟩,⟨Z799,(R (R Z1844 u44 44) u52 52),(R Z2802 u114 114),Z3825⟩⟩,⟨⟨⟨Z159,Z3955,Z159,Z159⟩,(R Z1075 u69 69),(R (R Z2166 u105 105) u122 122),(R u128 Z3308 128)⟩,⟨⟨Z457,(R Z4031 u60 60),Z457,Z457⟩,(R u57 (R u27 Z1248 27) 57),Z2356,Z3501⟩,⟨⟨Z689,Z4132,Z689,Z689⟩,(R u31 (R u27 Z1560 27) 31),Z2626,Z3691⟩,⟨Z865,(R u101 Z1895 101),Z2855,Z3870⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3973,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1128,Z2251,Z3328⟩,⟨⟨Z500,Z4065,Z500,Z500⟩,(R (R Z1339 u89 89) u122 122),Z2382,Z3531⟩,⟨⟨(R u31 (R u7 Z725 7) 31),Z4151,(R u31 (R u7 Z725 7) 31),(R u31 (R u7 Z725 7) 31)⟩,(R u37 (R u1 Z1666 1) 37),(R u37 Z2710 37),Z3745⟩,⟨Z885,(R u101 Z1934 101),(R u57 Z2928 57),Z3896⟩⟩,⟨⟨⟨Z334,Z3992,Z334,Z334⟩,Z1187,Z2268,Z3385⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4089,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,(R Z1443 u91 91),Z2430,Z3578⟩,⟨Z773,Z1773,(R u50 Z2764 50),Z3776⟩,⟨(R Z964 u91 91),Z2011,(R (R Z3179 u58 58) u64 64),Z3918⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2245447 ok2245447)
