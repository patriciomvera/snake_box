import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2313460 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 138551351017536) (lf 286725) (lf 286725)) (lf 11611185315) (lf 3984911095072614285324) (lf 2072789)) (node (node (lf 385031) (lf 16107962464) (lf 385031) (lf 385031)) (lf 4228243495) (lf 119311441764553) (lf 3178761)) (node (lf 954846693886673028) (lf 104465886920854) (lf 140202699612375) (lf 3252619)) (node (lf 4228128799) (lf 1597507) (lf 7449960547) (lf 13892943916))) (node (node (node (lf 2483101701) (lf 15436636262) (lf 2483101701) (lf 2483101701)) (lf 11745419427) (lf 1958095) (lf 68727664902236)) (node (lf 3288604689) (lf 35737416605713) (lf 6241869851) (lf 3195163)) (node (lf 100615985504407) (lf 35738356244511) (lf 123710025179297) (lf 1597447)) (node (lf 14966579351) (lf 97926681079912863791333380) (lf 13429788191944845393964) (lf 13893009460))) (node (node (node (lf 188423) (lf 139651399532616) (lf 188423) (lf 188423)) (lf 32438613270563) (lf 8855446076609906966672) (lf 141304358756543)) (node (lf 1812127763) (lf 16174817457) (lf 68725987057741) (lf 3350935)) (node (lf 119307280507029) (lf 106115691405487) (lf 1876069) (lf 15436144742)) (node (lf 53330676293649) (lf 1646665) (lf 9298240007367613317292) (lf 117659958689846))) (node (node (node (lf 10268844169) (lf 17047347326) (lf 10268844169) (lf 10268844169)) (lf 59926672416781) (lf 121510330671253) (lf 141303419248833)) (node (lf 3556974613) (lf 29140413874196) (lf 53332690034719) (lf 3342675)) (node (lf 102815008776339) (lf 9371810785588751483038) (lf 495452590436827174) (lf 116558433779736)) (node (lf 3422871587) (lf 1794253) (lf 17248952559) (lf 125356808634426)))) (node (node (node (node (lf 1106053) (lf 1695811) (lf 1106053) (lf 1106053)) (lf 12148121765) (lf 15906480325) (lf 1745077)) (node (node (lf 1433745) (lf 16107995236) (lf 1433745) (lf 1433745)) (lf 11879702695) (lf 119311441666201) (lf 3326217)) (node (lf 47830433718291) (lf 549473243359494186) (lf 9371950412022486253726) (lf 10201653272)) (node (lf 6375596059) (lf 811075) (lf 15906726059) (lf 125355869110316))) (node (node (node (lf 4630814725) (lf 16913031292) (lf 4630814725) (lf 4630814725)) (lf 127005875298467) (lf 53331750363153) (lf 8389492828)) (node (lf 14026940557) (lf 106114751783085) (lf 14967070875) (lf 3211559)) (node (lf 118209782210711) (lf 69823350956087) (lf 123709622460577) (lf 1695751)) (node (lf 4362346527) (lf 8412670172896167502018) (lf 139104127639725) (lf 125356405981236))) (node (node (node (lf 1237127) (lf 14362992726) (lf 1237127) (lf 1237127)) (lf 102816082665643) (lf 6107619411) (lf 140754602934462)) (node (lf 10134659219) (lf 3959857203) (lf 6241820749) (lf 3227975)) (node (lf 119307280490633) (lf 106115691372703) (lf 59380406698020) (lf 16912539772)) (node (lf 106113677861009) (lf 43985364631620) (lf 69826438291503) (lf 16107618358))) (node (node (node (lf 1155085) (lf 126458065109076) (lf 1155085) (lf 1155085)) (lf 130303739125925) (lf 51682885648454) (lf 1157563658807279808)) (node (lf 3556941829) (lf 34638307680279) (lf 69825364451415) (lf 3277151)) (node (lf 119859250970779) (lf 4362584096) (lf 1892581) (lf 126454038577176)) (node (lf 11476983971) (lf 1794243) (lf 132507057660081) (lf 139650460008506)))) (node (node (node (node (lf 1204359) (lf 14228676692) (lf 1204359) (lf 1204359)) (lf 15369412773) (lf 1695823) (lf 8389615707)) (node (node (lf 1433759) (lf 138553901154406) (lf 1433759) (lf 1433759)) (lf 12819226795) (lf 123709622395033) (lf 3244303)) (node (lf 47832446984211) (lf 12752216234) (lf 53332622934048) (lf 12080701492)) (node (lf 10805829787) (lf 46734412161093) (lf 68726792478821) (lf 139649520484396))) (node (node (node (lf 10000375941) (lf 13893173320) (lf 10000375941) (lf 10000375941)) (lf 1450151) (lf 132506252353741) (lf 2089087)) (node (lf 11879587985) (lf 132504104607919) (lf 68725987057755) (lf 3326247)) (node (lf 1253401) (lf 69823216705591) (lf 9445746397716005126304) (lf 14228185172)) (node (lf 4362346521) (lf 1630279) (lf 139104396091597) (lf 139650057355316))) (node (node (node (lf 40133852209157) (lf 15302516836) (lf 40133852209157) (lf 40133852209157)) (lf 129205167022243) (lf 51132995624981) (lf 141304359002337)) (node (lf 1220629) (lf 3691405347) (lf 139103322218715) (lf 3244363)) (node (lf 972861642219094152) (lf 105015911309487) (lf 1892455) (lf 98966247473176)) (node (lf 864779649745617040) (lf 14564270279) (lf 140203907735787) (lf 12482797626))) (node (node (node (lf 9887797121270329483268) (lf 123159664394326) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1062946280693907596) (lf 122610110881991) (lf 3219847)) (node (lf 99516071190675) (lf 34088551858198) (lf 105785658228184424664121374) (lf 3244397)) (node (lf 6241394709) (lf 141300197744817) (lf 1974501) (lf 98967589650476)) (node (lf 55528357404707) (lf 1679437) (lf 1007715) (lf 12885549120)))) (node (node (node (node (lf 1597603) (lf 15033983072) (lf 1597603) (lf 1597603)) (lf 56628540137507) (lf 909391) (lf 8523833403)) (node (node (lf 3288473613) (lf 139654889193596) (lf 3288473613) (lf 3288473613)) (lf 16040583343) (lf 1794139) (lf 3211543)) (node (lf 84023517546408279781031942) (lf 104466155389082) (lf 123710025212113) (lf 12483354682)) (node (lf 10671579287) (lf 55530236715013) (lf 68726792429613) (lf 12080144436))) (node (node (node (lf 13221798021) (lf 125357748158536) (lf 13221798021) (lf 13221798021)) (lf 1450121) (lf 123709085524113) (lf 69827176546398)) (node (lf 1543675923) (lf 106114751766673) (lf 8389369947) (lf 3309873)) (node (lf 17593863946248) (lf 69823216672799) (lf 7181475939) (lf 15033491552)) (node (lf 6510092321) (lf 98531217821735768159698950) (lf 139104127393965) (lf 109963377180726))) (node (node (node (lf 84122371432581) (lf 1966287) (lf 84122371432581) (lf 84122371432581)) (lf 59926672416811) (lf 50583239802900) (lf 141304358772929)) (node (lf 3556941843) (lf 29140480991253) (lf 1135028616763703500) (lf 3178833)) (node (lf 3959676955) (lf 140200551866527) (lf 60480052543558) (lf 10201096216)) (node (lf 2617548835) (lf 876635) (lf 140203773485231) (lf 13893058618))) (node (node (node (lf 112161729912964) (lf 138552827412566) (lf 112161729912964) (lf 112161729912964)) (lf 3288719399) (lf 122060287959190) (lf 3285391)) (node (lf 117108257235077) (lf 104465886920854) (lf 123710025195679) (lf 3244399)) (node (lf 50579682525196) (lf 140750441922720) (lf 1925227) (lf 11543273516)) (node (lf 55528357404677) (lf 5436448781) (lf 811059) (lf 123158187999296))))) (node (node (node (node (node (lf 548869) (lf 139650862661696) (lf 548869) (lf 548869)) (lf 12148056227) (lf 14027432133) (lf 2072757)) (node (node (lf 9961593105864873607174) (lf 138553498501216) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 7449468967) (lf 119311441764505) (lf 3211529)) (node (lf 954862087049461892) (lf 104465886920854) (lf 140202699579551) (lf 3187075)) (node (lf 6375612447) (lf 565315) (lf 8255299691) (lf 116559775957036))) (node (node (node (lf 4630585349) (lf 1966147) (lf 4630585349) (lf 4630585349)) (lf 12282290339) (lf 1712209) (lf 8389607532)) (node (lf 5436088337) (lf 1369121227842879504) (lf 4501428942933745877018) (lf 3244315)) (node (lf 118208171548823) (lf 69823350956091) (lf 141302345490641) (lf 1105987)) (node (lf 14966841503) (lf 117111747322053) (lf 132507057873125) (lf 116560312827956))) (node (node (node (lf 319495) (lf 14227767375) (lf 319495) (lf 319495)) (lf 58827831877675) (lf 5839167571) (lf 140203773386943)) (node (lf 3422740499) (lf 16174686353) (lf 6510321741) (lf 3178821)) (node (lf 88520954929289) (lf 106115691405471) (lf 59930162520101) (lf 1966087)) (node (lf 106113677910169) (lf 44535120453701) (lf 1957999) (lf 123157516910646))) (node (node (node (lf 110511187435657) (lf 117661971955796) (lf 110511187435657) (lf 110511187435657)) (lf 486415151055323172) (lf 990910679573102740) (lf 1157564759124345056)) (node (lf 5704458261) (lf 3557064724) (lf 69825498701911) (lf 3162463)) (node (lf 120409073901723) (lf 1581121) (lf 15503777959) (lf 117657945423896)) (node (lf 6644097059) (lf 1925325) (lf 16175194321) (lf 126456320278586)))) (node (node (node (node (lf 1204357) (lf 1597519) (lf 1204357) (lf 1204357)) (lf 11611185285) (lf 15906611405) (lf 138553767657652)) (node (node (lf 1695889) (lf 138553766936676) (lf 1695889) (lf 1695889)) (lf 12819243183) (lf 123709622493385) (lf 3178765)) (node (lf 30238650343447) (lf 549473243359494170) (lf 1843297) (lf 11543085063)) (node (lf 4228112407) (lf 1614019) (lf 16040943787) (lf 126455380754476))) (node (node (node (lf 2508919334607006007301) (lf 17046683715) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 8486322024707295297670) (lf 12396576851988690042896) (lf 17249050861)) (node (lf 10805715081) (lf 132503030849709) (lf 122060556427418) (lf 3227943)) (node (lf 6715326495144419672198) (lf 69823350956079) (lf 9445746397716005191888) (lf 1105999)) (node (lf 6509830175) (lf 8412634141899923931268) (lf 139104396091621) (lf 126455917625396))) (node (node (node (lf 1368199) (lf 15033172047) (lf 1368199) (lf 1368199)) (lf 102815948431523) (lf 5839151123) (lf 1153061708313116862)) (node (lf 10403094675) (lf 3557187619) (lf 8389369941) (lf 3342663)) (node (lf 720660063086346376) (lf 140200686117047) (lf 55531914428452) (lf 17046683655)) (node (lf 123705863905425) (lf 40136872591368) (lf 13503516619794991923246) (lf 138550679928886))) (node (node (node (lf 3020038157) (lf 16107864148) (lf 3020038157) (lf 3020038157)) (lf 792728653582860428) (lf 51682885648406) (lf 3162371)) (node (lf 5704425477) (lf 30239992635415) (lf 52232909938719) (lf 3318163)) (node (lf 2214813717) (lf 35738289045536) (lf 1974503) (lf 16107372568)) (node (lf 93469629776035) (lf 1925315) (lf 17248952529) (lf 12885450816)))) (node (node (node (node (lf 1335431) (lf 14362001475) (lf 1335431) (lf 1335431)) (lf 15369281669) (lf 663631) (lf 8389615675)) (node (node (lf 1695903) (lf 139653412798566) (lf 1695903) (lf 1695903)) (lf 16040452267) (lf 1008925627905638600) (lf 3260687)) (node (lf 47832447049751) (lf 12752216218) (lf 53332622835744) (lf 12214255623)) (node (lf 10805829783) (lf 55530505183301) (lf 59930565189677) (lf 100067638165556))) (node (node (node (lf 11074117765) (lf 116561655005256) (lf 11074117765) (lf 11074117765)) (lf 1368201) (lf 123709085556881) (lf 69827243663455)) (node (lf 14027071633) (lf 12953460909) (lf 6510321755) (lf 3309867)) (node (lf 18143619768341) (lf 69823216705583) (lf 9445746397715736690848) (lf 14362001415)) (node (lf 6509830169) (lf 56630687899719) (lf 139104396091565) (lf 102266795671606))) (node (node (node (lf 40133852274697) (lf 15435874383) (lf 40133852274697) (lf 40133852274697)) (lf 1053937981860438178) (lf 46734814781461) (lf 141304359002305)) (node (lf 1677893651) (lf 3691405331) (lf 123709890928845) (lf 3260747)) (node (lf 972865490711134344) (lf 105015911309471) (lf 61029808365639) (lf 100065759117336)) (node (lf 1008894837821472912) (lf 14027399365) (lf 132507192090799) (lf 13087752250))) (node (node (node (lf 95117487743109) (lf 125358687682646) (lf 95117487743109) (lf 95117487743109)) (lf 1062946280693858444) (lf 122610110881943) (lf 3227907)) (node (lf 117108257235091) (lf 30239925518358) (lf 105785658223678075989245982) (lf 3309933)) (node (lf 17593931038732) (lf 141300197744801) (lf 1876169) (lf 100067101294636)) (node (lf 55528894275619) (lf 5436448837) (lf 1007699) (lf 13893107776)))) (node (node (node (node (lf 873787397950718084) (lf 15301640259) (lf 873787397950718084) (lf 873787397950718084)) (lf 56628540203047) (lf 1712335) (lf 8255266875)) (node (lf 2214731785) (lf 8781505959783715651750) (lf 6376104027) (lf 3227927)) (node (lf 87421443301523) (lf 1564735) (lf 141302345490653) (lf 12885426183)) (node (lf 12819095707) (lf 55531042086981) (lf 59930162339885) (lf 13087703092))) (node (node (node (lf 7231862348606289805445) (lf 126457259802696) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 96768164659336) (lf 132506252353681) (lf 69827176546366)) (node (lf 1812111379) (lf 132504104607917) (lf 53332555767885) (lf 3326257)) (node (lf 17593863929864) (lf 96111964126363120197550110) (lf 6778806307) (lf 15301640199)) (node (lf 35736342700049) (lf 7896134315035445444742) (lf 9298240007368016167116) (lf 12214460470))) (node (node (node (lf 9731907717) (lf 16912449615) (lf 9731907717) (lf 9731907717)) (lf 59926403964965) (lf 46734747664404) (lf 141304224686305)) (node (lf 5704425491) (lf 3557179428) (lf 1826911) (lf 3211601)) (node (lf 3959644179) (lf 140200551833775) (lf 60480052543526) (lf 13087473688)) (node (lf 2885984291) (lf 12175328519692063703106) (lf 9372026984762366017742) (lf 116560715481146))) (node (node (node (lf 139271) (lf 139652339056726) (lf 139271) (lf 139271)) (lf 4228259887) (lf 118761685827734) (lf 3293443)) (node (lf 117110136316053) (lf 12752183462) (lf 140202833862871) (lf 3285391)) (node (lf 1302559) (lf 1153027620231053472) (lf 7449976939) (lf 13087637548)) (node (lf 55528894275589) (lf 6241755205) (lf 679987) (lf 125357211287616))))) (node (node (node (node (node (lf 548899) (lf 13422362691) (lf 548899) (lf 548899)) (lf 15369281699) (lf 14832771277) (lf 1876181)) (node (node (lf 1187975) (lf 139653010145376) (lf 1187975) (lf 1187975)) (lf 7449600047) (lf 123709622509769) (lf 3227913)) (node (lf 1237015) (lf 1531963) (lf 8265145767599913156766) (lf 3219847)) (node (lf 2080595991) (lf 581699) (lf 7449960491) (lf 117659287601196))) (node (node (node (lf 2483200005) (lf 1966275) (lf 2483200005) (lf 2483200005)) (lf 12282355879) (lf 53331750395977) (lf 8389607516)) (node (lf 5436219409) (lf 1369129474381430800) (lf 14967087323) (lf 3277083)) (node (lf 118209782161559) (lf 35738356211759) (lf 123709890961617) (lf 13422362631)) (node (lf 1318945) (lf 117111478853765) (lf 139104396091627) (lf 117659824472116))) (node (node (node (lf 581639) (lf 14228774996) (lf 581639) (lf 581639)) (lf 10994736874783114616866) (lf 6107603027) (lf 140754603065566)) (node (lf 5570256915) (lf 132504104607889) (lf 8389402717) (lf 3227973)) (node (lf 119307817394327) (lf 140200686117051) (lf 59930162274341) (lf 1966215)) (node (lf 123705863954585) (lf 40136939708425) (lf 69826438324327) (lf 125356540198966))) (node (node (node (lf 13490135177) (lf 123159530176596) (lf 13490135177) (lf 13490135177)) (lf 486413501586505740) (lf 1761367) (lf 1157564759124345024)) (node (lf 29138736029701) (lf 12148048020) (lf 53332690001951) (lf 3211615)) (node (lf 120409073868947) (lf 35738356162593) (lf 130857387475110) (lf 123155503644696)) (node (lf 11208532131) (lf 1794255) (lf 17248952557) (lf 16107651130)))) (node (node (node (node (lf 1335429) (lf 1695939) (lf 1335429) (lf 1335429)) (lf 15369347237) (lf 14832738445) (lf 8523849851)) (node (node (lf 1302663) (lf 139653278580836) (lf 1302663) (lf 1302663)) (lf 16040468655) (lf 123709622493337) (lf 3162383)) (node (lf 47830836387863) (lf 549473243359428634) (lf 53332622934096) (lf 11543830572)) (node (lf 6375596055) (lf 1630403) (lf 130857723322538) (lf 16107536428))) (node (node (node (lf 10000343173) (lf 17047249022) (lf 10000343173) (lf 10000343173)) (lf 11879637157) (lf 12396644407632502292496) (lf 16980484317)) (node (lf 11879456905) (lf 12953460911) (lf 1810525) (lf 3260711)) (node (lf 7895918115861830975622) (lf 69823350956063) (lf 8302034753247350751392) (lf 1695879)) (node (lf 35736342749209) (lf 8412670170696942895236) (lf 132507057823949) (lf 16107601972))) (node (node (node (lf 1630343) (lf 15034081376) (lf 1630343) (lf 1630343)) (lf 129205167038635) (lf 102157552558725185994768402) (lf 140203706269886)) (node (lf 10403111059) (lf 3557187603) (lf 8389369933) (lf 3162443)) (node (lf 7969714099905612644488) (lf 140200686117039) (lf 59380406452260) (lf 17046757502)) (node (lf 123708011454617) (lf 43985364631560) (lf 13503584176538449985582) (lf 139650191573046))) (node (node (node (lf 3020005381) (lf 138552693194836) (lf 3020005381) (lf 3020005381)) (lf 1062946280693907620) (lf 47834259308566) (lf 3187075)) (node (lf 5704687637) (lf 34638307581975) (lf 69825364418591) (lf 3342687)) (node (lf 6241394715) (lf 35738289045536) (lf 1892553) (lf 138548666662936)) (node (lf 1351717) (lf 1925339) (lf 17248952497) (lf 13087801408)))) (node (node (node (node (lf 1335443) (lf 14362894422) (lf 1335443) (lf 1335443)) (lf 99517413499013) (lf 647239) (lf 8523833451)) (node (node (lf 927837191354318982) (lf 16913399932) (lf 927837191354318982) (lf 927837191354318982)) (lf 12819226791) (lf 977398781112287384) (lf 3293455)) (node (lf 84022336846697872777953286) (lf 104466155389082) (lf 53332488618016) (lf 12214919222)) (node (lf 12819112095) (lf 55531042054213) (lf 68726792478765) (lf 102266661453876))) (node (node (node (lf 11074183301) (lf 117661166649416) (lf 11074183301) (lf 11074183301)) (lf 1450149) (lf 132505178579089) (lf 69827243663423)) (node (lf 7674638256168252833928) (lf 11879686289) (lf 68725718605909) (lf 3178801)) (node (lf 17593863946260) (lf 69823216705567) (lf 9445746396616225063072) (lf 14362402902)) (node (lf 4362346513) (lf 98530627489893313900199942) (lf 132507057627309) (lf 105565330604086))) (node (node (node (lf 9739988966106397196292) (lf 15436734566) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 1053944579064422562) (lf 51132995510293) (lf 141304358904033)) (node (lf 29138736029715) (lf 3959840803) (lf 139103322218709) (lf 3293515)) (node (lf 972865490711117960) (lf 140200551866551) (lf 61029808365607) (lf 102264782405656)) (node (lf 1008911880453079184) (lf 14564335817) (lf 140203907735783) (lf 109963645616186))) (node (node (node (lf 112711552868493) (lf 126458199326806) (lf 112711552868493) (lf 112711552868493)) (lf 1433647) (lf 122060287959238) (lf 3252619)) (node (lf 117110136283283) (lf 34088551759894) (lf 123710025195735) (lf 3162479)) (node (lf 50579682574356) (lf 106115624206496) (lf 1974473) (lf 102266124582956)) (node (lf 29140078338053) (lf 6241787981) (lf 1007667) (lf 116561118134336)))) (node (node (node (node (lf 1089541) (lf 15302418532) (lf 1089541) (lf 1089541)) (lf 10846928735012479320070) (lf 1695943) (lf 8255135803)) (node (lf 3288473609) (lf 1450033) (lf 6241869907) (lf 3277079)) (node (lf 100615582834835) (lf 35738356244535) (lf 123710025179345) (lf 12886007872)) (node (lf 14966579355) (lf 55531042021381) (lf 68726792233005) (lf 109963242962996))) (node (node (node (lf 1105927) (lf 16107765832) (lf 1105927) (lf 1105927)) (lf 1400875) (lf 8265082710607389065360) (lf 69827176415294)) (node (lf 3422724115) (lf 132503030833297) (lf 68725987057749) (lf 3211583)) (node (lf 88520954929301) (lf 96114251522628260181950494) (lf 7181492323) (lf 15301927012)) (node (lf 53328528744465) (lf 8486430125394151096454) (lf 9298240007368016167084) (lf 13893025846))) (node (node (node (lf 110510650499205) (lf 16913129596) (lf 110510650499205) (lf 110510650499205)) (lf 26941055082509) (lf 50583239688212) (lf 141304224686273)) (node (lf 46732801122323) (lf 3557179412) (lf 53332690034775) (lf 3342673)) (node (lf 6107389979) (lf 140200551833759) (lf 56631426072614) (lf 109961363914776)) (node (lf 6644080675) (lf 1695949) (lf 8855513644349823500462) (lf 117660227125306))) (node (node (node (lf 253969) (lf 125359358771296) (lf 253969) (lf 253969)) (lf 7449485359) (lf 122060220711062) (lf 3326211)) (node (lf 117110136283269) (lf 12752183446) (lf 123710025162911) (lf 3309935)) (node (lf 2214846491) (lf 1153027620231053472) (lf 7315742819) (lf 109962706092076)) (node (lf 10773132750418740527108) (lf 7315497029) (lf 67076786634802) (lf 126456722931776))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 13423370312) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 99517413499043) (lf 14027432077) (lf 1876149)) (node (node (lf 1302673) (lf 126459138850916) (lf 1302673) (lf 1302673)) (lf 11879702699) (lf 123709622509721) (lf 3293449)) (node (lf 30238247673875) (lf 279255615845777434) (lf 9371954918371161129118) (lf 10200743943)) (node (lf 4228112411) (lf 680003) (lf 16040960235) (lf 123156845821996))) (node (node (node (lf 4630683653) (lf 16912449603) (lf 4630683653) (lf 4630683653)) (lf 15503646887) (lf 53331750395921) (lf 68727664902236)) (node (lf 10805715085) (lf 11879702701) (lf 14832853147) (lf 3178789)) (node (lf 118209782145171) (lf 35738356211743) (lf 123709890896033) (lf 13422878792)) (node (lf 2214846489) (lf 117111747289221) (lf 132507057873069) (lf 123157382692916))) (node (node (node (lf 1122439) (lf 14362001487) (lf 1122439) (lf 1122439)) (lf 96218878664867) (lf 5704933395) (lf 140754603065534)) (node (lf 3025491222364862709779) (lf 3691421747) (lf 68725718556749) (lf 3211591)) (node (lf 119307280507017) (lf 106115691372719) (lf 59380406698052) (lf 16912449543)) (node (lf 123708011454623) (lf 44535120437257) (lf 69826438324271) (lf 126456051843126))) (node (node (node (lf 7379382255801213173892) (lf 125358553464916) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 130304007577771) (lf 52232641470487) (lf 1157564759124213952)) (node (lf 46732801155093) (lf 1499191) (lf 69825498701855) (lf 3244383)) (node (lf 119857371898002) (lf 4362584112) (lf 16175128805) (lf 125354526933016)) (node (lf 11476967587) (lf 1925327) (lf 16175177937) (lf 138550948364346)))) (node (node (node (node (lf 1597573) (lf 14227767363) (lf 1597573) (lf 1597573)) (lf 12148056197) (lf 15906480269) (lf 8389615723)) (node (node (lf 1433735) (lf 16108011622) (lf 1433735) (lf 1433735)) (lf 11745452199) (lf 119311307448473) (lf 3211535)) (node (lf 47832447000599) (lf 549471593488007194) (lf 436900847076114464) (lf 12080021511)) (node (lf 6375858207) (lf 1613893) (lf 1941613) (lf 138550008840236))) (node (node (node (lf 11074084997) (lf 13422420040) (lf 11074084997) (lf 11074084997)) (lf 1368229) (lf 123709085556937) (lf 140754468831452)) (node (lf 14026940553) (lf 16174686383) (lf 53332555817045) (lf 3309863)) (node (lf 7896026205551422750854) (lf 34638576148511) (lf 9445746397716005191840) (lf 14227767303)) (node (lf 53330676293663) (lf 8412670172895966150788) (lf 132507057823917) (lf 138550545711156))) (node (node (node (lf 1122313) (lf 15301640271) (lf 1122313) (lf 1122313)) (lf 102816082649251) (lf 1744981) (lf 141304359002353)) (node (lf 84672462880915) (lf 3959873587) (lf 123709890978005) (lf 3195211)) (node (lf 972865490711134356) (lf 140200686117023) (lf 1876133) (lf 94568200896536)) (node (lf 123708011454609) (lf 43985364615176) (lf 132507192090855) (lf 105565599039546))) (node (node (node (lf 5167751181) (lf 139652204838996) (lf 5167751181) (lf 5167751181)) (lf 8707655931444491223180) (lf 51682885550102) (lf 3195139)) (node (lf 46732801122309) (lf 34088551858214) (lf 105784551419033653416149022) (lf 3178861)) (node (lf 6241345557) (lf 4362469408) (lf 16175112393) (lf 139648178307096)) (node (lf 29140078338083) (lf 1053962173398220994) (lf 9445818464107209818288) (lf 109964048269376)))) (node (node (node (node (lf 1597587) (lf 15033172035) (lf 1597587) (lf 1597587)) (lf 1368103) (lf 778319) (lf 8523833435)) (node (node (lf 1187857) (lf 17047617662) (lf 1187857) (lf 1187857)) (lf 16040452263) (lf 1008925627771322520) (lf 3326223)) (node (lf 84023517438318590189256710) (lf 12550750362) (lf 123710025212121) (lf 12482723847)) (node (lf 14966595743) (lf 46734143692805) (lf 68726792429645) (lf 105565196386356))) (node (node (node (lf 13221666949) (lf 123158724870216) (lf 13221666949) (lf 13221666949)) (lf 1351817) (lf 132506252353737) (lf 69826438225983)) (node (lf 1204243) (lf 16174686381) (lf 6241869909) (lf 3244337)) (node (lf 13745371906056) (lf 69823216672815) (lf 6913040483) (lf 15033171975)) (node (lf 6509830161) (lf 98531217785703672605851654) (lf 139104127590605) (lf 12214362166))) (node (node (node (lf 9740205138888510980100) (lf 1966159) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 1417261) (lf 50583239802948) (lf 141304358904001)) (node (lf 46730922074131) (lf 1482805) (lf 139103322218701) (lf 3342667)) (node (lf 1269787) (lf 140200551866543) (lf 61029808136231) (lf 105563317338136)) (node (lf 1335331) (lf 7969930299079227113608) (lf 140203907735727) (lf 12482895930))) (node (node (node (lf 112159850864772) (lf 16107880534) (lf 112159850864772) (lf 112159850864772)) (lf 3288719403) (lf 999917878962077846) (lf 3260675)) (node (lf 99516071190661) (lf 105015642742935) (lf 140202833862875) (lf 3211631)) (node (lf 50579682574348) (lf 140750441922736) (lf 131956832239816) (lf 105564659515436)) (node (lf 55528894341157) (lf 7315529805) (lf 811091) (lf 117660629778496)))) (node (node (node (node (lf 1409359877) (lf 15435874371) (lf 1409359877) (lf 1409359877)) (lf 10847144907794593103878) (lf 1827023) (lf 2072701)) (node (lf 5435957257) (lf 35737416622125) (lf 8255152219) (lf 3326231)) (node (lf 118207768879251) (lf 35738356244527) (lf 141302345490649) (lf 548871)) (node (lf 12819095703) (lf 97926090784102505085681668) (lf 13429720636300764741676) (lf 12080242740))) (node (node (node (lf 73735) (lf 138551887888456) (lf 73735) (lf 73735)) (lf 32438747504683) (lf 8855378520966094717072) (lf 69826371108926)) (node (lf 5570207763) (lf 12953460881) (lf 6510321749) (lf 3277119)) (node (lf 84122774184073) (lf 106115691405495) (lf 6913024035) (lf 15435874311)) (node (lf 53330676293657) (lf 8486466157489704943750) (lf 9298226494919463764140) (lf 116560447045686))) (node (node (node (lf 10268778629) (lf 17046683727) (lf 10268778629) (lf 10268778629)) (lf 59926672416805) (lf 121510599237829) (lf 141304224555201)) (node (lf 1677893637) (lf 29140413874196) (lf 69825498701915) (lf 3277139)) (node (lf 10404369013426501148690) (lf 7084410014100092207262) (lf 60480052314150) (lf 13892780056)) (node (lf 2886000675) (lf 1679555) (lf 16175194349) (lf 123157785346106))) (node (node (node (lf 253959) (lf 126458870415456) (lf 253959) (lf 253959)) (lf 7449468971) (lf 123709622509781) (lf 3350935)) (node (lf 810731505810817156) (lf 12282282134) (lf 140202833862815) (lf 3342703)) (node (lf 2214846487) (lf 140750441808032) (lf 8255283307) (lf 11543371820)) (node (lf 10773348923200854310916) (lf 7315628109) (lf 2072805) (lf 16107700288))))))
set_option maxRecDepth 524288 in
private def p2313460 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc741b449f181da275e4eb82dc805f070c01749ef8c2627b626286248daf1b5c1ed49e9858e0bca489c2ff05fa0a54489402f834a013c3b7802f01a204ea017c9470e9a02ac0278067005e27a43b781a513cd27ae2f2866293d30b943d849e781c204ea4f2c0e70275278e29e853f115d278625e845893bf17cc22c49dd858e0b6a4edc10b020e22ea4dbc395136d276616f89d78bf611624eac10f05e1274e1d9855c85530ae4154809493a306cc28a468f8d1e020a4e7c5370ab1273618d837c939710ac04186d90e061a324e4c2cf063a0bba4e3c5751081271611382fa938706e41b749c1888611624dfc65d112d26f64cc888c93770c6c17e49b9824e0bfa368c6d107b526de29b8546936b049423d49b3837e04d24d8c0ed135f12fc4d449ad8a9617dc22d49ab872a24224d4c39508b9269e18d82fa934b15cc44649a3824a0bf24d0c0e708b5267e07382de933b15c4446499b8b62225a4ccc571112d050e0a1823a932f251c420442f892210ba369c22305f519e61ed86790da5265614781e904a915fe0e2857e9327049417f49918082010c179498f8c1a250a4c6c5490be2188a4c5c0e705c5262619f8312930f032c4c2c4a702cd260e0e482bf06f92606041833d0d7f1a4c37d86be832f065c4bfc0b1012925f633081cd0a6925ee0d2836892f30ca41b342af855e0252158c2c505620252366c43b0a650a36058828d012919b633686cd07b525de29b854892eb1c143374973877e15b41dd4971862612a4326496f8c1a188a4b6c57b0b02151a4b5c19d0952141a4b4c44308d5259e1e5809f07912596073896385ba17ec22d49618c320c224afc5f50c79257619882f092470734491495b8b8a18e24acc5f50c492556124895492af1b3c1ed495586a20c424a9c35706b202524a8c5751101253e328894d89f619224a5c4bd08b9252618d8312928f15d444b492d891e24b233fc69f07b619fc36b494585920b821a1c3410685250e271863c926706441898317032a24ca4a0c35505f924fe112835105f110be2178534927b10dc248853492770d341a7809492730cfc17e4937844a025249ac24b04d924ce148809492630d7417e492f8baa191a496c491091221944848870925715d43a249298c1a166431149278c261892492c5f30c49248e32f837e9243245c3f7491f84460bfa48ec34b0c8d246e16382de881f09ac136840f00ed0d0e1a1809492230894488491984460be248bc5750ffd24561458913832a0252488c34705f1243e2ba878c921b0ab404a490b868a0c4a484c44308b51a8638286a0920f0acc104823a920b241415982b70ffd24163bb82c10f19240e24780f302a1240625f845c91ff13e425548119022006a47ec5370a9523ee39888450129228e403872711451f4e3e98719003523e62ba886a91ef1fec0e6887c91eb1e74479c5750f5923c624888ef839a054a476c575111123ae301860910d923a646e88388d5b1bec35648e7833a059a472c3310c79238e04183db0d1e1c1436748e1897e237e0dc851091bb15c441e48db8332033409548bf89c61442338c4cb0c4915fe0e5809482f705ec2bf883f0c8a22fc3dc86710c91233622188c389961162455c08300ae1a3438186808ce3175439388310bae0c6c33887ef069e0d1404a87d5058a0b3c1778217115602ac1bf48ab907608ec104877d03da084441c88a78a6e2332338c5c30baa20ec2b888390a6e15642ad821b0ce217d44614671863620bc402872505e219c4455836906ce0ed40bf80a10d971b2c34bc0830cfe1a5a338c31b105e1c94178836902fe229a0bdc57f107e19142ea883b117e175c2e1879d0c921ee416382db06361ee41638727106205ec3ea8359012a025c16e80250ce105ee18d87b9058e1c9c418817b05ba0d3c0128095012e19c641788050e4a0bc417780b904360864003866f0ae219c441c868f0d8e14dc041855902260ed246cc4c50a21235e0f682da91ab07dc16d48d383d208aa468c1c7039e02520bdc31b0c260c143dc82c7105e1c943f7835f02f6229c184862304b20d9a467c38f08b522fe2bf883f117e1922466c5990a91232e16482dc919309cc13881e704a9231e0df8368918b10ec29848bf86aa1f5430988bf0f3a230e31284cb0c1220ca460c1b106d122fe309831b05920c2c16e816f0c4915fe30086030c9220cc3ce857f0f720d54377c7d50ceb0b24339c0ed05b915fe32486030f3a17fc41c86450baa20ec18d860110661c9c4188807077a175c163857f106a22c423e457f858e14dc18d861f100a1c9422182f105de17f4088811304360864339857f0cea03b416f467583ee07ec2a2800708ae19ac1ff866d0dde1682339c727106220bc40287250a92151c0fd839b000e19bc33986710cea1a3c3688083012e02541ac87d50c3618741ed48bd83720da245dc007010619bc382868e91730b2416387d506aa1ee245bc0070cea19ca45ac2c905b522ce16382dc9163041417848af800e0f6c33987010da122b60e4837e89b30fb426c48ab8b3214dc2a485470c4618a40fc81f10bea183c30883fb05e20f6c08886d70cfb001c33f867c9153184c31148a785de0d9c1b4821b0142229604182a30d1a1c0c35a48a38406083c00d43eb87d6006a450c10f08d9227e08984e5064e227623585fb05e1226e25984dd0a21) (q (ReplayFast.packedGroup 6 0xda24dfc653137d2b8637284ee95bf111424d845895bb138c08c4adb8d7e046256cc181030618f256bc419082e18e256ac387071217f2565c61909ce2b2a569c21505c92b46191863c959f0d24158469f8d3e10aa566c445095e1162565c3350c791a7e34f86dc900f003c4034ac986462302563c37f06f20d241544aa78fe62a9a09bc041007e04da562c32b065a19ea561c42b0cda1b62560c6190646250a554c7a11551161e2c385dc957f038c55ec4bf08b12aee30c8942956310a42128ab0957319ec36483b6956f14dc2ae4ab5872a26b254fc00f153d2ace2d9862e9563137c27388e2818f111c08380c6955f1e043c685b11543003c5504aad802e1c02555c44708b12aa600c8017001e1c82553c019002e003c3984aa58c360c22551c58501061bf42e546b38b0a091600386b304892a8600b80190de92a7e00c80170fa5201e00c8806953b136c28846cb89b6192211fc23f11750ee620a86cb07712a6e40b884b0e6e22ea54cc5350c8214b254bc24b0402088c0f54a9581e6047408d814b127e018404a4973867e255e1598374926729ac00b48ff88c6234e0658312905b0b2c16688b690530d54188482580b602d2410c163099e23fa33cc4df09c61b5c33c86910cfa207629d85fc8237046c0b080ce903318a431184b9099a183c3684815858e0bc2408c2c705dd20360b283e890172114125824d001e201e00b870c83ff27f445b86a70da2165c0ff47ed811a24ca00dc74500351e6e39c87ec8ef71d243cd475b8e121d6a398c71d0ef51c8638887208e1b1cc440847058e6a1c12381c7410e051c0639e87008df71d3437d46f58e1a1bd2375c7270dd51cb620e89728dc31cac37046c1807a1b021c6c04d07190e0639183808dc7012c46943bf883a0efa1ddc41d07750ef620e83bc87df1cb437143b9882a0ee21dbc415076d0ed620a83b487730e141dc43b7870a0eda1dac3850769006600c83ee801f003c1f74017802e0fba00dc82500351fb640c801a8f3720a400d475b8eb6006a3bdc7ed00351c863cd801a8e0b205400d47039042006a380c81d00351bee416801a8deb1dec00d46eb900e006a371c80d00351b86405801a8d831c8400d43e987d2006a1c6c38d00350e061c0801a87bf0f7c00d438b8716006a35dc6c10d751ac636086b08d3f1b0434f46898d821a221edc6eb07b5020e3758082800f1bac00346878dd61a1a33bc6fb0ced1aae38086aa8d371c0434d46c98e021b2236fc70512ad19be382866e8d1b1c0c34646d58e061bd234ac7030dc51136370844c8d231b7c22643db8daa0f6a041c69501051a3634680828cf71a4404140078cf6001a33bc677000d276e02089da8d9f106436749e38712278a499c093126522ae01f88aa92e70e344b9495d859e257210ec043043904560208114843f010c10f444d870e11322e6c4190b9910ae209842a87430e0c1d045cb8832172a279c41709e513be20b84ee89e3105c278439f87060e7a02bc03f00ad015601f8054877301141dc43b7808a0eda1dac045076910b6209842c8233010408c41178082045a549c3550c990a36210828c832f107c0cb4067808e019a21fc41b087d10f620d843c8883106c220412d809204b2097c049025d04ae024812a91a70a3c46945dd88421772115c04b0455141e20f850687530e2c1d443ab87160eaa1d6c38b0759176e21085da8a13107c2844505883e14121dfc38d077d0eee1c683ba877b0e341de4a05852628124b5c41f12d5236e02488da952314dc2ad4a8f93be18924bac4cb14251a4e34980828d7f001c4ba869886771afc19d466f8cde001a546c05b04752a2e2e1855a93b312f44ec491581622452544c0e705b92a1e2fc8548950b18343104a83824e0bf2540c4cb141119ae00381ff0cd61c0c3534a71899629c253fc4fb14fb10dc242852a85570af4155809494f7092c1884a79887214b2367c3db0b961b3c38286f694ef01845148155081a00c403c4a7582520bf2539c40b081a09c2538c0ed141129be092847694db012402582f8941f1f645074a6b849a0c42534c5d10c8d299e202840b0bdd299607389d894c7161c3234a6180c2052a52fc167062529761a2864a94b713b427488e294b31e2452bc5710f19295628683c308d1294e39a84db08ed291e32c8a4694a312b44f84a4f820a053a35fc6bf01051a4e37d8692949b0bb42364a4b84920c52253c4a7062529262da85ee875f0e2c1d74a47868a0dea522c5d10b4e17ba521c0ed11652906221845688a717dc229854a947f047c23c493785fa0bec0908936947b089417d4a3b806a040a51cc19f012928de2528474946b0d241a38094921b0afc4864a3386b60d7404a4a31824a054a517c443076611b2516c82507dd28ae2b885be9453018405a4a2781da2702512c5750fdd288e1a58376944316643144a1f8c4a28762f984569437110c2364a198b32222250bc2bf06fd28562b8887c942718343124a11895a275a507c719012928363fd8a0b8ae21ffa504c95905b9281e08284db08f128162c5825294070804125826a9403112426e846893ff183431e49fd8e0619ac00346c58e021b124fdc10508d91a16380868493eb0acc1bb402f832206540c981a5005e27d24fcc6030f6127d640189f506d127de076886e93eb27d417e87cc93eb0c744a487e893e7) (ReplayFast.packedGroup 6 0xe644574c0989c6250c2f98468833f0bfc0cf82fa980f183431c4c0586aa191a5acc1ed16b1300e024804b05fd3006112835b05f52ffe06482fc963f2c7c2364bfd844e0bfa5fdc1ef116d04b6066812c97f3077c10e4bf78656172431d4bf5897e14425f9c203041e1bea5f8c6bb0dad2fbe19f837697db0d345f5c5d70c8d2fa6273863c97cf108420f864497cb07041b2830903b609dc45d412d833204b25f1c0e500a204ea5f0c4f70c9108a611482fe805b053c01681528ac7158c1de4bdf81da03843b04bdd8c1a27b25edc3b309c615642f8863892ff06444bf4bd993be1882511c65714452f5e30785910c452f560fb8b7697a7116c2fb8546975b0b1c46a4b1b8966137c28846918da21a4430a85fc8faf14e458d40078fae1f9c00387df17a612fc5d6430182420c025e9c9f10fb61f5c5e14bd1823a240a5e7c125090611ea5e6c0d105c11f5e00387df098a1c5c3e887d70c5218944ac86110b22166416d8bcb941207cc0fd80d903fd2f2626280e114112dc61ca84cb143d001e38b87d10fae001c3f38bc703e607ec5b882dd01b222dc40c85970b221b445c5c4b917152dc62fa8959105a2dc25e3c2e305b6036407485f50596256445b8b718c4612e42668b7096d307dc2cc892385b617d43114007800e2da43aa4007800e1f3c491877503ee0b8c0768bad8c021f6a491c2b312452da607082e303ee07cc0fd87750c021f6c5d687d90e2e1f443eb84ad09ae134422c845d153e111c222839b16d12eb60038bad0f9d2f162e8891c93fb27f4361839e974712fc4f840079746001a5d2c09d13011516090815280fb05540c98150800f15140038ba50e2e1f4416d82e30a960b2c16680d101da0384074838f116e1f6c3aa87170fae01f43ef81b906d21c642628bc38c021f9a38cc27b0a2a1444052818f0cf515160038ba513861f7c16d82e30a96034407680e1071e1f6c3aa807d891a118c25684d512b21f9a003c7d5174a1c640f981fb177615441de8bc10fb6001c4e187df0e2e1f443eb836f06ce06a40d881b50eaa123403e87b3136a1f741d985590aba0a1410e86ab0cf501f6163807d05ba036445b407d86de0d9c0d481b5064a19ea003cbc10fb607ec0f98ba50e2e1f443eb807d01b2001c45b86b91786029404e83cf0a8a180440c87e697872e945de8bb080fb2ef40fd82dd059a20b435186b7176201f40da809902e605e4250815e978303b45dfc39512c52ef613e82790ab52eee3f1856b0fc924be327892e974b1f9429b8ba4977307cc0fd882d0cde2ede06c82dc976b0b6c2fc854a976707cc45b4bb183ee0a8a5d7c0ed13550956139826b0b4e09525d6c65f15661f925d5c34b06f20ddc5ba828c96fb2df43114ba98baa19140d18646974f027c04d8512974b15ac3f14ba38aea1f924b2c39512c92e860f78b78973b076416d46b5864a0c9c34b868d0d6a2e7425884c10dae0a8c5cfc60f0b2a188a5cec68d0d6a1894314860f0c22238c2ce82a297371b440ec88b6973306fc1b74925897a24944f04b97876611ba5cac6e509e12e4e25884c10dbd2e462fd846c971f043c09c4b8d89622e2e30886249713189431183ff09621b425c3c1a506e92e161b3836f169a0c940e088e2970707041b7412f834204ba5c0c1a502952dfe27284dd11c52cd626d8b3496fb17c42a34b7b85c60b6c072882c96f31a3c33d866f105a035416e4b77950e0b6a5bac19305f92dce5b1854696e316443684561842e15825b7c0b307ad2db61958b6b865a238a5b4c579115d2d9e0d988d88abf085c2af4b65817204525b1c5f10c412d8627184e513012d7e2ea8564825711ec23a81a1019204aa5adc61516b52d76221846896b7185c4714b59853a08ea5abc5f70ab12d5608789d50bf611aa5a9c3b30ab12d460d98134966b2cd43224b4f8f66184c3e54b4d864e2d2e0d78368969303440d28154968b0a3c5a24b4783f60b7a5a2c1e904a50abe16182ae96870b1c19482f096830e3c1eb4b3f832604aa59ec0e105b92cee2fa863a9673112422588ae94931b44275867a886b043408488ba85a30b44169866e857b0af421a8a48966f13ec23a4a698caa0d5453445d98bb2191a59ac5c30ab12cce15d837a9663138c31c4b2f85760dfa596c5470bee115a595c4b50c4916062c085fc965312f43124b27888e116a2e9c5d30bdd05f6190817d06d1207616a881c964b184c338417d82fa0c2a591c27d0d9d2c8629c8546865f0b3c085832e963f17dc2ae4b1d8ba2191258dc6d10a7622da58cc3310c752c5e2cf8b1587b61bca589c44508ad171e2e3863a962306ec1b74b0f911221f432a888c83bb07742fe4b0d86960bf2585c3870706115a584c9910e25233e06888ce960f213c40d873b11c52b3e1bf8acf06f12c160dd867a960706b41b44b018c0e222a197c32f05e12bfe42e8019001e005c3bd4aad89b618f2403c845100d16de2db8aac95fb2a9c2d887fe95f716cc2dc8a2c8b6f16ac2db8a2d90b228b2556c88910a216c400c800f15592be610b855a95ef041417e4af5831604d2579c2c9061512be257851095e3010401f813895df2bbc44b865b11092bbe328864f11012bb61fa83f308b92bae20984170a252ba61fe845c95cf11641fd845a95bf197c32e8880894711140ae84b715be128a572c3870706116a571c1ad0642))) (q (ReplayFast.packedGroup 6 0x17b60f981fe87eb14441fa85128b5f0c8c1b4456f820a0bfa2a7c31d06cd1156076845888430ecc234441f83b222ea20ec4cd0c51106e27189688823317417143ef89c6238207ac10508dd022e08e82fe80cf019c42e808b0c02211407a84ad0c0627c43d040f58b5e216432d862e8117019c42e87f301ea022c3de884d10b222f420f842106360ca4430864f0c950f9e18e88bc87bb0ca445e408b90ba0fbc3d083dd01150f9607082e287bb213463c8601020a0494422875f0127039c4d9408b811621644268c6710c22124049885918ce218427181ed0a9e1804428884512d204144dd84e31286257c2f882df08aa152a049c84d1092138c46f408b87ce0f941ee8859109a319c4308411153e0b9c2d7841d1092138c04585ed0c5e17fc30084ad10a22114288850d148227042218969155607040d7839507361a7c5b2408b8b5e0f94049808b07ba09cc03b800b0835159e05288e2883b107c20e8c1307ca024c20dc8bd0636297a208c8090e5210441648acb116a232c1918619061600941b3836901762f921f7c60310b903d63f9806710ba21643c08a5d109a2024394841107ca0f9c20f83dd084203d43de857110a207dc16d82e3116a17d42fc8a87153e152c2cd85931526009c430882d0da2137c31e8ac501fb0a845c140f593ba07dc637406780ce1e8407a878110b22da463740f58fe6019c3d0885904ae03f41f780f5083603a4171441b83f631ba07ac41b10c225bc1ff88590a16202439480f505ba20b45c586e70c1a2024208856681eb03d4076884481eb106c430896f01ea1ef4285825717160ffc306885910121ca4208856f05b620b437385678da215ec2b3863b0c720cb4277456f87fe21644048729083a1044070875f179e21242b38b1701b207cc45743ef80ce1e8412b8c6b01fb107c2108a090c52189450989590c22183c63a886105b61ef407e831b0c9903f601288090e521044408881503b202e40ff40f590121ca42088b8b08362184306832912f218ec4b78a1306d215ec13e83ff15b2028447140678fb2216442685af01160f742b8857510a220c42b78861190224a43c0820905ca2dc442280fb01fa03d4033807707de08ec0f4826e8adf216432a8be68acf15f42bd859110a215bc2b3883116a6215220dc5af10b2106c20f84210caa17bc325829d06360d9a3ecc7f319061f62644c1c10d2d1f6642c88610ae215ac2ba885110aa20c43ec87bd0a6e2024394841117ae2d3464484b109822e1436b86df177a1b9437b86970b9a070405285590a260ecc2794c89969a2f5c29b88090e52104431486251822165c30888e3177a2e12643c4bd190b0e5450f47d9883e108454989ef0fb1320e28587f30c3e0d8c2d788590836108431886670bde32062b882b710a224a43c047f38b5e216420d84210fe60b042f786570cc21974430884d17ba217263fc0d103da0b9263ec20b006209ca63dc20905c931e620e841f08f931de241847498eb0f941f3841f07ba1084309860d153e2a4c4304c7385421ad2638c2a111c531be2b8885098db0b1c19482ee98d31b7c14f82a10d1d319e3278be68b5f21641f283e70b5e2abc2db8c690b1e28ac52ec6030f4128ae0fb89768b5f21641f383dd1456217442c85af10a2319c636858f0bca31c43de8a5d0fe614dc12b88591012104420f84210aea20c42a383930c4625bc5eb85f50c22218436b864b0d760c6c177836906ce09e405082a294bb163c2f28c6f083e108452e4c71883e10845498c6f92de2182636c8550ad62162635c4c51099319e633885c98d315ac42a4c5f859e317a633c7d90c263162632c19f06a20252503ca070c791afe35f8b6498c70b1c4ea4c6183620dba62fc33105dd3176074882c9557039c22c40d781ae2aaa62dc345062131662c7862298af0b2418782db04b6188a62ac4db063627fa629c1f510592f4e1ca8bd298a307dc1714c4f85820dd2626c2c106f5312e2e8864a989318f41428638988f020c37e4c4586fe0de4162893a988716643134c418ae21f1261fc20f05c928e62c48310815b011c1bf8379051602b451c4c3d8d261a7408c4c3b911a0ca43e24c39833e0bec0f5829106c130de2da85a715fd30d612685a70b9e1632619c589063119e656a86789863038c4614a9580222a52063c0d7018d170625e8a128b7b16f41f185c08cf3105c33c471995d61c62605c38318152ac620b8ab096c3105c5b04b7f882e2dfa21ac0410869292620b8a4894b7105c52d44a38c3a128a4fec38313f92ce61c38b389227300c489402f815600ba5f6c35d16e92cae3088b2a85a70b2459e40c785a6031a546c2b515192bee32b8bec877301141dc4aaf8b522aba3f6c0870fd916a62d48afa985f19745594aa18f022a8254fc7d9153d046e079811a8ac7012c2b1472d809a1cb21dfc04d077d0ef602683bc985b0d9c1b7831f038219ea21fc861001e10fa615c249062130a62528508984f14dc1ca854a984b03440a84c23849a0c5a017c02f03a930860878b50983f0ecc4204c1d899e134c00c4c1b873207ec2a5443f90c2006400b86fa8807100c21f4b5796ae11b260cc33f05f52a361058a8c87a311f41e88478877701341dd4c17946a29d404a4351844a0d4417d4c1581c626ba609c12708f9304621481c10a29303e2148512981b14dc4e94c0b8726) (q (ReplayFast.packedGroup 6 0x13a42768abd0abe0da41b381a5036a052c02783cd07960fcc01489e30aba2ef40ec8a9a8abf0c6c31b855f05f12af65db82e305b603a42fa85f905962fdc2ae867f8cde1aa410e43978e721cdc425887f0906122443283bd106e19fc06888cb0fbe24fc4d18353012a0c6c04b8ccd08b2116c5738397176e12dc1b4836705ba278c0d48bbd05962a6a33fc91f12d61e6c02f814b034a336222ac4550cfe2af408281250fee138c5b586090fe92af633f845519621fdc649848f0fea110c5fa80d115792fd624787f500ca138c5fa814a996328d4241848905fa1fd41de87ef063612fc6668457072a181c3fd467f88aa19fc0828125023a0504649848f1812106c1728c978406083c3864c0985ca301e101820f0e0919fe22a8c070cfe3024271848f10c612fc3018a1310f13026247860311c23312603c4550cfe324a5edc217181919fe51a848309120bf41de8cc7063619fc4348833101e1cbc4218cc1098a2e5e301886c8cff19fc31e860d0c06224233fc6030c7e10644ff88270e8e20fc25f8cc088ab28d433f845509b6138c3fb812509120ef423e44558cfe28d43fe8455020a04943fb8b6b0fea123c5cb87ee96d725a43fb44558cfe1e5c51a87fd08aa1fdc5b587f5091e1fbc1d9886188d217cc2fb863d10c215725b5cca90fed115624187f519ae28d424483bd199a12fc22a4ad183ea22da33fccb1146a3374670867f020a04942b384e30d372f7443c467f99ba28d466d849319be030e17381310cfe159c0618bdd1121030e49f82e702622dac6048cc3193e2f6c061869b15a2034416e85f50bf62cc456b84690b8a0ecc5c4883e95a326ec669467f99c62b4466a8cc3192e327c4b78a130c1a301c06183ff09622b5c2e2867e97f715c43d645678ace1eac39f881f10a620ec43a81b9176e0dbc2358c9f06d206dc2fd832b158a020c16e82db0d7203a45fd82a28acf330c5ed8cbb08d611bc2f98449082a18f431c8bf703720cb42e2836f0a260fd42b34bdb906a06e40db8c9f06d20cac5ed4ce395a2338c31e83230faa2e5c3ee4ce38be6186423587dc99bb32c466e8ce1891e23e24adc32b014a2d6c4ad88e299bf138c26f841719b621d43d28733102620d40dc8bb706d20c6c195863705f2085c2ad85f90a7a0b7455880e90a2a130c4f14cdd99b618042494c0999860b9c0988011016e1fcc08d81a5012a2bac04b851307ea0da4196832b17b632ec34b8ac50dba1a6c2158115172d2f6e1fa8aeb0e662d6c34b8b1b0c72171436b4b6b8e1e1e643cf879d0f4a0ecc0dc8bdb0b8a17246048a01036e0fd45b54cd3970224fc023805f00c202541a989190dd6334c3824cdb837233661b48cd78636268a66ac79515821e92669c3b318113346082896897eb06945fa4ccf8aea21da658ccb10912113c1f78cb89963113c51a8cb101a2124c09282fd06360ef455e8ccd8be62ab423e4b8197020da2664c5f10c66156a658c44f0926049417f8223146a0ef44b58cb100be052c0d28cc899972e8c3d54cc9897e1444663c4db08f92b463f1861915a133165ee886c99870e141c3881309c611a2660cc110a22143431e863f035e10942e48b5a997f1a7408a4cbd88361e1265dc041008a11ba65cc7a51746218a65bc2a106dd2c8e0238b22996b16c45544cb38d362b12658c72117461c32657c299159d32b607880f70e6132ae3098b28995312fc5134ca78fee138c113856f981e17cc2b7846a946b28d45558ca5844e06e44d3c9a706d1328e00387e0981f089c4d38942836f06dc6074ca1835206d433d4bb7859a2eda64fc32d1695030e5b2811501860b7264ec4e316b92ae620a8ab8993701040228a1b0e65326616681148823104416d4c9790f22b043f34c95835e1442649c6090925324662486cf0c7125ae09380cf12d6304a61cc227040630e2647c655111d32360928483179e0ef4032890302a203e448f8702991715ac3b54c838796259c02a4c5d801e006462e4c818a06192263cc5010c9931d611382f898df01840a94c6b8392070c04a4c67824a24e2632c31b06d1317600b875a988b053c0aa812300c2025260ec725100a20bc41c8bb30cf5305e007801700321c025f3c12306bd2f9604a87a114e92eae60187a10e512e0e18d85c309b6192a02cc05902a92c8e0318094805b017c01681510f7a00d411d42338466054a57ec57b164510fe27a843e959f1cb42b24851899e2142486c65312192b1e43f8aab8ad6220254fc571111d2a562b88886950f15ac43b4a5d8ffa28d62b587fe90a3134c23f8851001e005c1c684749467003c00b80190e0926ce00b8019001e1c0a4bfc6510caa22524bcc3a508c5254e00c86ea92771ffc2d28afc926f0124026847a92671e8432486470a0624562eb809492270ef423a490d97562472468c0d1026922ee13d8b7890c3085c18d82f890bb2284279406780ce3192056c06701592166033890c90ab019c622485180ce3072426c06712fd21260338c16855f019c157484580ce2b3a418c067158d003e033800e802f019c00b480980ce24ca3f9c06715290aa603382a88033019c00c47d980ce28d23dec06712291e860338a328f03019c4a9475f80ce24ea394c067126d0aae03382aa8dcf019c48942b180ce0ac22bfc0670afd1a7e03388d08687019c1a1409580ce02521d3c3a708c5) (ReplayFast.packedGroup 6 0x1044349868d0d4a1a2c0af817502ee03a41fc825d00e12c563008b1499270a741b34b15962a00bc61c83dd0acd32262e082e498732f743e54c2581a20b92607c05f02a12c5658a8c0f07ba1fd2607cc0f17462daa607c3dd162930262738c9497eb037416e4bf383820db45cdc0a50a292e4e0778b4696d7180c3cb4b2781ba2c9a5a4c419082e18fa2b4c5710ad2223a59dc78b0ad61e3258ac02f0f7e2e8c573c6030f252b4e5038814957b209c3068ad495630c445588316884f172c36786ff084e1a5a4bdc3f712f52ac60cd8166955703dc5694123824611da527c5a5100d27c62d28aae921312f448449cb84f209f459d82ee926b081c49a49a785420db24bdcb150b41251e0d78c8885eb010402182f4842b085438649098bfe200222ac0a108a91ce655883c8895f1e241ca877c818717f431a855a805f030c4018885037200bc11389a6805f030c401802f110a251c44981b910820ef45e7887b06d20c6c30282fb17b622321f7cb9f0c4a2e4c347402f818600bc4374099984e2232017c0c3100622143a6809912121ec40dc84bf0e72017c0308065005e21041f7851109b612bc43d84430766116450d80d1149d1ce606189090f62026434d8885097e1ce443d844312f6034422c497b818624243d880990d362fcc17243ef9126089c03382ff18720fba484c0c30adf2e8c44244af824a11e21f7c11d0df5030e1f787f9018602642578c93194d12be1f78c0f0ff10fbe0618099095e011c030860907de324c1138729033e32bc04a43ef895e0184061809907de03c408e86e7029d0fbe04c84af00ca0ef44da804f0186181c1f7887f10ca20dc438887d07660e541e543ef80ca15bc27183ef10d22184419456f80be1c1448f813f181112be06180990c1212bc601856d0ad622041138c9305fe041417d869b0ad218242b78863106a301c439823b0f7a05542e0c0d1135d12be25780c30aea220443585c10c06225239cc125146a26d448f8bf48abf15c443944af877a0264061869b136a12bc43f8865106e21c41d98a1b020a054448f8738895f02641de89b51806030c257855f111e32c441e469b81e204740a844af8ae212bc443887510d220ec271839512d224240828c24895f15c4257855f09c61a6c47088328d3725ec07889cb02423034157869a93972f6c17f497b80fa0544157811d181a1a6e10b823b03da309c64b455f8c061a6a257ccc110e5030e0618aab01861e9c257855f1105254607980f90f35157e3fc809912ea21944a8887f0e6e205c4258837077a157c5e78870895f030c3d3887f0ff21cdc40b884b05ce12bc30088648abf2edc17383b310c22af4274855f009e0f2c1e683f30052278c2ac855d0b8a2e6a2afc8610766157c082846d16ae17ec31b82dd16920da22afc55f12f6054a257cbb701da27c416e82e3099212dc2fa85f90bf60b2c5fb845b00522b9a061c4af0186159e5ee880081873294257809919a62dac34d84e31396019406181050acd272e34d84e3198a32ec45e832b065a336408281210ace11ac23783c10bf6105416e80d102aa06940ea851307ea025c4e54cd9937622f2669c099024a28d44da891f077a01945b58903920603e41c64b6b96d633165ee87ae96d72e8c66244af813212bc38e8c0f16d6329a607c7fd181e1fdc27188611241303e3fe8099136a0ef4092809905fe085c4da8a87876215cc55b87fa8adf138c23585f3181d12be04c84af18062dac1138a8709c615ba5b5c227024a26d44dc8c75123e00b41c644af8bfe180404c8cd3095e2dac29b8125136a0bfc1d882170ab9335e0238150997325a423783b3106512be65c84e316d603d465d8cc3082a12ba66ac39503ee26b2669c7a91746219a663c31b1179330641c8cb189c621861d980f581ea2182649c125146a11ec1148c3f81e22fd607b838c96d7332c4344a35824a05440a780ab0dcd25ae271846a92b70b2c46bc3fd13f912be0dc84e306de327c1b4851307ea226c4ad4455814a144a0a3c4df095d026604c8a35100611540a387b1128e324a35fc6f70b99051e04c8803110a28d422a887b112625ac437848f10821afc449886f091e21041d981050242051c23685fb0bee157410b88d70e9a08ec15788968d7f0ecc415874b05ce04c40dc8bb706d20c6c17c82170aba17e42fb853f05ba11a423680e909ca1afa5acc44b017211b24b5c099100628d422a844f128e124a496c20104760a9c15a809488ab22140928483091221bc1de8cc711c10e5e112823a8133115404c8397024a18244a88492872f115451a809912a20ef4649891f072e03c439cc0f70f350e5e4b58c3f0f3505265b8887c813311543fc8737102e212c51a887f05ce1e9c0a48105024a04840a38871072e123c432896909d213b40768bb711960b74171892d0bea0b2c0148bf7116e2a6c3518ca102be0dbc04c8172872f21c43fc87a70e721cdc40b8837076611b42fb855d1102085c157823b03da2af20a4c87f072e25440a44ae7916e19bc36886a90b8a08742ad414995ce05244388737102e0b9c41b8493076603e407988610f36157c55e822316b20d9a573c8710e6e205c4258b6b091e0194432814b0886069407689f106d224b416e82e315ce12dc18d80290bf220b417c86d1042e17142ad4b6b90e21cdc40b884b05ce20dc1d98bb710c2)))) (q (q (ReplayFast.packedGroup 6 0x81e4ba888a81eb18c41b1802f01261d8206bc0d711f215d45a140d781ae222c4ba886681af0ca4103831b01ae1d8441989a3138a218c43485370c65035e06b8a73063625d441f87af1346271443c80f51121085656b86df15c2324206bc32901ae081e3df89750f95035e68783230636325c3b087db0f06035c0f482070429325e191831b14e6337464b89c50fc5343e1948d0f1a2224a43e54d118636337449489c51121343e494886c8c670ecc319886093b70bbc178821b0432276a5aac4e316a9343602983cc9a1707b41714d0988fa236c2554afd92de284c1ff849b15f9341e5fb88a49a0b16742ca86d69a0710ec2964d018d1a1b64216453d8af614f42ac4b91821e2e4267fc1f303f607dc16e896f17ae2e2c16681fe940f1864503895c97232e444ea4cfd89361124234497981f225e267dc0390715158618d83b3143632cc08286370ac20be265fc677197d33e61d98cb30c6718dc2ac40f5876603d43194bf9861230345fb8bf880b303e402c4cdd9686024c5398cdd0c1a30fc43c8575107e0ecc07a4cdd968615c43388cdc998b083c6624cdd812630fc5ed8cdc99ef0114021855c97730b3c62f89610c760a0c2c28bb90b961ac437f4cf58b2e151a560c879024a1db2351c1850182051a0bcc5f515ad01ae1968cf101c606c456086a3158a01ac0b9817902bf12dc0af4ce796460f5a64cc5ff0c061ea25dcc2cf0c32339c62f40fd83ea03f206fc29f177100ae06f802a98af184c62b407184f601c2532c383193100ae1cc802a884f1064213497b98062992209c41312f51f5e1c487d6805b002401640679806019a496c0131259215632b88549573011455c4a618392298261bc5b3186d33ce030823a99e3037466fc2cd05b929e619487130f6e1eec196832b0c6205dc2ff8c3a825301240948094930b01944aa83130afe337c2a280cb02ce02544c284a914f132662088c9905b933be16882f099db06c40718134968725d444a406d96860da4459806d13b933ae0828a1a992f325c0f44ce9858e2a224a9c017001e254a2dcc4d70b7218ba582c1ad1609339e18481df043d33961c183890a8d3266014882c80db05fc20f402b80da07e4028802a8d5b01840aa46338a6e0ecc22182e70bfa326455b8bf705961a74356821c81eb17c431980f49933110c17380f50bfa286c2768c9899c720ec670c575111d337e248857f029e05540908b22998b080c3bd4c3f890e049451a8cc5123e30fa66ec6030d15336e264839b08ad269e0da89a68d171a2c41f4cd9814a334e04e83cc998b121c4da4bdb998a110c1d9846d020a2f6a319c6330ab12f6e30182ff17b6222a662c60310f133061c283890ab132ce22184209917322c3b44caf8aea1d72653c5710ecd32965a28a5f87da297a64bc0d7192b0824101820f0de907a606b8a6d05ca03dc17e82fb06260c4409081e907d2059a06bc11d05f9024e06b863106c6113c4ba8093110530f6612845c81af18c41b1844f01ad051e0208c3c81af00bc049814714e612fc06b414794e606fc0a34a7392ea1db206bc1bf15e2035a533c5910c412326539840d14ce0a4c46440938c06024a604c5f308b52fce1078203003529960cf82af0475046657b813481af0cb419481bf01ae2bac288851509c6038c09a813b0232027c659414795e212fc0df814716922c2c604851517e6038c4808aed02760f1c21586db0db21b7c34686150b8d024e04987a714ca06fc0718c71897e240409d80230d1131b62ba879c98d315c43d44bf58b6218ba532c02f0126242630187508127024c3fc87f5005e24243ab84bf0ff2039c5fa49a18502156a484c0930fea1ffc01787f90eae039c53282df0bf6268448487fb18730e545124bf588ba00a40d9868988ba145409d809f15da0f1c21580570d121b725dccb9f18e12c565d3813895832a24629898a87bb0e6c22e4093805e024c3b2884b102e1cdc43280e705ba0b8c2fd89a1005220b40d8836906de04ec04e8ac4812700bc04983dd193e2e8c3b08843037e231c1b7832b1582038416e813b05962b7604e802116f12b0619481bf05b60b8c5bd82cb059a0394562866f013a115434c8add02711c6641682da8adf185c26f863c87bb0e1c1c1880f13421d62049c0410e5e024c3834365969a31a45c2402f87ba0d9401786090f6100be1ee8803005e1f342b78899110a131438c49f9969a2e7c6388b848e33217c415874b14122d344ee89270c4a184420f832503722edc038836e883f009440a80b9083d0d961ee802f0f9a22142b7889910de0d943d88607111a321c4cb43659006226425e885f10561d2c1638bf513ae27745948a1f169a18a4077860f0c220ff420f86df170a0c941b28b9b0d1d15be1ee89f907ba15bc339c60110dd15be1ee856e81fb07bc33780fd0d1d107e1b383691022028413c841e87bb0f743398719153718243d345558c1a0ca42aa881508ce27fa339c3dd0ce62a6a2aac2c7065217f463685550c752a6e4328975110519ce30086728e330f743fc802f0f860b1c19489dd102a31b41b3836905ba02e40ec8279035202840748a9a8ce70f7433986a58c061e9a339c02f07ba1f0c2b3c2c70ce621921eec3dd162a159a226c67d08990f760178b1507ba30e2345c57511290fe6560879482ef1a3c33d8bb9082101c628a8719014a) (q (ReplayFast.packedGroup 6 0x2e944f243dd931621e418d83dc8dbb0464073898b11661f2a215c0e313810fc618e87ca82330464215860307e21e7c3c9831b0db90fc61f8811891570274455479f8c9e1eb236ec64909b6334417e42938b160a4c2ee442b823210ac676831b15ed10ae4c587cb07e3043c676411992fe2fe44bf81190c060c6c4a787a7037e0c743c9870f0f3e1c44190831f0f5a193c49789330c92191c3d5809709b614042e8869715521b741f8836f0a26144421584ad156617fc3b88cd90f512b96222845892ff046418f8321063a25fc0df898b0f9621e418d889510b61d1c17e89c5180204a444880970aea0dbc41f88a50ae23364445497f931621e418d888307bb25fc4a641198636262c61883dd02322a4e4e5889482eb12fc0ba41199316046460e4a6d8c061e5208cc0e3063601ac536898b05ce04643d7879f0e1e1e9c32781bf1266025c1b7827b17e104664c58c3b037e0c6c08c43dd8636262c61883dd0f920c94193888101c606fc1b788570e8601ac09d8acd013a1a4c37484f311c10f7618d898b18622b9454980e307b92b9639b81bf15e10f7618d898b1862262c25d8ae507b912ee57387ca87bb0c9c19284bb0f4e0f7463444bb864e0c944c58c3b187e0f7662984bb07b9314e0df806b06de04ec566809d0d261a3447188a50dd21b642c984f30a262f4c2154c3f931615c42774c3b8c06220a618c97f129a307643c8bf98c061e925f8c18113012f6e2ea864c9627119464d4af5831e2c4a0c0c18115e92d260738a809627062c2354b07908e2c1a48ac6550c92191c27f891496232e7c06f8b1111c52a4e42581bf15d5239e25488e683c71a4c33d868f0dd222dc16884f103c618442fe4971952625c44734b0790261ccc4714a89898e299253cc58b168929962ce862883c7078c1794261902e20ac40982611045262e33885f318611a8e2cb86288d430dbc04e813a85ab2c4c09d42618caa2532120c571160d05e645282a30e3e2fc2060c7d70a9501ae03581b112ea33b41b4810506360ca417e87ca80d7180c0608ac914ca01ac3ca415f85aa09044b040c18c060c140d880e319da29941b4836f15e204ec082831b06520cb4195809d14f231d413080c100d61e7c34786a30d42057c4e0406b81c62b940d88af106d22a240bc806a84c3038c0b9826104ba262c2ff87a912ee1eaa53cc32914f21e4a532c1b101c60da41b78af102760cb4195809d0546229435b8a650f3d088611081ea968707b44bb4b13813a229256bc06d0bfe2b5a532c0ed14ca258a56bc171168527c62b8876a934f1dac0b8c57100d9035e45b882d03de0b6a036c06d0ec2035c07a817110861cbc435836706d206d40d488a504f209f431d863f199215ac434417190ce203c397884302e21e8c0fb836706d2104414f8ca082e3180c433880f0e5e210c43689f1134e1e8c1b48bc7142605c467f49a790d615d44d387bf187e218c435860d101e210c3118a130b2e164425c86d713fe13b435888630f7e1cbc42188330ad621a45fb8c0d15ae1a5c10b87db012e019a56bcbf717f2303416a821c93e321b449ec92910cd0ee62ba883280db0ee449e87c5109e206c39d80d713e201b43d449f1877225d4277c60311150ee656b80d7134e27c42778ad701ae03d428583b90aea180c521879c95db15d4301879c87730d9c17a8b49077127c606b84ef15da2b5a1dcc36913e20ee2576c8570e86208c03689cb8c061eb2277cad701ae03d427789a796920bd41b38369036a06a44e588a489df25d44138b4905ea269c1b38369053e06a434980830d1e1ba437e8aed09de18ea576c5f116b60e6c2cd854689df209c285863d15da172c1ec853912da13bc1ce844305a217f2576ccd90d152b5e49e897515ae1f2a570c54707fe115a539c4b5162524f649e80d7109e206c39d8a730f5203b460482dd06ce0da42fa81b5035218ec13e8ca118a62292539c0f5187629cc49e88890c3e30fc2b588870aea2f6c41c493d94e630ec06b80f515c22bb40768c0905ba0d9c1b48cf1177e07ec0fb85f5036a06a449e863b04fa3072604c0ed05c52bb63018c6d06ce0da41ca870f1692142c0d281b5035227c43d283b9090e0494452814f04fa0344604863a877306a40da839519b20a7c65083b90d0a0f246418d0101d62bb24f8c395135605c4520493d886e124432d836706d20a740d2893d0a66134426d863f0b8627c42f74ae181ae30ec30187ad0e862d24076836706d22b8417182dd036a06a42b681f70bea341c4474a7394e630ea66cc9b704be309a61dc207168630ec0768bbf12ea325e2ba883e987730ec4ba87ae98772d0c66e89750ad622422b0c01100121d6a06bc5610636035c19487bf0c061e8c433832b065a21ac2ba880f0e5e210c3b08833134605dc4e28863036a21a41b783b319b1158606b83290c62158461d8ad78c061e4c3e480ed177e26162ba87b88ac3035c19186030ac21f84417c0070f29158606b8ad70c0620bc44487a90ac215d441c4561863603b416e85f9134627144398561110d20be07a80d715ae180c417831b192e03b42ba849105c607dc3c68a6d1309325e30188f2905f0c6c195832d192e03b45df882f100a1c943938177012e1ca264bc79d0636268c4e287a50f5614dc67c4ae1907a2f043d64ad781ae29ce3b386030ea22f7c3b58bbf195d) (ReplayFast.packedGroup 6 0x11ac234811315710fbe27b84d111890f16111892c877706fc2628a13173209ec57889ef171618a43128b670a2a2bac1fb85f30c1e063c05288e30d2626041c286e910b9099621d8aad0a6509662cc898c8483012466b41e58c4a184c3ba8a210fc1078e47e87e082fb184c184817d06ce188c13b8259114906b60f282fa8233063440a40fd839631ac017401f81fa007c3b9811907dd007e07e801f035a18c40f18416835b007c07e863107761954428401f878a03f41b1801f0e161de43bf81e30cd21e1c0df836f118e090418d86b5020a115426d847908fa12040d641e38caa1e320efc3fb0a8d007e1e280fd06c6007c3348609037627cc192832713ca1b2c5788aeb16ba1e645d68571103506b62388bdb0779034e20c8c470b99007e32a847f09f611e408281b1087e210c0dd8af1027204d44118857003e034c347869717160b443378b111a0a0bcc0ef81d900de099207ec3c5035a078c3c787cb110618240df8747104e216c3d782c706de0b7414f80d5087e03f44ee41e3835a078c3b983ef8f86231c5cc829f054206fc3dd87130f6e13c43d98b4f07dd13c63dd87130c620c144c0818f11b1105e1dd870b0efe1e143c3810f037e09021ddc43f108606ec20b83ba887f0c9c5814417837e2bac5788b5d070a0e1c45088128777205c39b8871021e105a0ddc1bb196d078e0d688ab03c60eec4f9832514fa10fc3d3881710961cdc27841e38776078c4f9c843118e0bd41b487a7102e212c278c4f11609078e421831b064e191c2e185d503c606ec4f2c1bf0f4e205c425873713c9078e578836f03c60a843658aeb19821ad2365caf10f4e205c42589f2887f2bc41b7882310ae31cc44043bb8f0e1dfc3bc870b118e2e6418d86b50d9611520f1c87f103e214c5ae41ad878a078c42d88270e8e1e3c3e588ab0f5e0b1c21f8879077606b40dd82dd01ca318c4ee8325174110fe21f8894915718241e243bb90f2043c3a3882710b60dbc09c813506d22254150829f003e0c9c33d868f11560b441e082f30776085c5af889107660864236844b116d13c657381f516f5105e2788415082e11ba57bc385070e11b24f9c36f05420a7c1b4832713c9078e59b81e30f1a2146285863103621f24421836f06d20a8419387431046215c428887683c7078c385877f0ee61e1408781b1048304e41b78369013a0c9419388a483c7078c0d8861313e609020f1c1b103c5214608784f18d261a5c37484f10c4a188c6828449093611aa278c5f30c2213c42354843864a18b614f836683c718c40f187130f761f041b782a1053e0da44c0818b031e11ac2f982418c46166462041e3996e0da41928327173e142c31881e30b3216745c5824083c7188c31485f50be6184458484cd160e043c2368135027211ac1c28415003e034c0f1443f89f6284458e8851087e18b21e2c06b06c61e0c4368ba510861efc5f588650cd206fc035886d078a1f6c3098bb30c450f161aa8941138a0bec0828869042e15d4419857110ce2bdc09c8537156e0f142a34beb80d62faa421c06b0f06203c397884316ba2fc64328beb8caa21aa1f7cae307dd2f862b88866974b2e94035886d0f0629e43ed86130c4621ac5d9c57115ed29e61aa864705f629e41884ba580d621b43c1880f0e5e210c3df8b5d00d621943df886d0f062cdc5cf81b100d6218c087886b101e1cbc421863106de0da409a813905420a7c193801f0d1e1a5c45582d10dfe0f0417985cd0776085c5af886907662d5a5aec1bf06de0a8435a88c6966f253418d88c0962703844594b01820a136c2374af790da16644334ae7905a0b7406a80d694ff07643354a7d9732208c42b874318e528ae2cc8a2a93cb27740f789e4942311fc59b49e593ba07d45bc49c783f62eca4cdcb930d11262e026847d0e6925fe2ba85ba929f16a455785a50f19016e02d820b0075244e24b89129267224430187aa925f221c30387aa922b09e41b3485f99322c043d74847812a1e045f5479f81c6233236ec7a112290f4623e83d1077918b62b583bc80d706c403545b991661f0a2c5c8b30f9112be2808d0886bf06541af443f8caa29fa035c06b06d10f761aa82fa860715d425741198caa1f22035c303023201ac4c5889901c6225c2ff888d1356271a181c06b1316046444c86030f620c0c035811913162264674843f15dd0c0e08c806b10f60c0c08c806b1316226430187b101ce0b9c21f88850b1618b41ee443f80d6046442f874b087d162e08c806b0f62039c4c58899142218ba21fc1bf12650f76035898b023222644cd88970b4a10fc2c785ab111a29f45e9884086070464035898b11321f343018ce90f6104660d88303023233a45898933082a105c5ae430387ba0464073831b02621b74328894f19d20b743e082c90fba2f8432383110626162c0968a33060616e45a246dd86360f7403586dd037e06ec0d6811901ce1cdc42582dd0bf20b1c1648981050a0a042ad887f125e220236ec6dd108e1ccc08c8ce912651b763cf86dd02322bc457589328f3f1e7c173831b07ba253c4258737023224ce073806b12651e7e18d83dd129e1f0c36ecce902310f7608c86dd05ce0f74073844315ea06c44c5885b0e8e01ac16e8c61059209ec3cf43dd85ce262c42d87470232039c03583dd110606fc499c2dd06de0b2413d81810f3f))) (q (ReplayFast.packedGroup 6 0x277407480d9120607cc26688ae84cb191c3248265140a0c42132c015029b239c189411b82361e2c54f83ef112224bc3d58b69110d046e1f788910ed201c443f881f0e82099408d831b0dba12342698a310f02072c2198a9882371b743b4807110fe1d0424684d314f60c5438180f302360c441898249019a15fc04a806102990c5607c83a684cb0fbc1b1876900e221fc3a08265062a2084522848d1496224c33286cd06521f1c4aa8a6b062615fc4d98163099e340c04a4a4b80e2323c43f4a458ed204c4038887f10d22b5c647889290430c6c038887f191e1b361f78891103e28c218ac26507de224440f8315063619045184315862a12a418942658ed201c443f86dd091a223c3668a4b04ca0c5441084cf039614d2132c76900e221fc24683630e820c6c0d182ab14d2072c29a84cf136629144498aad04c9292e36686dd00e221fc44783ef1122207c3a0843b14ce2086038887f0e820c5441084a91496025218ac9b31012093418a46cd8dba1da4038887f091a223c1f7889106c61b3454a852f095a133c31289b318962ab254ac76900e221fc3a08c2b0afd1b36038887f0ed212343668a6987de224440f874114cf0c6c3c08a318d96224a366c1cb0d991b761f78891125e1eac328ca7110d10fbe300886907de1e2c3b4813100e221fc49787ab15ae224c328888f0b662944317442f976e3284568841087df180444788690ed204c456b889314620fbc53387c687df24bc3d5807110fe194407687690e821b7453481cb07de26cc26b85ff085e221c66a883a94cf24bc52187aa94631f8c49787ab0c0219d443449f381c2318416e88c104f617ec57a89f28ed3223c54a892f0f561da451885f5167928c65188891125e1eac3b48853103e1cfc5338b0781c216442cb89f105ba0b8c16581fb115e2a8e25c8a0894cf28c43118890946318044348a9f110e1da449787ab12ca338a1fac065024a0fd44888c6a92e70d2c32986488173186405c446198d625ca05dc6190175117e22f846102a9026e04d83cc93070cfc188414598d60514488496381de258c01482e28d67035c35946b9938e1b421fac48914610ae61bf837905720d0a038c071111d0a9619f86d283570de41bf82c5068501c60d587c7125e1eac53382c700e21ff416083f50ed21d0411f837706fe1f8c0e4875f1126186415243f5925e2cf43d542a586622ee20d5c0710ffa24bc3d581ab0ed20a9432e8bc911210a960d5876900e21ff4160892f0f560b4c5f787e2835701c43fe81ab0696224c19f87e30c3224bc3d582c90e821f6404b831b10a61cfc184827f066a2a8c31d41ab80e21ff413188930aea06aa131c65713062eaa0d5ca95107601c43fe82e7058224bc3d58853103e1cfc4d88869191a21d427181b704c61f8c0d5860d112219745f741ab89c606dc4a18b3118920cec0d5818b0a26226c1fa866919220f0c4b64263925e1eac54a80710ffa214c39f82c913de1864565827f11222cc434b80830cba27d437f86b90f16172c15281f70af6090c1314a6780e21ff432e865711222f74449407180e224bc3d5850b06c618c40178769118e299c4894071925e1eac429881f0e7e224c038876914bf038445d4071925e1eac5d1886900e21f8c4f78a5e80e324bc3d589c3117a09ec5d18869037201c43e383050e7e2eac646809710ea2d8446c8a5f8c0222424e8c355134522ee16e82cb05c606fc09a813b06d20dbc0c5809d004222ea038c07113a218044344071969a270c45e873f103e214c49787ab112205b40dc84c5176e2e2c03849d1925e332a4a6c4bd0c5123961ff85148d8718442588620834f186447240c782b6031a085c10b034e04d234ac3450cb225322e3c1cd14be0dfa1e3c6130c1a1f8c1a28892874312fc071813b026a240456689df0a2227441e3809f0216008c1f983a10d861a54346866d09e60cdc2e34b03855a0dda57ec39d0d11274625f89d094bf0b04447497f86fe0de41a4885892272a7c443425385fa04a453a885906ea073c3698a8313120c4452f816711ce094c1f0891312fe09ca499c59916f924be304886905ae24cc4978ce116e220ea1ddc3bb11792b9e1118cf3175505b6309831d059e0c2c1b4816d0c492b762278ab980d62b5a556c893005e183426a889094fb06c407088c105ba0dbc196832b05960b8c56e813a94cf0cac1968853103e1cfc4f94a07938e2dea4f9c0e103621a840bb477f87661dfa4f8c0d519bd279624e85fc920718a42cc86250c1e2e2c5e548c580ca120c0928bcf123e240c0a846b3973e2a2459586d0848b0b2430c85fc823f047c23d423f86fe0ddc0e4834282b31864185896102b2056c11f41db8bfa306c22584491672302c67a411785e60bbc0c58116817709fc0128961061618ec2c281db0176091205cc27f004a0cc44ae8c5f12c218ec05c81d90d6522ae09e80c9167d0c56473831491430b4c3ba485d804a2de242dc331140d214630c8b18908f014c0de81388f77038461047b38f02211c324819d06251dfe0878b9116ae2e0c23746e98c1e299a149c3110526191a365c60d13fe18ec57e83668cd3138c237453d8c4618941ff853d162d0d061a08c2a866b0cd418581890c7913c64f8876689032e7c314847189821b4220bc2c911a90cce0718c2084a30944502427f86660c2413f863a87ef) (q (ReplayFast.packedGroup 6 0x3f600480fc8b9f002467d423f801208fa2e3c009121916f60048be48b5300246354587801231122bfc00910a915de004884c8adb002442442af80120aba2b5c0091089159600488308ac3002440642a980120aa21c5c00907150fa600483e887d700241f543df80120f7a2a8c0090fb1147600487bc89cf00243d0447180121e02230c0090ebd0f46004872885570024155428d80120a32158c0090561065e0048196868700241a1409580120252134c653112a163c2304267801221620f4c7ff18b61ffc1a286490ffe0d140f4890b14c612a4516840b0812099c47f88e684cf00243ff834512160674133852107a1099e3ff8345121612a426d888104ca16a4133889506f6069446c41e98ffe07a43d6860318b609a42738267049211c2134c89518b621ac2c78881097a139c1348c2517b1139e30385bc83d321ac3ff834503d2290c3e444b1899618a223bc9dd116620640fa80d901ad118632c8881051f131431441e98ffe28e44c4846104ae07a444a897309522aba0f4c7ff10521184133895508e222044c48a390c3e0a3c3d681e90c0e29d454185bb07c2059a238c0090d3e291a147c7ff051e2f243b54461905228e45a28c18851f00241ee8a3910522d14147846083d3242c62d82fb147225045a2812d04d207a20ddc1bb05920b6c0f782dd15c6217418f862c8867010456d43ef89ce2b64288422781c22d4208dc601023503fe07f84330ef503fe035870d01fe182439040ff81fe01ac38686e10d820e0423b86050e0103fe00484ad00d61c341c5838d07de1bec07f84630c0a1c045b486f508e2184425886230f36163c00d8a110916195438286eb19fa0ecc02682270c8a0aac28e85ee88e30e0436089f100d61c343028701140e2f5c370847100d61c341f786050e021bec37086c107020e343cd8a1113e61c1207fc13101fd11de5eb89f116d22564312862905b6039430885ec87df0fbc219c06b0c021c321f7c06b0e1a1b8436083810ef6182430287210e022c1c4b740ff8eb601ac386860901fd0f4642c837a84a7154412942938aa20a4a1e3c5510b0d0efe2a883d080e32ff403843bd938a01c2114c22900e109065678070845730d40384227975201c20edc5cf00e106f6113807082ff15b4038414d8aa21b8a060c5510bb9023e2a8822a811b159403840858aa2176a026c5d500e1012e2a883be809315442bb40478aa20ef201ec56b00e1002600483c70e220214047808d148623ec391872b007a18043028749062a1cf2009c4b515c900460bf836880130214047808d0afe012c0268049089e002439a801100d61c24243847709f6076c3a640118e3a004c02580090e6a011c2b0808f011a021402480110182283c34a874d01c6262c0de831b029906f602680490c0633344618748808f011c024848711dd03065928432801310cc009801100120304398804b037a1c9c2658a1f072a0fba0dec06b0e120134023849109961d1450f8437168103060de870901820fba0dec79f086503060258047009207340a588f101a226ac393404b80260044004804b0e1a0f1c0608a430e210306009800900221e6c025870d097e090406081bd01a2270439a84890e4e26bc1f7c6070e7906f6009800900221e6c12081bd00961c3425f80470e5600f4024814b05ca180c0d281ed0c0e1d2428a85110e7a0fcc26d839d1316270426e80db0fae15242cc8c94837b004c008800900961c343cd81bd0e92240407686030e2106f600980110012012c386879b097e287400980110012012c3868b290f35012e1e386090e220b1c16d81ed07de012c02381bc87df004c00480110f360f1c30487110182090424187350e62227c163848f0e4e1c8c395803d0c021d2416e82db083e270c1e387230e5600f435a8429013a1d141e6856b07dd09062e382410181171e300860900120044009879b0e2215845e48748837b06f411d42419256125a0dec2c10e8903560de8b148183030400982410ac20024008879b009a012406a873508ee136c0d9851081ab004c1208561078e0024008879b01aa1eec38840e581ca2d1a06ac085011e023406a857f8c1223ea1f7c3b300e10356009824101aa1582060c0130482158400480110f3624dc060873481ab0024008879b06660f1a060c3c707de034408784ad011e023404287230e5600f42bf88fb0c12180430284630e221d2439e838f058e039406a84c1096223543eb82f30182151c0ec859103fd15fe07384bd0e2210ce301874887df30841e342418026004400483ef0e1a1e6c023804902a609040d280d1097e013402489c114a614421f7c3ef078e1c4416382dd01a209021f7c0fb04810f1e601871483b7004c004801102372ae4386407180e221fc08d87fd03b6197c2e3876883b7223c3b4807110fe046c3fe81cd0cc210cc0ed897d087622443a082c106fa0c6c1e387d906861d7c3e383ef0fc510ce038887f095a046c3fe888f0cc222443b481cd05820df41e3862487df2ee444941db925e1da4038887f091a21a408d87fd039a1eac3a081db1122197c1f786750fc50fbe11f8379057e0d0a0edc92f0f561da4038887f091a194208dc91319c220ec36e83ef1122046c3f18613125e1eac164876910a61cfc0b687c70c4632342c88875116a07cc2a181da874f0b7407780dd0d650c565eb8b8b1166) (ReplayFast.packedGroup 6 0xd145a78624818319fc1da834b02520ed4149844308ca12f45868c0105f6088c0828217193625a457b89e108ae136c26e80d1004e0b94107822d0c9a0dd42e180c1034a156c2bc83eb0a2a14fc05b83f3115d19fe32b866785820dda094c129076a180c3e543b58c0e1f1425f89250c5203442cc8c7b0ee504a65868c01076a0afc13382b3025206640d0890b12e621e43038666876b181c149867f05f6085c1bb86530d2a12f4585888910ee14dc3748a830aba2fcc02483c1076a1b1c612801317b211741fe86de8d2b225433fc2c11445199e25e81e48cc707340a746618862134c29540b38a5e02cc295465b89f62c7232cc4d70c5d195627d8a6e8ca313ec32243a183660e8213fc61904fd0cd630c83348bb7010c33f45bb8392194207ec08901f915fe2478978805f1974017450b8a16198a299c50b0ccd124e2858492892f142c24b41d58a16075221ec50b0879110628584408a0f142c28345058a161412049c533012514b629680928a6314c4049452f8a5e024a295c52b012514d629a80928397072c04941cf839e024a0e2c1c50125071e0e3809289eb13d404944d189a2024a267c4cf012507360e680928a431484049447f88fe024a243c4870125121624280928923124404945278a4e024a292c525012514a62948092887710ec04944398872024a21bc4370125146628c809289fb13f404945238a46024a27fc4ff012513e627c809289ef13dc04944fb89f6024a28dc51b012510c6218809289a7134c04944d789ae024a28fc6550125145e28b809289ab147c049448d8cc2024a245c48d0125106626a8092882b196c049440f8cb2024a1e8c48b012500be327865b005d0cee32e871c8527215c01e82930a6e213c2b888568527105420c8558828f145428880a516fd03d621284c10a2900be07a8093005e1fc43ab88030e361fac010c9f1044e0b4c07081b305ba04ec17188b30bea0b2c01081470866138c4a18ba718920cea0a3c18117d103d604980f5037e2bc457581471056297a0a3c09301ea06fc5758c9f118e0dbc4f8827b06520a4c661822701c2119409d809d028d0a4e04980f5037e2bc45758a7c81eb00bc3b782930eda180407a42d58d722c5a149c02f01262f245ee876e84d3195c2bf4255856a0a9c04a41438b5208940a1891083a7132c0a4cc25151d024e440809305a90336053825481271a7c0a487f90566024c30f80cd001a09a4100824b18b609b420780a713d60dfa066c1490ff21a7c15980930c3e03343d38c7b0c120344303886510fa132c0e9837f06ea0d1434a866283a705243fc869f056603343d382090682176c04380930c122194265860718f6187c053827304d6163c1268a85110a242c1a280cb06ee059c2f283e10b7503360a487f905261acc19f80cd16ea0f440e940cd82921fe434f82b3067e0ddc1de8a6b01120724053876501c21ca44428657161a242c06080cd12e11ca6049869f02921fe4159896f0b1e342c13946b3852605243fc86b30b521a7c0a483410ff10a4e04981490ff21a7c1598a7110ca0dd40a487f906360cfc1a187c30d66254416381490ff222c4530418b86aa0a4a0a4c8810126062c3d386090aea21943038149106d062e2b8818a80230b1c4ee82dd00220bc20c5c87d06c6062c3b2802f0e5215d441b87350f860d541ee89a3077a085c60688708e6b024c42588170e6e0c52395c11d12811ca644082d581261f7c59288650ae221f416a82c915351c464ca826e85ab1f7c0498b2510ca2e2c30986250c460ffc425881717ae1b4454d88170e6e0b7416d80d9138d062e0d887110f4e038439b884b026a1a7c12b836f06d209ec0c582d48e2301ac388471586521b2a370c4cb17b11a7e37080930f0e166434f464b88ea192c023804c8dc31b8438a87a68e4f003400a82e50c120402356c1c90d591c8e29b803c8aff15fc1bb81c908c11c76160823e8e2b024c31484cb0e2318244324709899a2992381cca513051b8e530855105f91b8656387871102024c5158a148dbb0a142e646cd809a191a360c1c305611a9602686448127220c04986a48d6b163c4bb803c8d671f0c58987648aef2fbc19f898906f20ab42bb415982be05622dcc5a902a5159e4628047179d024e04986011105107e29b83c702ee0c7c5de8366878f0c840d483688127220c432841f0ace1fe404988850d661ad436082dd0b720b243ef83dd06a230141e381bc8d83163c2d985ab0f0e2f5443e46b590ca18bc25689c110e221943fc8093110a01ac3b282dd058e0b243e189d10fbd1ace07688648d3f21f42b888808acf159c432841f11062204160869f0f862fbc16987de8d3f039c48d85ff10fa07dc3c38c2f095a1a5622e8575072a20da33ac2870aed159e20f87651102159c3e18665858215ac1bb83470b51197e2a8837c84c70d2c131441f9106107c56f87f886e30dc41808266883f2194441809315dd0aa609080948023004420f4289964e03bc3eb419386f20a240c980b10129093e15c823f03860aa2110c24f0441194615f8a2884d30acc50141e983d21804134462d802a092c55845ed96261eb22eec1f70a99176e1a180950fda0dd2134c897112a183462c41e98ffe1f9413481e8801300244bf43f580120fd20a2c00902890ae600482b8835700240d545d580121eca129c00904a5))))) (q (q (q (ReplayFast.packedGroup 6 0x151c31484b101b20fec3a289fc90772da4415874b0b22165c41d882b0e961d02422c5970b2220ee5c58bb705a920de30786230afb15f42bd8b529063033406448298aa228f42b6465f891a197a410c48d165d205e1d98537072a32cc50d8c0d0ab2259c0c6828312da034a3fcc0fd01291f7e3ef89968d7f166c2c986be8fbf1f7c301889889930e542a38bd30a9a2c842fb853b004a036c22b867d096e132436847df8c1221bc4cc888d072a1f7c3c8859917a631fc2a647df8c1221bc63d80d109961172393c28301a51b8e22b845d088a111c07584530d7f07c43d046958dae1afa2ecc0f1023a1b8a014c029004e0b8a2dec1f501ad15ae415874b0bfe226426583a799e22cac3128a1f0c52256430783fd05b60e9c16a452183ee2ed2230c2af0bdd10f618e8010863f21ac3ed823f0f460f1c465831f06ce0da4050816b047e1e8c164843d04ee0c1a18fc23f0f46232c5ef83c706460c7418f886f0f7e10f404b8baa887b1cbc407817717c108fe11f886a87730d0c188423f8ae208fa184c4f70d4908fe4358069007905c626884d7100d04ae14585d880d321ac1dc886b00d205c443183090fea0b0409588eb047e10f424381cd06fa0c6c230852f095a0792230c4db09f6208221ec86b06121fd409588eb058201a43c187f910cd04ae1e0817110c6090c023886700d21e0c475859912ee07b421e849702560b9221ec0690f06219c12188eb0b3225dc0f683090fea21ac1e0817110c60b04023837f05ca04ac455852108f9101e04b879a8613090c4338069080e1d8418488ea880f219c12187bf0782011c0b8886300d21e0c29b872f101e04c4036886f11d6166442186230a8e18441c9876902510c263c1861f1252007c437424390ce01a43c188eb0b3224a4311886f0c2629e43ed418989b6237c27d417182e2101c43380690f0621bc1d983c10a6e1cbc606821707ba0bfc17d87db020a0c6c2738559197211b404b82830bf617cc18583090312090c069440782e20ecc4338537080e10f43fa855910c218dc460443d82e232c4435856b0d2a0322203c86b0ec201b433287f486430ecc1e0810f17222d5c31b8cb882e3219c3df80690f061cbc0b88219049a23aa155c1f90732152a126c3b30a6e16642a3862317ae17cc3088745022304442364171981a219a0aec34f08c2099c0e7837e819b15440e780088197056c0ae87a081930ddc1bc81c704cd02a61a7826680d323ac034824d0152032c43540a98fea21ac01e80cd0b1e0824126886b056e09cc63d8c7d11f201a43ed86130c4a12b40648131055602a4203843d02e103263b08101118203244dd42b986422d2a0b8c43b00d21f6c0b8813115922304437831b180216f417e8095092a2fb40d0852e82e31d8421d8bab02e10aae15b87610ae217bc433806d0b8614dc4378bab00c22be411d424d8f7e21ac03487db049a05b43fa424d93ea0aec10480cd0b1e0674597417182e221ba0cec27304da029c0cac1950fbd033603487db0c0622a443640cb856e0824332856b13ea1c9c2a88347019901a6065886f00d21fd4475886b057606743eb84c51509067603487f510d60aec2c7820913ea0ae413980a7068501a643580cb10de181c0368209056e06c40ce88c104e60c6c034831302ae31ec0688172833b163c2d9896f10d9032e065864910d6032c352831b06b211c41a2835505561fd41048369034a06c40dc87610876018429882e50476261c0a683168197032c611819d1052093427b8313100e205c238482989b6032c4758949104327fc437419d833a23aa40fc2ab0bdd06760ce80cb062e092c3fa83bb0ec22aac386881981e231ea0cec8eb033a27d21dac1c7039e02520cec0cb1216315443740cb833a12a463d80cb02cd09363218209062612a40ce8311049a201c124809500ea21ac2da83b4902f0af4435480d8e5e203c3de47fd8b62293a3fcc257047e13142a081e48fe310ec049465f887614a432f47e3887617ba2dac5b50b4e201a3efc29101291f6627d86488faf0ae41bb81cf06851f1e4e38543059a17f405f82dc8f871be42e546c589a2135c08d439f8952141a1bdc1cf058a0dea149c39f0d8a1b1a010c29300410b5614982d480230a4c008431585260c521d3c293074d05661498158883f0a4c20f428985260a223dec29314f910be149842e87430a4c1d041bb852606ea23bc29308ed1ece14988ba89030a4c240453d852614f23d5c293158505f6149817c8f4f0a4c68247a1852622ba0bcc29302f11e7e1498d008f370a4c4ed478b85262db23c3c293160905de149817681bf0a4c06f4781852622921b2c29306c91da614989f88ecb0a4c5ad475f8526251a3a6c29319411d261498c2c8d230a4c34847458526302a3a0c293178d1cfe1498b888e7b0a4c5bc473785262e1239ac293167110d614984348e530a4c562471d8526238a36fc293162d0f6e14983da8cdb0a4c33646d785261b7a368c2930dad1a5e14986968d270a4c349468f85261a3a041c29301051a36149868c8d8f0a4c368467b852619ea0ffc29303fd1ae614989e28d670a4c4c0469f886214d232ccadf0cb11a560e78550830b01040c28cbe82372a9c00b8019001e046a33fc5f905d6274a26ec43907ad0ed61558272845b1d3c0358776825313ec2438474818312f430f80c10696) (q (ReplayFast.packedGroup 6 0x3541d1826904260d241ea849307a710ec02443a38e0a0ab401c82410746041450d83b304650e8e38282f906360d2c19f86fb0fa62aec066801a869300cc4124301819a15d424942ad845e035211ac4bf142632a443c41b786920c0201cc24101aa08d411781b707ea15d40258039055a123c5e883a307ae0f4c1ef86ad01a218241f6833f080b03540f687ad128a1f921f6c1c906e90f7e2a884410da60f7a1e9c24107ea012c24783d70872154417d43a397a2123c2b9857507ea03541178235071e173c1e983a303ce08041f6840506961b4a202c3f5048203540f68405039216a42a8829b0b860c4447e888d10e61f8430c8b30880b01e42dd826883c723f40f189450f510fb612081cd0a8a117c29a852d00f2103c28485bb07da154404a808505350ab647c81b68073012c01c803510d6123c2bf87650d5a0f5c2028440836f03541178235048217ac0db8679055a084c01a803300920fac131812510de218c65881cd10aa05542a8865f14510ab606a822f046a09043868201040a264c024886304c621bc65881cd10aa12342a8843b055a16ea33cc241023a26e4586886310de32c4066886a836f1d2442b81b70cf21bec131801a8a0b0d2c324837d0a0a073233cc24101aa080410282030092098c3c8888d10b21ec20dbc8570e9209040238bcf0bd603540f6885d0e66204c3828c070f4a075c10082050f0a012443989290a6e21e419d87dd05921864434827f15960b8447e8977183603641c985930cf222dc0db867a90d3122c434485d8c621d241208047179e035411a885d039a122c2a2886907d2142400d81cd10aa12343f8855090d3073406a823504820804102804910aa12342a8843b10cb29dc29a485d9962090242bc241008e2f3c2f580d5041e084c01a804907d6098c3b288570f4a32c43d8485784820354109804904c6082c42b888d0f22216633289bf14562262393cb1f0e4e2d5a42bc24101aa084c1058047179e04c465888730f0a24a43008ac08ecb073424581548bd7035441987490eca1bac10782130bd51d9606a8205040617ae2f5879c8e93047407983ea8bd7090402482631082011c5e7883501aa08bc0f68c190faa0b2404585eb0dd61b4c18d85510e922f3435647499576122a2f5c0d50482012413188411072082c3be89290c0220fa2dcc9110b710fae48885a9029508de11b80d486e303cc07c8704855b01e420682ac8463019424881528287225c55d87e481ab08c400480d5028508ce1f583e907be1bac2ba8a2c84630dc411282310242099c2d482f706e908c61188371044a16a411944038b521ab4154814e86e30dc40a1823b00c209a62a88374846305141348487091a122c56f823106ea1544030823b05ee052c068889510ee23344354269846209a41208765028a0dd41a5850b0bfe0122134c765048205141608c4f04d219742a8833f00c208ec11182f70ae217ac0a58a2900621d2430585d908061dea3a4c047179e1d223b2c5750eca08c611883708ecb123c1fa814506ea0d2c28586030e9b21dc4358ca90f591d2607986fd8e0a1bac65886fa8d9f0ecc4e985f708d919a643680f90ef5100e4f787d2848300f40de884d0fca100c1de831b0696225c30c863b0b860902201c1bd132502be2318403015e055215cc2b910d619a430088948d6706043594669857221ac30286688d932e7c346c1f50f411a060e581c5012919a64118743111214365b48427884e1d02234c4bd074d0ae615c8a7111290ae62348add17462bba0f7c8b5057207bc45b850d0e9111a656e8ba308d10d7e24387d90c8a02cc1af852e88d3294444b862f0bfe03b444488cb18a21f94234894f0f9213dc1aa86488c7f072c04a45cb8c8a19241afc4e708e20a641af455388e21f62286c2a1053e19ea234c2c710461d0c44482e9112a0b6c213c1f303f6211442442e994860ba21fdc2790f010fde45b874c867318042ff806c866f14c4297843709290bce1e884370a690ab61f084310a62068c28440c3891a3132000cbdd0186000444a82ad07f615d441f83b313a60bb433442ad807a225206ac2ad0b51030e00083290186297400083310186035464583371776138c19d82f305d2087c221845714aa0fda179c33b097e0ba6300886a843f1b2428840d589c6043c00082e905e6030c23585f316620cdc19c8cbb01aa020c37e86af0bee087c0ec85cb0af615242b4803d1111030e00084e30186043c174846b08de0bcc2f9855716610ba62fd82e908d50fee27185f7084e11a2061c3fb088600042718969193a0ba417680c3084f17c42a98b3087f70004198832907f6109c00385ff0fc1109e30087610fea0cec43543fb80020ca4198861f14da23ac1e7c7510f2e0cec3d643b7807a1eb217ac065091e0552000cb5509c6119417a8cc3113a250c31f895f022617cc30b861505de11a41418557084e14341db868d01060fdc3b286810d5e0fec1e780550002087a1dbc4e31286185c17a8465198618fc30a889d0226257c17782830be611a42ab84270a1a0edc5d383cf07f61b3a364c0a30a190ede27189430c7e17cc30a8469076e1b243e14855891a07341be485386520042418cadf1061033616080cd109f12341bb40cd891a0332426c1bd1831212e3ef87b090771d2c41d892303e607ec424c6230bea17c4307861105ba) (ReplayFast.packedGroup 6 0x4c406a80850f49050e2b882b881ab00d43fb887b03de04c406a848b17ba0ce443c40d5806a1fdc06a803d0571035601a87f710f605ac3ee81ef01aa047407987f302a202ac0a140d590f605ac3ee81ef01aa04840bb870506e2017c0aa80fd06a202520bbc16b0fba204c3998a970f0a06dc1b7836905420a7c19682b902ee157a0dbc1d7034a06dc06882dd05c617d416681f517ee0fda0dbc15506a2018404a416b8b5e06dc0b588ca81ab083c48c831b06d206940a9814f00c2034446580d50fb9083e3828371181d07be55c88628073011c01c8567024a25040f78ba3063e1f6c4f7822f10d907be2438654807318c401c82350c6200e410882dd01a203b443182db03da083c4e181b9117a07bc14e831b0be208ec10b855b0b86193432384db11b208ca107c211091601f410741ef8c6200e45d582dd01a203b443182db03da09043ee80d901d2204c3998097010e083c1e381ef138622f413d878084832504090820f13da08de3008878846b08442fa85f905922eac3ee835507ba1b4c10b87050ab60d542e1864d180a08d40dc851f057108d61b7829d046a072c26a852302aa00c4412423593da08ce43c822f805e0ae2107c48b041e0ae2108c0611755083e15781e30e0a017c11d8155044a18fa102c3b315ee11b42fd844b05ba03a458f8b5708da0a0c2ed85fb1739079e14185da81ab24fc1a980948073009c08e8039175603540f381430fd2232c45a882b0e96047405b803505ce03b4074886f0ace033c43d8203042e076417c85db033609d41b0420393a6303429f866a83cf20ac3a580b703cd035601c8bab040600e45d5811d01aa1fa40a1c143019d035601c8bab082e26f201cc11d004e018401c82050e560bf406a831b01a20b742fc82cb059233dc3e8877506d20d9c14f842e840b1e4407e814b040703440798c5110de15ac446403980c2047405b825700721d2c41580fd0296079e06880f310de302416e8963177e0b2c335403984ae018405b872b01aa034407980391196150438b87d10fb60b8c16e82cb12c619aa06ac11d04060bf201cc0d11196328a013c02700721df401a87ef10321e7408e80d501e6079c4208bab05fa0184101c31b1701079e079811d019e055c01a87ef0c6206dc3ea87f301fa050a0dbc61906462bca0a1c161127e025206ac0350fde04c441980d51082237403640d58e561bba01cc0350fde04c406a80611756210401c879d010b181c0424039806a1fbc013811d007223a206ac027006a1fbc46e813101aa01b44208bab106620e408e804700721e7434d80f1029606940e58493097e2a7460940d5804e237441c811d006a1fbc01c86090f3902661538396804f20f401a87ef026223a404c879d004e035437581e3108206dc0a141e395ce0b0c5d541b7806a1fbc402872516d21df415b8a9715ce1f540db884081ab009c01a87ef01321e744748571100a1c94098801d01aa2104036844f03c60ce4213883e83c707dc62888d50a4225dc05e895a836f0b241918145916a02ec46540d5806a1fbc02f80d50efa0adc11d8225036e20d410b85370ab6170c0a2883301f2078c4a0815102961f5424581a513de0da441f831b005e191a0f1c0f9106a170c3be801d0a6e2014392810502420bdc04a807300760e3c5da854712da07cc32684db08d6112c224860103fe20fa0a2c145020a0bdc4b484db0c9906de2b38125106605164a086ee81ab007439288d505960b3445c89a305fa20d408280d503ee2ddc2cd89fd0a4103560fb8b770b3220fc017896909b605ea013c0990f3a15c447481ed045e009c375814501aa21020a2c0350fde082c3be81311252050e19c883e804f07b401a87ef0e4a04c40eb82010efa0354420806d18a225dc47e844f004e0ff44fe82cd05b5035617d88b905b50266451857101320b9407b86eb044625ea04cc0350fde04c40308bab10820216304806c80731c940fb8c51082e148416d89770faa00a416580bd07fa25044fe8add108100d611b82ad13260ab40db8267007203540a185b9020a04740a280850132034401a83e90e0a110c20d89e10df61dec32985048133021401c8145028616e408e80d501320844109872119521c1204cc143010a00e40a285b9023a041412080d503da079c2ba82630dfa083c04c87a510f621cc41a80ed046a0e5419d81e283cf050c0aa81a501aa16e408e80850b9e00e40a28241009601241eb8423097e1452042c1450286090402582ad036e099c01c844f01aa00340f38205040615d411984030d5a0d1c600829b010a0f8c1d7844107ad08ce15681b704ce080c2ba8039028a050c2dc8105027a0dd41a58897083621da101c0d5040a079c01c8145028616e408282ad036e099c12081ed0092098c10185e10466055406882691436106c60f426990e62ad441a42338b520dcc14d420381aa08141208665009102661018cb10131080e20d8840828b050c0a2803901aa07340aa85b9023a113c1018a3a828b03540a181cd02aa00d42dc811d048200e40f68705028a1c046138232828b00e406a8035023a04141208573145e1baa0a1c145055a050c134811d05f20cfc1f580d10bb210120a2c039089e0c020a1c039089e0c0406a8205028a0ab40db826704820124248837506360d2c19f814310ed09a60a282ad036e099c01c844f0482))) (q (ReplayFast.packedGroup 6 0x10d209fcc6104f6230209ec28504fa0d9a08ac559022a157208ec5750ef90456141821c81fb27c42ed82cb1739019e0338a5880530b6c5da8b7705960b3401488d680cf04fc067801505ce1de403385f905960b3460d8b3b01e730340f38b5280cf033c00a82e70ef20b7416d802503da07cc0338537181a0ecc5a98b5903cd019e0798777037a0ef4033831b00c2324c11d40f38eee1c2c3ba80fd0f062ae41168015022a0474079877c823b08b400a80cf0592110c5c987790e160b6c0f9817f19e214dc33e85fd0c3a186c368839b15c104563c485730f1203f43c1822d002a033c3ba82c90ef21c2c3be856905b6232c67880ef022903f6067877505921de438580fd0e9e0054300878f027a1e242b9877d0ad20b741d982db004a047209ec13d019d04fe487877c827b1dd430987790e16188c08fc8450e8104765ac811594fe080a07ec8a1019d03e63c186090ee1033e3b880cf0c121e0a07bc51f0fb1033e48787710efa1ddc067806b089e00da067c22d002a1c2c06780f3902e2cea067c6070f1102d601a874e811b122c3314079881e01e2045c48d00f30ed41be407386ea0ddc28583b480b70664255405989f214c2027c48f074a2dbc02c403b89ee13442984039812a2c8c0e584dd02a60ec467540378c0e01b200ec01d17f6016c01d804f007200da027c05b010e00ec12a801d039601845fd87a909221e7401c814b0f5a00f421d808b016900e60308087078a09540e5811d00721c840de8073019e02d201dc01d00b6072c0308087009e2fec01d80150f46110c3d487ad007a0abc21d80b50aea1e741d98079011627ec0a5408b802a05040188c0d123e1c8410b808a80f3072c432405b97f604c401d806d17561ec2027cbfb026200ec03687b1003a147c3d6403b97f6007400a8465007603e40798721009e016c090813d078a02341db86d3019e122c03c82c30f5901e605a8a7710ca01e429683e10c821422067c43907a502365fd87a9009e00ec07c80f30e42016c090808c80b7013c00e848b006e1b9c0a9404f807603e4079872103ae2fec3d48799002a0b9c027806500c204fc3ce8bab04521ec429b83b310c213a455b8559079617242e28393043a012635886d080770074245804900c200ec04a8121038a053a01dc04900be089401d805b044a080412381ea80771dc460087b117f600ec3d440b792521eba024c01d09162fec3d4815100fa055408e81cb00921c84046c3c517561dc43d8803b925200ea024c01d091601f40aa81cb012a054408e8bfb0f52003402485cf0416118c3b88351095a10643ca87af0c26310a024c01d091601f40aa81cb012a08945fd87a9002a119404c823b0ee21cb4157828d009210643d78bab12521ec2024c57f00920232038c6d7172900765fd801500e21ec4271801d020a11ac2f9863d06360ef465888f480e323cc00a86310f52007409081050e1e1e743d6803d055e30341d9821716ae11bc2728bab012e0184393823b0af62d0a01cc121023a018454683c50e41007617e82ff037a005400e87a3088612fc01c84570e1e14dc3d48071072215cc3ce4071837212fc2218459113603ac06d86b880730bfc0de8217002a274c4798026803b0bfc111803909ce01844a08795037a085c18d8799002a04c417380710e42007407c8151091e1e7436780b702b6061429f89d2816f274c2fc85f1061501c617f803909ce06e4030809712821e5400a81bd042e0c6c387813105ce02dc07980cf17a2055c3ce86cf00e2139408a869d0d260dac13b80d5860e17d4186407191b200ee30087ae80730bfc1128035005a00ec17f8223044a1c8401c805f01f20d4c3fc814a80b7022c390403b81e6033c0cd809506c203f43f94039802a0fe43d8402d8f462ae43d84015801600b418d88bd0029002e016800b024a121c4c98225037a00dc37380950462068c0238a6e806f01840e58152805b268c0054015807200d4005802d090e0054092891f00761cc407c87f5006e1e5c02d89b10fdd00b601a800b024a247c01d873100b6268c01681bd008e26d202dc035122d00ee00580351372085c0de803b09122a1c08f403b806a002c01b8797002a03cc3fa89b9037a1fbc02389b5090e26c401cc03514190056092891f006a00e439889b9150628d40de8489008e005201cc035024a017c0a884830fea00dc3cb80ed0912052c4c989a30dce147407e80a71282282c3e782c90ff60b840f681f700761ddc07b83a8806f049448f803500e232b42b38a350fea121c24487ef0c0e180c3fd8c871001005651a8487024a033c609819b09520e7c4a08168801703540058015044608441ee87dd10ee25ec0f68c0703dd002e02d80d50016022c10885cf036d002e02d800b071600dc2e781bd199e00e417287a48017016c0bb80d5001604743958bab126201840f183e102d2083c66783ac841f03cc06741e380160eac5e883ae81ef0f8c20480750e21016e43b803d0aea083c3c280d503c600e43d28603175621e4030805b0e0a047439580f102961f744f781ca80b703dc02d41e38402078a107c8770aea20d401e817710e608bc1078862845f21dc01e85750c1200e43d2420f936e309c2cc81f71839016e039805a8073035401a80390fed07be45a87a4836f25ec43b41778c0e1e9401a81430fed035601a87f710f6) (q (ReplayFast.packedGroup 6 0x7dc4ee82db11fa0dbc16583830542020a079c0bf003e049c0348537055630343cc817306de0a8404181f1114e03ca0b9c0bd06d2084c3d6851f017e007c09380690a6e0aac0b980f38c0203ca0b9c3b30a6e15642e18cf7145616644c688a90f2a07c4602824d0f2503ce29b88270f5e07dc4ee82db059a0b2c0794069876614dc2ac85c3055602f40b9886f17e21504034831f0f4630140fb89dd0f7d05ce4078c0d017a1504494806d10d621b4190841501fa01a43d141278a6e33dc2278ab9102d007e00f8cd906dd03de11a8792803f02f429b83c119ee0aac1b78369054205cc07b887710c6007c43d8929046d007e18d80bd0a3e14dc32385c30ab6085c300825710f20bec00f40f7863602f41e08047024e13ec0c380f710d5061e23f8474824f0c6c150829d017a0f0410981870fbe21bc3d88b69082e049a0c3c31b0a6e0aac05e854107821ca44948323024e21ac3df880f10da105412181e10f45049e5e18047024e0ae4549412788fe049c20a847508f6146c08288d1030d049e23f82570c021f2c23a847b09ea0414093813501a2061c269851915fe239c619831904a217ba0c3c463071e182429087ae82e7011c0fa818702e604a443187c1175a18243d24173842605cc3e687291252078425d4213975a0ca4425418786361d4c3b181870ed60ca43b784fb0a3e192a0fac2e702e6002c3b08763030e11d427d86090ede1d4439481e183ee1c620c3c76108fe1d8a05fc537053e02fa0b9c7b700161d62062c5930b361b5a05fc20306d502f645e89c3053e06e40fa839907260e0c29b81e1018a327c5a6818f030e144c1e18ab70ab202f44bb85930dae1bdc36e40bd83e2097410e85db02e61aa405e80bf03321b5a0f0c537045e08b411940c58a6e33dc0fa83830732270c14f82a10cf61aac34781b90462078434b86ed07261c742c9897703e2097410e88b704260ca42798513078615640cc80bf018a05ca118c53719ee270c150829f0d2e1bb40dc81f5156e30342ad83c30462144c31b84f2846b00743a8423387861562117c22f0a2907860f082d1043908c60fa8369045b08c41ec853719ee08cc355822d01a618dc31a83290a22144c24e83c30bfa2adc0f08114845b14dc270822d0a22144c24f849d078617f40f08ab684671be439485cc84633044214822f8936144a116c18f064e144c1e18114845306bc0e0868e84270ecc2ac8283140233dc041889f06ca1a3c33782d108960662041c3b30ab20a0c67b81150bb61abc2258083042311b40c6842083eb06e40fa420f88ae111c22287a084070a144d041f58a6e151c2a5825f06dd07be140821c83c7045464186870d5d075e2cd8593072a2c2c37141c788fe216a0e2c445096e115a0dbc4810c46035c2fa81f505b5045e34c811681cf06cc25f80e7058e266c1d041ad8c1a25bc2c8859705b6284c3e3854313ca1b1a0a8c5350c8214b2060c0a50f550026004878f02a203043c141a38a3e196a0ccc5830b01061619382f08013061400487731486180c3b8419380d601b20c2c6010f0505de37486210b2e1b420b4c329118102be057853482a703640ff41518c0a1e24300878f0c121dc43bc870b084d04fe22885fc823b183c30886c681831de426586710f1a2e2c3148a1f0c1e0ff436f8541060502d615889cc80cf131c5744009827e019c004877102a21e441a586030f1e02d43c682c1018200f2004c11d0e9e019c0a88791001207b405a80e713b2171c3c7415180ce054c3ba8c19001205a40d68151020a243c3be81ed016a106c3c28a830dea06f41098c270f1105a6033833f0eea054e0a88105001207b405a8067006a1d3c0a98771192a049c65e4153816a0b244cf415180ce243c05a844f05fe05443c28035037a125c023847a82a3243c3be8cb1037904fe03380cd0f1903e6246837902a60dda01cc443092202240318039119e0552004c0f90012019c1a587910aa20d8c3bc870b039e07243a7813f00421dc209fc0670aa2073c0e4874f0f1a02d425f80e30c0e05a2004c06702a2002403380f906961e4419f8775063602d43c6865d0f1e04fc25e877105ca181c06881698f1202d42ba89a90ef905460338151091a1e320a8c00900cd03e607c81450ee202d40768a810f1e019c2e38791016a2a0c17d82fd0f0a04140a8841b15bd05165ff82e481f303e40a2415183260dda0a2c0670ee202d4076814506ee0de40a888cb0ee9054e0e382b082a3262433a8982828b02d4076806715021e3c5d18ade823b00d403340f98c061e3c17280d1016a04743c2844301f1047603386030f1e02d417d8a750e062c943ba40f9918602d2060c2e70182047205ac0b501f10476600808a816b047405a879100ce0cfc3ba831b027f0b243bc870b028902d605a878f0f1a00bc03380350aee22843a740b58f1a019c1b1890500ce213c05a8066823b04743c6407984ce01e208ec783023a04fa0a0c657178904fe300878f00ce195c1a586050d9a2bec48e87890b86174429b8aa1027e02d65e480b4827f195c36687d9076a134c179878516a61df208ec78300ce195c1a586490d9a247428085c30f0a18143c4853716a6047209ec217152206f2067c13d0b99019e033874f019e295c3c4877705ce04fc3bc80e103622edc46082dd05c604d409d818106de0b2c0fd8433013a) (ReplayFast.packedGroup 6 0x133434a426790420022132c6810d3d057611f87a282b3134c57f40bb881e0572042c0850ead00be301875104ca1d5c2e3876f01061d54383875905921dac160802f06ee0c6c2a8809705ba03a40ac80bb05b5099604281418ede1dac327857502821d720aec15d0191098e3b5841504c618bc109876f010a1d5c3018751185e00242ff876703ee1ad2131c90908322f7c3b084ad0aea15c43ae89a90ecd084e20a821304bb16942e8858d163a191c14884ff0483025415787e28427105410982410c8a177c3174241882a136c27d84f709fe1d8c62e85b10c021d842218233009a15d4210875c846710c423042138aea1d7420a821302821d4a109c4190ec2290c484417d859e0c741b4854f014205f20ccc0bd03ee00a20a0cca702820d5411987548283084c3b6819902821d5c32484db0c0223843b0423384261db401e81410eae1c1c3ac84e7012e107c48442138332084c1aa823284270664109823393de1d52109c03d0a6e30142e1855b042e0bea0d1cb690ea1066601e821303321db41aa87550c26188c2c781a30ea2139c21d835d0c4a188c25685990012207c2e18643041204f429880ab12f5084e32387d90b8605cc3b141a383321db438387590a19066601e85370c620b9c383875902821d5c3008761072a205c30187630ea213ec3ec8b270a96306c322831b03e6170c2ad89150bb505ce1d989ce82831804301875117be1d840a085ff135e1d9a0a0c973028200f426d84fb09ee13fc3b18c5d056210c40cc87670b5a17bc120817283330d2c29b864702e7170c5a94163857a002208fc60d17ee0cac36540858eb21c1c0b1876d02e625bc278811f010a1d420b9c1630eda24a427841638c02269a095c16304420252031c6450c921a942e185750f3a011c031875102e618143d1806b0f2e0d2c3c9812b0efe1e920b9c75106361ea429b8b530f4a11f4082817311821e5a0b9c34b04261e4a031c6a50aea1e7432285c300c6011c2b887a90c1614dc5a98c770f49018e352860100c61a9430f885f0c021e8c32489730aea1e743c986310e1e205c3d2812b808e11f4082821280c71e5c63687a300c6193c09587a502e617fc3d480bd03132acc004417382e60f04023864f00d61d442568457031217ec324847d0636041409282f10f2505ce30f839510bd04ae3d186310e1e04aa031c63100d61d44387825d095a134426b81991552068c3d2804b0886115c1c780630f3a04ae40b85ff0f51018e2e8864f02e610dc1eb85ef00c604ac04a86810465097612e825f8c021e8a12ec03d082a17fc3d4863106c61c3c035875104ba10dc3ce88170f4a13ec1af425d80d61d4420a85ff0f5200f4318825d0d02175c20a86450c8e13dc28e81990bdd09763d8870f0a6214d427d81730f4a205c3ce4251803a1e4a126c019001e005c1c6424780d61d9a11bc76300d6218a119c4ff012508460e6840f06f9028e1b382a1173e1a5c5c587a7083a1b4204dc0a30135060e1d985f10be629344e9417389220f4410841518f5a1e5c11981730f4a060c30287a90b3224a445486290c461ec43ca84ad0bea147c0a882470c91054618d847106d2275421d81a50ea2122c0a841838f4a08cc3cc870f0f4600b45958a890306136c12389690636044c06f836683071e8c11987ad005a147c5448b2b0f4a110c3cc870f0d4a192418d836706d215d406f879d030610820b9c79704660b9c11b87a90c0a1e8c016806b09f6147c3a887d90c8a121c2eb847902e62f9a11bc23304ae187c2a08599046e24a430588a90c521ec423f8795095a147c059855284671e64387824d0f4618143d4859910861b0c1198628846f187c11b424d929a16742ca8b8d06c9091e3d684db09f6147c3d286cd0c8e170c2ba879d04872d4c120c5f7084108de3cc870f0f5e00244948599108618a43d8862309f61844119c4c10ed108c6167833112c108be238864c843f312410f868e845b1594004422587662cd4659407989fe01e2109c31b068a0bc4167879484231e8c035875083eb0aec00441e189ce19220ccc5a5196905ce324835708e21a043f841678516191a086c653068a27d413240a9815216a41a68b0281530de4054837e82130b4c65140cf8106171c01a87df0ede1fa416987b0817f038462840838aee19743018831010618043a64083867e262417d82250aee0a942b68a75057e2a0c1ba81670e06029c2b0820b0c5609ca034c7af079e1e5202ac537055614dc2a583b312ce30341d985370ab20a0c0f880bd076614dc67b85590a8e0f244b6859b0e6a08443cf403f817a14dc14f806903f207c412f85470a6e33dc60683b307060e4c041803f079a1e7c05f842d031e063467786da807f14dc1c18c0d01060ecc2ac803f00aa02fc06781990cfe11b2067c5fb0896119c45b82f1064e19ea05fc3b3084211bc22588b7022619ea02ac03f07260e0c1d9873500aa29242104055807e1a1445b8055021211b2034c8fd00d20e641c98383053e0ecc29b8cf70ab225dc1e68593017e01540868a5b019e034c37b84eb018904361d9842108de1124086871c817f164c1c983830d061a140628a4908921082034c0bd072610b436c86d50db60e0c14f83b30a6e33dc2ac89770f3e164c06285cd09d6185c196863c803f007c05f812700d205cc30480f282e714dc00f82ab181a)))) (q (q (ReplayFast.packedGroup 6 0x3743ef87b10f9a002c44c882b10820b7450485f50bf20b2c31183ff041a22342b483b3106e045467e804881bb1f7c3d8889901ba061641d888c81bb1f7c3d887cd04ee210406880dd0fd208140c2886e840b15a4005848b029e24fc082820484ef1f7c3d88215913220ec4d240dd9132083444686130fbe1ec43a585690c4a0374302886e841b1f7c41d87b0829f1a040aa814f00c20aa20dbc7cd006a06363b780c38186004a0c2c7df0ad61ec20b0c31b068a0d0c1b988150a1604140b04165891a0ed410a4161891631ba0a2c48d030a03e209fc7870d4101d6188831304ee05940b08095041a095403a80e680e301c4236403980720252038c18d00e1037625a84c705920b7406e80ef0d7204fa099c5a107b61bca061c1450366051406181b11005030e0a281a501861f7c3d880cd0f9a0b1c0a2831b05e204cc14e41ab8a6a14c427a8494828b212c0d58145179222620a2c1ab10561d2c07081450f66200a0a2c0e105a622cc3f480830f99035e0db8b9f01ae051439f41ab8356267200fc01f00790a9613d813b0302014c3c041ab87ca06ac40180e1053b22cc06687cc835720ac3a589f1138e1adc0fb836f06d209ec151809d13cd06161a181cf0355044e089818485371db4035886c851b1d74035883283df07cc0fd853719ee0b34416866f0d6e1be435481ef06ce0da45de80a1176107be36e81ef0ab503fe00c80fe850b111c06d845884e71ed43df806b0ea5091e123886681ff005c00780ff0eb5089629b8224848f091c3fd40099032002204cc099001109c6464800884df207c004426d8b6a00220cec19d0011093e127800884ab0954004422b8456002212bc3410011079612b81e484a724b4004424b98f60022124cc37001108e64fa8008842b2ccc004421190160022106c8090011082e4ab8008841330bc0044201952e00220f4c955001106b648380088317095c2df415384960022096c2b3001104ae1378008820309c4004407580ea0022078c26d0011039e1398008815f169c00440ad8b660022046c20b001101ce100800880cf0adc004401b84120022009c823011a006c039876b015e225407380ad0ffe21343e480f110d6038c26588b30f5a2f6408588cd00ce004c4ef86070176222444b86e9042903c6039876b011a006c05687ff109a1f2430485ec81cf02bc44a80730ed62f243d684c50366181c304888910d6038c57e894a815f01cc073876a815b01cc142876a80e701cc057883c80e701cc3d680ad00e61eb430188950036132c642829a815f006c0bf4073803615a4039889505721ffc01a87c917160b1c16d88b301d22edc411874311122eb40f98bd700f307fc424401b803622544e5801b112a01ce04682b90ffe020c17487c8803701cc3b580af0f5a0ae43ff80350f92006c03c88230e8611da03cc0730ed602bc3d682b90ffe00d43e4808d0012093c07888b301da01e2078c0af0f5a0ae43ff88230e8622240a98101081e225a057c01b0c1212c4435401b80e61dac2c780af0f5a006c00486071431006e046820915560b94078801b049618b449a8317056a04aa057c0730ed60ae43ff808d10461d0c0808897068a02bc2cc8153120a0842057c2b90ffe01cc3b580350f920b1c16e80730ed60ae43ff8101112e222406880ed10d615cc057883d01d20364046834510461d0c5c586250c1e04b40a289050dbe2e1c07a41458b3a035c08e412d811a0d14039876b04721d92057c4ad098a122c0e6840f015d0406039876b05721ffc01a87c9058e208c3a181ad1486222403cc60510d501ce411874301ce2254039888902021eb40708c5100f206b44b78741059a165c2c88aa305a901e604681010f5a0ae43ff80e7112a2f2444b840f031601e2080c1010ffe01ac0564101811a01cc44480e7112a04c4411812d05ca040430480d10f9221ac26589c110ee116422e85fb073a043418988d311b6239c1df412d84121824004886b1432038c3704101867e0b940a28609020224e41a889890062094c096407981c2162a039c60701ce22543d682b9051a00244828073169221aa039c20d011a1eb415c87ff112a03845e4830503d209b4124858b067e01e4039428d81ce22543d68743104603845e4829d051a225a14ec2b90ffe038403c858a851b0b744b782cd059616742ca82e317161a32145c9350011043618d84070685039e4e5860110d6023414287ff01061f244118743058e17fc0868889112e267c07381f715be002448287d681cf00040734285857201ac3d680ad8c1221aa046c08d0fca0a2c300828c811b02343e4828d015a1f94142803505390a6e2b48888811b0a3404680ad8c121eb2046c7e5051a0a1414d80d101c21dac0468105015a103c4ae8896815b0a14146829b01a203843b581cd0eca02b4046429b8fca0b3c16e428d851a1eb44358a4305350a36146886a853b0b4c3b54079881e01e2146c28d0fc90a6e3f2886b050a1f2401a876b05a61eb4146c603164a225203cc34b180201e4324428b93de2252142c7ff0fca0ae43d68285112a1824592886a850b0ae44e542818f5a0ae43ff4239847208420e1c0910386161a13bc249001104660c7811882a72da426287410dd228243148b8b03e607ec0a9426b84d6002213ac0150f6902d624684db09fa02d431e42698c262e2c31186250af6) (q (ReplayFast.packedGroup 6 0x189445b849d03b9047e5b4811f0e3e2cf409f81b102d323041b7813b030209ec04ec09d0f0104fe1c182d91769047e59e83e50bea188c4ac82cb17ae2da44f881fb05b204dc50381ff093605a4005811f13fe04fc394416986c60b5c14082c717ae18c40f7803c81bb13ec00540db8c261f8205ac0a917ba024c44440a9801602a432b888880771834246843b039e0dec05a831b0a6218ec25685c3150a163c01d4093858212340494087825a09aa02cc02d107d01460d6812d132a09aa01dc43b058a17ba016c05900a21054268802d0c0215d40b484950076036c1a1862f062612a42f3852a807718042ba805902d21254016803b082a021c21d81cf01b9036e0b486010076002c02c82630aea014420a84d1005a180c10485ff0932042406d416982d2179c0b84169882a15d402884d10c0201640d581a509ea098c01e8603028e04d408283be828f038c07087a280b300b40e6802d00a2134420a862f06fe0ac42f48058824b22d400340db8f321c3c3d4815d0f2a1e943ce861908860e5422d80eb01b6207433e8cdb0992164c368402d8c0200b420a805109a217fc01d800b0c060554092806d032605a43df40f38f3a03cc3d4402d8c02105402884d1031200b4301803b001617fc0b881470fea20343d141478b1e051c0aa4171882a0144268862e828f064c5ea8796805b00b4301803b0aea002c2ff860102aa01b43cb87f50fee2ebc3f741258f2e1fd40a38188805b014427a802d04c604942438478805b04c402884d109ea12ac20a802d0a5e0644059402d807610542ff86010c0612140058155005a05c40c989650fdd02ce29780b303a100b6016879682f7122c13240518ae2014208dc1f90d7d01462ba803b0016014420a817b02361b145fa417b8076002c20a85a50c0205540b881930fde2dac1ca841501da18bc256845c82e31fd411f87a30e5e203c3de806c82cf1a04243858682ab1fec0c9886680a3014416084150b4a18bc1bf83b50a4e174a0a5c5390b26152205dc0e3094501460288659082a0b04028809304c610542ba89530c5e15c4256841902e2305c07189a8812707341bf4051807a16c42db80ad0b1e25dc0fb8214807702ec20a803b02f6180404984d70bfe10c434f80510296059c27d85c3009a1a042ba824703ae14dc31881550e361fd440b87f682ab2d4c11b409382aa05ec300803b03d210545538019001e005c07f880707160e3404984db09f613fc519818d12a632cc01e418d886e339c0b3c5d702ce17ba049c41503d2055455380ff007619142eb86810bc6024a028c03b082a01420aac03b082a05520bdc03d031a02b42d8858f03d2066c0fb857502f60064007801712a618044db870c82f7105427b860102ba26dc0bd419b807a163c4bb818d8b6216ac01d81e9082a305c0aac4f709a2014629780b30b9500ee0f4803b09f613dc2ff80510b6202b449d8a3301fe124424589530ffa055401e40518076145c20a862e807707a420a86a5007610c421d84370a4a17fc0f08051090e05ec32486450b86175c04a819b095628cc0b98c1682ab06dc60b4051882a00ec292852902aa170c328805082ab105401d85250bfe1a9421b8047086207a40aa87fb154e1fbc29b8b53095e1fda0aac4150d4a00ec21b80470a4a10c40f480ff095e00ec20a85250a520146300833680771054324841503d2083401d82050a6206940e580510c021fd2028c213082a1a942ff87fb0a6e1fac04b831b089e038c0aa835504e604d409d810f031a1fdc2e184850ab61fbc17580510f35055610987cf05a62daa01dc20d082a1a940f4820f00d6098c2488487039605ec298803b09ae05541128571182d08563018aa8841f08340f48415041e122c0e581710a61083e0f48415041e18040b8862e841f10542d580ad041e0d54300823f0f461efc5d68246841b1054238820d041f18040cb420d83d2083c0358263090e083425684d109ae055400c800f002e289c3018720841b1054106420f882a07a4102820d8b9614c2102c4d109ae2a9a0f4c41504b9075e14687ee836f0e5402a4197863e1fd20c6c18d09ee13fc20a8651032e28cc2d88232832f105427f85a50b1a191c1488240831b1054322415589a2135c519414b882a16c426b85ef0d3e059c0cb412f82aa052c239812e82a31e4c0a887ae81bf2e2c5cf85991442096431184cd03f217c414985468147028c193836f17161c2406f418583ae1322051c84306d206a4051414f8612002a0a3c5410016113c0c981470fde15042278193122d051e1ca8541089e064c38d87eb03ee2c9c61385dd135a152c2c9859b01de0a242f8853b041e126c45b863918921f0a08ac287012903d6096837e81bb14d46148092818715d4009400b8026002c44c820d1339002e00587df0f62290c339400b81ba226400581b710061f34415874b01861dbc00a8115108227b40dc89c3117a131430780f504f6051a08ac7df0f62085406ec7df0f62002c3008ba310dd012601e80128017002c01cc5710025002e3ef87b1111a012400587e9119618044fb400b801621bc30080488017037402487cd03d2020c401806b0ede002c34081151356210424880650a8a00e208ac7df01da1ec206ec7df0f62105c06187e90ede314406887df0f6227dc3e6848b06a2053a024c18d0fbe1ec444c81850ae6) (ReplayFast.packedGroup 6 0x13e3fb80390f49012e345888b178200fc400804b009e0b2416387e7109a1f2a027c86d009e2cf43b6404f911600fc40088270e8e00d43e582c71166235416d80d1025a02e43f3824f00ca21e40008093039a05841ba404b90da222c01f8801104e1d1c02587cb058e22cc46a82db01a202e43f38b130eda013c43c806589061ab40e182570129013e00080931129012e4458537183600fc40088270e8e0b9c01a876d13e2012c43c804f0fce0b2413f833505b607cc219873d112a211c066404f806a1db419f882912720d4415f8105112a089c045404b8a6e30345a985c901f900fe02f811103161d1c413888b0f5e00e43b6816b0fce214c3e5801508ca00fc0c88537009618cc3a3844f107e00a4247806503da07dc5e88099040219a43bd807d009e025201fc7af00721db43a3882710a61f2c227801502d61f9c1b48367034a02843f981930a6e2ef401f883f00520bd40f681f7024219a201fc03f10c213b43c0419386c600f4140419186360ca41de87ca82d705ac3d7418b8c02017a0c0c8bd03110446304805e812f26ac43c40718c121eba00cc0970255003e2ba800f0b46102c00c802d03222bfa00cc5df094a064a007c5df0032003c433883902e2005c439803d1966136c0c94019805a003c20584d9003205c420585df12a6129409b4019805a12b42c7800f003205c42c784ad19ca01c41ca839302ba1cbc02281110a9207dc0f9826d093212940c087bf0c4e22cc30780368223163c2568b6280e3163c2568b72803320fc445886d072a2cb200bc0dd026d003e267840b0b1e12b408880af0492305c126800f0032005c4a9818707021c1431385f10be6183c308854700e200f2088c02d0b1e12b4088862911150446016840b031615e40c8811080e30ecc1c98071084104462c7802d0e8e209c41f803d008e14dc0c38879181a0ecc5a9897703b20a0c2e681f90df21aac45b821d089604420c3c0dd030d065e3b6888b107e038c5e9409d81ee027404a419382e204da0c8c58f095a18a207fc0ff154d0606047812e80b7068402d406f8b36130c0378393080105ce3ff802d10010486111848f00ca094c11d81210a8a147417c416988fe037423c4167810204aa0a1c47b0342050a077c2e305b603bc16587a080f318243cb87eb0e362e2c0b385f118362f5c5b48741176e07cc03c41678c121e5c5eb8b8b0fd61c6c3128623099a1b1c3e3874082a70234095414d8b8605cc02641438c62141a005c64d001504de322800a825f1924005412b8c8e002a094c4ff0015047e207800a82330d5c005410386b2002a07bc34f001502761a6800a812f0d6c0054091868a002a047c34b001502362eb800a810f1744005404d809a002a040c355001501fe32b800a80eb193c005407387de087a036c3e304e1008601c8020807f0a8401f405d87060a4a027c05d009d019e306863a80c7006c04340618a3a067202fc1930011011600487f48073050c01c404389ee002a01cc03900861cec0d880e102d1010e01c881b0e76010c0d880e106de230416e81bb05420a7c16386b2808700e440d873b0f7900e60d8836f03620384460827b18a204ec0c08137013900de07480d90f4100c6020804313d21c4a006c00d17460022006c00900d62fec036800b11c2136c00687af0026193c031400d801212f45858cab157218945c6894d143e256430783fd001a1b5c35e8031006e01fc0408991067900de25e8b0b08d100c600484bd0c4a183c5858b8d129a287c1fe86d1001a1c3c0188793169a0c9439b875f17361a5a018c00900d608d2006c4bd00d618945c6894d143e17d43078a8f07060ff41b483670dae06bc34c800d16ca00c402287071612286c00a403180d611a407b400d93220bbc13c8228801300e4009803d0026219c00480370016203c397800d017a037c436864f03320572006c0130012219c01b800b005a147c4368b6902b9002643380970ec201241b18013006e002c00480750f7e14dc01880730aea20cc046815300be218c110800c80bf303410b81ea801b00dc005807300ce00342e1855b042e08ec03085e1012a11c4640400d82a600dc005800d00c2017a046c03700160d8c3ed819707ce147a006c06700e600343df803700160234081823f0a3e17941f3828b0fb5023601b800b0f7e019c0b383e70fb6017c0468cc70c9902360978501014e09b4095405f812a140c11740318026019c386805f011a08ec2ba8563042e053404788330112024414b8295181a218c0948c7904da04ac01881d5025e193203ac0670a6e005403a870d00be023411d8575042e274c419407580e6088c573819f04a90026009803700160d8c00487bf0e561f6c0cb864f0a3e27bc436400980ea00243d1407580ea07b44ee4075901e1cbc21e87db084e21b400880ad063601d204bc867006e002c397811f10da004c016864f015a06fc0ae831f0baa18bc04b84ad0a22136c32286490d4a170c18d83550a6e156c1b687bf043604643c0411f8026219c08f815d006e002c1dd851e806f064401c886700da047c01b8191007224f201bc3630322187c318815d0a6600da0c8c191007201b20c8c80f0e5e1ef40c6cb970f4506260168012806f1e8c009815d0a3e002c01b87a303621cbc460836f018620cc15280d1049505c628f800a827f1b7c2cf86110de2))) (q (q (ReplayFast.packedGroup 6 0x19f437f800f0fce01f44e4803d0a6e086c5a985cd01322a92007c1710086046408180950876003a021c171025500c606880250012006401887990e1e004c0be85750f2a1e7402180b30a6e011c0c387a513a62f5c5c58b5304361a52018c0250032122c00480130aea00c406e8187016a1984023814f049900c60098055007a0b1c1738031022614341c28383100a2b540c18967013501564098733062900660c4802500320024022808d00d602a406b811c80330234022800900aa00642328015090e037451f80ff198a02e4172401980aa119400a848701ba009400480d7002605c408080190aea048a02ac009004a03bc3458879072a015402440ff8f9603ee5d6815081df009400480ef01ae045a077c0130aea035c3dc8725100a048206bc39512650236012804500d6002404680a9002603bc00d8575051a132c06b408d8012009407f80d1090e03740098575002e0404046804d012a011c07d41238f721c940be87d48203072c3f840ff808a01ac07f8707046e004c01e8817020103be03587070eb21d441d384b5098e33c44b18bd701de07cc3d0411d802604062ba828c81ff011408080fe822f004c2ba8027804e00f2080cc9b002615d400a8013007a205c01340ff81fe21e40098575107e049c01e40ff899603fc00d814881ff132c0098c8518da004c0188cf117ae2cac07f85970aea00f408b88170f72201408041178f82204c080c2d513b903fe6788ce516ee18a431189c7098e0472012c18901fe00943048796804b00944008b690011006606e8017003204ba07fc04502e600943f5871b0012132c0c28920804b05cc0788609004903c600480eb8e361fac286879681b715d43f780d7872a30f2012c04500121ffc51284cb072a00943ab80e308b90096265839514821fac38d813104ea009422b845d038a0a142c885970bf603ac22981ff0dae076408b40d182e2004a012c395165a29cc2638024813316142e6408782e200b4043808d029a1a0441f809905e503260b88167024902ce26686a28087053c11580d11552134c0bd400f84de003c12480430a55016e06e816908fe198405a80ff099e016c05940b5810e005a054c2630ed900961ca8bd30a9a151c59080250a760a2433686a703f9006614c81030129002605a80190152222c00487a91792032205ac0090f521fec00c873b103602a444580b50201034608c8152816b06e42628b8d176e189450485150bea183c074842505b6035c09f8628803323b405a80190152222c00487a910361cec41c80d10ff600d43b380e114262edc16e84cd09720b2416587e105c61b2419f866b041606945f140d1907202d400c80a9111600243d4881b0e7600e43b3801514262edc26684b912de22240688b9f0d8e16f420840d18dbe15f401e40b58f8a00243d480b516261d9a05ac7c50152222c00c80b50251006647680188103020417d401981a200643fd811f011e199c444401990720344054888b00121ea401c8767002a222400c803d01e21f840f288cb02de315a00cc0d1001202a444587a900721d9c00a883911122e2c40d8019076603c406d853c81a31f1409187fb00121ea444482c111661fec08f80090f52034407080ed0ece219c47b848b06fa1ab404e4123961e22242ba88891072048c097812b09b603742e1804d048621ca00cc0a9111600243d4804d003103c604080f105f6041410b86ce825300243d4881b0e76214c3fd412380121ea440d873b06360042064c0b50ecd02a605487fb00120324088c601001902a600487a910361cec06480a900421d9c01a81110f8904560418108815302a43008866815302a406787c4815302a43b3800919d21ea2088c6011486219a064c02d111102c615888ac8013002416b885e8013032405880090ff62f7403f8888819300243fd80b1091a2222058c0c917ba032400487fb02220ddc1bc80b113de1f843f681150771044600487fb012227bc3f040c980121fec064861f00121fec057809d040e182443340af839e285a004c0af0c120024301888b09960794301888b0c120024057881b0e7604443e281218996189405188430c22183c0da81a915121c72088c3630c12091c0aa808101e200541de82fb020a085c367810191da20e2078c08105f902be30484ef0012006c0e9409b90220fec1b34019903600643e2871502da05c43f0822b0256053c0818119015d006640d80190d960c6c1de401982e2026c09b814f003204a4057cc1702c6025204dc81b03b615e411580af0fc2163449382c91152184c11e83ff061e128436f40778f3a0ecc4e78c6880670404078803300ed019e09080130f5e1c3c3cc80c30f3a0ecc4c780670c7a17142e485710f5214dc088809b06d2024c3cb412192860622088c4ed09d2296c34b859703be05da07ec08f025502e605c889481f7121c0948122817303ec43680d1104e1d1c2ba8571107e222c0c28395096e26b422d844702362f4a005c00b0eda0a6c050c03900e1002e29b82030782011c05e8541007e0c6c4138747017230341d98217139e170c00587cb064e0bb4050846d0f5e112c4ee89c70cf6270c2148cd280170be4580800a8173222c43c8747002a1f2c19380a1001a31dc26d81b906de11543c040a18036182417285c110d901be212806e8133133c0ac407d87e21f9a032c04d0255) (ReplayFast.packedGroup 6 0xb3c06385fd088a15d400b4025800a005401f8173012602a200ac0130032002c4758009002a002c00486030e8e209c0148c96801b038c0d98c7080170014004800b001a1eb401680b6801b00240028929001a002c05480bf00110036006800b000a00fc0b9801d8126004a005c00b00332f74002400b80161eb43d7801d0032097a00ec00900161ebc00e875103f2097c0d984bf01c61a2200ec00b000a00fc3cb801d006a1e4a00ec00b000a04c4004803f0f5a00f43cc870f00d2186419882cf046209fc62f81a710a215bc185815f0b0a155c0ad85750f3a1d1439c400b801a00140048ba3003a008405f800a80431d1c41380210ed9007e3f5871b0042021200ec025000a2e8c00481f711aa0b8c45a8bb502962ddc2fa85fb058e0b2c166882f0706166c00e8c67003e01044b58732803f03a400f8036803b00743e54025800a00fc00481f70fd61c6c012806f176e0b6c1718411029617d416580e90d8e007e33784df096601ca00cc009007a309c636400d800a24a4004400b8c021d82002c019000a002c009807f003d0016006801900160014004812d002601fc4f68613105e02441bb40238e0e1432006c019001a180c0058031003f006c096823906fe024404e8061014e02ac031858900a1003600f86010f5e0064005800d021202440188238801b002c00f860100621db40068012803f0014004801f10da1ebc0768901072a1a2a00fc0430032002c00f87a30ec22f7c09680cf0f7e004c0568209123604240f680910622039c253840d0421007e00580cf000a002c0048049097e26fc29b8cf716160a1402687510f26051c0d9842b0276305455f810b12022b3401185fb004e007c337812b04322a2a026c4bf17be275a021c019001626fc07a823903920272018c07f1129007e18d84070139006602480090062007c00c40318c06006600c8005001200c40218a2b017e1db2018c00b001226fc018808f01fa170c09e82fa8063001400c8009001600c43a881b3137e1e4c02680530f2a0244189860102ae05740a3817480a71e64197825f036612fc60a833301c6240405d813b073a0314013404d80120014005801900621e4c3a881b30f321c3c4df897703e207e4300815d028e12fc60a8333050a2b3409d810b0cde009a018c0bf02822eb43a94019801200c400c801f8186001400f80150e8e209c01488ea8063180c00c400d801a0ddc36083788033002c0028009003200c4021c0150f5d00c601a8bad002a1f2a00cc00901860014009801900621c3c3cc802904bd00c600480050016030c009801913622eb401a801d8c021efa00cc79d175a0072006c0f701620272005c005001a002400580151002006400680c30fde1fac38d800b000a0024014c4bf0309009e34186e500ae13cc04f850e804b2e8c014400d8026030c0028009001a002c301803d017a007e41f80158b320a3a006c00b000a0024009800d002a007c3b680390f5d00360098075000a00342278009001606e4012802718ca0192013c013000a002c0dc857501e5009603a818111aa0c6c2fc806519ee066200fc599001a113c00f83c1004a14dc45386230c5207e4308860f0982010a012c17f003f068c01c81bf003e1e7200ec0270f7100560068015089e07dc5b48747033200743e581bd116a02043f3401d975a005600e81508017001400580150c06044200ac0050012002c00986030f2e005400cc601008900560768c3912010046029871c80170064005803900d60114038801900160eec002400b8032001400480250eda00c400980110f96005401e8c970a6e1d1c0058b5306d20d9c13e81c1035e1e02008c013007a01c400988270e8e00440058c968063009400c800500120114006801b002615d4644883e804b00640028009004a004c0188caf00620a3c2cb8591009a0154304825080ab06e41b788bd04f613145a68b8d173605e2026c1b906de22f413d8013171a0134368850d0d7601ec151404d8aea2012021c05d0a8d00c614785910b2e13140dc89c3117a23646088b8d04f6063c0bc4025808a00942c88597190e12f458581b9138614545c680c0804b25340224019800a002400c80450c1203ac4004019900212f400980190036036a00cc8010f2e03b449240178eda21b407188270e8e002441f819702362ad2002c017000a03e40094017800a027408f80ae800b062400c8025000a00e403880050032002401280170c1206c401c81310f2623041b7827b002605c402d85750f4a004c3cc879d029a1c8c0b3879504d200c200bc025000a005c0508018802f009400280090032113c00b859900860f0467280de8087004c0d8836f053e0a84460843f15e22e7c311831b0146034c2f8880504c200c65a9803c802f030c0d888c1087e0dbc192860903622bc401c81310f3a004c3c0817100b6014c5c787a4800b001400c80170c121d4200bc0050eda003e3838759000f14340044005804a005c00782510032002400288270f96005400981710aea021c41f81670e46001c06481f303f600f446589d316a603640f340058012004c2ba803d000714dc67b850d070a000c002838303c6201200bc6090031003e173800901f600642458025001200c43d7801302e215d40078187002e011c026400f907e1d1c4138013058e0b9c43c814d13ba07cc0fd82dd01b2)) (q (ReplayFast.packedGroup 5 0x113445b8895007a14dc2fe86910c2a0064261854707e61452008c0110c3e003c00b818c8033000c0d980051636002c099841311c9005e3008011801e0044038886c80230064001400f889e00360068003801e000c00b886d101e1cbc00480110a1a1e8a008c00f0006004411f848d10d5005e001800f005a21aa007c0170996003c008800500162a142c78013091a006a00bc0c3002d006e00d812d047201841bf4017802e02a407180110016003c004801d156a004c0c481ed091a065c11c858f00c2099a00ec603107d003e00789750009003e06180170152002400e8965001d00760c487ae802f0074008c0050006017c022897502e5003e02c883c8007004c2ba80030022004c012800f0c12005c01e80050c1a002429b8cf70052009c2aa881310a500a612887a50652019a00bc0050916183400b8029004e0ca45694029800a09443cc8714802f00140048537008e33dc63b84db13fe0ca43db850d0f25003e00780250c1203c2001c0130aea004430482e7001e004c012801704a200f417381310006002200bc7ef00f20022008c0130aea003c0128013007a001404280090a6e33dc00b8009000a14dc0428cf7008e183423f847b08ea041426d863913fe31242e286090052001404280090f2e1e643ce832d0a6e33dc0d880b302722e2c00840178c1200a400480050a6e013c3cb87990f3a0ecc5a985c50362005a014c0390fd6143200bc005001214dc67b836901662e2c1b7878b014a3432007c0130126004c2ba80250026003c3048751019a18243c980050f3a00f400b87a5021e0ecc03b846f0c6e2e4200bc0050016071c3ca803b0686005a007c0250026003c58980cd004f00243db87130a1900960098005007e05cc0498609019a00f401687af0eda1f2c41382c7001203940058109021a005e12b8164801b0064000c013000a002c006886d008a082432e803d095a00542ba8047092e005c4318001117e1efc0d2822c802f28dc0a18474802b07d400a400d800a017c00b8013001600244828027004a00340148c150ed900a6004839500160824256860308ba038c3a840258016002401280150f5e1704125402780262bb464b400d800a00340424015815a0052012cb6b1001005e00489b11486001402f8013002e00346574017944a00d44c240158412197419d806d047203d40e481950065002e004800b0b3225bc002400b8026002c475803d002a001401f817305820094071802d028a1f9c41387470012005c3e58575107e00ac0138829012d009e00483950112022c18d80090a6e151c47e859b0b2607c412d80cb01a9005e0048537089e001430c8131005a) (ReplayFast.packedGroup 3 0x130ae2001c00087eb0012000c01a87588007001c00087eb001e203c00486090f320e241c38003000a2f24413824501061f42004c007000200143db800f101e00243cc82c70c022af2004c0070002003c304880e800f000c0028bdd007d000600680170002001c3008800800f1c6c0034001802e00040058009002a004a004c003000a2f740254001801e0044004876100062f2400040098022000c0028009003e006408a802e803300140018bdd00410026008860100120064011876c8033000c5e487cb01c2000c0d98005026a041c00482c701ca2f243a382df03e619dc0078b1b0f76))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2313460 : (runProg 6 (evenMask 217) (s2313460,get4 s2313460 0) p2313460).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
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
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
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
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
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
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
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
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h28 h30 h44 h56 h58 h59 h60 h64 h84 h92 h94 h116 h122
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2313460 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4077,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u84 Z891 84),(R Z1931 u166 166),(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨(R u7 Z312 7),(R Z4149 u56 56),(R u7 Z312 7),(R u7 Z312 7)⟩,(R u7 Z1146 7),Z2251,Z3351⟩,⟨(R Z488 u78 78),(R (R Z1392 u92 92) u123 123),Z2420,Z3854⟩,⟨(R u7 Z713 7),Z1659,(R u37 Z2712 37),Z4007⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4094,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u84 Z944 84),(R u101 (R u71 Z2000 71) 101),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u7 Z342 7),Z1196,(R u37 Z2285 37),Z3443⟩,⟨Z525,Z1556,Z2468,Z3912⟩,⟨(R u71 Z749 71),Z1735,(R Z2777 u56 56),Z4024⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4113,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1028,Z2061,Z3247⟩,⟨(R u1 Z398 1),(R u84 Z1226 84),Z2343,Z3613⟩,⟨Z576,Z1581,Z2541,Z3930⟩,⟨Z778,Z1818,Z2805,Z4042⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4131,(R u84 Z184 84),(R u84 Z184 84)⟩,Z1092,Z2161,Z3310⟩,⟨(R u14 Z452 14),(R (R (R Z1313 u30 30) u58 58) u154 154),Z2386,Z3706⟩,⟨Z637,Z1603,(R (R Z2620 u59 59) u179 179),Z3951⟩,⟨(R u1 Z825 1),(R u101 Z1891 101),(R u116 Z2890 116),Z4059⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4082,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u84 Z901 84),(R u101 Z1937 101),(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨(R u71 Z321 71),(R Z4154 u56 56),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1161 71),Z2258,Z3359⟩,⟨Z497,(R (R Z1469 u30 30) u157 157),Z2434,Z3896⟩,⟨(R u7 Z720 7),(R u37 (R u1 Z1678 1) 37),(R u101 Z2736 101),Z4011⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4100,(R u1 Z45 1),(R u1 Z45 1)⟩,Z958,Z2029,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u71 Z364 71),Z1210,(R u101 Z2317 101),Z3500⟩,⟨Z538,Z1560,Z2479,Z3918⟩,⟨(R u14 Z761 14),Z1759,Z2788,Z4028⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4117,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1051,(R u57 Z2076 57),(R (R Z3260 u123 123) u125 125)⟩,⟨(R u65 Z415 65),(R u57 Z1242 57),(R u14 Z2347 14),Z3645⟩,⟨Z587,Z1585,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3936⟩,⟨Z801,(R (R (R Z1839 u44 44) u52 52) u164 164),Z2824,(R Z4046 u56 56)⟩⟩,⟨⟨⟨Z247,Z4135,Z247,Z247⟩,Z1109,(R (R (R Z2191 u44 44) u59 59) u171 171),(R Z3316 u124 124)⟩,⟨(R u14 Z457 14),Z1353,Z2394,Z3754⟩,⟨(R (R Z649 u69 69) u78 78),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u116 (R u84 Z2677 84) 116),Z3955⟩,⟨(R u65 Z849 65),(R u101 Z1898 101),Z2901,Z4064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4086,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u84 Z905 84),Z1958,(R u57 Z3111 57)⟩,⟨⟨(R u71 Z330 71),Z4160,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u71 Z1169 71),Z2267,Z3385⟩,⟨Z509,(R (R (R Z1495 u89 89) u94 94) u125 125),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3904⟩,⟨(R u71 Z733 71),Z1723,Z2758,Z4016⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4104,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u116 (R u84 Z1003 84) 116),Z2051,Z3211⟩,⟨(R u71 Z368 71),Z1217,Z2332,Z3506⟩,⟨Z546,Z1566,Z2485,Z3922⟩,⟨(R u14 Z770 14),Z1765,Z2793,Z4033⟩⟩,⟨⟨⟨Z156,Z4121,Z156,Z156⟩,Z1067,Z2124,Z3293⟩,⟨Z440,(R u57 Z1250 57),Z2358,Z3665⟩,⟨(R Z596 u92 92),Z1590,Z2594,Z3942⟩,⟨(R Z805 u78 78),(R u116 Z1852 116),Z2834,Z4051⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4140,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z1126 u94 94),Z2201,Z3320⟩,⟨Z469,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2406,Z3813⟩,⟨(R u14 Z665 14),Z1641,(R u116 (R u84 Z2686 84) 116),Z3999⟩,⟨Z871,Z1905,(R u57 Z2923 57),Z4068⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4090,(R u65 Z33 65),(R u65 Z33 65)⟩,Z932,(R u37 (R u7 Z1974 7) 37),(R u57 Z3118 57)⟩,⟨⟨(R u7 Z337 7),Z4167,(R u7 Z337 7),(R u7 Z337 7)⟩,(R u71 Z1175 71),Z2276,Z3424⟩,⟨Z519,(R (R Z1499 u89 89) u125 125),Z2463,Z3908⟩,⟨(R u71 Z742 71),Z1728,Z2771,Z4020⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4108,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u116 (R u84 Z1015 84) 116),Z2055,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u1 Z389 1),Z1222,(R u14 Z2339 14),Z3550⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1572,(R u57 Z2493 57),Z3926⟩,⟨(R u14 Z774 14),Z1791,Z2799,Z4038⟩⟩,⟨⟨⟨Z178,(R Z4125 u56 56),Z178,Z178⟩,Z1080,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3300⟩,⟨(R u14 Z446 14),Z1296,(R Z2380 u78 78),Z3689⟩,⟨(R u14 Z602 14),Z1595,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3946⟩,⟨(R u1 Z814 1),(R u37 Z1885 37),Z2847,Z4055⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u78 78),Z4145,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,(R u7 Z1135 7),(R (R Z2219 u105 105) u123 123),Z3324⟩,⟨Z481,(R (R Z1388 u89 89) u92 92),Z2412,Z3821⟩,⟨(R (R (R u14 Z678 14) u30 30) u142 142),(R (R Z1655 u92 92) u94 94),Z2700,Z4003⟩,⟨Z883,(R u37 Z1909 37),(R u57 Z2927 57),Z4072⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4078,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u84 Z892 84),(R u101 Z1932 101),(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4151,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u7 Z1148 7),Z2253,Z3352⟩,⟨(R Z491 u78 78),(R (R Z1393 u89 89) u123 123),Z2427,Z3866⟩,⟨(R u7 Z714 7),(R u37 (R u1 Z1666 1) 37),(R u37 Z2714 37),Z4008⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4095 u56 56),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u84 Z945 84),Z2011,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u7 Z343 7),(R (R Z1205 u20 20) u56 56),(R Z2299 u173 173),Z3445⟩,⟨Z526,Z1557,Z2469,Z3913⟩,⟨(R u71 Z751 71),Z1749,Z2780,Z4025⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4114,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1032,(R u57 Z2067 57),Z3257⟩,⟨(R u1 Z401 1),(R u84 Z1227 84),(R u14 Z2344 14),Z3632⟩,⟨Z577,Z1582,Z2548,(R Z3931 u56 56)⟩,⟨Z790,Z1819,Z2806,Z4043⟩⟩,⟨⟨⟨Z185,Z4132,Z185,Z185⟩,(R (R Z1098 u30 30) u150 150),(R Z2165 u105 105),(R Z3311 u124 124)⟩,⟨(R u14 Z453 14),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2388,Z3750⟩,⟨Z641,Z1606,(R u116 Z2630 116),Z3952⟩,⟨(R u1 Z827 1),(R u101 Z1892 101),(R u116 Z2891 116),Z4060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4083,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u84 Z902 84),(R u101 Z1939 101),(R (R u122 Z2998 122) u124 124)⟩,⟨⟨(R u71 Z322 71),Z4156,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u71 Z1163 71),Z2260,Z3372⟩,⟨Z499,(R (R Z1470 u30 30) u157 157),Z2435,Z3901⟩,⟨(R u7 Z722 7),(R u101 (R u65 Z1692 65) 101),(R u101 Z2742 101),Z4012⟩⟩,⟨⟨⟨(R Z61 u130 130),Z4101,(R Z61 u130 130),(R Z61 u130 130)⟩,Z969,(R Z2034 u56 56),(R u122 Z3195 122)⟩,⟨(R u71 Z365 71),Z1212,(R (R Z2325 u105 105) u125 125),Z3501⟩,⟨Z540,Z1562,Z2482,Z3919⟩,⟨(R u14 Z762 14),Z1761,Z2790,Z4029⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4118,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1054,(R u57 Z2080 57),(R Z3262 u123 123)⟩,⟨(R u65 Z418 65),(R u57 Z1244 57),(R u14 Z2348 14),Z3651⟩,⟨(R Z593 u92 92),Z1586,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3937⟩,⟨Z802,(R (R (R Z1842 u44 44) u52 52) u164 164),(R Z2829 u56 56),Z4048⟩⟩,⟨⟨⟨(R u14 Z261 14),(R Z4136 u56 56),(R u14 Z261 14),(R u14 Z261 14)⟩,(R Z1123 u94 94),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3317⟩,⟨(R u14 Z458 14),Z1355,Z2395,Z3756⟩,⟨(R u14 Z653 14),(R (R (R Z1630 u30 30) u64 64) u160 160),(R u116 (R u84 Z2680 84) 116),(R Z3956 u56 56)⟩,⟨(R (R Z859 u89 89) u113 113),(R u101 Z1899 101),(R u116 Z2902 116),Z4065⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4087,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u84 Z906 84),(R u37 (R u7 Z1962 7) 37),(R u57 Z3112 57)⟩,⟨⟨(R u71 Z331 71),Z4161,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u71 Z1171 71),(R Z2270 u124 124),Z3386⟩,⟨Z512,(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3905⟩,⟨(R u71 Z736 71),Z1724,Z2760,Z4017⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4105,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u116 (R u84 Z1006 84) 116),Z2052,Z3225⟩,⟨(R u71 Z369 71),(R u84 Z1219 84),(R u14 Z2333 14),Z3524⟩,⟨Z547,Z1568,Z2486,Z3923⟩,⟨(R u14 Z771 14),Z1773,Z2794,Z4034⟩⟩,⟨⟨⟨Z159,Z4122,Z159,Z159⟩,(R Z1072 u69 69),Z2126,Z3294⟩,⟨(R u14 Z441 14),(R u57 Z1251 57),Z2366,Z3666⟩,⟨(R Z597 u92 92),Z1591,Z2606,Z3943⟩,⟨(R Z806 u78 78),(R u116 Z1856 116),Z2836,Z4052⟩⟩,⟨⟨⟨Z285,Z4141,Z285,Z285⟩,(R Z1128 u94 94),Z2203,Z3321⟩,⟨Z470,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2408,Z3816⟩,⟨(R (R (R u14 Z673 14) u30 30) u142 142),Z1642,(R u116 (R u84 Z2689 84) 116),Z4000⟩,⟨Z873,(R u37 Z1906 37),(R u57 Z2924 57),Z4069⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4091,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z935,(R u101 (R u71 Z1988 71) 101),(R u57 Z3123 57)⟩,⟨(R u7 Z339 7),Z1177,(R u37 Z2278 37),Z3425⟩,⟨Z520,Z1553,Z2464,Z3909⟩,⟨(R u71 Z745 71),Z1729,Z2772,Z4021⟩⟩,⟨⟨⟨Z87,Z4109,Z87,Z87⟩,(R (R u84 Z1017 84) u92 92),Z2057,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u1 Z392 1),Z1223,Z2340,Z3551⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1574,(R u57 Z2497 57),Z3927⟩,⟨Z775,Z1813,Z2800,Z4039⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4128,(R u84 Z179 84),(R u84 Z179 84)⟩,Z1083,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3304⟩,⟨(R u14 Z447 14),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2382,Z3690⟩,⟨(R u14 Z605 14),Z1597,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3947⟩,⟨(R u1 Z817 1),(R u37 (R Z1888 u5 5) 37),Z2853,Z4056⟩⟩,⟨⟨⟨(R u7 Z303 7),Z4146,(R u7 Z303 7),(R u7 Z303 7)⟩,(R u7 Z1137 7),(R (R Z2220 u105 105) u123 123),Z3325⟩,⟨Z482,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2414,Z3823⟩,⟨Z705,(R Z1656 u94 94),(R u37 Z2703 37),Z4004⟩,⟨Z884,(R u37 Z1910 37),(R u57 Z2928 57),Z4073⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4079,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u84 Z894 84),(R u101 Z1933 101),(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨(R u71 Z319 71),Z4152,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u7 Z1149 7),Z2254,Z3353⟩,⟨Z493,Z1447,Z2430,Z3868⟩,⟨(R u7 Z716 7),(R u37 (R u1 Z1672 1) 37),(R u37 Z2716 37),Z4009⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4096 u56 56),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u84 Z948 84),Z2022,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u7 Z344 7),(R (R Z1207 u20 20) u56 56),(R u101 Z2304 101),Z3446⟩,⟨Z529,Z1558,Z2472,Z3915⟩,⟨Z758,Z1753,Z2781,Z4026⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4115,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1046 u5 5),(R u57 Z2070 57),(R (R Z3258 u123 123) u125 125)⟩,⟨(R u1 Z405 1),Z1228,(R u14 Z2345 14),Z3635⟩,⟨Z579,Z1583,Z2560,(R Z3932 u56 56)⟩,⟨Z791,Z1822,Z2817,Z4044⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4133,(R u84 Z187 84),(R u84 Z187 84)⟩,(R (R Z1101 u30 30) u150 150),Z2170,(R Z3312 u124 124)⟩,⟨Z454,(R (R (R Z1335 u89 89) u92 92) u94 94),Z2389,Z3752⟩,⟨Z644,Z1614,(R (R Z2646 u113 113) u123 123),Z3953⟩,⟨(R u65 Z840 65),(R u101 Z1895 101),(R u116 Z2896 116),(R Z4061 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4084,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u84 Z903 84),(R u101 Z1940 101),(R u57 Z3106 57)⟩,⟨⟨(R u71 Z327 71),Z4157,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u71 Z1165 71),Z2262,Z3382⟩,⟨Z500,(R (R Z1471 u30 30) u157 157),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3902⟩,⟨(R u7 Z723 7),(R u101 (R u65 Z1698 65) 101),(R (R Z2748 u113 113) u125 125),(R Z4013 u56 56)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4102,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u84 Z997 84),(R Z2035 u56 56),(R u122 Z3201 122)⟩,⟨(R u71 Z366 71),(R u84 Z1213 84),Z2329,Z3503⟩,⟨Z541,Z1563,Z2483,Z3920⟩,⟨Z764,Z1762,Z2791,(R Z4030 u56 56)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4119,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1058,Z2086,(R (R Z3263 u123 123) u125 125)⟩,⟨(R u65 Z424 65),(R u57 Z1245 57),(R u14 Z2349 14),Z3661⟩,⟨Z594,Z1588,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3938⟩,⟨Z803,(R (R (R Z1843 u44 44) u52 52) u164 164),(R Z2830 u56 56),Z4049⟩⟩,⟨⟨⟨(R u14 Z264 14),Z4138,(R u14 Z264 14),(R u14 Z264 14)⟩,(R Z1124 u94 94),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3318⟩,⟨(R u14 Z459 14),Z1358,Z2401,Z3757⟩,⟨(R u14 Z656 14),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u116 (R u84 Z2683 84) 116),Z3958⟩,⟨Z864,(R u101 Z1901 101),(R u116 Z2903 116),Z4066⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4088,(R u65 Z31 65),(R u65 Z31 65)⟩,Z907,(R u37 (R u7 Z1971 7) 37),(R u57 Z3116 57)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4163 u56 56),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u71 Z1172 71),(R Z2273 u124 124),Z3388⟩,⟨Z514,(R (R Z1497 u94 94) u125 125),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3906⟩,⟨(R u71 Z739 71),Z1726,Z2762,Z4018⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4106,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u116 (R u84 Z1009 84) 116),Z2053,Z3226⟩,⟨Z386,(R u84 Z1220 84),Z2335,Z3545⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1569,Z2487,Z3924⟩,⟨(R u14 Z772 14),Z1787,Z2795,Z4035⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4123,(R Z162 u20 20),(R Z162 u20 20)⟩,(R Z1075 u69 69),Z2135,Z3298⟩,⟨Z443,(R u57 Z1253 57),Z2367,Z3668⟩,⟨(R Z598 u92 92),Z1592,Z2607,Z3944⟩,⟨(R Z808 u78 78),(R u116 Z1861 116),Z2837,Z4053⟩⟩,⟨⟨⟨Z289,Z4142,Z289,Z289⟩,Z1129,(R (R Z2217 u105 105) u123 123),Z3322⟩,⟨Z476,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2409,Z3818⟩,⟨(R (R (R u14 Z675 14) u30 30) u142 142),(R (R Z1653 u92 92) u94 94),(R u116 (R u84 Z2692 84) 116),Z4001⟩,⟨Z881,(R u37 Z1907 37),(R u57 Z2925 57),Z4070⟩⟩⟩,⟨⟨⟨⟨Z35,Z4092,Z35,Z35⟩,(R Z938 u20 20),(R u101 (R u71 Z1997 71) 101),(R u57 Z3124 57)⟩,⟨(R u7 Z340 7),Z1182,(R u37 Z2281 37),Z3427⟩,⟨Z522,Z1554,Z2466,Z3910⟩,⟨(R u71 Z746 71),Z1732,Z2773,Z4022⟩⟩,⟨⟨⟨Z88,(R Z4110 u56 56),Z88,Z88⟩,Z1023,Z2059,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u1 Z395 1),Z1224,Z2341,Z3608⟩,⟨Z573,Z1579,(R u57 Z2499 57),Z3928⟩,⟨Z776,Z1814,Z2801,Z4040⟩⟩,⟨⟨⟨Z180,Z4129,Z180,Z180⟩,Z1088,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3305⟩,⟨Z450,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2383,Z3696⟩,⟨(R u14 Z609 14),Z1598,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3948⟩,⟨(R u1 Z821 1),(R u101 Z1889 101),Z2855,Z4057⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4147,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u7 Z1139 7),(R (R Z2222 u105 105) u123 123),Z3327⟩,⟨Z486,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2415,Z3824⟩,⟨(R u7 Z707 7),(R Z1657 u92 92),(R u37 Z2706 37),Z4005⟩,⟨(R Z885 u20 20),(R u37 Z1911 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4074⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4080,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z895,(R u101 Z1935 101),(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨(R u71 Z320 71),Z4153,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u71 Z1158 71),Z2256,Z3357⟩,⟨Z496,(R (R Z1468 u30 30) u157 157),Z2432,Z3895⟩,⟨(R u7 Z719 7),(R u37 (R u1 Z1677 1) 37),(R u101 Z2729 101),Z4010⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4099,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u84 Z952 84),Z2026,(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨(R u71 Z362 71),(R u84 Z1209 84),(R u101 Z2311 101),Z3488⟩,⟨Z535,Z1559,Z2476,Z3916⟩,⟨(R u14 Z759 14),Z1756,Z2783,Z4027⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4116,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1050,(R u57 Z2074 57),(R (R Z3259 u123 123) u125 125)⟩,⟨(R Z410 u137 137),(R u57 Z1239 57),Z2346,Z3644⟩,⟨Z581,Z1584,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3935⟩,⟨Z794,Z1831,Z2821,Z4045⟩⟩,⟨⟨⟨Z189,Z4134,Z189,Z189⟩,Z1106,Z2183,(R Z3313 u124 124)⟩,⟨Z456,Z1341,Z2392,Z3753⟩,⟨(R (R Z647 u69 69) u78 78),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u116 Z2674 116),Z3954⟩,⟨(R u65 Z843 65),(R u101 Z1896 101),(R u116 Z2897 116),Z4063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4085,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u84 Z904 84),(R u101 Z1941 101),(R u57 Z3110 57)⟩,⟨⟨(R u71 Z328 71),(R Z4158 u56 56),(R u71 Z328 71),(R u71 Z328 71)⟩,(R u71 Z1167 71),Z2264,Z3384⟩,⟨Z503,(R (R Z1472 u30 30) u157 157),(R (R Z2457 u44 44) u176 176),Z3903⟩,⟨(R u7 Z725 7),Z1712,Z2753,Z4015⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4103,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u116 (R u84 Z1000 84) 116),Z2048,(R (R Z3208 u94 94) u125 125)⟩,⟨(R u71 Z367 71),(R u84 Z1215 84),Z2330,Z3505⟩,⟨Z545,Z1565,Z2484,Z3921⟩,⟨Z768,Z1763,Z2792,Z4032⟩⟩,⟨⟨⟨Z141,Z4120,Z141,Z141⟩,Z1060,Z2117,Z3292⟩,⟨(R (R Z436 u89 89) u105 105),(R u57 Z1248 57),Z2356,Z3663⟩,⟨(R Z595 u92 92),Z1589,(R u122 (R u116 Z2582 116) 122),Z3941⟩,⟨Z804,(R (R (R Z1844 u44 44) u52 52) u164 164),Z2833,Z4050⟩⟩,⟨⟨⟨(R u14 Z267 14),Z4139,(R u14 Z267 14),(R u14 Z267 14)⟩,Z1125,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3319⟩,⟨Z460,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2404,Z3810⟩,⟨(R u14 Z659 14),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u116 Z2685 116),Z3959⟩,⟨Z869,(R u101 (R Z1904 u69 69) 101),Z2909,Z4067⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4089,(R u65 Z32 65),(R u65 Z32 65)⟩,Z917,(R u37 (R u7 Z1973 7) 37),(R u57 Z3117 57)⟩,⟨⟨Z334,(R Z4164 u56 56),Z334,Z334⟩,(R u71 Z1174 71),(R Z2275 u124 124),Z3390⟩,⟨Z515,(R (R (R Z1498 u89 89) u94 94) u125 125),Z2462,Z3907⟩,⟨(R u71 Z740 71),Z1727,Z2770,Z4019⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4107,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u116 (R u84 Z1012 84) 116),Z2054,Z3231⟩,⟨Z387,(R u84 Z1221 84),(R u14 Z2336 14),Z3547⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1571,(R u57 Z2490 57),Z3925⟩,⟨(R u14 Z773 14),Z1788,Z2796,Z4036⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4124 u56 56),(R Z164 u20 20),(R Z164 u20 20)⟩,Z1076,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3299⟩,⟨Z444,Z1288,Z2369,Z3670⟩,⟨Z599,Z1594,Z2613,Z3945⟩,⟨Z811,Z1866,Z2841,Z4054⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u78 78),(R Z4143 u56 56),(R (R Z295 u69 69) u78 78),(R (R Z295 u69 69) u78 78)⟩,(R u7 Z1132 7),(R Z2218 u105 105),Z3323⟩,⟨Z480,Z1384,Z2411,Z3820⟩,⟨(R (R (R u14 Z676 14) u30 30) u142 142),(R (R Z1654 u92 92) u94 94),(R (R u116 Z2694 116) u124 124),Z4002⟩,⟨Z882,(R u37 Z1908 37),(R u57 Z2926 57),Z4071⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4093,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z940 u20 20),(R u101 (R u71 Z1999 71) 101),Z3158⟩,⟨(R u7 Z341 7),Z1184,(R u37 Z2284 37),Z3430⟩,⟨Z523,Z1555,Z2467,Z3911⟩,⟨(R u71 Z748 71),Z1734,(R Z2776 u56 56),Z4023⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4112,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1025,Z2060,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u1 Z396 1),(R u84 Z1225 84),(R u14 Z2342 14),Z3610⟩,⟨Z574,Z1580,(R u57 Z2503 57),Z3929⟩,⟨Z777,Z1817,Z2804,Z4041⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4130,(R u84 Z181 84),(R u84 Z181 84)⟩,Z1089,Z2154,Z3306⟩,⟨(R u14 Z451 14),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2385,Z3703⟩,⟨(R Z625 u5 5),Z1600,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3950⟩,⟨(R u1 Z823 1),(R u101 Z1890 101),(R u116 Z2886 116),Z4058⟩⟩,⟨⟨⟨(R u7 Z311 7),Z4148,(R u7 Z311 7),(R u7 Z311 7)⟩,(R u7 Z1145 7),Z2250,Z3328⟩,⟨(R Z487 u78 78),(R (R (R Z1391 u89 89) u92 92) u123 123),Z2418,Z3825⟩,⟨(R u7 Z710 7),(R (R Z1658 u92 92) u94 94),(R u37 Z2708 37),Z4006⟩,⟨(R Z887 u20 20),(R u37 Z1913 37),(R u122 (R u121 Z2977 121) 122),(R Z4075 u56 56)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2313460 ok2313460)
