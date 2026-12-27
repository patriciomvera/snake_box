import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1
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
private def s2478474 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 14228676692) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 59927477755949) (lf 136904298930389) (lf 115457138711704186634747998)) (node (lf 14027202705) (lf 1387137825643986964) (lf 106390194929471083827036192) (lf 3457321)) (node (lf 120409073885339) (lf 12953460897) (lf 16040943787) (lf 3408231)) (node (lf 11208532131) (lf 1695943) (lf 1085498367919390896) (lf 17046683655))) (node (node (node (lf 11074084997) (lf 15436734566) (lf 11074084997) (lf 11074084997)) (lf 3288719399) (lf 16846119067) (lf 8658083937)) (node (lf 1220629) (lf 1573044) (lf 13060772241828601151522) (lf 3424567)) (node (lf 121506572181645) (lf 117111747289221) (lf 15906480301) (lf 3506545)) (node (lf 12148121765) (lf 1080987069898670284) (lf 2023603) (lf 98967589650476))) (node (node (node (lf 1630343) (lf 131956831289446) (lf 1630343) (lf 1630343)) (lf 3288719405) (lf 121510733455517) (lf 3522821)) (node (lf 99516339626131) (lf 1126004372998013082) (lf 61029942616103) (lf 3342663)) (node (lf 6375858207) (lf 1695949) (lf 140203907735727) (lf 3383707)) (node (lf 7046750245) (lf 12544182333624451366932) (lf 2089207) (lf 13087703092))) (node (node (lf 1433745) (lf 3557187619) (lf 123710025195679) (lf 3195163)) (node (lf 2214780949) (lf 8523341883) (lf 7584161895) (lf 3490133)) (node (lf 6509830173) (lf 14832771277) (lf 62129722499121) (lf 1572999)) (node (lf 129204361732267) (lf 14967005383) (lf 17114816747) (lf 126456320278586)))) (node (node (node (node (lf 1597573) (lf 15436636262) (lf 1597573) (lf 1597573)) (lf 90673421238059478307602444) (lf 6241869851) (lf 115457138711701987074490430)) (node (lf 1812111379) (lf 12148170901) (lf 123709890961617) (lf 3309867)) (node (lf 981871590655615122) (lf 680003) (lf 62129722712109) (lf 3539303)) (node (lf 12013854883) (lf 6510223437) (lf 974931) (lf 102265050841116))) (node (node (node (lf 13221601413) (lf 2031823) (lf 13221601413) (lf 13221601413)) (lf 7449468971) (lf 6510321755) (lf 3195139)) (node (lf 29139004465171) (lf 94905178124558541550665754) (lf 15772475619) (lf 3359035)) (node (lf 990879889489084556) (lf 1630279) (lf 69826572574827) (lf 3252619)) (node (lf 1368103) (lf 6107603027) (lf 1859795) (lf 13087637548))) (node (node (node (lf 24740957921293) (lf 139654083887216) (lf 24740957921293) (lf 24740957921293)) (lf 7583703057) (lf 121510330736797) (lf 3244303)) (node (lf 117108525670533) (lf 4094124085) (lf 108203214782563847118798886) (lf 3457353)) (node (lf 12819112095) (lf 1794255) (lf 9372026984762366017742) (lf 3506559)) (node (lf 162734700544036) (lf 117112149942421) (lf 16712016089) (lf 123157382692916))) (node (node (lf 1695903) (lf 417811) (lf 17114587355) (lf 3375389)) (node (lf 153937533730838) (lf 11732696719070832476190) (lf 16175145191) (lf 3277151)) (node (lf 106113677910173) (lf 15906480325) (lf 111225344864161882050265136) (lf 1105999)) (node (lf 102816082649251) (lf 1108007568621060246) (lf 16846119099) (lf 1572931)))) (node (node (node (node (lf 1597587) (lf 2031811) (lf 1597587) (lf 1597587)) (lf 130303739125925) (lf 14967087323) (lf 140204578693311)) (node (lf 10403094675) (lf 4228177943) (lf 8302034753247350751392) (lf 3375413)) (node (lf 85837127663781805736280084) (lf 1728707) (lf 7315497005) (lf 3211631)) (node (lf 3557072931) (lf 7584096337) (lf 1007667) (lf 10469629980))) (node (node (node (lf 7231862348606289805445) (lf 126458065109076) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11745452199) (lf 53332555767837) (lf 3293443)) (node (lf 3557007381) (lf 105015911211163) (lf 15906660549) (lf 3522875)) (node (lf 2214846491) (lf 12101532535098593296452) (lf 69826438324327) (lf 3375485)) (node (lf 6912598055) (lf 14295916691) (lf 2023543) (lf 123156845821996))) (node (node (lf 95118293082253) (lf 106114751766673) (lf 1008927826794610844) (lf 3457297)) (node (lf 954848892909928580) (lf 33538661785629) (lf 128108608413863) (lf 3244363)) (node (lf 14966579355) (lf 1925339) (lf 1974385) (lf 10470088732)) (node (lf 25841543503907) (lf 990910679573217476) (lf 1007723) (lf 139650057355316))) (node (node (lf 3288604689) (lf 12148170899) (lf 1843297) (lf 3522847)) (node (lf 32437539397651) (lf 140200686117039) (lf 136355549880550) (lf 3408225)) (node (lf 123705863938193) (lf 15906480269) (lf 132507192107217) (lf 15033171975)) (node (lf 1053944578930204834) (lf 1777753) (lf 1711438235333132380) (lf 14228652116)))) (node (node (node (node (lf 2483200005) (lf 14228774996) (lf 2483200005) (lf 2483200005)) (lf 1062946280693907620) (lf 14967070931) (lf 1148555359906676926)) (node (lf 14161207443) (lf 1396180759832051734) (lf 1013430876934635680) (lf 3506485)) (node (lf 121506840682651) (lf 5704818693) (lf 15906726061) (lf 3408241)) (node (lf 99517413499043) (lf 132506252353741) (lf 13651140118577370775602) (lf 126454307012636))) (node (node (node (lf 581639) (lf 126458870415456) (lf 581639) (lf 581639)) (lf 16040452263) (lf 6241820701) (lf 3449251)) (node (lf 5704687637) (lf 138001260044443) (lf 127558517031076) (lf 3547567)) (node (lf 2080595991) (lf 1477237858288402502) (lf 132507192090855) (lf 3473789)) (node (lf 127005338427555) (lf 1744981) (lf 17114800375) (lf 139649520484396))) (node (node (lf 918828892453707908) (lf 1080969475564880016) (lf 12913153249393756454942) (lf 3424537)) (node (lf 1237015) (lf 11658617006051033448476) (lf 9076843046387410583718) (lf 3375445)) (node (lf 1318945) (lf 7315497029) (lf 70926084202545) (lf 12080701492)) (node (lf 58827831877675) (lf 14564352199) (lf 8523833435) (lf 12482895930))) (node (node (lf 10805715085) (lf 1482805) (lf 70925010313249) (lf 3391779)) (node (lf 102815008792731) (lf 1144019871287591070) (lf 16040960235) (lf 3514795)) (node (lf 1008911880453079184) (lf 647239) (lf 132507057660081) (lf 16107044871)) (node (lf 59926672416811) (lf 794713) (lf 1711438234393477180) (lf 2031808))))) (node (node (node (node (node (lf 1106053) (lf 15033172035) (lf 1106053) (lf 1106053)) (lf 59927477723173) (lf 136354476007636) (lf 115457138711704186634747966)) (node (lf 7674638256168252833928) (lf 11363464594523139899412) (lf 106390194929469984315408416) (lf 3506473)) (node (lf 102815008776339) (lf 106115624206496) (lf 9224444023324234498218) (lf 3424615)) (node (lf 11476967587) (lf 1827023) (lf 1085498367650955440) (lf 17046757502))) (node (node (node (lf 13221568645) (lf 16107044943) (lf 13221568645) (lf 13221568645)) (lf 4228259887) (lf 9224371956933029675162) (lf 70927023743073)) (node (lf 1946329107) (lf 2031796) (lf 1892579) (lf 3473719)) (node (lf 720662262378037388) (lf 13758931077) (lf 1080994218401956012) (lf 3539313)) (node (lf 11611185285) (lf 1008921229322190992) (lf 2056419) (lf 102266124582956))) (node (node (node (lf 9195012228) (lf 16644882534) (lf 9195012228) (lf 9195012228)) (lf 7583703087) (lf 123709890928845) (lf 3547567)) (node (lf 117108525670547) (lf 1126002723126591642) (lf 61029808365639) (lf 3375433)) (node (lf 86441664369572614550798358) (lf 1679555) (lf 140203773485287) (lf 3408255)) (node (lf 7046832167) (lf 12544200349672429617172) (lf 2023655) (lf 12080242740))) (node (node (lf 1302663) (lf 3557187603) (lf 17114603743) (lf 3244315)) (node (lf 1261056276323024916) (lf 69823216705583) (lf 7584161895) (lf 3539285)) (node (lf 53328528777233) (lf 15906513101) (lf 70926084153393) (lf 1105987)) (node (lf 102815948431523) (lf 14967005335) (lf 17114816731) (lf 131953878499386)))) (node (node (node (node (lf 1204359) (lf 16107044931) (lf 1204359) (lf 1204359)) (lf 97318390292645) (lf 6376087579) (lf 115457101795695841518534718)) (node (lf 5570207763) (lf 99517816152213) (lf 123709890896033) (lf 3375405)) (node (lf 981886983952621714) (lf 811075) (lf 7315742765) (lf 3359083)) (node (lf 8338730055520019054755) (lf 7583965261) (lf 974899) (lf 12886179868))) (node (node (node (lf 11074183301) (lf 17046683727) (lf 11074183301) (lf 11074183301)) (lf 7449600047) (lf 6241869909) (lf 3227907)) (node (lf 46731190509587) (lf 94905178115550791936065562) (lf 15504007331) (lf 3391803)) (node (lf 990878240020267148) (lf 12027736546106338197510) (lf 69826572574823) (lf 3449251)) (node (lf 319523) (lf 5704933395) (lf 1859763) (lf 11543371820))) (node (node (node (lf 24740957888517) (lf 17047683198) (lf 24740957888517) (lf 24740957888517)) (lf 106114751783085) (lf 1008927827197329612) (lf 3260687)) (node (lf 117110136348821) (lf 33539064438813) (lf 108203214755541699262988326) (lf 3490121)) (node (lf 14966595743) (lf 1925327) (lf 8855513644349823500462) (lf 3539327)) (node (lf 162734700625958) (lf 121510599237829) (lf 136905708339416) (lf 126455917625396))) (node (node (lf 927837191354318982) (lf 3959840803) (lf 140202699612319) (lf 3391773)) (node (lf 153937533730836) (lf 106115691405487) (lf 16712016103) (lf 3318163)) (node (lf 123705863954589) (lf 13758931085) (lf 111225898279995991730552880) (lf 1695879)) (node (lf 129205167055019) (lf 1108004269683425430) (lf 1144052309766652090) (lf 1597632)))) (node (node (node (node (lf 1597603) (lf 17046683715) (lf 1597603) (lf 1597603)) (lf 130303739125901) (lf 14832853203) (lf 1148555360443678942)) (node (lf 14161191059) (lf 7986274327) (lf 1013431976714764448) (lf 3391797)) (node (lf 85837127663781805736230924) (lf 1859779) (lf 13429734148749316948012) (lf 3285391)) (node (lf 3557138469) (lf 6510223377) (lf 811091) (lf 13892812828))) (node (node (node (lf 1105927) (lf 131955623329876) (lf 1105927) (lf 1105927)) (lf 12819226795) (lf 6510321741) (lf 3326211)) (node (lf 5704491029) (lf 138001528610987) (lf 15906414757) (lf 3277117)) (node (lf 2214846487) (lf 1477229061658427460) (lf 69826438291503) (lf 3391869)) (node (lf 843815) (lf 1794259) (lf 8523800679) (lf 126455380754476))) (node (node (lf 95118293049477) (lf 132504104607917) (lf 1826911) (lf 3490065)) (node (lf 954862087519248530) (lf 4094074925) (lf 9076870068535266394310) (lf 3260747)) (node (lf 12819095703) (lf 1053962173398220994) (lf 70926084202605) (lf 11543085063)) (node (lf 32438747504683) (lf 990910679573217428) (lf 1007707) (lf 12886425658))) (node (node (lf 5436088337) (lf 12550824099) (lf 53332690051153) (lf 3178785)) (node (lf 50031738724379) (lf 140200686117023) (lf 7315742763) (lf 3440993)) (node (lf 123708011454621) (lf 8707854109071898083468) (lf 132507192107185) (lf 15033491552)) (node (lf 1053944579064422562) (lf 6510288981) (lf 1711438235333132348) (lf 15033958496)))) (node (node (node (node (lf 4630814725) (lf 15033172047) (lf 4630814725) (lf 4630814725)) (lf 1062946280693907596) (lf 16846151899) (lf 1148553160883421374)) (node (lf 12013756563) (lf 1396180759026647062) (lf 1859683) (lf 3522869)) (node (lf 86322065875085) (lf 46734412128261) (lf 16175177933) (lf 3441009)) (node (lf 11611185315) (lf 123709085556881) (lf 2056439) (lf 131951865233436))) (node (node (node (lf 1122439) (lf 131956428636256) (lf 1122439) (lf 1122439)) (lf 16040583343) (lf 6241755165) (lf 3457285)) (node (lf 29139004465157) (lf 855786745484361882) (lf 129757540286628) (lf 3227973)) (node (lf 6375596059) (lf 1477237858288402500) (lf 140203907735787) (lf 3506557)) (node (lf 95668720124038) (lf 51132995510293) (lf 16712130791) (lf 102266661453876))) (node (node (lf 9961593105864873607174) (lf 1466419) (lf 12913288357382577569822) (lf 3473689)) (node (lf 188435) (lf 1564735) (lf 9076870068535266164902) (lf 3391829)) (node (lf 2214846493) (lf 7315628109) (lf 62129856716849) (lf 12482723847)) (node (lf 10994736874783114616866) (lf 14967054535) (lf 8523833403) (lf 13893058618))) (node (node (lf 14026940557) (lf 33538661720085) (lf 70925010214945) (lf 3375401)) (node (lf 120407194837147) (lf 1144019321196232862) (lf 16846266603) (lf 3539297)) (node (lf 1335331) (lf 778319) (lf 1085498367919587536) (lf 16107233392)) (node (lf 59926403964965) (lf 15101272277) (lf 2089087) (lf 17047224446))))) (node (node (node (node (node (lf 1204357) (lf 15033983072) (lf 1204357) (lf 1204357)) (lf 59927477723149) (lf 1794139) (lf 115457138711704186634616894)) (node (lf 1204243) (lf 1387141674136010772) (lf 123710025212121) (lf 3522857)) (node (lf 120409073901723) (lf 565315) (lf 1941613) (lf 3457383)) (node (lf 12013838499) (lf 1958095) (lf 1085497268139327664) (lf 94568469331996))) (node (node (node (lf 10000375941) (lf 16107823216) (lf 10000375941) (lf 10000375941)) (lf 7449485359) (lf 1810525) (lf 8657969249)) (node (lf 3556941843) (lf 1531963) (lf 1925347) (lf 3506487)) (node (lf 8117288054694580748428) (lf 14295801989) (lf 1957999) (lf 3359091)) (node (lf 12148056197) (lf 1080978823360118928) (lf 2056403) (lf 12886310956))) (node (node (node (lf 9664798854) (lf 139653412798566) (lf 9664798854) (lf 9664798854)) (lf 3288702993) (lf 123709890928797) (lf 3162383)) (node (lf 117110136283283) (lf 33539064504365) (lf 61029808365607) (lf 3408201)) (node (lf 10805829787) (lf 1794253) (lf 140203773485231) (lf 3441023)) (node (lf 162730942447652) (lf 119311307530437) (lf 16712130793) (lf 13893009460))) (node (node (lf 1433735) (lf 483379) (lf 15101321375) (lf 3293467)) (node (lf 1261056276323024916) (lf 8523341871) (lf 860263) (lf 3490139)) (node (lf 6509830161) (lf 14027432077) (lf 111225898279995991999184976) (lf 1597575)) (node (lf 129204227498147) (lf 1108007568621060294) (lf 17114816699) (lf 16644522042)))) (node (node (node (node (lf 1335431) (lf 16107724912) (lf 1335431) (lf 1335431)) (lf 97318390292621) (lf 6107586587) (lf 140204578824415)) (node (lf 1812127763) (lf 12148056213) (lf 123709622460577) (lf 3457325)) (node (lf 1286173) (lf 1614019) (lf 7584194637) (lf 3441003)) (node (lf 1351717) (lf 62128917192781) (lf 1007715) (lf 10469531676))) (node (node (node (lf 13221666949) (lf 17047347326) (lf 13221666949) (lf 13221666949)) (lf 11879702695) (lf 6241869853) (lf 3252619)) (node (lf 46732801122323) (lf 94905178124557991190806554) (lf 15772442787) (lf 3440955)) (node (lf 990879889489035404) (lf 1035941177349128326) (lf 62129856897071) (lf 3187075)) (node (lf 6912532515) (lf 1745107) (lf 1728691) (lf 13892943916))) (node (node (lf 86321394720901) (lf 132503030849709) (lf 1008927827197329564) (lf 3326223)) (node (lf 117110136283269) (lf 4094124077) (lf 108203214782563847118569510) (lf 3539273)) (node (lf 10671579287) (lf 1794243) (lf 9372026984762365821102) (lf 3309953)) (node (lf 162734700625956) (lf 119311307415701) (lf 2056315) (lf 131953475846196))) (node (node (lf 1187857) (lf 12550840499) (lf 17114587295) (lf 3440925)) (node (lf 1269787) (lf 106115691405471) (lf 136905372803303) (lf 3342687)) (node (lf 123708011454623) (lf 15906611405) (lf 111225898279994892218925104) (lf 14227767303)) (node (lf 129205167022243) (lf 1108007568620961942) (lf 8657805373) (lf 1572943)))) (node (node (node (node (lf 873787397950718084) (lf 17047249022) (lf 873787397950718084) (lf 873787397950718084)) (lf 130303739076749) (lf 16846135515) (lf 1148555360443678910)) (node (lf 10403111059) (lf 1396149972701069334) (lf 1013431976714698912) (lf 3424565)) (node (lf 88521223397525) (lf 1613893) (lf 16175177963) (lf 3342703)) (node (lf 3020201989) (lf 7583965201) (lf 811059) (lf 116558702215196))) (node (node (node (lf 188423) (lf 16644735060) (lf 188423) (lf 188423)) (lf 16040452267) (lf 6510321693) (lf 3350935)) (node (lf 3556941829) (lf 138001528610971) (lf 129757943185604) (lf 3277119)) (node (lf 4228128799) (lf 1477237857751449668) (lf 110620845065368920025317422) (lf 3416479)) (node (lf 6912532515) (lf 1728659) (lf 1040503) (lf 131952938975276))) (node (node (lf 112711552966797) (lf 132503030833297) (lf 69825498701915) (lf 3375385)) (node (lf 954862087049461892) (lf 4094074909) (lf 9076870068535266394278) (lf 3293515)) (node (lf 14966579351) (lf 1679437) (lf 62129856946257) (lf 11543830572)) (node (lf 32438613270563) (lf 972894631594852500) (lf 1007675) (lf 12482797626))) (node (node (lf 5436219409) (lf 12550824083) (lf 53332690051105) (lf 3293473)) (node (lf 10404368998033204142098) (lf 140200551866543) (lf 7449960491) (lf 3473761)) (node (lf 123708011454609) (lf 1695823) (lf 132507191877809) (lf 15435874311)) (node (lf 1417261) (lf 6510288981) (lf 1711438235333001276) (lf 15436611686)))) (node (node (node (node (lf 9592613182896179609605) (lf 15034081376) (lf 9592613182896179609605) (lf 9592613182896179609605)) (lf 1062944631225090188) (lf 14967070875) (lf 9408965512754617893054)) (node (lf 14161240211) (lf 1396180759831953430) (lf 7181492323) (lf 3359031)) (node (lf 88521223348365) (lf 11953868503918561476612) (lf 16175177901) (lf 3457393)) (node (lf 12148056227) (lf 132505178579089) (lf 2023651) (lf 16644276252))) (node (node (node (lf 1237127) (lf 16644833376) (lf 1237127) (lf 1237127)) (lf 8781505959783715651750) (lf 123709890978005) (lf 3482023)) (node (lf 46731190509573) (lf 1126004372998078634) (lf 129757942939812) (lf 3211591)) (node (lf 4228112407) (lf 876635) (lf 140203907735783) (lf 3539325)) (node (lf 126455045701766) (lf 12544200349672429731908) (lf 2040055) (lf 12886376500))) (node (node (lf 1187975) (lf 434227) (lf 15101321435) (lf 3490073)) (node (lf 253975) (lf 4228341807) (lf 9076870067985174806694) (lf 3424597)) (node (lf 6509830175) (lf 7315496973) (lf 70926084186217) (lf 12483354682)) (node (lf 96218878664867) (lf 16577716441) (lf 8255266875) (lf 116560715481146))) (node (node (lf 11879587985) (lf 1387141674136125476) (lf 106390194929471084095537232) (lf 3408169)) (node (lf 102814874558611) (lf 12953575601) (lf 15906726059) (lf 3195235)) (node (lf 2617548835) (lf 909391) (lf 1085498367919587504) (lf 2031623)) (node (lf 33538393350181) (lf 16711885013) (lf 70927023726655) (lf 1695811))))) (node (node (node (node (node (lf 1335429) (lf 15435874371) (lf 1335429) (lf 1335429)) (lf 90673421238059478307651620) (lf 6376104027) (lf 115457138711704186097745982)) (node (lf 1543675923) (lf 12148170917) (lf 123710025212113) (lf 3195179)) (node (lf 120409073868947) (lf 581699) (lf 7584194667) (lf 3506535)) (node (lf 11476983971) (lf 1712209) (lf 1007735) (lf 98966515908636))) (node (node (node (lf 11074117765) (lf 2031695) (lf 11074117765) (lf 11074117765)) (lf 4228243499) (lf 53332555817045) (lf 1729453183866896480)) (node (lf 5704425491) (lf 94905178124558541550665770) (lf 1859747) (lf 3522871)) (node (lf 990879889489084564) (lf 954875284410613892) (lf 62129856929895) (lf 3391859)) (node (lf 810742502000967812) (lf 1728595) (lf 2056371) (lf 11543273516))) (node (node (node (lf 1155085) (lf 16644964464) (lf 1155085) (lf 1155085)) (lf 7583703085) (lf 123709890863261) (lf 3211535)) (node (lf 99516339626117) (lf 33539064504349) (lf 65427854647335) (lf 3424585)) (node (lf 10805829783) (lf 1925325) (lf 140203773452463) (lf 3473791)) (node (lf 1333122667527847972) (lf 121510330785941) (lf 16712130777) (lf 116560312827956))) (node (node (lf 1433759) (lf 417827) (lf 140202833862815) (lf 3326235)) (node (lf 153937533648916) (lf 8523341855) (lf 925801) (lf 3244383)) (node (lf 10625756950164884652048) (lf 14832738501) (lf 111225898279995991999184944) (lf 1695751)) (node (lf 129205167038635) (lf 999917878626533526) (lf 16846250171) (lf 139650460008506)))) (node (node (node (node (lf 1335443) (lf 2031683) (lf 1335443) (lf 1335443)) (lf 130304007577771) (lf 104576584825608357357961242) (lf 140204578824383)) (node (lf 10134659219) (lf 99517749035156) (lf 1013431976714764496) (lf 3522861)) (node (lf 51129237069845) (lf 1630403) (lf 7584194605) (lf 3309933)) (node (lf 3020202019) (lf 53331750395921) (lf 1007699) (lf 13087506460))) (node (node (node (lf 13221798021) (lf 123159530176596) (lf 13221798021) (lf 13221798021)) (lf 16040468655) (lf 6510321749) (lf 3285391)) (node (lf 1946329093) (lf 105015911276715) (lf 15638225093) (lf 3473723)) (node (lf 1302559) (lf 5436399685) (lf 69826572574767) (lf 3219847)) (node (lf 385063) (lf 14698586323) (lf 1126035161941164210) (lf 116559775957036))) (node (node (lf 95117487743109) (lf 132504104607919) (lf 995415378645057692) (lf 3440913)) (node (lf 810733704834072708) (lf 4094124061) (lf 131407277777095) (lf 3195211)) (node (lf 12819095707) (lf 1925315) (lf 9372022478413690945710) (lf 10469212167)) (node (lf 1400875) (lf 121510330671253) (lf 1040507) (lf 16644472884))) (node (node (lf 2214731789) (lf 12148170915) (lf 9371954918371161129118) (lf 3440927)) (node (lf 32437673631771) (lf 140200686117051) (lf 16712081641) (lf 3375457)) (node (lf 106113677893777) (lf 14832738445) (lf 132507192107241) (lf 14228185172)) (node (lf 1053937981860438178) (lf 1108007568218308758) (lf 7315628093) (lf 1695936)))) (node (node (node (node (lf 1089541) (lf 14227767375) (lf 1089541) (lf 1089541)) (lf 792728653582860428) (lf 14832853147) (lf 1148555360443547838)) (node (lf 12013723795) (lf 1396180759832051750) (lf 1013431976446263456) (lf 3473717)) (node (lf 88521223397517) (lf 5704884293) (lf 132507057873069) (lf 3375473)) (node (lf 3557072901) (lf 62128917192721) (lf 679987) (lf 123155772080156))) (node (node (node (lf 319495) (lf 139652204838996) (lf 319495) (lf 319495)) (lf 12819226791) (lf 6241820749) (lf 3391749)) (node (lf 5704425477) (lf 102816351084699) (lf 129757943185572) (lf 3350935)) (node (lf 6375612447) (lf 1477237858288320580) (lf 110621361578709332567638062) (lf 3441021)) (node (lf 6912598055) (lf 14698569875) (lf 974951) (lf 16644407340))) (node (node (lf 918828891648401540) (lf 132504104607889) (lf 69825498701855) (lf 3408153)) (node (lf 954862087519248516) (lf 4094009373) (lf 8781695141208057757862) (lf 3342667)) (node (lf 8191210140627843104918) (lf 6241755205) (lf 62129856946225) (lf 12080021511)) (node (lf 58826892337187) (lf 990909030104334484) (lf 8523833451) (lf 13087752250))) (node (node (lf 10035389090458612408332) (lf 837768498751226002) (lf 53332555735073) (lf 3359011)) (node (lf 10404369013426366930962) (lf 140200551866527) (lf 109412288176133265261609002) (lf 3490145)) (node (lf 1008894837821505680) (lf 663631) (lf 132507057856721) (lf 15436144742)) (node (lf 26941055131685) (lf 729173) (lf 1711434935858593852) (lf 16107700336)))) (node (node (node (node (lf 10000343173) (lf 15435874383) (lf 10000343173) (lf 10000343173)) (lf 1062946280693858444) (lf 14698569883) (lf 8658083953)) (node (lf 7748434236364146507923) (lf 16711688373) (lf 6913024035) (lf 3408183)) (node (lf 121506840682645) (lf 14295867589) (lf 132507057627309) (lf 3482023)) (node (lf 99517413499013) (lf 132506252353681) (lf 2023635) (lf 139648446742556))) (node (node (node (lf 1368199) (lf 139653010145376) (lf 1368199) (lf 1368199)) (lf 1450033) (lf 123709890977949) (lf 3514795)) (node (lf 46732801187861) (lf 1126004372998078618) (lf 1892455) (lf 3227975)) (node (lf 6375596055) (lf 12175328519692063703106) (lf 132507192058031) (lf 3359103)) (node (lf 126455515504774) (lf 12544200349672429731860) (lf 17114783975) (lf 12080144436))) (node (node (lf 1302673) (lf 3959857203) (lf 140202833862875) (lf 3522841)) (node (lf 86871553228934) (lf 4228341791) (lf 1908841) (lf 3473749)) (node (lf 2214830097) (lf 14027432133) (lf 70926084186161) (lf 1572871)) (node (lf 102816082665643) (lf 14564253847) (lf 8255135803) (lf 123157785346106))) (node (node (lf 14027071633) (lf 1387141674136125460) (lf 106390194929471084095537184) (lf 3424553)) (node (lf 120407060603027) (lf 12953575585) (lf 16846282987) (lf 3359079)) (node (lf 87650737709102135901454371) (lf 1712335) (lf 8892402629997261095088) (lf 2031751)) (node (lf 59926672416805) (lf 16711950553) (lf 69826438225983) (lf 14227767363))))))
set_option maxRecDepth 524288 in
private def p2478474 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x116218ec30506390cae01c832a864f0e144bd4045861a0c9a01dc03b00890e961bf83a487470dfc1d143a186fe0e8206fc03d01bd06fe01f81be8a970e142a541bb807e06ea237c38308dd15261c285488a9b0e142a6454f870a153a0dec03f03790cb6187832c808700ec0214979846a25e204ac03d012926e64a485f4936f118c249464b8c96016a2cfc4390b3d26d62ce84ba8c5318a400049b3836607224d8c1e504311ac635c86b08d531d0435449af894e062a392c7370bed09563a08724849b0954126806a935b078c15e49ab8bce0af24d4c1e5031518ae07a80010c56198a367c33f0a6a1b3c3978710934f0ac410b48c7918e09fa4d2c36d06de086a4d1c5e703ce0af24d0c36106da16024cfc51d097926662f384f909fa266430a48fd91fa264a4cec1890b5d266e16a82c90f1126662d082bc932f0bbc30c48fd8bca0bbc12788fb01f20aec15f85a104e625e430a472d8a7a15f2322c64500b519ce25185c309b91916322872d0ce52146030805f05f5167e16a80bf10a10fb60d9852b09990f9e1f3859f07d91c4e2e785f48d6b090c12482e985d21ad402d464b8e26192a160c53d11fa25ba15dc2c10b4e0aea4cac25d121d235e20b89950246014c46b4995882a105c15f499385de0c0a0a6c7410299113e086844e9323036414d498f8502263634081c693171a0414049898a0a12f2304c5cf0c11261e209841107c926161c283831042186416d890e9307097443b461b814209fa30cc61b0b3618624c0c351089525fe1c8856c88a3128c269444d88a20d1422648518c1209fa3ebc4a312dd1a562f287d710a1182634a86090be925f606c845307d125ee25184a50a9d25e628081ee92ef078c0c5497584be0b2414149738b9e188430246bb8e521aea4b8c0db01cd25be2df853d09a525b62df84ab0b5d25ae1f583ed076611ba4b4c3ff07d1259e13f8965910a0efa4b1c3ad07ad25862ea895f886a17d24aec0b112b11b5e36b833e92b70fd405c8958911709b4147469387ea02e421780eb11161a4a4acc0eb111a09fa4abc25d053525561c9833892a70b24467495187aa16b4147494f8de6120a4a6c49d093e21624a5c42f077d25262c783be928f0974483494581ba036c430494384ba0a02436c2c910d91b6e36d83370e6a1b12349c6930db6250614088c78b2e0efa340c8c70d0124fe2fb88ef077d24f632b86c501d611ec19c493b8be624e644e856c92470944125806a923f058424148c987f2248a32fc3f9123d1976464865c8cb31cac32c46438c86197a323c64700b524de42a86c4926b2234075493386be1612498c151021524be02a821c8c7b18f4340492d853e212a33fc72b0cfd24ae0d0828e92530dac25d492789d212da492c0b3123d248e1c884828da31b4419f492191161b6a48fc16101d5247618a83c292370fdc075491981720f02369c195039918be19f862f0da5245e02a821e922b06bc16e829692271be432e491189ce0e4419c490f8b6e06cc14b48db8baa187c17085b511b617ca486c035006e0a6a485c1b309ca0722484c0b90509241e169827c8d6b192c38986b4920b0c7c1e84903831a09f2443c8870d512406431873091ff145425284b491fb168c30a48fb84ae093c03548f98b9e17ca47bc25f05920a0c47ac6e10be5182639587368c0f18242c3860691e7176c15348f18b16164430248ef8e6e1b7639586dc91db16d4170829891d716442fa48e98a561592473c4a7096d2396367833e91c70bd417b806a91c3118c2e0861691bf078c16148cb85d6232a46ec14511ab0afc161814911a9236e302873f0e61236617882f300d5229e312842f09051bfe45386fe91af09d4139801491ab08cc03548d3894612d2468c199051d19ae39a866a919f17542fa48cd8b360afa465c2ed00d5232637c873a918f18f434b468d8e3e1a32462c2ef057d230e1778616918317041f448bf85aa10e42fb46618e5e198245ec0c5116d1a1e3978686917709b416148019002005245cc76f103201aa45bc3b1013d22d63eb875d002922ce2dd84eb0b9522c630088af8e7e1bba456c8630cf522ae25384b89153054408448a78e821c5a452c2e10c091a7634e87410ca9228e02d833f0c8e1cbc36743c58b520f1425c48a189de172a37bc6f90ded1cce39987350de1227e1d683ea913b21a438c489b8e7e1c5a381c72b0e051a9e32186a68e7f1d0439f414d8dfe132204ac14d012a037a44cc4530c01225e3a286a18e561a8244ac3af0b5d224e0d984c89123147412a821f00f6161234dc6430d35223e1d683e4911b1a4c445c7350cad222628285f2910f1d0439848858c7e1a62441c4390be91c9639285989103032c147487f8b6e13242ca829a90fb10942f8487b80a2087a326c6c10c6b016c31a864c90f310d423f4877832609f243ac16d02ea01aa439c5050bed21c628e81a1096d21be12f85f704fe1b8631c87368c7f18fc370486d84be09fa435c21f0436060c0f948698e6a1cca433c3b70b5d21963a086fe90c71d0434e41138226044402580f101de2186000805b0c521cbc323462d800218ae316862a90bf0ecc1f7485d84ba09fa42dc7350db52166000833f0c561ca436846398c721a5242bc5d50be5215639a869290a70ac410d48518bc2178c1a9484f82e60c0a1a7c34f002921360db852d0991) (ReplayFast.packedGroup 6 0x14141dd46db87ea10bc53085f0860f0fdc1838309060a1efc36d891894d7194c36f488391061ccc5354a6d84e209bc375491d87ea0e5c0b288a687770fdc21783910be21cf439b87390e76190c35586710dee0eec488856d123a0574121864c94d70fdc1c88161114d29a62f8833b0d561cda533c3f51295281e13282e1121e225c5034a6585be0b7402d4a63876e09c42d74a618e6e1b741e14a5f894621c243dc25110f5220e2ea82cf1105297609980e6922b099448a4a3b84ca037451d4a5b8a7617843094a218d7228c451088a294b309941564a5784ca243a387c2e10c050ab617082ac8a27144c19f870e94ab0ea41de4a538f02204c4514a5182ba03740744a4f8a52180a526c2910551292e09c82a894931e5c06080c70df1291e21b8a458a1a17c248ec24900e615b22f7c5050bde247425d4a29943628a44514a43876616ba520c297138e0a6251fc4630929177e25384ba86af163c2ee85df06ae1b5a51ec1cd02fa072a51dc2df053118c640c863082bf057c0754a39904a004c0048011002928de11f8302946b097c4f04a3385b61852324ca31128a191c22b815d0c9128c617382e50c8d28be0cc8917002528b618883130b5d28ae1ac83c286af0efc1ab83c0944f289c22c4a2986120c141e04a278752101c1df4137826a04dc30246458c8a059a512c37d06f61802185c30906160952511c5db05c628862978602943f149426a4a1d8a5616cc30044278752109c1df406780ce017c12c489b9136159a318c0090c6127ae3f789ea92131374410488d9212223448d49d18012274250dc03501cd286634081cc942f02440944a15897a216c48e49ed8f8a27b2509c0a1142303640734a0f89f2152a4edc3910ad61c8c38d87210c86276a506c3f5016610c41df4a0b848e1e92504c4a309d612da503c5db1401281626984d904721532501c22f0a950cc625186530ce215b42b585050a4a12d4269831506520cc2500c5b30a56180a4ffc6a51226039a4fec6ab0e3527ee05c82810d2e18f448580b905021a6434b89130cee18f41fa89f309ce246c0e4891102ba06bc32649f98a3a27de277857c93a700244e949cb8012272a4fac45508ae228a4f9c16501d505fe0ea849f02fd27c627381cc93b300244ec49ef87560efa4f6c0130022002436a49eb8026004400486e493d31a1436649e78b6a06bc297829713cb225c30149e3818e030437549e1817209fa320c3930c81277e18c833a871b0e3445149dd88a60ca41f344f589ea0006000868903b5276e35586f70775276600880130d6d0eee1fa84e70722246c19d83bb0905275e431890e929f058421883f5129e24924eac2e10b6a099447689c7052d274e00980111169274600980110d911c9e1fc89108c63004c39340bd817a012c18c81950c61271e0d789c6939f1ba422c49cd8b72185a4e5c01300221baa4e4c1d310c1271e0d589448d3b039c34e88ec938b0c641e149c3853e1e2a4e0c29f0f75253e1c88659129d26fe123856c937b15b433f871a937725140d782410395268e0d5818f039125ee14f87f28c9b0de4326832a91ef13ac25188e5897212dc46ec369008923362dd84ed0b9518ee02483930c7523162da8296902b014410b48119006206c3b88860901b150c25485029013078c4d58012900b09d44d180109003215434f47eb8bd2108a3e0c3e707d2170c19647a9894a16ba3c7c27504e60d32130c26104c618b23b9c36d06d20f5a394c5e90e520afa3b7c5e505791dae2f288c48ea3092c12887508ecb16844664751919601ac07c82ba8e8309cc16147358b5a0f5a397c25d05311cae12e829689af135c2ce84da8e53041c1a6472780221bf238fc5ad04e61c7618683d68e1b147410d470b8baa23da382c06311b900563bd80148df31dcc37c46eb8efe1baa372c7610dc91b563ac86d48dfb1dbc40046cb8eee1b2a364c7510d911b1e3c186c68d6f1d5435b43538ed60d4a187c041061d0cb61c0832c86570de4183832a86a71d941a9401380260d4a004c00906a500460088352802b203400a46f9900a0052375c81100291b963f580148dab1f0400a46cb90120052364c78f00291b1e40a80148d6f1ea400a434d869a0052187c30f00290c46188801486870d0c00a430d861a0052189c313002918ce35b86328ccf1adc333433f8dd60cfa000c6eb000119d637586748ccb1bac33246bf8e521afa250c72f09411ae639788e48c531cbc31441438d72050a00ec6b900391a1635c86848d1f1ae434746ab8e561b1a2ccc7350b31193e39a864e8c631cd431846798e6a1aaa207c6f9081d18ee37c863a8cef1be436546418e3e190231bc71f0c6d19c638f871c8cdf1c7c38246538e3e1b22328c7410ca105fe3a0817e8b331c9c2cc44f78e1a13da328c70b09ed128637e84a0881f1b94207433f8daa0cfa0bfc67702fd193e33c817e828719c40a146498cde050a03bc64f00ed190632880768c77194c03b405b8c92016a00ec641003918de31d801c8c6318dc00e40018c620002319c6330001044e165811291af0d3446b493d87f224f247ec97b11f9251601a89448d9f0df4367494d86162532492c3f31249237603488dc909b16dc426497b84a6264a4b4c5bd12d1234613788d091db099447644a18616128229bc37d0a6d14d61be853488b70dec22d445986f6)) (q (ReplayFast.packedGroup 6 0x13941ff87df07fa1f743e9801b0fc61f543ec80b9158213bc4f0828105a6266c0c687a304a6147444889170746161200dc1b309ca16dc3e9875b0faa1f6400d82e907e20ff41ff87dd0fbe18941c889c1053e1eec4fd80b90322065c4ff84c3123a21344a2886504861c5c29644c38dde1bec432864313e62132174c1b309ca12fc3ae832d0fa60ba433d86d90396072412482430ab2270426145598b7a1f4c06c83eb074e2c2c4fc44c389ca06cc174867b03961bbc00d85bd097e1d7419685b70fa62a6c14d87e70d462b6c33787dd09920eb4447855b0ab22b5c229846307a61f7c21283f908f90ba600d81b309ca16f425f875d065a16dc3e9886310ca132429587e715b61f7414f889f0f7603644ab401b85d206cc27285bd097e1d7419685b70fa616542c684c300361a540e5867b10c61cfc14d80d9113e0f9c3ee845315b62c4a34ac7d90eb612fc3ae832d09ca06cc2ca858d05d2130c00d889910b6127c2c9849b0b7a16dc3ed8249048627e414d86a10e8a2b1458687dd075a223c56b845302aa0f5406f831f012e16bc34a8b138fce187c3004b0d8b2a06cc2db829b0d421d1400d849f0b1a13943e9875b0faa1f641fb8adb13fe1f9c57d861f14622802562c595036616dc25f875d065a13942c9849f00361f643ad858d05d2130c44c885b0492090c4fc829b0d421d142de87d30faa227c1f387dd08a60fdc56d89ff0fce2bec518860a93f316f43ea87d901b2251444f87dd07ee02dc18c83c0913306cc2db869f0cfa1d0c14d890f0396036406e86b507ce187c44c401b893e16540d984e50b6e1f4c3ea87d907e20ff41ff87dd0fbe0e444fc869f0cfa1b14378829b121e072c0e4833b123a088c00d894493f3164c42d8ac514cd0ba60d984e50b7a12fc3ae832d0b6e1f4c3ad87d9161a132c26685950b1a164c29289f9039619ec33e868310c6216c33b829b121e036416d822b16261f8c29587e705d218541ca85a506720fc41f54b138b7a13bc14f8a770b961eec3ef83fd0fba2c3e05c8a6693f314943e9823f161e1f8c4fc829f0f461eec588c2d3150d2c3e11284e50eb61f642ad82490a56155c2ac82e90d3e1a8c43486530be20cd419c8425062a0fc41fb8ad10fb90ba60d985b70536243c06e82e8961b1f4c58689c184ba2702586c4e503661c2434281c903961c1c33b86a70b7a12fc3ae832d0b6e0a6c48780d9161a0fc41fb889f0fb92c3611187d30faa1f6419b8339003601d44a28b0b83222702160c5b909da0b02584c46307ca0f9c2d283b5160f037c0a9861696030e9c533496f87ea10bc23f44db83662c0450042c18a7a0b044b784db09562c1611b81ba915f1814457847e96070eb41fe85bd154e227c56b815507a610442374b01912e0a7244dc89b0c052bfe0e588ad05392bf60738afb814e02dc31449fd8ada27f419d4af9814618b257bca8f05352bd623183ff07cd2bce217847c95e310a4577c5d30be90d6e2fa85f306b610a436840d78be2227406b4939848e24e2576c0a1084a0f4a575c64700b618a413080a504fd24e649c85f892cb02e44b2873d0e6e1a6c36e88c692cb02e447585f513c2163c4b24ae98a4a182a47cc61f11f114b6271852d0ad52b9e28385d10be52b96297852911452b8e1c884e101ad21e60b0887895bf0f0c535ca6b06752b762f8873308f92b6e14f87bb017216e42e587d50fb20fdc56f8add0492090c56d8ae184ba16dc0d9890b13fe065c0c8894495bf0fdc05c85b90eba19f4341885b1226039c06c84eb065a0fac1f383a708c6299c3ef4add839606cc56dc4eb0fc122ae27788aa95b30e442404ad787d60f940aa808f01bd2b5633f865901d609ec0e64ad394122b1e56384b48bb3175c2ec4ad1875a0f422ecc5d911450e5e2ec8600871b0e5c1c6488d81722232567c4ef096a0d7c117c5850af608bc2a74acd8162197a565c5850af608bc1934ac98b2e16245204ac7805e0112474c39109ce15aa06bc62311d1034e069800501ad2b1605c89c09587188c4a74ac184ba0fe40d985b713fe1a4434c869710c6244c31e890f13e6242c0e58191032e088c4a24abf87fa172a4ffc9ff05352af62758a769577091c4f84ab990c621945194a9b89c606cc295829b15361322426c84d12892ade44b8a00956b194c37a4ab38336068c1a74ab189461362557c0d908a61f02556c29f0fa52aae1fa825d0172252c442827e9553218c14b4aa78b7a0ff44474aa384622a8a4d6c27313592a9613a80fd057d2a8e0c381ee9543054c06f497d92261bdc072897d08fd2a7e0a380de953b06cc48784cd153719bc3514a99831206ea54bc43d08be124a54ac0af01d52a4e2c88602952307b40c54a8f84ce09a43144a8d8c2e16941f245458a8a1852519c5b7036613242928a33052d2a2e47c889d0acd2a2632c86f2950f21dc0c98697150b18f44854a8384a60c0a539c5b90b9629cc17e872c94e31f5c29e8a7095031b8413e4a7f89ca16dc0d9890b13460a6c0e58195048a251253ec2c9146a1b844a94a7b8b7613642698a79847206ea53bc5bd07fe172a490c92101cd29d60d0899e94e714f45308a7187b61862537c2a9011a0a9c15484f301ea199c36b4a6189d6298249dc50f048e24ea530c5bb0946136426985470376001c0c08a0911ba12e2458c8b108f90eee27384bf1412) (q (ReplayFast.packedGroup 6 0x206405c89fb032e064422888210a5606cc4ff8945049205944ed40698b7a01a41c0838307c9061e0c381ba80d30e04034838312b9043e1c08069070616f4087895d07c9043e1c08383154e206405c85bd021e02241f883ff103a1144410834101ce03ac06c83ef074e0d243a586a713290d263d6852b0722139c3fe87670c0e280423a85d7077e29ac36f83170ce22d5447443418f5a14ac1c884e70ffa1d9c32a865b0e7e194c338860714020cec47485d7062e2d52087c0890c3e1eb2044c7ad07060e1441685bd0c32197416d85a512120224312881d021e1a7c14a80d912d1043e3d6882d0b7a19740448625103a1fbc4cb87db0592097448485cd07060e1430c82db06920d2c1bf834110aa19e4434885d0552114441089850d4618f420485f7084a043c5b244098f5a138c2af81ca81131fbc41689970fb616f432e82c904ba17341c183850c320b6c3d687fd0ece0dd422889850d3e215433c886910ba09f415485f30bea2b9c00c808903221434204885888a313ac228495d87ce0ed406f482582c225723d6c8290f5a20941bf838509de15ea5b5c19305092da60d0888a961306cc14a49098b36168c1c08385035206cc48448c584ca23120e6cb2903991eb63d688288f8b170458447ad904a0dfc1c2851d09de11443d6882103662da43e2819305a609742c1827d047e1a5c31e84e5038d2da614f87ee88a30e041c285bb08a12d9e342890a96cb1e4c0b9849496c70a7c3e2499787060e144cb4b6184d2036c14d4b5f8cf21a7a4a0c863132912162428612853b18fc3414295853a162c14a48df842e062c1168258901302e421783f50be21cf439b869b0dba250210ac1e3042a003400388df13f10856006800711be015410a880893f3066c10e87418a322d7a10ac1e3001a001c46f827300aa014400988cb11c612b43a085e7029e0be44fc823b042a140a5afc52100252d762c385f296b7049c095807900ad231617088c493030d1c4c048eb90aa21a4475827e84c302ec13048df820217a43c788de96b302e41df4b57814e27ba5aac24904860dea2aac5550a5e120c23e816506f51dbe177876e96a71f5408a8b5185d60aea5a7c4ef097a16141af83a2969b10bc53e4b4b864a1cd25a4c5e514e52d1e2c183630af92d1619683ee968704040944b41885e0f0a59fc19d051d08ae302822b0c012cf60b280e883d7179c17581eb05792cee18a833a9673168c30b4b3790b621a444c4b3590b62502599c4bb16630d9c02247418bce1d02597c515096d25d62ea89750dc217da596c1df042d2cae2f489ab82020afa27ec4fd13550d3e516834f069a17aa594c197032218b2593c5bf09ae134c2d184ab10c206ea592c5b90a7a23dc52984a3000e2c1426a4a85950a1a8a50fc1a9143d2c8e080812a95cb079c28b85390a051fae08087ea95a716a425a4acf8b7a172a510c5b514412b262dd8ad2953b146c56741078016041a326c4ad0c99274e2f285e10bc6274a510ca251441276e27389da93f709744fd4a8784ba2a1a54dc37d15c90e361bb838c8ab700dc2ad4a9186122b222cac5b70b292a2e2da8a9a94e316dc54e49f58c3e2a2a1bdc37b13e9294e2748a708c7720ac529416382c618ea404c2731011258616789608a5b090c296417f84d605fa38fc2750e3d26c628c89b0820f17a408349278946249a326c273152100e601c864c8e0b017c382480d8bc220324ecc7ad13b1274e3ed89d2939720a44e5432d80820cb24d8c19b13612c86096812700a603f43634aad905a00245564b1f8b3a239258ec1e705852c6e31285f8955b20b400980110d8d0dce1af83a484230eb441a4021809e001401780210416084415f808306e60464084472985d60b0c0c181ee820f041c13a800f000a0d443948aad05852c66061879c95a7128c2698a05068e13e45694b17862a141436d4a6b94d60ef243ec86910f92c5643485f8962703f40954b0d805a0112293c5cf0c42180227bc52703b213da441c62511052c2e1fc83910c4a2b6a577c3db0c252bb60058003001a1b9256dc161086a120c39985f8958b24042f84ac185920b343d0489d913a17c2328c3d307a2031418641d783ae1942556c23303dd29ce17885410c2919761c283830c25038e32e80e294bf1a6431c863f0e6e26e24e8c83f0c3e20ea4afc5cf12bd1e4e3c989d094870fe407549f9846608dc0c549298bc61704521437186e224a24e0c2cb055109de009801100120d4c13b8a2c913325242f84891872211f2439c52b099121862df8860885b10b457748618a8e0bc430a4221844a0884264484d815209fa3f2c4e914bd1f560b787d48fb314e425484d48fab05a4035436f824e048c1b780568f470dac022475d80361f922cac90f03661654264475b875a0ff41e946958ba2142c2f9455b835e06ac4304559951203a21ddc15501bd006e00d87e109d60eec53b87de8777006c3f085bb157e0eea261c27f15da17d21ddc3f90fa60a7c3dd84c300361f843ee842f07761f8c25184cb0f460b4c4b28aab13c218842c786390fce1cdc4398a728997094c28e84b5096e16140d1835f00890eee1fc87d3053e1eec261801b0fc21d6c31284e7072227ec0c684a309720eec18a858f14d62462261c9c10fa50ba643188650536132c06c832907d5006e2de801b0fc6228455687bb04ba) (ReplayFast.packedGroup 6 0x16dc4214227863e148425e409b82660fe433a83910b0e139c312893b0f6e0f843ce858b0946026c212844908820f2c2fa89cb0e7a146434d89030975026e2d883ad094616bc25f813307f219d41c8858709ce189449d87b707c21e743be880f104e16d4425809b03c2272c23484230fd603b407f875d044e028405a80a50e6a0c54192833b0dd61b140bd88690c5a2b9c1ad422787f2161c2c5827f12b21a4434c816502ba1aa433b82ab05522444113803883c304cc18f85210d81026e25181330b6a212c28c880d0d8207840f28325079a1bac005809b0faa049a33ac62509ce0e441fc83ad0b6224dc32b86c512220cec1948315113e284c1ea403b85aa0b24169879d0eba1edc1778215154a1bac19280c90346014c4b180310892110401d89cb0a3221ea32ec039066d131e272858b04fa1a6434b86770c7a131c19b462782661fe22b1c1330b6a212a044c42f0c4a0222257c03d00820faa1f0c58b104904f609e80e882cf11a442f413392da17241f884af07c216242c5813312d202e44b38a77085e25aa099c96d0b920fc41f085b50b12162c251865d017227844b386990d2e18e4489863f0c7a1cdc48c8315096a12e4282818d085e10e45ae888d01ce04cc14981c5039201c42b181670c4e19d43a6465d894609e4150896d0b920fc4257874107c216c453b882f14c20ca432e88330a7a294c59284d5134b0bc44ccc181037519761c8891109ce189432e499789ca162c13e86990d2e19dc31e8339098f131c0e449858a7a13524b6c4af0e820f842c4858b11660cb43e289690172278434c863f14ce25ae2db883892d316dc41844af87fa12ba4aec32d15ad12be45983ad159e1d042d8832d113e0f940aa846915ae037c1ea8097095e0c7c2d785e1002124de2c3858b10aa248e43484c2924309d437c4909884a1d6a1ddc3bb07c923f6241840708b523ee27388488e8316d42db8845157a16d42db884507c2162441f8aab106e0ff4459465d8cba1b14282886916b901a6034874091c701a44fc421580d2085213bc06904ed1f5603487d491b301a4517400980d20022008c06900212016034880491ab01a4491475180d21d42009c0690025232e03488e2910b01a446c487580d223f2126c06904992186034896a909f01a447d482d80d221d2414c06911a9208603488ca80d701a4035438187020caa40ec5b70fe91c362db879887c316d413c85b105421c343c982c905aa0b4c3ae87850bca0bbc2db8aa50c2a185c3d985430a8e11b406f83e1103a07bc3b78829099e0f6c2e5481d8bca09cc4b643e1875a0f84530479385a61ee2386c70d05921d723b9c123025a105c085470d80d209e415085b50f2617942f385e90f060b54556879f042a015438682ff05fa0acc46587ad10411c3603485e50b6a16dc42285e90bce2ab402a82150f061e042d2881d057203f43a8870d042e086c3b986c6903b01a43c1888505751e4e0348279054216d43c9881d05de0bfc17e878305aa232c3cf8051042a20843d682b10252048c1b6802b10f520861a1804301fa020c1b08128903b1e4c13c82a10b6226b440e86150c2e114c16a882111c211b42db87970f32218429e879b0c4a20b400580030d9120b603483f909ce248c035830300da056456c86fb0de6190c3558ad514a224441218038904316c413c82a10c2e114c30a89ad0b122a94410803d000601042db86cb0a7a238400a86f910521dac3b7884f105a264a427c3f90c4a056408c811515b21d6c37886fd10b62c3a414c5ab0b5a29ec2e483ea904301a455285b10c2e18544d68829109e077c410484f80d201542c38751042e086c38689a50f5a2d4c427818d0a0a1f542a385b7108220e41c1862510112076034879304f20a842da878305aa16dc3cf8845103a22160ef87d5060620b6107820b1411207603489ad154a1b1c02a87830f020af43a8821704361c342d68773909e06340158849107e27ec3b988368f5b015410b89a5005604b23c9c06904f20a842da85b10f260bbc17682eb05fe0bf43c182d500d616dc3cf8051108a20745568101076604a42128441106e1eb40c684a3102a0abc2d7481d83ce146410d47938b62207430b846900d216c430a89ad100a0b543c9882d00060d4c2db85430d951e4e3c985b70a861e62416c069100a16c430b89ad1052002402981e713321d4410d482980d216dc3658861104311b43ea89231325207603489ad0b6a1e0c16a85b70f3e211455286c700a62074556810105760afc0ef85ab0faa048c015802d09d612e240ec0690b6a26b455286c700a61e0c0f387511033068c10b47fd85a61e923f7c2d50f151f6e1e8802d07a502260448a668f5b162c05c84510ecf16241fb8b588837106c2d746098c1209f2254c4a90bce2b92394c2c712b11b061eb84bb0142066c0d1847516321baa32ec58b096a12dc18a818d067624dc13e44758b160b540b0895888a32214140443b80520dc4022440989de29da1c2c58901720fdc4908b5887071d6c41843818c661b0206bc39109c210bc2e7862501ad0dfe217896480d301a441443758a1a10ec2fc434b8a1e17ca1a4c729057d0986130828486832adc4ca410f96521b42034c7ef00d22d8a044c8ef0be101a6087808900d20d041ff881c86830b943d686230b6a09741f887fd0ece0e041ba8383154e)))) (q (q (ReplayFast.packedGroup 6 0x9ac0ea88f2963b179c58e49f98006014c0cf89f896c70dac5b14ac7958e12da52ac2150d9506de2158a54836b0a5c14c81b7036a2512426c42510992e4e253896c97231ecc10a8a990d9524d60588285926a0a125c7c3ef012a108a440c26d11012e3606680c50dd51b5e288850b0dad2e2e2f387a89713146c25a43c58b7613ac25184d3030229ec25b84b9078a09cc27c85af170f17a41974b858b7a227a50fc5b5143d0f461e883d29707032409647db8186032437c438f8e7e218c2ed838f11d919463ed865087a30f443ed80c306192cbe2528b2e970300bc18642398b4a179c2f4832f07a106fe0f6864d0a0608e40df48158892110454c42b181fa0ac406a802b10292dfe004801314592c96147896911c90c6e18d83c294df1cfc431852f035e29ba590c5c3094604cc53048f18e7e218c09d813911e20a6254dc10714c1103e1d4840e8aab078c0a745538aa61552500cb25116500861a280208a1316d450044f78a1213da2aac5290aa9008602f8020945f187c517438d86fa0e3226dc5b309b5279e17289e6942716cc5094a0185c22a6a2eec215164113de2ee84f692eb000c500495f8c42257a3a6c2c912e91cbe01d872e8e5700ec395461d8b821872118c5c10e99061e118818684c7098c13f4b7d951e0a625bdc5210a3227b25bcc4b711ca148428c800896ef09744f041258202049254ec34715392d960d08b6496e303f45b8812696eb17a45524b738b2613225b8c43f088e2a6654c85e700212dbe21585f4943f218c39f88c5143e180a473c19d11cd2db6132875c96cb147427784bd122e087c5b1c0290089278e4f1879c96b31edc5ac879c96bb24ac2d588709403068c5004b59842a278a5a9ca8f14812cd613682bc963308d42a74b0f8bd204043c782be821f0fd405c842716ae043a572c67d13e12b6613c82a095ab0d9c0954ac987520eac07a4ab7894a12da557c855166902b613180ac86130c2418289190ffd2a4e18a8989831a262251fc5a50bd2179c51f40ad815a2a4a302c6e110b90e3e5578604829f0af40a782c2871b0e3429a86cf0e2a0e3c31a47418af61d042be4a138a56284a4f7c0ad13dd053e0a781089537176c46288970c09219e13a8866953309d407e8b1d00212a5e1c6856a829308cc0a44a938756259a53cc1b3118929be549829694c306740d286ea94a7067c1474a4b862a126c25a4a3f865e0f5a416c5bb09d620b2517c5cf148e2a6a4b5c27512d505260a482f883031364269818114f120b62518a7b09b2001c0c088f680eb01c403a403180a604b40918031082e20b24eec9dd051d25ae1da896a9427219439f84c90b1a2872508c0090089213647587428317073c0c5426184c2098c426407580ea120238ec3110e39280628e89f9849a087a463c85510b6231a3b9c773029e048a4eec19d034a1b92130cb2904c209f24edc623112108ae11586cf0c0126de2758ac88fd70ebc3f54997949629ba4b6c0c5019a28b24b5c0fd013d240e481861692d300b425c49638bc2178c009493d805a12ea49bc46d0c31240e236806a91af0e7412b85848c3b178c234861c91831794552485f808a01541b3812c905b0d9c2254825864a20360d184ba8ecf146c28a89ca8e9b178c23486128e8302041d146c18a4214644e5467589de2b3a313c8d70fd518462bd80810af916c63d4832e8b1716d43fd458787b216ba2b1c2c90fb9131e06c89dc88eb2b5c1ea43e18bc21ea21e5c10107090a4e19784b882f3049c095814700f205e2099c3b50b5d00ee313803b0ac604cc2c4858b079602e43bf83e10bca17842f1875d13960b24149861105e22214416839b092a125c21283f112cd0a4e313803b0ac60f2c05c83e10bca1d744368699122616942d8829308c611d41f8832d14220fba23ac32d07c90a4e313803b0ac60f2c05c83e10bca1d7443686970c7a1a6448982c90bc204cc2f189cb0b461dfc2c4858b08c618642a3882d052610941b0896707e2125a149c77f08c618642a3882d0a7a211c4db8a3f07e20d8c1af84e70976039c0c6829303910f86099877f079602e42c3858b0b62238416d82ef05e222143ae882d0b6e0b2443688430d221a6423186a90c7e184c154854301da0f84212876687c3118c51f839b13960ecc21143cb826609e42d8883504220fec1e585e10bc6272c197844315a10f2e1fd8463118212bc47082f305de0bc406f882d012e26dc54b87a9088609da1c2c0110012004c37c435b8012069a197c325063e0d4c00880130619026e008801300121b2a01dc627026616d42c4858b109620f401d83b901720fd404d8403085e299c23a8967070a1b8c36f86dd0f3a0b2416980d90c86194c379875d0f6e246c17789ad154a0564375800310ea211c1c886251222277423e409b8b12162c2f2875d085e0b244b3403b826600ec423883d106a0fe42da884b0b16026c2d185e50bc2178c3ae89cb0592146c18f83e1097612d43ce818d09be13a4224827d1086258c31c8855132e131c0508737065e256449e847712a5026e2da81331096189c1d685b101360d6a0f0c4a70b5d026e53984a30a7a13a42d78a9909a900ee099883d106a0fe41d685b51096161c1c884e70c4a00ec2d185e50bc2178c3ae89cb05920f8449d879d0f6e11240f0403b826620f431388350b6a212c01d809b06b7) (q (ReplayFast.packedGroup 6 0xb8447688c511e6180c043817d09e914de0478a9e89ff097413e44fb8bc2151213dc01904f62baa18dc24903950be618a8332850b176c38741ef8a4214644f541d18326071a0bcc4390be21cec059863f0785052656c87bd0fee13bc56781490fea0ff43f88abd0fe62b3c0a487f502f21fdc3f287a50b7607443eb87d317761fec2c58621063507461dc826d0b7620b4251858682f311c456781d110d2216c0a487f50b760fc414287f70b46169c15081ef09f61fec0bc82f90f16257c16b87e50f4905e63fd87f70fda1fa43e98179086224940b084c90caa196c43187e513aa1e9412280490c8113ee1dc8acf0fee14f4160823307b6186411b8a01033a06ea0f7c3470a7213ec3a041798ff61e2c2e685a50b4e11c42f58421082a10bc31085f517760a3c0bc819914a62eda0e8c1490fea16ec56782850d3e195c3a181d10ff6162c56c87bd124a1e2c0f785a30b4e173417c87d3118a0b840d484d5090b1494310860285f30a3c0c083df12d627720f7c78b02921fd456782850fee07bc29285390b9e188430182db05c21f4c1368b2b051e0afc55282bd13d603e40c1897913f21b920f7c3b90b7620b41ec84a30b5e135413681a9118a1f4a0e8c1490fea0ee42dd8acf0fee14f416083db0c2605243fa87f70a7a168c2f085e3046627ac5a3822d133228020a4cacf07e20a1456c87bd036605240f784e507fa1fc41ff87f303a2096c2c8859704ca1f4c17c867d1792072217cc7f710b621a4506878b085e17dc2fa83bd0a0a188418a87fb14ea239c5d489dc83a32b3c56c87bd07fe1fcc1fe81d10fe206cc3fb87ed0fd21a7c32b867d121e249414382230f1608fc53f8b650f4907465678ad90f7a0ffc1fe81ef02920fc4142886910b61fcc3f884bf103a1fdc2178b5705f217d42fb86210a0a13fc24281d089ff144427f41d190b610bc26487f70ebe1fb43f481d10a1613fe5ae87a483a313940e88512899302dc4e2448590b60ea40db8a4b0b3107460d986b9129a216438889a3031e19ec327886503a214dc26442f9885e2d5c3af87ed0fd2163c2e789490ba617442ea8a0d077a1fec05b87d30f160c5c1368859125627740bd8ba883df06cc3fb81ef0bc2179c27d84ff0ff61f4c2be88c5047e1a8c31e828789ca072a0f7cad90f7a2b3c0f787f7050e2cba0f7c28505f212940f742f9876a27720f7c5c70b5d052656c87bd097e2b3c14287f716ba1e945dd82d704da1e2c4ee8b6f0b8e003c07e814900c2017c5cf848505f22a9415d85e703dd12165dd8107001e1e9416b878b175217941a3853b0ffa12142254149820e03f4142876106de05242f2882882931fdc0a485a30bce2612142c7f709de0a141fe8ace850b26e43fd87f70fde2b643de87f30fe20fcc2778285051a0a245e588f7163e0304049808f065a1e2c310892507de196422986f310f126e63fb87ef15b21ef43f987f107e613bc14280a10b720a341448bcb14022cbc472842f01820cb42d1878b089a2e3c49289eb0cae146c50a47ef88121fda142c7f7050a10243f94285805a00ac05089b90fe2033406487bd0f161fbc0b087f709de12e45e6859d0f4a172c1f88193050926e6238802d00561fdc1dc8bcf0f4a13bc5e880c70f16113416b89b90c422cbc25e84b90b7a1fec28d85a309460cb45c780088e4b18e42c7872497a32b643de4bcf8fee00ac0168bcd89de267a5e5c9dd0dca0a342538b2483e307c4161431b8ebe1fa44dc82e104ca173c21783f50e261cc439b88630d521cfc36e8a3b122a243c15482a703aa180c4b98b5708160764315831b0d9d2e1e2f38b86979306341474bc78492090c4514bc58a1e0b5c2fc49b981660fd421c898d02c2195c05983f501d5263642d8869137120162f282bd173218523b9c19304ba06cc4c689068e3f032c096418b84ca1ac43538297054e06a40c5471d842a0154028805310421c7438f8b2b100913f641084fc809b00141778885009a1dca5e1c1e70ea2086a5a8c7d503be2d421bfc3f506fd2ede04f86e483db07b415e47fd8ffa2eec3de826d176e2e2a4c2ca9d13d50b8e17182a70452180a119c5bf130907c62d184a503e207bc11982be97830ff4568460790ca218c29584e3036621fa2cfc25d0b3d17663008607044617625d4c5e5154a03f45d44bbf8b7e06025dec1a5033a0c425ddc7a517730b343e94bb787622772397c3b1075e042a09ec13f0e5d04d609a813c97270e744b6c51b0b0922565ca888191660cb22aac26d03422da45c98881018a25b444a8554972709b45c98b68964711045914ab78a322ada5dac09501be051c0914bb390aa02c442e4b89865e2e22370c9530dc221b25d8c3fd0ce92ebe1b68522975b0ff44174bab889211041c24ba985ea07bc1614ba783ee0a9a5d2c0c701821b1a0a4c0fd154a05241614ba390d601440354ba180d212ea5cfc12b00f2049a5cec07f0b092e6e43188650b292e3e1d98469171d11ae235861695df06340c9899f0f651f5e46684ed0a7a2bbc3eb4b998a0208d42a54b7f86a62dfa5cbc3a9077d2dfe0088b7e82ff063c0d6817e86ab203c3be882713960d544514b9587fe1f12360c6c10f6d2d16231859b0b4a2d12454c41d1151294e0638a5293f3147c4fc4b6f818e0694147431b816e0c6a207c5d30856103a512c5d316dd09ae2e78a2483ab) (ReplayFast.packedGroup 6 0x17243b1c77f0b7a1e0c0d980410ec61da40068003007a002c44f83e70dfa114c1fb829f0eb202e43ba867b050e0c6c1218ae08eeb187c50944d785821dec03283470a9a1dbc1a2877f008200fc26b809b0b7a172c3bf85bd00c601040068003007a002c1f883ff0df211bc1c883ef0b522b4c25b8315031a0cec4f489b28edf010401f84df09c6135c3bb42c185821d8626f877f008200fc27287770b762ac2160c06500c60174160876111721dbc3ba4799853e1d623bac77f00822a74277859d0b960fec581476f8efe017403280630ec222e41fe88cc8ec31dfc020803f0ec21ddc2dd84ed15611d861608761068e019425f854f0eea1d6405c81b30efe1dbc4fb47758efe0a7c3b042c1801a000c00586cb15da01043bf82c1013606cc02e8bb10dfa0a7c3ac825d01721dbc5a7818d131626ca3b7c25d047e094c3aa8193131d1b2e3bf8041007a2bd22e6c42b172d0d961b283a48a930594241438383e60862069c42d15ce0dd442a80d284ff179430a861704fe25e415e834b857609d4454427f801e09cc45482be8137026c42142238baa0d2a0e6c23b0a9d04de16a8439118d034e13086d08137034c41c88870f961ddc09b87d705aa0b2416987f50f321f843d981730ffa046c223843f013614645e1411b825a046c3a041378b9a04dc2de8222826f0cb413f88870f9600ec40f88070eea0fdc1c1884109ce152412e885d108a256434886990d2e18e42e7861f0e7e244c31e8737148e289409b80e715ce036c5e381cd0da11736212838310821b2c41888870f9609fc06988390fea217431c87370802173444a85f50c3e2112365c3831082109444387cb065a0fdc4b2861f108a15260698b9510710e0e069840910710e0602883a484ff221c3e580b910620284069883901621e64222875a8447034c41c883108020e0c1d6895c810f176c04340d38446210431280d2828b16ac3c7802d1019034e0a280d3110e1f2c13f87990702112422087f501360b2416987e10f661464498438181a610941118841110e1f2c40f88070eea20c41fa80b913f606440cb85490e761b2c37186df0c86194c07380db07011b2e21383c313de226418b850710b115260cb83f50cee18fc4f78380828b034c21288870f9605143cc80b102c223ac32b8a42828b0fe406988870f960dfc41888430fea088c42084e7084a0e4436587b3028a1cf4321873110c60cb440f88070b7a0ff444f80d9120109fe06984250446210444387cb02c223245448acc828b109444387cb12a617e43f085051261034e06988430446210431288870f9605141bf8382828b088c420862504fe210c06988870f961ddc3fa82d505920b4c3cc87e10f6608543fe8b130e8204b40a2815902de1f5446a882103be232c10b8505170206f411e84f90a921dbc2f289cd0e6a114c418896f017210bc59b86f08ffb08543bb89348d031b4442c8b29147a1a044814711885e233a13fc84301a60fd41c140d384fe20c43fa888701a6088c42087cb0eee18941bf82c905a61f843d9811b0e820144029805510421c4406a411b81a61ccc04880f90236035446a802b134e0c0a399c11516a11b2e16985878a1e24e21c0c19107021c9a13fc3f90b0e1f8436582231082189413f46cb910e0b243e5427f844621041c885870fc2028439987990192030c36588870f96097c2ea827f0d3218e433b87370be60d2c28287b30336139c59d85de8e67088c4208161086a258439988c88b0f221c3e5896b0f660b4c11188410a1e1894050885d0b0e210c31c87f50f321cdc06480c311f217cc36588450b7a1ff413988048b0f0b44302858692d725ac443898512ea033a4c2c02d1782210a4bac7f512d61e64048827501421dac42288870f960b54302895e92d703240618a54926308543bb881508921104365809b00a62f0a481c25f059209f245ec5c1110a240a111c2230fea221c3e5877705aa0b4c16487990f661f8410a88bd126224d6028805300aa208436587118e222a92498c7770fea14741298bc304362c644fb884291971f545a881df022e086a45ec7b3042a094c4c982ef118222f40b489750d95088e3fa88870f9600ec40f8807126220c421783f5017202b446388430d3e195c33e84ef04ba217455586990c72163c1d489f30c7e1cdc1e185f71236132418a831714a2056452088cb0ab60b6c0e28a8304461ecc2858a2892632ec4421490194a2097401d8b3d01ce0a6c05a80a50ab5238612f82aa9197221c57787ca917b1ecc3bb805300a201545c888cb161d221e44387f4914b09c445e4887853e210a43cc50f137d1b4e12386d28e2b0b9453745358bb622921c6c5350e2a115422b838d0d9e10cc24181650c690d2e166834a82b717042318b450c2d039606e815b01c917362e685cf0ffa2384422481d8b3a2ce23fec5d50b9e1f8417788448ba7170430a43c9875e0f242e947ef8552221c2f947d785a60b5416487f50f661e643f08173088a08543eb86cb01862dc23ebc05317051d065a881288e2317a42f3809a8e1f145428d80088c9f268c4dd464180d2177a2e9c5a907622e8418845d182c224d2131c0a504c5171e0a487f8831f063c0ca88588b331074498458b848609243254587886a18945e245458bb60aa447980ef01e22722171c9951202254a0bec4ed0a7a2c9a043c2e30032))) (q (ReplayFast.packedGroup 6 0x94c3cb883d12f61f2405c84ef070a1f7c1e5899306060ac44c081cd0a3a15f21c2c97b0f9206cc09f825310da1a444318995118a0b6c41f85bd15060e143b94137910a20bc41e84ef07ee22d444a882f017e04dc38082d5027e1fcc129803b0a3a15f412e81b30a4a2dcc43b48b5907a1fcc09f88b38706223244ac7f3027e137c272888d8946132a443ca730ff911ae2f1846a8e0b052c38285a10c2d0f2e09f87f50f82147c28b83ca85a304fc10a88410df203f440a8b9f05a2049a09fc13f110b1f2443cc97b10791ec6434885b05ae10e4006427f96921ec413f46738c96128c33984b710eb08b44cc47b18ee60eea09fc7b1027e21d441e4877817e10e44b3487585a6064c4c186970c7a21d441780b905a6260c34b863d0d3218fc48981931036200c3b883f7111a04d42e680e70522071412282410c6a191436b803290eb242c42bc3fd0a9d20e62538312870b150411884fb0a822d1c1c2464b895e128c119413f8f62215c12e872b10ea1a5c31e86990c7e244c348873f107a06a40c9890f09e213ac25184d500de20fc276883880df097448784eb0e5606a427884a309aa14940d581af00760a6440d88030ee2173c305813f0a9e0fc406d8bad0172246c51386e70dd218b4325831900de18da43ac2d310ed21862a584ed0c29215e3d882d304ba1a7c42a887685631e5c1658051042a05bc096874114921f6c15848538c9e1adc10680f90e81213e164885688d71024235806a908b097c163827c828f037c0a981470605210e16582be83a3091c0e8484184e6248241ccabb107520c64648ab50e4d20b627281b304ba00ec42e89590d221a5c0b288650c7a2b841108286905306cc3428821946e0a1a40fc2c9103e1f8a0fec1c903fa072a0a7c00f03c608540a7481f85aa0b4c3cd82150f6920361d6853d0b5d201e14f8846900b16f42d7411b87fa0f52001c0030235051600181448e67000c39947fd800622f23fac00311950f2600183c88e83000c3a047d580062f0a3e2c003177913f600184fc8f83000c5a8471d80061c723c7c00317010136001804c8eff000c5d14555800615521e8c00307a10e3e001838e8ca3000c32846278006189a1a7c003069d1dce00187d48ec3000c5594751800628b236ac0030f1d1ade00188d4861b000c186431380060c4a1a6c00306990c4600183108c9f000c3a8434380060d0a2a2c0030f81102600188848777000c43a424d800609321a9c003109d0b4600188288597000c410406b800601aa15cc22d03750ade16585448507128c27584b882330b445b540658d0a190c0af864f01cd0086001836106da014c07c811911aa1eb410f885303be0ae415b802100d5018e1fe803e80bb02c4020c2d510b900fe1dd83ea807b15041788618806710e405f82d500160a0c34c86390c7e1cdc006c9490bed002e2c88597127d000e001877f008200f41fe8b848007002c001800d0efe0174032806311721b9414f86d50b7a102437c803f008200cc01e8777008a1d8427785c9002a0f9c43083eb13f611a42d4818d03260d4c25d85190d6d1d860068003001601740328063117202e420486f907ea0034001800b00ba019403188b908121be42178763031a064c3b086b68ec7242c557867c8ec30174032806311720034001800b08121be4217803f0efe01142de8041007a12f44728bcd156e14143d985a9002a0d4c1f783910c4a08c42298add0b9e1b1a204c77f07fe0034001800b0ec20054204877e8ec31dfc57680410ec21f5c3e28762897f091c3b941cd897e07323f2c4bf14051f8625f8b1882b712fc0ad47d9897e2e6204dcbbf01351f5e55e809a8f9712fc402417d82fa026a119c23301351ece25f8a0e878b0f1404d4799943e026a3c1cb21013506fe25f81be8303060404d477b936e026a3bbc82d01351c3625f870c8eeb2c9c04d44a98952026a3b7c8f701351da63f2809a845f12fc1174759940a026a3aac8d301351cb63ec809a8e53249c04d46cb897e2a72364ca7b013519ce396809a8b87282404d43318662026a2dfc8cd013516ee339809a8a9f22cc04d41b98372026a268c4d1013514fe29f809a8a8f151c04d45438a86026a29cc539013512ae255809a899f133c04d44eb89d6026a2a5c5bf013514f62e1809a89e316ec04d44dd89ba026a26ac4d50135136626c809a89a7134c04d44ed8a7a026a251c4a3013513a625f854e837b12fc0de432d897e0cb2257c4e901350e0e276809a858312fc278403f85821dfc1ff800d0006002c372800b00c60d14160803f06c60db43bf849902e60424001800d0d92056401e80410b7a227c25786fd0b5a169414f82ff07ee02cc3ac82bf04ba1ca445a42c18efe01740328063058222e401f836d06d22f02160c03f0582146c3bd42c1801a000c00586f907220ee401f877f008214843aa8625105a1d84123887901361c8c0d98685050d00fe006800300161b941c1877f007e0b043bd834700ca0104006800300162e541fe86f90dfa20b42a584d7116a18945a6879889af0bbc2f285d287071dfc01f85b905821dec1a38065008200cc0068003007a002c14f87590d961be4459854b113e0fac37e85a513f618540c6819305de0bf41c186b6807f0b043bd83470efe0194020803f0a9a1dbc26b87690eee16ec26e85a9095e17243bf47698efe) (q (ReplayFast.packedGroup 6 0xe36310838c810f16d404341b58b6e06d21c7c5b5071d11c6257867288df17543f7446785aa21da232c5b50e29118e1a28b8888c316d4478427f85de09fa22fc3f912a91176273831a889b0fe459e42858b6a0a12225c5b50a69111e22087ea880711c4201444588e2112a1d1c47107450e8623883a0888711c4237443f88e21132037c49700dd10f6248806e8803125403743ff892601ba1fdc48f00dd0f2e24c806e82eb05d4037416b82d601ba0b6c16d00dd0f1622e806e877710fc037439f887a01ba1cdc3fb00dd0e66245806e870b1224037437d891a01ba1bcc39b00dd0dde1cf806e866b121c03742e388ca01ba16fc46700dd0b46230806e84f7117c037426b88c601ba107c39900dd06c6221806e8317111c0374177888a01ba0b8c17100dd05ce1ff806e82b71004037413f82e601ba019c3bb0ee6150426b4031904e1fb409f825d02b6205c05c84a309d61f5c03780330d9a1a6c32182810cbe290c0c681930f22056425c876f0f5600b40118030806704fc0ad88170fae01bc27584a307ee02e41bc83770e4e0ccc4118315111a12e43aa87ab031a1414169842f12ca1a4c019874d0c4205643c8875d077620aa0adc857027f056c037837d06f20ddc01d83f909ca04fa0adc15b07fe209a0adc82706fa0de401d825d02b616f453b84df03661334381874504d6187c450882282b70df41bc882b159e137c0d98a71099a0b6c38486a7053603640ad413f86721b0c43281b3099904de04b85b081a70b4c47a409b871210cc241408b85c21e62038c2e1031501be41e8071107601bc1dc8bad0ce901c6045807100de20f42de832d07fa0eb456b408b907a215c037407180de20f442b80710aa22744037883d0b7a0cb41fe83ad0eb62a9c44f898708da0f5419780df0bc2025c3d44079894613ac04d4071910a1fcc03882d505921e5c3ef806f027e04dc5d5881503ce14643b0864f043101c63f9806f00f21f7c0698071107e1794177883d139a153c1ed83c480e3206c401877102ee1e5c038867d0d8a20f405881b110ba18e439b808b11f106c63cb80b1084a1814389417780de034c03c87df0fe604fc41e84eb026e2eac40a8761156d04de037813f042a1f6c38e8a3f025a0b440d1820a81a720f43f9813f00f21f7c2a880d3107e16f42f282ef0f9618544e6884104ea1f6415d88a90346014c15840d38366138c01d85fb0b9e14ac06984cd0e121c04383868510d219dc2fa85f3084a022a069c06f06522c0a03cc5d500f21a6434b86390cee18f439b85f50be6109441e808b81160cb403783b9175a0eb42de8ad70eb5022e27385050946170c27884eb031a1d5418a89f1039215840d483350652136203cc83d12060634037807910da028409f84eb156e02c43cb8bab0eb501e641e803b00f2090c0d8808b0cf60a1a045c863122901e643680a101a621b403785d504be240c0c88019077201e404583a709c6204412481b303962eb4491867c80f321b403785d504be240c0c8803b1036200c3b8813704f60e541fe83ad00f2130a09bc86d0142034e03782df12120b8a03cc24909c61cc439e873904aa1a14338831b098a15aa038c86901a501be3f98885027e01c43ef806f107e179417789ad00f21be4420876b02061adc076882f026e1e5c21c82d5017e264c0ac81110cda18e45bb4079826e01c43ef806f107e0bbc2f2800500f20aec45489cd107901e643c81370f92083c03887df027e01bc41f82ef132605641c2817700f2068c09b8797105e02fc16a820f027e10e410f850507ee002c4ac43858bca1c12107c0710fbe04fc0ef825100e21f7c037883f0bca1ff209bc0710fbe01bc41f85e5027e0bbc4d688c10df2014c09b820b0562077c107887b00d603e43b581230b5624f2107c0710fbe04fc037883f0bca0bbc4d688c10df2014c09b82b10416083c4c942b18c9e085a105c1690ee61adc596413780e21f7c037883f0bca04fc17789ad1182068c37c40ad8416193a037c06f027e20bc09b883b0fe6187c41e897b0f92173c2cf879700e21f7c327820b0d6e03e410782fd047e02b42e184e30366072c33d860714260364229815680df02b441e897b0f9220bc09b883b0fe602e430f85cf0b3e1e5c12e803b00e21f7c09f881b10060c0c16d82cb056201b4212806f128606340cb887b14821414562406f8fe601c43ef82cb00da0b6c41e897b0f92097401d881b10061a4434c869710c61cfc489863f1482065c03740ad827e01c43ef81371076187c41e897b0f92173c417859f0f2e08543f983010ee61f040ef80fd022e206437c4071905e21e43e482c9146a1a44431803b026e20ec1e58a3b122a1a6448980b90baa206c4018771015a10ac48d864500e2139c51a869110c600ec51d86970c7a1a6448986a90172097c4f8819707ee039c51e81cb01b618ac52640ad905e21e43e482c9146a18e439b86990c7e02e409b883b070a175440d88030ee202b42fb43cb905e21e43e482c9146a18e439b86990c7e02e409b883b070a175440d88030ee210e445f80ad8a1a141c2af855d07ee13245cb80ad0d010e1641788790f9204dc41d82c90076206c401877114fa28d405c843708561a4434c86970c72218c489863d0e6e2b9c3688a3b178e0fdc4f880e701b62ca209bc13f0fe604dc459883c826f04fc09b882f0fe6) (ReplayFast.packedGroup 6 0x40e5478b7d052e036c0d5862880fb09d4421810300d5008610a8021068e0d4454c86c700a614643ea40218042214c03e8733028a2ab42f481010e82014402986d51085051610a8055025203f407c86c700561eb400f821f03be0d8c090c08300d501f601082150bba1f0408b80fd0416068c363402180421f040a2836d155a104c20881210c4e01f40914121828a0db455683bb0a0a1c5441b8425042a0a940508ba502421f4442583f50a3a21243128b3708a21a7c32b867d0de2063448e82b103be15343e8862508a216f41fa825d0076204c3c0819701ce12540c380dd06b608b41438702828b00843e08715106e0abc43d82cb0e0e0aec10681230142212c159814515590ace43d82cb0e0e094c424823f084a062c31283f50c9e170c59b84e30e3225fa157c0210f820854056874d0d760b2c42580510436048c15782b300561b1c049808f0ec22ab41b0804301051d8620883ef065a128c402402182020084556474d815a1fd41814021842a03f401086c68c9f0854282823f015a0944429864f0d6e094c16581e7041a05a407c88490246212c0508ba50a1a141c3e885c309c609740d9898f0e9a05162f4814513551d3638a88370b8610944098781155a062c08788290dc51c56224844115591c1e10a8917043e086402981e70d8e2dd4556445187ea10bc05c88090b2211444a4470585a60dfa381c4eb0df3128c26a4555970e155236bc03b12ad1b462d68271007d1aee2de884a8d73178c4c38b8e8cdb19b441942c784d60ab60b983e480030b842ed8265000218b415688f30cc6102c16380f48af712d41af857a8d6b109420046af85960af2078c0f101e6157234ac4a3087710ec25d466d906a00cc3f845178a2e1fc22f9c16d02ea01aa28bc29f106908ae0d9890b050e268c0ca8241048a0772019c033106e19b412e822b0a2e1a4434b88630c7a265417285f30f5e094c485818d09de1474597857d0fc208622f9c7ff0989145e33a85c908e608ac33680330a2e06340c987af04a62adc265899f0a3a2b2c2be835f09d216fe03083a28a2f11cc115866d04ba00cc41b890b0d021a0c16d82e112261f745668795120e1ebc129851688e705cc33a422b89461abc01988370c42173c33685bf07e20e0c12e803b0aa21ffc3bb84cb06521ebc0c982d3120e182434886990c7210a4219873f0cee1cdc2f986950a0a08ac3aa847305f1145e54187f50f82040428b46af870613c433945038c42140a2c0c3770b011a0654289948c6306cc132890b115a0a5a019c6af0d02102412b84ef168e16e42e5803302fa08c41ed8a5b0c611a0627786810bc6178431886af0c322d1c23683528d5f00cc276468190c200ce14f87c70d02158c16a80330f291a062dc84ef053e1f1c3408a730ffa095c54386af0f5e264c28e8b9c8d5f095c54387af0a3a132c2c284a500f621aa340c5a30bca132c3ee82c9150e1eba339c1730b9519b614f87c68a3f175443745178a3e145c318450385aa10d430444a9894614e459788ff0a2a179c28184a90332060c3c74489883a110a149c17502da1222088cb2f0525028e07880a3022119260c982470c8f27c4322c9e90e4d19060ba825706050f862e083e081ff118c00880ff08822d6a31ac2490a69096635d82588c5f188c474460582e6153a018c03110590e36018838c80cb00c4032458b8062162a2ecc031178d167e01885d8856f00c415b418f8062063a2b0c0310dad15760188858836b00c40da455b80622d4a087c031021d14d6018855a8a2700c454844cd8062265a262c03114fd0d5e0188356898700c453244998062191224bc0310c9112560188a40892700c451844918062228a247c0310a250cfe018833e887b00c4317442180621ae220dc0310c690e06018864686b700c44e3425980621b4202dc03100b5093601889d4845b00c435a41e5806225320eec0311289044e01881128333001400781a682d71dcc096411f848e2b9208ac6530d5d042e4f087948113004c1ad400380062a0c03ec0510595019e3d280c1018e1b9410a87d30332028412c80890baa12343fb80670c4a1b6c18a864080cf030406386e5033201f4044848d04de04540f784a700ce0794116821880cf085400988d900aa019c0858128822b04840c589eb03ca238a03ec0890182031c3728199091a07bc03e408984b2030406386e504de06641d98089023e047408a8381078a05ac0b8842300d6168c0ee841b049a085a1c0c3b307ea056410a87d30142175421787f9029216f431286db0be20c5439d84a7097217244be40898062096406080c70dca08543e9817b0fd21d7c050838107ea175421787f902920224312858907561b6c59b869f0cae28ec48a89f30c8e0c643144381891a030406386e5094e030406386e504de0f141dd834508421fe420f817302520e0421e44218b7a1fe220dc11d02d605c403581dd11bd106620c841a883f107c21085ae80fb047410f807d043909661dc8258891b15442e342598b8e141406080c70dca06642a885df166206642ef848d094e08541378199091e019c116810b04b1123e4d888d884b3004c1b8892f00fa04a2116c9a903ca08b410e805104b112361a2804480fb019c03e81dd00d50fee1ff807f07f5122e2e0826b14b500c63f680310f860a7c413448980d60d4c243c53f0b05))))) (q (q (q (ReplayFast.packedGroup 6 0x18c23a809707c20cba040c019110101e63de826b0b7201e430b8409003205d4037808107f60d843098acf0f22133c2a186b913d901e613580190f7a16e42d285e10bc62b3c16389ed065a133c30c840905fe0de4037404d82c215643a04019803205ca00fc5e505de185200cc7bd08e21f3403c8249048618942e4801f009a05342ab83fd09ae1f1c3dd842f0baa00642f8404d803e1ef403c84710f9a091c2e4804b0b72128c3ba8703157e0f6c1188b79134a186200fc7bd0c1a1e1c03c823f08e21f3412385c90096090c1248525029a151c2a187730606264c20482f30efe014429083a10106010c00f804c829b1894273839107e21efc2db81b307fa1f1c2178721067629ac361859302991c8627383150632191433d8717121626242b24645836616dc4318865112621fc24f81dc8c1b11c43e6862507220fc43a086fb0c860ff449287c680f311c43e684e707220fc4322871b0d561c9c19d8329062a183403c82828c1b11c43e686450e421bdc38b88630f7a0e441f885b907fa1f1c3068625085e229c23e815908a61be430b85e10fca0c0a37cc2db05de295c3dd464588e21f341fe860d0a4a1894474460d88e21f3427385b90df21c0c30681a9065219140e546f98f7a135c3dd87c708e21f341c883f104ca06cc143867b0d06218c37b890f05b6186422986938c4a2bca306c4a309d61be2238c6750f7a183427684710462146c28a89ec8c1b16e40b983fd0f8e10bc2e483f1065a16dc0d987990c1a146c28a879713a628443ae84691185183618a81b30b6e1f1c3d087bb04ca184444385a30b4a12dc563818d0af6242c306867b07de218c4c846118b6e139412b86110b0a14941c38a6b0676164c34986c28f43179417784d71692185c29d87fd08d2235c508479991fe1e643ae85e505de2d2430b87fd08d2095c5c989ec8f3323fc0d985b709ca09943cb84b5097a126c2d1818d12162ae433d479784ca1754282851b0a3a27b456085e308d217dc30b873105b62aa23c9c25300951e462dc832d058e09ac1da814707cd1e1654784928f0306cc2db829b1612099c57e8492863b14ac27181b30a1e091c2b387230d0a072a00cc5b70366099439888630536036439d86f7065a0fc42de80190b4a0fbc22988908033138c0d985bd04ca16dc3df87310e7a1cdc43188650d0a1b7448a829b14660c6c2c9849f03ba0ff400c8a670f8d0c1618684b884b30c1412c831c89070e6c4474407880e120a1cbc455072d101e20384808ee30ef41d583a90ab91dae1da83e080e3176c0384761937a27c23acc5db01151d4e1ca856c83db179c13981ec8e9b0bcc30b414382ba0b9c0a14741886a247a244c3ad07360f4a0a1c0dd08c2115c0a1415182a21222399c4a3097212ec25785228e2b02542a247078f8a0a3a37cc54b09a5021e04389028dd314fc11e40198032072235dc6010c060b9c22c4693836605322b5c4371455156e0c685ee892b0d4c18143ed87362b42140c4e307d90296052853483e3128c2698759030213e42e141d5885e1a4436c873112862d0454988988097156c2b587a1017200ec025842f07ea1e943d3825d05022d5c26481d5031a2abc349869f0cfa05640b2815d092a14d416d8a37038907560ea87b50f6e15ac3d0855b009613bc1fa80b905022d0418a88ff085e0efc2c987a7097a0a0c25c88ab0a3600c42d185ab13b22b0416a875d0f0a04040f8428183aa1ed43db804b0ab615ac3d087a50b7a097405c803b07ea1e9c36c86e310c61a6c3218145050221b44f980e703221d7424a81dd04fe0b943dc456b8ad61e922adc55b0f5d15ae14f87b68ab71edc0ea8bb10f6907563d287b7053e139c025839107f21e842b587af017210bc56f804b0c4a1e843d281d5049215ac3d7842f0172090c11f803b07f21e9c3a98319062e156c42d8aaf166e141c087455b80961e9c3a9869f0cae246c0ac815d06060e0416d855a8ad71edc273804b07220fe42b586a30ca61aea2b5c7b70ad616f419687b707fa0eb41f580d90d8f06cc36b456b90ae1eda0eac4e700961edc0ea820d0a0a15ac3d786c70d9a1a144f881cb031a06cc2e146c78f6e139c025839107f21aee488833b0652193e18a84748b8b13ac3aa44758b7a0ff41d684748ad7139c02583910c4a07542b58525041a14341fc87a50f4e1d4c5a6842f0eba171437d855309ae1ee22e2c04b0172139c1fc87a70c861a144f980e713e2072c0cb835a83ab139c025839107f21edc391871b0d0a1aac4f881cb0676063418a81b30505012e3db81730f6e193c2e284df0f4a0a7c3d0825d007607543a984eb065a06cc02587af01720fdc4ff80d901ba0f9c1f5845304d60e9c3dc84670b9e187c50989e70caa19ec075831b0931012e3db81d50c9e1714275832d0096223c44f83ad0f720f1456b83d5007e187c1978097140e2e2c3ae464f959e1eda0eac7b508e61eda025c3ad058d0126025804904ca0752193c327158d189e29284d48bbb0ddc04142b7862e12420eac1d5056d13062ce8969163d114621c898c86230ec4188443d8352137c29284c10a7a1be2159c2930801041608282ba85631e6c3da88530fc50abe25184b6854b10f44e7422d887a1ba2106c62512fd082e107804480430b2416a87930fce00843cf413384e204ca0a2c197016a250a057c0af02bd) (q (ReplayFast.packedGroup 6 0x7d40ed422f8bca0bbc4e6422d80260024008830e844306cc0d4864b0407139c42341f189ce05220dbc871009506b62558312833316dc174416b893a13da0aec0290f9d040e2198a4481ab099417088f280eb127c0d6887280c716f433940298206018c00c87d100521f342da84ef0f7e16f41fe87c701aa0cb40b581990eba057424d85a30b5216ac0db807501b20fbc229815103e219ec39f82bf05b625ca0f8c4e5121608ac0c6899f009506de01487cd09de23fc00c87d10366139408183f100c616d43df87570d461a9431e86530cde244c4858287112629440c6823f04421494298899f0b062d1c025838713da091419d8405056d06660d984e50b6a176c13282e114f218c434f86a3031a19e431e899f050e012c0fe8ba682d700643e880290f9a03540d984e502060fc403185b509de0c540b585db05c229e435186a10c7a194c3a28287067608fc1c384850b0505ae18a80d502060ff43e383f100c600643de80290f9a13bc0ae84a5096208bc1af83a3085e18420aec0d509ca040c1fe87c700321f443de80290f9a018c27787bf09961b2c0258ac70a0a173c310842f0be21cc439e88630d0a08ac03a40d582060ff43e385bd00321f443de80290f9a0fc403184ef0f7e1d5c251877709960ca41ec804b0c4210bc0ae85cf0eba12a40b6886300ea037406a873d0e6e1cec32186ab0dba1bdc49284c90f0e066418a8333077a06dc0b5839303af158428982e5083506663de84a300521f342de806309de0a0c2e2851b13da04042f485af0daa00ac0138123060205bc3b983a3090d05ae21784c910c6173c31086db06660ef407083930712164c23f851305ca17fc1bd81d703b9035600c87d100521f3408183fd0b9e1f1c031842f0c421ef427784a30996012c2f885f50a0a0b5c3948755158e1e1c0cc802f0af60d9c1b580d50a7e05aa0b6c67b0db21cc426485f10bea141428585110402080c3aa81c5062a06ac3b8415d8c42176c0ae808b0e6105762178ac10be9040e01486750f99018e01484730f9900a60148605065a00643e8802902061f1c0ad81b30b7a120c23a83ad113e114c1e28063065e025c5c587bb0c3e1422081c10308a600643e8861f0b9e0cb43de80290b7a05cc1f383e501b20ed430384db01be06cc33d82db02da2082081c0190fa2187c2e783f709c214ac2d987bf0eae28743a587430e8e1a9c342885b10d219bc52381b31126165422e849f093a0b94173849309222bec2e640818bb60b8453c88970c1500a600c87d10102176c01487c707f2188c1c885510f7e1d5c273842f029a0ca43bd85b30a5622c40ae833b062e0c640f886f10e322474571852d020507c6311842f07220fe42d9852b1162115422b885b10d22d5c2f885070bb215740d680b682bb10bc2ed86230d861b14355873f10d21bcc5118a470be22474081414d885e0fe4311872710621b14355815d10d21bcc38d8a470be2276c283855308aa1764317408180521f1c00c87d10b7a139c1fc862307221efc3ab842f010202dc0d984eb06621a8c37a86df00ea2474264835a810300a43e3842f00321f44273808107f2188c3df8757048e0924121814d00ea03742c5805b0d661afc16c87130e621cdc35586dd0e4e1324195852b0c89053621785cf0c461a7c35288690dee291c2f889db0207141c1bd40b7885e173c27383f90c46072c33e86830cfe21a437b871b148e17c42a9862e810300a43e3801915861f42014c02907fa16f406c8881113d00a61fe85bd00321f441fc80b701d2056404086c310c600a205bc3fd0caa181c2a740818e4e0ca41c883f909ce193c19d407989e213ac0f840758eae1efc00c87d100f2053432c86f30cb6194c31e865710d2195443283f70772020405b839300ea13943bb832906660c543aa85050b9e188407bc42f0be101d622f83290eee2c240d9887f050e17fc2fe8074816f1d5c3df80190fa201e40a6865710b6195439f85bd07ee02dc07b8319168103de3ab87bf00321f442de8079029a195439f80b70cae216c32c83f701ee08b41d5894a81ef16d414c82950a26040c1348267035e125c50684270c5a198c07b40b78b6a02dc053822d05320a545848591035214d4381845715d108b62da82e7092614d457b414d87ee16d422680e714a202dc053853502430a543c2829a81030fdc00c87d10f7e1d5c27584ef0f9a181c32a844d0f0101e62de83f700321f440b985cb00f21e1c05980e70caa13ac45086070f9901e63de81730b7a04fc014c5cb09be00643e887bd09d6228458481b30f9a0b6c3038a370cf6072a011c42f0e721bd452385f108fa141c116845a80331ef400c80790102020c3e385b90d722b3c26f84710f9a153c01189ed024219ec34188630df200a42298a8c824306cc48581cb031a08fc123804b16f618944a789170f0d00a600c80790102020c3e384710f9a0e441fc814c804716dc0d987c70f9a0e441fc87bf068e178425283a1004600a401f85ad02420f9c229846d0462174c27d85250fb21ecc03582bd097601b43dd818d121618c433d868305ba19dc4ef864484631be4352814d8dee1a4a090c3e30e9a037a014c3b50ed6025c1f540238bc20d1c3e383f9062a011419d802300521b0c36688630c861a1437c89250396185c27d8787047e11b43b98120810716e435c83ad113e) (ReplayFast.packedGroup 6 0xe920a0c1df009504f60a0813c8307085c025416d8bae293a010c0210ff5005640f801482771adc1814139859a175413281b3121e1a7c351867910d218f415385f703f607e40e34133865a0f9a092c5190a4228e2082c5170f8d03fe47e848081d709bc59f40e78a3615ea057c5050a1e12ec052c1a10095027628e804a812b166c2d0859d1019023604e809107ad01262b682250ac900ce1768104804f141c2ec8a96800300040138033008f0a7c0144033808e009c0008049017200ca024c0010366153c1f881a909e21c0c292808d0092011c01381c112861a4434c873f122618fc07580e714a227cc184829101b614d404a80338066066a04ac319007624641e1858f08f2180a046c00109be018a045c033106501260238001014a07040d988370172250c30286990c7e19dc4898047014a20dc40981b3035e0fd452889f301d6039c01c835b09920c6423b8332808f00040d9802f89e2137c55f402783e2000200ec6eb035a25da002c5cf04ca0b8416688ed16be0aa2000c203012a06cc25180a50386070426f81a901160004002804b10e20a8a002c75d0bd2212c2e787f909be02340178005084a0eec20b879d05ae17dc39e869b0d1e251c10387cf039e22ea002c8350946001400e87cf04da2c9200ec25d120e009c31c813f0e6e22fc3ce4005803a07d40028a9b0f9e069c0138183052617cc2b8857905d608f2013c25d120e0b4c34b86390d1a1cdc10488bf008e02ba002c00514c200ac01387cf04ba241c31c8737117e1e7409f8124805f128c1cf83af005e0c9425c802b07ad00be2f48048803b07d42f484a3003a1f3c12e890705a618e439b85f7084a1d54157802f0daa03fc406820a81ff0a4c2c2840105a20d4a057cb430f3902363ae84df0a0a17a41a284a30eaa0abc563802f00931b54406401d95360aba000c08b014a212c2e78095080a06cc251880f0386070426f81ab006e099417080010e621cf443186a90d361a3c476890301b21f3c438804b059a0aa4076808d0092082428285610eaa0abc319831514c2007413883b70142027a000c0a510960b8413287f9011615442e78095080a06cc25185b5101e070426f81ab035e06a401b80af10c61aa439f88ed01fe012c438851d04a61f3c2be82c91206149447982a90d2e182c0468139026617dc279848f03b600041ac835d0d1218dc33280bb01e904ce39f85cf0ff2012c28e82530afa149430584530a7e17cc251842507fe0e6c26540ff90c623b42e787f9059a03fa057c0a510960b84132808b0b9e02541a281b309461fe40e181c109be06a401b86550d161a4448187cf10e2012c16680ff11da1a7c35086790e8a0aa407680af0092082428288e7055e29841db8ac7073e1942024c2e10ff2203c0248133027e1e72057c0a51096173c13282e10366128c26f887100960b3415480ed11e607640458551012a10143fc85b5038607040d581af006e02bc104813306fa0a4a057c3f10b9e203c26f85050ac2144415786670d9e29843058085027603d431980af083504ce170880f008e01243ce83bb025103fe1a284a301b214f41d983c509aa0fa429f839b0be62b1c28285710d6a17da045c551014a212c2e78095080a0d441a281b309461fe440781c30382137c0d781a9006e18840998871009605b43ae82cd04aa1e7407f808b0d161cc410382090bf2073c0238425085e20d438f82ff06021ba43b9408b8a7a022a07fc79d0946137c438850511ce1d5415789e3005e298407f804484ab0b8413286210b9e16d421a82550ac2142c28886cf0c061d2c3a486a70d62058c47689c10272106a12ac2cd05c217e4398873d0d521a3c024820882db012c251826d020e298415784b9051e141418a80a10db620d4065879d0cbe0b5c21a8b150cad04ce25187f9101e137c0d487cf04ba140c3ce8133088205b448389031286012c3ae80a10e3a2c8a0b6c4050b6a1a4439f825502da1d7212ac6390e6e1a44354886304ba18842e782e10592254c42788ed086613320b6c4470202114c4b9852705b614943b284d482671f3c12e8621068a128c26f8835085e1824169804b0a3a2b1a04ac4df036606a412a82030ece06cc052884b04d220d421786210b9e128c2da880f09be06a401b853d087a0fcc26a872d054621c4473804b0eaa0abc4bc878f076a04cc2f5840302da1cfc293860308a60b6c2a28095057509a60d9826909ce0b62069c50f01a6241a16cc7f909be211c3b382d91396083c2c2835305261d541b382e308010b662518347158d09a626f81b303520956273884704631d9c3aa832f0a7a1cb2110c1a514d9066e273883282af066c02540a58366137c2a581a9094613542a384d90c96070411081f10a9e0a7c1f88173005200ec12e83db07be08bc00d85d512060b24348869910c61aa418589130462183c12e803b06161aa443181c1036606ac0d780370ba228ec1348773014a0a4406d82a901da055c035806d0702198407a833d081a128412a40a581ce2cf405a80a4856f001400780110ede069c29080550eaa0d9c50b885e84d3139c3cd42318366152c0d484df094613642a783db045e006c55f83d9053e00a412e803b02e60fc426a8547038206ac0d78037100a1ff44e6806d05b60a6415482a7011a04e41c085350cc21a1c00b876f0ba2061407a81a7067a))) (q (ReplayFast.packedGroup 6 0x90c12480b907ee042c4ff895901ba1262033c32d04d6019c3ca810b800600545a640b784ba06cc143832d0cfa019c42a810a803f000c2dc82ef045e007c3ec834b0f9501e6001879b0f3e1e2c14f80290076097403c852b03660cb42de80b702e604dc05c83f713fe03641f583e70b5a0e9c2d283b508a622a40408789057e0b6c48785cf00061e6c05c825d07ee0ee434f86a110aa216c3a2810b077e17b450e413780061e6c3ca81370666006a05bc0030f3601e43cf878b0c46281c3c483f90b7a0cb40d984e30a560a7c014825d00761e343a781370f2a02e44fd89ff032e03640a885c90b9e02dc0ea89e7049219120a8c3eb07ce16b42d283b302a20afc1768442826f16f41fe83ad08ea223c44f803f15ae0f4c5c38411026d05360c881dc80f3215c3ca879f00061e6c3c6874f00f20ca42e7814d0c0905f637f8ae282cf16fc2bf411b88020b8c1a940f5878a1002055c0cd069216ac129403d84e203141294031841e25b2004c141038d000e2a881491762002405580030f3e00f42a88473053e00a404584ef02961e4c04e824b0afa168c2d584a3094a07343f082bc800700f42a88473053e00a404580b907ea03d408d89430d3218fc18484ef00060fd405c8b4114ce0b4c18a859300621d520a5c6210e09046e0c68193043e1e4c165830b060503d62828551011611cc1fa829f005202e412e842f00060b4c4c1872512cd000e3c9803d053e0024277809d061616142be822500060bac1b08326807b1d742a88473053e00a404580ab04ba00ec05c83f5007a2ddc348869910c61aa4489863f121a245451d89f3084e0c241c0841b0cc20d5c08d82e111da0aa406d80f4823711cc1fa80b916ee1a6431f842700761a444318a3b0c721cdc3548009085e2aac0068ac90ad62384279863a807b00f43ae40ab853e00a412e8473053e00a42a8808b02c20fd405882d512b1024e31082d506fd022612b816f10a20c0a03fc083005100f616482cd004600a2004c551029202ac08d84ef0012146c5a385850a820e741af840900d612d440e814b060500262778279012614ec01e85a30bc6258c0be800900220c3404e84b4807b024c29d84ef04f216e401e8b7f0012004400985ab061a12d425c8089013900f62a0811b09de16e423581ef0b0a01fc1bb807b007a0cb42dc8067171e059c21f8417028e023c09141ef823600f4041809c8127046c01e84ef04f216e400f857d0a2a02740c9809302fa11a413b417d8b46178c4b180090022022418240938c320b6c340403d8cea16e40be84ed0c96024c1ed8613007a258c0dd411b8b720bf41a9879304fe046c3ae82c5047e064c2728a1909fd046e276893681570a7c00c409389da0e0c5a3408384ba2c4200ac6250c42212404181350f9a097401d85c7011610bc2de83f50172024c19681b30ec627fc0c6819301b2059c09280ab0b920fd412e83eb07ce0e9c1da846d1556119c10d80150f36014c0e140ab824a202c25b82d1097a126c51c836706d600c416a82c90562070a049c6250c42212404181350f9a171c04580b907ea0974217854f0eee0ca41ed822f0eba0b2428f895b118e141423d86c505f21712041c6250c4221241fe8acf00ce0cb4275406787fa020a013c3ab01560efa011c29f0126046c28b802300ce0524312878b02c210c4050834e80470a7c052809302361fc410b828f04e21b942d085ab11161d740a484e707220fd43af87e9085e18942ea88830f16014c5da81ef062a29ac19d858907521b0c36286ab0ca6218c43486f30e3628ec48a8a470be224740118a2f004d07be0a482830976281c19681ef02ce1fea08dc09306f6109408d80a101960a7c0a4878b02c218941a7411b84a60df42d6811a86fb085c14f80a5051e09c419286e486f70dec3ad40d18e6a03441eb437b81260284065829f02921e2c312836f82c210d41a7c8c91512290a163c0cd018a0d3a068c217051e067c18840938c0a05cc068826b0b720dbc19682c707ce16940498b068667187c50340d18b7a05cc19980d086df153c129832d0da1034614f87f106de019c146854f065a2b5c2d48093076603440f7893c86df0a7c3fd81490c3e153c12a835d940e1d72199c29f02b605243fd861f053e05242a78a07065a1d741998474827701a425b404b8276012a092c1250095007600e804a83eb07d454d435983ea1cca1a4c82500950cce2aa804a8007000c025427f83ea09fa0a7c14f009502b6056804a811307d404443318792012a185c7f500950ba63b4804a85cb07d45d741ef83de012a16cc1f506dd0b4655b804a85232c74025426996f2012a113c2270095085610a804a84ab2da402542539256012a034c069009509460fa8348820f07d4083424b8996012a120c1f515450896541804a843f21ec025421d83ea282a10dc6b7009508660fa8978842f2344025405180a2012a027c04f0095084e109804a8413092c025405983ea01620f3c1e70095081e0fa852283f71464025405380a6012a0f1c1e30095069e0fa81a680af07d402b41f9843a012a0f8c21b0095015602a804a83bf148402541c78432012a0e1c21f0095067e0cf804a8347068c02541c184a2012a09ac847053e052202dc1b3121608ac14389a3032a2c2412282410c5a04d402d40a7814e25c20d6c6a111d9068603783ff06c2) (q (ReplayFast.packedGroup 6 0x2241f285a5004105c60a48569070e05cc044806f07ce0f941da8a9e8247000c01781cb03661812086c1710666100202cc10d00b1042608681088033048c00c412982520062095c12b0031049e093801882e305c400c418b83160062199c3bb003105a60b4801880a3014400c405380a60062064c0c90031031e0638018823b047400c416f82de0062061c0c300310306060801880ab015400c432788920062080c101003103ee07d801881f303e400c4117822e006207ec0fd00310bee2fd82fa864717ec221431f8bf613a2188c5fb0a9900863098020861b185c010430b8c2a0082184c61900410b7e16f8020860b150c01042f585ea008217bc2f700410bce179802085e30bc401042fd88d2008217cc46d00410bbe2a3802085b30bbc01042d38a820082166c53b00410b1e2768020856f152c01042b38bc60082158c5e100410a762e0802085171794010405b87ee016a038c5b500e10a062da86ba8457139411541bf895a06fa069c61f01a502062d9808084f70b2428f426b8b6e18c20a8c15702a101d62d980748277055c09d41038c4a040a125c5b7112508fe2d68706846716cc14042298b421b4210ac2e708c1080e2f48866829f09cc0a741fb87ee13220e2c02316b1059e25281668337000c3b34125813a04920c4c4f10e05005600180148117022c3f8418580f60d920a5c22909e904fe3be80030ef104b613d8020819f203c001880a811f0c9425180cf171a0f3c47387670a7a0f1404740cf94da0a3c25981848003080c00084df09ca128c11984ed015a04b44e587670222033c245412d925218740c48b04815b0d1c2314093806a00dc36b408984d60082015c12d0031000626f8001000600bc031804700560004001819b017209e427284a30042137c2e78015169a052c04981fb0eba006418a82150db614142e18ac70f1e02b41a2834706160ada000c2030ff2139401584df00020224010813f05ae20d421c85cf0946071428287670bee1cc439e88630d3623144c1875d02ba09b40fac1f516490716044824b047e20d421c87290eaa063418a83f70166071414e83c28497128c3aa8933158d0226044813f8946092a044c0190042173c251883504be0574145875d05c2099446282cd0d3e19e443482a901da0ac409f80890566031c0608a6111c90ace09382d903160eec3878ac6856318840e8428b894609b45928b6f14c207d406080fd0ece1d5456387a315a9097e13c82a284b7000435388c4845f29b453089af0dd507ee25185c5097214140c68808832717dc398886314f1034e2e780d2805f139c3fb402b80561394017820282cf07ec1a440d38326034a015c2b109be000c272802b055e06745c68167030b06140d3c39f091106163aa82af00060cbc118853910ea15f20b3c00309ca137c01582af033a2e343aa8325062229b453084a302ce02542d7841f0302105445283df07a5059e00182af0eaa0c7c197823101c714e4067c87502ce2662065c2cd0eb9019e1d7853d101a106420a83f9019500ae272809500061d9c1d7809d0a0a139425185510b8e008426f802b0b5e10642f484150eba0b340c284b9064a019c047862107f2032c1e6828e81970f4c2a280a10196036400c843502c2038c2fc408f85660e6c2b8865107fe13540dc85f280cf027416680030ece0ebc2e7815d0326019c310839b091215141ff808f027e033a033c25f1502019a0c2c75d0a0a00840c684b307ae0fb4050828b058d00ae27284a30042137c12d85a705f20bf425c81850056298c530402b875e05740d382d300560f5c212822f073d0bf612d8021064a29b436a815d0b6a1d7400082e105a6260c400829685f306340c984b902ba0c9453642c78c421c2c0ae428b833a0a2c163406780ce1ca4169888885db110400c408784ba0b24043886c85d70f1438a8422858b06c448241db85c20e3a0bbc2a70552076c07981768563000c151427f83de125213bc53f0af9090e29b8488845f1884304421f8b5612d41918ac6843b08743fb421783aa1fda0f0c0cb00310746166871082ef0cfc344404b80320c441e840218042212c00188fa8043212c025883707fa0082099c50d08662c6a010c04b106e008442585bd0b9613ac19683ad07d62a9c56b83d302aa10442214021809620dc09981b303c21f44010884b02b616f419683ad07d62b5c06c84890dae05dc34f8bb3003104ce425815b0a9d012e10b81e10fa200845bb86970c7a1a4410f80190ff6218c09f884b000621240f087d10c0a25040d986c705b6074406c804b05c605cc099421f83c21f4405c884b000621240108439042e2ddc34c86970c72181431f863d0e6e06cc1fb828714be157c00642179096000c0f087d1004200541bf420d82ee00620eac2470a1e07520f7c13f0031078649687fa83ab139c106401980321e720e6c1a90c4d05462ef81e304e62e1c35781c1038d04de13781e082170ec43e2407988361bb2033c09d0e51016e053805a803f14ac30f85cf007609740d986070d8e2a2c26d867b0e2e1cc4350849d05ce117447481030e8a2d542cf4019803201e42a7801f0f2a18143c5829f0052019c3c583db045e02de085801a80cf1ddc00fc4eb0b722afa00cc079003e270c00c401f80f209e4150801f0036266c12e81b30e1a000c3cd874f00ce0cb455380b70f2a) (ReplayFast.packedGroup 6 0x674137834f108e12bc1748729022212e416b8505079a019a04dc77d012a188421a81610b6a173c00084a307f2023416b80e3108e12bc056875d05c21d6445786550cd219ec377873108aa2a5405189a3013617e4285855c811b0fe407584a305d200f412a88470dd61d741c88325059e02bc56d4017894607840688017056e018408588470196038c10681ef0056049c0c2840105be04b42cc872f04e2023412285ae81c7091c28780010c4a0a641fc8391031a161c4fe8109051d005e0f08017041a122200bc5b50b9e034400083b90c42005c287824701c6032c3ae82e1113614a414c839107f206542c389fd085210cc12c40e381a2091c0f0800104da0a3c0c6829881a30784075803d04a61bac0b38b4b01a20b4a00bc62103c203ac00084a3108e12bc17480ad01961d7404a87590caa19ec37783f914a2268c00b86ad0cf21a843a188c5039a0a1200bc2e104ca211c17486210b9e1df406a82a903b2074c00b86a10e8a0a141c6844a802f03b4257877d118a23b40d480d901b608c44528405069a005c31540ad895e128c05682e904da0a3c53081070462272c0cd80e2821709b4145828f021616ba07fc32b00721afc0b286e701fd018625184af015a0adc163827b05421354010806113320bf408842ff89460e6c11c880c8523124414881ab06350b4e17689ca822b0ca452c8115066d07c60b4816f04360b2c035814105a607c20d7c493035e1caa0cfc19f018e0a3a072c15f143611940728490844b0b2c112424984921d4a0aac98702aa0f9217bc06b02820aea023c047029d0bd619580390d7a2bec0a4407782ca0e4c03b40d183c20c9c19080d0823b0a7415982fd061901463c9828d0386014408e82f485a7045c15d42c985b60b6412782ff0eba097402882c9109e11bc39e80ed0d36186c00c423d85a608f2157c169055d0b7614582f6836b099426181b482130c542128734801f0424007821884f30a7413c424383de0c0a10bc28b166906c61cd821703620e7c11dc23b1395085e044821704860ffa166c28b05b9087e16c821e85630ac41668118866b0a2c04c432385aa10e41fb896486170b6415e409984e602620c4c101031204a4165821305750bde16c830a85eb093c18142dd85b20c32148c4910aba036c59e427f81f209fa10fc26d043e0a4410d806b02de0c0a15cc28b053a0c2a157c16f00d50a661c88760852707bc06084010b3204a2095c36b02550a4614582f70521087e14582f5043d0a4607c82be84f70adc163824f054208d2089c2dd09862be4089427981120c32122c2b1065d081e157820704770c141588118846b0b1c185421f82820af210ec0fd024d064e1e78b0c8233022417d410581120a7424140bf80061fe40018505084a02740cd8411082a0e7c1998835017e002c0ae40bf85ae02fc13d875d023218e439b85f70b9e0b6414e830c801709e400581930209002e0058505084a000c1fb809d043a203c3be819b06660b5c059800d00b71a7c32b867d00b50876272800b895e002a009c75d01661a72005c00b06da1454251853d09a6135411684150826087415c8012832714541b6839f048901be1cd853d007d002e1b6800309f20a4427c836d0006272c28b848d0ae215cc27c856f084a000c208841508260ccc0c982c70a7e0a4c2da806f0a7a0fc418182db013a02cc407850505ae1ec4251813700161a7c32b8a63043e06ec14b829902be08bc00b835a832712341998417082215c4282842504760fc403782ff0be60b4c11a85cf05761d74167819284770ccc28b848d0166104c20b8415082213e4282842506460c7c11d823505761d741678a79001a1a7a191c0b3036616dc196829d061a0fbc16c80d90eba09944ff400d90b621a400642fb853a0082148c39f1395093e17982f100d5017e030805f05f619020a9c59d051a13041e784b88027160c12780130822104c148839906ee0e1418182cb046e0bec0a983e88523004c2098583043a16fc0dd4013802606ec03082370b060c0c1d18398802715f428a8012849f0adc16384af052226842c182a1061600841788411066a26640dd824f08890a8615b85a305660ac411684d285230b1c1a982f305f20c2213bc2b30562272a127c26f043a0f1c14742458006272a120c24f04ed087e120821909a90876255899c82c709140b14217875a0e6c044854483130144094414f8ff200b601682a08133078c0a78101058500b604c854f005a0ff43f8415587d60554191410f8172216c0878aae830300541bf402d805a0a820b8c85b166e156c557414987ee297448d402f81fa0a42016c02f051a00bc04c83b909d60abc141802d11b900be04c80230772000c0a4828f04e209bc10e86e509d6087c1418777005e0c541b483f706520cdc3668685039606a40c484f9040d05260c6809909e213ac2518181065218140118003043a191c0a44099813205242708023000608740d981cb0cfe1c6c10b4123966e1c6204cc171065a026401181490a1e05c41458bb902450ab62de8089055902662de808902e60f9c18683e501322a820b8c023000608740a4852b09c20cb40d982870cf619fc432873f0c0e1c6c12580d90c5e16340b983e708a6187c50e412382e2000c10e812282e3000c10e85bd029219f443488f90cfe1c6c0018605005e0cb40b8852502e6)))) (q (q (ReplayFast.packedGroup 6 0x5e0c5823a8027001c02382b700420c342008305049e0de44e540078546000441a87f90946009400380310c3e005c05286c1002612ec21c83150089005e30f875d05c20994065850f0072236c205846e80270a8c3fc804703de001c01884e70aa2000441a83f7004a1d742e784a3014a1b0434a84bb038607e418a81c1039e061c1b980130316064c4e580ad003214042d080ed022a1372009c1ef0526014a003c0250546000441a87f9101e1df40238405000e00e400b80130a0a01e200bc001106a0094202800700720fdc3ae82a30ff2011c0f783330026005c02980a10d3a0364023833300a6278c13780c701e2128c29e83c50766107c1f7812909a2084c117405384a600ac0298a6c802f029400084a3164a239414480168073139c30f875d05c209942e7880f0efa032c2878247044624ec23789f50e620e2c1ca82150a521cfc5104013814a01a2003c345000220d41fb80250eba0a8c2e7880f008e128c42384af036e2b1c0658505000e10e405987b1002617dc29e83c507661a7c32b86c501b21cf41f7891b04b60ca40394007808e211c15184a3068a00042578ac7017e06dc3fc802503de03d402f85790ae20c0c003853d09a9001e1a282370376001c04340258546173c00088350ff2203c3be8047094600941fb8039087202cc018861f008a0c5405780790be223bc5cb404589ce02cc1fb83c30db21b8c36f84650c86194c0a4815f0cb900c602380010946211c257819b158e12d4120820f00620d9c2f9811a807300943fc82a304da173c00088350b6a203c3be8047094607bc0498045108e187c273850f048e039414780a10182278c063817b01fe040401c89cb06220b941b18371025203b407c806b00da10041e5845307b616ec0d481cb0cf619f4341873f10d2244c2078601029228ba01cc17b09ce0fdc2da864d03da13f40d482db00da072c44d8aff0d0614bc06e81dd0cee00e404b410189ce07bc1fb826d094612ec0568315068e0d7c0c589fd072a0c4420083cb07b616ec0d481cb0cf61a0c23289130cee0bd419b40ff83d206e411740e58126091c287818d14c227c4073887d0cf902b600084a3051e2c3425d404584da000425184af03362c9447380ac804b1fe41518001106a203c3be804709460d142028025008a211c03c850f015e0294586888a80f3139c30f83f7016610e42e785b50be205e459b8731062e195c38c874308ca01e4072404584da000425184af03ea06da012c5e906a20d141368001008e07bc1998093020204a40938251004a01141ac407387ee025c19c8073049903ee2f7898c81e309c4060825281cf030410e40ad8002128c25a8ac70f1e2d8c0c580fd02510126257804881471084051855c80f3173c19e85070a5205b4124828105ce01e2051c267035611742498296811f0004251808e812f0c6419b40498092128c16380e7054101261638118808f1fe40008835085e0a8c02380490146211c312809b0baa025c3ae40a3856e000425182c7095e039c1508ac700420bf40cd4097800220d41f982b7085e128c145826d05b216bc11a83b5108e08fc31281d50a1e02840914049800220d4407877d09460ba41fa88470c4a253c273839101261d7404b873d0e6e1ce439d86430d5619c437b8a510e4e0cec18a80af009203fa04bc5d50722139c31283f5014a10bc00084a301ee291c2828507015e1a5418a81c3067629ac10d86c30d5616241d4812f10c61bcc2108915123a0e0204ac4b9096e0c542828a68808f0a8c0008835085e188404a804705ae1c4c39e86431249011e04a85cf0c42000441a842f0136211c2578621000220d4251853d012e1d7402381d081370754287889c812f09b400084a3095e2c940ce8a610f06278c08380fd0bce066c4e584b506ce04aa04ac621000220d440784a305d2211c2018095129e024c3ae40958722139c1fa85cf0c4210bc04a80f7015e0c5419d8a6b0d860e9c0ed4095885e1cc439b873b10c61b7437b88ed118a07ec48e835a8127071412a408f82ae2392046c0a104a9021e02b806b01f604a2038c093010e1f72037c101031205bc0b482cb05ed01a600084a309760d441a28b63008a070c0fc8007041207ca033cb63038501861f58097007d000642b8000808f1d6439840338436071a00ec3af07360baa000c80f04be000200bc053005500060238000800b095c2ee40018ff2057400b800100c2211c0d8801d05ae001200ec625086a05841a780a1011900162878b0a800316d42e780170efa000425183b900ce026c5c6817b033a09bc00e82d70066187c287824704220e6c034875d05c201c40ed889b0e461cf433d852904920dd436981cb01e20d6c0024069971a09bc062806907360eb429e806f058a2e2c1164069971a09bc1cf82fe80672e340ce84a3108e12bc08884b9075e023a00ecb8d04de06740bd80c5019a16d42e784a305d20cc4423861f003a1d7413282cf05c201c44f3873d0e9602541ba844b02da0e6c229817707d21ab406c81ac803b078c0a8801d00d206e41cf85e9006617cc161821b083a060c0c28400813703ac04d81a70146187c12380ad13e206341478a6d064a0e6c4a840ad8cfa21a45e284250911028e42384af0462066c12081ba813703ac01e82530dd602ac5a5839f0d81019e2518161086a188404d80a1171a) (q (ReplayFast.packedGroup 6 0x6cc1d6826d051e0634530890b020e03f433d8683114a218c48980d901d20a540ac82db01ce1d941938b8b0021005e00a8023014a004c42380d1013a1e4c01b401580020a8c00a801f065a05cc04482ad07ce16941da827905e6037a00ac2a30052005c16a80210162006c00a836e803700c40454017854600ac00b80010052138402a4017802e07bc00082a3003e000c196817301120ab40d083e7076a07040a3401780020a8c01080150056138401480170ffe1db401a801b0ac600040d9803b00661a4434b863910c618f439b8a3b050e2bc40998ae70bb100ce00081b304ba051413e826300662ca4398873d10c61a1418d81b4806b0004151801f004216f400182d905160cd416e82cd0fb20be418582bb043609d418186fd022e068c0c1401780020fe401583910546005400f85bd0052000c05c842f0062005c00d828b05ba0b343ec8453061611f42d581710de100ce13e826315e204cc57381910ab900ae01980010056007c1968105008100ae0158033800201fc151402b80020a8c001801f0b7a00a41fc8021011600e405c842f00361d8c16c82dd059a063408e87d905f20494019402180020a8c00f85bd065a0ff455383ad08ea0bf403082450b61007e00f803505460084014401f806a187c15180290056011c00f83230ffe013a023c01f03de000400f82a302e600d430f85cf005206cc1a0804705b619ec410402b80020a8c001801f02b600ac01a8029065a0004058815b0a56187c16a85cf007616f455383ad08a62b5c300884d0eb500ae0f7820d07fe0f2c0c2802b0252030c0648599009608e404c403580020a8c0148083003e00d4020c001054600a404580b907ee00ec19685bd02e609740d989ff01b20f9c1f583c505c616a41d381250436119c12182db0d02063401bc067097500d600082a30052007c001880b0ef20cb40ad85bd154e0eb423a83c500c22b5c1e9832f041a2e2c020801a803f012402e800107f20a8c01484e10722188c295803b0b9e01a4031801f060e10bc06b88b10a0e017c01a803704ba27fa02fc00107f214ac5aa810f0e3218ba00fc00100d2018c2e783f909c2188c3ff876d003e09744f380db00be195433d869113e6242c0a2814c80c700042e783f909c20e44311852b01721ffc3b6801f04ba279c06e8063093a141c0be824a80930174151802901160fd405c8015085e012400082a30052173c00180b910161de401d825d03661d8c4ff81970322036c31481dd092614cc4f281ae809327cc544804880bb0004151832d00b9017e00081b30a560974432805f093a092a034c0010b9e040c28687390ce22b8a02fc0010c46284c01d805f16aa065c4c7406381b6188c01d80b501c2017c32a867b0dde101c148405f8002188c29588650e7e01d41cb855c80bb16f41d683fd02aa2b5c1e94055897e0002029c18b0801010600082d50b9e097453c82e10d3e215433c804104c2211406a82a9017602a43738191029603bc07984590101013e30f80010b9e017416a86910c72218c39f8737143a04f42168ae706ea0a92024c3930a9100262f983010011011e00081b309c621943038a13098e08ca022c26d05160b6415e82190571003e14e826d05b20a2c16682dd042e0afc08e82f9001d00e600a8b4d011500be000861f063900b600085b703661cc439e88630c862cf4090401381e216ac253819f0625001e1d8823e8003001c0168007053e0004003801309d61ddc1948063005e001c275806300520b54018c181005100be0098007000600044198015086a05844184013800e004c016829f000d004e0038605000e00a400087770652004c0178029002a1c12017c0070006000432488328027001c016802f0052004c00384f109d6172c000877707b60b3405b40138002001c016802f0eee0ca427580290006128c41980150e4e1b3434d80130346170c134850505920472009c001000e00a4016876f002606342b184fe805f001c00a8031005e001c3828028806300c40038015000e00b401480b90b9e005c3ae801303460a0c58b85c28027001c2758013011e077c02a83430b8a07c407e8367025100c60008007005a1ddc1948015005213ac00184a30ffe20cc2e784e707220fe439386c30d9a218c354873f02861a6c03881450062068c2e18269012a109403740318002001c00188330e4e1b3434284e70ffe13ac3b7808f031a1bf40e48647010a18d2017c0070052000c0008833004309740694017885e1b82009c00709d6128c009827504e60c3c3644013800e13c42518013005e080c0084013800e13ac25180130bce17a409d822d0d91004e00384f101321d42003c7f9008e001c1518049108e000441a84a3002e02cc010808907ee00c4009844f06da0d9c05784bb031a029412387b115c9004e000883507ee011c0038089016610e402488470946004c200827705160d8c1af875d015e12ec167800d031a047c052403182ea17cc12782ef0611008602380070546012415b84a3068a0d44159812d14c600841868a6105de0b64179824f01be0ecc1f78137099e07cc1878207009e086c0c14017808e001c15182b70946009400b8047000e02242518047000e0adc01281ef00921004009818504ee04a4015836306be024453084ba804b07bc159812d06660c34200824f00f604a40158289083d) (ReplayFast.packedGroup 5 0x9e2002c001000a138c30f852b002a002c0c680a50a1e091c2b38b670e45002e000800509c6187c2958551002e173c2d98015005e008c00582c10efa203c503875d04da0954050800d106a2c941fb84390936092c38487010c861a9c342885b10d22cdc05385cd03f6291c28380a2801b000400a8023065a0e6c5c680cd06622b5c253813b0b36054c00e400b8002024c1ae4009833612ea002c001002e0054067813f00120064423801b001600340c681a5051a298448580430cf619f4341886310b6244c002866d07ee10e405e80b30b9a1ec41df815f0292075a002c015020e0ed4136839b058a0f5402c89cb170e07ac2f9800500f9003600080170012006400d800b05ae0054136884709ca04fc067828f0142008433683f70872007c05e8451001a216c03285110a16009c2e683bf0e12063c0f285970496242c2fe89d70cf50086000801504da0a3c00b832d07360eb45c680c5007e166c01080bf05d6066a010c001065a0eb400a826d051e03141cd803f0b36177c0df832f079e007200cc29f0029002e00081ef002a002409f80cf04da008409a866d00060fdc00f885b001606340d2828d14c2242c1da80fd01ce027c33d86830032062c06c88631226015c0368780801700540f7802104da0a3c06080c7107200a40058b328053005413681ef00420a3c06080c710722c9400189e3014200a42ef857701ea066a014c01503de008418a8b6304160f04094840107960e9c13f83dd056a04da004c001002a008c0528847013a1e4c0e381c3039e00a4004875d14f20b3c34f867901a900260008015013a02943c981c7001205040f38225063e1602014c015014a008c00980d108750086136820d03c2039c0758007051e1e3c1eb4017800213943108017086a00841c8802900570b5c2c340298002008400b84350c4200540b08a07069e02343ae40218002005c21a862100420b5c067813f03660fe4014890b050e08ac0ca81ff005a17e2014c67d10d2257a010c001002e188400a832d00460294423809d0f26071c0e1802108062d8c11489b50976094c2d48ad6804300540528023007a02ac1d6883914da1bac25d825303c60f34050875d0cbe076c32a4017802e00bc0008551002a008c0528013058212dc28280d701a2145a00bc001036613941fc813f019e188400b80150b9e16cc14f801b04da004441a842f003e216c43481fb004203dc3898a61051a08140fe8201076a03f433d867f013e218c03b80d90241008642d828f01420304063883901f62cda00fc00109ca016a00dc00103661d740658a7905c21a7c351826b0cf218f406a81f7050d0046000801503c2))) (q (ReplayFast.packedGroup 4 0x145c217800507e6139400485510c4a0e4400781d501361c5c2c685d510ca092c3ae852505b20ae2007c00109ca00540028023014a087c00982c10eba175404a40098002005400385170b6e06cc002832d026a033c09f8003080608a414e8009003e216c00780eb051e0634530890b076a19ec1f5886301b20a6c0228b6c801f02845808ad68013005404e805104a5001e0008007086a00242718625072200ac0008009072218942a88007002a008c1fc82c10031002600a88070002001c0b083f90b6e04fc06784350772001400a800304220024006800f0eba099448a890f098a19ec33e868302fe19ac4898163152a044a004c001000a0a740018015065a029404e803d015600fc53686eb04a60f342ef4007802a001c14f8016800f00541fc8807000200540f080eb037a001c0d985b7000a0cb400180d100220a743ae80cb04ca1754004818d04422984485826b0cf60b6c43186a9053603641f788b705f203b41a982ab0606073c11e82ae8013000c0f0828f0b5629b45a5832505da002200cc001075a001414e880f002a0cb43a0804d0df6036434283ef04560bf405282d1044e272a00bc3f9002a03440f080110196038a006c0010d461a9431e8913045603a2005c09d0f26071c0e18001065a04141588b630bbe12ec0f985a305e2) (q (ReplayFast.packedGroup 3 0xb341fb875d0baa001c42382c10012032c00f850f048e21a42fb8287084a10ac21b867b0d0619fc200886302fe19dc0b5838716c2277c2ae4009802a0294009802504d1001e002808903de0ac4003811d06060c244e5857500a5001e000877d101e001400a832d020a145c003801f0cf20a7404482cd01960ac43ae85d504ca0fdc27281b30b6e0b6c1278139052e0a9c154806d06ee0434215800d03b2074c0988354800f0a7404482cd002a02940054003802a001c28b8009000618944a740038002002400a80070a2e06cc00281350006139449284030caa195c14e885b141a0e9c2cb8593033100260008015000e) (ReplayFast.packedGroup 2 0x14f0002001c00280030b6e005419684e503660414044829d0a2e0b3405983f708721d7413289ff01b20fbc1d385a5077e0bec13c86d90a4a0b6c5cd4007802a0a7c00080030366005400281ef0b6e0cb43be880f09ca0414044829d0a2e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478474 : (runProg 6 (evenMask 217) (s2478474,get4 s2478474 0) p2478474).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h12 h20 h27 h32 h36 h58 h60 h62 h92 h94 h100 h107 h114 h122 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u36 (R u20 (R u12 Z161 12) 20) 36)
  have u7 := Z300
  have u71 := Z301
  have u76 := (R u12 Z546 12)
  have u84 := (R u20 Z970 20)
  have u91 := (R u27 Z1341 27)
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478474 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4086,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1091,Z2261,Z3232⟩,⟨(R u71 Z370 71),(R (R Z1312 u28 28) u58 58),Z2460,Z3512⟩,⟨Z635,(R u92 Z1649 92),(R u101 Z2742 101),Z3786⟩,⟨(R u65 Z840 65),(R u101 (R u71 Z1997 71) 101),(R Z2909 u128 128),Z3937⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4123,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u7 Z1135 7),(R u101 Z2322 101),(R u62 Z3267 62)⟩,⟨Z440,(R u92 (R (R (R Z1441 u76 76) u84 84) u91 91) 92),(R Z2511 u50 50),Z3575⟩,⟨Z696,Z1756,(R u114 Z2798 114),Z3831⟩,⟨(R u114 Z908 114),(R Z2058 u100 100),(R u121 Z2938 121),Z3999⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4158,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u20 Z1183 20),Z2362,Z3338⟩,⟨Z472,(R Z1497 u94 94),Z2601,Z3651⟩,⟨(R u7 Z725 7),(R u101 Z1889 101),Z2841,Z3881⟩,⟨(R u20 Z974 20),(R Z2141 u58 58),(R u121 (R u107 Z3037 107) 121),Z4021⟩⟩,⟨⟨(R u71 Z321 71),(R u57 Z1244 57),Z2412,Z3443⟩,⟨(R u12 Z547 12),(R u27 Z1566 27),(R u36 Z2653 36),Z3713⟩,⟨(R u12 Z771 12),(R u101 Z1933 101),Z2875,(R Z3910 u32 32)⟩,⟨Z1053,(R u107 Z2207 107),(R u121 Z3142 121),Z4060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4094,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1102,(R u37 Z2285 37),Z3236⟩,⟨(R u1 Z392 1),(R u92 Z1317 92),Z2472,Z3524⟩,⟨(R Z647 u69 69),(R u37 (R u1 Z1677 1) 37),Z2757,Z3792⟩,⟨(R u65 Z851 65),(R u36 Z2022 36),(R u57 Z2921 57),Z3964⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4127 u60 60),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u7 Z1145 7),(R u62 Z2332 62),Z3319⟩,⟨Z446,Z1470,(R u121 Z2525 121),Z3589⟩,⟨(R Z702 u94 94),Z1765,Z2808,Z3854⟩,⟨Z917,(R u57 Z2070 57),(R u121 Z2942 121),Z4004⟩⟩,⟨⟨⟨Z261,Z4164,Z261,Z261⟩,(R u20 Z1201 20),Z2373,Z3385⟩,⟨Z484,(R u62 Z1507 62),Z2616,Z3656⟩,⟨(R u71 Z739 71),(R u101 Z1895 101),Z2853,Z3885⟩,⟨(R (R u20 (R Z994 u4 4) 20) u28 28),Z2152,(R u92 Z3098 92),Z4027⟩⟩,⟨⟨(R u71 Z331 71),(R u57 (R u27 Z1251 27) 57),(R u107 Z2420 107),Z3451⟩,⟨(R (R u12 (R Z571 u4 4) 12) u28 28),(R Z1577 u32 32),(R u114 Z2674 114),Z3754⟩,⟨Z787,(R u101 Z1937 101),Z2882,Z3919⟩,⟨Z1060,(R u107 Z2219 107),(R u121 Z3150 121),(R Z4065 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4098 u60 60),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1109,(R u101 Z2304 101),Z3253⟩,⟨(R u65 Z418 65),(R u27 Z1358 27),Z2483,Z3563⟩,⟨Z675,(R u101 (R u65 Z1703 65) 101),(R u62 Z2773 62),Z3820⟩,⟨(R u20 Z866 20),(R u36 Z2028 36),(R u57 Z2925 57),Z3969⟩⟩,⟨⟨⟨Z87,Z4135,Z87,Z87⟩,(R u71 Z1167 71),Z2342,Z3325⟩,⟨(R u12 Z452 12),Z1487,(R u114 Z2573 114),Z3596⟩,⟨(R u7 Z707 7),(R u36 Z1839 36),Z2817,Z3873⟩,⟨(R u20 Z924 20),(R u121 Z2100 121),Z2999,Z4010⟩⟩,⟨⟨Z287,Z1222,(R Z2381 u126 126),Z3395⟩,⟨(R Z488 u76 76),Z1517,Z2630,Z3665⟩,⟨(R u71 Z746 71),(R u101 Z1901 101),Z2859,Z3898⟩,⟨Z1024,(R Z2164 u122 122),(R u62 (R u57 Z3110 57) 62),Z4033⟩⟩,⟨⟨(R u7 Z342 7),(R u121 Z1271 121),Z2435,Z3467⟩,⟨Z605,Z1588,(R (R Z2698 u84 84) u100 100),Z3759⟩,⟨Z799,(R u101 Z1941 101),Z2888,Z3925⟩,⟨(R Z1074 u69 69),Z2223,(R u62 (R Z3179 u58 58) 62),(R Z4070 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4115,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1124 u94 94),(R u101 Z2313 101),(R Z3261 u128 128)⟩,⟨(R u65 Z428 65),(R (R u27 Z1364 27) u28 28),(R Z2487 u128 128),Z3569⟩,⟨Z682,(R u36 Z1727 36),(R u114 Z2786 114),Z3827⟩,⟨Z895,Z2051,(R (R u57 Z2929 57) u58 58),Z3975⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4148,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1174 71),(R u62 Z2348 62),Z3333⟩,⟨(R u12 Z456 12),Z1493,(R (R u114 Z2591 114) u122 122),Z3620⟩,⟨(R u7 Z716 7),(R u36 (R Z1843 u4 4) 36),Z2833,Z3877⟩,⟨Z956,Z2117,(R u121 Z3026 121),Z4016⟩⟩,⟨⟨(R Z298 u69 69),(R Z1233 u84 84),(R Z2404 u43 43),Z3434⟩,⟨Z493,(R Z1521 u32 32),Z2644,Z3707⟩,⟨Z758,(R u37 Z1911 37),Z2868,Z3904⟩,⟨Z1032,(R u107 Z2198 107),(R u57 Z3117 57),Z4054⟩⟩,⟨⟨(R u71 Z362 71),Z1288,Z2451,Z3479⟩,⟨Z628,(R Z1604 u91 91),(R u101 Z2729 101),Z3763⟩,⟨(R Z809 u76 76),(R u37 (R u7 Z1971 7) 37),Z2901,Z3931⟩,⟨Z1080,(R u36 (R u12 Z2241 12) 36),(R u62 (R Z3184 u58 58) 62),(R (R Z4076 u32 32) u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4089,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1094,(R (R Z2275 u76 76) u100 100),Z3233⟩,⟨Z386,(R Z1313 u58 58),Z2461,Z3514⟩,⟨Z637,(R (R Z1656 u94 94) u128 128),Z2748,Z3787⟩,⟨(R u65 Z843 65),(R u101 (R u71 Z1999 71) 101),(R Z2910 u128 128),Z3938⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4124,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u7 Z1137 7),Z2325,Z3272⟩,⟨(R u12 Z441 12),(R u92 (R (R (R Z1444 u76 76) u84 84) u91 91) 92),(R u121 (R u114 Z2516 114) 121),Z3577⟩,⟨(R Z699 u94 94),(R u114 Z1757 114),(R Z2803 u126 126),Z3832⟩,⟨(R u114 Z909 114),(R Z2059 u100 100),(R u121 Z2939 121),Z4001⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R Z4159 u60 60),(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,(R u20 Z1189 20),Z2366,Z3339⟩,⟨Z473,(R Z1498 u94 94),Z2606,Z3652⟩,⟨Z728,(R u101 Z1890 101),Z2843,Z3882⟩,⟨(R u20 Z977 20),(R Z2143 u58 58),(R u121 (R u107 Z3039 107) 121),Z4023⟩⟩,⟨⟨(R u71 Z327 71),(R u57 Z1245 57),(R u107 Z2414 107),Z3445⟩,⟨(R u12 (R Z568 u4 4) 12),Z1568,(R u20 Z2654 20),Z3715⟩,⟨Z773,(R u101 Z1934 101),Z2877,Z3913⟩,⟨Z1054,(R u107 Z2209 107),(R u121 Z3143 121),Z4061⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4095,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1103,(R u37 Z2291 37),Z3237⟩,⟨(R u1 Z396 1),Z1322,Z2476,Z3527⟩,⟨(R Z651 u69 69),(R u37 (R u1 Z1678 1) 37),(R u62 Z2762 62),Z3801⟩,⟨Z859,(R u36 Z2023 36),(R u57 Z2922 57),(R Z3965 u32 32)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4130,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u7 Z1149 7),(R u62 Z2335 62),Z3321⟩,⟨Z447,Z1472,(R u121 Z2529 121),Z3591⟩,⟨(R Z703 u94 94),(R Z1791 u43 43),Z2811,Z3861⟩,⟨(R u27 (R u20 Z919 20) 27),(R u57 Z2074 57),(R u121 Z2943 121),Z4006⟩⟩,⟨⟨⟨Z264,(R Z4166 u60 60),Z264,Z264⟩,Z1210,(R Z2376 u126 126),Z3386⟩,⟨Z485,Z1508,Z2618,Z3658⟩,⟨(R u71 Z740 71),(R u101 Z1896 101),Z2855,Z3886⟩,⟨(R (R u20 (R Z995 u4 4) 20) u28 28),Z2154,(R (R Z3099 u122 122) u128 128),Z4029⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u57 Z1253 57),Z2424,Z3452⟩,⟨(R (R u12 (R Z572 u4 4) 12) u28 28),Z1581,(R u114 Z2675 114),Z3756⟩,⟨Z788,(R u101 Z1938 101),Z2884,Z3920⟩,⟨Z1064,(R u107 Z2220 107),(R Z3155 u126 126),(R Z4066 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4101,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1112,(R u101 Z2307 101),(R Z3258 u128 128)⟩,⟨(R u65 Z422 65),(R u27 Z1361 27),(R Z2484 u128 128),Z3564⟩,⟨Z678,(R u101 (R u65 Z1704 65) 101),(R Z2776 u50 50),Z3823⟩,⟨(R u20 Z875 20),(R u36 Z2029 36),(R u57 Z2926 57),Z3970⟩⟩,⟨⟨⟨Z88,Z4136,Z88,Z88⟩,(R u71 Z1169 71),(R u62 Z2343 62),Z3327⟩,⟨(R u12 Z453 12),Z1488,(R u114 Z2586 114),Z3602⟩,⟨(R u7 Z710 7),(R u36 (R Z1840 u4 4) 36),Z2824,Z3874⟩,⟨(R u27 (R u20 Z926 20) 27),(R u121 (R u107 Z2102 107) 121),(R u57 Z3010 57),Z4012⟩⟩,⟨⟨Z290,Z1223,Z2382,Z3397⟩,⟨(R Z489 u76 76),(R u62 Z1518 62),Z2641,Z3666⟩,⟨(R u71 Z748 71),(R u101 (R Z1904 u69 69) 101),Z2861,Z3901⟩,⟨Z1025,(R Z2166 u122 122),(R u62 (R u57 Z3111 57) 62),(R Z4050 u32 32)⟩⟩,⟨⟨(R u7 Z343 7),(R u121 Z1279 121),Z2437,Z3469⟩,⟨Z609,Z1589,(R u37 Z2710 37),Z3760⟩,⟨Z800,Z1957,Z2889,Z3926⟩,⟨(R Z1075 u69 69),(R u36 Z2234 36),(R u62 (R Z3180 u58 58) 62),(R Z4072 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4118,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1126 u94 94),(R u101 Z2316 101),(R Z3262 u128 128)⟩,⟨(R u65 Z430 65),(R (R u27 Z1365 27) u28 28),Z2488,Z3570⟩,⟨Z683,Z1730,(R u114 Z2791 114),Z3828⟩,⟨(R u114 Z897 114),Z2052,(R u121 Z2935 121),Z3976⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4149,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1175 71),(R u62 Z2349 62),Z3334⟩,⟨Z457,(R Z1494 u94 94),(R (R u114 Z2592 114) u122 122),Z3635⟩,⟨(R u7 Z720 7),(R u36 (R Z1844 u4 4) 36),Z2834,Z3878⟩,⟨(R (R Z964 u84 84) u91 91),Z2135,(R u121 Z3027 121),Z4018⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1235,(R Z2408 u43 43),Z3436⟩,⟨(R u27 (R u12 Z496 12) 27),Z1553,Z2645,Z3708⟩,⟨(R u12 Z759 12),(R u37 Z1913 37),Z2869,Z3907⟩,⟨(R Z1046 u5 5),(R u107 Z2201 107),(R u57 Z3118 57),Z4055⟩⟩,⟨⟨(R u71 Z364 71),Z1305,Z2455,Z3508⟩,⟨Z629,(R Z1605 u91 91),(R u101 Z2734 101),Z3764⟩,⟨Z811,(R u37 (R u7 Z1973 7) 37),(R Z2906 u128 128),Z3932⟩,⟨Z1083,(R u107 Z2250 107),Z3211,(R Z4078 u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4090,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1096,Z2276,Z3234⟩,⟨Z387,(R (R Z1314 u28 28) u58 58),Z2462,Z3515⟩,⟨Z641,(R u37 (R u1 Z1666 1) 37),Z2753,Z3789⟩,⟨(R u65 Z845 65),(R u101 (R u71 Z2000 71) 101),(R Z2911 u128 128),Z3961⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4125,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u7 Z1139 7),Z2329,(R u62 Z3278 62)⟩,⟨(R u12 Z443 12),Z1447,(R u121 (R u114 Z2519 114) 121),Z3578⟩,⟨Z700,(R u114 Z1758 114),Z2806,Z3833⟩,⟨(R u114 Z910 114),(R Z2060 u100 100),(R u121 Z2940 121),(R Z4002 u32 32)⟩⟩,⟨⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),Z4161,(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,(R u20 Z1194 20),Z2368,Z3382⟩,⟨Z476,Z1505,Z2607,Z3653⟩,⟨(R u71 Z733 71),(R u101 Z1891 101),Z2847,Z3883⟩,⟨(R (R u20 (R Z991 u4 4) 20) u28 28),Z2145,(R u92 Z3087 92),Z4024⟩⟩,⟨⟨(R u71 Z328 71),(R u57 (R u27 Z1248 27) 57),(R u107 Z2415 107),Z3447⟩,⟨(R (R u12 Z569 12) u28 28),(R u27 Z1571 27),(R u36 (R u20 Z2657 20) 36),Z3739⟩,⟨(R u12 Z776 12),(R u101 Z1935 101),Z2880,Z3914⟩,⟨Z1056,(R u107 Z2217 107),(R u121 Z3144 121),(R Z4062 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4096,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1105,(R u37 Z2294 37),Z3251⟩,⟨(R u1 Z398 1),(R u92 Z1328 92),Z2479,Z3531⟩,⟨Z652,(R u101 (R u65 Z1692 65) 101),(R u62 Z2767 62),Z3805⟩,⟨Z864,Z2025,(R u57 Z2923 57),Z3966⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4131,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u71 Z1161 71),(R u62 Z2339 62),Z3322⟩,⟨Z450,Z1473,(R u121 Z2532 121),Z3593⟩,⟨(R Z704 u94 94),(R Z1814 u100 100),Z2813,Z3866⟩,⟨(R u20 Z921 20),(R u121 (R u107 Z2093 107) 121),(R u121 Z2944 121),Z4007⟩⟩,⟨⟨Z284,Z1212,(R Z2378 u126 126),Z3390⟩,⟨Z486,(R u62 Z1509 62),Z2619,Z3660⟩,⟨(R u71 Z742 71),(R u101 Z1898 101),Z2856,Z3891⟩,⟨(R (R u20 (R Z996 u4 4) 20) u28 28),Z2158,Z3105,Z4030⟩⟩,⟨⟨Z334,(R u121 Z1268 121),(R u107 Z2427 107),Z3454⟩,⟨Z599,Z1582,Z2678,Z3757⟩,⟨Z794,(R u101 Z1939 101),Z2885,Z3921⟩,⟨Z1067,(R u107 Z2221 107),(R u62 Z3174 62),(R Z4068 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4102,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1121,(R u101 Z2310 101),(R Z3259 u128 128)⟩,⟨(R u65 Z424 65),(R (R u27 Z1362 27) u28 28),(R Z2485 u128 128),Z3566⟩,⟨Z679,Z1712,(R u114 Z2780 114),Z3825⟩,⟨(R u20 Z876 20),(R u36 Z2030 36),(R u57 Z2927 57),Z3971⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4137 u60 60),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1171 71),(R u62 Z2345 62),Z3328⟩,⟨(R u12 Z454 12),Z1489,(R (R u114 Z2588 114) u122 122),Z3610⟩,⟨(R u7 Z713 7),(R u36 (R Z1841 u4 4) 36),Z2829,Z3875⟩,⟨(R u27 Z932 27),(R u121 (R u107 Z2106 107) 121),(R u57 (R u27 Z3012 27) 57),Z4013⟩⟩,⟨⟨Z293,Z1224,Z2385,Z3432⟩,⟨(R Z490 u76 76),(R u62 Z1519 62),Z2642,Z3668⟩,⟨(R u71 Z749 71),Z1905,Z2862,Z3902⟩,⟨Z1028,(R Z2167 u122 122),(R u62 (R u57 Z3112 57) 62),Z4051⟩⟩,⟨⟨(R u7 Z344 7),(R u121 Z1280 121),Z2439,Z3473⟩,⟨(R Z621 u5 5),Z1594,(R u37 Z2716 37),Z3761⟩,⟨Z804,Z1958,Z2895,Z3929⟩,⟨Z1076,(R u12 Z2236 12),(R u62 (R Z3181 u58 58) 62),(R Z4074 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R Z61 u4 4),Z4119,(R Z61 u4 4),(R Z61 u4 4)⟩,(R Z1127 u94 94),(R u101 Z2317 101),Z3263⟩,⟨(R u65 Z431 65),(R (R u27 Z1366 27) u28 28),(R u57 Z2499 57),Z3572⟩,⟨Z689,(R Z1737 u50 50),(R u114 Z2792 114),Z3829⟩,⟨(R u114 Z899 114),Z2053,(R u121 Z2936 121),(R Z3977 u60 60)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4150 u60 60),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1177,Z2356,Z3335⟩,⟨Z458,(R Z1495 u94 94),(R (R u114 Z2593 114) u122 122),Z3644⟩,⟨(R u7 Z722 7),(R u37 Z1885 37),Z2837,Z3879⟩,⟨(R (R Z967 u84 84) u91 91),(R Z2138 u58 58),(R u121 (R u107 Z3028 107) 121),(R Z4019 u32 32)⟩⟩,⟨⟨(R u71 Z319 71),(R u57 (R u27 Z1239 27) 57),(R u107 Z2409 107),Z3437⟩,⟨(R u27 (R u12 Z499 12) 27),(R u27 Z1564 27),Z2646,Z3710⟩,⟨(R u12 Z765 12),(R u37 Z1915 37),Z2870,Z3908⟩,⟨Z1050,(R u107 Z2202 107),(R u57 Z3123 57),Z4056⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z1310 u28 28) u58 58),Z2456,Z3509⟩,⟨Z631,(R u92 Z1637 92),(R u101 Z2736 101),Z3767⟩,⟨(R u1 Z814 1),(R u37 (R u7 Z1974 7) 37),(R Z2907 u128 128),(R Z3933 u60 60)⟩,⟨Z1087,(R u107 Z2252 107),Z3220,Z4082⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4093,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1098,(R u37 Z2278 37),Z3235⟩,⟨(R u1 Z389 1),(R u92 Z1316 92),Z2463,Z3519⟩,⟨Z644,(R u37 (R u1 Z1672 1) 37),(R u62 Z2755 62),Z3791⟩,⟨(R u65 Z849 65),Z2011,(R u57 Z2919 57),Z3962⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4126 u60 60),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u7 Z1143 7),Z2330,(R (R Z3289 u32 32) u60 60)⟩,⟨(R u12 Z444 12),Z1469,(R u121 (R u114 Z2523 114) 121),Z3579⟩,⟨(R Z701 u94 94),(R Z1760 u100 100),Z2807,Z3835⟩,⟨(R Z911 u84 84),Z2064,(R u121 Z2941 121),Z4003⟩⟩,⟨⟨⟨Z247,(R Z4162 u60 60),Z247,Z247⟩,(R u20 Z1195 20),Z2370,Z3384⟩,⟨Z483,Z1506,Z2614,Z3654⟩,⟨(R u71 Z736 71),(R u101 Z1892 101),Z2850,Z3884⟩,⟨(R (R u20 Z992 20) u28 28),Z2150,(R u92 Z3088 92),Z4025⟩⟩,⟨⟨(R u71 Z330 71),(R u57 (R u27 Z1250 27) 57),Z2418,Z3449⟩,⟨(R (R u12 (R Z570 u4 4) 12) u28 28),(R u27 Z1572 27),(R u36 (R u20 Z2666 20) 36),Z3753⟩,⟨(R Z782 u32 32),(R u101 Z1936 101),Z2881,Z3918⟩,⟨Z1058,(R u107 Z2218 107),(R u121 Z3149 121),Z4064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4097 u60 60),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1106,Z2299,Z3252⟩,⟨(R u65 Z415 65),(R (R Z1339 u94 94) u122 122),(R Z2482 u128 128),Z3534⟩,⟨Z659,(R u101 (R u65 Z1698 65) 101),(R u62 Z2768 62),Z3816⟩,⟨(R u20 Z865 20),Z2026,(R u57 Z2924 57),Z3967⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4133,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u71 Z1165 71),(R u62 Z2341 62),Z3324⟩,⟨(R u12 Z451 12),Z1484,(R u114 Z2570 114),Z3594⟩,⟨Z705,(R u36 Z1819 36),Z2815,Z3868⟩,⟨(R u27 (R u20 Z922 20) 27),(R u121 Z2096 121),(R (R u121 Z2945 121) u122 122),Z4008⟩⟩,⟨⟨Z285,Z1217,(R Z2380 u126 126),Z3394⟩,⟨(R Z487 u76 76),(R u62 Z1510 62),Z2626,Z3663⟩,⟨(R u71 Z745 71),(R u101 Z1899 101),Z2858,Z3897⟩,⟨Z1023,Z2161,(R u62 (R u57 Z3106 57) 62),(R Z4031 u60 60)⟩⟩,⟨⟨(R u7 Z336 7),(R u121 Z1270 121),Z2432,Z3463⟩,⟨Z602,Z1583,(R u114 Z2684 114),Z3758⟩,⟨Z798,(R u101 Z1940 101),Z2886,Z3922⟩,⟨(R Z1072 u69 69),(R u107 Z2222 107),(R u62 Z3178 62),(R Z4069 u32 32)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4114,Z35,Z35⟩,(R Z1123 u94 94),(R u101 Z2311 101),(R Z3260 u128 128)⟩,⟨(R u65 Z427 65),(R (R u27 Z1363 27) u28 28),(R Z2486 u128 128),Z3568⟩,⟨Z680,(R u36 Z1723 36),Z2783,Z3826⟩,⟨(R u20 Z878 20),Z2031,(R u57 Z2928 57),Z3973⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4139,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1172 71),(R u62 Z2346 62),Z3330⟩,⟨(R u12 Z455 12),Z1490,(R (R u114 Z2589 114) u122 122),Z3613⟩,⟨(R u7 Z714 7),(R u36 (R Z1842 u4 4) 36),Z2830,Z3876⟩,⟨(R u27 Z935 27),(R u121 Z2109 121),(R u57 (R u27 Z3014 27) 57),(R Z4014 u60 60)⟩⟩,⟨⟨(R Z296 u69 69),Z1228,Z2392,Z3433⟩,⟨(R Z492 u76 76),(R u62 Z1520 62),Z2643,Z3670⟩,⟨Z754,(R u37 Z1910 37),Z2863,Z3903⟩,⟨Z1030,(R Z2168 u122 122),(R u57 Z3116 57),Z4052⟩⟩,⟨⟨(R Z360 u4 4),(R Z1282 u91 91),Z2450,Z3477⟩,⟨(R Z624 u5 5),Z1595,Z2722,Z3762⟩,⟨(R Z806 u76 76),(R u37 (R u7 Z1962 7) 37),Z2897,Z3930⟩,⟨Z1077,(R u36 (R u12 Z2238 12) 36),(R u62 (R Z3183 u58 58) 62),(R Z4075 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4122,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1128 u94 94),(R u101 Z2320 101),(R u62 Z3266 62)⟩,⟨Z436,(R u92 Z1433 92),(R u57 Z2503 57),Z3574⟩,⟨Z691,(R u114 Z1755 114),Z2795,Z3830⟩,⟨Z907,Z2057,(R u121 Z2937 121),Z3979⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4152,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1182,Z2359,Z3337⟩,⟨Z459,(R Z1496 u94 94),Z2594,Z3645⟩,⟨(R u7 Z723 7),(R u37 (R Z1888 u5 5) 37),Z2839,Z3880⟩,⟨(R (R Z968 u84 84) u91 91),(R Z2140 u58 58),(R u121 Z3036 121),Z4020⟩⟩,⟨⟨(R u71 Z320 71),(R u57 Z1242 57),Z2411,Z3439⟩,⟨(R (R Z540 u76 76) u91 91),(R u27 Z1565 27),Z2647,Z3712⟩,⟨(R u12 Z769 12),(R u101 Z1932 101),Z2874,(R Z3909 u32 32)⟩,⟨Z1051,(R u107 Z2205 107),(R u57 Z3124 57),Z4058⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z1311 u28 28) u58 58),Z2458,Z3510⟩,⟨Z632,(R u92 Z1638 92),(R u101 Z2740 101),Z3784⟩,⟨Z833,(R u101 (R u71 Z1988 71) 101),Z2908,(R Z3934 u60 60)⟩,⟨Z1089,(R u107 Z2255 107),Z3231,Z4085⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478474 ok2478474)
