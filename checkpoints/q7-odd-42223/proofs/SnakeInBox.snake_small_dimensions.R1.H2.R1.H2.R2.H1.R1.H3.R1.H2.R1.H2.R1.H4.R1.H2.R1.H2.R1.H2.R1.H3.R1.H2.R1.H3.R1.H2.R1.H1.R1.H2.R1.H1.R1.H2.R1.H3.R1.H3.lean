import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2480437 : Store4 := (node (node (node (node (node (lf 155653) (lf 4228259887) (lf 127558718357668) (lf 155653)) (node (lf 1745043) (lf 106115288719529) (lf 901182) (lf 1745043)) (node (lf 53330676293649) (lf 179227241136199) (lf 3277151) (lf 53330676293649)) (node (lf 56627600613411) (lf 53332287332425) (lf 56627600613411) (lf 56627600613411))) (node (node (lf 1122313) (lf 35737416572945) (lf 7047274569) (lf 1122313)) (node (lf 47830836387863) (lf 35738356211759) (lf 3195149) (lf 47830836387863)) (node (lf 123708011454617) (lf 22146793562) (lf 116558433779736) (lf 123708011454617)) (node (lf 127005875364007) (lf 123709622395033) (lf 127005875364007) (lf 127005875364007))) (node (node (lf 900812294652502148) (lf 12953460905) (lf 1049465172316979368) (lf 900812294652502148)) (node (lf 14563877015) (lf 35738356260913) (lf 3260711) (lf 14563877015)) (node (lf 29140078338083) (lf 15101206673) (lf 105565196386356) (lf 29140078338083)) (node (lf 97318121808009) (lf 53332690034719) (lf 97318121808009) (lf 97318121808009))) (node (node (lf 5435957257) (lf 34638307680295) (lf 7449960551) (lf 5435957257)) (node (lf 4228112407) (lf 1153027619828400288) (lf 3162443) (lf 4228112407)) (node (lf 125905424130211) (lf 47834326425623) (lf 123159530176596) (lf 125905424130211)) (node (lf 33538393350181) (lf 9445746397716005191888) (lf 33538393350181) (lf 33538393350181)))) (node (node (node (lf 1335443) (lf 7449600047) (lf 61029808136231) (lf 1335443)) (node (lf 1745049) (lf 106115288703129) (lf 3162371) (lf 1745049)) (node (lf 10805829785) (lf 15436792007) (lf 3309933) (lf 10805829785)) (node (lf 56628540137507) (lf 48933972287513) (lf 56628540137507) (lf 56628540137507))) (node (node (lf 40134926016521) (lf 106114751783085) (lf 7047258153) (lf 40134926016521)) (node (lf 10256632915856673923090) (lf 4362592287) (lf 3260687) (lf 10256632915856673923090)) (node (lf 6644080675) (lf 1941701) (lf 94569274638376) (lf 6644080675)) (node (lf 22542605918217) (lf 6241869907) (lf 22542605918217) (lf 22542605918217))) (node (node (lf 1187981) (lf 3557187619) (lf 7449960491) (lf 1187981)) (node (lf 7969822190145161576584) (lf 35738289143856) (lf 3178801) (lf 7969822190145161576584)) (node (lf 24741763391493) (lf 6107619411) (lf 109963377180726) (lf 24741763391493)) (node (lf 8560118005452542083208) (lf 6376087639) (lf 8560118005452542083208) (lf 8560118005452542083208))) (node (node (lf 2951695242168969035784) (lf 34088551858214) (lf 16040911023) (lf 2951695242168969035784)) (node (lf 10805829783) (lf 55531042021381) (lf 3293515) (lf 10805829783)) (node (lf 99517413531813) (lf 423386749323493398) (lf 125358687682646) (lf 99517413531813)) (node (lf 59927477723173) (lf 6913040483) (lf 59927477723173) (lf 59927477723173)))) (node (node (node (lf 2483101701) (lf 8781505959783715651750) (lf 495453140528185382) (lf 2483101701)) (node (lf 1745029) (lf 864792845495894168) (lf 3252619) (lf 1745029)) (node (lf 123708011454623) (lf 44535120437257) (lf 3252619) (lf 123708011454623)) (node (lf 10847144912193109418018) (lf 6510288921) (lf 10847144912193109418018) (lf 10847144912193109418018))) (node (node (lf 92919001325701) (lf 12953460911) (lf 128108608659625) (lf 92919001325701)) (node (lf 100615985504407) (lf 12953575607) (lf 3227927) (lf 100615985504407)) (node (lf 11208532131) (lf 1062970472298741900) (lf 116559507521576) (lf 11208532131)) (node (lf 468396903785332744) (lf 191321466445914) (lf 468396903785332744) (lf 468396903785332744))) (node (node (lf 385055) (lf 1482805) (lf 200118431989860) (lf 385055)) (node (lf 10805797005) (lf 35738154827808) (lf 3277117) (lf 10805797005)) (node (lf 55528088969221) (lf 1744981) (lf 123158187999296) (lf 55528088969221)) (node (lf 11745468587) (lf 15034212566) (lf 11745468587) (lf 11745468587))) (node (node (lf 1204243) (lf 855785096552431766) (lf 1153052362061512880) (lf 1204243)) (node (lf 8191210140627843104918) (lf 125908377215173) (lf 3342673) (lf 8191210140627843104918)) (node (lf 125906229469349) (lf 1777753) (lf 1835104) (lf 125906229469349)) (node (lf 97318390292621) (lf 1876069) (lf 97318390292621) (lf 97318390292621)))) (node (node (node (lf 1122437) (lf 35737416622121) (lf 1908841) (lf 1122437)) (node (lf 1237015) (lf 173727132655668) (lf 3178761) (lf 1237015)) (node (lf 12953329809) (lf 8560262142083443769540) (lf 94568200896536) (lf 12953329809)) (node (lf 127005338443943) (lf 123709622509769) (lf 127005338443943) (lf 127005338443943))) (node (node (lf 110512261177481) (lf 106114751766673) (lf 15638241481) (lf 110512261177481)) (node (lf 48380659310614) (lf 106115691372703) (lf 3244321) (lf 48380659310614)) (node (lf 1351717) (lf 184724396580880) (lf 105564659515436) (lf 1351717)) (node (lf 92919941079177) (lf 1810645) (lf 92919941079177) (lf 92919941079177))) (node (node (lf 1187857) (lf 3557179428) (lf 15906676909) (lf 1187857)) (node (lf 2214846487) (lf 1153027620231119024) (lf 3227973) (lf 2214846487)) (node (lf 55528894275589) (lf 48384216547396) (lf 123158724870216) (lf 55528894275589)) (node (lf 1417261) (lf 436900847076180048) (lf 1417261) (lf 1417261))) (node (node (lf 1253523) (lf 855785096552431766) (lf 679987) (lf 1253523)) (node (lf 53330676293663) (lf 1630279) (lf 3195229) (lf 53330676293663)) (node (lf 125906229436549) (lf 53332287348809) (lf 125906229436549) (lf 125906229436549)) (node (lf 1062944631225090188) (lf 468429893160960036) (lf 1062944631225090188) (lf 1062944631225090188))))) (node (node (node (node (lf 286739) (lf 7449485359) (lf 1062977070777794724) (lf 286739)) (node (lf 14295670931) (lf 106115288719513) (lf 770110) (lf 14295670931)) (node (lf 10625612834976808763408) (lf 127008023060679) (lf 3318163) (lf 10625612834976808763408)) (node (lf 30239724216359) (lf 6510288981) (lf 30239724216359) (lf 30239724216359))) (node (node (lf 22541666164741) (lf 11215841098488869093392) (lf 7047274537) (lf 22541666164741)) (node (lf 47832447000599) (lf 35738356211743) (lf 3162383) (lf 47832447000599)) (node (lf 123708011454609) (lf 1712325) (lf 117657945423896) (lf 123708011454609)) (node (lf 1035923583082487970) (lf 1008925627905638600) (lf 1035923583082487970) (lf 1035923583082487970))) (node (node (lf 147335631970308) (lf 11879653521) (lf 7449976939) (lf 147335631970308)) (node (lf 88520954929289) (lf 35738356260897) (lf 3309863) (lf 88520954929289)) (node (lf 55528357404707) (lf 5839167571) (lf 116560312827956) (lf 55528357404707)) (node (lf 6789194545579406164104) (lf 6510338135) (lf 6789194545579406164104) (lf 6789194545579406164104))) (node (node (lf 3288604689) (lf 34638307680279) (lf 7449960495) (lf 3288604689)) (node (lf 6375596055) (lf 1613893) (lf 3195211) (lf 6375596055)) (node (lf 99517413499043) (lf 423386749323591750) (lf 126458065109076) (lf 99517413499043)) (node (lf 59926672416805) (lf 9445746397716005126304) (lf 59926672416805) (lf 59926672416805)))) (node (node (node (lf 10872832132) (lf 12819243183) (lf 495453140528414790) (lf 10872832132)) (node (lf 12147957893) (lf 101716973658265) (lf 3187075) (lf 12147957893)) (node (lf 12953329823) (lf 1646665) (lf 3211631) (lf 12953329823)) (node (lf 56628540203047) (lf 5973385241) (lf 56628540203047) (lf 56628540203047))) (node (node (lf 40134926082057) (lf 11879702701) (lf 57731139051561) (lf 40134926082057)) (node (lf 10256777031044749778962) (lf 4228309039) (lf 3293455) (lf 10256777031044749778962)) (node (lf 2886000675) (lf 1613965) (lf 100066832859176) (lf 2886000675)) (node (lf 26940786647049) (lf 6376087635) (lf 26940786647049) (lf 26940786647049))) (node (node (lf 11610988677) (lf 3557187603) (lf 495455339820105770) (lf 11610988677)) (node (lf 155037179559963) (lf 35738289143840) (lf 3309873) (lf 155037179559963)) (node (lf 55528357437477) (lf 5839151123) (lf 116560447045686) (lf 55528357437477)) (node (lf 8560118009301034123400) (lf 52232909938719) (lf 8560118009301034123400) (lf 8560118009301034123400))) (node (node (lf 14026940553) (lf 34088551858198) (lf 1153052362330144944) (lf 14026940553)) (node (lf 12819112095) (lf 1459212463588810756) (lf 3342667) (lf 12819112095)) (node (lf 95119098552453) (lf 122060287959238) (lf 1753174) (lf 95119098552453)) (node (lf 2213825486369090469900) (lf 7181475939) (lf 2213825486369090469900) (lf 2213825486369090469900)))) (node (node (node (lf 4630585349) (lf 1450033) (lf 130857454854310) (lf 4630585349)) (node (lf 1745077) (lf 1564843) (lf 3285391) (lf 1745077)) (node (lf 10805780625) (lf 3837319124235667931144) (lf 3187075) (lf 10805780625)) (node (lf 100616656707747) (lf 5973286937) (lf 100616656707747) (lf 100616656707747))) (node (node (lf 110512261111941) (lf 106114751766697) (lf 15638257865) (lf 110512261111941)) (node (lf 118209782161559) (lf 12953575599) (lf 3277079) (lf 118209782161559)) (node (lf 11476967587) (lf 1712209) (lf 126455112319016) (lf 11476967587)) (node (lf 468400752277372936) (lf 191321265094740) (lf 468400752277372936) (lf 468400752277372936))) (node (node (lf 148437157003280) (lf 33538661834789) (lf 1639370194860933164) (lf 148437157003280)) (node (lf 1319053) (lf 141300197744825) (lf 3277119) (lf 1319053)) (node (lf 29140078338053) (lf 51132995625029) (lf 1572928) (lf 29140078338053)) (node (lf 11611234467) (lf 14967029918) (lf 11611234467) (lf 11611234467))) (node (node (lf 3422740499) (lf 104465954168998) (lf 1153051262549885104) (lf 3422740499)) (node (lf 1318945) (lf 15369674949) (lf 3227987) (lf 1318945)) (node (lf 125905424130181) (lf 53332287348821) (lf 1867876) (lf 125905424130181)) (node (lf 792728653582860428) (lf 55531981545509) (lf 792728653582860428) (lf 792728653582860428)))) (node (node (node (lf 1351813) (lf 35737416605737) (lf 7047274597) (lf 1351813)) (node (lf 30238247673875) (lf 173727132655660) (lf 3211529) (lf 30238247673875)) (node (lf 15100813457) (lf 8560262138234951729288) (lf 98966247473176) (lf 15100813457)) (node (lf 127005875314855) (lf 119311441666201) (lf 127005875314855) (lf 127005875314855))) (node (node (lf 110512261243017) (lf 12953460909) (lf 15638241449) (lf 110512261243017)) (node (lf 48380189523976) (lf 12819292335) (lf 3227941) (lf 48380189523976)) (node (lf 24741763391523) (lf 1843409) (lf 123156845821996) (lf 24741763391523)) (node (lf 128104447402149) (lf 1826911) (lf 128104447402149) (lf 128104447402149))) (node (node (lf 1140957193) (lf 4026966052) (lf 1941677) (lf 1140957193)) (node (lf 4228128799) (lf 1153027620231119008) (lf 3211591) (lf 4228128799)) (node (lf 88255274378863047984037892) (lf 50583441154116) (lf 126457259802696) (lf 88255274378863047984037892)) (node (lf 26941055131685) (lf 436900847076180000) (lf 26941055131685) (lf 26941055131685))) (node (node (lf 12147957907) (lf 104465886920854) (lf 6577340466) (lf 12147957907)) (node (lf 35736342700049) (lf 56630687899719) (lf 3244381) (lf 35736342700049)) (node (lf 8412526040113556504708) (lf 6510288983) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1062946280693858444) (lf 486444291670442020) (lf 1062946280693858444) (lf 1062946280693858444))))) (node (node (node (node (lf 141839281831940) (lf 4228243495) (lf 1892455) (lf 141839281831940)) (node (lf 1253509) (lf 101717107875993) (lf 7382745150) (lf 1253509)) (node (lf 10625756950164884619280) (lf 14362935495) (lf 3178861) (lf 10625756950164884619280)) (node (lf 56628003282983) (lf 53332287332377) (lf 56628003282983) (lf 56628003282983))) (node (node (lf 22541666230281) (lf 11215908654132681342992) (lf 57731273269289) (lf 22541666230281)) (node (lf 47832446984211) (lf 4362592311) (lf 3211535) (lf 47832446984211)) (node (lf 1335331) (lf 1810641) (lf 123155503644696) (lf 1335331)) (node (lf 1035927981531652258) (lf 1008925627771322520) (lf 1035927981531652258) (lf 1035927981531652258))) (node (node (lf 9731940485) (lf 12953460881) (lf 7315742763) (lf 9731940485)) (node (lf 14564139161) (lf 35738356162593) (lf 3326247) (lf 14564139161)) (node (lf 55528894275619) (lf 6107603027) (lf 123157382692916) (lf 55528894275619)) (node (lf 8560118009301034123428) (lf 53332690001951) (lf 8560118009301034123428) (lf 8560118009301034123428))) (node (node (lf 5436088337) (lf 30239992635415) (lf 7449927727) (lf 5436088337)) (node (lf 6375858207) (lf 55531042054213) (lf 3244363) (lf 6375858207)) (node (lf 125905692565667) (lf 423386749323591702) (lf 1736788) (lf 125905692565667)) (node (lf 59927477755949) (lf 9445746397715736690848) (lf 59927477755949) (lf 59927477755949)))) (node (node (node (lf 1089541) (lf 11745452199) (lf 495453140528414758) (lf 1089541)) (node (lf 14295441541) (lf 106115288604825) (lf 3195139) (lf 14295441541)) (node (lf 15100813471) (lf 44535120453701) (lf 3285391) (lf 15100813471)) (node (lf 10846928735012546469922) (lf 6510288969) (lf 10846928735012546469922) (lf 10846928735012546469922))) (node (node (lf 9740061028098951421956) (lf 106114751783081) (lf 7047028777) (lf 9740061028098951421956)) (node (lf 10256777044239291965458) (lf 4228309023) (lf 3326223) (lf 10256777044239291965458)) (node (lf 3422871587) (lf 1941725) (lf 105564391079976) (lf 3422871587)) (node (lf 216195324652584968) (lf 1810525) (lf 216195324652584968) (lf 216195324652584968))) (node (node (lf 1417357) (lf 3691405347) (lf 1941613) (lf 1417357)) (node (lf 1302683) (lf 292768064666468384) (lf 3195197) (lf 1302683)) (node (lf 29139809902597) (lf 6107586579) (lf 123157516910646) (lf 29139809902597)) (node (lf 8560118009301034107016) (lf 6376054815) (lf 8560118009301034107016) (lf 8560118009301034107016))) (node (node (lf 11879587985) (lf 30239925518358) (lf 1071986469257216176) (lf 11879587985)) (node (lf 14966595743) (lf 1459221259681832964) (lf 3178833) (lf 14966595743)) (node (lf 125905692598437) (lf 122060287959190) (lf 125359358771296) (lf 125905692598437)) (node (lf 3984766962290204688396) (lf 6778806307) (lf 3984766962290204688396) (lf 3984766962290204688396)))) (node (node (node (lf 4630618117) (lf 26941189365801) (lf 127558852591782) (lf 4630618117)) (node (lf 14295670917) (lf 12752076954) (lf 3326211) (lf 14295670917)) (node (lf 12953329817) (lf 3837319128084159971336) (lf 3219847) (lf 12953329817)) (node (lf 127004935774371) (lf 123709622509781) (lf 127004935774371) (lf 127004935774371))) (node (node (lf 92919001391241) (lf 97318390276241) (lf 15638257833) (lf 92919001391241)) (node (lf 118209782210711) (lf 12953575583) (lf 3277083) (lf 118209782210711)) (node (lf 11476983971) (lf 53331750363153) (lf 1376296) (lf 11476983971)) (node (lf 468400752277356552) (lf 15101305045) (lf 468400752277356552) (lf 468400752277356552))) (node (node (lf 1302673) (lf 32988906012708) (lf 200118431989804) (lf 1302673)) (node (lf 120957017735308) (lf 141300197744817) (lf 3350935) (lf 120957017735308)) (node (lf 55528894341157) (lf 414379549934633028) (lf 116561655005256) (lf 55528894341157)) (node (lf 11745452195) (lf 1843297) (lf 11745452195) (lf 11745452195))) (node (node (lf 5570224147) (lf 104465954168982) (lf 811091) (lf 5570224147)) (node (lf 35736342749209) (lf 125908377182341) (lf 3293523) (lf 35736342749209)) (node (lf 125906229502117) (lf 5973401685) (lf 1884262) (lf 125906229502117)) (node (lf 1062946280693907620) (lf 486445941139456068) (lf 1062946280693907620) (lf 1062946280693907620)))) (node (node (node (lf 1613957) (lf 26941055115281) (lf 57731273498697) (lf 1613957)) (node (lf 47830433718291) (lf 173726931255340) (lf 3227913) (lf 47830433718291)) (node (lf 15101075617) (lf 8560262142083443769480) (lf 100065759117336) (lf 15101075617)) (node (lf 100617059360931) (lf 123709622493385) (lf 100617059360931) (lf 100617059360931))) (node (node (lf 756688309946753156) (lf 11879686289) (lf 128108474212521) (lf 756688309946753156)) (node (lf 396334361072549896) (lf 12819292319) (lf 3211559) (lf 396334361072549896)) (node (lf 29139809902627) (lf 15101206729) (lf 1409068) (lf 29139809902627)) (node (lf 101716705222823) (lf 53332690034775) (lf 101716705222823) (lf 101716705222823))) (node (node (lf 2214731785) (lf 12349513892) (lf 15906676909) (lf 2214731785)) (node (lf 6375612447) (lf 1153027620231053472) (lf 3227975) (lf 6375612447)) (node (lf 95119098552483) (lf 120960776315076) (lf 1638472) (lf 95119098552483)) (node (lf 33538393350187) (lf 436900846807679008) (lf 33538393350187) (lf 33538393350187))) (node (node (lf 14295441555) (lf 106115288719541) (lf 7449862207) (lf 14295441555)) (node (lf 53328528744465) (lf 179226167279687) (lf 3277149) (lf 53328528744465)) (node (lf 1368103) (lf 5973401673) (lf 1368103) (lf 1368103)) (node (lf 1433647) (lf 129757943210180) (lf 1433647) (lf 1433647))))) (node (node (node (node (lf 1335429) (lf 7449468967) (lf 61029808365639) (lf 1335429)) (node (lf 1482905) (lf 106115288703145) (lf 17248821441) (lf 1482905)) (node (lf 10625756967207516225552) (lf 15436677319) (lf 3195245) (lf 10625756967207516225552)) (node (lf 56628540153895) (lf 5973385289) (lf 56628540153895) (lf 56628540153895))) (node (node (lf 40133852274697) (lf 97318524526761) (lf 7047258185) (lf 40133852274697)) (node (lf 47832447049751) (lf 4362592303) (lf 3244303) (lf 47832447049751)) (node (lf 2617548835) (lf 1810629) (lf 1245208) (lf 2617548835)) (node (lf 1384489) (lf 6376104027) (lf 1384489) (lf 1384489))) (node (node (lf 11611021453) (lf 3691421747) (lf 7449960547) (lf 11611021453)) (node (lf 119309428007049) (lf 35738221944865) (lf 3195179) (lf 119309428007049)) (node (lf 29140078370853) (lf 5704933395) (lf 1474612) (lf 29140078370853)) (node (lf 8560081976655523119240) (lf 6510338079) (lf 8560081976655523119240) (lf 8560081976655523119240))) (node (node (lf 5436219409) (lf 34638307581975) (lf 1648378493627318318) (lf 5436219409)) (node (lf 3468267126628559306774) (lf 55530236715013) (lf 3260747) (lf 3468267126628559306774)) (node (lf 125906229436579) (lf 396364601467912214) (lf 123159664394326) (lf 125906229436579)) (node (lf 33538124849165) (lf 9445746396616225063072) (lf 33538124849165) (lf 33538124849165)))) (node (node (node (lf 872488965) (lf 16040583343) (lf 468430992672604198) (lf 872488965)) (node (lf 1482885) (lf 833265998702641304) (lf 3227907) (lf 1482885)) (node (lf 106113677910169) (lf 40136939708425) (lf 3309935) (lf 106113677910169)) (node (lf 10847144907794660253730) (lf 53332287234073) (lf 10847144907794660253730) (lf 10847144907794660253730))) (node (node (lf 9740205152083120300036) (lf 11879702697) (lf 15638257893) (lf 9740205152083120300036)) (node (lf 100615582834835) (lf 11732417495893667069982) (lf 3211543) (lf 100615582834835)) (node (lf 3422904355) (lf 1941645) (lf 109962437656616) (lf 3422904355)) (node (lf 468400752277372964) (lf 53332555817045) (lf 468400752277372964) (lf 468400752277372964))) (node (node (lf 253969) (lf 3691405331) (lf 59930565189677) (lf 253969)) (node (lf 1269907) (lf 35738289045536) (lf 3244349) (lf 1269907)) (node (lf 55528894308389) (lf 12470404365078758055954) (lf 1490998) (lf 55528894308389)) (node (lf 1342130966160039970) (lf 12913153249393756520478) (lf 1342130966160039970) (lf 1342130966160039970))) (node (node (lf 7674638256168252833928) (lf 34088551759894) (lf 1153052362329948336) (lf 7674638256168252833928)) (node (lf 12819095703) (lf 15369576645) (lf 3211601) (lf 12819095703)) (node (lf 99517145063557) (lf 118761685827734) (lf 126458870415456) (lf 99517145063557)) (node (lf 3984766962290204639244) (lf 6913024035) (lf 3984766962290204639244) (lf 3984766962290204639244)))) (node (node (node (lf 4630814725) (lf 35737416622125) (lf 130857387475110) (lf 4630814725)) (node (lf 954862087250788484) (lf 35738221977645) (lf 3350935) (lf 954862087250788484)) (node (lf 15100813465) (lf 3837319128084159954952) (lf 92369177608216) (lf 15100813465)) (node (lf 100617059377319) (lf 119311441764553) (lf 100617059377319) (lf 100617059377319))) (node (node (lf 110511187435657) (lf 11879686313) (lf 128108608430249) (lf 110511187435657)) (node (lf 1253401) (lf 106115691372719) (lf 3178785) (lf 1253401)) (node (lf 93469629776035) (lf 184723389874192) (lf 100067101294636) (lf 93469629776035)) (node (lf 97318121824421) (lf 1843421) (lf 97318121824421) (lf 97318121824421))) (node (node (lf 11678236816) (lf 4026966066) (lf 1941733) (lf 11678236816)) (node (lf 1302559) (lf 869299194036617376) (lf 3178821) (lf 1302559)) (node (lf 55528357404677) (lf 50583441154130) (lf 117661166649416) (lf 55528357404677)) (node (lf 95669055742114) (lf 53332690051105) (lf 95669055742114) (lf 95669055742114))) (node (node (lf 369322658980085779) (lf 101167352037526) (lf 811059) (lf 369322658980085779)) (node (lf 53328528793625) (lf 1026937276696404100) (lf 3178845) (lf 53328528793625)) (node (lf 125905692565637) (lf 48934106603545) (lf 125905692565637) (lf 125905692565637)) (node (lf 1062946280693907596) (lf 486445941139456036) (lf 1062946280693907596) (lf 1062946280693907596)))) (node (node (node (lf 13221798021) (lf 35737416605713) (lf 57731273498665) (lf 13221798021)) (node (lf 30238650343447) (lf 1564735) (lf 3178765) (lf 30238650343447)) (node (lf 106113677861009) (lf 876635) (lf 109961363914776) (lf 106113677861009)) (node (lf 127005875298467) (lf 119311307448473) (lf 127005875298467) (lf 127005875298467))) (node (node (lf 900803498022609028) (lf 106114751733905) (lf 15638012073) (lf 900803498022609028)) (node (lf 48380659310600) (lf 1581121) (lf 3227943) (lf 48380659310600)) (node (lf 55528088969251) (lf 14027399313) (lf 100067638165556) (lf 55528088969251)) (node (lf 128105521160359) (lf 6510338139) (lf 128105521160359) (lf 128105521160359))) (node (node (lf 3288473609) (lf 1499191) (lf 1957999) (lf 3288473609)) (node (lf 6375596059) (lf 9445602264933327044768) (lf 3342663) (lf 6375596059)) (node (lf 99517145063587) (lf 52232641470487) (lf 117661971955796) (lf 99517145063587)) (node (lf 33538124898341) (lf 436899747296051232) (lf 33538124898341) (lf 33538124898341))) (node (node (lf 1482899) (lf 101717107974313) (lf 901214) (lf 1482899)) (node (lf 53330676293657) (lf 179227241021511) (lf 3211615) (lf 53330676293657)) (node (lf 30239321546787) (lf 5973401625) (lf 30239321546787) (lf 30239321546787)) (node (lf 3288719399) (lf 129757943210148) (lf 3288719399) (lf 3288719399))))))
set_option maxRecDepth 65536 in
private def p2480437 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15de2af837b0ac1 0x15e61b2847904d5 0x15ee05383c50546 0x10342bec47704d1) (w 0x66c0e5457f830e 0x43402b4581886a 0x2242aa410d8236 0x128c28984c88237)) (q (w 0xb82111c0530446 0x125c24a44c9851a 0x14442724495800a 0x160e0028321091e) (w 0x123a2c2c24704ad 0x1292247c0050922 0x14029848d0a2a 0x161e0a583f68923))) (q (q (w 0x3fc165458987d2 0x16360a782548b17 0x163e12180350395 0x5d622c817507fd) (w 0xb722c8c18704d1 0x4d40d245938476 0x14c24b84ac834b 0x9b2256c4df092f)) (q (w 0x12622cac40d08ee 0x14c01784a30a26 0x165e211855a8933 0x10322ccc37f0aad) (w 0xeec23f459b830e 0x167e15282c88b3b 0xc84252851509c5 0x143426045a180a6)))) (q (q (q (w 0x168e19e831c8983 0x14e2263c515098d 0xd6229cc2370482 0x169e1ba85a58686) (w 0xc8e18e83230635 0x5ea2d4c15f04b9 0x5ee0e681cb0262 0x9c22d5c22d00ad)) (q (w 0x3ac02b45ad856e 0x64c13840eb8416 0x16b60cb85ac8417 0x96215ac2b500ad) (w 0x106c1fc45af848e 0xc0c1b745b187d2 0x7260b081c886df 0x7d22d9c2970a79))) (q (q (w 0xac413a45b583a6 0x72c09881cc8b6f 0x7bc22281ce8b73 0xaec138444583d6) (w 0xf0c24145bb832e 0xace15982b48b7b 0xc8215ac24105ad 0x24c29045bf89c6)) (q (w 0x100e22c84028b83 0x11e41ac45c382da 0x171e1c485c584ae 0xb3a2e4c34306c9) (w 0xc122e5c05f00ba 0x1232182c309086e 0xfa41fb45cd8a2a 0x122c27083208b9f))))) (q (q (q (q (w 0x91411880568917 0x8be11780568ba3 0x134e254850d09a5 0x174e0c384250361) (w 0x2ea2eac0b304ed 0x7ea2ebc02b0726 0x124c27345d9809a 0x5240da44938642)) (q (w 0x176e0c9827289cf 0xffa2eec0c30385 0xa1413a44318862 0xac05f45df8166) (w 0x9ca1c4c3890bc3 0xb941ad45e3853e 0xfe423a835886b7 0xe1407f80b88bcb))) (q (q (w 0x139627283208bcf 0x9722f4c42f07fd 0x17b60b885eb850e 0x17be177843907f9) (w 0x9ca2f8c34306ad 0x86c16845f38336 0x129625280528beb 0x8e611c822900ad)) (q (w 0x9aa2fbc2fb081d 0x11e41ab45f98146 0x16ba2fec2590bf7 0x26c24845ff829e) (w 0xcd418a4601813e 0x1816123826c8c07 0xc82303c17d04f5 0xa042d644eb89d6)))) (q (q (q (w 0x1276288849c8b5b 0x1362304c03b0395 0x122400244d98a22 0xef41b144898a26) (w 0xe40e5460b8692 0x4e42d7460d8486 0x5740e981f28c1f 0x17ee2fd82568c23)) (q (w 0x1ba309c34306cd 0x8fc2d54615806a 0x185e12382548b57 0x14ca2cbc5970a5d) (w 0x14ce2cb842d0842 0x165e15c82b700ad 0xc9619383250631 0x9ca193c32d08e5))) (q (q (w 0xac416d432d832e 0xd5230dc2830c33 0x9a230ec34306ea 0xdd42b3461f848e) (w 0x91c2c846218706 0xe0c1c585248b23 0x12a628684a88a4b 0x12da269c4d300a5)) (q (w 0x40c25bc4a30a26 0xc341b1410380a6 0x12dc029450d87b2 0xf341e485a0896f) (w 0x188e14782e08793 0x142a312c0b504e9 0xc8423384e30a2a 0x8f4115805689c7)))))) (q (q (q (q (q (w 0x8f623b82588457 0x1414229450b87ee 0x114e19084e10a26 0x6c2036c06d01d5) (w 0x123400240eb830e 0x1386051826c891b 0x12ba157c4d3055d 0x14a002c0050b9a)) (q (w 0x28c1b244a98952 0xfa420644d38686 0x15de31085768a0b 0x173a0d2c20d0349) (w 0x10fc30645cd8836 0x18361c580be8b9f 0x1622269c37709a5 0xde42864589883e))) (q (q (w 0x129e253805286f3 0x14a251c4a300a5 0x13a419040538956 0x12ae279834e8643) (w 0x128a1a7c4f5069d 0x145425044a38a26 0x133628a84cc8943 0x141a274c51509f1)) (q (w 0x145424644f38a2a 0x13d628a85be891b 0x12c226ec51109b9 0x144425d44b18a22) (w 0x12fe28884be8977 0x14a255c5110955 0x140c19040538a06 0xd3e281834e8643)))) (q (q (q (w 0x9aa262c4d50989 0xaf414a44d5848e 0x92c24744f9819a 0xcfc03745038492) (w 0xe3428f4037806e 0xe4c29145078722 0x166428f450d86fa 0x2c413a450d8a1a)) (q (w 0xac414182d70472 0x5740c981368a23 0x52c0da451383a6 0x100419483fe8a2b) (w 0x147e25683008653 0x148e0bf813b0361 0x16660c1817f0c01 0x119e029850f08cd))) (q (q (w 0x1da287c34706ad 0x6c203bc3470136 0x3f405f45bf8046 0xf1c2d04621804a) (w 0xb942f24627877e 0x103a315c42b0c53 0x61c20f862d87d2 0x129c26e82fe8c5f)) (q (w 0x18ce1d784ea8c63 0xfda31ac0990175 0x129a31bc3e9083e 0x2b231cc2a70552) (w 0x26413d463b878e 0xae411c463d82fa 0x9ea31fc2e105b6 0xd5a169c27705a6))))) (q (q (q (q (w 0x642320c345075e 0x1c04b4643897e 0x25e25b8106800f 0x41e06d80dd0905) (w 0x12341a382ed06b1 0x191625184a509ae 0xd0c1a380050159 0x191e1e180ac800b)) (q (w 0x19261a283a706ad 0x192e07a80e30171 0x6ba27fc4ff079d 0xec41ab464d8426) (w 0x13dc28083cf0686 0xf3e32484a30952 0x140624984fd0761 0xf6a327c023017d))) (q (q (w 0xfbc20743c18782 0x194e1d783da8ca3 0x120232ac02b0361 0x23c00546578406) (w 0x440d9465980fe 0x14041ab465b835e 0x3ec05f43578c92 0x123c31c4501804a)) (q (w 0x6bc14f86068cbb 0x92c0a6865c8c0f 0x9f412e465d8492 0x198609f83f68cbf) (w 0x1292331c14f0a15 0xb42332c2ad0556 0x8740da466781fe 0xcc602683308cd3)))) (q (q (q (w 0x6d2335c2070365 0x129a336c02302a2 0x1664135466f81f6 0x5fc0d7459984d2) (w 0x8c27346718276 0x1862273c671091e 0xfb4330461984fa 0x59c03f800a8cc3)) (q (w 0x9f412e817982f2 0x19ce1c985548ce3 0x19d611080fb05a1 0x142233bc063017d) (w 0x132c11243218642 0x132e05680bc844b 0x142617481510bc9 0x19e610c82a70591))) (q (q (w 0x19ee27283ed091d 0x19f62eb80d90711 0x19fe1038203035d 0xf6a340c34708f5) (w 0x161a341c0d901c6 0xd1c1ac468587d6 0x1a26223847a8d0f 0x16922f8c3770be1)) (q (w 0xf0c23f437786ee 0x1a2e15284828b4b 0x1232346c0a304dd 0x129a126c24d049e) (w 0x160a347c4e50796 0x1a12348c3490696 0x12b417e4685889e 0x12b6206840b030a))))))) (q (q (q (q (q (q (w 0x53c11e814f07f1 0x8be121822e847b 0xbf2121c15904b1 0xb2a349c48d09b6) (w 0x1a5e151869581f2 0x102a34cc0ff059d 0x6ac05f469b85f6 0x18de0a786368d3b)) (q (w 0xd8a34fc4750815 0x127c02146a18686 0x51c0da449f8946 0x1a960be84108d47) (w 0x1a9e15382a90b41 0x1aa6253850304ad 0xef61e283bd0b41 0x884355c10105a1))) (q (q (w 0xa8408085a08d5b 0xa8616482d10d2e 0x1242357c2a50c3d 0x9520c1c18302fe) (w 0xb942e34491824e 0x1ac617d83628b8f 0x1ace030805d07b9 0x176235ac10b00ad)) (q (w 0xa1c0e246b7846e 0x46435a46b98482 0x1aee0a2848e8d6b 0x1af612a847707f1) (w 0x9ca2c6c4770b19 0x103235fc19b050a 0x129a360c20303fe 0xa142c046c3897e)))) (q (q (q (w 0xa1405880c88d8b 0x122426b82ea8d8f 0xb941c385e485d7 0x9e605882788d93) (w 0x8fc116859700ae 0x19ea366c28d0d97 0x11d41fa467b87d6 0x92c12c46cf86b2)) (q (w 0x59c12e46d1829e 0xac1c780be8da7 0x1b560cf8276871f 0x73236bc0ff071d) (w 0xf1c24146d98072 0x1b76041800a8db7 0xce01981730399 0x5ce15384650901))) (q (q (w 0x3be13b80ef04e5 0x17da36fc2e70b05 0xf7a2fbc41d07d2 0x18b2370c3350202) (w 0xaec139462d883a 0x189402b46e3832e 0xac413946258b2e 0x1b9e17283588dcb)) (q (w 0xfda34fc69f06cd 0xfe220ec3e9083a 0x68a374c2e702b2 0xdd42e44135826a) (w 0x17be22b85ee8347 0x1da019c43d0065 0x116c35b4077849e 0x91c0c3826c8d6f))))) (q (q (q (q (w 0x10ae21585148dd7 0x2f225bc4b70209 0x12cc05645158056 0x9405e46ed8952) (w 0x82423f46ef81fa 0x12c0fd46f18906 0x1bce0aa825a8097 0x109c17283870d9d)) (q (w 0x1bd602f80be8d9f 0x7da301c0290c05 0x3fc29346f788b6 0x11740fc46f9859e) (w 0x4e41fb416582ca 0x7ce0fb81f3089a 0x151c2b985ff0a9d 0x190e32186388df7))) (q (q (w 0x14d411584f90df5 0x7e40fb816302ba 0x116c0e9804d02ca 0x41625c810482cb) (w 0x3be07786e300ad 0x7e6127809b04d9 0x129200cc0190079 0x13d410b84b9843e)) (q (w 0x1bee015842a89f3 0x1bf614180b30b6d 0x12a1b0c361081d 0x61c137404b82d6) (w 0x1c0608084968dff 0x1aaa381c14f04b5 0x96a355c639043e 0x2641b44705828e)))) (q (q (q (w 0x64636181908e0f 0x137a361c3c30b91 0x2641384709892a 0xee42b2470b82fa) (w 0x1c3600e835c8773 0x2f2387c5b30aa5 0xa7c138471181fe 0x38405e471382fa)) (q (w 0x1c5e04c85e68e2b 0xc1620b83050825 0x2a209c38b0ce5 0x64c0e4441780f2) (w 0x19ce11785808393 0xc5a38cc2ef0801 0x43c02b43178666 0x66c3664333823e))) (q (q (w 0x1c6e04485648d9b 0x2a046c08d0015 0x1c7603c8085810a 0x1c7e37884e308fd) (w 0x18aa390c0f907b5 0x5f4326462b829e 0x16ce2d985468c9b 0x31406086d50e39)) (q (w 0x1b5614b8704818b 0x2a2391c1650e39 0xf0c35047258496 0x2a403982568e4f) (w 0x1a5615486948153 0xb22394c7230b65 0x10dc0e582130bc6 0x10de142819b0076)))))) (q (q (q (q (q (w 0x178e2b586c30ac9 0x2a361c3c30345 0x1cae03d808b8116 0xb22107c20f0609) (w 0x7ea182c2970436 0x404254422b8456 0x1a5424282cb08ca 0x2a425984b10d56)) (q (w 0x12da34ac2970d2a 0x19e415481b500ba 0x86c18281470bea 0x51c303405d852e) (w 0x2cc29e821b060a 0x3141cd85330e46 0x19e6391853c8c0f 0x15ac2f183c30d2a))) (q (q (w 0xd4412f80b70aea 0x181c062871b06e2 0x154c2b885470a6a 0x4d61068134818b) (w 0x312106c4590455 0x118431340c5810e 0x15a115c48102e6 0x64c38e45cf8b9e)) (q (w 0x1a5614282770c0f 0xaf42e746ab8166 0x1c742dd81930416 0x1c4c20745bb850a) (w 0x173e1b184750906 0x5be0af816f0015 0x1c4e24684bd0319 0xa7c23e86a504e1)))) (q (q (q (w 0x15b41f486c08d4b 0x84c0318033096e 0xca396c2cb0592 0x92c3894033845e) (w 0xfa423d840d0492 0xa9c23e80330ada 0xce0d3800d0e5a 0xb240318217096d)) (q (w 0xa7c2ed472d8596 0x2c289853b0e5a 0xa1412f80b70066 0x30434a40338aa2) (w 0x8d402b40c1818a 0x3160ae81c3044e 0x1c12113c3bf0ca5 0x1c740b2853d0b66))) (q (q (w 0x194e03383dc846b 0x151a397c0890a61 0x59429d4731810e 0x21c2a247338e3a) (w 0x16362c683f88e6b 0x14d404382350a8d 0x1acc0d942358aa6 0x1ce615d80568e6f)) (q (w 0x1ada2e7c7070b9d 0xbec2e7470782da 0x724042473b8842 0xa1401d8079087a) (w 0xbec1e185ce810b 0xa142ea41c98842 0x2c4339473d8336 0x1cfe35582348ce7))))) (q (q (q (q (w 0x22434a80990bc5 0x15da2f1c73f046a 0x1cfc2f185778112 0x156404c85ba8bc7) (w 0x16ee142873b0b92 0x44c08487390415 0x42614280c90e3a 0x154414b87070a75)) (q (w 0x12c408241138a8a 0x44c16580a900ca 0xc4c18a82e50ada 0x26435281090042) (w 0x156421082fb06ce 0xd0c142825f016e 0x15142b085bb079a 0x30411a85e30aa2))) (q (q (w 0x41614b87328153 0x42405880790065 0x15b2019c41b0076 0x2a40828033010a) (w 0x15841a185bb079a 0x159c2b785450aa2 0x30411a86ab0bc6 0x8d435585770112)) (q (w 0x15c10785da8067 0x9dc05780b10016 0x66c1428031006a 0xa1433981088063) (w 0x304019873d0062 0x1af2018c087046a 0x18c329403382aa 0x2a60a385ae810b)))) (q (q (q (w 0x1152060c0f90e01 0x44e2e681098642 0xb3a055c4af0155 0x83e080820b843e) (w 0x120411584610226 0x58c2da4113877e 0x8d60c3850482c7 0x120a190c3810c55)) (q (w 0xa5c16585fb07ae 0x97403f816e8a0b 0x5ac0ae800a82df 0x5ae0aa85ae82bb) (w 0x150c14585a90e55 0x138e27184848a77 0x63a2a2c3c70e41 0x141429e418f824e))) (q (q (w 0x153c3918731054a 0x159401885530706 0x15660aa86168a0b 0x12da282c0890a09) (w 0xb2c0ff806301b2 0x135435781050592 0x15342a882a5016e 0x1562018c0310a0a)) (q (w 0xc439a4105852e 0x136c17f40318a0a 0x1a5c27c82a0896f 0x13e621486628543) (w 0x14161c885250a41 0x1392292c3bf0905 0x1aca2a6c4810886 0x12bc017804f0c8e)))))))) (q (q (q (q (q (q (q (w 0xd64174848d0936 0x11e4124824b0dce 0xd641f9847a805f 0x13c36d8004809f) (w 0x9640a282430bce 0xaa4002804e87e7 0x90c12c814507e6 0x3fc2f3860d005e)) (q (w 0xf74393863a800b 0x135c1768311061e 0x4c2468489095e 0x11e4124824b06b2) (w 0x49c0ff86008027 0x6ac0178012809f 0x96c2f382d1054a 0x3fc306858b04ae))) (q (q (w 0x140c31c854c87e7 0xbc27c80250046 0x179c2d782590026 0x4e32080ff017e) (w 0x142b9845d0bb1 0x2fc37c82130356 0x1912017c13901fe 0x53c012802b027a)) (q (w 0xd0c23d445d8022 0x56c0018129015a 0xaa431c84b10976 0x157421e87188253) (w 0x142b98129004e 0xaa4153845d0a6a 0x4e42f38297005e 0x2fc009801104a6)))) (q (q (q (w 0x172c027400581fe 0x1415282690df2 0x2fc00982530022 0x15c428280ff0bce) (w 0x1601885270e1e 0x15c4293838507e5 0x162b28031000a 0x4624784fb0761)) (q (w 0x4e0be8021038d 0xc05682ed06ed 0x11ea001c3850c8a 0x2f2017c5030956) (w 0xba4281404f8d66 0x56e267829a8253 0x154a102c2050819 0x134414e4005800a))) (q (q (w 0x109c2f242538952 0x1214221810885db 0x89c2e6811303ca 0xf1c12941138596) (w 0xec610d842a84a7 0x2fa1f9c6570445 0xfee1fd82e90932 0xfea21ec62709c5)) (q (w 0x120c1fb83c7084e 0x179a1fdc43d07d6 0xa9431c84b1015a 0xf6c1e1850f0552) (w 0x12ba21ec38501fe 0xb44056829d099a 0x10f40308067017a 0xf7c28782a9054a))))) (q (q (q (q (w 0xe1407f83db0786 0x10f6039847a80c3 0xa007c00f093d 0x59432c44858046) (w 0xf3a24cc5290913 0x172c1e744ab8cfe 0x12ee13f816e895f 0x120a26bc4890a31)) (q (w 0x1a64110821904a6 0x1a62110c5350b16 0x149c11085350436 0x6b2110c031000a) (w 0x6b601286ef0c7a 0xb0414e84d10952 0xe3c19b4253853e 0x15cc21c81748583))) (q (q (w 0x1cc05641758a7a 0xfe41a985e708f6 0xf0c0ba842907d6 0xb0436b83dd0aba) (w 0x168424b84b109e2 0xebc12986ad0c72 0xaa415280610a9e 0x18607f8385054e)) (q (w 0x13c40568515066d 0xa9431c84970962 0x1262056c2a70552 0xf0c056406180c2) (w 0xe1428783df07b6 0x10b40da40ad81fe 0x121405f41758056 0x94e07f83850bce)))) (q (q (q (w 0x18cc12984290d09 0x125c26c84b1015a 0xa9415382a90c72 0xa7c2a78175035a) (w 0x14d410d8385054a 0x151c110852700c2 0xfca030c031000a 0x120c16783c70dea)) (q (w 0x3fc1c281a7015b 0x6542ba41ad89ae 0x71c241822b032b 0x23c05f800b0042) (w 0xe140b8843b00fe 0x44c1fd408f81fe 0x85c0f2808f0ae6 0x83c16782270426))) (q (q (w 0x149c1c280ff0596 0x14f2047c1a7035a 0x1c5c13a41138912 0xa94293854f04fe) (w 0x151c030808f053e 0x832030c031000a 0xd44030408f82ee 0x4e412e4061857e)) (q (w 0xafc018852682ef 0xc0a5829c835b 0x136425884cd05a2 0x2fc31c84a50356) (w 0xa941c785e70c42 0xe1432782a9054e 0x6b41a8800501fe 0x14d2001c061057e)))))) (q (q (q (q (q (w 0xc0d5c54f04fe 0xe0308177054a 0xe1407f869d0d31 0x5de0308003035a) (w 0x2b607f83850159 0x3fc2c581e1059d 0xc0d68177015a 0xd44002854700c2)) (q (w 0x59c1ff4003857e 0xe0018570800b 0x88a030c0fb0949 0x11f420840ad8406) (w 0x59e39d842105f6 0x108417d847d0d3d 0x10fc2d141778e76 0xf3439241ad8612))) (q (q (w 0x97c2e7847b0c26 0x13040c642038686 0x18b40b982490966 0xd0c12f847b0406) (w 0x15a0b9c3e905f6 0x80e21f822f0db2 0x8bc10181970389 0x197412d420d887e)) (q (w 0x140a110c67504ae 0xac0d94227802e 0x94e08680d48457 0x18213fc0f50cdd) (w 0x18f405e406181ea 0x149c02e8678853b 0x117412c405d87aa 0x18e4327860d0a06)))) (q (q (q (w 0xe2c11085010586 0x17615382a900ba 0x88632586490b41 0x59e0bb870b02cd) (w 0x15a0bbc24d04d5 0x92c12b40b5816a 0x8d620f82348583 0x1c9a007c05b001d)) (q (w 0x37c241405b86e6 0x15ac059852681bf 0xc2604385268167 0x102a19bc2a70c85) (w 0x17cc0d6437388fa 0xe84142803b0bbe 0x7e00f800a835b 0xcc2189c2e70625))) (q (q (w 0x2a198c33b08b6 0x1c3436e40818102 0x20c04a800a870b 0x25622b83fc8107) (w 0xe3e25184ed0671 0xfce0e8804d04a5 0xc6c18c806b0031 0x624300401985e2)) (q (w 0x1ae134826b0316 0x109c2ad86bf0a5d 0xca0c4c41b0852 0xce2ae854705ca) (w 0xcc21381890a91 0xa9414f85650a4e 0xcc400e82f685e3 0x7618482f10a32))))) (q (q (q (q (w 0x1c7a17bc14f0b19 0x15d218cc4f509fe 0x177c2f9856b02e6 0x17429a8387050a) (w 0xa7c0c4855d0a8e 0x1cea00ec309003a 0xdf41f482fb06e6 0x177c2f9855f0ac6)) (q (w 0x6243818531050a 0x7429085550a86 0x1ada00ec309053e 0xbdc295807902ba) (w 0x14fc29b842705ca 0x7428e85490a96 0x7618482a505e2 0x16cc03cc7230a4d))) (q (q (w 0x762b98309003a 0x57629a842900b9 0x153c14f8547035a 0x1c0c29842f1854a) (w 0xbc42a58543035a 0x7429382a5053e 0x149c18487290612 0xc290401d8ae6)) (q (w 0x15aa018c2bf0062 0xb9429a861d0bbe 0xc242ae854700ba 0x741d6829f0312) (w 0x151a00ec5270062 0x740d6830902ba 0x15cc2938031053e 0x762b282a50a9e)))) (q (q (q (w 0x19e20aec3090a8d 0xdd40b94189860a 0x17cc2b5855d0aea 0x14d414285df035a) (w 0x5ec21f803282e7 0x185402380450a7a 0xaf402b8341006a 0x45c12881730576)) (q (w 0x1572019c535050a 0x106c2138575086e 0x14d416482130066 0x57412881890e52) (w 0x15cc293801d0062 0x1614398401d8a9e 0x76404385b28067 0x7429380330cf2))) (q (q (w 0xb2c083872c803b 0x742b2403387aa 0x15d41ba8166803b 0x6b42f9856b0aba) (w 0xa7c2a782850bbe 0x1160188527054a 0xc602280330061 0x7401887070a79)) (q (w 0xc2438285468063 0x14f2018c0310a6a 0x16ca018c03100f2 0xe22019c5350e0e) (w 0x81c1e740458586 0x3ec240848300f3 0x1140d982cf01ea 0x17bc2ae842d0056))))))) (q (q (q (q (q (q (w 0xc1ea81130436 0x5c419440458716 0x11602285350876 0x11e41ac82e30661) (w 0x4e42fe8259075a 0xbbc20141178716 0x19ac1e741678872 0x3d416384810906)) (q (w 0x10b4015838900ba 0x140408b81670aba 0xe2c00183d50a8e 0x11401980450b66) (w 0xd4c22183568067 0x17f428584810906 0x10a40a7805d047a 0xc1ea85730a8e))) (q (q (w 0x42022c0330716 0x11e4124835905d2 0x1ada02ec5fd04b2 0x1c4324805d0272) (w 0x59411b804b0016 0xa7c1f9829480bb 0x33c1db805d0906 0x59411b804b0016)) (q (w 0x151c2b9845b07aa 0xe2c00185b30a6a 0x1224022c0450066 0x17632580ac8097) (w 0xa540ea83b704a5 0x6fc0de846c80e3 0x2b6149825d026e 0xb0c241834306ad)))) (q (q (q (w 0x26405a80b90ad6 0x4cc12e829104f6 0xafc05b829503aa 0x11432c800307aa) (w 0x6bc0be8685034e 0x52c1c584290436 0x12c29e80330ae6 0x120c33f8220816b)) (q (w 0x12405a829f0902 0x10a40a585010d0a 0x12c29e80330ae6 0x3ec03c40b58716) (w 0x3c404c80b904de 0xa9434584810776 0x15c12e80d70356 0xc1ea829503aa))) (q (q (w 0x11429a815f0716 0x9bc051831880f3 0x1204232820708c6 0x120422f80ac819f) (w 0xcec0248079053e 0x34c05a853502be 0x11419780030cb2 0x2fc0fe84ae8093)) (q (w 0xedc06a80f3021a 0x1c414f84830c96 0xc1ea80490cb2 0x10f2024c0450716) (w 0x123c05c83e9068e 0x18e4152838b066e 0x11ec1a285a080e3 0xb0c03883ed025a))))) (q (q (q (q (w 0x1a1428482a9054e 0x52c0da8025035e 0x1c610d838b0852 0x3d424184ab0901) (w 0x6d40128071059e 0xf54214821b0296 0xf3a038c38b0006 0x19241ea8059019e)) (q (w 0x3ec10540798716 0x1e402b81fd079e 0x153c152868b0c96 0x14f403885350976) (w 0xf5402480cd0ae6 0x114019838b0006 0xe403740338096 0x120402e84828073))) (q (q (w 0x1261e78482808b 0x12e01985f50a69 0x7b409d8449039d 0x4ac222405d83de) (w 0x10a40a581eb035e 0x17602e844308a2 0x5405d85a70dd9 0x174021800f0002)) (q (w 0xe2c1e7847f0716 0x18426384f30942 0xcc00183d50a6a 0x3ec15382a9054a) (w 0x3e089804b058a 0x153c0d585db0cb1 0xa9414f800f034e 0x56113825a801f)))) (q (q (q (w 0x9fc168805f0c19 0x171400b80150d52 0xcc2a3825b04ae 0xa9c00780158716) (w 0x85c024400f8552 0xc1ea84890a7a 0xb2c07a82c900c6 0xe019838b001e)) (q (w 0x5410c82170089 0xb2c03180f50006 0xe2c019800f0592 0x3e11780388007) (w 0x153a00ac3b70ae1 0x5342d740338b0a 0x10e0ac86ba8073 0x252022c1550839))) (q (q (w 0x9c034404985e6 0x12e0018564804f 0x1c5202ec0930ac9 0x1084207406181b6) (w 0xe04176407185f6 0x29c318407985ca 0x8aa04ac36506c6 0x14e40e640ad884a)) (q (w 0x63a05ac13902aa 0xa5c37940b98352 0xb6408f82b2817f 0x19c0da40cf85c2) (w 0x19e07e802507be 0x34e0f281e902e9 0x16aa06bc0990bad 0x3d617082db0572)))))) (q (q (q (q (q (w 0x33a07dc1ff0a3d 0x91415940cf851a 0xb74158828e821b 0xb6c08682e08227) (w 0x45e02184e4821b 0xb7200bc01704b5 0xc01841338482 0x13e07e804e8063)) (q (w 0x5d42e980fb0361 0xac07540fb8056 0x6bc02f81b081d7 0xb6c119828e80bf) (w 0x10bc2ba413785ba 0x59e2c08574829b 0x15d20b8c405060d 0x10140d24173882a))) (q (q (w 0x626219857482f7 0x15d20c7c4050881 0x66c2ba41a5886a 0x6a623485748337) (w 0x15d20d5c3030ae9 0x6642ba419f833e 0x6860d085748333 0x14ca0d6c36f0ae9)) (q (w 0x17a42ba41b5880a 0x4d62028134837b 0x15d20dfc6cd0ae9 0x1b142ba41cd8be6) (w 0x7562188574839f 0xf6a0f7c39706d5 0x19420fec3c7020e 0xa140e641ff85fa)))) (q (q (q (w 0xb5413c85aa8417 0xd42cb4219851a 0xadc19941cd839a 0x18d2110c61b05b2) (w 0x66c0b382770042 0x32619980c88043 0x17420d6c3970359 0x1822087c221021e)) (q (w 0x69435c4221851a 0x129a0afc15f032a 0x65627381b3004a 0x16b20b3c1cd02cd) (w 0x73619981970bba 0xf6a08bc11708a5 0xcd4013422788fa 0x8ae1be86b0804f))) (q (q (w 0x5ca110c2410441 0x90406741738356 0x8de1ce8570845f 0x15c208ec11d0ae1) (w 0xed42b8423d890e 0x9de19d857084a7 0x15c213fc33d0ae1 0xe842b842918682)) (q (w 0xa9e1cc85708527 0x15c215dc3950ae1 0x4442b841218242 0x48e09185708223) (w 0x15c2163c3e70ae1 0xf8c2b842d587c2 0xbbe1f2857085db 0xe92178c3d507a1))))) (q (q (q (q (w 0xf541d142f787aa 0xc1621d85c28607 0x88207ac28101e9 0x1540074221887e) (w 0x156141810e801f 0x732087c28d02cd 0x10940754167851a 0xa4c09082c681d7)) (q (w 0x17440d48470839b 0x3b4091829380ae 0x11ca076c2d5058e 0x6ac0f742d584fe) (w 0x11dc132807083df 0x15602a861a80e3 0xb1a132c1230b2d 0x5bc29f430784ee))) (q (q (w 0x48c088829282df 0xc941634293847a 0x62415381ab0526 0x10fc16a431984fe) (w 0x85410e860085ab 0x3ac05685230292 0xbba18dc1870056 0x122c27b42ef8522)) (q (w 0x48c02b43258766 0x48c07a432f8222 0xb9c1fc43318b2e 0xdf40e4433782ae) (w 0xcee210869a8393 0xcb62cb832d0c49 0x16fa19ec29f0b21 0x5fc246415182a2)))) (q (q (q (w 0x9340bb82690136 0x180426e81fe8683 0x7fe051809f094e 0xd4e140819b0dc9) (w 0xb62198c23d0661 0xa041208331047a 0xd5e1e180848663 0xb7e11e812105bd)) (q (w 0xd5e1e183570e6d 0x16921b7c06507b1 0xd8423d4373880e 0x11d41b9836286c3) (w 0xd8413643638786 0x11e4131836486c3 0x108c1b1836104c7 0xecc1ed4361830e))) (q (q (w 0xf64032810286e7 0xdbc1ed406587b6 0xd541bc80948207 0xd8204ac1030686) (w 0xd862de83c306f6 0xf62116c22d0665 0x1374272436f861a 0x151a1bac44705fe)) (q (w 0x134c0ae437980ba 0x2ea0aec3c306f2 0x169420485af0172 0x18141b480530986) (w 0xf0c29380a3009e 0xdec2de82ab055a 0xa3415a404f82ba 0x11ec1b183748173))))))))) (q (q (q (q (q (q (q (q (w 0xd8405c853486c7 0xa942a98115053e 0x16921b0c04f0b7a 0x1a242d2436386c6) (w 0x14d4216835686eb 0xebc1b185a10172 0xdd41e186a1053e 0xd8404a837b0686)) (q (w 0x15940d18267022a 0xab415283c30aa6 0x91c1bd85bd0556 0x13a04ac04f02ba) (w 0xd92027c0950112 0xbb204ac34b014a 0x10e400c40a58526 0x4ce11e81328033))) (q (q (w 0x8dc0aec27f058d 0x43e0df810e8347 0xb5a046c08d0ac9 0x70c0dfc0350b2e) (w 0x181c142821902ce 0x3d411681668433 0x165c13840f58432 0x3d414281b9006a)) (q (w 0x3262d680c882cf 0x165a0dcc01b01e9 0x48416f823d05de 0x157c0e483308433) (w 0x6ec08782850baa 0x43e08d808901ea 0x43a064c2850191 0xae413c410f887e)))) (q (q (q (w 0x4c436585b88237 0x105a0ddc0f5050a 0x43e08781bb0372 0xccc07a81b705ad) (w 0x6de1588285032e 0xd4411083030661 0x8620dcc1b7021e 0xa1408d85ab07a6)) (q (w 0x155a0ddc1b9036e 0x4e436185690c52 0x46c2d581cb0832 0x32404c81b7050a) (w 0x43c0dd83830372 0x72c21f80f502c2 0x6dc142811b0b56 0x43c00d800a821f))) (q (q (w 0x3d40dc80c9015e 0x2e14281b70baa 0xa140b380c3037d 0x2e07a800b0382) (w 0x3a00dc6ab0ad5 0x6240b9400f867e 0xb142f040af833e 0x92c00b82ea8187)) (q (w 0x5e12a86bd0492 0xb0438982490921 0x103c103818c8193 0xaec1ae40f58816) (w 0x5862e882dc821f 0x35e0be80d704f5 0x8f408e82530345 0x67e11e82d482cf))))) (q (q (q (q (w 0x15a0dbc1110ba1 0x6dc16c40e981d2 0x19520dbc23d05b6 0x8f417041b9885a) (w 0x6fe33285988377 0x166a0e0c24f0d01 0x6a410841c98846 0x47c122806e8353)) (q (w 0x72e07b83c0823f 0x39a00ec0030039 0x84604f80df078e 0x18ca10cc2a304d5) (w 0x12340df4221892e 0x9b402f81fe837f 0x12341268209027e 0x7e417e84db0682))) (q (q (w 0x10a40c382350c5e 0x1a34131826c827f 0x3dc1568210845b 0x16bc0f085848423) (w 0x102c1038626848b 0xb4212ac3e90c5a 0xfd41fc81e903c6 0x812131c3e9084e)) (q (w 0x170428d42058412 0x5be0b7852a84f3 0x3e425282050591 0x6c13c42c18202) (w 0xb6e397851685ab 0x1472176c0890a75 0xb6c16a82ed0b3e 0xbb61d7835485ab)))) (q (q (q (w 0xbb416a82fb0c15 0xb0427a848d069a 0x7a4227826301fe 0x5540ab814303c6) (w 0xe341fc83f50296 0x1a9a0f1c3e9084e 0xecc16681e98dc2 0x124c27584fd0182)) (q (w 0xb44080849e84c7 0x1cc1b342c18af6 0xb04389834b0d12 0x11242e681ed0286) (w 0xb9c1728263089e 0x102c103860b03c6 0xe342fb83e905f6 0x38c11541ed884e))) (q (q (w 0x130c1a5805306ce 0x102c10380f50e26 0xd2c34442c185f6 0x1294246824d059b) (w 0x182c160857b0542 0xe3417d840b040e 0x13f406083728543 0x113c24984eb077a)) (q (w 0x87c15081270b9a 0x78c17382e503da 0xbec20582070c16 0x109c1c685f707d2) (w 0x7940f085cc824f 0xecc11385bc83db 0x124c27584fd0182 0x99c10784a48183)))))) (q (q (q (q (q (w 0xd2c24687130af6 0xbec1c686b106d2 0x984166848e841f 0x4041d982cf09f6) (w 0x12f4252818d0dc2 0xb02113c207071a 0xd2c3708689049e 0x89c274848d0766)) (q (w 0x49c0f6820f078a 0x113c2e6814305ce 0x182c2fb82070182 0x78c17282fb0816) (w 0x1a14213838d07d2 0x182c0f182e50182 0xfa417d840b040e 0x306213838d0bee))) (q (q (w 0x87c1d985450b41 0x1184249826309fa 0x49e1c681e305ca 0x83e07c81010949) (w 0xa8c1ee830d01e9 0xecc0f4422781ca 0x124c10784fd059e 0x49c0f6846109ea)) (q (w 0x49e1c681e305ca 0xcd40f4c3a707b9 0x4b407a424f8dc2 0xea4186847b0c5a) (w 0x11f415283db07ba 0x93c1f48639097e 0xb2a07ac38d084e 0x78c07a82cf03da)))) (q (q (q (w 0x18b41d4836e81eb 0x7ac097812b08f6 0xb52095c3e9088a 0xb0c162812b02aa) (w 0x127c26383bf0906 0x3e408080ff041e 0xb9c172812701ea 0x3d61c681e30182)) (q (w 0x131c24182c30889 0xf7407c820f093e 0x604014831104aa 0x86c0d7842b0812) (w 0xe3407a814b0d0a 0xa60f182e7084e 0x63207ac3bf08fd 0xf62093c12d049a))) (q (q (w 0xb52095c3ab0752 0x17340ef81db0cce 0x13d4227844b008a 0xb9c093847b0256) (w 0xc3418783b1081a 0xb9406080290816 0xe3421383e903c6 0x76c38882d4808b)) (q (w 0x2fc093c5cd03be 0x13d403a844f0896 0x1d61f4812b069e 0xfa422781270895) (w 0x4ae0f483de824f 0x4ac07c8101094d 0x92c039812709d6 0x1d423d812d091a))))) (q (q (q (q (w 0x11426184bf098a 0x103406082e705ca 0x102c18783b1061a 0xe340f183e90052) (w 0x1a5c25c4045884e 0x129203ac20f05a2 0x79c1678069044e 0x50c0c6807503da)) (q (w 0x13f4249844f0b9a 0x83c1ef812b0766 0xc3c1d88045097a 0xa4205840d061a) (w 0xb941f48427071a 0xa2c29f402983c6 0x2aa022c51d02de 0x9bc1348073049a))) (q (q (w 0x9e400d80450316 0xb9c16d82c9052e 0x81416780ff00a2 0x304014821707d2) (w 0x11621381e305ca 0x1140a58185035d 0xa62138029042e 0x13d2022c427066d)) (q (w 0xaa42414051889e 0x17341c780510796 0xa419c84ef042e 0x1a3c1a486b080d3) (w 0x113c24d849d00a2 0xd2405085a080e7 0xf2417d86b106d2 0xc542278073005a)))) (q (q (q (w 0xbec1be84270b9a 0x1a417382170436 0x2741b340698b62 0xb624e848f005a) (w 0x1a44016868f0455 0x129a016c2fb06fa 0xda41a5848f014e 0x1ce17d837d0456)) (q (w 0x123c13582a3094d 0x1d623c834b06be 0x1d4344807106cd 0xbec205802d00e6) (w 0xfa41be85f70582 0x5dc277402d884e 0x1cc19c80e501c6 0xb040168315071e))) (q (q (w 0x109c2fb82fb06fa 0x1a40ab814307d2 0xa6014821b042e 0x14f2016c23b0a79) (w 0x100c29e40698c7e 0x1bc408184a480e3 0x37406c857880e7 0x2760b6853c80eb)) (q (w 0x39a050c27f0399 0xab434180df020e 0x62414940ab878e 0x196c34940c184fe) (w 0x8d42b940d9815a 0x14e029822481bb 0x14a06fc0630bc1 0x108c18d80df0186))))))) (q (q (q (q (q (q (w 0x19da061c201013e 0x137c24684970046 0x27c06182fd09b6 0x108c0c380d90402) (w 0x9fc21c831c8187 0xdb206fc3710826 0x641b8850d0b3a 0x3402c803d01be)) (q (w 0x136c26f848d092e 0x30c1b8839305fa 0xfbc17c80d90402 0x10442bf8099013e) (w 0x69c0fc85950392 0x149c06e81870846 0x108c0518594801b 0x30c2bf4019830e))) (q (q (w 0x10440fc81c907de 0x149c00c800d0722 0x360c384230b2a 0xa2403d86d30115) (w 0x6606e800d0a8e 0x176201ec5850aa6 0x37422c85530476 0x804029407b8a7a)) (q (w 0x1ea045c1af00be 0x1654070808b0272 0x1ee211857f030e 0x1ec0a380190a81) (w 0xa62006c00d010e 0x80425484d1048a 0x1ec00681af00be 0x61c2ca80e1007a)))) (q (q (q (w 0x15fc15284230afe 0x82430f400d8846 0x74429e4019840e 0x1ee0b1853c807b) (w 0x8542478061094d 0x148c0a486ff043a 0xac075831b015a 0x11f4269408b830e)) (q (w 0x136c23b840f05fa 0x180410e81948187 0x824061826d013e 0x61c0fc8149091a) (w 0x28c17e40d98276 0x3642be826f081e 0x52409d848d09b6 0x30a06cc18703f2))) (q (q (w 0x7fc37f826d049a 0x6c402f867f0046 0x341c5808b01b2 0x22e0c3842303f2) (w 0x14f2012c0250cd1 0x116c29e40c382d2 0x3760fd853c81b3 0x14f206fc1f50a79)) (q (w 0x7dc29e404d809a 0x38e0ec81d681c3 0x14f2072c2330a79 0x8a429e40e783a6) (w 0x3e60f8853c81d7 0x14f2023c0470a79 0x144429e40ff8c22 0x40e289853c8203))))) (q (q (q (q (w 0x14f2083c2390a79 0x7cc29e41278b26 0x4b637b853c8257 0x14f2097c1650a79) (w 0x23c29e40c5818a 0x4ee182853c811f 0x179209bc1370a79 0x12c293414385d2)) (q (w 0x29e05382188097 0x43615981230219 0x542091c2470a9d 0x4fe214813f030e) (w 0x52612082810041 0x43c16382e3062d 0x3ac16c41518576 0xa0c0348333056e))) (q (q (w 0x28611e80a080d3 0x3ae11e810d036d 0x43611e832f024d 0x30611b80c102b9) (w 0xc8a0abc13d0b5d 0xe6c01d843f0356 0x58e2e882de82bb 0x14d2032c6f100c9)) (q (w 0x16420b2c5470d46 0x2ac006806508fa 0x2ae159812680cb 0x49e1f5844f07ed) (w 0x3a2090c1210991 0x3a613982750342 0x4da0b4c04b0aa5 0xcb209bc03d065e)))) (q (q (q (w 0x1fc00f416d8502 0x1fe11e80c0803f 0x8f430c8265036d 0x8f418c40c184fa) (w 0x5de17583f882df 0x19e42b282970061 0xc62b280030a4e 0x4a4272418b8a8e)) (q (w 0x4a632082590bca 0x12c040c0910101 0x4bc38e8297025e 0x4bc040404b852e) (w 0x4be00185650123 0x2fe09780bf0ae5 0xe001856505e6 0x4e429a843b0801))) (q (q (w 0x2fc025825b0daa 0x8b2001c003025e 0x159205fc37f0146 0xe4c2ae401d803a) (w 0x46e141811a825f 0xbb20c6c241033d 0x87c0144195868a 0x1d606d80748053)) (q (w 0x195a052c23d0149 0xdf439d40db8556 0x3ee21680fa833f 0x3c2039c1fd00e5) (w 0x7e2078c2bd019a 0x3e414a41a182fa 0x1b413840f981aa 0x3140e180b10d8e)))))) (q (q (q (q (q (w 0x1b60c9839f0076 0x316172814b0bc9 0x153a0c9c11d05c1 0x64a0d5c535001a) (w 0x64e11e82870482 0x11342b9858901b1 0xa0c08d8162836f 0x306060854e82c7)) (q (w 0x88a0e1c0930039 0x91c05380db020a 0x84c03181cf0a9e 0xec02582cb0592) (w 0x109c2ae815d0ad6 0x14d420d80030a4e 0x153a053c5470852 0x41614f82a50416))) (q (q (w 0x10a420d8535014e 0x29e2a380030a4e 0x73a0aec4770dd1 0xa140cd80ef006a) (w 0xd602582c90426 0x88a077c04b0e05 0xa6014819f079a 0x4e40aa806d0119)) (q (w 0x1b04014855d002e 0x18c03e803507d2 0xa1400d82cb0592 0x153c1a880ef0a6a) (w 0x149c02580a70b0a 0x232014c5470006 0x5c0aa807d0206 0x11f419d403586a2)))) (q (q (q (w 0x4141f48035033e 0x14d400d82850052 0x29c2c2854f01de 0x151c02580030a4e) (w 0x6e00e81c30ae6 0x17dc19d84650191 0x46416b402987d2 0xa04158816d047e)) (q (w 0x154c12f80290ad6 0xfa437481a70036 0x153a014c0330ae6 0xa412b824706a6) (w 0xbf2014c01b0aa6 0x153c1f4840f009e 0x1574101820d0332 0x187c2a7403382fa))) (q (q (w 0x42c16b829f0572 0x10fc0e2817d0066 0x55407281390aba 0xd602382b28067) (w 0x137c16b8033065d 0xa0437282b1032e 0x91c125854f092a 0x5640a280e504ae)) (q (w 0xa412d855302aa 0x153a014c5730036 0x20a025c00b0b5e 0x180c2ae40638b52) (w 0x136c2b581ad0602 0x26413381870682 0xc4c0c1406d8146 0x27c05181b101f6))))) (q (q (q (q (w 0x31203ec02b0136 0x8f402a4083885a 0x23605880f080ab 0x27e066811d02c1) (w 0x8f4053c11d05b9 0x14e06d80528163 0x175a062c1830366 0x3e2064c6450c02)) (q (w 0xa0c16f40db819a 0x3c6049854681df 0xc1a07cc02d0c45 0x1b7c25b40fb84a6) (w 0xd242c383f900a2 0xd940bf818708ea 0x28c04a80bf06d2 0x10a41bf86850296))) (q (q (w 0x2fe0c58552812b 0x10a4015807d0179 0xac14e81b880fb 0xba40ac85b0817b) (w 0x1e00480068207 0x33a004c22f0a69 0x140c0ad40cf81ca 0x2ec0098604820b)) (q (w 0x34414a40138c02 0x34614385348177 0xac40adc213014d 0x5b600d855282c3) (w 0x220b5c16b0ae5 0x113c0944009847a 0x106c0aa83830b9a 0x1b8c35a82b482ff)))) (q (q (q (w 0x14d40c1c2810562 0x5ae0b6816b0a9e 0x17440d7817d0235 0x45415882d70426) (w 0x17fc0b6854f0506 0x46e2b981550852 0x6bc336818105d5 0x10a40aa801703da)) (q (w 0x184241418b8da2 0x11410a86270d52 0x62c0ba802b01a6 0x5fc2938391004a) (w 0x18dc21483e90d0a 0x46c2b981550b62 0x55c01c81be808b 0x19b40bb4061848e))) (q (q (w 0x9640f284770492 0x10a400b86d10cc6 0x149c1c8812902aa 0x55421486850236) (w 0x149402840178ae6 0x64415784a50cc2 0x6e405e821501ee 0x153c158801702ea)) (q (w 0xe44368802500c2 0x10a400d81550a4e 0x46c0b680450ae6 0x1c6c1c38082802f) (w 0x15cc00a80a10aba 0x6c0b580170aa6 0xa5400380e2804b 0xac4053809f0462)))))))) (q (q (q (q (q (q (q (w 0x8f41a882590246 0x84c08980ea800f 0x15940d1855d0df6 0x55400a823d000e) (w 0x94293811d034e 0x6c0b580170aa6 0x112a003c5470ae6 0x3f4013401788c2)) (q (w 0x9e1848006804b 0x11604c86c30165 0x160c25a80cb00ed 0x49c0a180518926) (w 0x1de1c882110ae6 0x9f432f81310dc9 0x106c32080770a9e 0x196409285730722))) (q (q (w 0x34412e4077800e 0x5b403b81390296 0x1de2b98027000e 0x2bc0b981a10a9d) (w 0x136c17f805b0ad6 0x190434284f50b06 0x17942ae82e90312 0x14d40a584290106)) (q (w 0x1c32c812502be 0x1dc01383910ae6 0x16e003805d02da 0x154a03bc0870b81) (w 0x16c003801b0326 0x1c04580c0813f 0x14d4013801b0aa6 0x302050c05b013e)))) (q (q (q (w 0x2942b583bb012a 0x1c13f816f0312 0x14d400d8553002a 0x9c2b9805b013e) (w 0x20c2ae40958142 0x14d4013838b012a 0x11ba041c573013e 0x36006845f036e)) (q (w 0xadc1c2819d04e5 0x1744006854f04fa 0x8dc0d18111065e 0x14d400a823d04fe) (w 0x154c0418565013e 0x36003805b0036 0x43c22f833b0ad5 0x1134171821308d6))) (q (q (w 0x63c2e685b10df6 0x8f41f4800d0aba 0x14d40a58027002a 0x20c2b28573013e) (w 0x3602d801b0aa6 0x5442b58075012d 0x52c00d807d01e6 0x1bec10e82150056)) (q (w 0x157406085730852 0x1594006807f025e 0x27c00a85350106 0x154c003823d004e) (w 0x154a003c05b0036 0x2d4025400d803a 0x15cc2ae803b087e 0x9e00e800d051a))))) (q (q (q (q (w 0x133c1f581c10085 0x19040a2829b00a2 0x149c12b82110b5e 0x90c003801d004e) (w 0x9e12385730706 0x45416b803501b9 0x4e40038553051a 0x15ca01ac57300f2)) (q (w 0xa6c2e3403b8d9e 0xd424784cf0a4e 0x1a1c0a2803b089a 0x90c01382e500f2) (w 0x14e41c18573048e 0x153a013c007003a 0x1c22005c5530016 0x11ec0a28033068e))) (q (q (w 0x106c014810504b2 0xa040a4810307d2 0x2c2a985270a9e 0x1c00e83830ae6) (w 0x16741b54029804e 0x15ac0b8811708c2 0xec1bb80210d92 0x154c2a782810a4e)) (q (w 0x654343800b05ee 0xa4185842705ca 0x740038539004e 0x2e29a83830ae6) (w 0x154c2a380c30bd5 0x740058535000e 0xa1c031400b8aca 0x8f408e80fa8043)))) (q (q (q (w 0x11f41b440278576 0x28c17d833b0bf2 0x91c1f480270ad6 0x149c2a7855d025e) (w 0x3b2013c5730a8e 0xaec11e825304ee 0x4dc0d44029834a 0x138414f817d021a)) (q (w 0x9c014856b0bf2 0xcc42a7824702ce 0x151c11e802d0a4e 0x8f406780070042) (w 0x1c00d85530a6a 0x94414781ba8037 0x69c003802d023a 0xac4058401b8036))) (q (q (w 0x3c4003802d0036 0x175c04d80c48037 0x1c029866d0056 0x6a010c5730852) (w 0xd6a00dc16d0112 0x64c29a40278716 0x36403d86588053 0x1c00e852d0a72)) (q (w 0x42014c0290036 0x5140ac8345068e 0x109c17286c906b2 0x46226818d0aba) (w 0x9fc21f8327058d 0x9c2b5855d054e 0x11c00740278be2 0x4436780ab0aba)))))) (q (q (q (q (q (w 0x484293838b004e 0x151c016823d0a6a 0x47400380290ae6 0x3e00d801d0aa6) (w 0x13408380cd01a9 0x542a3827d05ae 0x96a008c11d0562 0xe2c2848259020a)) (q (w 0x15cc0a78429000e 0x4ac0738658804f 0x1642cc84770053 0x29c055854f053e) (w 0x8f4008804d0a8e 0xe2c2848027005a 0x10a400d801d0a4e 0x4740038573001e))) (q (q (w 0x31c00a82c6801f 0x1340558291023e 0x1c007823d01d6 0x6c2b2816d023a) (w 0x4606d8106801f 0x15cc00785ff0015 0x149c39883510a9e 0x6e0be8172802b)) (q (w 0x6c0fc867b0051 0x8409f855d0312 0x15ac02686410c42 0x1424003802d009e) (w 0x9c2a382110852 0x3c00585730706 0x153c00a8351003a 0x15741908730802b)))) (q (q (q (w 0xb5c2cb8047006e 0xd4400581150506 0xb400a8573001e 0x4d4095401b800e) (w 0xb5c08c80e907d2 0x69c158804d0dca 0x3c1a8800b0852 0x9f4003802d0ae6)) (q (w 0x6c29380270a8e 0x3c1a8800b003a 0x361a8800d002a 0x3a00ac0770a85) (w 0x17fc00a400b8016 0x342b9854b0016 0x402005c5270112 0x149c0058007022a))) (q (q (w 0xf405d80e08017 0x46408382b300ae 0x342b240158216 0x13407f80808037) (w 0x6c29a800701ca 0x1bbc036805e803b 0x10a40a786d100c2 0x151c1238243003a)) (q (w 0xe4400d854f0126 0x6e005800f0ae6 0x132a010c15d0485 0x382000c0010046) (w 0x54008808101ce 0xa7c06c8011809a 0x342b283ad0a4a 0xba00ac00f000e))))) (q (q (q (q (w 0x16941e383d70002 0x12c41fb844308fe 0xecc19284fb07d6 0x10a43688391001a) (w 0x542b9800f029e 0x151c00e800b04be 0x6c00685650126 0x8040ba855c8003)) (q (w 0x19fc2b5848103de 0x1cc2d083bb0786 0x19c006856503fa 0x3c2b984290722) (w 0xa7c008401589ea 0xfdc22684430902 0x400a83eb0772 0x15940498547029e))) (q (q (w 0x10a40058007001a 0x119a008c573003a 0xefc07a81cb0de2 0x40338011063e) (w 0x24c2a38391029e 0x10a4005800d0aca 0x460078573003a 0x12b42538021091d)) (q (w 0x10342d281850302 0x1c0fe810908c2 0x18dc1f486d1001e 0x13cc03940158ae6) (w 0x5418f83bf08aa 0x403380110c6e 0x151c00e8429029e 0x15cc1c885650126)))) (q (q (q (w 0x2c006800f000e 0x1e1f8800182da 0x2005c43b0001 0xbd4000400d87fa) (w 0x462f68000801f 0x200ac0710001 0x17bc000401b8ce2 0x8622b8000803b)) (q (w 0x2002c0050001 0xca40004023811e 0xa609d8000804f 0x2017c1bd0001) (w 0x7540004033829a 0xde0bc8000806b 0x201dc09d0001 0x1c06440018092))) (q (q (w 0xe0018552800f 0x372000c0330001 0x14d200ac0150656 0x5201ec54f0152) (w 0x151c019802d0c1e 0xd2021c0d90a9e 0x151c01e85af0272 0x163a01ac0430a9e)) (q (w 0xa7c159861f02fa 0xd2021c28d0172 0x7c00640358042 0xd4019802f000a) (w 0x405f400d8042 0x340008168803f 0x84002872a805f 0x3400f802f0066))))))) (q (q (q (q (q (w 0x1c1558598800b 0xe42d78621027a 0x1e1c182470422 0x120402c80190c01) (w 0x4cc14f82b309aa 0x4742d781530282 0x8f407c400d8a9e 0x5606c80148033)) (q (w 0x8601b8033004d 0x364013c04d01b9 0x6cc09c81470426 0x26413d817d0372) (w 0x14d4216802b0bae 0xd4c2a385270aba 0x7c00e80050562 0x159402285b6805f))) (q (q (w 0x1414180b70002 0xbc0028055005e 0x14d2000c021003e 0x2342e84005800e) (w 0x1bf415882f105ae 0x14d2003c283022a 0xfc0e340118022 0x3c06f804702f6)) (q (w 0x364014803b01ba 0x3e0008241003a 0x9403582ab0025 0x54c0a081e703c2) (w 0x42d782570272 0x3c120855d0027 0x7428381230016 0x2242a385270a9e)))) (q (q (q (w 0xec0058014801f 0x3c2b2401581ca 0x11f404280ac801f 0x164437581870c02) (w 0x14d40ab803908ca 0x15742a785270356 0x400e85070a8e 0x60c007c71b001e)) (q (w 0x6c415880d6803f 0x149c29a802b028e 0x7c00e81b50aba 0x151c0488001001e) (w 0x3e2b2800f000e 0x542a780050a4d 0x2c1208012800b 0x15742a785270246))) (q (q (w 0x742a38005007a 0x1572002c00f0706 0x4d41694013803a 0xac402682dd025a) (w 0x3cc04c8001005a 0x149c29a83890bae 0x1400780150026 0x11dc00b85a08027)) (q (w 0x96410a80d303ba 0x19f4310816504b6 0x190429a802b028e 0x157421085270306) (w 0xe0c00e85470026 0x160008005001e 0x2c02140138cf2 0x17c15682208017))))) (q (q (q (q (w 0x51c0c3859100ca 0x6ac29a846508c2 0xafc2a781150016 0x157421080b70706) (w 0x1c000801d0a8e 0x16002800f0026 0x32003c0150a69 0x151c29a85270662)) (q (w 0x140048007000a 0x1bc0118040800f 0xae42cb8291008e 0xb408e80a70032) (w 0x2600e81a7047a 0x3ac0b28161051d 0xac0d38423047a 0x24293801d0aba))) (q (q (w 0x260038001000a 0x1a4053833d0a9d 0x2e11e802d0002 0x16440d7829f02b5) (w 0x42118147030e 0x3bc3268162801b 0x108c006854f0562 0x2c000823d028e)) (q (w 0x1400380090a8e 0x3640168026800b 0x12003c005006e 0x440024009810e) (w 0x149c045805c8017 0x1c0058001000a 0x1400d80090a9e 0x400185468003)))) (q (w 0x40b480930a4e 0x1601880890007 0x151a000c0010aa5 0xa000c001000a) (w 0x1010e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2480437 : (runProg 5 (evenMask 217) (s2480437,get4 s2480437 0) p2480437).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h28 h56 h58 h60 h62 h64 h74 h93 h94 h120 h122 h125 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u124 := (R u60 Z3052 60)
  have u61 := (R u125 Z3105 125)
  have u126 := (R u125 (R u121 (R u93 Z3138 93) 121) 125)
  have u127 := (R u125 (R u121 (R u93 Z3144 93) 121) 125)
  have u117 := (R u125 (R u121 (R u93 Z3149 93) 121) 125)
  have u109 := (R u125 (R u121 (R u93 Z3150 93) 121) 125)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3935 u62 62) u126 126)
  have u67 := (R (R Z3936 u62 62) u126 126)
  have u78 := (R (R (R Z3978 u14 14) u62 62) u126 126)
  have u33 := (R (R Z4099 u62 62) u126 126)
  have u97 := (R (R Z4100 u62 62) u126 126)
  have u39 := (R (R Z4128 u62 62) u126 126)
  have u103 := (R (R Z4129 u62 62) u126 126)
  have u63 := (R (R (R Z4167 u62 62) u126 126) u127 127)
  have u102 := (R (R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103) u109 109) u117 117)
  have u38 := (R u102 Z1905 102)
  have u59 := (R u63 (R u60 (R u57 Z3000 57) 60) 63)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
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
  have good : Claims4 f s2480437 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u7 Z1137 7),(R (R Z2591 u113 113) u122 122),(R u1 Z5 1)⟩,⟨(R u78 (R u74 Z473 74) 78),Z1425,(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),(R u78 (R u74 Z473 74) 78)⟩,⟨Z778,(R (R (R Z1791 u3 3) u33 33) u39 39),Z3754,Z778⟩,⟨Z921,Z2234,Z921,Z921⟩⟩,⟨⟨Z141,Z1199,(R u60 Z2655 60),Z141⟩,⟨Z500,Z1558,Z3373,Z500⟩,⟨Z803,(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u39 39),Z3951,Z803⟩,⟨Z961,Z2267,Z961,Z961⟩⟩,⟨⟨(R Z191 u67 67),(R u120 Z1226 120),(R Z2697 u124 124),(R Z191 u67 67)⟩,⟨(R u74 Z576 74),Z1608,Z3503,(R u74 Z576 74)⟩,⟨Z869,(R u120 Z2057 120),Z4019,Z869⟩,⟨Z1008,Z2386,Z1008,Z1008⟩⟩,⟨⟨(R u7 Z341 7),Z1352,(R u63 Z2817 63),(R u7 Z341 7)⟩,⟨(R u7 Z722 7),(R Z1658 u94 94),Z3661,(R u7 Z722 7)⟩,⟨Z894,Z2185,Z4133,Z894⟩,⟨Z1087,Z2482,Z1087,Z1087⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u7 Z1149 7),Z2613,(R u65 Z31 65)⟩,⟨(R u78 (R u74 Z479 74) 78),Z1432,Z3317,(R u78 (R u74 Z479 74) 78)⟩,⟨(R u78 Z785 78),(R (R (R Z1817 u67 67) u97 97) u103 103),Z3816,(R u78 Z785 78)⟩,⟨Z932,Z2238,Z932,Z932⟩⟩,⟨⟨Z160,Z1210,(R u60 Z2662 60),Z160⟩,⟨(R Z514 u3 3),(R u63 Z1563 63),Z3386,(R Z514 u3 3)⟩,⟨(R u1 Z821 1),(R u102 (R u101 Z1937 101) 102),Z3980,(R u1 Z821 1)⟩,⟨Z973,(R u37 Z2281 37),Z973,Z973⟩⟩,⟨⟨(R u102 (R u78 Z288 78) 102),(R u57 Z1244 57),(R u37 Z2716 37),(R u102 (R u78 Z288 78) 102)⟩,⟨Z597,(R (R (R Z1628 u28 28) u64 64) u160 160),Z3545,Z597⟩,⟨Z876,(R u57 Z2076 57),Z4038,Z876⟩,⟨Z1020,(R u63 Z2394 63),Z1020,Z1020⟩⟩,⟨⟨(R Z360 u136 136),(R (R (R Z1363 u28 28) u59 59) u155 155),(R u120 Z2839 120),(R Z360 u136 136)⟩,⟨(R u71 Z736 71),Z1732,Z3668,(R u71 Z736 71)⟩,⟨Z901,(R (R Z2195 u59 59) u171 171),Z4141,Z901⟩,⟨Z1094,(R u57 Z2490 57),Z1094,Z1094⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1177,(R (R Z2619 u59 59) u179 179),(R u1 Z38 1)⟩,⟨(R u78 (R u74 Z484 74) 78),(R Z1445 u124 124),Z3322,(R u78 (R u74 Z484 74) 78)⟩,⟨Z794,Z1831,Z3854,Z794⟩,⟨(R Z943 u3 3),(R u60 Z2242 60),(R Z943 u3 3),(R Z943 u3 3)⟩⟩,⟨⟨Z181,(R u120 Z1217 120),Z2677,Z181⟩,⟨Z525,(R u93 Z1580 93),Z3425,Z525⟩,⟨(R u65 Z840 65),(R u102 Z1957 102),Z3990,(R u65 Z840 65)⟩,⟨(R (R Z994 u28 28) u148 148),(R (R (R Z2353 u14 14) u38 38) u62 62),(R (R Z994 u28 28) u148 148),(R (R Z994 u28 28) u148 148)⟩⟩,⟨⟨(R u7 Z314 7),Z1288,(R (R (R Z2774 u38 38) u56 56) u62 62),(R u7 Z314 7)⟩,⟨(R u78 Z680 78),(R (R (R Z1632 u28 28) u64 64) u160 160),Z3602,(R u78 Z680 78)⟩,⟨Z880,Z2117,Z4072,Z880⟩,⟨(R u93 Z1051 93),(R (R (R Z2429 u103 103) u109 109) u127 127),(R u93 Z1051 93),(R u93 Z1051 93)⟩⟩,⟨⟨Z387,(R Z1388 u89 89),(R u120 Z2910 120),Z387⟩,⟨Z754,Z1752,Z3696,Z754⟩,⟨Z905,Z2223,(R (R Z4151 u62 62) u126 126),Z905⟩,⟨Z1105,Z2541,Z1105,Z1105⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z1187,Z2647,(R u74 (R u65 Z63 65) 74)⟩,⟨Z493,(R (R (R Z1523 u14 14) u29 29) u62 62),Z3351,Z493⟩,⟨(R u78 Z798 78),Z1865,Z3941,(R u78 Z798 78)⟩,⟨Z950,Z2254,Z950,Z950⟩⟩,⟨⟨Z186,Z1222,(R u120 Z2685 120),Z186⟩,⟨(R (R (R Z569 u10 10) u28 28) u140 140),Z1585,Z3471,(R (R (R Z569 u10 10) u28 28) u140 140)⟩,⟨Z864,(R (R (R Z2035 u38 38) u39 39) u56 56),Z4002,Z864⟩,⟨Z999,(R u102 (R u78 Z2373 78) 102),Z999,Z999⟩⟩,⟨⟨Z334,(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),(R u120 Z2792 120),Z334⟩,⟨(R u7 Z710 7),(R Z1654 u94 94),Z3635,(R u7 Z710 7)⟩,⟨Z884,(R (R (R Z2141 u10 10) u58 58) u170 170),Z4107,Z884⟩,⟨Z1076,(R (R Z2456 u64 64) u176 176),Z1076,Z1076⟩⟩,⟨⟨(R u78 (R u74 Z467 74) 78),(R Z1392 u123 123),(R u57 Z2928 57),(R u78 (R u74 Z467 74) 78)⟩,⟨Z768,Z1765,Z3743,Z768⟩,⟨Z910,Z2228,Z910,Z910⟩,⟨(R Z1127 u94 94),(R (R Z2565 u58 58) u178 178),(R Z1127 u94 94),(R Z1127 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u7 Z1139 7),(R Z2593 u122 122),(R u1 Z15 1)⟩,⟨(R u74 Z476 74),Z1426,(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),(R u74 Z476 74)⟩,⟨(R Z779 u14 14),Z1799,Z3756,(R Z779 u14 14)⟩,⟨Z922,(R u60 Z2235 60),Z922,Z922⟩⟩,⟨⟨Z155,(R Z1205 u56 56),(R u60 Z2656 60),Z155⟩,⟨Z503,Z1559,Z3382,Z503⟩,⟨Z804,(R u102 (R u101 Z1932 101) 102),Z3952,Z804⟩,⟨(R Z966 u67 67),(R Z2270 u124 124),(R Z966 u67 67),(R Z966 u67 67)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u14 14) u38 38),(R u120 Z1227 120),(R u37 Z2703 37),(R (R (R Z269 u5 5) u14 14) u38 38)⟩,⟨Z577,Z1609,Z3505,Z577⟩,⟨Z871,(R u57 Z2067 57),Z4025,Z871⟩,⟨Z1017,(R u63 Z2388 63),Z1017,Z1017⟩⟩,⟨⟨(R u7 Z342 7),Z1353,(R u63 Z2821 63),(R u7 Z342 7)⟩,⟨(R u7 Z723 7),Z1712,Z3663,(R u7 Z723 7)⟩,⟨Z895,(R (R Z2191 u59 59) u171 171),Z4135,Z895⟩,⟨Z1089,Z2485,Z1089,Z1089⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R u71 Z1163 71),(R (R Z2615 u59 59) u179 179),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨(R u74 Z480 74),Z1434,Z3318,(R u74 Z480 74)⟩,⟨(R u78 Z787 78),Z1818,Z3820,(R u78 Z787 78)⟩,⟨Z935,(R u60 Z2239 60),Z935,Z935⟩⟩,⟨⟨Z161,(R u120 Z1212 120),Z2663,Z161⟩,⟨(R Z515 u3 3),(R u63 Z1571 63),Z3388,(R Z515 u3 3)⟩,⟨(R u1 Z823 1),(R u102 (R u101 Z1938 101) 102),Z3982,(R u1 Z823 1)⟩,⟨Z982,(R u37 Z2287 37),Z982,Z982⟩⟩,⟨⟨(R u78 Z290 78),(R u57 Z1245 57),(R (R Z2722 u61 61) u181 181),(R u78 Z290 78)⟩,⟨(R (R (R Z623 u5 5) u14 14) u29 29),(R (R (R Z1629 u28 28) u64 64) u160 160),Z3550,(R (R (R Z623 u5 5) u14 14) u29 29)⟩,⟨Z877,(R u57 Z2080 57),Z4041,Z877⟩,⟨Z1021,Z2395,Z1021,Z1021⟩⟩,⟨⟨(R u71 Z367 71),(R (R (R Z1364 u28 28) u59 59) u155 155),(R u120 Z2907 120),(R u71 Z367 71)⟩,⟨(R u71 Z739 71),(R (R Z1734 u33 33) u38 38),Z3670,(R u71 Z739 71)⟩,⟨Z902,(R (R Z2217 u105 105) u123 123),(R (R Z4145 u62 62) u126 126),Z902⟩,⟨(R Z1097 u150 150),(R u57 Z2493 57),(R Z1097 u150 150),(R Z1097 u150 150)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1182,(R (R Z2642 u113 113) u123 123),(R u1 Z39 1)⟩,⟨(R u78 (R u74 Z485 74) 78),(R u125 (R u93 Z1488 93) 125),Z3324,(R u78 (R u74 Z485 74) 78)⟩,⟨(R u78 Z795 78),(R Z1842 u164 164),Z3866,(R u78 Z795 78)⟩,⟨Z945,(R u60 Z2243 60),Z945,Z945⟩⟩,⟨⟨Z183,Z1219,(R u120 Z2679 120),Z183⟩,⟨Z529,(R u93 Z1581 93),Z3427,Z529⟩,⟨(R u65 Z843 65),Z2011,Z3994,(R u65 Z843 65)⟩,⟨(R (R Z995 u28 28) u148 148),(R (R (R Z2354 u14 14) u38 38) u62 62),(R (R Z995 u28 28) u148 148),(R (R Z995 u28 28) u148 148)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1293,(R (R Z2776 u38 38) u56 56),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨(R u78 (R u74 Z689 74) 78),Z1639,Z3610,(R u78 (R u74 Z689 74) 78)⟩,⟨Z881,Z2122,(R (R Z4077 u62 62) u126 126),Z881⟩,⟨(R u93 Z1054 93),(R (R (R Z2434 u103 103) u109 109) u127 127),(R u93 Z1054 93),(R u93 Z1054 93)⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z1389 u89 89) u123 123),(R u120 Z2911 120),(R u1 Z401 1)⟩,⟨Z758,(R u102 Z1755 102),Z3701,Z758⟩,⟨Z906,Z2224,(R (R Z4156 u62 62) u126 126),Z906⟩,⟨(R Z1123 u94 94),Z2551,(R Z1123 u94 94),(R Z1123 u94 94)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z1193,(R u60 Z2649 60),(R u74 (R u65 Z69 65) 74)⟩,⟨Z496,(R (R (R Z1524 u14 14) u29 29) u62 62),Z3352,Z496⟩,⟨(R u78 Z799 78),Z1868,Z3942,(R u78 Z799 78)⟩,⟨Z952,Z2258,Z952,Z952⟩⟩,⟨⟨Z187,(R u120 Z1223 120),(R u120 Z2686 120),Z187⟩,⟨(R (R (R Z570 u10 10) u28 28) u140 140),(R u93 Z1590 93),Z3491,(R (R (R Z570 u10 10) u28 28) u140 140)⟩,⟨Z865,(R u120 (R u102 Z2051 102) 120),Z4010,Z865⟩,⟨Z1000,Z2382,Z1000,Z1000⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154),(R u120 (R u102 Z2795 102) 120),(R u7 Z335 7)⟩,⟨(R u7 Z713 7),(R Z1655 u94 94),Z3644,(R u7 Z713 7)⟩,⟨Z887,(R (R (R Z2143 u10 10) u58 58) u170 170),Z4109,Z887⟩,⟨Z1077,(R (R Z2458 u64 64) u176 176),Z1077,Z1077⟩⟩,⟨⟨(R u74 Z469 74),(R (R Z1393 u89 89) u123 123),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R u74 Z469 74)⟩,⟨Z775,Z1773,Z3745,Z775⟩,⟨Z915,(R u60 Z2229 60),Z915,Z915⟩,⟨(R Z1128 u94 94),(R (R Z2566 u58 58) u178 178),(R Z1128 u94 94),(R Z1128 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u7 Z1146 7),Z2594,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨(R u78 (R u74 Z477 74) 78),Z1428,(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),(R u78 (R u74 Z477 74) 78)⟩,⟨(R Z780 u14 14),(R (R (R Z1813 u67 67) u97 97) u103 103),Z3810,(R Z780 u14 14)⟩,⟨Z924,Z2236,Z924,Z924⟩⟩,⟨⟨Z158,(R Z1206 u56 56),Z2657,Z158⟩,⟨Z509,(R u63 Z1560 63),Z3384,Z509⟩,⟨Z811,(R u102 (R u101 Z1933 101) 102),Z3953,Z811⟩,⟨(R Z969 u67 67),(R Z2275 u124 124),(R Z969 u67 67),(R Z969 u67 67)⟩⟩,⟨⟨(R u78 Z284 78),(R u120 Z1228 120),(R u37 Z2710 37),(R u78 Z284 78)⟩,⟨(R u74 Z588 74),Z1614,Z3506,(R u74 Z588 74)⟩,⟨Z873,(R u57 Z2070 57),Z4027,Z873⟩,⟨Z1018,Z2389,Z1018,Z1018⟩⟩,⟨⟨(R u7 Z343 7),Z1355,(R u63 Z2824 63),(R u7 Z343 7)⟩,⟨(R u7 Z725 7),Z1726,Z3665,(R u7 Z725 7)⟩,⟨Z897,(R (R Z2193 u59 59) u171 171),(R (R Z4138 u62 62) u126 126),Z897⟩,⟨Z1091,Z2486,Z1091,Z1091⟩⟩⟩,⟨⟨⟨Z35,(R u71 Z1167 71),(R (R Z2616 u59 59) u179 179),Z35⟩,⟨(R u74 Z481 74),Z1437,Z3319,(R u74 Z481 74)⟩,⟨(R u78 Z788 78),Z1819,Z3823,(R u78 Z788 78)⟩,⟨(R Z938 u3 3),(R u60 Z2240 60),(R Z938 u3 3),(R Z938 u3 3)⟩⟩,⟨⟨(R Z162 u3 3),Z1213,(R u60 Z2667 60),(R Z162 u3 3)⟩,⟨(R Z519 u3 3),(R u63 Z1572 63),Z3390,(R Z519 u3 3)⟩,⟨(R u1 Z825 1),(R u102 (R u101 Z1939 101) 102),Z3984,(R u1 Z825 1)⟩,⟨(R (R Z991 u28 28) u148 148),Z2329,(R (R Z991 u28 28) u148 148),(R (R Z991 u28 28) u148 148)⟩⟩,⟨⟨(R u102 (R u78 Z293 78) 102),(R u57 Z1250 57),Z2753,(R u102 (R u78 Z293 78) 102)⟩,⟨(R u93 (R u78 Z628 78) 93),(R (R Z1630 u64 64) u160 160),Z3599,(R u93 (R u78 Z628 78) 93)⟩,⟨Z878,(R u57 Z2083 57),Z4043,Z878⟩,⟨Z1022,(R u63 Z2401 63),Z1022,Z1022⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z1365 u28 28) u59 59) u155 155),(R u120 Z2908 120),(R u71 Z368 71)⟩,⟨(R u71 Z740 71),(R (R Z1735 u33 33) u38 38),Z3689,(R u71 Z740 71)⟩,⟨Z903,(R (R Z2219 u105 105) u123 123),Z4147,Z903⟩,⟨(R Z1100 u150 150),(R u57 Z2497 57),(R Z1100 u150 150),(R Z1100 u150 150)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1183,(R (R Z2644 u113 113) u123 123),(R u1 Z42 1)⟩,⟨(R u74 Z486 74),(R (R u93 (R Z1494 u89 89) 93) u94 94),Z3327,(R u74 Z486 74)⟩,⟨(R u78 Z796 78),(R Z1843 u164 164),Z3868,(R u78 Z796 78)⟩,⟨Z947,Z2250,Z947,Z947⟩⟩,⟨⟨Z184,Z1220,(R u120 Z2680 120),Z184⟩,⟨Z538,(R u93 Z1582 93),Z3446,Z538⟩,⟨(R u65 Z849 65),Z2029,(R (R Z3997 u62 62) u126 126),(R u65 Z849 65)⟩,⟨(R (R Z996 u28 28) u148 148),(R u78 Z2368 78),(R (R Z996 u28 28) u148 148),(R (R Z996 u28 28) u148 148)⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z2777 u38 38) u56 56) u62 62),(R u71 Z320 71)⟩,⟨(R (R u78 Z702 78) u94 94),Z1641,Z3613,(R (R u78 Z702 78) u94 94)⟩,⟨Z882,(R (R Z2138 u58 58) u170 170),Z4105,Z882⟩,⟨(R u93 Z1060 93),Z2435,(R u93 Z1060 93),(R u93 Z1060 93)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z1390 u89 89) u123 123),(R u57 Z2926 57),(R u1 Z402 1)⟩,⟨Z764,Z1758,Z3704,Z764⟩,⟨Z908,(R u60 Z2226 60),(R (R Z4160 u62 62) u126 126),Z908⟩,⟨(R Z1124 u94 94),(R (R Z2562 u58 58) u178 178),(R Z1124 u94 94),(R Z1124 u94 94)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z1194,Z2650,(R u74 (R u65 Z70 65) 74)⟩,⟨Z497,(R (R (R Z1525 u14 14) u29 29) u62 62),Z3353,Z497⟩,⟨(R u78 Z800 78),Z1869,Z3943,(R u78 Z800 78)⟩,⟨Z954,Z2260,Z954,Z954⟩⟩,⟨⟨(R Z188 u67 67),(R u120 Z1224 120),Z2689,(R Z188 u67 67)⟩,⟨(R (R Z571 u28 28) u140 140),(R u93 Z1591 93),Z3500,(R (R Z571 u28 28) u140 140)⟩,⟨Z866,(R u120 Z2054 120),(R (R Z4015 u62 62) u126 126),Z866⟩,⟨Z1001,Z2383,Z1001,Z1001⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z1336 u89 89) u94 94) u122 122),(R u102 Z2798 102),(R u7 Z339 7)⟩,⟨(R u7 Z714 7),(R Z1656 u94 94),Z3645,(R u7 Z714 7)⟩,⟨Z891,(R (R Z2164 u105 105) u122 122),(R (R Z4112 u62 62) u126 126),Z891⟩,⟨Z1078,(R (R Z2460 u64 64) u176 176),Z1078,Z1078⟩⟩,⟨⟨(R u74 Z470 74),Z1421,(R u63 Z3231 63),(R u74 Z470 74)⟩,⟨Z776,(R (R (R Z1787 u3 3) u33 33) u39 39),Z3746,Z776⟩,⟨Z917,(R u60 Z2231 60),Z917,Z917⟩,⟨Z1129,(R (R Z2588 u113 113) u122 122),Z1129,Z1129⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u7 Z1148 7),Z2606,(R u65 Z22 65)⟩,⟨(R u78 (R u74 Z478 74) 78),Z1431,(R u120 Z3310 120),(R u78 (R u74 Z478 74) 78)⟩,⟨(R Z782 u14 14),(R (R (R Z1814 u67 67) u97 97) u103 103),Z3811,(R Z782 u14 14)⟩,⟨Z926,(R u60 Z2237 60),Z926,Z926⟩⟩,⟨⟨Z159,Z1209,(R u60 Z2661 60),Z159⟩,⟨Z512,(R u63 Z1562 63),Z3385,Z512⟩,⟨(R u1 Z814 1),(R u102 (R u101 Z1936 101) 102),(R (R Z3958 u62 62) u126 126),(R u1 Z814 1)⟩,⟨Z970,(R u37 Z2278 37),Z970,Z970⟩⟩,⟨⟨(R u78 Z287 78),(R u57 Z1239 57),(R u37 Z2712 37),(R u78 Z287 78)⟩,⟨Z592,Z1620,Z3519,Z592⟩,⟨Z875,(R u57 Z2074 57),(R (R Z4032 u62 62) u126 126),Z875⟩,⟨Z1019,(R u63 Z2392 63),Z1019,Z1019⟩⟩,⟨⟨(R u7 Z344 7),Z1358,(R (R Z2829 u39 39) u56 56),(R u7 Z344 7)⟩,⟨(R Z728 u143 143),Z1728,Z3666,(R Z728 u143 143)⟩,⟨Z899,(R (R Z2194 u59 59) u171 171),Z4140,Z899⟩,⟨Z1093,Z2487,Z1093,Z1093⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u71 Z1175 71),(R (R Z2618 u59 59) u179 179),(R u1 Z36 1)⟩,⟨(R u78 (R u74 Z483 74) 78),(R Z1444 u124 124),Z3321,(R u78 (R u74 Z483 74) 78)⟩,⟨Z790,Z1822,Z3824,Z790⟩,⟨(R Z940 u3 3),Z2241,(R Z940 u3 3),(R Z940 u3 3)⟩⟩,⟨⟨(R Z164 u3 3),(R u120 Z1215 120),(R u120 Z2674 120),(R Z164 u3 3)⟩,⟨Z522,(R Z1574 u29 29),Z3424,Z522⟩,⟨(R u1 Z828 1),(R u102 (R u101 Z1941 101) 102),Z3987,(R u1 Z828 1)⟩,⟨(R (R Z992 u28 28) u148 148),Z2330,(R (R Z992 u28 28) u148 148),(R (R Z992 u28 28) u148 148)⟩⟩,⟨⟨(R u7 Z304 7),(R u57 Z1251 57),Z2760,(R u7 Z304 7)⟩,⟨(R u93 (R u78 Z631 78) 93),(R (R (R Z1631 u28 28) u64 64) u160 160),Z3601,(R u93 (R u78 Z631 78) 93)⟩,⟨Z879,(R Z2086 u33 33),(R (R Z4048 u62 62) u126 126),Z879⟩,⟨(R (R Z1049 u5 5) u29 29),(R Z2404 u39 39),(R (R Z1049 u5 5) u29 29),(R (R Z1049 u5 5) u29 29)⟩⟩,⟨⟨Z386,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u120 Z2909 120),Z386⟩,⟨(R u71 Z748 71),(R u102 Z1750 102),Z3690,(R u71 Z748 71)⟩,⟨Z904,(R (R Z2220 u105 105) u123 123),Z4148,Z904⟩,⟨(R Z1102 u150 150),(R u57 Z2503 57),(R Z1102 u150 150),(R Z1102 u150 150)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1184,(R (R Z2646 u113 113) u123 123),(R u1 Z45 1)⟩,⟨(R u74 Z490 74),Z1511,Z3328,(R u74 Z490 74)⟩,⟨(R u78 Z797 78),(R Z1844 u164 164),Z3940,(R u78 Z797 78)⟩,⟨Z948,Z2251,Z948,Z948⟩⟩,⟨⟨Z185,(R u120 Z1221 120),Z2683,Z185⟩,⟨Z546,Z1584,Z3469,Z546⟩,⟨(R (R Z859 u89 89) u113 113),(R (R (R Z2034 u38 38) u39 39) u56 56),Z4000,(R (R Z859 u89 89) u113 113)⟩,⟨Z997,(R u102 (R u78 Z2370 78) 102),Z997,Z997⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154),(R u120 (R u102 Z2791 102) 120),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨Z705,(R Z1653 u94 94),Z3632,Z705⟩,⟨Z883,(R (R (R Z2140 u10 10) u58 58) u170 170),Z4106,Z883⟩,⟨(R (R Z1072 u69 69) u117 117),Z2439,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩⟩,⟨⟨(R (R Z410 u10 10) u137 137),(R (R Z1391 u89 89) u123 123),(R u57 Z2927 57),(R (R Z410 u10 10) u137 137)⟩,⟨Z765,(R Z1762 u97 97),Z3742,Z765⟩,⟨Z909,Z2227,Z909,Z909⟩,⟨(R Z1126 u94 94),(R (R Z2563 u58 58) u178 178),(R Z1126 u94 94),(R Z1126 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1196,Z2651,(R u65 Z71 65)⟩,⟨Z499,Z1553,Z3372,Z499⟩,⟨Z801,(R u37 Z1885 37),Z3948,Z801⟩,⟨Z958,Z2264,Z958,Z958⟩⟩,⟨⟨(R Z189 u67 67),Z1225,(R u120 Z2692 120),(R Z189 u67 67)⟩,⟨(R (R (R Z572 u10 10) u28 28) u140 140),Z1606,Z3501,(R (R (R Z572 u10 10) u28 28) u140 140)⟩,⟨Z868,(R u120 Z2056 120),Z4017,Z868⟩,⟨Z1005,(R u63 Z2385 63),Z1005,Z1005⟩⟩,⟨⟨(R u7 Z340 7),Z1341,Z2806,(R u7 Z340 7)⟩,⟨(R u7 Z720 7),Z1657,Z3651,(R u7 Z720 7)⟩,⟨Z892,Z2183,Z4132,Z892⟩,⟨Z1081,(R (R Z2461 u64 64) u176 176),Z1081,Z1081⟩⟩,⟨⟨(R u78 (R u74 Z472 74) 78),Z1422,(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R u78 (R u74 Z472 74) 78)⟩,⟨Z777,(R (R (R Z1788 u3 3) u33 33) u39 39),Z3752,Z777⟩,⟨Z919,(R u60 Z2233 60),Z919,Z919⟩,⟨(R u7 Z1135 7),(R (R Z2589 u113 113) u122 122),(R u7 Z1135 7),(R u7 Z1135 7)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2480437 ok2480437)
