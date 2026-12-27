import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2479626 : Store4 := (node (node (node (node (node (lf 1204357) (lf 549473243426676762) (lf 7584161865) (lf 116560715481146)) (node (lf 1269787) (lf 125908377247941) (lf 1144046262788374758) (lf 1269787)) (node (lf 95119098552453) (lf 7919558738) (lf 3285391) (lf 95119098552453)) (node (lf 1450033) (lf 140202833862875) (lf 138548666662936) (lf 1450033))) (node (node (lf 110511187435657) (lf 35738221912093) (lf 1080992018976014504) (lf 139650862661696)) (node (lf 121506840682637) (lf 128107668971721) (lf 67078128943186) (lf 121506840682637)) (node (lf 127005875314855) (lf 123709622395033) (lf 3178821) (lf 127005875314855)) (node (lf 132504104607917) (lf 15101304993) (lf 98967321215016) (lf 132504104607917))) (node (node (lf 14026940553) (lf 106115691405471) (lf 68727060930605) (lf 123159664394326)) (node (lf 53330676293661) (lf 14027432133) (lf 8523833403) (lf 53330676293661)) (node (lf 128104447385737) (lf 68725718605853) (lf 3252619) (lf 128104447385737)) (node (lf 33538661720085) (lf 129757943210148) (lf 105564659515436) (lf 33538661720085))) (node (node (lf 819742003801809042) (lf 12953575601) (lf 139104127590605) (lf 138553901154406)) (node (lf 11476967587) (lf 6107603027) (lf 17114833137) (lf 11476967587)) (node (lf 26941055131685) (lf 139103322218709) (lf 1884262) (lf 26941055131685)) (node (lf 106115288719541) (lf 130857387475110) (lf 131953475846196) (lf 106115288719541)))) (node (node (node (lf 11074084997) (lf 35738222026805) (lf 132506789404901) (lf 126456320278586)) (node (lf 102814874558611) (lf 1026932878649892996) (lf 62129722499121) (lf 102814874558611)) (node (lf 125905424130181) (lf 122060287959190) (lf 3326241) (lf 125905424130181)) (node (lf 62126769446953) (lf 140202699579551) (lf 100066027552796) (lf 62126769446953))) (node (node (lf 900803498022609028) (lf 68723570810925) (lf 4501501009324950700074) (lf 125357748158536)) (node (lf 120956816408716) (lf 8560262142083443769480) (lf 974903) (lf 120956816408716)) (node (lf 1035927981531652258) (lf 1008925627771322520) (lf 3244363) (lf 1035927981531652258)) (node (lf 132503030800529) (lf 7181475939) (lf 109962437656616) (lf 132503030800529))) (node (node (lf 29139004497941) (lf 140200686117039) (lf 110016382146554406048989228) (lf 138552827412566)) (node (lf 106113677910173) (lf 13758931085) (lf 68727664902204) (lf 106113677910173)) (node (lf 8560118009301034123400) (lf 68725987057693) (lf 1277980) (lf 8560118009301034123400)) (node (lf 32988905898004) (lf 1062977070777794724) (lf 125355869110316) (lf 32988905898004))) (node (node (lf 204820) (lf 869299194036617376) (lf 8855504637150434525356) (lf 139654889193596)) (node (lf 55528357437477) (lf 50583239802948) (lf 17114734785) (lf 55528357437477)) (node (lf 59927477723173) (lf 139103053717709) (lf 92369177608216) (lf 59927477723173)) (node (lf 106115288719513) (lf 57731273498697) (lf 105565330604086) (lf 106115288719513)))) (node (node (node (lf 13221798021) (lf 33539064504365) (lf 132506789404841) (lf 109964048269376)) (node (lf 1286173) (lf 15436792007) (lf 508966138500743216) (lf 1286173)) (node (lf 125906229436549) (lf 123709622509781) (lf 3211569) (lf 125906229436549)) (node (lf 106114751783085) (lf 53332690051105) (lf 116558702215196) (lf 106114751783085))) (node (node (lf 112711552966797) (lf 95509714830349899919622172) (lf 1941613) (lf 139651399532616)) (node (lf 14966595743) (lf 1925325) (lf 7986798679) (lf 14966595743)) (node (lf 6979657764) (lf 14967087323) (lf 3277149) (lf 6979657764)) (node (lf 1482899) (lf 59930162520101) (lf 125355600674856) (lf 1482899))) (node (node (lf 1243039678521868309) (lf 140200551866527) (lf 130307900350637) (lf 131956428636256)) (node (lf 106113677893785) (lf 62128917192781) (lf 2089087) (lf 106113677893785)) (node (lf 102816082665643) (lf 105180088500219139439820828) (lf 1490998) (lf 102816082665643)) (node (lf 7919353911) (lf 64878166204514) (lf 100067638165556) (lf 7919353911))) (node (node (lf 119307817394327) (lf 1459212463857270853) (lf 1648379043718709350) (lf 119307817394327)) (node (lf 1315106069726691365) (lf 121510599237829) (lf 16980385985) (lf 1315106069726691365)) (node (lf 1062946280693907620) (lf 9298167940976811344076) (lf 102264782405656) (lf 1062946280693907620)) (node (lf 101716973658265) (lf 7047274569) (lf 123157516910646) (lf 101716973658265)))) (node (node (node (lf 92919001325701) (lf 68723570860061) (lf 128108474212521) (lf 125357211287616)) (node (lf 51131384569877) (lf 6979977289) (lf 974931) (lf 51131384569877)) (node (lf 100616656707747) (lf 119311441666201) (lf 3244349) (lf 100616656707747)) (node (lf 106114751766697) (lf 53332622934048) (lf 131951865233436) (lf 106114751766697))) (node (node (lf 11678236816) (lf 69823350956087) (lf 68726792478765) (lf 126458065109076)) (node (lf 14966841503) (lf 7315529805) (lf 8389615707) (lf 14966841503)) (node (lf 92919941079177) (lf 1810525) (lf 3309933) (lf 92919941079177)) (node (lf 1532067) (lf 486445941139456036) (lf 139649252048936) (lf 1532067))) (node (node (lf 118208171548823) (lf 35738289143856) (lf 132507057823917) (lf 131956697071716)) (node (lf 106113677861009) (lf 132505178546321) (lf 572024230268092478) (lf 106113677861009)) (node (lf 129205167038635) (lf 139103053766869) (lf 1736788) (lf 129205167038635)) (node (lf 12819292311) (lf 130857454854310) (lf 116560312827956) (lf 12819292311))) (node (node (lf 972878685320454294) (lf 125907840344261) (lf 140203907735783) (lf 972878685320454294)) (node (lf 99517413499043) (lf 14765695172) (lf 139654889996480) (lf 99517413499043)) (node (lf 11879702695) (lf 1826911) (lf 117657945423896) (lf 11879702695)) (node (lf 833265998702641304) (lf 62129454227497) (lf 138550679928886) (lf 833265998702641304))))) (node (node (node (node (lf 1335429) (lf 105015911211163) (lf 7584161833) (lf 117660227125306)) (node (lf 87421711769747) (lf 117111747289221) (lf 1144046262788374702) (lf 87421711769747)) (node (lf 125905692598437) (lf 7919616087) (lf 3350935) (lf 125905692598437)) (node (lf 35737416605737) (lf 140202833862871) (lf 139648178307096) (lf 35737416605737))) (node (node (lf 110512261177481) (lf 68723839311917) (lf 1925227) (lf 116561655005256)) (node (lf 87971467575436) (lf 8560262142083443769540) (lf 1040503) (lf 87971467575436)) (node (lf 127005875298467) (lf 1008925627905638600) (lf 3227973) (lf 127005875298467)) (node (lf 132503030833297) (lf 15101272225) (lf 100066832859176) (lf 132503030833297))) (node (node (lf 11879587985) (lf 106115691372719) (lf 68726792429645) (lf 125358687682646)) (node (lf 53330676293657) (lf 14832771277) (lf 2072701) (lf 53330676293657)) (node (lf 6789194545579406164104) (lf 68725987057749) (lf 3187075) (lf 6789194545579406164104)) (node (lf 4026966052) (lf 1062977070777794724) (lf 109962706092076) (lf 4026966052))) (node (node (lf 963870386419851410) (lf 12953575585) (lf 139104127590573) (lf 139653412798566)) (node (lf 1351843) (lf 1744981) (lf 17114833121) (lf 1351843)) (node (lf 33538393350181) (lf 123709890928797) (lf 1966192) (lf 33538393350181)) (node (lf 101717107974313) (lf 1908841) (lf 138550545711156) (lf 101717107974313)))) (node (node (node (lf 13221568645) (lf 35738222026797) (lf 128108608659657) (lf 131953878499386)) (node (lf 120407060603027) (lf 127008023060679) (lf 508967238281003088) (lf 120407060603027)) (node (lf 99517413499013) (lf 118761685827734) (lf 3178789) (lf 99517413499013)) (node (lf 1369155862660481064) (lf 1008928926708973726) (lf 102265050841116) (lf 1369155862660481064))) (node (node (lf 900812294115631236) (lf 68723570810909) (lf 16040960235) (lf 126457259802696)) (node (lf 120957017759884) (lf 8560262142083443753096) (lf 8523800679) (lf 120957017759884)) (node (lf 1384489) (lf 1794139) (lf 3260747) (lf 1384489)) (node (lf 1499317) (lf 7181492323) (lf 116559507521576) (lf 1499317))) (node (node (lf 46731190542357) (lf 140200686117023) (lf 132507057873125) (lf 139652339056726)) (node (lf 106113677910169) (lf 15906611405) (lf 68727664771132) (lf 106113677910169)) (node (lf 8560118009301034107016) (lf 68725718556749) (lf 1376296) (lf 8560118009301034107016)) (node (lf 32988905898004) (lf 1892455) (lf 131952938975276) (lf 32988905898004))) (node (node (lf 262169) (lf 1613893) (lf 1957999) (lf 262169)) (node (lf 55528894308389) (lf 50583239802900) (lf 17114603713) (lf 55528894308389)) (node (lf 97318390292621) (lf 121510330736797) (lf 94568200896536) (lf 97318390292621)) (node (lf 101717107875993) (lf 7584161895) (lf 109963377180726) (lf 101717107875993)))) (node (node (node (lf 882795696314450053) (lf 33539064504349) (lf 128108608430249) (lf 116561118134336)) (node (lf 33537319477269) (lf 1646665) (lf 16175177961) (lf 33537319477269)) (node (lf 6641602578041397330052) (lf 119311441764553) (lf 3260721) (lf 6641602578041397330052)) (node (lf 132503030849709) (lf 53332689952801) (lf 117658213859356) (lf 132503030849709))) (node (node (lf 918828891648401540) (lf 1564735) (lf 62129722712165) (lf 117661971955796)) (node (lf 10671579287) (lf 1925339) (lf 7986798647) (lf 10671579287)) (node (lf 6979715113) (lf 14832853147) (lf 3211615) (lf 6979715113)) (node (lf 1532087) (lf 59930430971941) (lf 126455112319016) (lf 1532087))) (node (node (lf 100615582834835) (lf 140200551833775) (lf 139104127639725) (lf 138553498501216)) (node (lf 123705863938201) (lf 62128917192777) (lf 572024230805094494) (lf 123705863938201)) (node (lf 129204361732267) (lf 105181121531399715726917660) (lf 1523770) (lf 129204361732267)) (node (lf 7919353911) (lf 64878568865895) (lf 102266661453876) (lf 7919353911))) (node (node (lf 119309428072601) (lf 1459221259950293061) (lf 1648386740300103782) (lf 119309428072601)) (node (lf 95119098552483) (lf 120960776315076) (lf 16175079617) (lf 95119098552483)) (node (lf 1062946280693907596) (lf 9298167940976811344028) (lf 105563317338136) (lf 1062946280693907596)) (node (lf 106115288604825) (lf 7047274537) (lf 125356540198966) (lf 106115288604825)))) (node (node (node (lf 110511187370117) (lf 35738221977645) (lf 132506789159081) (lf 126456722931776)) (node (lf 88521223397517) (lf 128106595147973) (lf 1007715) (lf 88521223397517)) (node (lf 127004935774371) (lf 123709622493385) (lf 3277117) (lf 127004935774371)) (node (lf 97318390276241) (lf 53332622835744) (lf 138548935098396) (lf 97318390276241))) (node (node (lf 10805715085) (lf 69823216705591) (lf 68727060930661) (lf 131955623329876)) (node (lf 1318945) (lf 6241755205) (lf 8389615675) (lf 1318945)) (node (lf 128104447402149) (lf 53332555817045) (lf 3162479) (lf 128104447402149)) (node (lf 1532051) (lf 468429893160960036) (lf 98967589650476) (lf 1532051))) (node (node (lf 118209782161559) (lf 35738289143840) (lf 139104396091597) (lf 138553766936676)) (node (lf 123705863905425) (lf 132506252353681) (lf 572022031244836926) (lf 123705863905425)) (node (lf 1053944578930204834) (lf 121510733455517) (lf 1753174) (lf 1053944578930204834)) (node (lf 12282290327) (lf 1071984270166769830) (lf 117659824472116) (lf 12282290327))) (node (node (lf 972878684850667656) (lf 125908377215173) (lf 132507192058031) (lf 972878684850667656)) (node (lf 125905692565667) (lf 120960776315076) (lf 139654084690112) (lf 125905692565667)) (node (lf 12819243183) (lf 69825498701911) (lf 123155503644696) (lf 12819243183)) (node (lf 864792845495894168) (lf 7047258185) (lf 139650191573046) (lf 864792845495894168))))) (node (node (node (node (lf 1335443) (lf 12550758555) (lf 62129453998121) (lf 123157785346106)) (node (lf 102815008792731) (lf 125908377182341) (lf 1974385) (lf 102815008792731)) (node (lf 99517145063557) (lf 122060287959238) (lf 3227925) (lf 99517145063557)) (node (lf 62125695672361) (lf 123710025162911) (lf 92369446043676) (lf 62125695672361))) (node (node (lf 110512261243017) (lf 68723839311901) (lf 7449976939) (lf 117661166649416)) (node (lf 120957017759898) (lf 7969930299079227113608) (lf 974951) (lf 120957017759898)) (node (lf 127005875364007) (lf 1008925627905638552) (lf 3162443) (lf 127005875364007)) (node (lf 106114751733905) (lf 8302034753247350751392) (lf 102265856147496) (lf 106114751733905))) (node (node (lf 7674638256168252833928) (lf 106115691372703) (lf 68726792429613) (lf 126458199326806)) (node (lf 1297089471455658008) (lf 14832738501) (lf 68727732019261) (lf 1297089471455658008)) (node (lf 8560118009301034123428) (lf 53332555767837) (lf 3219847) (lf 8560118009301034123428)) (node (lf 4026966036) (lf 127558718357668) (lf 116559775957036) (lf 4026966036))) (node (node (lf 1253401) (lf 12953526449) (lf 130307497500845) (lf 138554572243056)) (node (lf 1351717) (lf 46734814781461) (lf 17114833089) (lf 1351717)) (node (lf 59926672416805) (lf 123709890863261) (lf 2064508) (lf 59926672416805)) (node (lf 101717107974297) (lf 62129454243941) (lf 139650057355316) (lf 101717107974297)))) (node (node (node (lf 11074117765) (lf 35738222026781) (lf 128108608659625) (lf 138550948364346)) (node (lf 120409073885339) (lf 14362935495) (lf 508967238281003056) (lf 120409073885339)) (node (lf 125906229502117) (lf 999917878962077846) (lf 3227941) (lf 125906229502117)) (node (lf 1369155863667154988) (lf 1144037465621479582) (lf 105563585773596) (lf 1369155863667154988))) (node (node (lf 95118293082253) (lf 68723570745373) (lf 15906726059) (lf 131954818023496)) (node (lf 10805829787) (lf 181426532859980) (lf 8523800663) (lf 10805829787)) (node (lf 3221561380) (lf 6376104027) (lf 3293515) (lf 3221561380)) (node (lf 1532085) (lf 1876069) (lf 117659019165736) (lf 1532085))) (node (node (lf 46732801155093) (lf 140200551866551) (lf 132507057873069) (lf 125359358771296)) (node (lf 123705863954585) (lf 14832738445) (lf 68726725247036) (lf 123705863954585)) (node (lf 163831125213227) (lf 68725718556701) (lf 1409068) (lf 163831125213227)) (node (lf 12349513892) (lf 531485236149411938) (lf 138550008840236) (lf 12349513892))) (node (node (lf 2147688468) (lf 55531042054213) (lf 69826572574827) (lf 2147688468)) (node (lf 55528894341157) (lf 46734747664404) (lf 16980517089) (lf 55528894341157)) (node (lf 130304007577771) (lf 139103053717661) (lf 98966247473176) (lf 130304007577771)) (node (lf 106115288703145) (lf 62129454243913) (lf 116560447045686) (lf 106115288703145)))) (node (node (node (lf 84122371432581) (lf 68723570860085) (lf 132506789388489) (lf 117660629778496)) (node (lf 51129505521685) (lf 57179973951556) (lf 1007735) (lf 51129505521685)) (node (lf 8412526040113757855906) (lf 119311441764505) (lf 3326257) (lf 8412526040113757855906)) (node (lf 106114751783081) (lf 53332555735073) (lf 123155772080156) (lf 106114751783081))) (node (node (lf 1433745) (lf 35738356244535) (lf 68727060930667) (lf 123159530176596)) (node (lf 14966579355) (lf 15705260236) (lf 8523849851) (lf 14966579355)) (node (lf 57177826205732) (lf 14967070875) (lf 3318163) (lf 57177826205732)) (node (lf 1499299) (lf 59930162274341) (lf 131952670539816) (lf 1499299))) (node (node (lf 118207768879251) (lf 140200551833759) (lf 139104396091621) (lf 139653010145376)) (node (lf 106113677893777) (lf 132506252353737) (lf 572024230805094462) (lf 106113677893777)) (node (lf 102815948431523) (lf 123709890978005) (lf 1572928) (lf 102815948431523)) (node (lf 966711) (lf 131407277777063) (lf 105565196386356) (lf 966711))) (node (node (lf 828750302635278472) (lf 1459221260487196741) (lf 132507192090855) (lf 828750302635278472)) (node (lf 99517145063587) (lf 14765719765) (lf 139654890127584) (lf 99517145063587)) (node (lf 1062944631225090188) (lf 9298154428528259072156) (lf 109961363914776) (lf 1062944631225090188)) (node (lf 864792845495992488) (lf 7584161893) (lf 126456051843126) (lf 864792845495992488)))) (node (node (node (lf 110512261111941) (lf 35738221977629) (lf 1080992019110461640) (lf 131954281152576)) (node (lf 121506840682651) (lf 110514274869385) (lf 1007699) (lf 121506840682651)) (node (lf 100617059377319) (lf 123709622493337) (lf 3326269) (lf 100617059377319)) (node (lf 132503030833321) (lf 53332488618016) (lf 139648446742556) (lf 132503030833321))) (node (node (lf 10805715081) (lf 106115691405495) (lf 62129722662957) (lf 138552693194836)) (node (lf 35736342732825) (lf 7315497029) (lf 8523833451) (lf 35736342732825)) (node (lf 97318121824393) (lf 68725987057755) (lf 3211631) (lf 97318121824393)) (node (lf 837769598329962642) (lf 486445941139210276) (lf 100067101294636) (lf 837769598329962642))) (node (node (lf 118209782145171) (lf 35738154827808) (lf 139104396091565) (lf 139653278580836)) (node (lf 123708011454617) (lf 1080987069898653840) (lf 17114718399) (lf 123708011454617)) (node (lf 1053944579064422562) (lf 139103053766813) (lf 1835104) (lf 1053944579064422562)) (node (lf 105015642742935) (lf 127558852591782) (lf 125356405981236) (lf 105015642742935))) (node (node (lf 7969822190145161576584) (lf 117111478853765) (lf 140203773485287) (lf 7969822190145161576584)) (node (lf 125906229436579) (lf 1761367) (lf 138554573062336) (lf 125906229436579)) (node (lf 16040452263) (lf 69825364451415) (lf 125354526933016) (lf 16040452263)) (node (lf 1531963) (lf 7047258153) (lf 105565599039546) (lf 1531963))))) (node (node (node (node (lf 10872832132) (lf 104466155389082) (lf 7047028777) (lf 125356808634426)) (node (lf 120407194837147) (lf 954875284611965060) (lf 62129856946225) (lf 120407194837147)) (node (lf 125906229469349) (lf 999917878962077846) (lf 3277089) (lf 125906229469349)) (node (lf 62126769446957) (lf 140202699612375) (lf 98966515908636) (lf 62126769446957))) (node (node (lf 756688309946753156) (lf 33538661785629) (lf 7449960547) (lf 123158724870216)) (node (lf 990879889489084556) (lf 8560262138234951729288) (lf 974935) (lf 990879889489084556)) (node (lf 1035923583082487970) (lf 1008925627905540248) (lf 3195211) (lf 1035923583082487970)) (node (lf 132504104607913) (lf 6913040483) (lf 105564391079976) (lf 132504104607913))) (node (node (lf 10403111059) (lf 140200686117047) (lf 68726792233005) (lf 131955757547606)) (node (lf 88521357631641) (lf 15906480325) (lf 68727664902236) (lf 88521357631641)) (node (lf 8560118005452542083208) (lf 68725987057741) (lf 1245208) (lf 8560118005452542083208)) (node (lf 3557064724) (lf 129757741613220) (lf 117659287601196) (lf 3557064724))) (node (node (lf 2147688468) (lf 12953460897) (lf 139104127393965) (lf 139654083887216)) (node (lf 29140078370853) (lf 51132995510293) (lf 17114734817) (lf 29140078370853)) (node (lf 59927477755949) (lf 139103322218653) (lf 2080894) (lf 59927477755949)) (node (lf 106115288719529) (lf 7047274597) (lf 102266795671606) (lf 106115288719529)))) (node (node (node (lf 13221601413) (lf 68723839311931) (lf 132506789404873) (lf 139650460008506)) (node (lf 981886983952621714) (lf 15436677319) (lf 508967238012370992) (lf 981886983952621714)) (node (lf 125905692565637) (lf 122060220711062) (lf 3260715) (lf 125905692565637)) (node (lf 97318524526761) (lf 1843297) (lf 109961632350236) (lf 97318524526761))) (node (node (lf 95118293049477) (lf 95507501207548606221221916) (lf 130857723322538) (lf 138551887888456)) (node (lf 12819112095) (lf 1794253) (lf 8523800631) (lf 12819112095)) (node (lf 57177826205732) (lf 6241869907) (lf 3342667) (lf 57177826205732)) (node (lf 1482915) (lf 59930162520133) (lf 123156577386536) (lf 1482915))) (node (node (lf 46732801187861) (lf 140200551866543) (lf 139104127639781) (lf 126458870415456)) (node (lf 88521223381137) (lf 1712209) (lf 16980476124) (lf 88521223381137)) (node (lf 96218878664867) (lf 68725718491165) (lf 1474612) (lf 96218878664867)) (node (lf 1499191) (lf 531485236149411938) (lf 139649520484396) (lf 1499191))) (node (node (lf 88520954929289) (lf 55531042086981) (lf 69826572574823) (lf 88520954929289)) (node (lf 1315079681447624741) (lf 50583239688212) (lf 16980517057) (lf 1315079681447624741)) (node (lf 792728653582860428) (lf 139103053652125) (lf 100065759117336) (lf 792728653582860428)) (node (lf 106115288703129) (lf 62129454243881) (lf 117659958689846) (lf 106115288703129)))) (node (node (node (lf 92918464454789) (lf 68723570860077) (lf 132506789388457) (lf 123158187999296)) (node (lf 51131384602653) (lf 6979919940) (lf 974947) (lf 51131384602653)) (node (lf 8412526040113757855876) (lf 123709622509721) (lf 3195197) (lf 8412526040113757855876)) (node (lf 132503030849705) (lf 53332622934096) (lf 125354795368476) (lf 132503030849705))) (node (node (lf 1433759) (lf 69823350956091) (lf 68726792478821) (lf 125358553464916)) (node (lf 14966579351) (lf 6241787981) (lf 8389615723) (lf 14966579351)) (node (lf 97318121824421) (lf 122060556427418) (lf 3244397) (lf 97318121824421)) (node (lf 1499283) (lf 486445941139456068) (lf 138549740404776) (lf 1499283))) (node (node (lf 100615985504407) (lf 1581121) (lf 132507057823949) (lf 126459138850916)) (node (lf 123708011454621) (lf 123709085524113) (lf 572024230804963390) (lf 123708011454621)) (node (lf 129204227498147) (lf 123709890977949) (lf 1638472) (lf 129204227498147)) (node (lf 7919353911) (lf 130857454854342) (lf 109963242962996) (lf 7919353911))) (node (node (lf 972865490711134344) (lf 117111747322053) (lf 140203907735787) (lf 972865490711134344)) (node (lf 125905424130211) (lf 14497259716) (lf 139654890127552) (lf 125905424130211)) (node (lf 1062946280693858444) (lf 9298167940976408625308) (lf 116558433779736) (lf 1062946280693858444)) (node (lf 864792845495992472) (lf 62129454227529) (lf 131953610063926) (lf 864792845495992472)))) (node (node (node (lf 92919001391241) (lf 68723839311925) (lf 1080992019110461608) (lf 138551351017536)) (node (lf 121506572230797) (lf 128106595147913) (lf 811091) (lf 121506572230797)) (node (lf 127005338443943) (lf 119311307448473) (lf 3350935) (lf 127005338443943)) (node (lf 106114751766673) (lf 15101305041) (lf 94569274638376) (lf 106114751766673))) (node (node (lf 11879456905) (lf 106115691405487) (lf 68727060930637) (lf 139652204838996)) (node (lf 53328528777241) (lf 7315628109) (lf 8523833435) (lf 53328528777241)) (node (lf 97318121808009) (lf 68725718605909) (lf 3285391) (lf 97318121808009)) (node (lf 1482805) (lf 129757943210180) (lf 102266124582956) (lf 1482805))) (node (node (lf 118209782210711) (lf 12953575609) (lf 132507057627309) (lf 131956831289446)) (node (lf 11208532131) (lf 5839167571) (lf 140203706269886) (lf 11208532131)) (node (lf 1417261) (lf 123709890928845) (lf 1867876) (lf 1417261)) (node (lf 855785096552431766) (lf 1071984270166769830) (lf 126455917625396) (lf 855785096552431766))) (node (node (lf 972878685320454280) (lf 125907571875973) (lf 140203773452463) (lf 972878685320454280)) (node (lf 99517413531813) (lf 64877494984786) (lf 3187075) (lf 99517413531813)) (node (lf 8781505959783715651750) (lf 1576312652513886294) (lf 131951596797976) (lf 8781505959783715651750)) (node (lf 549473243426676778) (lf 57731139051561) (lf 109963645616186) (lf 549473243426676778))))))
set_option maxRecDepth 524288 in
private def p2479626 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ede3ca874989461d223cac76f0a6f07442f343af8fb60ebc19c876f0b7e006c36943af89e61f6c010802509860b8c3de8065090a0a4c19c81a1059a13a43e383af0f6e109e3b786050bce16943078609096a1e5c1f984c7098a04c4218860701ca070420a879505dd0ebe3b7860f0a6e180c25a84d305be131c2508427075d1f6e3ed83770b791f6e27984c305c61ef40d0837305b20b3403284e90f8e1f6619c87d78ede1f560ea85e6859b0dcc3d582cd0fa70b2c1b847b7881e1eda373c6050bce131430342cd86e61eac1b882cd01461b9c0b947ab86661e240514685894e12a42f745378c0a183c1bd860285b30b643424375808a0b340168374875f0b7c3d584a1057a0ebc22482730a4614da3e8c5890f9308ac3c247c181d61be23d5c2df05d11e5613583c88f1300bc36944c589521e2426281c705de0bac1da849d098d1e2626687a3076a070a262c1c105ca1e2417484c5075e1282172c49f05ca0eea1e1c10307851dde3bb87950f56155419c87c90f811f3e00583c48f9308a43cb47c18f820ce43e486308f9b007c3e5c7b504d11f2611487a304d609b432e84cd0d0e1c5421885b901ca105c1e447c78946129c25485830c9617ec3de87c586321f0e0f487228f8308a419c84cb099a12d422285830cba105434385b903e600940d3870502951efe16f87b88f7b034406e83728f571ddc11483390f561e5c33347bb87d6100431547b786320a2c3db837106620c12331c4a30cc51ee61bd82fe8f6f0b1416182a28f570ce411487aa8f6b091412180388d171a2c20383f10b651a2e34585a88d77069435d47b384a6095401c47b180b601f23d6c01f00fd1ea602787528897112c1e0477784520ce43cc87a90f5a13a42d3841703861e8c072826b0eee0f223d7c7990a951eb63d484e904521a0c30c47ab888213323d4c33904521e9e26687a58882158a3d1c4cb093a0ba23d0c2df06011e7e00f80388f3b0b4c248479b8212001a3ccc0e70e290dde25481d486e70ddc15783728e2300743884797896a132a3cac2290ef51e4e079815502dd1e4604480a48f1f12d426b478d805a033c05545238a82148a3c5c02502911e261a187690e57133426381c10e551e1e23c83d68d7f079c35f4785809e07123c1c36d05f11e0625d877f8692132a3bec1ed039914be29782ac8ef701340e2477981d60fe409a4777886213323bac431099d1dce10481c48ee30c4c17a476f842a1b0a3b6c20f0ced1dae01282a68ed30d0c1754767893a0baa3b2c0eb038d1d8e10a81c48ec3067c3afc19100711d760c3825c8eb7060c12e475984d60a5a3abc0c104b91d5624f83b88ea70b7c175475188120f023a7c04b0e711d36169839c8e9708343a34749895217ea294c52905591d1e05e825a8e8b0e9c1db474380b60c2a3a0c26d07ee0ef239fc0c300cd1cee02783450e751cf61dd849f05d91cee13682ee8e7302fc036473781a202aa331c4a50cc51cd602682ec8e6701bc0a1473184160962295c5310a030ab4280852a8e5f00c40bb472d84fe0f12395c49b07711ca610886868e4f05640ba47258e1204240a383c1078a0b1c00582868d73042435c472380b601e2390c4050e3f0b4c14c471d8516102c1ee471b881a051238cc3b90936132238bc35905f1045e02681ca822b045400181168e2b08a40e1471388761322388c109028d1c3e02180388e1b043c07d80068e1709ec20583c485030a0415a470982120a141e2470780ae00e2382c0e503851c0e0cb80388e03112c1df46ff898e127425c84b705d2149615682730a4a150c29044ff89fe149415646fd80b61b1a26cc46f06f6136237dc20903851be61d383b88def0a44209828c8deb12d426446f3816a0cd41c646f185be0bfa26dc0c70071136626d849509b1074e257823b03a51b8e19086e28dcf054437346ef84f60efa376c46f09151bae29382ac84a3082c306424f849e094401c46e9836a1a62373c08500711b961b682f48dc7034c03b46e1811a0ad2281c5030a5d090611f82408dbf0dec26b46dd843608242df46db8492092c01c40df8292037c0a546d986860e7236bc11d00711b5610f85808da706ec368c1b9000d1b3e23183c08d9b11541e046cb81fe06740a546c98242051a363c28b06151b1625a844509911b0e25d84ca8d830e9c1f383ba8483090401c46bf823a05ee12181de815f05ec05780388d7b065408e81488d77065401c46b981ee001a35bc28b07b91ad635a8199033a187235ac5c1034e172a359c31f00f51ac627186168a1f14fc28746af83de07c42d346ad889e1a52355c5450a4d1aa613582f68d4f0d8c17a46a586c20bd2351c34501820e62088c1cd03620442350c40d07b11a7e14280068d3b06c4059c1af000d0186059804700c11a6e05e825c822303f408880068d3306dc003469786da133a34ac46105691a4e1b2835705691a4621884c88d1b0f1434683c08d1f0d34265468d858e0a1a345c3f30c5512ce25981d48d1307c40e640cb8196036401c468781ce070a342c02d00891a0e07681c2879f126c1e74681874e0f3a33fc459021a0f0233ec0eb038503860bb817301c2057233dc0c304b519e61ac8369056919de25d84c88407080c0b9467581ea04140034673882204840a4467186ba0dbc15a466f84f60bca336c5f307ea17da335c18704b1) (ReplayFast.packedGroup 6 0x11bc25584d2886710cc1d483b884f309e420583be8eef113c267476b898208dc36f476389821b7a3afc4c1029d1cf613683ba8e6308dc12c472f892210c41df872784d60a5236fc4ad0dbd053e255814e8dff0e9c1e846f987fe09b439e46f7880a04d2375c46708a60ad2373c43d0e811b8e0d880068b0b10c4248454583061cc22a1c2cf055515060c384908a6b11f41eb42cb8c9a0ff42d742c788fa10ba120c19903e609a20cfc2cb058e0be2022c017008906460c8819f048200e404282068a3f161407585968a3b147c28e45158a3e1452284c51f0a110ab629a82ac8a1b150428645058a82141229dc5450dd5145e2a285168a5b150c29d42ad8a5a0ab21e1c40d07851b6e22987268d7b0f9c37c468183ce1af2166c46f0d01020e3e480830a91080e14583d6815f0a2c3b540838d56155400a80af0db21b8c13481e70db613ac10184b50aa608543b184c90386013421880e5059a02ac052872f02e200b401780828dc71ed401680aa8db71b6405785530ede1d8c1a1804d0af51b660d986ab86ee1542349c11f02fd17ee1bf8583855a1aac29941a3802e050a057c555002a02bc0f482690f1a1ed20a7c46f09a902be2aa80af09d615443a481d48107020c0a78038815f02bc2ae4083810e020c15a80070e1a054e0ab8170815f068c057414f82a6053c15a808b000d068e00a81a28a7f0d0c263453d814a0204100453784da0a52293c4bb042a1322057c3430fa5010e02180ae83471e2405541938346064c01c452584d60ba2290c46508a20ad2238c2ad08e2149c2a2853c8a270c8416a83a48a0f144c29f85068a07032401c44238456071200ac4230029131602d8306884f070409a442386720e7e3b783758366154a1b9c6f707b10dc60d985fc86670ce43b742d9896a131a166c56901d615f2101c60f04be160a0fcc04d038d0556075865880c711641e440158eee153400a806302aa080c1bb85eb0ade01340e2822b042a16242f3842703f1097e02687628407055400a83390ae601343e481c50b1a085434985fd038e056417580e50f1212743e3817482ab0054031833902aa0ddc2f587b709860b8c3de87d1040607e634981590f1207e40b78431089a114407285f70e8217ca101c191033e00e412087e083f31a4c0ac878902e5055600a8063067218443e4858d0d26034c3b785fd02b21e240aa81750862113422884c70c3a186424d840104da0eda0aac0e5038e028c044870d0c320fec13680a185ca0ba200ac0150eee153204ec2ad0a06142200ac3390ede00542a9403589be11ac24540158aaa130c1718373002a080c0cf8191007203243f240158aaa005426182e306e606fc01a809d01aa00b413487ab014607e41b880890f260b2c397809f8202001a00ac55509860b8c1b987bd059a1eac016837101460b0c0448375002a0b2c003815502e500d601a824080c71ddc19c82930aaa0b64050806304be0e7c2e5856b009a027c349842305d60bbc24e82e1098e10ec199439f813e0ce40ea856f0d2601340e282150bce071c1cf8427833e064401c8241010a081c0ac8692873f056417580e502e212743e340638a9a018c12fc4eb0e91018e04f83390fae018c0c8819f04be130c17187bd0fc9097e19c823304821e52031c063067213ac0ea8589075e17ea04fc7c90a91018e3ec84c305c61ef412f839f04d207cc16c83210d260564103809f010a0224369816f00121c3400886e3054a0aac031828b083d0ebe1158796861b0a2c186425f86721dbc26182e304be08cc120853684bf0c843de802104be01fa050c7770aaa0b641498339084e02842e5856b009a071c17582ef093a0b8426383b5086a0cce21f852481430ce40508499095215bc02682ea8143130c171837304060ccc1d780c90ebe130c1718373075e028405d820306660a4c10183390ede130c17187db013a0f8c2b8860b0bce1814262804d0db2071c16880e50fbe1bfa1d7c20306660ce43b784c305c60dcc1d781910fca1f52249c4ff0a410ebe101833306721dbc26182e3037e09a40fc87db059a0f8c20c86e68667130c1718373037e03540cf802d0fba0eba101c339006a09043e9403589860b8c1b9803501aa067c01680a306660dc415882cb04060382213c7770a9a130c17185550f7a124c21386db03221f8a3f2c7e100711f8e19c876f09860b8c1b980390aa61f86042820702d6028a3dbc76f0bcd1b6e26182e30aaa109c3de84c305c60b3419c87d28927109c19c86da884f130c17183730f7a067c010802d075f011416183710666028a16cc33905c6130c0df84f306e60ebc24981a105b21edc3ee84c305c6068419c87db0836103c04e84e9084d1f7606a802303f209a23dbc3390f6e1b6a3e9c76f0aa51ede119833909e60ebc24984c305c60dcc0d080d5005a13a43db80a306661f4c10144938ad601340e380e505d60bbc24e826b098e10c41da85c9082a0f2216cc4f3075e130c1718373067206fc0d082d90db61f740fc82690142124a3efc43102ed124e0d082e3098602740d083390fb6124c0bb80e50ede071c02685708fbb130c171837305b2068420d87db89860b8c19c876f013a15c402681c705d60bbc072849d04d6131c21883b50792181a04ec373059a0274064803902a2081a3e3c431098d0b660d080d505b11b6e11982410db6)) (q (ReplayFast.packedGroup 6 0x191443386469253138c2738664924f0624492c4030265248e10f81c49243082448fc1b30c0924763b4861e9237082448cc1b30b49245e07586fa922b17b43c3c1b30c01103e2078786922709f417d481b90361572013c27b08160c4c14582a7054620e401349118bd606d40db88bb000d243e10f8209118224360d9860c9217125420586910ddd242610485a48b87133c3ea84310f3a170a483c407080618b2482c313116d240e10d875a920309dc15a48ff8946159a47ec4950e2523d613588f491f7040c1e248ef81ca23ba47cc0e7030604ba47bc47907b123d619c82fa91e7125443048f18ef618f2477c431078123b60e180eb0abd23ae0c4825c91a312641a188d0918323042fc48e981d610ec1dc48e784d60bea38dc6b90e352396026873e8053103401442618d76098402f81de80531ae438880288eeb1dd41db48e3842a1c4a470c3130cdd0fe61fc83b891bf09fc00348a385660d6442f45cd8fc2173422c8664911b17e42f6836d0b11217e31e88a30b351cd611b888c838f12640268735038e09ac42f48dd84da1cd246dc0c30eb919ae10d866a91b3066404148d7887614fa46ac26b07790d3e21f834f0999234e0f480d104d1234613682e8919f0d24116879690c7060c431488984562222466c0ff0ef9232e075813091930d0c26648c78c6e01342be48c588760b620ebc4a903ad230610f85e882ab16d40aa85e087ef121446083f70b61230e1b686eb8dd6133a460c8c107f2101431448c18cb20ffc31648bf88760ef201dc495099100ce05280a9007600ca34ac7770d2a133a45ec23f040d22ee14282f891730d0c17748718376001a423c33905b11e4606987909067110c415c34709991f9e07c884688eb05642268475085d1f0604683368dbf12b436f43ef87de1f02392c12b0fcd1c4638887248feb0c6437e478184321e020d1c4b91055054e22881528337066c0d147e388aa21c2358c7e30d611f863f087f482a703ec0a9473d864220ca1f4c189025d010619c82e8807b0e9c1f4873c805700f401540278082009a45bc27b05ed22d61698294907f0e9c1f483b887db0fb441f8300834b04844574023834a008a459c46302ed068e08081a29163048435bc4130d6d1c4620c8710915f10341ee41db84661d8a01fc1db061d00a601f8029028d22b602e830e9157022405448a987d21bfa453c88310b11b7e1bd86de914b002c0a143e5887a03b41f248a386d60d6c15a48a185ee0bd41628288913f05140048148802f066c00b889d8202052a40ac8150601226e22086f4913304240a54897896a053a44ac23b0ebd224e21d83e5874e0f941dc4891804a052a011c02302951a9618886a4907b20f40034753869a1d4a447c1b5000d2236104825a807f051401f81469117013c0248576911312d43bf470f8cba18c431f873b0bc902b6056870e87bf104c14583de910f16f407385a2910b1d9c2634883896e10dc264488185a60e5a43fc1f3034a06543da803910fb015c0ef46b380a61aca43dc05b062a0c2a43cc22b10b701240e243418682216a43bc0ed0e2921d610e87848d9307ac36448738032001a438c409077d21be07583bc8cff102433f445b86de116c267415d82ee05bc226815c8a070354281486d836219d2435c49d05fd21a605d806690cf10243c3485590aa1322432c4b708721322431c0c304b9218642984ca90bf03941e241d1847212bc0e8485d867a216e25c84ca90b3132c26482bf067a14a242bc0bb00e9215624d83b690a70ce417a47c188761f02428c849076d213e13582f8909b10d425b84c88ddb0b4c1f686ec90971c342df42cd87ca12ac16648498936131a423c10b000d2116111825890870b4c1cd43cf879e053a420c0e7026920fe24f83cc907b0bdc005807a90770d6417a483984fa0bda39cc0490e711b7e17f849d0dbd1bde0c286f6906f0ad414287168d9b105c36648358bce12ec2fc4703843e083c2e941a983521c0a419c2d5055520c60e6810b01f21b8a417c4ad06f6134a416c4ad05fd20ae19f84ca9053110426447b985be12b43dc4827869a1e5a412c3430f2d208e10b87969043189c1458640903f12ec40ec3430995206e3f68554903312ec10c868e902f0ea41db4815893e0f42409c183026520460d080828ffb1ff42a9480f800e203601780aa8ffb151c3fe88050ab220343bd854e901b08542a7480b841e08542ea453984761352224c4f30ab90ab622482ad0a7120262ae84f30ac514ae0c0848c86a314ac1a84807869610fc263480583561aaa401c1d50aa120060e985f28fff102c1e047fd8a961f9e3f385648ff700bc00347e78fce15623fcc18501d2100c09747f78bc211542ee47e188ba1f823fac5cb08aa17223f8c7f10b751fce0c281890b811f9e2a987e70a8d14c610680c104b50d4e29883528fcf1f9c3db47f1846e15123f3c7e703561fbe0e985508fdb030c03547e78fce1fae2aa87e989ca159a3f3c7dd04ae100c0c481fb0fcb039409741fb839a06ac0fd47e389ca13c432a46b18d6218823f0c4630cb11f7e29182728fbb159c27085628a630bac15d82ec86a7140429883528fb71ef41bf47d98fae1884270861c8faf139427786668fab118c26747d18a660dfa3dec2e1065a0baa3dbc54f0f570134034479588c615323c9c10b03991e3611b84d68f13) (ReplayFast.packedGroup 6 0x192c352801689bb1dec31f405f80be137425488c089bb017c3a483df89c6005a02fc05f049d05b60df816d1016087c2fe416d82da187a127c1bf049e202c10f8370849f187c104890c80bf005c25184e300bd071e0e38207843a08242c5405f8c42082400ec1b30c1d005e47f805f094a12a400b801d0c7217d402681c509ca198410a881a803b12a42a88207002e017c47f802700ca04840f381b709d2093c3bd84a7092a18f4319863b003a1c4c0148636849f23fc2728016840f017c254802711fe129c00b85510242091c0f381b309ca05e402681f704c221a413441f78c92085430141798c7a085430040178952017c00b8635009a07142f889210c2d007638e83df0c6e11e44a04017802e1dec02f8558802f12a425280170c3617d4104881a802f005c00e416d8412183200ec05f003a013424c88e512390076309821f0c79005e254805f11fe009c03281bf093205b400e817903ee17a42f6821d043608242c485bd0bce06e412782070bd6005c20688dd0be5005e00b8870840f093c01681b908260a2c29a80170ce222ac003417980be23fc00e824d040e05b40bc88ff004e048426e83de840f184c1048600803b12a402f802700ca06fc24c820703ee17a42f6821d043608242c485bd0bce06e40dd8007005e040436d86710faa00742f988dd0bd5081e0b6805f018605e44588026838f17f4109858c82f3009c24c88e50c22237430c840d038d05b625385950c29030e30982090f0d00760808413003a005c0a5814702f200e4042820702da133a02fc8ff092a030c02f84a5095217d4315865709ca19840d98609042a1c4c49e462b80be129406188ff127a017c25288ff018612a42fa864f09ca198432281b30c120854482862b092a1eec169894509951dd622783c68c8b1294253864480bf12a43ba80c311fe251c02f855080cf12540e188ef0991017e0138065092a048412388b103ce077c0db81b300be00a435d84e90e7e019c0e184cb01ca0ce40a182f900161ba2033c497042a09a43058607017610ec03381c10771251e47f80c309ca159244fc121113e1ba23bac0c311fe009c24a84a70d0a06cc301885f0c0a190c27288e30c91030e2aa84a50ac212a42a888ff018611e401384110ee924de1da8296923f08cc12d40c38952154401380c3043e12543f686510e26217c3264901882223da3e0c90b051a22ba061c555094a23fc06187c109c219823e0c8ff09521f0427085f88f83009c47f841108f21dd609083d88b2b129c3b48684818712943e080c30b2a1fb432745958952009c24b87ed0be2194c32881210d6e189c20081c5009216541b6878304d6217c3ba864c90bf103438486e88e7f24dc32c83fb0c59030e3e084a9094a23fc10e821b0412223440d891f11fe1f0442f80c30952087410d8209111a009c480873f0382251c4a4c1b30c15251e27e8937092e24e41dd826b0f060be42c783390e9924e60d98606911b0b8c199c5f90bce162444685bd099e119c2298333056924de20083f50c512406104840d0e121ba436985e690bf08740138313126e0a2c20983050a6a0e1c33c890105f519e6171867910bd24de10484a9094a17d440dc1b30c111f0625384a5004e125c34286410c8a1924323812101861da43e0828d0c4a22bc200874d0c860ce417c826b0ee91f0606184a7094a1914013849708260714024859306da1ab432183f50eba171c267843108ce114c1db82b504d61c5a356c27b0dde1c5c3564769841224e228ac52f0a2a062a2d9c28107890cce1c387c0804f128c40d83330b7213ac25183330b72206c49b85b30b56009c2d8876909d216d23b4c4a90b4612543898215123116ce19985af0ed224da013c3331036128c2dc84a50b66129c2d684a90b4613a42da8065004e06cc2d28937066616a42d782d308021dbc4a2c33912871c9c17c49418e2618ea49fc4a70ab50cce199881b09d623fa497c4a3094e192c3a483110e4b06dc0da80070cab0a1417b43338666195402684a90e4a17c40e28215123d1da6026872589321da232ac65506660b8c254881b00ca13942fc81b30e491956199804d094619a432a87650cb9195619984a30caa206c12b892f0c6224ee39087d8925f24bc331451f8a3e070a488c40707fa18a2474c21503850cce19984a90bda01940d987fc866723fc199881b09d2158a302c4a709d2191a199c9370666100c474855e866724dc25489110be206cc0db81b50c0a001c142833305f1244649b88ff122224ea49ec4e90cbd24ee254881b092a13a42fb81b3036e06d43058007042a24a614289290995244625384a51222191439089050c55244649b84a900ca24ec48887210bd5244625487210366244419985fe9277129c013890b0d0a085449cc1b30c0524de47f89370ac916662708598926f139440d493584f6102c3f186ef0c8e1ab41ac88e092671c5c15a492986720be2474c49711d1239e1b687d49037239c2d389290b56013449188e7103623fc27185b69253239c40d88ff094e16b418885a709c616dc10f88f291cf206c47f892911ce1eac309492f8816071a473c4a70c2a0e0c252861b06220c141458611080e01a4024858d06c6239c14b49298f56206c47f89271252087c273892e926319f431b492f894e191c31d892d862223ca494c927103624a447f492b851a))) (q (q (ReplayFast.packedGroup 6 0x1254176803b11fe181438986430c82091c16588290b8e070c26580e506720d24033859302aa034446980a5010e1d82176c03b11fe13a416584a70382091c0f482ed00b61fd4483817b065309a4186c18102650bc618a872485db06cc0fb42cb802e23fc01d84a90ade07042c0824f0af61254274857f0e2615f4163881d0aed0b1e00b84a90ade12540db81b51252001a127c215049d070647f84e50077005c01d893f03820c5c2a341c18aaa157401d81c1058e1a8449f83150d9e1562163c2c7038223b2163c3ad11fe130c0e0893f007612641638315063216540e1868701ca0b2c2e683c70ea209ac31d86b10b950b2e0e180e50aba155c16985250e4e0f1a163c1c10076005c0e1868701ca15ac23187ff078e0ca417887d4838312a428f893f00760b1c18c81c1062a12a416585f30bda18e42f542cb8382082416580eb12710b2e49f803b058e0c640e0831511fe0b2c270857285970b1c49f803b063224441f441c1927e00ec1638319062a082410d84a911fe126435b85950d4e248427981890b860fa419c81c105d50b1e10484a9002e15bc127c1b30ae100ee25486a10076154447f893f0706016c184415585020ad423283c680cf11441e3805f850a1ba201dc4a900ce00ec30c80eb00be070c12785e880bf019c01d861901d6070c033803b0c320ff402f861302aa184413682ec82ab00ec30b80670c3203ac1fe86a1094e185425485e900b623fc24b828b061a0de4207861d0eca0bb41dc82e7072e122409a405f895217a437281b3038d00ee25483330076017c2f888c10da9017e01d8333084e019c09588ff094e1254127805f0596194c326871301d619442c6826d0c4e2084207405f85c6249c0aa861b00bd00ee199842700ce1a8447f84a9092e00ec2f983fd01d61d94027858903861bec1dc821b0bce10c42de82c70ce2133a01dc03b11d9055609588ff037e0a2c0e1840f02a900ee10488ff0fea244449c80eb007613841f4862c8667019c254833311da147e12788c08667109c03386a109520ccc28f867d0be5147e095851f0596193431a80eb0d52163228fc05b0256166428f80c103861b6c07586368db70c241bc82f506720e622ccc6e512610cce261842700ce23fc254821d04360824199821d11fe1c4436d85988e2308740c486db0ef2165a36dc6e50185109e03384a70d0a190c07587690385019e24a8067127e109c30b87110db6207430f46db927e109c30b86a1095217a437e86db0c211c4635084a90bd21bf4308824f0db7128c49d45258862118c3f98490884f019c47f84a9084e17c435b85250dab186c2fc4525825612a424c81c301ca221c23187d5078e0ce429246b7843a086c10488c10b1216f42f384630faa0b1c338442780ce109c2ae86b70d9f186c2b246b789860eb424c892703861a1c07285cd0ea20f1c2e5826b0d6301043ea459589c2241a213c6a100ce24fc127820911fe248437e842709e713844a44427843612640c484030b860ce421382ea80cf12a403385e90e4a184a033c6a111fe12a427985950bda18d435386b10c7a12a42f687f50c461c8403384090c751ac631a87f50c461c84270863a8d4f082448a459591fe12a42ca84a90e4a1a9c47985f88d4f12a447f87250be21b942c486a709c217da353c1890ead165610f821d04360824487888d0dca06cc10344f391fe129c25286330d4e13cc495893512161922279c4a70d4e121427e84030312129c32084f30eae0fa42c980e706da170a279c4a704f6165427985928d4f087c10e821b0c92164c47385c68d4b11441e346a1802e151a0bdc1e9019604940bd467389ba1ba2331c1eb0242077a330c12110fd197e090887f0291195e142864f821e0f1a31cc0eb007518c608186ce854f103418c828b004a1c7436382a70236015446f462b80f201fc02c879e8777033c01c42ed8932125c17681c107750b1e0ac82c68c37125440e41a9835219ca304c121007217d623f83728b2b0db417d409d813a0312091c12307b9163624b83ba8ae718ec32c803b0c590086010803889e708743ab44dd803207ac09081df113e0ffe021807487c3103438843df803201ea130c42508e100ee24b803a80bf125c31e865b0c5e03ac01dc26d07fe0eea013c6d50ae5005e00b803b09d600ec00b80270946017a014c1e7024206dc458802880bf1d240f38663024206cc30784a70c9606dc12b838f092a13cc35882610cce19a438d82150e26197201dc03b002e198c273803b002e198c25284e30cc20f7c32b805f11fa197a1efc03b094a005c33186450706017c1ef877b0c710f7e1888305116e0a3a01dc05f00760f7c254877b0bd90f7e01d874900be005c25484e30bf224b4342403b80be0f7c26e858d004e04841f086b70bea11e4478859500761dec31d403b804e10343048401038600ec07284310eb20f22304c77b0c4517d601380170d42139c47885958b2a12540e28713009a18ea2cac065118e07121f0c4a70b290dce1b983e08b1b13741ef805f004e048400b858d062223cc00b81c506220124353859a8b1b129c2c6864887b71c4c323841108f20f6a2c6c4a70f82190c47e84e70c8d13761ef805f094619a426e84a3094e192c0138121002e1adc318892f0cba0fec0e1893700750f7e1ef858c8b2b1dec319458d8946017c26e84a3094e) (ReplayFast.packedGroup 6 0xb1e16385d2877707ac1cc83bb00ea02ec0638735084e180c11986de877700644474399803e033c03a4161862a06cc12a8600806b058401a83190f7e176c0ff86488723031c1dd403585c60074147832300b600d41bc830e806b00dc0f582e30646016c0da81610366066c0db803506860d141cc859a82c30e440b044278dae077a0b0c01d006e0584171832300b60a3c0f581b7036a06cc1878379006a0d142c380070b16081c00c823710ae096a0b0c2e30646016c1478161036e06d41ccc00703d6006403a80bb019e031c01c811d123e077a12ac4c10f1900d601a839882c3016c0f581b7036a06cc1878007049e1bcc00c802f00ea02a40638160806f06ac01b40b988b2064c0bb40378aaa15742a7856701720c542ac8567006e15940ffc21f104900de01b855482c30d741c640378aba159c01b812780b602e201bc55d0ace00dc05cc3330ab5028e1c38558806f007418a8319051e028c0da81b3061e058415380b903be049c01b838d06ba07fa05cc379046602e426b838d09820d742e987d504a9028e00e8319051e0c5403981b7036a06cc1878161054e1bcc3fd80a287ff08dc2a942a787fe103c11b85d3054e1802207c0c10a62096c0e385d287ff161c153859087d30d740524161849e058200ec1ab00390f86112882686670dec1814067841e207a021c3450f51007600e86170c42019c0218615036617f42608332808707ac090805b062a0c640db8663036a184c308800705da006426e861900ea1044021861d0286039408086e70b81007600e855c87b708341cbc1b30ba50076033801d0bca0e5c2ed837b01850e5e0f5805b062a0c640db81b50bb2175c00382ed09ba17741f1841104da22d42f040c390d60cca00ec067003a159c06183938366156c3b5855286670dec09084d308d60dca061c1eb00b606dc33181b50466096c01ac0bb10e601d200ec209003a019c1c9833301860c7c146803509f50cce1718323004a104c19986c902021ba21c9c1eb0242016c0db8663036606d41278007020200641ff814280cf15542ae8067063e15641c8c319070f1e842ad433384361ee42e341c1869208943cb406780ce06cc19985e50ba607042c34333854e159c2ac831505970b2c06087350aa50b2e2c9876b0b15070611b853080771f540e082c500750a9e43a854880cf019c15381b303360ccc16585e48667159c2ac831505cb0b943cb8553046e1cd41c8878e85cb19243b5860c8583141402842a780ce0b042f285b90c7e06cc30782090e520a9a160c06703660b04165c5d30bb20c54163c76b0bb50b060d98067058216ac2d283150ed616b2160c1b300ce094c2ac82a70e52154a153c36d099e13ec242867d0fc107fe267845d09f505860b085a10fe2174a0b0c2990b4a167c26082370df607fc0b082588533154c11b85450a99019e033856684ab094c476854a84a708242a9424f8dba174c10585ba83831f8c27d406780ce06cc0d4c15503371c0c0b685e282ab20942b240678366019c0aa80418082175c10485fe80830b8c27d840708b600ec02082090a9d01062e986070dba03ac13686f908ba0b9402084ce82ab24242d040678a96155c171840709f6116c01d8067098208dc26b825b07260a62033c5d30cfa181a01dc7e308aa0a1c0088750806b048420883dc805320942d5402788e2134a00bc017094a158200bc155002e23fc49f83830d42016c18b8308802f12a42a8803b006a23fc00b849505960484013824703ce077c02d80290b0215f4274824f0e2615fa013c2cb007600d4013805b03d6198c0db81b505da1fd417882530c2e187c30c861111a2184a013c2cb024200d447f8017092a160401380670afa1c4c480857e80cf00d400b85810af60b1c30d8576807700d401d88ff094e005c24a85790c9216b40f58067036607dc17686050e26190a033c4a7007616b409080350c92005c2bc88ff092a185410f8067049a180c0e0828d115e0f6c3214067802e129c2bc803b0b5a07ac47f80670cc6191c02b8609003e06a201ac4a9006a23fc0cd84e50bd1066e01a84a90be212a447f8685002e15bc01d85a304aa17ac270819b0bee17cc33682d3054e14dc2f642a7862a1b942c480c110a61d3212ac3190516009420980af0a6a0aa416082b5070e0c120cdc4e10bee103431885bd030e0a9c2f5840105a61cba01ac8ff09ca1a8447f8497127e00d412a82cb03d604840db81b50fea0bb4178839704a6184c00386110c32006413687b30352066c30e85c1087a0eda129c12103d623fc129824d04aa08cc1998007003206a42b1439787c623dc39f43338cd60ccc10486fb04b203940c080070032050a199c5bf0072066c00342f180b60c5441e42ed82420f8437442cb8076152a01ac6a1127e016c01d88ff0cc613842d385b50b5e00d42d883f50fea16a4169829504d609b42d5831505ed00d601d88ff09c2016c33185b505e2246c2d587f50b52100416981c503860a54072826b05ce0f1c1cb843106f200d20e0c02508261b2407286fa80cf129c01d85ad024207ac47f84970cc606d40298057000e18241f0819b0c86171c1fa843d01da0ee201dc03b11fe13ac033815589521542033c2cb007623fc12381e900ce016c0bd84e90fea241c1944067894e0704324864105da1254033881d0c65019e25381c10c92)) (q (ReplayFast.packedGroup 6 0x1094269837900ba13143868751051d02761cd838f013a0e6c0c580c50a96060c1c78239022a03f409a81ad0ba104d60d585d7080e04ca08ac4f301ce060c25a84a303fe1e5c19f834b10ca04d41f98544818b128c1e985470736031408a43cd86960cfc25a84a303fe0f3c1d684d50a7a1bd208ac4a30f2e0ce43c7825b06f202ec28940fd846e118a031c0630a99031611b80c50a8e0e6c1e784a307a6149419084b503fe0eb43cb833f06961bd427986d3013e180c02d82ad084a045426940c583160314061854a818b08dc2a982390a8e0e6c1e784a307a6149420a818b07c21e5c19c86f5086203141e685890ba21e4407e8006879b128c43284b50f2e0d2c19f833907c20f4c0ff838f035616841e681830a8a119e1f98132879b128c2c380d30ae6144a062c6f50f2e0cfc1f0818b07360e3c1e6854b0a120314481418b8aca15dc233812b07360e3c0ff83e1031515de2b2846707360e3c04ec3e10f2e0cfc1a5825b10ca02722b5c1f1083615aa1e7c3cf0ab1141e2ef828b0bb50f3e0e883ce843b08742f143cf8aa20f3c2bb839a879f157c1e7846707360e3c0d981e50af2141c2b24579922e15e4306450783fe087c362818b84b2096c0c58507018915e610f867c8aef07fc27685628ae70de4378439b89460e6a2b5c0250d95151629d87d1004d0fa604f85bd0b12034c3c883e889e70bf4279453d884a0ab2130c6f50f2e0afc19682608a6f1bd43cb88650a5f0afc1a843cd888e10e429743ab884a0eac1e6453588121d441df81230539149620a801b04fe1cf228fc0250032228228ec00b00fd13ce251838689bb126c1e843cf879e12d42b243cf879e159226dc0bd00d50f6e25183d283ff128c0ff436783e2094e0d883bb039907fe23381d70aa206cc0f28253090a119c1cd81ff0366096c05d83d30a920d9c2a984c10a7907fe1ed81e5009e07fa057c413015d0d4e25a835289af079c32f44bf8456209a258c40d0ce50fb625883ec897b04ac3fe40af863202ba24ec4b11151126618986fc892f103447d419b84ae066a22ac3ad0b990fde17188a287c70a4c1fb429985920a621edc3e3043a06b41ed43e38f0a11521e9c5650ac60f4c10f83e308cf08e42a8823706e90f7e29987a106fd0f4e2a7841f08ce0f4c1ef848983c60734238c0ff0a99119e11b845508c7027c0d585d288b71e842ed4455835a153a1f1c4b509aa0f8c2644353897a12fc24e8352883f158c207c9270a950fa60dc880e80ef083c03b43e58696110c26343e3890e09621efc1d70aa10f4e111889a879f089434743c181ca07321ddc6750fce167a07ec0fd07810e6e1cd855c801f003c143439b89a2095c1cd40b9821e02e202ec05d06110e4e1b7839286a70d4c3b3439b8fda00721ccc51d0a5d007600e854687271184267433181d6039c156417188a605640b842e588ce133a165c2bb057e0ef200ec01d0acd0b1e23783ce854f07c4151c86d03990a7e1bd8880853b0044003429b83a6174a00ec55503a200742a84299801e0a22061c183108902c604683e8813f08e411b85e6807b03cc04f403b807a197200ec5670aba155401d801d018602c41c9420d80321ba2058c0b10075064e20686b90d91030e0c9855b06f6007401d80c3032707ac02d81b7036a0f7c003418f8c6e177443a859682ab0f942e240b183d600740c7407783121cc201dc55d0aaa00ec2a5404188161ab201dc1ab036600ec048840e807706cc2a4803b058e01040cd82e4808300ec00e86e5014500ee0d9801d0076066c0aa855910a61e5c2b2403b803a1b942ac81b3054e007402d807703261d0c2b0828b008223b414c803b09f501de2ae8555036602c41e5801d041a01dc0d5819b05ca153a106c1b301620b8c1e5801d00ee06ac10682c684ab09ec20a82a283cb06ac2a740b1816215641e5801d031e1efc2ad418f80b6063c0b6c29b00f5033e43a8558816315540d980cf03ca0f2c00e80b10bb2174c3b585db00ef016c03b40b18366033c058816d003a1564172805b079601da058c1b3019e0074058805b041b156437282ca816306cc06783cb003a156437282cb00ef0c2c147830905ea0bdc198829d071a02c403b41ff8ee6154a067c5550666156c0f280cf0a9d064e0d983090ba60de412a40cf83ca033c0d982e3054d033e067801d0796063c14d8192825b060c073812c8327083400e805b03ca01dc06386e90176064a0d4c3e70dfd064e39a81b3035216941f9890303fe16fc305802f032611740bb420d803a0f2c0c7820d0537006c374420d8796063c02d807701761ba400882ab059e0e6c08ac3790611033e00e83cb031e033c14f8742819f00741e5818f00b6079403b80c7019e1ba401c80bb07c61bfc185829b022a004c017820d0b62240c2e4420d87c610541cc81ff88de0f4a08ac3cb001a083408a841f03fe057c0c984850cb61f8439a817302a2181a106c0e5021e08321ccc5b51206172a106c1c30366093a0c7c28f0e85007600e856682c3199c1f285ce824f08341048586806f006401a818f020204740a1401d8aba06ac00e8554806b00641cc84db00e900760938035003a0c7c2ac401d806e0dec1bc801d051e0c3c2ad4037806a00dc0b083ba881f0ffc20743bb8606156a0b0c3150bb2164406087350f0d00de01a803702c206cc16381b70775) (ReplayFast.packedGroup 6 0x135c06c861503d609a226bc61503d61ed40d581b7036a183c14e805700b600e4289826900b6064c26b80dd01a2109417b86250e1e1672312c5590f72176c2c986250e76190a347c3610e2e0a241d1880c819b036c06680388237046c1ee468b863a1a261b082f484b308e412c4685817e01aa33bc1ad0b4918e6277856289630dec25483028773042431c42ab881a10242da418d826618640c641978456070a0a8c3150ca9051e20d82d5055504a61e083b8820f041c0f88003003205440d58147032e04a20c9c4b100a6064a088c1ef022112ae1bd84aa8b87085c33b412f81d204ba1fcc20b11b5078e14683d681ff03fc0f18121082206740a24307844a1d1a092c43b098e126c1fc40218642016c2e1828b060e0494010467f81ba1f0a2d9c3350719112e22585b28ce70d54337423b84f623843808672840308ec1004271892609c2151c2a30ba119ce1af8355056919c602e85588cdb005c401411383a6168a002c001000a044a333c5e10cc7100445a4661880216a20b3c2d308de1bb40b3848e85af016403a42a9846e151a010c319070a00e401082d70551197e18d88b68cb7102c37746178516185a255c4ab0605194e12b88108ca3095c46c464d8976238a320c1f30c8112b625683328c6b088c431436782560d9a0c8c41b032118b60f986348b630c64316455d83d216c227ac31f12250076277801c871f0e3c27a44f9871e13e2191c38f06450c961c78324864f0e3c19344fb871e13ea27ec38f09f90b761c782dc871b0e3c1c6438b871e0e2a1d2c3a50ab9036e06d855c819b03342ae435786ae15721d0c3a10ab90d561aa855c81bb03742ae4311862215721d1c3a30ab90c5e18b855c86430c842ae42db85b6157216bc2d70ab90b5616a855c870b0e142ae4381870215721c1c3830ab90d7e1af855c86cb0d942ae44e789ce15721b1c3630ab9034e069855c863b0c742ae436186c21572276c4ed0ab9138e271855c89d713ac2ae40d781ae1572278c4f10ab90c6e18d855c803b1384276801c87bb0a2c1ee40f181e2070a0c8c1a7032100762aa855d0fda005c00e4285850a0be41e383390f8d19160f787928c83032c08e87330d7d05d620d889082b3056422881748b3306142018223046e166231cc4190e5918d606c87ac808f011c03c457d863e22da26bc413004a135a0c8c1f30f1505ae0c8876102d602142be463180ae01e2316c28b0615189e18985be8c43032c03e41a383460a3c43d461b8426070a0b4c1851081058e0b48163091914e623780170a7112860f581210941072610981c88c3304c40b181328c2f0c4c182456188de0fb2289c5130ac1128625085608af315e42b045358a6a15820d2c1a50ac1064e0c98560893312642b046158cc215821e5c3cb0c890bb617685608c27227c2b0460f8cc615820bdc17b0ac1182642f8560892f125c2b0412382461582057c0af0ac1135e26b8560896312c42b0437386e61582020c0410ac11816458856088eb11d42b045f58fea15822f9c67f0ac1080e10185608be31d442b045df90ce158213cc2790ac1173634985608b970f2c34543c3878615822e4c70b0ac1170e38e85608b7f1b1c2b04125824a158208fc11f0ac1046e08d856085170a2c2b0447b88f615821eac3d50ac111fe23f856088fb11f42b0412182421582208c4110ac1103620685608827104c2b0440b88161582094c3cb02510f661ec856087bb0f742b043d787ae1582240c3cb090111e623c856085230f2c148441d87961072147c3cb051d1026204856085930cfc1644095812a01aa2dec51b045d16ee08686a48b1b12ec2c645b98452226a17fc75505fd16c6012805b02e61afc065432983d20ca22d7c34308761cac1a1843b1109109606580710d7d052e01281f3029505ce18c87b082a3006444c41198232109204dc5030a8a054404d81728b3f0c5417a4599856e1d6a2cac4b9067a131a100c2170401163610b8828825f06140974589869a23122c3c6bf019601d2222c223088a21522bfc035000d15f62a280a680bb08dc02e457b8eee20da15bc441109a1324266849109720e5415b4399873208ba1dcc849077112860128413028d0cbe26482bf06a20ec419784a08347009418a81eb00b601ea0c5c8650316068c29445798822227a185c05506150eae1a483aa894f005c25385da8a73130429c4577908e0be20ebc23303ad121e0d685fc8757110411684cc84c312dc21b84c684b312d4251878f09aa096437a848704c10ab626484cb057e0eac156457381da08440e145458a06054445e453d8182088412e452587ea22fa159c2af056611a2289c11f0be914261fe80e9088a1c6219bc35b066d13ce25383f107a1118e3428802884b03dc0a243e98a5212e442c42b7856e0d421f0c44501da20fa1e9c2250a910f362538386873712940d442eb80961d4a11bc7b70356154411b81d684a3138c12842c985c20baa128c7ed0ab908de3d5854f0356087411a8550843b06b42a9418b8696111c2664135841e154a08ac225043903f610f854e818b088c128409d835a02742db820f0b4902760838688801f0b24007405d83fe158c1cd84ed0aca0f8404e805d079a1e5a02ec239013a031425183d30a8e0f3c1cd879706720cfc1a586f509e60fa421884a3096a08dc0ff83ad036616fc30182ad062e)))) (q (q (q (ReplayFast.packedGroup 6 0x1532050c3c10686028445c424f84461422099c0db026618640b284c8848f19442a6416f82de153211ec5e90032169a108c8310a99081e0d88645016507f62188441078e0436086854c83c716ec2a641df8faa15320eec4590a99076e1b084ce82071064081814a82d7005429f816b0862026c04140fb81f615320ecc623068618ba0e3c1030a99068e220848c82eb0c8418d8174834317741fd85d683230b242c187da831f193c2a641758bb2058611b856c82b706842a64137892609d2074c3110609023e00c887b0b5901862b7806103e2174203dc33b05d1018615185a2805701e4015807a808700cc2ab855900fa15542ac804306da0be413e86e90aa1010e2ac8061008609ec047404389de156427280e906da15340b0815b0bc2196432380ed06260bcc09b804282b715342ac80e902c20db40ba854f02b6190a0bac36d0ee10586272836d0a9a12c42a787d90cba056e1fa843d109e058208dc1ab0aa103a62ac836d035e0be413e86e280c3156413b8782806715642aa806102b61534074854f06da1ddc1c9857b011e00cc140808b016503a6074811b06da0f8c0ba417f81ca1bda0bac2d31285046e1b6811b0a9d03a6277836d0bc203a408dc11b05f103a632c85b501d2036a030c55502b61a5c1b6819f00c215ec0198777011e0a040458007036a19b2093c6870a95023e1b687771265018627782b306da11a417c842b085a0a4c27784e506da09ac14c8289015602a439b80010192140c1318267024e023c0d9856305ea01841698327061e0a3c2e683e30529058607683bc82b713c42aa414984220712021c83b008502d619a80b5071504fe21d83f510a904f618882f482770c6c3394139846e0f3a09bc26b0d81049e05a85b2823706bc3be81b10539033e25d8691019d04261db8817074e11ca07ac407052d03ce25b84b90a51038e07280db880e04c2021c3130085036618d83110842078a067c8e901ca0f1a065c44f0d2d01f61b0806f86360bd2022c4130235010e14585bf060a02dc1c6403f8022229201dc19d02e900de07288d4803306dc0da80070ab6016c0f5801910ae00ec2ad8035006e247a01ac55b00b607ac01a8317061201e41c280db084d00d62ad805b0c1e0e6c01a855b00b6183c0d181eb03be04740d5803b004a05cc1c886e90772063a01ac03b0ab6016c30781ab034607ac0ef811d036606dc01b81b50aae0a3c01f83790086001c2ec8035019e1642021c57f0d46162c0038597103e0064084859b0d9a01d42b180bb108500ee0068554806f0a9c01d800d0baa0dc401d81eb00b606d400681fd0422071c01b85c0807707ac02d81b5007607f41058367024e00dc127403b835607ac02d81b50366174c1278207006f06dc01b8006803f006444e400d83d6003400f813d027e01bc3e6400d801a016c09c400d8086003409d8053027a1e6c00681eb00fe0344021807d019604ec029804501b204f407280e3032213a40038105020200ec2ed864b0b26171c11384ef03b1038e006862d03d601fc06880bb09ae04f409d805300860a7403e80cb01b20a4402281550d76052420e82a5059e0b7415880070202038c272839d068a0d0c2cd40e3848612040bf81b302b5010e071813c8077010c255803a8087175c021858e819700340f580dd00fd003606585870019032e022807d05c6032c0c883230891032e09e80f501ee03cc212804503d6055435d814901b2107419082690466091c11e81db0602032c3b184d90c15032e0b085e4801b109402281eb02aa1aec0a4807d05c6036409e80070f96042400682a106460b6c20e404583d604f409b813903ba04740658268801b003402242c7894a0b1a161c2470acd07661a287970086192203ec07d0d02032c0f5813900ae1aec0a481dd04d10556122887c80fb036409e81eb07c2157420d841903b2055403e41db8cba19643af860682ab07ac359888e827707ac289407d83d6036409e83e10aba106c20c81d9027618cc31d863700fa04f407280d903d61af4449843d0c7a17140d980f30c02001c27280530c7e076c0ef407d83d6036409e83e10aba106c20c81d901ba01f40298675000e03cc0aa41d985220414008810102aa0c7c27a81d90c5a0a9416182dc82ab18ec31b81550bb10f8609e80d907c206dc3098109083a04e4274805b0c7e16743194613827a038c003459d895611221f0c58707c2167400380d9027a03dc20e85cf89d2159a2cec3e101b20a3c43d855b0b0e1674003813d01b203dc224841c8b3b12ac06c43e181b20a3c43d8557027a07ac0828109083a13a40ec83e10bb612ac2f243e181b204f4084841d09d21214080859d0cba173c3eb83e10cd1167606c828f10f612ac2ad41d981ba07622c3c0530271144e35f8620827307ac2c3401f827a07ac09c801f0f6a077a163c3eb058d01f6012832100f908361f88143894a205209ec20d0286047406581eb0a2601f400f813d0f95144e0a1811d019607ac02b81dd0d7609a226bc0cb03d618b43838078828707ac43f8143003e1ed43208268893f0de445643018c8e192c3af8602841b10940f5820d0d7621fc02b813d00e9083621281eb04d21ed400f814303ba01d20a0c49f060103660f581210c2a0364106814281b318540f580d90282184a0ecc31d00fd036626b80d903d6144c0ec80748a27) (ReplayFast.packedGroup 6 0x1594241803683b70fd42b140378272076c218836106361134240825703f60bec1708036890712043f68546889b06ac0d6844c890304e418f81af10721b8a23fc299015511e623c866481130224052447d8aae0fec2af447b844a19c2074c38301d111e62768564862708b437a424b809601a2124c225099906f61258249007102de18980b68007000c0de447783ce069c2bc44758122153a239c299015111a63d5855888cb0c74229c40505e910461ad82f4871b101417d40b78c4e185c05b883b0719004e0178012880f006c03f436586ca0ad2053c0a70a9102a60548548814b02942a4436586ca15221abc3570a91031e0638548819303242a4402d805a1522017c02f0a91035606a854881a303442a4436d86da1522018c0310a910dae1b5854886df0dbc2a4408d811a1522043c0870a91021604285488117022c2a44089811215221ffc4d109f50e3e268838e87d3134427c43e389a213da1c6c4d107190f0626884828727137c2b3438989d6159a1c0c47d0acd092e1258566849309242b343638712159a19bc47f0acd0cbe23b8566864f11e42b3430f89c2159a176c4a309a5014e25781d48003000402942e187fa152a03dc2e100f5018603085a2820f105c08340218816008215dc4b509a90ade0f382ec84a30c8433f421f841219f20aac1e902a906962e8821b0bd1032e2768562816300640d282fd051902460488565057a02c4048866b043d02c611b82bb00d602ec05e82b7016209441ff8566816315642a480cb072602c415a42b78122159210fc30f0ac902463f682370ab20aec10f8209065e01240e180e50576100404882b705621d641e342b7846e082415b4091809215241048237065602440018327109a0d8c3698552856f061c15b875c864f0aec11b8559043f087c0344049809201a2048c2370ab2082419382bb0122087c0e2409181220cac4268381087e0d443cb833687031bd419bc56707020cdc17c808b0d3d0d8e1f4876e86631dbc2ff432f8aae082411b8559064e0aec18d866e864f0d8c1f181c485770aec10d855e857708dc2ac80650abe0abc15d430f846e156403282ae85770aec2b242af861e151c1978795055e1fb403580bd064e1522197c697065e1522187c30f0a92151c197c20910b50b961b482e4864f20ec18d832685530aa42ac420984121b642a9430389c6159a096c12d0a9500d601a8564849b00d42b2854f049a0af600e8562849b156411b854f0d56151c00b840f00bb1e8400c4035806a005c2a7403581fa156402e8567068608dc03384cb10ba23243d184b7057a07542a785470aa6200c3d081c3049a006401a840f0661086e10d868284770674208801e843f158c10f823b08a60c0c2ad8557041a1c141e043038ac608ec229828d0092087c11b832f0bbe159c29b8797065a0c0a197c453002e0cbc1f888150ab50cbe11d855685771fb449183e3043e005c4418091046e070c19784b50972159c23284cd06a20aec09f840688cb10ec203c4e70ac50cbe441832f09950c0e00b85590606114c2ad43838706159a1f4c52f0a4d0d561a187a3109a101c3ef83e88067012402680330a91057e12b84b51112057a082c1050ef9057e0af854884ab0c741aa82f4815702ac2a4409b80ca026c12a4055852a0cd2015c0550055117e11486f486bb0d742a440f981f20bda22ec4b5105d116611186f487a70ce41b183d30f2d0d6e1ad854883af075c12044578456153a0c7c27f031d114e0248451880a04f2227c069009601242ec444d9002181a09cc1390ab110862108558819b033418b862a885f139c2b3419583e60654134442d891e068c169862e87b300243e7411f88f6047c20883d8884f085c40f442584e20eda029c0530055108609c8554883b21dc2b240d381a61522203c43f1055010e10d822700861522193c327107510161b1854887c701242a443e1830a11041f040d781ae15221f0c4050f390f3e2a980eb0c350f0e12b81f30d5e1682099c40702650f060ee85f08207066408143b985ce073407288be85b70f043a04045808a16c4003407984ca01e2148c06b0176020a13cc2330a5609a213ac86f11ea131a12ac22b0a91026e114815b042a0ba4068809b0ae209dc13a86e105b5026e068809b0ae108ee18d82d5082a09ec12a813b04761c0415a829108ae09e21c8c8a7106603ca1c5c1dd077d0e1600c85ee86e3151c1a2c5510aaa081e006854a806b151c2a880350a95055e0ab842e821706c4085800681f303e414e416b840e1532081c1030a99057e0b5854c803f007c2a6404382be010a019c15f006500ee01d854c867722cc2a642e585ca153219ac6570a990c9e347854c81ff03fc2a6415982b21532187c8c30a9900160af80048613125c2a643058786153204dc09b0a990c0623a854c85d3194c2a642dd8be6153216dc5450a990b3e375854c859315ac2a6403d807a15320b8c1710a9902e605c854c856723342a642b18a4215320a9c1530a9905760ae854c854b1c342a6424184821532151c7610a99020e041854c805b00b42a6415782ae1532150c4530a990a56228854c805f00bc2a6419983321532070c0e10a9900c6018854c851711942a6417782ee153213bc44d0a9909d622f854c84c711742a641018202153207cc0f90a99042e085854c821f043c2a6419d833a)) (q (ReplayFast.packedGroup 6 0x181432440c980861a0a05bc5f90bda02dc2f740c58abe011421e800301da12140ed84a306f60bfa057c55f000603b4105834500f902b6101815d07ba05f41e0408d83a617f2022c0030946031404640118abe0f9c0d0804501920044057408d8a9e0234001855f04521b12046c563018e01fe001807384161552001c07f02421a1403f81410abe0ff40398003011a04140df8257015a10ec0b883770aa20ff421d859503c204a40e6834701ca149421980da830306b430041718686068a0a5c36b05060be20a0c003020a04d40468252826b07b42a54121811a0414001816b0a8d04162a7855f00e6000c2e785630d5606cc07ec64d0aa5036e06d827081e7152c0f386aa81ab173c2b140c98826052a039c0730ac902b60568562818f13bc2b240ad8b9e000a046c003011a157c03985cf0ac610f42b285c3043902a606480d4811b153c039841d0abd022e2d5800d0bd901f60fc854680e71fa40014067835e0412030c39b0abd00fe12b826e807b08a446440038aaa019c0958003037e06ac03084a91005000e00181f10abd00d6402807c802f15bc04885d0800700d43ee8555006a019c03f855f06ee000c00b803d091200dc2b7403d802e086c126401786ce153c1fa8017049a0b9401e82b506b21c5c267859f04d610c41c28141076d00f62a7801701820fd4104825d03020a8426783390e9a00f42a986fb01ca1aac2ab86ff094100f60b881bb0079000e1bb8555006a019c095855f07ea000c01f81bf0912018601b8060807f086c15440038abe130c03f83670a9e0934104836d05ca167c26784310542070c072893304d60edc1d3800303d60484250837308e60a2414c833705c202b401f400386da133c15082e506ce01cc15a883b0e2e0c7c23982890116000a039c0730569021e0638087014901ce04682bd015101461368662806b155403f87ed0aca1554033807f0abe03cc01a80510a8e01cc07e8781043a153a07ec22501fa0812039c56306ce153c1fd820900e603f61d981c280e708241bb876d03860394039824880a300d42a380fd026a110c21b812b049e04d417183670a9e082400b83910a0a014407283b10d56155c1e884a080a301440e542498bce17fc0f5803a826b151c1718135041213342648347067a126c25b842481fb151c09580fd086e110c12783670491093e112875710ba1452124c0fd05c6153c10483910a0a0a5c02883b5039503f62a3820506ce03f2102c349049103f63b682e30ac603f41028209110608240e283470b2a0b04294420580e6174a07ec0fd099900d601a83670a8d03ce2aa807f00ce157c2a380f3026b0d9c2a740f387ea10ec10485af04c213241a3834901e60b040e2410b86b60ad2080c0df053901ce08086d280cf1554033830f083d019e03385550fda01fa033c54b0aca151c102855500ce01fc0d680730692089408540738abe093c09a80730672042e361855280e706bc17a82f9063e0a64055810b00e5019e03f82af0aaa15942ac81ad00ce154a168c40f0aa90abe03f8237806a15520edc1db0abd08d643b854e843f03ac0cb407f871201fa04ac09500d101fe181807e84370abc2a741f18436153a09fc4db0aa901fe03f80370aa901fe2a3807f0a9e15942aa8209046e0c742af8235027e23d4130407f846e0c7410f81f10a3e0bd41d0807e846f08dc13ec2a90aa908de10f8555046e0bf413bc0190d5508de2ac82370a8e1aac1e6801884df1abc0e642618876133212dc2190bf9068e0d184cc846b10bc2b1421f885e083e20f8554840b15542af821f0a9d068e42884c704c209bc25c84bb0731067e1c184c482f706640f3826882df0db43b8415d8856080a038c07102f5041608286e2823f114c20282f9063611fa084c3eb08de068a06ac0d5007102ee0db82a4806f11d401b81ab046e15640d680bb06da154c2a882350e9502ee23a81ab035a02ec08484a90bf2083c2f3410988ea03160d58802817700dc23a83390356200c24a84a9099617e201bc2370ab211d40d781b1000e0be413e88bb08fa11d40d782370ab206c400388bb0abe11d40d582370ab201940d781b1000e0bd445d82f904fa0574084816f053a0a6413580c50176111401b85f9085e08d433d40bb8176096c12e8235030217e43b6843102ed03160d68257018a047c0fd416f84ae13f40b7410982ba095c11b855900ca11d40d781b1000e0be4141829d04fa09ac45d8091098600dc181830f0e7e067c2b18109116a18a20cfc3f90ac5042626781fb08620a840958563077a205c15a80ef0656142c29684ff05a20424245415d843a11d208fc19d035e06b40bb815d08621d1408f40bb817602f4055416f8622118a080c02f020206740bb816f033e09dc10282b506b602a217dc26b01e90b8633c80aa859f00bc05542bd805e1b4a11cc60d036617e2105c565006e153c10582bd04ae12141ff420b8122151c09c855f04360c741b0883b059d01f623a8546806f159401b807d047206b409c820b06da0be417a8299074602aa105c13906da154c1058547099e04e41b682f905ea067c14c828901560044039c0730399082e09c836d04ae19ec10584cf04c60ffa11cc07d0aca06b411c84ed0a62154a11cc25707fe04e41b082f5063a136c2a3407d8472046a01bc565006e01f43f682a70a8d01f603e8138806f) (ReplayFast.packedGroup 6 0x7f2030c06100ca06b404a842f00d616642b1406b8bfa163430e406580fe152a030c06500fe01aa029c0170a9e018404281ad00a6027c06140958c6a1552042c07f0b4e168c040c22304b101fe001840d0e121a72035c003021a07ea030c055035a018200bc0170a9e0204042838900d6006403f406b80d60352042c003017e0d24042874d07561e0408685c90129021606a80030692233c16c878105ba06c4218860b066a1b42040c085010202bc02a40818aa20e2420280d7014a020425a807f0402112404c4085810a100c02a81850b1a0f840d685ff00061f942e44055800606c40d7800700aa22ec0a5810a80ff000c25a807e810b154406a84b500fa02140e98096813306b43054097826602560d685fe810b000c03fc10d050a1a7203ec00304f6196c218857680d702540354067899212ec2d2401988820c4a00bc0170aa202141c4800300fa163400c840d0e12019c36985d280fb000c03f85a100fa09ec1844093800604ec158865a810b074c00c80670a9d01fe09a825280fb000c2d085d7061210041698726802f158c2a885cf00060aac0e9801900ce005c2e940198cee168200bc0030e121b4a008c3ad0007006400b800300220704105401980321aac0f281cf00ca157c00881b3079e0dc2000c00d03d20c5424c8001036a0bc2039c781090d00662a380110d0a005a008c0110006006426180728033004400183e9002d004600885590006128c00b83330032005c27781db0c72156c0b7807b8e3e155a028c7210bfd00662af86ab00320ff446581e48033000c251855f03521aac2a58003002e11dc1c7401185c602dc00880190c72159200cc6ab0032000c251855f002e152c1c382cd0c0a01442ab401980f600640f2407b8006128c401404583ca1aaa00cc55f07ea232a008c0170686157c001801107fa0b642218437096a132c46b82e3027204c40c683b50a2201ec29d4011800612d417180170abe235c0084017802e1564001801702721554404855f0032000c01d843b05b201fc0f2804480db094422d40458006005c09c806d0032157c01d84b507ca10ec38982d9067e01fc3f7804500fa16f203fc3fd10de0b9c3b2407d808a000c2af850f0a020ea4236814d0851011e14d85d0807f0af41518085014d006601f801900da035c01d854b008a091c2a7401980060064023880880d30d9c2a540478076157c21d804500da035c001801702720b6419c80690d5e0d9c13782db0b5202941dd8321008d01a6001803b0abe0fd421d82d900d2078406440698006005c09c81bf007612d42af8713008a01b41fa843b05b20cfc1a5807d045e01a40f6811280fb157c02285190a36143428080ef086501a62a3855f07ea0ee4034406d802e1564036824b0a8d01b601f804502d601b42a7855f009e1d92036c07d007e01b4404407d807e1aac00684f10b6d01b600185890abd00fe00180198842005e00b8405003200d618e82f4803300d40364017802e006418e813f0a8d00660018019002e00fc17a406d802e155201fc3d30aa9006603f80178892158c0228019063a00ec01f80170a9d00fe0f781b101f2073200cc01903ca00fc03684490bed01ae3cb8069012601aa036c07d007e006422485e0807f00fc01d855f0876000c37a82d9012e02640368546807f035c08f40198076202400bc0170abe0ff400184b501d6128c09582e3090a049421d821f07de10cc1658351065a09d4269846b01b1005e00c8017018e00fa06fc45301b7089412d40c78006121426183e2807f01fc00cc03b0db21aac0d580190a9d00ee27885648033005c07e855e802f152c00b803f000607442a84017802e0c740228563033a07ac00c841b004a00ec3598101028d006600b81eb008a0c742b180190476228200cc0190abe12742ab403f9012155200bc8090a8e00fc00b8037000606b40294017800602840e8801681430ddc2f4406180a6027c1834053811a17a201fc563101200fc2a380910aa900fe030804501fe151c00fc4750ba900462a580030272014c05b8011003e0114159854e803f158c022815b0522151a008c0b700a6158c2af81f3018e004400f83fb04da02842a7401f818e01142eb8471007d004600681f3008a056c00184a30abe0b2420d80250ba2007c06f84b1000e176c2d880110dfd031e001809b1049014e2ac8563000604e402980c70b6e13bc2d340c78ac6036c06380ec81b7011406d84ef0566178a076c0450d6a158c30f85d50a8e098c23881770e9e00bc34e40db86ce1752029c54b06ee000c09c856300a603163d5854680a7014c00684ef0bf1014e00e861e808b0114242855f03b604bc2a580c500ce014a064c3b900d2151a029c00300a612d4022855f087a11642c687130bfa08a40d685d4818b014c11a855e816f108400140af830a2492029c0af0236014a057c05300fb000c0e9821c80a701f42a7855f008a03b43738053038615cc021823880a7014c001407d8a9e01142af87f906ee01f42af80af0d0615cc021890c815f03242fc407d815e0ddc2af800301da07e42a3820b016e081c2af80ed00fa000c25187a1047902de2af81a509e217e2057c0af0a9e157c02281850ef102be03f855f06ee02bc2eb862f0b5217ac076800d019207e42ba40af86ee153c02280030abe10f407686bd015e031405b80c90b6e))) (q (q (ReplayFast.packedGroup 6 0x10c1a1839e804f06cc25e4003800615942a784bf0085000e00082a90aaa000c00086ab01ae06cc2a78027018a18f2013c001020a03ec0138246820b000425e80650b5503ee25e856901b3097c2d240278b7208a425a84a308be1e5c15f8439067e14ec1ef80268007014407d800300a2010c06c85e301c71eac2c040d9896a2074071854e8007010c2b284b50686000406c881d0006153c10a84bd0b4903ee25180010d56047c0d985590aca0d0c25a853f01b21ee421880990fa603de08f85db0a0e080c091846b000e127c2694099817e043c04c40e38452057a06cc4b50686207441182290ba5033e11684ca817b088c33840b78f92010a05ac0010226056c002c0970009000e16c8431000501e63cc85aa80b30c5c02c807880e3000403840ab86ae0d9201fc015007e020a052c1610ba9024e0cd8670812308fc0ca40878aaa01f6104867080e303ec0824067835a15c201cc00100bd00c606880a5015602d4018802d037a0e4c1c08337056a021c01c40638a4602f201ec4410079017e1268554801f052c071817f0bad002e2678001013e003c16282870272002c132826705ae0a8a028c001046d0126116816a808700042ac4003800205440cc8003028d0106114882480570ce400a876f0c0100160318003801e05da000c6ab03561aac000802b0082000c1b4800505c60ad408080e50086153a020c0010d5603dc015c359036a06dc0b78006803f00ac003401785e603ac07e400580020144355400180021aac002815d0aaa107c00f832702260f5c00b80810519005e00f8315006500162b280010d5601040d980170b9e05740028562808315943558001002e0b0c02485cf003e06cc0ae818d0082085411585a501a20ca2020c1b30082154c25d886080830b0c02485cf02ba063400f807106520102024c081003d001611487990882019a000c6ab0002159400b81a100fa0014019c0ff0dd100160ae81bf003e0c5422f828d08620012000c01f0d560004024807f0ac6024c019404980020fa2019c0b105a100062b286ab002e00cc03b818f003e00040068137051a1e6402440058222001408640498b5a117423585b902660f5a019c1cb08621aac00f807f002e0e3c02f8464803f00cc0248547003e02443f5401f8d5600cc02485470fd2007a024c547002e02442aa86ab00ca012400b87af0ac9012600b80910aaa005c01983890d5600cc0e380b701b2012406781af0c5e0ad439c866307ee213a067c8790d5606d40db82b5000e0d6c0b740498176046a022c215019d01062db81c70862149c48c40338d5601242a38051008a02440ae855509de01040c6803301cf039c0984033812216a40198149836605242d2401f8356007a0a0c36d099d04d60d584ef0b42175c0d285e104d61bdc072809e80a306d40a581410d3101262a38051002e01242b280910aaa01de2dc88088093005c04880510d561554024840500ed01462a380170122155400b81a90d560b8c032805101ea16dc394890c81eb117c114854b0aae10e4223885d026a03d2028c5650d56019400b81a9039610c404b82d90672158c0b780170d561a642188527037201420e5c6ab038f050437441a9835204dc218845f0ac906a608d80bb0d5505fe2d0817f035107060a581410d3906be2e78664835306340d285d70bc21684135818505a6161404f40438086070a0d2c6670bad025604a856280a301442d241a38b3e156a0d0c229033b1e9437a418d831a158a0c9c0e70ded063e218845e831b241c330405f84561bd200bc1e5002d000e02f8002817702ec001417d87b2000a0b8c18f000505be45d8002802300441aa40b18162000a0aec609000505661c5800282a72414001410f821e000a0a8c1c70005040e0818002829b0a94001414b8f2a000a0a3c3050005050619a800281f703ec001413f83c6000a09dc1df000504e619d8002826f196c0014135802204da067c0cf0005041e083800282670aac001412f8276000a010c021000504a62258002824b064c001412182b2000a078c01101e1047e20580028237172400141198232000a089c409000504462f88002821b14d4001410b80220ab204ec09d000502e605c8002820b1a3400141018eea000a07fc655000503f614080028083010400140f988aa000a07bc695000503be0a9800281db212c00140eb8eee000a071c0110fed018e031800281b71c2400140d9852a000a064c3c50005031e07b80028187105400140bf84fe000a05ec01104e502de1458002815f118400140a7877e000a04fc3c7000502661e48002812f07740014095882e000a046c27b0005021620c800280ff000c0ee83350dd101de06b806b815600bc3744065856e000a00bc565002e153c032854700d601dc03f820e810315f4001407780061024193857d07ae06c40d7828d02a2001a035c06500d61544040855480d7000c032854f002e151c16e81ad00fe01dc035831d01be096404640778bd2168c2fb80770bcd01ae25a805501b61dfa032c54f002e01842a3402b862a00aa030c1110005005e00b856480a7000c45d869c802f005c2a7805300c20214116806500d6060c34d406b8006025432f861101c606b4217806a812b1fb4039408580060b74086807f0a9606b406d806b017a23ac2b1406b8006172406d86110c3a17f425d84c905f6) (ReplayFast.packedGroup 6 0x84c3c240238366056c0f480d104d21ed41218245005a038405c80ef0d3100661a1838f01361e5a002c0010012000c002846f07d6153c00c855702ce00f421686ed0b02059408b40198002002400283eb0a9e1c7c00c40058012153c002802180821592002c54f00120b8c00280e305c6057c07d401985c6000c31781d902be0cc2002c0030ac6069c002400980120004009863880131564082854f0032000400480030b9603d407385b68033158c03f86aa801300540048558802b0004009c00300230fac03d40098d5602540f38563034e04640db80db000d00160a88563012a0012001c00900c2002435581cf0102153c00880150026000a008c0010102129406887c50145002600184f1100a151c00487b70ab1002e000804d07d607e40b181c48013000c04680090d0a151a004c36d028203ac057893280071594011800b002207bc001800900320842004c0091011002e01180110042002400180290ac6000425a87890356002c1a68819100e0b6421a806700960bac0c8400b8bda002c0c04011801200441c4402980121122008c0290022000a014c02100060d342ac402180120e240048021025e023400184b500520ce41af82b5019e04fa014c00900dd0086011800900060084037402380120e22010c33900230ebc2a7400980121592007c08d0041002600180090526003c0408049069213340b584470ab21e8c031818a801f000c149800f004600a41a4879700221e142ac40118bb2004406a4023804600a61158219072d008e04683490efe133425d8431013e03940cb8396801f000400783cb1005003e00785648043030c0ac400f8012054c0018349001e07bc02487970b9e158c1d58210801f0c64001800f03d2016c0b6400f88ae000425281d50ba21e142f640098a8e1a14001c00900c21594001800900420e2400784490f3200042f081850211008600080030012003c1f980d704ae02042ac854f061a020a007c389001e112406b80010ac611bc22083eb0342225c1e18278801f000422485630642035c12b8103010216842d58083007e0a8c2d283890a72168c0f4863080132014004400b912a0002004c5650006002400580d7001e153c0108257007e12f2010c00f004e000425985ec8013000c2a78009045200c41c440098d56035c12b8009001e006e2b485ab007e0362007c08d06360e32005c7990a9d000e40286d9000615941a187d30a9d0026042819902a2079c0a28023023a1ed4054817a8007156400181ab00120ddc2fc4009811a0be419c8055035a154c10b86c280071aac2b2808d0a9e01141ba40018d5606ac00480010006002c2ac85d5049a032c0ff8302801700e42aa807d0605002635580090042000c007800b0a9e089c0934015844e0052005c01b0366052c09d83390052002c02782ef04d6027c0db80e5039203b2005c13b067213c43f4814b09de0004311863b0c020a7c109863303860394005402982760ce43f4814b09e213bc2f085d7053e176c05d800a8037153c0098227039e000400ac7850055003e00184ef0d560024010800f002a153c0c680e70a95005635580090006003c06884f1027606dc1b7814d02961aac0f480010016027c191851d050d003e2778013001e158c00a80210a95003e27880010ab206cc06881e90ba61fa426084a30f72176c07b801b02e50026000827d0012000422785468013000c355800900520194277800109e2151c02187ab09de019400781348087176431185ab032618ea014c4f109de151c000813b06720d741b781b7036a00a4003810f056a040413581a5009a0bba014c6230c76001c15a8663021e09ac080400980061fa435581b7036a1aac001800109e2151c0098029023e13bc2b18043030a100c00380bf014e032421880ad001212441928542808701942d0804d029100a62778065000217642d5863b002b100c0b44013829605c43744003900a005435580030002004c02f842f0ac61554010840e802b004c0008015010e00962f1847b0ba900563558003002600040438014804302c40128124802b00042ac85e30baa01441ed8093017a034c089830101560b3c00a80710112001a00ac17500420b542ed83a505be0de441640138d56004c2b280b70bc600042ec81b30085004e00a838900061aac0068013002a173c000805700521594114807906861e9a02bc6ab0006005400980010bb2178c05280298d560b0c06881e9000209a415181b702aa015c31881b5000e0c8c1b1807507260f540be401580061aac2a780290aca01dc00a40318892067200ac001002a1562014c5650a9e004c00180290d5600343d7402b8d0e022a014c0d10d5600040d9838f05d202d40bc87048027000c35580290aca0e242e781e901a20434009802b0ac600f400ac257002a0344035402b801a095c0008079036600ac018401383d2034408684a70002176400980a500d9043618c8722814b109c1cb4013836e06d400380bf0036043c00940298aca000c06886ab03d200a419084070dd100a6052800301a21aac086838f001a000404d82e90f3200a2086c6ab0bea00042568632814b128c00186ab000217640368003014a1aaa082c485071d029600085d90bea1ee42ed4003800600042ac80a50a8e0004234400380061592062c88b0845010e40c85d280071aac00183890a9e)) (q (ReplayFast.packedGroup 5 0x97200dc003000a003403980158006155402a82230035003e009800d000a130c007809d002a006e000818708820fac266825d072a150200ac0690025003e00980030b4e06b41b3858d0bf9003600084a5000a00341f9800b001e005200cc4dd0995005600083f310260152006c0050013152c00080130ac606c408380b2800b0014004812b081e002a004c00500020fac006800100260024147808f0d5500260408012800b0014004800300020fcc2aa88f90a9d002600084a5000a0fcc0058009001f089426e877e8013000400283f3001a00142b1800b0256002400780190ab5003e00982090f2e0ce40d140098002000c009800f051e176c43d83150032011c0fa80ff0372007a002c00b002a00142a7853d0e2a059410240058a96004c000856301020254004855707e20012004c00100260204147831501fe0c2c2088009000d00560058015044a0d24060885d0efe09741ce84b7040a0ae428a4015802a00042b180190ab608342b1800f0aad00660008013001e0a3c04b831501fe0c2c20882f7000e03f41978156802b000c26183e88027151c01b800b8aaa000e4028002800b00342ad4003800600141c44003800a00ec0058003000a000440488970466000406e83f306521aaa005c0050076000400183f3001600360a180008017000400184b5000a004c3c4854f0d560064261802708a206cc30181f70ede149c426832d087e17ea001c00b000a004c00684f10002000c2b0862e801b004c00a800b0b72003200ac54b0002000c0058013000a13c4237801507da18ba00ac0010016004c002800d096a1e241be8015045621341a785290a1a03c200ac00108de129415d82330332035c0798268801b0004237800307da175a005c0050a9e004c242800b01ba00342d6838503ae06842788648801b00542dc800101ba13c42db800d03e617e429c860d0122033200ac4f10aca005400cc22b000212d43c48341109a0d3c2fd4015800213c406e80150b6e090411982c6802b119406e8257002a16ac04180590545005600082410466225a005c55b0026153c00280150016089c42d8546801713c4228800108de16e42c0800b0c79005600a800509e2153c00c80c50ac9006600a800509e2153c2b28005045612d426583390279005600284f10026153c12b80d7002a16dc228801a802b000406b84f108de095c22880150b0218f4026835305da053c3de823306fe05ec29985f90a2e14e411881c4802b000406b84b5029e08cc0bd86aa8027158c00284488013031c0944005802a035400080130c72041400480050042153a002c009000a153c35580190cca03e40d9860d0046) (q (ReplayFast.packedGroup 4 0x10bc00281bb0125001e00280030ac6005400586ab00320014005824d0ac6001c03e842e800f00142b186ab0016093400680070022003c00b4015802a13b200cc019025a153a00cc0010012004c252805c801b00342b1842f000a06e40494017801200041478017094a116a00bc013062e067a007c003000a004c087807d012600940074015849a00742ea4011812e030c04c400f81a600bc167812101550036001800500bd00262ac800580160034004840f000900261538012800b004c002868b0022003c00080090306119a007c015000a003c2178664801f004c0008003000a003418e8453035a06ac00483f3094a037c1a08377106a003a00ac011000a11e40098005063a0f4c17a4011800600340d580a080130024006400f82160002006c013000a0c7434480050016003420281150aca000419c800f07e6129400c400f8026001412a831d001e0d8400b400f8a96004c002831d06ee003400780330bf1003e0098001000a0ce4005854f041202042ab828f07a6132c074849b09e60e12006c013006a00160078011001a070400581870a7a0012008c00f001a0704002800b018208843ad8009001d00160028565001e0db4029400f801e004c00080810021003e2b1800d003a153a006c565000b0014006800f002a006c0c480c1044a) (ReplayFast.packedGroup 1 0x8050016000c2078009000212943d082770025000e0028003000e00542b14007800a002c12680070ac6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2479626 : (runProg 6 (evenMask 217) (s2479626,get4 s2479626 0) p2479626).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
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
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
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
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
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
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h3 h28 h44 h58 h64 h74 h89 h94 h122 h124 h128 h188
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u9 := (R u3 (R u1 Z9 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u67 := (R u3 Z88 3)
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u7 (R u3 Z303 3) 7)
  have u15 := (R u7 (R u3 Z311 3) 7)
  have u23 := (R u7 (R u3 Z312 3) 7)
  have u25 := (R u89 Z1235 89)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u89 Z2938 89) 121)
  have u125 := (R u121 (R u89 Z2941 89) 121)
  have u113 := (R u121 (R u89 Z2943 89) 121)
  have u105 := (R u121 (R u89 Z2944 89) 121)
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
  have u33 := (R u3 Z3911 3)
  have u97 := (R u3 Z3912 3)
  have u39 := (R u3 Z3917 3)
  have u103 := (R u3 Z3918 3)
  have u60 := (R (R u3 Z3933 3) u124 124)
  have u4 := (R u7 (R u3 (R u1 Z89 1) 3) 7)
  have u11 := (R u7 (R u3 (R u1 Z99 1) 3) 7)
  have u19 := (R u7 (R u3 (R u1 Z100 1) 3) 7)
  have u35 := (R u7 (R u3 (R u1 Z101 1) 3) 7)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2479626 := ⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z1470 u25 25) u157 157),(R u60 Z2664 60),Z4056⟩,⟨Z599,Z1755,(R Z2853 u103 103),Z599⟩,⟨Z902,(R (R (R (R Z2194 u11 11) u35 35) u44 44) u171 171),Z3324,Z902⟩,⟨Z1182,Z2411,Z3958,Z1182⟩⟩,⟨⟨Z185,Z1514,(R Z2699 u124 124),Z4078⟩,⟨Z693,Z1861,(R (R (R u57 (R Z2929 u25 25) 57) u58 58) u185 185),Z693⟩,⟨Z952,Z2267,Z3632,Z952⟩,⟨Z1223,(R u128 Z2477 128),Z3981,Z1223⟩⟩,⟨⟨(R u71 Z367 71),Z1582,Z2768,Z4140⟩,⟨Z774,(R u101 Z1932 101),(R u57 Z3118 57),Z774⟩,⟨Z1012,Z2339,Z3854,Z1012⟩,⟨Z1305,(R (R Z2589 u113 113) u122 122),Z4002,Z1305⟩⟩,⟨⟨(R Z540 u67 67),(R u128 Z1641 128),Z2796,Z4160⟩,⟨(R u65 Z843 65),(R u57 Z2070 57),(R u128 Z3292 128),(R u65 Z843 65)⟩,⟨Z1077,Z2367,(R u3 Z3929 3),Z1077⟩,⟨Z1421,(R (R Z2646 u113 113) u123 123),Z4030,Z1421⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1501,Z2674,Z4060⟩,⟨Z631,(R Z1761 u97 97),Z2875,Z631⟩,⟨Z906,(R (R Z2219 u105 105) u123 123),Z3475,Z906⟩,⟨Z1200,Z2427,Z3963,Z1200⟩⟩,⟨⟨(R Z189 u67 67),Z1518,(R Z2722 u181 181),Z4108⟩,⟨(R (R Z703 u74 74) u94 94),Z1869,(R u60 (R u57 Z3003 57) 60),(R (R Z703 u74 74) u94 94)⟩,⟨(R Z969 u67 67),(R Z2275 u124 124),Z3665,(R Z969 u67 67)⟩,⟨Z1227,(R u57 Z2493 57),Z3987,Z1227⟩⟩,⟨⟨Z452,Z1588,Z2776,Z4145⟩,⟨Z787,(R u101 Z1938 101),(R (R (R Z3180 u58 58) u64 64) u190 190),Z787⟩,⟨Z1021,Z2345,(R u3 Z3897 3),Z1021⟩,⟨(R (R (R Z1313 u25 25) u58 58) u154 154),(R Z2593 u122 122),Z4011,(R (R (R Z1313 u25 25) u58 58) u154 154)⟩⟩,⟨⟨(R (R (R (R (R Z570 u4 4) u11 11) u28 28) u44 44) u140 140),(R Z1653 u94 94),Z2802,Z4167⟩,⟨Z877,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u128 Z3299 128),Z877⟩,⟨Z1094,Z2372,Z3940,Z1094⟩,⟨Z1426,Z2650,Z4035,Z1426⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1505,Z2680,Z4067⟩,⟨Z652,(R (R (R Z1817 u67 67) u97 97) u103 103),(R (R Z2885 u64 64) u184 184),Z652⟩,⟨Z910,Z2250,Z3546,Z910⟩,⟨Z1210,Z2439,Z3971,Z1210⟩⟩,⟨⟨Z293,Z1524,Z2753,Z4113⟩,⟨(R u71 Z740 71),(R u101 Z1892 101),(R u57 Z3013 57),(R u71 Z740 71)⟩,⟨(R (R (R (R Z994 u4 4) u19 19) u28 28) u148 148),(R u101 Z2304 101),Z3746,(R (R (R (R Z994 u4 4) u19 19) u28 28) u148 148)⟩,⟨(R u121 (R u89 Z1271 89) 121),Z2548,Z3993,(R u121 (R u89 Z1271 89) 121)⟩⟩,⟨⟨(R (R Z462 u2 2) u9 9),Z1595,Z2786,Z4149⟩,⟨Z796,Z2025,Z3211,Z796⟩,⟨Z1051,Z2351,(R u3 Z3905 3),Z1051⟩,⟨(R (R (R (R Z1363 u19 19) u25 25) u28 28) u155 155),(R (R (R Z2618 u19 19) u35 35) u179 179),Z4017,(R (R (R (R Z1363 u19 19) u25 25) u28 28) u155 155)⟩⟩,⟨⟨Z579,(R (R Z1734 u2 2) u33 33),(R (R Z2829 u23 23) u39 39),Z579⟩,⟨(R (R Z887 u2 2) u17 17),Z2154,(R u128 Z3306 128),(R (R Z887 u2 2) u17 17)⟩,⟨(R Z1124 u94 94),Z2376,Z3944,(R Z1124 u94 94)⟩,⟨Z1434,(R u60 Z2655 60),Z4043,Z1434⟩⟩⟩,⟨⟨⟨Z181,Z1510,Z2689,Z4073⟩,⟨Z671,(R (R (R (R Z1843 u4 4) u35 35) u44 44) u164 164),(R u57 Z2921 57),Z671⟩,⟨Z945,Z2258,Z3601,Z945⟩,⟨Z1219,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3976,Z1219⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1560,Z2762,Z4135⟩,⟨(R u71 Z751 71),(R u37 Z1908 37),(R u57 Z3111 57),(R u71 Z751 71)⟩,⟨Z999,Z2329,Z3816,Z999⟩,⟨(R u121 (R u89 Z1279 89) 121),(R (R Z2563 u58 58) u178 178),Z3998,(R u121 (R u89 Z1279 89) 121)⟩⟩,⟨⟨Z526,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2792,Z4154⟩,⟨Z801,Z2056,(R (R Z3235 u64 64) u191 191),Z801⟩,⟨Z1058,Z2361,(R u3 Z3921 3),Z1058⟩,⟨(R u89 Z1379 89),(R (R Z2642 u113 113) u123 123),Z4025,(R u89 Z1379 89)⟩⟩,⟨⟨(R Z595 u74 74),Z1750,Z2837,(R Z595 u74 74)⟩,⟨Z895,(R (R (R Z2168 u74 74) u105 105) u122 122),(R u128 (R Z3313 u124 124) 128),Z895⟩,⟨(R u71 Z1161 71),Z2382,Z3952,(R u71 Z1161 71)⟩,⟨(R Z1444 u124 124),Z2660,Z4048,(R Z1444 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1487,(R u60 Z2665 60),Z4057⟩,⟨Z626,Z1756,(R Z2856 u103 103),Z626⟩,⟨Z903,(R (R (R (R Z2195 u11 11) u35 35) u44 44) u171 171),Z3328,Z903⟩,⟨Z1193,Z2414,Z3959,Z1193⟩⟩,⟨⟨Z186,Z1515,Z2700,Z4105⟩,⟨(R (R Z699 u74 74) u94 94),Z1865,(R u60 (R u57 Z3000 57) 60),(R (R Z699 u74 74) u94 94)⟩,⟨Z958,(R Z2270 u124 124),Z3635,Z958⟩,⟨Z1224,(R u128 Z2480 128),Z3982,Z1224⟩⟩,⟨⟨(R u71 Z368 71),Z1584,Z2770,Z4141⟩,⟨Z777,(R u101 Z1933 101),Z3158,Z777⟩,⟨Z1017,Z2341,Z3866,Z1017⟩,⟨(R (R (R (R Z1310 u25 25) u28 28) u58 58) u154 154),(R Z2590 u113 113),Z4005,(R (R (R (R Z1310 u25 25) u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R Z545 u67 67),(R u128 Z1642 128),Z2797,Z4161⟩,⟨(R u89 (R u65 Z845 65) 89),Z2117,(R u128 Z3293 128),(R u89 (R u65 Z845 65) 89)⟩,⟨Z1087,Z2368,(R u3 Z3931 3),Z1087⟩,⟨Z1422,Z2647,Z4032,Z1422⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1502,Z2676,Z4061⟩,⟨Z632,Z1799,(R (R Z2880 u64 64) u184 184),Z632⟩,⟨Z907,(R (R Z2220 u105 105) u123 123),Z3488,Z907⟩,⟨(R (R Z1205 u8 8) u23 23),(R Z2430 u103 103),Z3964,(R (R Z1205 u8 8) u23 23)⟩⟩,⟨⟨(R Z190 u67 67),Z1519,(R u101 Z2729 101),Z4109⟩,⟨(R (R Z704 u74 74) u94 94),Z1870,(R u57 Z3010 57),(R (R Z704 u74 74) u94 94)⟩,⟨Z970,Z2276,Z3666,Z970⟩,⟨(R u121 (R u89 Z1265 89) 121),(R u57 Z2499 57),Z3990,(R u121 (R u89 Z1265 89) 121)⟩⟩,⟨⟨Z453,Z1589,Z2780,Z4146⟩,⟨Z790,(R u101 Z1939 101),(R (R (R Z3181 u58 58) u64 64) u190 190),Z790⟩,⟨Z1022,Z2346,(R u3 Z3899 3),Z1022⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),Z2594,Z4013,(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R (R (R (R (R Z571 u4 4) u11 11) u28 28) u44 44) u140 140),Z1712,Z2806,(R (R (R (R (R Z571 u4 4) u11 11) u28 28) u44 44) u140 140)⟩,⟨Z879,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u128 Z3300 128),Z879⟩,⟨Z1105,Z2373,Z3941,Z1105⟩,⟨Z1428,(R u60 Z2652 60),Z4038,Z1428⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z1506,Z2683,Z4070⟩,⟨Z664,Z1818,(R u128 Z2896 128),Z664⟩,⟨Z911,Z2251,Z3548,Z911⟩,⟨Z1212,Z2444,Z3972,Z1212⟩⟩,⟨⟨(R Z296 u69 69),Z1553,Z2754,Z4132⟩,⟨(R u71 Z742 71),(R u101 Z1901 101),(R u57 Z3014 57),(R u71 Z742 71)⟩,⟨(R (R (R (R Z995 u4 4) u19 19) u28 28) u148 148),(R u101 Z2311 101),Z3752,(R (R (R (R Z995 u4 4) u19 19) u28 28) u148 148)⟩,⟨(R u121 (R u89 Z1274 89) 121),Z2554,Z3994,(R u121 (R u89 Z1274 89) 121)⟩⟩,⟨⟨Z522,Z1597,Z2788,Z4151⟩,⟨Z797,Z2028,(R (R Z3232 u64 64) u191 191),Z797⟩,⟨Z1053,Z2353,(R u3 Z3907 3),Z1053⟩,⟨(R (R (R (R Z1364 u11 11) u25 25) u28 28) u155 155),(R (R (R Z2619 u19 19) u35 35) u179 179),Z4018,(R (R (R (R Z1364 u11 11) u25 25) u28 28) u155 155)⟩⟩,⟨⟨Z591,(R (R Z1735 u2 2) u33 33),(R (R Z2832 u23 23) u39 39),Z591⟩,⟨Z891,(R (R Z2164 u105 105) u122 122),(R u128 Z3310 128),Z891⟩,⟨(R Z1126 u94 94),Z2378,Z3945,(R Z1126 u94 94)⟩,⟨Z1437,(R u60 Z2656 60),Z4044,Z1437⟩⟩⟩,⟨⟨⟨Z182,Z1511,Z2692,Z4074⟩,⟨Z680,Z1847,(R u57 Z2923 57),Z680⟩,⟨Z947,Z2260,Z3602,Z947⟩,⟨Z1220,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3978,Z1220⟩⟩,⟨⟨(R u71 Z362 71),Z1566,Z2764,Z4136⟩,⟨Z758,(R u37 Z1910 37),(R u57 Z3112 57),Z758⟩,⟨Z1000,Z2330,Z3818,Z1000⟩,⟨(R u121 (R u89 Z1280 89) 121),(R (R Z2565 u58 58) u178 178),Z3999,(R u121 (R u89 Z1280 89) 121)⟩⟩,⟨⟨Z529,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2793,Z4156⟩,⟨Z802,Z2057,(R (R Z3236 u64 64) u191 191),Z802⟩,⟨(R Z1074 u69 69),Z2362,(R u3 Z3923 3),(R Z1074 u69 69)⟩,⟨(R u89 Z1381 89),(R Z2643 u113 113),Z4026,(R u89 Z1381 89)⟩⟩,⟨⟨(R Z596 u74 74),Z1752,Z2839,(R Z596 u74 74)⟩,⟨Z897,(R (R Z2169 u74 74) u122 122),(R u128 (R Z3315 u124 124) 128),Z897⟩,⟨(R u71 Z1163 71),Z2388,Z3953,(R u71 Z1163 71)⟩,⟨(R Z1445 u124 124),(R u60 Z2661 60),Z4049,(R Z1445 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u89 Z1490 89),Z2666,Z4058⟩,⟨Z628,Z1758,Z2859,Z628⟩,⟨Z904,(R (R Z2217 u105 105) u123 123),Z3415,Z904⟩,⟨Z1195,Z2415,Z3960,Z1195⟩⟩,⟨⟨Z187,Z1516,(R u37 Z2703 37),Z4106⟩,⟨(R (R Z701 u74 74) u94 94),Z1866,(R u60 (R u57 Z3001 57) 60),(R (R Z701 u74 74) u94 94)⟩,⟨Z961,(R Z2272 u124 124),Z3661,Z961⟩,⟨Z1225,Z2483,Z3983,Z1225⟩⟩,⟨⟨Z386,Z1585,Z2771,Z4142⟩,⟨(R (R Z780 u8 8) u15 15),(R u101 Z1936 101),Z3167,(R (R Z780 u8 8) u15 15)⟩,⟨Z1018,Z2342,Z3868,Z1018⟩,⟨(R (R (R (R Z1311 u25 25) u28 28) u58 58) u154 154),(R (R Z2591 u113 113) u122 122),Z4008,(R (R (R (R Z1311 u25 25) u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z546,(R u128 Z1650 128),Z2798,Z4163⟩,⟨Z864,Z2126,(R u128 Z3294 128),Z864⟩,⟨Z1089,Z2370,(R u3 Z3935 3),Z1089⟩,⟨Z1423,Z2648,Z4033,Z1423⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1503,Z2677,Z4063⟩,⟨Z635,(R (R (R Z1813 u67 67) u97 97) u103 103),(R (R Z2881 u64 64) u184 184),Z635⟩,⟨Z908,(R Z2221 u123 123),Z3491,Z908⟩,⟨(R (R Z1206 u8 8) u23 23),(R Z2432 u103 103),Z3965,(R (R Z1206 u8 8) u23 23)⟩⟩,⟨⟨Z287,Z1520,(R u101 Z2736 101),Z4110⟩,⟨(R u71 Z733 71),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u57 Z3011 57),(R u71 Z733 71)⟩,⟨(R (R (R (R Z991 u4 4) u19 19) u28 28) u148 148),(R u37 Z2278 37),Z3668,(R (R (R (R Z991 u4 4) u19 19) u28 28) u148 148)⟩,⟨(R u121 (R u89 Z1268 89) 121),Z2541,Z3991,(R u121 (R u89 Z1268 89) 121)⟩⟩,⟨⟨Z456,Z1592,Z2783,Z4147⟩,⟨Z791,(R u101 Z1940 101),(R (R (R Z3184 u58 58) u64 64) u190 190),Z791⟩,⟨(R (R (R Z1044 u5 5) u17 17) u23 23),Z2348,(R u3 Z3901 3),(R (R (R Z1044 u5 5) u17 17) u23 23)⟩,⟨(R (R (R Z1340 u74 74) u94 94) u122 122),(R (R Z2615 u35 35) u179 179),Z4015,(R (R (R Z1340 u74 74) u94 94) u122 122)⟩⟩,⟨⟨(R (R (R (R Z572 u4 4) u28 28) u44 44) u140 140),Z1726,Z2808,(R (R (R (R Z572 u4 4) u28 28) u44 44) u140 140)⟩,⟨Z882,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u128 Z3304 128),Z882⟩,⟨Z1106,Z2374,Z3942,Z1106⟩,⟨Z1431,Z2653,Z4041,Z1431⟩⟩⟩,⟨⟨⟨Z178,Z1507,Z2685,Z4071⟩,⟨Z665,(R (R (R Z1839 u35 35) u44 44) u164 164),(R u57 Z2919 57),Z665⟩,⟨Z912,Z2253,Z3551,Z912⟩,⟨Z1213,Z2450,Z3973,Z1213⟩⟩,⟨⟨(R u71 Z321 71),Z1554,Z2755,Z4133⟩,⟨(R u71 Z746 71),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u57 Z3106 57),(R u71 Z746 71)⟩,⟨(R (R (R Z996 u4 4) u28 28) u148 148),(R u101 Z2317 101),Z3756,(R (R (R Z996 u4 4) u28 28) u148 148)⟩,⟨(R u121 (R u89 Z1276 89) 121),Z2560,Z3995,(R u121 (R u89 Z1276 89) 121)⟩⟩,⟨⟨Z523,Z1598,Z2790,Z4152⟩,⟨Z798,Z2054,(R (R Z3233 u64 64) u191 191),Z798⟩,⟨Z1054,Z2356,(R u3 Z3909 3),Z1054⟩,⟨(R (R (R (R (R Z1365 u11 11) u19 19) u25 25) u28 28) u155 155),Z2627,Z4019,(R (R (R (R (R Z1365 u11 11) u19 19) u25 25) u28 28) u155 155)⟩⟩,⟨⟨(R Z593 u74 74),(R (R Z1737 u2 2) u33 33),Z2833,(R Z593 u74 74)⟩,⟨Z892,(R (R (R Z2166 u74 74) u105 105) u122 122),(R u128 (R Z3311 u124 124) 128),Z892⟩,⟨(R Z1127 u94 94),Z2380,Z3948,(R Z1127 u94 94)⟩,⟨(R Z1442 u124 124),(R u60 Z2658 60),Z4045,(R Z1442 u124 124)⟩⟩⟩,⟨⟨⟨Z183,Z1512,(R Z2694 u124 124),Z4075⟩,⟨Z682,Z1848,(R u57 Z2924 57),Z682⟩,⟨Z948,Z2262,Z3604,Z948⟩,⟨Z1221,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3979,Z1221⟩⟩,⟨⟨(R u71 Z365 71),Z1580,Z2766,Z4138⟩,⟨Z770,(R u37 Z1911 37),(R u57 Z3116 57),Z770⟩,⟨Z1002,Z2332,Z3820,Z1002⟩,⟨(R u89 Z1282 89),(R (R Z2567 u58 58) u178 178),Z4000,(R u89 Z1282 89)⟩⟩,⟨⟨Z535,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2794,Z4157⟩,⟨Z803,(R Z2061 u103 103),(R u128 Z3246 128),Z803⟩,⟨(R Z1075 u69 69),Z2365,(R u3 Z3925 3),(R Z1075 u69 69)⟩,⟨Z1384,(R (R Z2644 u113 113) u123 123),Z4028,Z1384⟩⟩,⟨⟨Z597,Z1753,Z2843,Z597⟩,⟨Z899,Z2170,(R u128 (R Z3316 u124 124) 128),Z899⟩,⟨(R u71 Z1174 71),Z2394,Z3954,(R u71 Z1174 71)⟩,⟨Z1447,(R u60 Z2662 60),Z4050,Z1447⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R Z1497 u94 94) u125 125),(R u60 Z2667 60),Z4059⟩,⟨Z629,(R Z1760 u97 97),Z2863,Z629⟩,⟨Z905,(R Z2218 u105 105),Z3472,Z905⟩,⟨Z1197,Z2420,Z3962,Z1197⟩⟩,⟨⟨(R Z188 u67 67),Z1517,(R u37 Z2712 37),Z4107⟩,⟨(R Z702 u94 94),Z1868,(R u60 (R u57 Z3002 57) 60),(R Z702 u94 94)⟩,⟨(R Z966 u67 67),(R Z2274 u124 124),Z3663,(R Z966 u67 67)⟩,⟨Z1226,(R u57 Z2490 57),Z3984,Z1226⟩⟩,⟨⟨(R u65 Z424 65),Z1586,Z2773,Z4143⟩,⟨Z785,(R u101 Z1937 101),(R (R (R Z3179 u58 58) u64 64) u190 190),Z785⟩,⟨Z1020,Z2343,(R u3 Z3895 3),Z1020⟩,⟨(R (R (R (R Z1312 u25 25) u28 28) u58 58) u154 154),(R (R Z2592 u113 113) u122 122),Z4009,(R (R (R (R Z1312 u25 25) u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R (R (R (R Z569 u11 11) u28 28) u44 44) u140 140),(R u128 Z1652 128),Z2799,Z4164⟩,⟨Z875,Z2135,(R u128 Z3298 128),Z875⟩,⟨Z1091,Z2371,(R u3 Z3937 3),Z1091⟩,⟨Z1425,(R u60 Z2649 60),Z4034,Z1425⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1504,Z2679,Z4064⟩,⟨(R Z651 u69 69),(R (R (R Z1814 u67 67) u97 97) u103 103),(R (R Z2884 u64 64) u184 184),(R Z651 u69 69)⟩,⟨Z909,(R (R Z2222 u105 105) u123 123),Z3522,Z909⟩,⟨Z1209,Z2435,Z3968,Z1209⟩⟩,⟨⟨Z290,Z1521,(R (R Z2748 u113 113) u125 125),Z4112⟩,⟨(R u71 Z739 71),(R u101 Z1891 101),(R u57 Z3012 57),(R u71 Z739 71)⟩,⟨(R (R (R Z992 u19 19) u28 28) u148 148),(R u37 Z2281 37),Z3670,(R (R (R Z992 u19 19) u28 28) u148 148)⟩,⟨(R u121 (R u89 Z1270 89) 121),Z2547,Z3992,(R u121 (R u89 Z1270 89) 121)⟩⟩,⟨⟨Z459,Z1594,Z2784,Z4148⟩,⟨Z795,Z2011,(R (R (R Z3209 u94 94) u122 122) u125 125),Z795⟩,⟨Z1050,Z2349,(R u3 Z3903 3),Z1050⟩,⟨Z1341,(R (R Z2616 u19 19) u179 179),Z4016,Z1341⟩⟩,⟨⟨Z577,Z1729,Z2811,Z577⟩,⟨(R (R Z885 u2 2) u17 17),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u128 Z3305 128),(R (R Z885 u2 2) u17 17)⟩,⟨(R Z1123 u94 94),Z2375,Z3943,(R Z1123 u94 94)⟩,⟨Z1432,Z2654,Z4042,Z1432⟩⟩⟩,⟨⟨⟨Z179,Z1509,Z2686,Z4072⟩,⟨Z668,(R (R (R (R Z1842 u4 4) u35 35) u44 44) u164 164),(R u57 Z2920 57),Z668⟩,⟨Z916,Z2256,Z3599,Z916⟩,⟨Z1215,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3974,Z1215⟩⟩,⟨⟨(R u71 Z330 71),Z1557,Z2758,Z4134⟩,⟨(R u71 Z749 71),(R u37 Z1907 37),(R u57 Z3110 57),(R u71 Z749 71)⟩,⟨Z997,(R (R Z2325 u105 105) u125 125),Z3813,Z997⟩,⟨(R u121 (R u89 Z1277 89) 121),(R (R Z2562 u58 58) u178 178),Z3997,(R u121 (R u89 Z1277 89) 121)⟩⟩,⟨⟨Z525,Z1606,Z2791,Z4153⟩,⟨Z800,Z2055,(R (R Z3234 u64 64) u191 191),Z800⟩,⟨Z1056,Z2359,(R u3 Z3915 3),Z1056⟩,⟨(R (R (R (R Z1366 u11 11) u19 19) u28 28) u155 155),(R (R Z2641 u113 113) u123 123),Z4022,(R (R (R (R Z1366 u11 11) u19 19) u28 28) u155 155)⟩⟩,⟨⟨(R Z594 u74 74),Z1749,Z2834,(R Z594 u74 74)⟩,⟨Z894,(R (R (R Z2167 u74 74) u105 105) u122 122),(R u128 (R Z3312 u124 124) 128),Z894⟩,⟨(R Z1128 u94 94),Z2381,Z3951,(R Z1128 u94 94)⟩,⟨(R Z1443 u124 124),Z2659,Z4046,(R Z1443 u124 124)⟩⟩⟩,⟨⟨⟨Z184,Z1513,(R Z2695 u124 124),Z4077⟩,⟨Z687,Z1854,(R u57 Z2926 57),Z687⟩,⟨Z950,Z2264,Z3613,Z950⟩,⟨Z1222,(R u128 Z2475 128),Z3980,Z1222⟩⟩,⟨⟨(R u71 Z366 71),Z1581,Z2767,Z4139⟩,⟨Z771,(R u37 Z1913 37),(R u57 Z3117 57),Z771⟩,⟨Z1008,Z2335,Z3823,Z1008⟩,⟨Z1288,(R (R Z2588 u113 113) u122 122),Z4001,Z1288⟩⟩,⟨⟨Z538,(R u128 Z1639 128),Z2795,Z4158⟩,⟨(R u65 Z840 65),(R u57 Z2067 57),(R (R Z3263 u123 123) u125 125),(R u65 Z840 65)⟩,⟨Z1076,Z2366,(R u3 Z3927 3),Z1076⟩,⟨(R Z1392 u123 123),(R Z2645 u123 123),Z4029,(R Z1392 u123 123)⟩⟩,⟨⟨(R Z598 u74 74),Z1754,Z2850,(R Z598 u74 74)⟩,⟨Z901,(R (R (R Z2193 u11 11) u44 44) u171 171),Z3318,Z901⟩,⟨Z1177,(R (R Z2404 u15 15) u39 39),Z3956,Z1177⟩,⟨(R (R Z1469 u25 25) u157 157),Z2663,Z4053,(R (R Z1469 u25 25) u157 157)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2479626 ok2479626)
