import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2478545 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3375425) (lf 155653) (lf 155653)) (lf 1351717) (lf 106115691405495) (lf 13134568226422340206628)) (node (node (lf 9731940489) (lf 3539313) (lf 9731940489) (lf 9731940489)) (lf 128105521160329) (lf 5436448837) (lf 7315693645)) (node (node (lf 819742003801809042) (lf 126455380754476) (lf 819742003801809042) (lf 819742003801809042)) (lf 3288719405) (lf 122610110881991) (lf 8523800679)) (node (lf 4228112407) (lf 855785096552431766) (lf 139103053717709) (lf 3285391))) (node (node (node (lf 9463472261) (lf 3260747) (lf 9463472261) (lf 9463472261)) (lf 125905692565667) (lf 7084410014100092207262) (lf 61029942616103)) (node (node (lf 10403094675) (lf 3359103) (lf 10403094675) (lf 10403094675)) (lf 102816082649251) (lf 1712209) (lf 1067481769849749676)) (node (node (lf 88520954929289) (lf 1572928) (lf 88520954929289) (lf 88520954929289)) (lf 106114751783081) (lf 14564384921) (lf 8389615707)) (node (lf 35736342749209) (lf 11585104751532957909018) (lf 12913288357932669026334) (lf 3244303))) (node (node (node (lf 92918464454789) (lf 3277149) (lf 92918464454789) (lf 92918464454789)) (lf 100616656707747) (lf 106115691389089) (lf 1044962122311188646)) (node (node (lf 5704458261) (lf 126454038577176) (lf 5704458261) (lf 5704458261)) (lf 130304007577765) (lf 14430150867) (lf 140203773485231)) (node (node (lf 10404368998033204142098) (lf 123159530176596) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 3691405347) (lf 14967070875) (lf 68727732019293)) (node (lf 123705863954585) (lf 106115557187757) (lf 53332287299617) (lf 3326235))) (node (node (node (lf 918828891648401540) (lf 3359079) (lf 918828891648401540) (lf 918828891648401540)) (lf 57727112241189) (lf 125908377182341) (lf 7449960547)) (node (node (lf 47830433718291) (lf 1376296) (lf 47830433718291) (lf 47830433718291)) (lf 4228243495) (lf 119311307530437) (lf 974931)) (node (node (lf 121506572230805) (lf 138553901154406) (lf 121506572230805) (lf 121506572230805)) (lf 34638307581975) (lf 68725718556701) (lf 14093884496544902529118)) (node (lf 8265006124671624741008) (lf 35738356244527) (lf 6913040483) (lf 3457327)))) (node (node (node (node (lf 1335429) (lf 3506497) (lf 1335429) (lf 1335429)) (lf 6778298403) (lf 106115691372719) (lf 128108474425541)) (node (node (lf 11879456905) (lf 3539315) (lf 11879456905) (lf 11879456905)) (lf 8560118005452542083208) (lf 7315628109) (lf 68726792429645)) (node (node (lf 1253401) (lf 105565330604086) (lf 1253401) (lf 1253401)) (lf 35737416605737) (lf 999917878962176150) (lf 7986798647)) (node (lf 10805829783) (lf 12953526455) (lf 9298167940976811344076) (lf 3482023))) (node (node (node (lf 11074117765) (lf 3375445) (lf 11074117765) (lf 11074117765)) (lf 125905692565637) (lf 9371810785588483047582) (lf 108203214782563847118798918)) (node (node (lf 12013756563) (lf 3473791) (lf 12013756563) (lf 12013756563)) (lf 1417261) (lf 6510223377) (lf 7449960551)) (node (node (lf 101715631349909) (lf 125357211287616) (lf 101715631349909) (lf 101715631349909)) (lf 106114751733905) (lf 15101272217) (lf 8523833403)) (node (lf 35736342732817) (lf 103916399648923) (lf 123710025162911) (lf 3211543))) (node (node (node (lf 92368641532036) (lf 3375457) (lf 92368641532036) (lf 92368641532036)) (lf 127005875314855) (lf 869299194305118368) (lf 7047274597)) (node (node (lf 83418980732527781374738436) (lf 94568469331996) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 8707709976289488486564) (lf 14430134419) (lf 139654017663150)) (node (node (lf 102814874558611) (lf 139652204838996) (lf 102814874558611) (lf 102814874558611)) (lf 12282388643) (lf 53332555817045) (lf 1711436586065690716)) (node (lf 123705863938201) (lf 139100906021037) (lf 12986944728738332016672) (lf 3178789))) (node (node (node (lf 1302673) (lf 3506535) (lf 1302673) (lf 1302673)) (lf 10920940888539839889416) (lf 1630279) (lf 16040960235)) (node (node (lf 47832446984211) (lf 125355600674856) (lf 47832446984211) (lf 47832446984211)) (lf 11879702695) (lf 121510599237781) (lf 1007667)) (node (lf 6936696433977169445004) (lf 11437512780695877238806) (lf 123709890978005) (lf 14093884494345342271550)) (node (lf 2885984291) (lf 35738356211743) (lf 6913024035) (lf 3408183)))) (node (node (node (node (lf 872488965) (lf 3227973) (lf 872488965) (lf 872488965)) (lf 6778331173) (lf 140200686117023) (lf 128108474179749)) (node (node (lf 14027202705) (lf 3219847) (lf 14027202705) (lf 14027202705)) (lf 32438747504683) (lf 14027432077) (lf 130307900350637)) (node (node (lf 18143619751945) (lf 123157516910646) (lf 18143619751945) (lf 18143619751945)) (lf 3288702993) (lf 53332287348821) (lf 1900728)) (node (lf 12819095707) (lf 106115288604825) (lf 53332690034775) (lf 3178761))) (node (node (node (lf 13221798021) (lf 3490133) (lf 13221798021) (lf 13221798021)) (lf 30239724216359) (lf 1441187619047604256) (lf 131407277777123)) (node (node (lf 1677893651) (lf 92369177608216) (lf 1677893651) (lf 1677893651)) (lf 11068532859376786243596) (lf 14027423888) (lf 7449927727)) (node (node (lf 7969714099905612644488) (lf 1736788) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 864788446912512144) (lf 6376087579) (lf 16980599003)) (node (lf 53328528744465) (lf 138001528610971) (lf 1144037465621479582) (lf 3408153))) (node (node (node (lf 9887797121270329483268) (lf 3514795) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 127005875364007) (lf 1613893) (lf 15638257893)) (node (node (lf 86321931657349) (lf 117658213859356) (lf 86321931657349) (lf 86321931657349)) (lf 8707709976289488437388) (lf 51132995624981) (lf 7449747505)) (node (node (lf 981886983952621714) (lf 138552827412566) (lf 981886983952621714) (lf 981886983952621714)) (lf 837769598262853778) (lf 68725718605853) (lf 139105000063196)) (node (lf 106113677861009) (lf 139101174472861) (lf 123710025179297) (lf 3408169))) (node (node (node (lf 1187857) (lf 3244399) (lf 1187857) (lf 1187857)) (lf 128104984289447) (lf 1884359) (lf 16040943787)) (node (node (lf 100615582834835) (lf 100067101294636) (lf 100615582834835) (lf 100615582834835)) (lf 12819226795) (lf 990909030104334484) (lf 13651140118577370775602)) (node (lf 8117414155484147122316) (lf 101717107859607) (lf 121510733455517) (lf 140203706269886)) (node (lf 11208532131) (lf 69823216705591) (lf 15772475619) (lf 3522871)))) (node (node (node (node (lf 1409392645) (lf 3342663) (lf 1409392645) (lf 1409392645)) (lf 6778298373) (lf 140200551866543) (lf 1044961022799544484)) (node (node (lf 3422724115) (lf 3441021) (lf 3422724115) (lf 3422724115)) (lf 102816082665643) (lf 15906611405) (lf 130307497500845)) (node (node (lf 10330573015638421454856) (lf 139650191573046) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 4362477585) (lf 123709622509781) (lf 15571026104)) (node (lf 14966841503) (lf 864792845495894168) (lf 69825498701855) (lf 3195149))) (node (node (node (lf 22541666230281) (lf 3424599) (lf 22541666230281) (lf 22541666230281)) (lf 56628540203047) (lf 175926222913568) (lf 128108608413863)) (node (node (lf 1946361877) (lf 116558433779736) (lf 1946361877) (lf 1946361877)) (lf 103915460059301) (lf 6107603027) (lf 69826438291503)) (node (node (lf 7969822190145161560200) (lf 1884262) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 483379) (lf 16846135515) (lf 17114816699)) (node (lf 88521357631641) (lf 9224227824150620029082) (lf 53332690051105) (lf 3522841))) (node (node (node (lf 112710479126669) (lf 3424613) (lf 112710479126669) (lf 112710479126669)) (lf 1035927981531652258) (lf 1459221259950268420) (lf 128108541542568)) (node (node (lf 954846693886673028) (lf 138548935098396) (lf 954846693886673028) (lf 954846693886673028)) (lf 4228259887) (lf 12544200349672429731860) (lf 1657385142991847472)) (node (node (lf 10478164982626875768844) (lf 138553498501216) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 3355738132) (lf 68725987057741) (lf 139104060407996)) (node (lf 7084274890716363292816) (lf 1135011022429847708) (lf 1013431976714698912) (lf 3195179))) (node (node (node (lf 5435957257) (lf 3441009) (lf 5435957257) (lf 5435957257)) (lf 128104984289445) (lf 1925325) (lf 8389501035)) (node (node (lf 118209782161559) (lf 116559775957036) (lf 118209782161559) (lf 118209782161559)) (lf 16040583343) (lf 103367511432038939215151126) (lf 1859795)) (node (lf 4228128799) (lf 7010591510958326464662) (lf 123709890928797) (lf 3195139)) (node (lf 12013854883) (lf 69823216672799) (lf 1876069) (lf 3522875))))) (node (node (node (node (node (lf 286725) (lf 3408193) (lf 286725) (lf 286725)) (lf 2751766563) (lf 106115691405487) (lf 13134550210374361710628)) (node (node (lf 10805715085) (lf 3359091) (lf 10805715085) (lf 10805715085)) (lf 6789194545579406164104) (lf 6241787981) (lf 7315693613)) (node (node (lf 963857191877664914) (lf 138550008840236) (lf 963857191877664914) (lf 963857191877664914)) (lf 35737416622121) (lf 122610110881943) (lf 8523800663)) (node (lf 6375596055) (lf 855784546461073558) (lf 121510330736797) (lf 3293443))) (node (node (node (lf 10000343173) (lf 3342667) (lf 10000343173) (lf 10000343173)) (lf 95119098552453) (lf 9371810785588751548590) (lf 61029808365639)) (node (node (lf 14161191059) (lf 3383707) (lf 14161191059) (lf 14161191059)) (lf 129205167022243) (lf 6510223437) (lf 1135037413930401964)) (node (node (lf 101715631349911) (lf 116561118134336) (lf 101715631349911) (lf 101715631349911)) (lf 106114751766697) (lf 15101272277) (lf 8389615675)) (node (lf 53330676293663) (lf 11585104749883086422042) (lf 123710025195735) (lf 3260687))) (node (node (node (lf 92919001325701) (lf 3211615) (lf 92919001325701) (lf 92919001325701)) (lf 127004935774371) (lf 106115288670369) (lf 1071984270166769830)) (node (node (lf 1946329093) (lf 138548666662936) (lf 1946329093) (lf 1946329093)) (lf 130304812916909) (lf 14698586323) (lf 140203773452463)) (node (node (lf 10404369013426501148690) (lf 125358553464916) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 3691405331) (lf 14698569883) (lf 1711436586065690716)) (node (lf 123708011454623) (lf 106115557187741) (lf 12986944728738600517712) (lf 3391773))) (node (node (node (lf 253969) (lf 3408231) (lf 253969) (lf 253969)) (lf 26940786647049) (lf 125358554316997) (lf 7449960491)) (node (node (lf 30238650343447) (lf 116559507521576) (lf 30238650343447) (lf 30238650343447)) (lf 7449468967) (lf 121510330785989) (lf 974899)) (node (node (lf 121506572230797) (lf 139653412798566) (lf 121506572230797) (lf 121506572230797)) (lf 65425170161703) (lf 68725718491165) (lf 14093884496544902529086)) (node (lf 8265006124671490523280) (lf 35738356244511) (lf 7181475939) (lf 3178801)))) (node (node (node (node (lf 1335443) (lf 3522881) (lf 1335443) (lf 1335443)) (lf 3020234789) (lf 106115691372703) (lf 130307497681093)) (node (node (lf 14026940553) (lf 3252619) (lf 14026940553) (lf 14026940553)) (lf 8560118009301034123400) (lf 14027432133) (lf 68726792429613)) (node (node (lf 18143619768341) (lf 1490998) (lf 18143619768341) (lf 18143619768341)) (lf 3288703017) (lf 972895731106496662) (lf 7986667575)) (node (lf 12819112095) (lf 101717107875993) (lf 8265136760400524181660) (lf 3514795))) (node (node (node (lf 13221601413) (lf 3391829) (lf 13221601413) (lf 13221601413)) (lf 1368103) (lf 9371806279240076607646) (lf 108203214782563847118798886)) (node (node (lf 14161240211) (lf 3506559) (lf 14161240211) (lf 14161240211)) (lf 26941055131685) (lf 1513262256791060496) (lf 8523735147)) (node (node (lf 101715094446217) (lf 126456722931776) (lf 101715094446217) (lf 101715094446217)) (lf 864788446912544936) (lf 1794139) (lf 8255266875)) (node (lf 53328528777233) (lf 105015911276715) (lf 140202833862815) (lf 3227927))) (node (node (node (lf 92369178402948) (lf 3408225) (lf 92369178402948) (lf 92369178402948)) (lf 100617059360931) (lf 869299194305052832) (lf 57731273498665)) (node (node (lf 86321931657363) (lf 100066027552796) (lf 86321931657363) (lf 86321931657363)) (lf 8707655931444491223180) (lf 14698569875) (lf 139654017630382)) (node (node (lf 120409073885339) (lf 123159664394326) (lf 120409073885339) (lf 120409073885339)) (lf 12282388627) (lf 68725987057755) (lf 1711436586065690716)) (node (lf 106113677893777) (lf 139100906021021) (lf 12986944727638820388896) (lf 3227943))) (node (node (node (lf 1433745) (lf 3539303) (lf 1433745) (lf 1433745)) (lf 10920940892388331929608) (lf 21878194247) (lf 15906726115)) (node (node (lf 47832447049751) (lf 126455112319016) (lf 47832447049751) (lf 47832447049751)) (lf 12819243183) (lf 990910679573217476) (lf 811091)) (node (lf 8117288054694580748428) (lf 93696104730988573316399126) (lf 139103322218715) (lf 140204511707358)) (node (lf 6644080675) (lf 69823350956087) (lf 15504023779) (lf 3424567)))) (node (node (node (node (lf 1409359877) (lf 3342661) (lf 1409359877) (lf 1409359877)) (lf 55528088969221) (lf 105015911309487) (lf 130307497435301)) (node (node (lf 7674638256168252833928) (lf 3375485) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 10994520702001000833058) (lf 14832738501) (lf 139104127639725)) (node (node (lf 10330320810210796666888) (lf 125356540198966) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 35737416572945) (lf 48934106603545) (lf 1769656)) (node (lf 14966579355) (lf 12953526441) (lf 69825498701915) (lf 3211529))) (node (node (node (lf 7231862348606289805445) (lf 3539285) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 56628003282983) (lf 175926223028272) (lf 128108608643239)) (node (node (lf 46730922074131) (lf 100065759117336) (lf 46730922074131) (lf 46730922074131)) (lf 97318390292645) (lf 15034097808) (lf 8523735087)) (node (node (lf 7969822190145161576596) (lf 1753174) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 864788446778294416) (lf 104576584825608357357961242) (lf 16980598971)) (node (lf 53330676293657) (lf 102816351084699) (lf 1144036915530088606) (lf 3424537))) (node (node (node (lf 86321394720901) (lf 3539297) (lf 86321394720901) (lf 86321394720901)) (lf 819750800968704162) (lf 55531042086981) (lf 128108608659625)) (node (node (lf 117108525703317) (lf 123155772080156) (lf 117108525703317) (lf 117108525703317)) (lf 1433647) (lf 48933972254741) (lf 1657385143260479568)) (node (node (lf 1286173) (lf 139652339056726) (lf 1286173) (lf 1286173)) (lf 3422855189) (lf 53332555767885) (lf 139105000063164)) (node (lf 123705863905425) (lf 139100905906333) (lf 1013431976714764496) (lf 3424553))) (node (node (node (lf 1140957193) (lf 3285391) (lf 1140957193) (lf 1140957193)) (lf 101716168335497) (lf 745549) (lf 9224444023324234498218)) (node (node (lf 118207768879251) (lf 102266124582956) (lf 118207768879251) (lf 118207768879251)) (lf 16040452267) (lf 990910679573102740) (lf 2056419)) (node (lf 8117414157133615890572) (lf 105015642841255) (lf 139103053766813) (lf 1148555359906676926)) (node (lf 11476967587) (lf 69823216705583) (lf 15504007331) (lf 3359035)))) (node (node (node (node (lf 2483200005) (lf 3162443) (lf 2483200005) (lf 2483200005)) (lf 88255274378863047984037892) (lf 140200551866527) (lf 1062975421309026468)) (node (node (lf 5570207763) (lf 3473789) (lf 5570207763) (lf 5570207763)) (lf 102815948431523) (lf 14832738445) (lf 139104127393965)) (node (node (lf 10330573015638421438472) (lf 1523770) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 91880723694654925561987088) (lf 14564384981) (lf 2056315)) (node (lf 1318945) (lf 1531963) (lf 69825364451415) (lf 3244301))) (node (node (node (lf 1188963496839159812) (lf 3490135) (lf 1188963496839159812) (lf 1188963496839159812)) (lf 10846928735012546469922) (lf 106115691421881) (lf 131407143526567)) (node (node (lf 46731190542357) (lf 117657945423896) (lf 46731190542357) (lf 46731190542357)) (lf 130303739125925) (lf 5704933395) (lf 13503584176538450182190)) (node (node (lf 1269787) (lf 2064508) (lf 1269787) (lf 1269787)) (lf 417827) (lf 14832853147) (lf 16846250171)) (node (lf 106113677910173) (lf 9224227824150619963546) (lf 53332690018385) (lf 3195163))) (node (node (node (lf 95118293049477) (lf 3457381) (lf 95118293049477) (lf 95118293049477)) (lf 1384489) (lf 125908377247941) (lf 1925227)) (node (node (lf 1237015) (lf 94569274638376) (lf 1237015) (lf 1237015)) (lf 7449485359) (lf 12544182333624451366932) (lf 1657384043480219696)) (node (node (lf 88521223397525) (lf 126459138850916) (lf 88521223397525) (lf 88521223397525)) (lf 3355738132) (lf 53332555702301) (lf 2089087)) (node (lf 8264866511433774596240) (lf 1135012671898615964) (lf 1013431976446263456) (lf 3309867))) (node (node (node (lf 3288604689) (lf 3457393) (lf 3288604689) (lf 3288604689)) (lf 128105521160357) (lf 1925339) (lf 68726792478821)) (node (node (lf 100615985488019) (lf 117659287601196) (lf 100615985488019) (lf 100615985488019)) (lf 8781505959783715651750) (lf 103367511432038939215052822) (lf 1859763)) (node (lf 6375612447) (lf 855785096552530086) (lf 139103322218701) (lf 3227907)) (node (lf 15235080355) (lf 96111964126363120197550110) (lf 57731139018789) (lf 3277119))))) (node (node (node (node (node (lf 141839281831940) (lf 3440961) (lf 141839281831940) (lf 141839281831940)) (lf 55528088969251) (lf 106115691405471) (lf 13134568226422339960868)) (node (node (lf 14026940557) (lf 3391859) (lf 14026940557) (lf 14026940557)) (lf 8560118009301034123428) (lf 6241755205) (lf 8389501005)) (node (node (lf 963870386419859607) (lf 139649520484396) (lf 963870386419859607) (lf 963870386419859607)) (lf 3288719401) (lf 119311441649815) (lf 8523800631)) (node (lf 6375858207) (lf 106115288719529) (lf 139103053717661) (lf 3326211))) (node (node (node (lf 11074084997) (lf 3178833) (lf 11074084997) (lf 11074084997)) (lf 125905692598437) (lf 9371810785588751548574) (lf 61029808365607)) (node (node (lf 10403111059) (lf 3408255) (lf 10403111059) (lf 10403111059)) (lf 1053937981860438178) (lf 53331750395921) (lf 1135037413527748780)) (node (node (lf 119307817394327) (lf 117660629778496) (lf 119307817394327) (lf 119307817394327)) (lf 97318390276241) (lf 123709622493337) (lf 8523833451)) (node (lf 35736342732825) (lf 105016045559987) (lf 140202833862875) (lf 3326223))) (node (node (node (lf 92919001391241) (lf 3318163) (lf 92919001391241) (lf 92919001391241)) (lf 100617059377319) (lf 7121298999747529801888) (lf 1071983720075411622)) (node (node (lf 5704491029) (lf 139648178307096) (lf 5704491029) (lf 5704491029)) (lf 130303739076749) (lf 14295916691) (lf 139654017663206)) (node (node (lf 87421711769747) (lf 126458065109076) (lf 87421711769747) (lf 87421711769747)) (lf 3959840787) (lf 9224371956933029675162) (lf 208915598884972)) (node (lf 88521223381137) (lf 139101174472891) (lf 12986944728738600517664) (lf 3522845))) (node (node (node (lf 385055) (lf 3424615) (lf 385055) (lf 385055)) (lf 57727112224777) (lf 116561924366468) (lf 7181459499)) (node (node (lf 47830836387863) (lf 117659019165736) (lf 47830836387863) (lf 47830836387863)) (lf 7449600047) (lf 117112149942421) (lf 1007715)) (node (node (lf 121506840682637) (lf 139654889193596) (lf 121506840682637) (lf 121506840682637)) (lf 11437512784544503578662) (lf 105180088500219139439820828) (lf 14093884496544902398014)) (node (lf 1335331) (lf 69823350956091) (lf 6778806307) (lf 3211569)))) (node (node (node (node (lf 10872832132) (lf 3547567) (lf 10872832132) (lf 10872832132)) (lf 55528357437477) (lf 140200686117047) (lf 130307766132933)) (node (node (lf 11879587985) (lf 3449251) (lf 11879587985) (lf 11879587985)) (lf 8560118009301034107016) (lf 14832771277) (lf 68726792233005)) (node (node (lf 13745439023113) (lf 116560447045686) (lf 13745439023113) (lf 13745439023113)) (lf 35737416605713) (lf 999917878962077846) (lf 15638143161)) (node (lf 14966595743) (lf 12416639145) (lf 9298167940976811278492) (lf 3547567))) (node (node (node (lf 11074183301) (lf 3424597) (lf 11074183301) (lf 11074183301)) (lf 30239321546787) (lf 1581121) (lf 108203214755541699262988326)) (node (node (lf 7748434236364146507923) (lf 3539327) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11068262641749675245580) (lf 123709085556881) (lf 7449960495)) (node (node (lf 119309428072601) (lf 138551351017536) (lf 119309428072601) (lf 119309428072601)) (lf 797232803100295312) (lf 6376104027) (lf 17114833147)) (node (lf 53330676293661) (lf 105015911276699) (lf 140202699612375) (lf 3277079))) (node (node (node (lf 1155085) (lf 3440993) (lf 1155085) (lf 1155085)) (lf 127005338427555) (lf 869299194036617376) (lf 7047274537)) (node (node (lf 117108257235091) (lf 1277980) (lf 117108257235091) (lf 117108257235091)) (lf 8707709976289488486540) (lf 981902380739747986) (lf 7449976937)) (node (node (lf 120409073868947) (lf 125358687682646) (lf 120409073868947) (lf 120409073868947)) (lf 12550824099) (lf 53332555816989) (lf 208915598770268)) (node (lf 123705863938193) (lf 106115557073053) (lf 123710025212121) (lf 3260711))) (node (node (node (lf 1433759) (lf 3359083) (lf 1433759) (lf 1433759)) (lf 10920940892388331913224) (lf 21878325319) (lf 15906726059)) (node (node (lf 10256777031044749778962) (lf 138549740404776) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 16040468655) (lf 990910679573217428) (lf 811059)) (node (lf 8117414157133615939732) (lf 105015777091751) (lf 123709890977949) (lf 140204511707326)) (node (lf 2886000675) (lf 69823350956079) (lf 15772459235) (lf 3473719)))) (node (node (node (node (lf 2483101701) (lf 3211591) (lf 2483101701) (lf 2483101701)) (lf 3020201989) (lf 105015911309471) (lf 1062977070778040516)) (node (node (lf 1543675923) (lf 3391869) (lf 1543675923) (lf 1543675923)) (lf 10994736874783114616866) (lf 15906480325) (lf 139104127590605)) (node (node (lf 10330573015638421454868) (lf 126456051843126) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 4362477609) (lf 53332287348761) (lf 15571026104)) (node (lf 12819095703) (lf 12953526425) (lf 69825498701911) (lf 3227913))) (node (node (node (lf 1122313) (lf 3359063) (lf 1122313) (lf 1122313)) (lf 56628540153895) (lf 175926223028256) (lf 131407277777095)) (node (node (lf 1946329107) (lf 105563317338136) (lf 1946329107) (lf 1946329107)) (lf 103915728511147) (lf 1728595) (lf 69826438324327)) (node (node (lf 7969822186296669536392) (lf 1835104) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1466419) (lf 14967087323) (lf 17114816747)) (node (lf 53330676293649) (lf 7010609527555859234970) (lf 1843297) (lf 3473689))) (node (node (node (lf 95117487743109) (lf 3375461) (lf 95117487743109) (lf 95117487743109)) (lf 1035923583082487970) (lf 55531042021381) (lf 15638257833)) (node (node (lf 117108257235077) (lf 125354795368476) (lf 117108257235077) (lf 117108257235077)) (lf 3288719403) (lf 51132995510293) (lf 1657385143260479536)) (node (node (lf 51129237069845) (lf 125359358771296) (lf 51129237069845) (lf 51129237069845)) (lf 409636) (lf 68725987057749) (lf 139104999932092)) (node (lf 123708011454617) (lf 1135012671898730668) (lf 8302034753247350751392) (lf 3457321))) (node (node (node (lf 2214731785) (lf 3375473) (lf 2214731785) (lf 2214731785)) (lf 128105521160359) (lf 181426532859980) (lf 1941613)) (node (node (lf 100615985504407) (lf 105564659515436) (lf 100615985504407) (lf 100615985504407)) (lf 12819226791) (lf 1761367) (lf 2056403)) (node (lf 2214846491) (lf 105015642841239) (lf 123709890928845) (lf 3162371)) (node (lf 15235063971) (lf 69823216705567) (lf 15772442787) (lf 3391803)))) (node (node (node (node (lf 4630683653) (lf 3195211) (lf 4630683653) (lf 4630683653)) (lf 95119098552483) (lf 140200551833775) (lf 1062977070777794724)) (node (node (lf 1812127763) (lf 3506557) (lf 1812127763) (lf 1812127763)) (lf 129204227498147) (lf 15906480269) (lf 1135037413930598604)) (node (node (lf 101715094462613) (lf 126456320278586) (lf 101715094462613) (lf 101715094462613)) (lf 97318524526761) (lf 119311441764505) (lf 8523849851)) (node (lf 35736342749213) (lf 11584834533905444192282) (lf 69825364418591) (lf 3162383))) (node (node (node (lf 1188972292932182020) (lf 3539287) (lf 1188972292932182020) (lf 1188972292932182020)) (lf 10847144907794660253730) (lf 106115691421873) (lf 1071984270166999238)) (node (node (lf 1677893637) (lf 123155503644696) (lf 1677893637) (lf 1677893637)) (lf 103915460059277) (lf 6107619411) (lf 140203773485287)) (node (node (lf 32437539397651) (lf 2080894) (lf 32437539397651) (lf 32437539397651)) (lf 417811) (lf 14967070931) (lf 16846119099)) (node (lf 123705863954589) (lf 9224218816401005428890) (lf 53332690018337) (lf 3244315))) (node (node (node (lf 112710479093893) (lf 3506533) (lf 112710479093893) (lf 112710479093893)) (lf 26940786663461) (lf 117111747289221) (lf 7449976939)) (node (node (lf 17044108140563) (lf 100066832859176) (lf 17044108140563) (lf 17044108140563)) (lf 4228243499) (lf 12544200348022960848916) (lf 1007735)) (node (node (lf 88521223397517) (lf 138553766936676) (lf 88521223397517) (lf 88521223397517)) (lf 294932) (lf 68725987057693) (lf 69827243663423)) (node (lf 8265006124671624773784) (lf 1564735) (lf 1013430876934635680) (lf 3440941))) (node (node (node (lf 5436088337) (lf 3482023) (lf 5436088337) (lf 5436088337)) (lf 128104447385737) (lf 15705260236) (lf 68726792478765)) (node (node (lf 118209782145171) (lf 123156845821996) (lf 118209782145171) (lf 118209782145171)) (lf 1450033) (lf 122610110882003) (lf 1728691)) (node (lf 4228112411) (lf 855785096552530070) (lf 123709890863261) (lf 3252619)) (node (lf 15235113123) (lf 96114251527134608856825886) (lf 59930162274341) (lf 3326271))))) (node (node (node (node (node (lf 1204357) (lf 3473729) (lf 1204357) (lf 1204357)) (lf 3020202019) (lf 140200686117051) (lf 130307766132963)) (node (node (lf 10805715081) (lf 3424627) (lf 10805715081) (lf 10805715081)) (lf 8560081976655523119240) (lf 7315497029) (lf 8389500973)) (node (node (lf 963870386419851410) (lf 102266795671606) (lf 963870386419851410) (lf 963870386419851410)) (lf 4362477615) (lf 999917878962176198) (lf 7986798679)) (node (lf 10805829787) (lf 106115288719513) (lf 139103053652125) (lf 3350935))) (node (node (node (lf 13221568645) (lf 3342673) (lf 13221568645) (lf 13221568645)) (lf 125905424130181) (lf 9371810785588751483038) (lf 61029808136231)) (node (node (lf 12013723795) (lf 3441023) (lf 12013723795) (lf 12013723795)) (lf 1053944579064422562) (lf 5436448785) (lf 1957999)) (node (node (lf 119307280507017) (lf 123158187999296) (lf 119307280507017) (lf 119307280507017)) (lf 106114751766673) (lf 14564368537) (lf 8523833435)) (node (lf 53328528777241) (lf 138001528627387) (lf 140202833862871) (lf 3178773))) (node (node (node (lf 83572548509828) (lf 3342687) (lf 83572548509828) (lf 83572548509828)) (lf 127005338443943) (lf 869299194305118384) (lf 1908841)) (node (node (lf 5704425477) (lf 92369446043676) (lf 5704425477) (lf 5704425477)) (lf 6936768500368374268044) (lf 14698602707) (lf 131407344877742)) (node (node (lf 102815008792731) (lf 138552693194836) (lf 102815008792731) (lf 102815008792731)) (lf 12550856883) (lf 1810525) (lf 208915598884956)) (node (lf 106113677893785) (lf 103916399599773) (lf 12986944728738600452128) (lf 3178785))) (node (node (node (lf 148437157003280) (lf 3457383) (lf 148437157003280) (lf 148437157003280)) (lf 10920940892388331929636) (lf 125358017388676) (lf 109412288176133265261609002)) (node (node (lf 47832447000599) (lf 123156577386536) (lf 47832447000599) (lf 47832447000599)) (lf 91277957943850287122169894) (lf 121510599237829) (lf 1007699)) (node (lf 121508719763613) (lf 11437512784544503578646) (lf 105181121517887267174711324) (lf 14093884496544365527102)) (node (lf 2617548835) (lf 35738356211759) (lf 7181492323) (lf 3359031)))) (node (node (node (node (lf 1089541) (lf 3178821) (lf 1089541) (lf 1089541)) (lf 2751766533) (lf 140200686117039) (lf 130307766132901)) (node (node (lf 14027071633) (lf 3187075) (lf 14027071633) (lf 14027071633)) (lf 1400875) (lf 15906513101) (lf 139104127639781)) (node (node (lf 48929945346069) (lf 117659958689846) (lf 48929945346069) (lf 48929945346069)) (lf 4362477613) (lf 1777753) (lf 1900760)) (node (lf 10671579287) (lf 12416639129) (lf 1826911) (lf 3383707))) (node (node (node (lf 13221666949) (lf 3473749) (lf 13221666949) (lf 13221666949)) (lf 56627600613411) (lf 35738356162593) (lf 108203214782563847118569510)) (node (node (lf 1220629) (lf 85772107743256) (lf 1220629) (lf 1220629)) (lf 11068532859376786292772) (lf 15034097868) (lf 8523735143)) (node (node (lf 6789122479188201341064) (lf 139650862661696) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 864788446912544912) (lf 6241869851) (lf 16980599019)) (node (lf 35736342700049) (lf 105015911211163) (lf 1008928926708973726) (lf 3375385))) (node (node (node (lf 9887797112474236461060) (lf 3490145) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 127005875298467) (lf 869298094524989600) (lf 7047258153)) (node (node (lf 117108525670547) (lf 116558702215196) (lf 117108525670547) (lf 117108525670547)) (lf 8707709974640019669132) (lf 1744981) (lf 7449976881)) (node (node (lf 981871590655615122) (lf 126458199326806) (lf 981871590655615122) (lf 981871590655615122)) (lf 12550824083) (lf 68725718605909) (lf 139104127525053)) (node (lf 123708011454621) (lf 139101174472877) (lf 123710025212065) (lf 3375401))) (node (node (node (lf 11678236816) (lf 3391851) (lf 11678236816) (lf 11678236816)) (lf 92919941079177) (lf 1753287) (lf 16040943843)) (node (node (lf 10256777044239291965458) (lf 139649252048936) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 11745452199) (lf 972894631594852500) (lf 679987)) (node (lf 8117414157133615939724) (lf 105015777091735) (lf 139103053766869) (lf 140204511576254)) (node (lf 6644129827) (lf 69823350956063) (lf 15369789603) (lf 3506487)))) (node (node (node (node (lf 4630585349) (lf 3227975) (lf 4630585349) (lf 4630585349)) (lf 6778363941) (lf 140200551866551) (lf 1062977070778040484)) (node (node (lf 1812111379) (lf 3416479) (lf 1812111379) (lf 1812111379)) (lf 10994736881380318601250) (lf 13758931085) (lf 139104127590573)) (node (node (lf 10330573011789929414664) (lf 138550679928886) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 3288670225) (lf 53332287332377) (lf 15571026104)) (node (lf 14966579351) (lf 12416524441) (lf 53332690001951) (lf 3178765))) (node (node (node (lf 22541666164741) (lf 3408215) (lf 22541666164741) (lf 22541666164741)) (lf 30239724199971) (lf 1441187619047604256) (lf 131407277777063)) (node (node (lf 5704425491) (lf 1245208) (lf 5704425491) (lf 5704425491)) (lf 97318390292621) (lf 5839167571) (lf 69826438324271)) (node (node (lf 7969822190145161576584) (lf 1867876) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 450611) (lf 14832853203) (lf 17114816731)) (node (lf 87046200935750735069642768) (lf 9224227824150620029098) (lf 53332690051153) (lf 3490073))) (node (node (node (lf 95118293082253) (lf 3391845) (lf 95118293082253) (lf 95118293082253)) (lf 1035927981531660455) (lf 1459212463857246212) (lf 15638241449)) (node (node (lf 117108525670533) (lf 126454307012636) (lf 117108525670533) (lf 117108525670533)) (lf 3288719399) (lf 12544200349672429731908) (lf 1657385143260282928)) (node (node (lf 10478164982626875818004) (lf 126458870415456) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 409620) (lf 53332555767837) (lf 1139548160517701820)) (node (lf 123708011454609) (lf 1135012671898730652) (lf 1013431976714764448) (lf 3522857))) (node (node (node (lf 3288473609) (lf 3408241) (lf 3288473609) (lf 3288473609)) (lf 128104447402121) (lf 1794253) (lf 7315742821)) (node (node (lf 118208171548823) (lf 1409068) (lf 118208171548823) (lf 118208171548823)) (lf 16040452263) (lf 103367511432038939215151174) (lf 2056371)) (node (lf 2214846487) (lf 105015642742935) (lf 139103322218709) (lf 3187075)) (node (lf 11476983971) (lf 69823216672815) (lf 1053968771944571042) (lf 3440955)))) (node (node (node (node (lf 4630814725) (lf 3244363) (lf 4630814725) (lf 4630814725)) (lf 125905424130211) (lf 140200551833759) (lf 1892455)) (node (node (lf 10134659219) (lf 3539325) (lf 10134659219) (lf 10134659219)) (lf 129205167038635) (lf 8707854109071898083468) (lf 1135037413930598572)) (node (node (lf 119307280507029) (lf 138550948364346) (lf 119307280507029) (lf 119307280507029)) (lf 106114751783085) (lf 15101272279) (lf 8389615723)) (node (lf 53328528793629) (lf 11585104751532957909034) (lf 12913153249393756520478) (lf 3211535))) (node (node (node (lf 84122371432581) (lf 3490139) (lf 84122371432581) (lf 84122371432581)) (lf 96218610196643) (lf 106115691389105) (lf 1071984270166999206)) (node (node (lf 46730922074117) (lf 125354526933016) (lf 46730922074117) (lf 46730922074117)) (lf 130303739125901) (lf 5839151123) (lf 131407411994799)) (node (node (lf 50031738724379) (lf 117661971955796) (lf 50031738724379) (lf 50031738724379)) (lf 3959873587) (lf 16846151899) (lf 2072701)) (node (lf 106113677910169) (lf 9224227823600260169882) (lf 53332689952801) (lf 3277083))) (node (node (node (lf 112711552966797) (lf 3539301) (lf 112711552966797) (lf 112711552966797)) (lf 22542605918217) (lf 125907840311429) (lf 7315742763)) (node (node (lf 30238247673875) (lf 105564391079976) (lf 30238247673875) (lf 30238247673875)) (lf 7449468971) (lf 12544200349672429617172) (lf 974947)) (node (node (lf 121506840682651) (lf 139653278580836) (lf 121506840682651) (lf 121506840682651)) (lf 1499191) (lf 68725718556749) (lf 69826975096895)) (node (lf 8265006124671624773776) (lf 35738356244535) (lf 1859683) (lf 3522861))) (node (node (node (lf 5436219409) (lf 3506545) (lf 5436219409) (lf 5436219409)) (lf 128105521225897) (lf 1679437) (lf 8389501029)) (node (node (lf 118209782210711) (lf 125355869110316) (lf 118209782210711) (lf 118209782210711)) (lf 35737416622125) (lf 119311441748167) (lf 137454121795762)) (node (lf 6375596059) (lf 828762948696850582) (lf 139103322218653) (lf 3260675)) (node (lf 8338730055520019054755) (lf 96114251522628260181950494) (lf 13134568226422340206660) (lf 3350935))))))
set_option maxRecDepth 524288 in
private def p2478545 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x25e258dc55509b110c61ef833f0862263c5824b198dce136258bc33706a92c5607180df13112c4e1088b11866e0d62587c359161b1bbc26c4b0b8e96299426c4b098a3e1c4a583c74513a61b6a4f8c24113e12c16073870b06cd2c0e32b861896030c9c18f806e8fc70c6c3f180669447069c2e5485b9446216a3f3c67f0e891ece44687b28f73148c275478d8f1a1ee23cfc79f00cd1e3e3f3878f100210d257fc5e10c512bf61ca899495f70e5c4ca4af98dea177424584ea95ef064c0a84af5900a1fac55947d580be0b3a3c4c7890fa92bce34d8ac295e309241bd4aef891e12343ac47d3911a1f4a576c3dd06f9262e136843713161f4a40fc81f08e92bae50787d095d31cb449e4ae7871a0df2572c0c115c7145c0d98114957f029455f4ae1872e148438a4adf8c061bac26d4add87ba0dea56dc39515b314843894ad7871e2b56294871295a70f3c3ac4ad187160df2567c6410c7a0bdc3644acd8ca6185a565c0c109b50486090828295931a5430b4ac784820dea562c45b0c352086420878188ea1e044104ac380be0b42560c2ef03ee0a9a55fc18f02a11ede42887b6957b262c3d94abb8e961b943004ab98a42280255bc3c9053e0b3a0e9c339135107060e081d2956b03e41bf4ab38e1208d41b24aad861e1a1c5564ab18c8e17fc30285e1042e0844480865511b52abe035832708561132556c72307be1d1444ac99b0865215e42b88950c021b943a24aab8c9608d41334a038dd21b8c5014aa78dfe0efc2618aa695530edc1da873d154f063c0a74aa5836627843a2481b894612a423a804f1036223c3cb4a958ade2a52551c5770a4613ca550c0c106b920d64518834953f0d1c20083b8953b126454dc66d08f920960e88329072211323bbc0670f3a1ddc41284aa87ff019c1ff87fb8f4621cc3fd4a998cae089c14447a7811a01ba064c00501921dd444787a6952f08a4110800c95271bd45494a95898613c2549c4eb0e5e1cc4548c45b08f92a3e11384610c31168e2d184c70a0d2a3607a806e95170fac21949b7936e1fca544c4c309d52a1e4c68892950b03542774a83811a0bb40374a818eee206c23a4a7f8d5e16543b34a7d86720d5253dc5e10c0129e6448877894ef0c6425486da94eb0ee42a0877294e71c743a24a7186720d6a0f1c6690d920be417983b683bb077403481e294df01dc03a843694db064c2a085b08ed312dc27c47678ed21b743b34a6b8e520e7a534c6e30dd21d92533c6e906a9299644c882d911a20b2531c70507e20d9a530c6e90e8d297e52a806f14bb051c20a83b894ab0a6452a4a5b872a1c4a52cc4b90a9e137252bc6af0da5207640e847494ab104c1db4a538832106c0374a518b4e1dba527c29b077929360698a4b8b0a13042764a498e661ce44b2440588061012523c5950ec929160c38a4387720ef4517c18b145d290618e806e947f0f2c3aa4379882e0df2156c24508260de214bc2ad0562197c14b4a3d8e5a1d5251dc6f909d928e63978a378e6211f24fbc9cb112521864fb8860946b10041be4a33848a01ba518c34f069a0032517c2f100dd28b62f586148f87225c3e14a2b892a124c3a847198a521c62514c72d0ea1289e39c83be944b1c8c3a34a2390fa226a11fc21d063a08fc1434a2184820d241bf4405880a01ba417c85b10fa20ba50fc8770db528761228a1b88120e0250cc2eb142f062c0374a158642091414547c58f1a1f12509c32100dd284643b8a0f912e215a506c4c309d905662ae8158941715843a54a098caa24e24ebc7a90f7722443dd482b93ae20aa503c6970ea51f6644887d8940b13140564859911a2162312c6250ec51f3643987cc940726ec2194a018ca21c3a4ffc9cb109127f64c687ce93f7064c0a749f98a361c4a4fbc8a310e927d608a87e711461eba4f9c06708ea1e7c448881c8b1b11ec2c649f186f60dfc0ca810293df1be4270861893db15e427649eb8ea627a63aa86931301279e2c2875493cb15dc27649e38ca21c424f0c99b0871277e2e28809109f214442749dd8a4e1c524edc5c513b322544ebc89710952756260850a93a7266443b49d18daa1d844e7c9cb10e926ee3b188a193762282432c88d10c91fc63c687f0939b195c30b49cb914622824e4c7330dfd271e2ca85c4938b069421c49c3914e1fae44687ea938313e44dfc8a71073223441c49bd89861bfa4ddc8a3100126e6260850691071bc43a38883136f228c44949b5819a131427649b38ac21d1a0e9c1d300dd26c644186f0935f019c01e879d111e1e423d2c8190f0f019c3c387a4935b015c03749ab8aba17124d4c20b06a9269e10b8354934b07dc12c49a384220d524d0c521126520c60d984348f171e2c418499f86720d5a0f9c2d1059a07cc153499d886a266e4018999912e22524cbc38f132b149c389499389961bfa4c8c8a310c1263e400898d91461f9a4c5c88d1009262600280670ef222443cf498786720cdc48d841712151df6002877b8efa1dea4c2c87d10b5260e19b835690171e3440549818ade25fe2c0847c92fb225c415497b80d201ac2104979800a11d43bd888b103d25de2bb875092eb1c8c3a247e38f3a223c3f14973878e0ebc1664971839a06f4037496f8ae6161c23e496d84721ac4315496b81d6165c1f484f90dde0d9a4b4c4a30ab6172a4b3c30f0865) (q (ReplayFast.packedGroup 6 0x12144064c3f8946154c2e1448589b2121426d4c3d86060f842194c3b8d2e1d5a53cca7901dd30e6033879f101e1de425d84d909b6121422c4c3782f205ec3b243f58e5216641fa4be38db61b542518be28f9b1ca41f986b30ec508f6614860508a620320f6c6a70c7d037e394870507be0cfc21a8801131a1fcc4e58a6306ca29ac1d08c310eca1d8c06f80e305c607b42988141047a1f343df4c358cea1d42619c681103d30c61f28bea985f0f3c6064c2d8d5e1c043b04c2b81420362614c6770bc61802613c4b90a9213622dfc6d90b7e1d9a612c6ab0cee1b521fac3f50ec9308e228849e93a3193435789d0984301b40348330983f273c36a4c1d8e5e1a3c3ab4c1b982a24c260cc0b9133d305e301885d0f160d643778aca982b301c45b4c138456036c1c14c119242242c607c3890e2130362278449064e2d4a5b0c20b16c1302e1088aa0981308441ae4c07979a246a602c51f126903fe07f850a980720044e587669803082c1ae4bff87da0fbc3c14bfd8bc2192c3004bfb8e520f945234bf98cd21b1a5fbc09f02052fd60d981a511a52fce41a87ae97e3284436a40ff81fe16c42834bef8e52291a5f6c5eb0ca2185a5f5c72917c10bb617686c697d315242a9847497cf1ca41f28be5886622845f04be38d562032523c703148d2f8638086af0ec52f7e2c9859913e52f7601c81b1023500de01b826897b71cbc3988bd98d2a11f251bca370ea92f5e25d84d897ab1a6c5e9c69308f92f462a985ca979f1c1411886b306ca270c3b14bcd8182267a5e5c0b906ad2f264018bc7862a10ca3edc4a313e5198e3318005800a1f6c14a49d78282275c0764bc5861210ca5e1c3f10e0a0cfc5318bbb06c92f061cc8712977f1d543ac872f0e622ef634d847c977708c41168b1497730c2c36d4bb78fa621e25dac6510bd62ece30c8617092a119255ecabd02352ec6034832c975f1c141b24bad8d7a18f25d5c55d035a055a5d4c18f014a041a5d3c3c700ae0b1a5d2c6f509d92e8e104898897430c1c33c89f2973f1e1c4234b9d8d7a17c43394b9b864a29025ccc347043a09041bf837b01ea104c0378045064a0a0a5cbc40107820e1c2228b0101ea2e3a5cac323072211125c9c46100621a741684b9185361ef423e4b89869e2d742c1814908fa1cec1dc4a5f8e7a1512513c5ed0dfd228e1a38417144d0afe15f82bb0065225e19d833d0ef92246448849b059a125c278489189321254278488f828e10541da488d868e105c445c739076d22261e0831f064e21f2443c5e31361221633f88e890fb101443dc06f028e0ed20a6c53b0e7a0534439c34d077921be37e84f090db231c10888d490a30cdc1b347c9866e0d920a6c73d001a05341a783bc829b0534006421b96721df43e4881f0d12086a422c29f08f920761e38a5e8fff1c2c5c447858ffe1e123fec7ff0ff91f063ff87c0800b2114002477f90e61dfa3e5c88b0f951eae44587aa902f222c40b480d912220723bcc8910ef11e66448879880cf223c03347d7901a1f5a3efc80d0fbd1f8644687e08f43225c3d0479d912e1e723fac8970fe914ce42885329077214441d42e790fa0b9a433c87d10f520fe43e88668ccf228c33346f191121bc23f0c8870de11e8644286f08ccf21b4333479d90de199a299c83f0a650b9e3f082e680cf1e7403347838f42019a002c78300091dfe3bf80048f0b1e1400243fd862a0ff25abc38b16ad2abe0348aae94bf0d1c52f496b8e1625aa53ac73d14e92e262898b8895f315d457c4b8f868e0df24b6c70912d92ade3498ab694ab0d1c52a42ad868e0ab2531c33f14c528561c28a14970b105c5c249a585de26925a1c2f316852e363578b8b8bc218aa5c4c4b701ce13e25c3c7ad07770eec0334a79800a29e43d44b858e721dca5c1c33d0676083c3be47a38f460fea3bcc77900092e0635382fa8ff320343fc47f391461fca50cc08d1431048e1bd812307052dfe37686008eeb001410d8775111e1f224d8c8a313612df605b898896f70a6c1db47bd8e760eda3bdc29d03fd10960a080050ef61ef2211c42500da108a29cc5390a6a1dba586cb0d06ad126e24c849b05992de637b837a96ef0d1c5b9c3c716e52dd61a38b738e760a7c1db4b719162084445f4b6f8e7619a43b64b6d83f21bfa5b5c59d0b3627ca3e3c0670f3a223c3e34b69844a18725b3c06b00d210aa5b2c6bd0ed92d8e06283568ff71c743a343fd860a0c5c1fe87a38ff6019a1ddc8730f450ed61dd86f707692d8610888fe96bf0cdc5594b5d8a7214ec1dc4b5b80ae05a25acc4b709b12d5e1be837b01ea28ca5aac5370a6a141a5a9c40b081201ba5a8c217041623a25a7c33713512d361948a129697107420f806e969302bc1ab4b4781b614225a2c0db0b1e14225a1c67105492d0610e829b058d2cfe14d81fe967b1c743b24b3b80ae07140b94b39911e1dd40024811911620423cac88b0f292cde2f986fe953b1bd43aa87530a6e2a7250ec38514392cd64a9870b12312cce19184469663202c21a48238aba1d1a23ac82308e92cbe0608356965b0844327826c9657046455e843895d717843258aab15d6180242bc89710ad2ca633a8756964f0cdc1b44b258b0a13b2139c37d04e60e0a50bc37f06fa0bd450b4b23963629943a34b218dd21bb43a58b1f90b6180258ec5e70bd2) (ReplayFast.packedGroup 6 0xb5c3154d9f8412086444b87791b3b02d41ab4d9b86aa1bb43014d9984121df26cbc2110c0901e60e581bb00dd01de03b80790db5365603c80750b91364e1008b169b23146c38a4d8f8982146c2764ba187d22e842a585591a21363638f867d0e892e863a3874d0e422e826c5c57108f936260d984389b0f19542384d858c92307a6c1c1cf089d36062aa85171a4135fe42d8a729afb0cdc382871d160a260c3f487eb017226644538a730e8e2cf43b1852d091219744104d7b80d6011a6bcc4711ad135de1f58d75967a22844184d7386322e863428ba09ae308c411689889adf097c08b4d6d832e040269bc3571a6e1d1a6b5c5a70a0e143437a84c9020206543b749ff8eca27fc2e24d698982146c65589d519ee065c2768d678a6a16c205fc0b3017e1de26b2c52317810d061a08368983f2f843578c1e9ac7097444f874684bb0cdc40587f104ba10ca6b0c0d309e5357e1088aea9abb272c6424d5b93962f826acc5271aaf195c38a4d558bd617bc12c4d538caa1c526a8c3971a4d353e2a58d4d8e421d1a6a5c5591a931a143a64d478e8e1d14244854b103d16e638283370b7209761b2825d06a916e638e87e90fd6266445387470b722cf26a2c67517d9350e18a82669a8319fc3024d3f87ba066c2224d3d8ca21c5269dc313036a10e2662c3eb198a1abc18a8a029a73065c0834d37815e151c2764d3586ba0d54699c0bd112d34c63cf87830ef234be44b80b106ad34b633f8211165a1f445078d2b96fe0d5253dc67f042229ea694c38d1a4f195c3884d258d0e1d32691c38d19b534860608d21113220b45864d2194c22cba62ac6a718a9347e108860514ce261268ec64f0422099a68dc33d0ef13466100835c9a2f02bc1ae4d1587da0fbc4f94d138c9a1ac436c4d0f8cf2343a688c307174227cc687c71f0e89343635986ab13e52c8e25b85551645342e33a89e093b7276c3a349ab834e26aa684c6550c85335666a884a9a0f0d5c5c1835c9a0b0c544f049d98e8627642e14aff8c921c043578afe971b19245c64d038e3a1f9a2cbc5950b2e0ffa680ca7307d6267267fc6af190d33f62aa874c99f70d24127838299f31d5c379861688cb17bc30c86170d2a11924fac9f510a133de2858507032e027c08046d18da21f6c392876299eb20144268879114e10dc3b38a47034606d435986ab0e4e27cc5f187db0912170a27dc7ef0fd620ec45384fa905720ac2e249c186f60dfc1ee80db13821d9a66ec5eb08f21a3c3cbcbed19ba1852033c0670f2e013a678c69719e1273e1f686b3060e273c3b34ceb8e4a33aa679c4b709ed33c61128bec986719dc6194cef898213aa676c6af17c21d9c3928bde99d71c9c4f94ce98be21bfa673c0d509de009c09a4ce58ade13b2671c7270ec11f6e25487da99c3039c28a8b050dde13e25fec21117f913ee27c86e7148d11a623484fa99bf19040f88c8099bb00c42324cdb8caa1c42314c6290db1204e22c87851025336634186d499af0cdc4d14bbf8e6215bc3aa48f3977e23ca66ac97d09b1334e05c835c90c306cc21b462990c218a263ac6e71909284e1c98cd118ea2d4c0dd8a13088d33460e58ccf8652113a666c75517b61d62665c5230e1d20be2ff882f09ad332610b835c982f030460b4cc78182260a662c31507d62bd45454cc38a461c4a5f9c4f917e60452660c285051202240234cbf8e5a1bfa65ec1a7022932ee4e18be0997315dc3aa4cb78d1e2f6265ac5eb0c8132ce37e84ec8e931d244e986d69963241c3918916995f0fa4656c1a3086932ae28d89b899530bd417b876c957b02f41ae8439002a2af2651c2ef1945329e10c8358994b00541ac4b7b869a2dea63ec34f02920ee23ffcb0518fa1ffa651c1f7054932861c48712993f0cdc1f58366946b0d1c51a4c6b841e31aa60bc211182e1bb41ac4c9d8c3e196264dc58f0336175a56ec22b15b932662358c97902e207a60bc211182d3256315862904661e942354c9389d613b4648c02f08cd323e1c38b53191b0dec1be82511519322e25e84bf12f10d0e15181fe81cb0d241a5800c81c30394070898886830d041a1877893c327843a64c898d821db2643ca7313a61b524c2c98511361d12642c7030b2a1d82641c74513a61b4a640c6410c7a0bdc1294c7f8a3e1c3a3e0c39f0742197c0a087c108e931f641d87ee939f273c36c4c7b87122c2226fc5170aaa137c3a149c5862a271263cc51316b131de1f8833f17de270c5824c7587122d4c2244b1b8a2e2c6a639c33f07e22acc4e18bea89bf226441684de98e3226441684d698df05dc0c185c482eb0f8c0ba8434868b0d1425d87a082eb05d41d046ad860a1ab22f2c81f0bca1df2181c30307da10ca2cec81f102e27cc2ce846a98db1f643cf4adf941e25f422a821315bd31ae3cf8c6984061de2633c33f156531961898c63835e10e2630c6ab0ec52086410856498bf157c62ec6850e85313e2f28c4e98b71aa43144bbb86ca2eec1b34c59835e1e0a623cc470c7d1ab635686d49827304c135423d985208f4340880c8bfb1a0433b85fd08ea1e1425d80b309b5315e1f28bc698ab08ac3154c5387f20fdc3cf4c51912e207a627c2050c0131361078c4b8efa2ffa624c1ab0b95311e115820104cd2f8e36d8be309521e7a622c1ad0869310e133801504d531062a485c4890b))) (q (q (ReplayFast.packedGroup 6 0xb3410081f1044207d4387851b08de19044708e7d091e39ea73ec29b174e08841008057095e39ee049819b127639ec4a6894f1afe254a73dc921127224d418a84371002200c4e58a0f14fe375c4af4e758012012c14d83c70e220e642208e749cf3002452783c70e6639de2c28bd50ead39d6202805701260b3424784ae9ce71a6423e4e718e761bfa71ec91312b6331449442b985d60ae2559cab30c9e19344ad4ab391d2192447549ad866e38f455942b9911210a20b0c29b0012293c1e3834d0572058411085ef05e239c422d847d0d2221cc1678191135939c62f7822109d6186c2c1869108f9058615c829b0012293c1e38df71ce213ac2c1816110e611f2738c29b078e0d340048467092a124c24b87d5059a07d450c816f07621bfa15cc29b0012293c1e38b7b17221ccc2c184eb08a2125422d87d5043a24ec47082b91cdf193c49b42b9857224da126c1f103ee09345d3887c9cdb14842374e6b8e5a39a63a984990ea9399e0b6817101060182732c3f1175d398e4cc8a6106ad163623c858c9cc3030c44b4a4f878e052c39e8a31149d397e06084d8816702cc5eb4e5d862e0c145ef488b880e222a72dc6af17e139663b282e50ec1395e4be8b0e90e71cec4394e55869e0032729c299058d1ef60a583b88cdb19b43de4e518ae61d52727c3bb1c9b1eb40774e4b92be0fac4894e499c9208445334e49842234cc4018e47862a3622699c99906ba0d546998e0a9c8b083c101877c8f8f0e1c1be41b78f8e06da721c3dd07be1dbc39c891a9c8329a45594b3f869a17cc10e8b3e9c7f362c27649b9898226e467b81971bee001c0804e3d8fe2217a64fc705193d07b611581ec9a5b052c0b84a5f8296297a5c9cae90ade1d42434c51110d127963278d2c902f11745c945058caa1412352c4c113c90d0e2fa83428d3f155438e87471126272c6428511106a12dc381859509ee22744278a4705ca1da40c085c50b8601f43c188170d5e11b2199c69f08f21a92195c32b00d60cca67ac59519e9344618c8d1093831c0c4e04b9380562e4a670c70b19c132960638ca493a31c044e84e1d8df23872591c511164529ee3268a7a88cb00242324b9987162e6243ec3c310f92e461a68b908a0b0e342824a15870a2852689c3051a2538ee1c68d5286870d341a14a4580d229125cec73517392eb62f88bac9c731cec6da4e37886610e41f081b50f05316e25c84bb0f0a316a71ac1f704a9316e40c847508d6316a6a1c64d1a852a6658287f10de109660218a99051a0ba412c4e339b4a041a718c29f077935ee6bd82869c5f1a4c3a94e2d81ce145465e4c6986ae0d540618c688f1f1e3c3e44e2b80d2011408381369c5315a42ba847c857319fc68f42b380aa001c018802505720acc15d83b90126127c0af814e8333066429e85b0996b092465a4e2788020d1c1bd4c998b2a164c64c4cb58ca632d2712c72f0d1e1d4a710c68712b9285650a82450642388401282849c471a0c70b8a1114ad2a7e2008733153d1e5e2f5863d159e11e433487969c4301ac0238a149c3f0d1c122841306f5387627584ed005e027c0064a9f878a0d1c54f80a506f9386e1e885870eb13866394891a9c2f085c3418dd094270f445094b33879e2cca70acd8f192213aa709c2491a1138462238449064201e2161c2c30cd21a8a707c5f3048618fa4f8c00b13e1141628287149c1b0f1c0a481709c1719ec6a34e098e3a1d82703c739082e1db2702c4b70ac202ec5854e03899a1bfa700c21706b137fe1a581029bfb014c0b44dfb8dba1d126f4ca8f08c237a42f68d8b8b06362a6fcc4ef09da11442a385ff10b61d326fbc4ef09da124c2334df5814a228a197c28505120cba6f9c245083a0dea6f8c67f130a375a6f7c285004a0a2a6f6c66f0dfd27c61a489f09bd70c94020822305192b1e1a48ac69bd32a3c06b86f909e1379e33883be831f1a1c53940a5814a063a4e9c67f0aaa1b544e987429bcb22946424cd5835a155c66a4d858e3a19fc6c24de38c92377a6f0c3f117dd377e33f8c8690d312dc383859510d21abc11589c09aff19fc6bf8dd690d31abc381842f10d2219406d88a706fa37761ee8a7e9bb7111417d80789bb320d43b44dd78cfe37426eac70518a61e7c6e9c5990ec937462f086490c01335666a85c49b9f19fc38e8dce9abb35744144dcf8e86373638086af18eb224c4c8842e90d31654357842f10d2219441d88a718ea13e2217c5e10c9218aa16ac1b5085e0e7c0f482d51311063e0c7810293cb14644f24dcb8b4a1cdc3b74dc98e02226c4338893139619243578a570b761d826e3c049026d008e0998023026d37162b08c7885130a1404482889b87031405c88b89b831c742ae89da90471c74411450584921954684863f0a0a1bec1bf4dbf844e087c0064dbd93320d54374874a9b770d1c2f586510c822b3c31e824f0e7619a433886ff17da18541df80ab1b7300c40064db78dce1d820c3c1870f4d36d639e847c85e30bc417a81fe9b6723c410588dc9adf35bc1b44db184220cf405883588cf71c7c33d87449b5f1bac2ff454d8a9a164c2e245e58bc617926d6c6af0c5536ae1c8832906422d4c0378da981ea0e0228ec0f90a3a27526a6c12f015e0d6a2a8c5511a99369e374874488af2ce440784569b4b04e40c481349b47345c2764da185b6) (ReplayFast.packedGroup 6 0x8ac2198801100626344cc8dfb06c9100e19b871d07d61c146808a731126227c4c689cb1016327c1b28763186e10cc4c18355012a0b8c18c801b13110b061e3829b08060d342f9824f03fe0b040048a4f058a0ec459f88e11d2624da36fc71d13762f1a201c29b058a0f1c0048a4f0762100c73d45339d2a250a201cb3f078e0a6c1a685f3049e07fc10082cd11c23a5c49b424d808e0b1414d8009149e0f1c0058889049a100c2008b971722036424d81728807100c14d82c5078e222416382011622242a201c34d05360b141e38009149e0ec40238e7b167e22242018949049a222c0f280af02e6126c23e8b910cb6101403886df0a66238c06089d311611b7e4a180c113a622fa299c3dd078e060c48680c113a622ca0c1c533066e193c05781730a8e0b1c10082cd0cea1d0c73c88990fd2229442c8d41183e007436f8e8917760d9c46280950eca060c6b84533866e193c0578169027605cc2a382c704020b3433a815302121d0c73c8899113a1fa442c8d41183e007436f86eb1d120d9c04a80c90f0a35c422981830a6611d24a4c3c711161c6c38e83b712be23bc4a4840112322c4c06088c513a70e546c14403849a011c004800b05360f1c1628889149e39ec39f840302e603645cb8b3f0762274a72ec4af0125274e05788e1126e2c4c485447f914a1d8a201c49b0b1109361e38009149e0a6c4448b3f058a0ec4023824d069a222c73d81cf038e01e420182fb16f62e44353871b08fe24d41638201059a19d44e988e3161e22c24e9c2c704020b3433a8e9b117e231445c864f0aaa274c3a188931132272c42c8c29183e397436f87609d3724c4587c0c10aaa145c3a18899105a2c3a74ccbb70da93a5e33a83c71d1e248474ac64f0536215c1ee8b7b0e361d144d188990dda216460f4e93878e0a6c1628e7b059a2224100864f0cfe248442b83dd16f61c6c3a289a311321bb442c86009d230a6c16283c7059a0024527847d17222e7415c4e8f8712389a746c64f1cb62ff273dc009149e39ec5ea893a9d1712640b74e898dda1b7c1b249fd87d627f2743c73b0e721b2273dce7b12753a164c689cb193e2d165a287649cf70f1c3998752956b0e3c55a479180762ce43c845bf900a21e42df843693fb2aac4fe8b5e9cf3266458987431ceb02bc2a3817290af193c5e3885710050b160048a4f078e017c1628b90967f090c59f4ddf85fa1abc6ef4e7397362d0260fc2cd058e19d410086009733160c24f4a7b94f6183c4974aeb8e66279a53dc71d17c2307c4528315141e375c49449ad91d223b44778d7f11d5224649585d5925224244d68a7a82c3256c5898914812323a44778d8511d5011e14d83c7069a011c29181610df21bd41db83bd058a0644048821d16820c94178806e81230f1c0048a4f05360d34023852302c21bd41db82c507621be42bc8e730baa024444843b184420ec416745d58af2148c20c84170e2625c40b980d3080e0e62048c34d05360edc1de81910b662bac50c82eb0baa02440374aeb85360d3416682c703e239d2448c6591995183e5e388011006272c5078a7b12be012e38e8be0808f39cc73c834d0536002452783c7008e034c29381610df21bd41db83bd07ba0b140c8804b0c1e0b341638675076208040f889971122294c2038b3b0a8e160c23e8e7b1242261e5598987158a0c544764ac586aa0cdc5908912930f261c2198dbd1005261e476891712ba2bac4b048918a4e39d432c870e8c1f064450c82eb00de0224098813906de2ea2025c2c505360f1c5a08b99064a294c15c4047878e0024527804717222dec3798ac5069a39cc14d83b5014a1bd40a3860f00be1ce438d8e791242012c4488986958b088434c8ac4930f24d449e89871bcb0fac48549878866200440189cb1332291c4a88d03129922461be8cfb07060e340f882cf0cea0ec449d8ab31272224436a86af1279224643b899914e624f2025ce791ce6011c1e38b7b0e720a6c1da86f50012293c5c881470c1e248402f871b05fa22445a082cd058e056c02583b1091e08040f8809300de0bec3538de5130e24ea6f2c31511cd261e18a88e511d222c44778d331bc9183e580889102b6112a023c29b008e222449083c7058a0a6c30782cf0402011c17e8e731cf23a144c383549d0b0f7449a84331002272c499893b1cfe24f2307c0470536222417e83dd1cf20f1c33a860f111a24842198803133224f4539893a9cff1c74523460f8012293c1d88047058a2864307819105d601bc1928e849ce7130428d81608c1f0a6c0048a4f078e05bc439858308f90ec63488e72847f0cdc5824047858a0d3414d8009149e0f1c023823f00960b34163860f03e207d432c8e7b08fa160c24a83b1091e01ac034809300f239fc73a84171d0b2384741c9371d03335c4854e7f869a1bd439c816109e210a428d870d17ee0dfa1d8c40514a639d41d8816f0316078273ac6ff03c639d273ec46f0c8939ee39d86690dfe39d632284c108dd0b1614d8009149e0f1c1a6805f00ae11f42028a530bea21cc39d8191103a10a417882f9058a19ca11fc29b0012293c1e3834d043a2d045d3805f08fa17d443982f11cf5011e14d8009149e0f1c73a821d16822e9c02f804708fa08fc4398e7b832201ba73ac3dd1cf20a6c00483c7009639d4446888f0802104c0378057174e)) (q (ReplayFast.packedGroup 6 0x87c4e641118be6090c32a863f0c82048c66d838d0222245c162834d05821bfa162c34d1d0e2c5c150820103fd0b0638781e389fe11ba088c5f3069a002439983cb0dfe044473586bd0eaa2a740a6847c82230f2c399834d03c604420f2cd9108dd04ae28f846e82470e4c66d411d8aaa2782088c5f3069a1bd43ab85370b0e11f415188730ce61afc1db814708510246201804a80f3060408a404b9cf60f1c14d812b111a0b14025888f08f21b1403c811d05fa02441ee8b7b0e360ed40048a4f076239cc559835f008e0d341cd82f10582048c2a38499059e07c41bd838f03ca05e43a3889f0fae0d7413682670222058403a82e107fe35fc46042c185360f1c0048a4f058a0ec4095888d111e39cc025811d008e11e4362807901220f745bd86f3069a002c10082cf118a1264046817305820362178c8ef11d2377c47542c1871e2e3c08f824d8cb21c52091c73f135a0bf41ee824d158a061c1748122849b002400580d903ca066c0b941e583ca17520face5b1ba107961ae8439100626643a2867f02c3250c06088be823b0f1c14d82c5009604ac447809107ba2dec38d8479111a1b1403c8e731cf61cfc0238009149e0ec41a682c7093608040f889ad06f60e0c17d806f023a05cc59d819b12e20a6c1638201059a19d40b08923116a2c3c493416185360b1c10082cd0cea0c544f081610aaa14ca0b0c29b058e080416686751d2a255208ec0090016047406c4091878e0b1414d812b111e39cc446804b08f239ec0048a4f07621b1403c873f078e02444d681610cea0b3417e824d125224ac6c2892e83070d74063889681230f1c10082c7012235040f2416195661cfc4d6885702c101e6200807882c329ec495412b809611e473d83c70012293c14d82c507620d340b0888911160b1c24d82010d8a01e41ee8405039605cc0578b110306244a03cc29b078e0b1444482c703e2012c166848f0936011c004800b1bb60bec43e8079012605cc09580d882c3012c73d83c70012293c14d82c5076205841608891143207d410e8e73059e051c74541f585820f1c1628009149e0a6c1d88e7b009605844488a1911ba0f1c14d82f103ea0b3c24c8173130f02bc4c1489185362d0416381f505e10b060b08e7b0e7e0f1c0048a4f05360b141d88b7b076a1ce40a38e7311be237447783eb01220b1c10089ac81230bf40484161878e0024527829b058a0ec41a6816103ca26ec10882c08c1f10dc2e086da858338f4489895f0e720edc1ee8bc7131e2d7a0b0c3c70012293c14d82c5076239ec0b082cd0cea0b0474a8d1e8583096c5598929125624244488dd10bc208d438483dd10aa2dec4c887390c561abc4974161878e0024527829b058a0ec473d82fd02c22dec39c82c10bab24a4495892f0cfe3a32160ce7b078e0b140048a4f05360ec4023816116f61ce412d8ab3049a392c33f89d2849b096c559860f10ae19fc4ad416187ba28644488bc7100626641aa835d1cea2982025ce7b078e0024527829b058a0ec423e8b910bea21cc39d83dd028e39cc02582cf059a19cc10082fd11120bac3538161049a2acc365888d11222f1c403886706aa1b5419b867f12250936025829b078e0024527847d10e6051c1608e9082c30a6c1e38009149e11f44398147058a39cc2fa8b911cf60ec473c404b878e0b1414d8009149e11f443981471ce62e441ee8e7b07620d344c3804b11d2237c444888b049a0b1c47788eb04020582025c3c7058a0a6c0048a4f08fa21cc0a38e73130e17541d881e5009517561e38009149e0a6c16283b11566193c126892883cb0f1c10082c711120844494404b930e19d41e38009149e2e441ee8e7b05360b141d8804b080624ac53d888d0ba9012e0048a4f08fa19d41e382c505362e441ee865b1cf60ec41a681e51112222c1268401009610120c1c915123205866eb871d1ab62152025c04b1226256c4af8b5f0e3a32ea025c1cb00e2012c6e8893880972154025891512c6058438e81828097272c4c68b5f009624624c3c009149e11f41e382c5053621cc0a38e73172217d41d88e7b130e39e620182f191d223ac17882011b07299c6f842f187ba0a6c1a682c703fe0bc417e8257111a02424c3ce7b0012293c23e8675078e0b1414d8873028e39cc5c883dd0bea0ec41a684031566261c0ff82f104ae223442b8d418c1e26ee108895a90af10b453d8856930f26ec1e382c505360024527847d10e6051c73983b108062acc73d842d0cea2e441ee873f0402215c53d888d130e151c562cd1702e526ee1e382c505360024527847d10e6051c73983b108062acc18a8e7b085a19d45c883dd0e7e011c0cd8a19058e080442b8a7b111a10dc4c38803100a283c3e989bb083237442aa897112a926ee4a18aab1219215e42b895a918b0b1c0ff82e90661100e160824d0be639ec1e38009149e0a6c16283b1069a100c4dd820104220b3c49489130cea0cdc56288c493770b041e38009149e0a6c16283b11376347e58b8912958b0f74725873916f526ee1e3829b0012293c16283b1008e39ec1608403137619d432789d3958a347c66b835d09aa24324ddc2c505360f1c74982ce8807093459f82c1078e0024527829b058a0ec473d88df11ba0cdc59f85f305360d340f28885080623bc39c83b707ba23144a4c20106a9231616381ff05fa) (ReplayFast.packedGroup 6 0x169c4708b911269356e49c87078e0e24ca5d7c9d306ae02c45d74d4592161c2c4994d4191d61c1c4724d1f92ae1c1c4a54cd199a21c3c32a84711a3e34fe384870b1399347e48889151ad61c1c4874cd18a36148c4a5870b122132ee3878c918a4624d2386c42d02121c341af87090e160e644e6851b1265273638786570caa11c44a789b9898226e4285470d81ba1b8c386835706aa02e44e6838d122e244c4658c91042e23c24e6c86d16c232444e688ec99231cb41e989e696c32d445b088da8e1b1b8c1ab8355015e1c34631c38d12151c36100842d01ba04241cc8c630e1a24ec3968c9113021a3c65d85ed144e186c1a4834b08c2003265dc6f909c6186a648c4f318f718343a84c63885a04241cc820101ba24ec38789ef18c6139c4c0868f0c39318e396875109e2118430580e5197d312667b8d8e9873151c6c74c119ada141a34ec6e306aa08041ab80b1017202f40d986dd1196244c33f89a704122a946fd88f10ef20bf418c83071126227c3cf87f3101605d421a891b07ba1ce404883c718fa003402d82c705a20a7c34e8d8b16812fc637c86750c2d2e4636e86e306ae0d5405e80b104061df45c849cd939a25725d7c6dd1c8a2e4618a8aa51b1219e440189991a8d2e3e1e985850eae2a04275869b08cd2e0e39c834d166d2d76203893c96731a6459c4b4181ae11742794b398452117c30e4b1b8ae6233206ec0dd12792bae5ae847c95371d547348753082e223429c8a9a958b105c49e4ab387962baa540c4eb005e13b2527c4eb09da28ac64840dd949e1c0449c8d2301ba2382299c5331635299632a88e08ebf1b8c4d1893681bb1c1438180dd0ebe24844858933071227e2527c70512151d7e38089390ebe24c2407c2011a891d7e3af865101ba1c14608479798f624d23afc0c10dc60d6410889368d5b131c52f42e78c9e1802132c51b0e1d0376381893301ba24d43718ab3119a099449885791692363a132c6e3165d098e602893282c319443cb40dd81ba145c498816104c62acc46685851275098e380870501ba143c0b0826309da02bc48589391276267c48d83470e661bfc2f589370422368a131c7010e0a1c0c06e851702c213044a789d3042209944a6416182c2392449b425f819e035c00641618e0224e406e850f14010376381870102121b7437189d30402084413180dd062a0b9c552867506ae02bc0b08bed04bd0b9e380893901ba274c1088705126e0996105820104b619442f58bed0c32125449d86970d1e23e46d9847d08c21cc407289bc84bf253c6c7894482c302bc0b08d8f1299037618a81b30182274c101820f04221b843af85530a9236244018805100e25f43d988671596045408d8bdd08b2099412f880f10222a0459c8bff01ba30e435b82e70cbe1ab23afc1b30dc2397c419882d10162134532426393a606cc370854715661d7c0608e5f106620b4405878d109a046c2e28263149d2ace3718bca8ebf06cc2a38ab30dba276c3a3875f13392ace49d893114f716144664a658b8a293e3af843693a71b8c1aa49cd8dc6268a4ddc5c5090617224d6c7330ead25c64a38d8b11b1258e1f2843492bf19541cb89dc89f7165427d492f871a1c52495ca0f1c2d249e1e2875292330f1474784010e2209c422349058f962ffa477c2091a61231618c8c62916b06d418c8438912312a462448198f0a2062447c0b1017a1e12445c5211aad22261878687190d21f60f3898890e7016c0b845638d0a158c3a6485783d200123cac6870e891b2e730835c8d8b391444b86bf816e0d5a32cccbb16bd17563738c2c8a6f229c2df453394ca1d0a27fc0b11c8913f650189a888072e0c55043b180ea068c01d87950f050cbe1848d88858b06d43c342c1867e3992151c595148e34fc2e242a188021122140c21104d109ce01a8d570a1e046406d827284f30cdc1f58bae84eb0c2410582ae84830e3414241639516266c53941118ae611f206cc0d912420e4c16040d9927604440b1875b085a1ccc1e5834d04821d5c2c380d90bea0a8c3398275076d048e2f7812284eb0be43654241885a09d406c868f0122090213ac09107961ccc2c387570d2a090649b81fd127107fe18782f083fb1abc0fe82f111ed07f618788f681b302441e58733069a0024005847d029615cc1de87571cce07dc15081fd0d420b144de839701b1058e49d8733069a02440ff816312be17bc10f86570c2e1a54347847d137a11920b1c73307960d340058e6b15d61d4c3aa857f0ae611f42fa82a30cda19a443986ff14a61dac0af8163099a13f4387871304fe0a0472e41ff8bf224ec1e58733022207fc4808963042e39ac3a986a10546223458b891483ff17e449d83cb0e660d340058241065e09e47358aeb0ea61d5435085730bea19b433486ff03fe1dac26684fd0e1e09d4389427985f624120ffc93b0e660d3437f8241065e17e41e5800b05f62414735827915d61d4c3aa8a9d0d4215cc0ff8669099a09ec3b584fd0e1d0bee19b89a684f31ccc1a686ff079639ac5298755153a1c442bf83bd03fe09f413c815f02c63972120c24105f50cbe2fc83cb0e660d344788919061e385c735885f0ea61a84405866d07ba10ca17dc34d071a0dec1ee8417120a0c3c70b885f101610ca178c6831c2e19245f842c5843e195c19742c1878633442028e108247)))) (q (q (ReplayFast.packedGroup 6 0xa0c49b800d0bc208041f28729044600a4777859517f627fc45688a50a8e1fe450783a1027605c436e83d49ddf07f44a64ad1848a0a0a156c38b1d4e0ab4568841500dd3bb621a843300f60bfc0db4ee79d4e3b9a775c01b01913ba602180d11d4e04bc773c1b900dd2b461a38ad09d4f01140e2812e9d4b06e47534a3394660e02145c34706e6109c175828a923b247400680430e520f94097819b13fd012e490804b126911fe2f386b50f4211fa025c04b1d4a24f2772c0c516c61ba45914ea59676312e29089330d3e24ea025c93d11c2012c35cc6b916752c363998ea494bb25f458646b98a1e1484763404b9676148404c804a89fb0c24625404b8096246c0c18ec5129d060e7588c30809724e41c7834707961ccc52e8ee3082601bc03883dd00960aa4184843309fa200435c89cb13521ba45348a470b32060a771c347076e0dec177c2ef1c69012e1e5804a9dc32ad44564b3b8a4e24c24e0c29f0ce5012e399838f126623dc25b8595068e143c0258a55103a0954038837b06fe27041ee80db023e1ae43b48b3b106e20d441c854712fa212445385c30b8a135c5238481034633aa76fc1b902d12d6e0a48b5b00dd3b762b9816c9db70c2421c4ed9886610d418481ad11912d662ab80c516b1279e1e989e698db1fcc4d883a10746178c1f08c6d05293b5e04a80c89d670494759431386262ffa76ac19d03521e0a769ce450d953b461e48c3a99e71654679418391f61e0c105818313511b2e36583549d9f0b542194ecd8b0e01740b94bef8b2a2fbc4df876881330264764c38b19b502662908099124224f476489349d973b1c4984ec98a4e24c42878ec792662bb44664ec3929a2354576c5951d750266293838f0a1e0264490893d126a3b0c4708ec7068e0f2c1e3895115da240a04cc93d126a248447080991d8f246c4998ec597f63ac6456880b18ad37660928eb081330e3c293850f1d8a02646ec893b11ee1ccc1a38ec89bb316541a382a906122bb476383dd189710cc40089cb14d226a2576c595128e312c400883513961da44d480db15da29a2625c3090b2a10cc21c83dd036a0df462580db1bb102661c7834712a21ccc04c88fb1d93024440e8e9100ae071459d81690ae6161c0a484cd19d211f204cc3470e66297449f82a90612082c76383dd082610cc27e806f100201c44e589a906ba026419d8a69018e1de42cc86b30f3d3b1e399834718fa396c1bd83b70296328c2668ce89d8b149c761c9330d3e24c2748c0cb1d213b061058309060610cc21c83ef036a1e0c75fc89706a93af662288a117f53aee25b8cd49897082c184880113520d7421980990676031c6254eb988be00ca75bc71d0aaa1d1c44989cb06aa0d7404c833b018e1de43be879f17fe166459e4eb582e600cc2c384629d6704b4758c1c5142d3abe53e891a99d31cbc6744d5b8be6356a756c149015933560628cd49d571a6c1684a07879e281a750c2e507fd3a1e068803f038a04c250dc387130a094450d4a8588c22a126a2c2491b552d9639a8b6495c309246d5828a930b07440df806e8c030e543884545930a180206ec0dd0a8a03747508d450caa2b8474340f7826604e407b804500dd2e8e5d189369d530f9c183843291170e5c4454ea7838a01ba750c0dd1d4215162a2890a9d43037475088e09d4b0f243a94ea19d0e3a846a24ea3879223da750cab91d053a7e66b89369d3b1cb43b64e9b8d8639f26b0c5851ac13a5e03a826a9d171ce41e38e8a9d2303440064d5b849e190206ec0dd1d22356a749cb4b16ad356e6918d5a81bb03747494e95871e1c4a0efc06b03bd3a4e6ad8e919d0e3a361c78ad89adb289c54840dd81ba19446b64e79926214444994ce7807e04e2646cb4b19190b560d182d481bb037473c8710966b2cd43828703121d18e607c86391b212ad64058bc68c73130428e8ce70c72039455a4e8b96762072743c0dd116d2e3e2608b8e9cf30e3c45b49ad8e660d1c72d8b75029611f434d8587135939d6396876a9ce71af42f886449bdf09246f780e49ccf33dc2774e658e6a289a730c417068e0e0a4b8c4cf130225c272fc7371522186272ec16d02e2062404181e09cb70f2c1dc4e498ade11f2708c519152233ba6efc57b1bbd37ee2c08ddf8d2a28a26edc5ef0dfd187622d86990c392d062c18b4086f30d1c1bc4dd78e720d1c37f4da38cea080430d4d8587a630ea299c5550a65350666189349a7f2d841aa4d1f91ee1ce440e49e795d2279a65fcb0912691b8e49a857f1199037665f80dd1ab627e43714cd19276281c47b4cbf81ba1c4432a89e31ad930e66c08930986b17ac1128618975f02941dc45458e1224e2054c72d0d2a32fc23e80a90a892e463aa89d387a223324e6c30f1b110dbe2d385070a1a1bd41b78a508ebf0f4c50340dd81ba1b8e3718b2f12611b7661a860081bb042406e86dd071a0e4c48487090e16249428d89cc8dbb03743af851b0db91d7e3af80dd124224e41c4870912151d7e470870f0ca21d7a386c577149d1b7649083891a891a760578c3881bb1b741c680dd0a36351206ec10901ba1b741c68cd10e1a1cfc38786571a7e1a7236ec70d0dc62e4428d85230dba35045d78d1e8dbb35b45c888e10a461c3418a89350dba2a9440789d297232e446b6c75f11c12e4638680dd140211c46ad84c10a0e) (q (ReplayFast.packedGroup 6 0x50a0c8c191029d050e2ab81ad018a267c18a8b6306ba10e419d833d041e200c3bf87c30f7e050c0ab462d862a1abc60184368b83155c0d680c509ae214c45685c709522d8c1ae833b067a313453445bf952e2fb211ec8cd126208f4761893b07d6358a29bc7290582270c3b244c7869e264a259c3eb04ba22b459e42b9940224e211ec93105723b0c1f5823d0763246c394800584ba22b43b1872907d60cdc4d48c5714fa2f3c35588010406083c4c687f314c60e841cf809d000908f62ca8933066e26a44fe8c4117160c541f58337135216642c98e6f126e23dc108823d18820244006805b0b1e327c1d880db004a009c01f8509156e12cc263847d0b0e1a6c24f423d8fd21fb44c687eb141e1e2440088a70b7e08f459686b314de1e7a1d8c0d1001e0c5439983cb0b32164c2c783eb0212327c3e48b4701b608c474381310762290c440815f16522f8a27ec31507d62d7c357864d0fd614da15ccec30572246c1f587291d621d9215cc2b91d850b162378e3485730fac4fe804b021213f415c85c10c5a144447d894d012210a410882c5001910a639983cb01960d3c0a48c7d077a0a7c14c842902d205b402f81108c5b24cc49b8211066e0fac18a864f1d9633d43e987eb107234745968b1312d608c41168ca51b2a2df22e0c3cb0e661f5c0488c3b139e161c2b9800d09ab0d3c0a48e3108f9134e0b0893885730fac27e8c411da6135447b83eb0d8a0c540488c41021224dc0068e6f1272084400780d1057217040cd88ad086e134c40144d598823b4c3eb8315012231041f58937001a39bc10880d10c5a3b2c49c8c3f0572066c2e281df086e200c50784d48573016c39983cb02e605a42c3857314da051c23e8693053e17c4166867305721a9c1db876713862d1a5c5cb8b11ed3b4e3eb8b8b8122273c00646c58d8a2d7a4e7c73307962e2a3ebc3eb09fa23da362c6af0fd6229c3b346038e3a15543a3889f10160c0c3c186c51d6d0b1600783150c9e170442f88ad18521d943b384d30dca1c9c35988030c0610dc22982c48b83193c18a880b076210dc2e089ce89a7283c3b28a690dca134c1ac43b1862a202c3eb843707622cb2765c84910a6212c4e5880b141e1d943b384370e4e1acc0da823d03461e7a761c04b12152e2e61d896f0452016c55b45e5846a2e2a26ac211162602dc06384d50bca180a162c2c508e92d1e19a86fd168e0d9a269c4d30c0518b61f582350c962d7c2f087e90fda1fac507883f114e2ff4301862d0c563b0c32e8453193121ce06888729883032c6204ec38d5e1d9a75ac0c513050b160d182c49d5b26743fd49fd8a4e27f2233c02b08cd27f649a88e1009627f44904e358ca238d24fec90b1cda1484498893307d6143c19b8ead126e0844737831519ea27f43e98839165a34745898cf3194a08b405b88189d5b0fac0b0893916be1fac18a864d19e931061a780f31881206640c846c9ac71c742aa8d628853062c2144e7d82963b72720c3cb123538d62f58c810c8200240f88bb49bbb1a5c58642ad80f60ab26ecc05b1d6936760a48c7d0dea02b2674c98d13963902635c3eb07ca241a620c4c91d592fbe19d833d01912c9614c8e3495db30f46354a199322272c31586e5185903360668a1895bb361c38a45d58baa13e2510c6a71cf9286606a800c83ff1abc0ff4a1781a62c924ffc95d0a9223524e0c6f50e7638fa48ec5f1138120de1088a7c90231abc4c889cb085e2b7453f46b9886a20044e58a6906a90e9e06983a68097012c74a45438a8623da189c80b062623422a1c09100190a5e2a184cc8007082c1848edb036a1e7c3ec8003113e063a001c0030fbe0a5c1ae45c992c2152626b85488b7b1a9c3b34549913e208a26bc80b06250a2e2678ce9051613b225ac1471dbd0c4e18984599da60cf46ce431386063b5421a83130871109e2ae8e62874f16141e98ba50ead0a5e00c829686ff121c22b42ad80fe1722145c981119d07f62de843483bf164c620409994ba200a025c93d126a012c1c58099023e288449085270a42143c7488eca8133248435c80991272077c293804b134224c42ca812501ea03c406d838b0a1e12dc3b48837106a20e44be8849114e2fec48d83471c3e01bc03881fd158e29fc34f800d12762ffc0078053079620440b9854710d230fc22c84d683fb143c06d85950ed220e44538ddc83bf2484025809903be1ae41c5834b06fa0dfc12280070a4e3a9c773806f025e10540a2826f04ee02b437c84b5176624e448d852106721ca44998bfb114a1e842f0893683bf012c1c58a210a4e148404c850f0516003402181df128a253c57688d683bf0a2c025838b025e07f40ef837d066a246c39485270a42143c69382ad0bc226845fd88a50f4212dc49841df8316077c21341fd80960e2c097828b144202641a3837d142e2864041800d0a4e1484287854900660a3432b8463055a11dc23c8495099a17dc37f83a705a207f22a4c5270a42143c113822303fa0ab676189428517012c1c58a210a4e148404c850f055a246c39483e5051625144a7800d067212dc5f7859517f6003c48e88ad114a154c2a487f90f420e841cf866503de02744bc428b80960e2c510828b0dbb010c006428b80960e2c51082ad12363a9c290850f025e066c6ec81b9066a1bdc519842705160dcc17586470cae) (ReplayFast.packedGroup 6 0x18e2aa83eb066e1a7c35f87fb1126227c44e898d1396202c4278c9f04f210dc6578983018e018a04ec9311242000c1cb8ec3013a3b0c75a80f31d8603ac08480ed1c823b1a075c0031d8603cc075804b072e355c38a80f707960f2446a82fb119103de19b84f507d60e5c08480f681d704242908e6d07d603b448d83cb0792234407588c881db0fac19b80ec81e73b0c0018397025a02762878d531d6a233428785111cf20cdc1cb81091aae24e449b82fb0bc223dc079891b0e5202746188be71002229418c830714fa118c6578345174504b67618eb51d86000c025812d1d860fac084833702663b1c0da80031d86012c0cc846f0c1e24ca0ccc73f11ee39ec21484a482673b0c19b83eb00060e5c025810909ea1c540cc80f78846246c394809d1002267c4b18433015e066c17e8139026609dc06d80f710a21fa43f587f5114e0e7c3b1828f170106660018ec3119a0e5c38a8d8707d6066406d8851131a2004079896711ed03ce079873f1cf61296006822309490666399850b0a1a1bf453681991cb504b61f58109066e04b40dac91b01db06d42e08bfb01d222b440587f9133e031c07641b58e520fac19b809d100221244cf8a7d12c632bc21980c7016e06d416a87f70fea1fac4528c9f00c609e2096ce6d1342183c09688cc8c1f0fac075c5c101d603a430783eb0b2a263441a89cb04f233cc3b3822b0d4e189c684893887eb20044b3412d87d6170406d873f11ee39ec2148e91001a273c09642378bda1a3c30b409d8e520cdc1f5898d0fe6272c64f83a107ea1d9404e853113ad03b639489631d9e29f2031c06301da08dc5c34437836a10dc03f85ca88c7031c653412d8446010c02d8033025a3762031c7850efe1de43d680ed00ca018c6378dd50e4a2fa2096c12d1dce118c18e8af28c1f20044c18b170866031c103830d05fe26222e4c3cb1cf916e635782f08ab70e5c6ab44c98b2a144475d40f3872e132407987151b0e142a2a4c2430c8112961e983971aae010c068805b1b4a04e401981c500de0c747558462874f0c747294003800624d2171c67f0c9e1d0c42d8d968463363c2388cab0a16065c6b34143869e1bfa001c003124101864c689cb168a2142002ce55144d000e025800311ba0fac00288ed00c21f0c46340618096000c46e83eb000a23b40a184cf0212054c03088e51cfe22b43f8833706aa327c13c8983019b079c0748eea80c3034c476871d009623744fe84c11b1e151c1d8804791261d1a001c0050096000c02383eb0096001400180470286133c4fe810900c220044c68c9f04f2335c1168b5f13fe0b8c50085c880c3311411888d8808f245c2a488ca800700140a189fd0096018406683dd07d60f941f783ed18d6245c38e804711e2000c40189990f29011e06983c7008e0a2c27684ef1b162e2414f800d076a009c5d4815f02610a2e02383c70dfa1bd426184c5001a0edc5a08844800723c40018ec0819b01840a18153000a133c0258109019a0a2c400898d193e09e411682e3866e0d544c1820f1dad0a2e49d8231886616e421a40cd922e243c7708e7e80c3050c0698153000a133c4fe804b021213046c7854700c20f741f583e507de0fb463589171b16310438e87470e76227c40580cd078e011c14f800d076e2a1419a89a31c9503364788db31352000c5f7835c80c3050c0698d8f0ae2160c4fe84c1000a012c03080cd0462246c39483b11002315a118c0d3098213bc62083c7008e003402d847d0062270414f82cf058e19ac17e8c210dfe16c45a3898d100210ca066c337019a20041d8871d1352240a066cbc5086610d42dc890280c3151c48b87fb156a227a002c04b000a23740a189fd019a23942ca88dd07d6018446381ad188a1e3c4008809131a272c4278c9f148e1d9c07480eb0e4a1c9c1718b171306079c00d877d1312207c2ad84a50b8d018646e833707d6034c6b085850462246c3948bfb115a202c3f887f912c6327c1d0819b01b604ec098816d02d6009c04083d3092e0182118ca1709861bd42c28d6111ba0cdc1e583a70eae125423e8c1d1a7d0336526828b118d0016066814313fa012c761823112361ca41f580048463183c399833707d6042435c88cd035a31143c7825d100208c411a8853115a263464f8983012a02bc3df84ed0a8e15bc2c087a917a624723d4c5990b2a03b463487a8923b1d943b385c70e4a1c9c353891d01d61f6a48ec47d123a253a3dfc3c90e661bf426184c503220a7c3df84c312fd1efe5de875683230edc0c883bc8d730cdc1f589a911923b6447d81ad1002165467486b912022d8423787be8c1f1ccc19b83eb142e35842c283cb098611443ab8675092a0e9c4d488fb08fa0c5460e8b6111fe193c302885f10b2202c43c860f19e913f624a86a0874f285c1d384c317a90ec61f58e84819b012c4fe814312160cdc1f589a909fa0a2c06683b085170fac26081ad086a20044c68c9f1306036c05785091b1e13bc29a85b100d206340988049804e0122066ca4d0982232446b8881019a13044408d8f09de0a2c4c0834f001a00ac0188ab6910317cc3eb48399bb600323ebc34d13911f0e0d6855d1d591efe32885eb19be2b3c3478bec8d8b1abc50c45c189f621420a1c9210286238211ec0b717ad050e11e81431d6a24c20a1c23d009624342e085930b32))) (q (q (ReplayFast.packedGroup 6 0x418c8bff0f0e211c21b8d73052629cc2af88931a42272c289859f18590a4e6b983190f3e1f641878d11101a224c2f3866705260cec5974437818213441ae400187de0fb406086af0e3a0004239855f0d0a348473187490a2622942538437185900061f78aa1018212ac0d78439100620144cc82771cc61ecc6878001157a00542a787810a26393408944ab87de0fb455086af0e3a2ffc3c3882709a2345433c8d0f1136219c25586d689a303042a78747113220b45978a59003e225a099c3eb02662f844528999130613443a3433185320cc226ac4d50e7611f213bc9991a1e09da2b9c99b136503b619c83e501d9159e4cf891a828b241411d40fb862a2f92056c0fb028a02b226ecdaf09b9154e1878cd88a9314a46ab450d8a9e1d1a282c6af1bc5132e3438cfe899301b415244a58eb6133c216800e83db26344e582c103da1d8a23fc1491cba3834056805f0dea132c26a42af937e29a2147c28f055d10de5cf859e885f25f458c40678022019a214c7550e6623ca1ddc6570d2e2da20fec22503f9004e00989ae868b15cc356423785c218aa0fec6570d2e33e20efc657046d01ee3998a3e801f248403d800f000622e44a0894703be0fac48683e512360d1c1ee871d03fa0d14471838d1a520dec4a18d23045619fc1dd8944868b0c541078d89154a200c33c89991a8e34bc72241fd8e3a07f418c8d3517fd07f66c48aa5100619e44cc8d351a8d077e38e88311aea20044018593139626643b18a730ff61974244881f1a6a080433a871d17c219fc4a28bed128503be1158035050d01ee007800301de246c1f28bcd00f503be00780ef07ba0fac1f783ed03fa077c4ac8911068e0d14694838d1a4625541bd89570cfe08ac1ddc6af18ea29ca1a2c8e71542080c10783bb14e6227c405834487770304342867904ee200c1a2cc651a6109de73183570a9e31420fec00f01de0f741f583ef07da077c0608d810a2e245c1a3827711da34a41c68d2312ba0df41bd81fd12c109de0d983151b120d7455e880504061ecc5ee8d3083fb036c11586af15ca10bc41f87b483bf000c45e88c3116615541a387fb113e202c0fe88b1116a077c75b41fd9a520e3469188bf06f623041158dce83bf083c30140ef801e03bc001807b018225640ef88e703fa260c48841fd8e3a34a4691895512ae19fc5f089f714e5077e5e38c0b0dbe200c4aa86af1332255c550880f14e503be001800f00f602ce6c0893a80f722f4461871d0d3e155445d87fb1126227c4c689cb10161d8c3b28be1178e1a9c2cc88c111621414459898300f62c5a038c0e70b81005e404884f1002272c4dd81fd0b89003e498893504ee2f3448d8429001e0f241e583ed07de0fac1ee80c1002e200c3d888b5139a2b8c5ff88c90f5601c200bc517018229745978aa10aae0cd419d88cb1192273410a88051a621ecc059400f88520fbc1f583dd04ee2f3448d80c1001e005c40187b11b1222d4571831517fe036c3d580711196231c1a38ae680e3132407740178e66145c060897d14ba2cbc5508c270a8e154c19a86e90dda1bbc3ab83b7159619d4147801f112e0eec40f400f88520fb41f783eb07ba09dc0d98bcd12361ccc28b80c118fa005c40187b11096362445a89cd15c6046c0ef831501b60d14048800d001e26ba00bc2770366145c060897d14ba01c45978aa10aa6273410b88050f66005c08d43458a2e23c41a3837d07060edc1c68ca311b6196c01c89f30fb62f42059c51715c62f7406d8ae7118d01c613b8bcd123610a41ee873318fa000c28b80c1016601c447b8091068a0034007805b086e080455b896f08fa052c72d816f0dfa07840c68a5e886f25f461387331cae0d642a38553066a1ba437688970eae0edc40f8675051e0eee355879c81672f3448d83dd0e6631f428b80c112fa309c1f683ef11ee024421b89ad001a003c4e78e4b041225f41f683ef0a2e2ffc3cf87d90bfa0a4c3be83bb0aa602ca21bc97d184e1ccc72b83590a8e154c19a86e90dda1d5c68683b70cea0a3c3ce89f2885309dc0d98517018210d41ab88011006201437486ef066e0cec19e89cb12fa1ecc523876515962a845718599003e29e2120c65504920902211c5ed0c2d0eee67589f31a1a178c3ce43458b0e09e634d875684ef000c45b403d8ef21e4c01e40ef81de096619e86be83fb06642b388410f021c943b287630b321adc1dd40178dde0cec19e8acb002e204a0dac7251019066639385930ec901ee00d8851012a01ea0bbc6550be61522001c003127901ee21984350f9201ec16b887c81e7002407941338e3a0cdc5b183eb08fe05dc4008893162e260c0998a730ff6006c05b854f0abe086c58e81e70de21fc413c4177866e0fac4c689cb1362189413c413387d610d47768177186e270c64f412d833a018a076c72918622f9c4568319060e202c3fc843506ae05d407640f78bc226c2001c003126903ce32b839704b103b606281b68097130c672400380062bec02540cd94fe24e204ecadd098232ac4ea8d57032e16c423b856f1c29018e3cf87831b3e1b2a025c0631246012c48683eb013a251c08483370f8603b449f8e7f115a1fc44c1835506ca033464f40ed800603ae1cb8ad880c7248404e8ec300c60fac49d85550ff6224c44f89cb101607f459e40639d860424031809d1275) (ReplayFast.packedGroup 6 0x166c0b18523028b238471d81451271122606e84888b371e5449b451d851614722b2c40309e5147604884d78af227b4268ca81019e0032259c75b166a239c47288dd0b2a35da253c51b137112262ca8d7482c7000c06e8001128e250c24488e3028a2514691890d13062c5c05880bd04121df433f81631a020c1c2a7448981ba00043ca894284bb1ccc76840d588c2035427942518e3a037426b889f115a29cc3a385510ec6122432e81c188b2207a001c75b085a22dc3d481c10ab6070445b8003085a1d6c3d482b8849b1c7418a89150bc60fac25986790d0a09742cd881f0f02227c420874708b21592025c315129e09344874003916e1eac0e080dd0eb610b400187a904a2265c4708cc50306246c6ee87331b6625dc34a868f08fa345c02542519276238445b87ab03820944662890a84a31d6c21687a9071e09444ee447389d6182437f43138dea1cec39e8a9109d5094630f84710a3a191c3ad842d0e3a037400186af062a03ec0c18889190e0f741f6891b0cf21a141a3837d06f603c411582ef11ee1ed412885470af21d1c449889f13321afc189847316d5094627684eb01a6116c3048e39154d093638e83eb1516200440289cb0fa61d8c35381630cea1b3425341c1885a1d6c45b87a9049a070426888e88383093445b87ab01ba1d6c2168003038225744cb8e4b122615dc3d4825112b62b547378315178e2004403898d10ce125c115860f0e5e1cc45d2847d02522be2307c57712ee293c33a86f90982288436a4251916e1eac1268997198a244a126c8b70eb610b43d484d1116e1eac0e080dd0eb610b400187a9132e3a0447688dd049a261c2bb804b15462e945158bd312ed09365b08b16838324dc0e0824d0f5622dc127c95f1271093606e860e838322dc3d5875b085a1ea43de88e9049a256c06e875b085a000c2da84cf062a07044898e4b0966097402381630dbe227c4a6865d049d070606e875b085a000c2da84cf071e18e44a681c10dbe2f1c35588011006272c4cc8b3d14e6093e3fd859b0d0a207c22c882083830f741f2891b068e0df41bd80f501e2093c12881c100190936474842d0eb61ea430f8e3d071e09323dec79511c107060e0806f01aa339a3dac6f90dea0a2c55347ad8cea29ca3d5c0dd000224c23cac2110f291ea629480dd00051a9626086a518fe361c67b479d866e1c744498b171a6e29cc1008bf0808f1c74260879d0762151c023479d930e363a303c6070d2a1a3c4de847c8f2b193c4d1867f0dda2c7c539447f88fe1e3e2c1857109a9051638081448f0f12243e0429781ba0002055c0ab052d1376229868109b91c261e583c911911b8625b86e0856711dc15944b38e0a12ca36fc0dd0dbd14de382853681e7089c07945e58e1217923bfc51116b119ae288866a8c730e3c31c46e18dc2316a3a4ccc71af9018606e8060876303741d842b380d20aca139c38d04e51c663858a9881531a3c05441f58c9207d2378c38515c11b2e06e878e84bb037412e46c587ee2f3a35fc7010d8914de1f88536813b146c04e406780e6019a35cc3c716b51ade3248e228d6703744fa46ad879626b2325c3e51d79179632585e48cd71c0c6794667869e367231cc5210c71196e3288cdc815b0d2c05644d5878e1352329c7331cb515263298c34894b0374428449781ba1f22233c733124d100e24b846683530cf41ab414f829e379a0bdc319026706a421c40ed861e22540c740018002196c2014001894a100c0bd8657000234a409981b70b6a133c45980ed123617044578dc3130504ce1cb8718800304cc25285b5000224ea099c40304b612942da8549072e0e3446188b30e3a04ca2a4c4a5080605ec2a488b682f724dc201817b0cb70a4c25284030cb606dc45b465b8a520e5c313cd5312710a4e691893882f70a4c0bd46039306242a149c4a5052606dc2da890b07d603b432d860285271294201838d15ae22dc60384a5068e1704149865b119913461cb87128957170446841b7998e242a000c1b707d600020dbcbcd036d0a4e1ee83ed07de0dec1158b8d09a221aa0bdc17b126d06de060871d0d5e2f8445688a5101626647318433052610d20bdc93b036e19fc38e8a731126227c4e5880b0c4e1d8c59e84350d6605ec255462787da0fbc25541b7880612942da8627072e0e3446188b30cfe0fac19b8a7316c606da313c6271275196e062812d115a2f843748356825b202c219843506320c1c09646278806183c201862599b624e2307c25b028b1abc33f871d14e635fc282889306320c1c4c889cb171a1d8c0f383eb0289178e4b081631229100e47084a50eb6133c2f1860f025624e418a8cc517ce100c485460f8bc6302c49b46039236170446645fd97a623da2f1c4a50eb6133c2fe812b116e2b5c2f1890a825704ac50045fd916e2b5c74145e3998a24e22e0c57f00f5167e1a3837b1dc60ed439d8b251945153e0d08c5889a3202c255cb2f15420cec19e8219118a2622095c12b02c106de38e8893113e272c4058763167a10cc21a86b302f60c640db44a78ca217ac6238bec88e7200c3e88e970871100e48d8347080510de71c87bd08f9100e35783150806280c59744038182193418a83dd02262ffc2018b2e822706bc6328039100a1ecc3e98c1302250a4e62f854f060e068414940018d5e1c741f283ed07de)) (q (ReplayFast.packedGroup 6 0x10b4007875b02560a5c1264017802e2382007c0dd001d005e0018001002603fc10f891a800303840098003002e08ec48d88e1000224cc7628934800300042918a01030624e2000c75b01ba00042378161049b060c4a2423b91c211bc11d8933126a16540d983150c5a218449c88010ca217ac31e89cb0b7908ee2e08ddd119a07fc47b401781c2004c00180171236238410fc837126d003e3ad800e802f1eac091817701ba133c39f88e1126e24cc49a8e6f062a08442ca81b310c2334c4c58039002d048e3998cb90792170407ec937119a08ec47b40e18026000c084875b07ba0f941f5891b0246038432b80fd043e31fc26080fb1ad211c42f58881151e08c672a89c881fb242c06e8001049a1ccc084838d068e03f45638e1f06fa08c446680a5055202e41df82a51a32077a126cd2912190386001801307ca246c09181090eb610b407081130a3603ec1cc8b09048734f46bc40fb8982146c3998347139217ac23880fb0aee168a089c0dd04850386001801307ca246c1f5890b07ba048c06e82430e6604241a380fd049a0d1c23783dd0eb636ec4708bf502ee0fb41ee83150c7224cc46680b919a6271455e81130406201407087b30229093629189770c0e1c3a121c0010eb610b4471800f0b82377446788f903ff02e460041238e660fac3ad812303fe087c28d84c10e1a318c04e423b842e334a10fc75b085a0374007800116120e3448641ff82461ccc1f583dd021224dc485838d068e348c1be8939014a07fc10f42318e660e341a3837d014a087e75183b88247048c47080ff926e037410880011262146c07f814589821ccc2c28b8f079613443ab8cef0fae17d427e412387d60f7408480dd0002238449889371216084407e80ff99a6233207ec6ad068e1ccc2c283cb0ca61d5c1db80a50cda328c1c140ed8d1a19f423a40818e76289a025c08102d5011e1a3859f06f9004e49d801300061eac023804b0cae099469483ee8097011c3d580130006042421680ed0096246c5e0875b028a03f4500847081fb13044ea8cab01fe03f429a853f150200340728dda809704242168bc10eb6012c50080fb89820d1c238823113aa32ac07f809f0a6a1cf454088388097280407d804b024503ee02580fa82ef24d428a893281db011c3d580130006146c076891b028b0f9409183e508de1c740a286510bd618f435380dd0ec622b44058303086a267c53e84ff0a9d05161f280fa81db146c23780ed028a12cc6f280fa828b19442f5863d19be320430b861913de0d3433486ff0e7a2a42076c51b08de1c7406e80ed024603ec32885eb0c7a1a9c3b188ad10160c0c21a85e30a9d048e473848911c903ee06e871d01f61224418894f1002200c4e589990ec6178c35a8d4681f71c7407d895681db146c237875b07ba36ec025c8e10e3a24d44998595127218244568c2c808f1eac009800302121d6c291804b0cae24bc07685eb151e093448d8c6b183205142608047119608ec26b84330246090c70782fd043e19a46bd86c8828b195c2f58a8f0a4624bc2da846f028a05dc2bc8251801a1314268424d8cae17ac54785230eb6050c2378a310a39050e0bb8acf001a1cec0a140ed80261eac291804b0cae24bc63f80ec828b232c3a488d081db16d40018de501da24543a4894e81db1c745f089cb0f3a242a025c7ab0a46004c0018109085a012c48d80ed073234f40a240ed983205141f2875b01da093446d88c70af209442378d8f0a5b02bc4cf42518bd619442918d5b159e135c34884c50b7d09361f28bc714fa200c10089990f5a2fb211dc33907ca037438e880110061fcc4e5899907422cf44cf8a73144a05fc29880b10f0d051619c83e501ba1c741288153028a23ac5e38a7d1002080c10787f313960e8459e899f02fe14c40588424828b0f94296404b8f56148c009842d000604240a283991a7a03742da84cf047614b44758915049a011c025423b8f56148c009842d000604240a283991a7a18e42da83eb047624520a2c5230eb60d1c0a286510bd634f428e846f0c820db46dd451d89821bfc39d8e29062505160018523028a03b41288579062614b44808091078e207426b8057039a131428e452d8e3a03ec47042518a5a23ac12888d68a5b1c7407d8be1118e22b40d28b30828b18e41a385230b6a000c29681450c1e24e22d1c4c10b46289c7084639927218ae32688e08c1f1abc44488f68a5b0f741af823b11d6235c18a80b9022611645ff423b87da0374267871d0d5e183c40088031322272c4cc8c2d14e61fec68786850a5a207c41087cb01720d5c376833b0c56116411d460f91c21abc38e831518ca321c34286790c12345444f88ad0ff614b46164143898a050a0f6c70503d918264058c6517fe178e69a8e450162341a2cfc0a50b3d01c606e80708b3702e44c14013802624ea268c4d109d91476006816381ae05ca0a2c3dd07ca147448d4013926e058c009851b008e242c0b180130f2a146c0a24013802624da156c4c51bed004e0018013055a0fbe499890b126a0fac24442ad8b6a24cc48583eb0e91004e2cd871d000603742f188e1126624d41c681b30a2a165424489db07ba0f941f783ed0ab2246c1a38af106fa24e406d85e1002626646998e0b0cf60864104889719161e82009c1b310061ec44258d890232045415680128bc7) (ReplayFast.packedGroup 6 0xf44984243886a08ee4c784a4834b08646cc40bb864a2e9a051c171010605b204cc0e70d6501663a186e505cd01060208223006500f60fe803d0146155c28b80bb034a016404c40a3814624d204cc099086907ee2c789df0869028e01e80bb0146143c38781fb14022994604893683f7028c28983448147000401e80bb099e04240db836f1a4608ec27a80a308de2ba40fd891b0486238449b821114e1090e32d85eb13c619446ef864106da372c23e423b86de06dc1dd89330476169c12143bb814600f21b7c34509ea06dc01e80bb0002133c084836f014702ec0d28059014624ea1b7cae903f6159a1b3c0bb1b890d160db8471047624ca157c8f70d3617f2121cc7f0c6a39d2051c561086a028c2178802814715cc21a403d818200040518ae900b2133c08481b704860d144698bf50a2e20c460388051012105c0fd87b3109e1dbc15782591542046c2c78709042a081c6ca8c0100790d160db800101462ba4603830387962a6a121c243119907ee20b81fa8487028c2e08c0684630cdc19c890683bf062c21040a39276077c0db82311a46090c4018bcd12361ce420b876f1b9629445b2876d0b5611f4361806f095a2cbc3748aa1040226643a2867517da2d84436893300be144c05142439a460d12118c1b7099e04245e6891b0e72105c528876d0ede090c2d582310d8e0c0c1798df4868b01645e388e08607133c5978bcd066a246c39c830284772c2428f836e817f1c2c05f41ef882e0dea05fc7230a2612dc073833f06ce1ffc38c87e90fea25f41cf80bf074105fe187868708662004401898d1332369c582412b933a1d1205fc53102fe19940f785a1108602fc2424059800224f409584f500020f7402c8ae9099e04240db8c0703f71dbc74e81fb077602940cb83c91146040c0058b4283f71dbc74e834706f239841dd838d03f60f241818b430c7608ea095c12b180d09de2bd869b14510936528893483070964727412b80020f74060805915d209dc1dd876f0b1e04ac28b81830e12155c52e884b0b89060e095851700b20f740008ae903060eec1e5876f0b1e03046008b2f06ba1bbc10b8cd511aa34a4463412b80020f7402c8ae90182060c12683bb079204ac1ae82170416255469488e68307301c2168059030600041ee8ae90ede3a740608cc7121e29442d68911068a0f2c1e488cb11e2155c52e8803139909de0d281b307ca2fd44a58277079639ac3a98b6f08f90f9652884aa870728ac34a8a2c8307042428785170e261c3c1cc8d871266060c49a405980b224ea157c2af0ea90c0e3b78303070508c669182310d8d0eee3b687550a720d121d8c67105e61b1a1a2ce6905490c0e654825503f7002c0fd86ff0a7a1332169c1fb0016380a157ca511cd214e42c542a58ea619a423e429791b215f44ac42778b5a0d1212ec55702ad087e3968739123d016602c81fd800224f202cc05903bf360449a40a39a42151c060897d13322cbc37486ef0e8a136c33a8c2280b3016439c8c0680b306dc1af83dd04ba13d46e5876f0eda16ac0fe82d305b20f8448d806f043e2d9469184cf0a26077c0cd8d210ac2151c27a88e1119a302c49b85eb08fa01640518dd6843f133c12186c683fb037406084b70a26087c0fe8276843f061410f427780022f341ff425d87ba09365288932848719c4337823b914602ac6eb423180d60e346f98dff146501e60bc8078814702ac26680a302d5077e690855f0182077a10fc17903022fca0fecd210abe03040d7831903bf2af421c82771005060e28f8d6a82c31a1c08e41458a8227ea0a1c55f0d1a1d32095c8fd14a223ea091c55f1a91044e390850c81ff383402f84d481c3024447840cd80e2031c04ec21506b901c63be8897040e0d52030c0c506b9004e28a89c6801f039c28a859509f62c141578ce08003004c00181090eb6038400087ab001e146c2608071013a0e346b484711b0e03342f58cf1151e03fc48d87290226244447e806107e903fe4408230819b000c084801300021eac00780710a361d6c04e838d0982038407f891b0e520334089c83110020ec448540cd922203344c38a4a81ff242c0a280df8b362332066c9110b36234a038c51b16120e34352400f8f56000407080130006003c06f8071123603fc32b846f196a24bc08980cd11ee0eec27381fd07a6233432589348227252c4a78831114230c2038c1130cae11bc3ad80710bd62a3c0a14071926605dc48580cd00e223f41dd822504ba116c0ef8e488227195c2378cb5125e044c47b8933019b259c40089cb019a24d2089c3bb09ce097206fc001001e195c66587aa801f1eac00080e10026000c00780df123603fc39480dd08de24d44188801139630c45fd8763129e1a9c70940df81be348c07f40df81be03fe4858177126601c449a40df871a037c07dcab31199037e1a3893701ba24cc49a8939188a2044400400f8f56000412d80e10026000c2918713071a005c091800f1235005e32a870e801f15dc291890b01ba005c19f8b05001d005e394898d0fd6200445387651936258a007c94d129e30645f38b1701be0c64183821904120684698400191c2005c0008013000604243ad842d001e146c07f811301f6246c19c8c1906ae23340578a4a8227146c1cc824281ff146c63f857719de2a4c63d400f802e004c00181131236))))) (q (q (q (ReplayFast.packedGroup 6 0x8543f4898d073e266440083551a1e3aa442b40d992b203644a84041802e246c0fd8345000a0aa4291870f0cae242c1ef8983008202e446c88d111aa1c8c1f240418af2260c05789ed09e6131426184030082066c10d89510177039c0f4404182d62bdc2eb4017802e037c48540178e720d14002842d021202441e380170a46097c05d800d0446016c1d38027008211f414f82c7064a294c43d4041878e088c02d83a708ba160c020886f02e6291403740bb878e0d3c23f40278ae234b200bc93b068a00140488287002e24d412f81b304fe088c5a0802709860a2c23e8a53053e02ea013c05b078e13bc2768e3f004e151c14f8289059e0bf46854289878e016c0198817053e0b1a13fcdf704f713140064017850e0f1c0488739198615e4387801704f609fc12f84f308060e9c1688171058e2fe41d7876c850f195c3874265898611f2121c691084508ee05c88cc843f37a4006421b87be043a0f5c739068e105c1bc83c7175d07a61ef824282830ce406e8893113e1fcc405843906aa0c643cf8d310f7607ac0f489b1074612f40a04215933e02f419c872301ba1fdc3f98801112629f42198745060e35cc69884bd03d61f82087c3390e4610d440088030fe626641cf83a1133e29f4512874503d2197c04b852f017a086a07ec28914820a12002c8e1021e001469480fc821f001408788dd0b36231a087c10f040f166c48541fb807a04240bf8930821f001401e8109119e2324465810f061e06cc0bf88d101ce14544e68b2b04862af440483e707d2390c427858f1b2a26ba0bfc51b0e1e195c6c384a682331264351410f919e232446588d31996195c17d88d481c71bcc72f4005800a038c470872d0606246c1c68d2911ee336c01e810f198604644e68803141e24dc70b8938823303bc4aa410f928603be10b8a7c81c723dc47080ef000a038c082c38d1a8103be04c893a81c700f44a380051a5200f44a18d23128a085c6c140a9903e1c846a34071912e01c204cc687061e273455288030dd21c844cc8357017a038a002c03d000a1cb404c88f911e2236c2c28ab30ea2246c33a83df01de23fc05488fb047e260c3f4898d015e283c4008105106223f2082cccb1546114455840ef807a23e432b870f1996146c47e88fb01b306cc06c4099921600140a983450b0a2acc48d809901db0bec49b40a98a36130452740998e5a1d4421681091bf61a3c23e80ed036602641cc89f9061e10c44724099836603746fd872d0ea21a3c23e84c3067e0f7c32b870f0a1e146c49980e7047e10c404c87e90fde0bf405787f50f6e20ec54a81190c16184c01a89bd050e07e41a880a90b1e13e437382ab162d03b6261872d0ea203b432b860d0f72239a076c52b07be1c3c665851b12960c3c11f84310fd206840d787f5067e0f7c4c18b17017a02c41038989084a0a441ce408192f612c2002c17f000a0202071cd8d0e8a1d34374855901c5020648b88f10366020448785150d0e0c3c4f08aa5157a15642a586e90e3e038e40f807186ae02c40384081922e00f448681b30212146c343830f13c22a942a3823b196100160bf81b3007a001447c8903066e020421a82431006036c073899911f6260c28d84c101c6043c2848d370e8207ea040c005120605fc04088ff0cfe03b4401899913062c5c33d87e70e9a02f405882090e4215644bc40ed87d20f9c45a8983162e02f447740e39332260c34e874c81030f7c48d8005120605fc19b80dd11b600f447c81b3021217e432b8de9010223ec073851501da227c0718801131a0da44c18b17017a02c40f3877481c7362445a8ba081031ce428d84c10476160c2b8847d1462289a002c17f01c623b400283bb007a251c0d9808112a2036607382428103195c1324005807a251c08483dd07be246c10f83bb0cae37a400280d9001a1314067834f0292281404083bf09920412076c33701ba202c3c687f108722c5c08c836905fa080407740058cae37a40a9851b098208ec4b880d90009038e10a81b3086a20044c684a5162e03b40718207061a0bfc1f5421586de03b60d98d891006266458b89831b1a081c10a80b10efa1e146a3872101da25e42ac89e086df0fa41f3830d07d908ee26084ed09a233dc5c1847082ff00f4216810902fe08ec1b743e5847e2a1c3f3423b807a08ec4a38903122e0f944ac423b807a066c11d890d11e224442bc852319961a1c18785dd0c8e195c2508913160e085c533423b91ee0fbc11d810b13050fbe0d781a107ce0fb658b820707d72c5c10a8d30847708ec4b343e59996195c1dd42ab85560e7a1ddc2fb12b905fe01e842d021205fc48d836f077625644888aad11f90eee1dd81090a46332c00b86571b0e26e41f28917196223c448a8913042e37c21f2c3df067e10d4400898d160a23ec17d894c877700f447c890d155a251a0bfc03d085a04240bf836f91c63594473417f807a05fc48688f112220c3c66584390caa195c40189151256244a0bfc7390eb60d141b7895911fa1a1c06e8337061e278421c85471002200c403898d1332219c58b89831a1e1d141038215015e02c43908d8f0efa25e44a58871090605fc07386db0dae0f9c1b486210d750dbe0848ccb0a46191c32b8d87137223dc18784391002201c4c6886706de1a9c3b683dd05f608fc4a6436f861e154c71086d4868b) (q (ReplayFast.packedGroup 6 0x15d449a457d8afa24d22bdc57b126915e62bc89348393072449a41cd839a24d22bfc57f126917362e689348a4b149449a45778aee24d2294c5291269073e0e789348ca3089408b464b92ba247c41b88ec828305043874645866a0ce437f873d1235190e0fe892080f301e46e94095878202520f6c3f103d9190633f864f042209da0e0c999038118fe6838e45018e3afa090c985048a048450e463d8726113a051c0a3148605b231dc0f106f118e614f8691059d18de022828c8c6b074427e4633868e07ba132ce9904c918c61c881c70899134e2808e6d09a518be07a802283f7222c079865700862c0c237811703f6120a316c4bd137a0642310c3851231187e4c28136833b0f8c0ce8434820b0f14082461d96a61132027c68f145100ee01d804f0f321e4a132c30b04c9184e1c585a28c1f2a34774446588be0ae421784b31cda0e3c1cb859f08ca13fa305c2c110aa385a304c0ef1235181e1c9862485170e4c693404185160102174c44905d206243d3409586d202540df8b008323002c14d8091032108562ca821486670aa419945fd88be12cc30c45f788ba2e62070c90701c2232a2f9c599186e17122f8c0b9197917ae6d183548bab304428540718e3a01c22e0c561018a0d6c2dfc6e90dde2c2a1ddc61f07750bb630f82ec8763187c1d840d981b224e208bc1171271068630f81a0847708ec49c41e98c3e07a21c1c3831271011e30f804683db07b449c45bd9d9224e22d1caf112710906120893881e7187c07945a18c3e3b8a2cfccdf12710b1616289388b1b38d449c45739a8a24e22b3cc8d1271153e6f789388a93286c49c454596ca24e229ece73127114c62a489388a5f1bc449c452d94ca24e2177c61f05dd14ae59f89388a472ed449c451f945a24e228eccfb1271143632d89388a0334f449c44ff990224e227ecc8f127113ee5f6893889eb2e7449c44e1975a24e226dcb371271135e55c8938848f091c49c44d58c6e24e2268c6c31271132635e8938897b17cc49c4249849224e2259c651127112ae30f89a484af187c12b42558c3e0952253c61f0d8d129632289388923190c49c44898c7e24e2242c6411271120e31e893888ff18c449c44778c6624e2238c5f11271117e2f589388863187c238442f93c624e2203c4070e721dba212c4910961108e0af83b4884302f465340a1814201d21fac391078a0254224832908090a861c382a083831544687856303810fce39c876d0ede0fcc5a183b7076a0d3c0a243f380160d340a283b887df2c841ad401b8e52006a1f6c9a7042e1a0c5bf43eb89520c5c36d4059913a217402c43e58f162c621e4c3cf1c5d0eee1ca8e8f146a10041a38b9707820bbc07881c715510e7e2aa8a24873b0f4c73b436f8f060dbc4f9438d862a06ba1b7c1a518510da62278449064e10121acc20b06b50d4639983c50ea90c96154839b079210a2082c3910129027619c83a280e3041403880bd01390c3669d8aec85ff041c74342e18d0e2ee2012c02501250b7e2ab8a228597113c224840b1699004e416801285870e2c078834b1d4e3a4a11fc3a1136e1d120b1c05b02c506a61cb8d58828702c40d441178bd62b3208acd8d0286044c40f40758a822bda00ac0e701820cdc06e8829106626343c6823f06d20d6408b811500f20b846b7801500ea26ba160c0dd06721ca44d842bd8aba34920bfc40d01e21f1a04ac44f088e074420240238046371a00dc17f00360fc453182c114d61d8c04a81e70cc50ad639a8ded0ed904ce68785510ac627cc6888132855708c41aa42918e6a3222144cbd511e90a1e323870e84ff1c0c41a89cb0ba909de1aa8a670dda1512119c6b1046618ba139c31704d509b61c780f906f10996105826684bf02e4716423b8bd6280427086fe843f1404237421b87720ad41df4013909a004a10ac1a71b8107ee22f82c3051907ae18b830513e507a639c83b707621db20eec551086610d40ce8d10835f06b421c41a191460bbc730417f87e60e7c16f876282ef17943678aaa8283146c237413586b6216437682e6821f146c677410b8ec21d9c16c8cea820b36346a340df9c6604d206cc2471d3502ee1ef8c66815b13142618150814b105c2008965000224b200bc21104d9001647080170eb600141a289e7014a02b448d833917962332056c72d07922a6a052c017000a0d143ad89e7021205fc05280ad0462246c06c8bcb17ea02ec46540d9921e166c46840ad8e5a148c13b89770d2e1a4c132870c814b1cb41e489e91619005e00b88e080830d1c04883c716ee13442c18aea802f0d1400b8041014a24ec48d899f04760014154891b071a04244f88105133e02c405e81b302a602b408783e107c624cc0d9872302821f9c49b40ad8a5a0e3411286570c3a37a46ab821f048633044f7834b015a11f40718ac1048a1bfc2b8806f09e20c9402b860b059502961a28017071a27e2020c345002e0e346618005085a042439c8347082e387c1bc8af1158e01040bb81eb014a07745fa88a307720a7c15a82bd0d8e2e142c7819700de16bc23b89bd095e17dc04982730f66213449a85c5119a157449d4041871a105c563834715e20de4661851b0982355c6eb8e1d0bee2ddc2c64017800a0aa40fd8017123608c4020890b07be0364391821b130606840d781b3017a02c4085894b094a) (ReplayFast.packedGroup 6 0x10e40d18d3b0866074c5a783fe803f193c00f8037162a0814134810d16251b0e415877e89ef0ce45b144cb8616132a1e7c3d1079e0f1446688f712360ce410581ff116e265433c893084cb08d449d83590d5e31cc48d83c508ce334433a830b04c9089611288f68547144415140238a52008a14bc47d0af60a5a0dac595139620d464285f70ece1ba437381b509ed0fee2ca89cb13221abc2f08a7f04fe30b42fb823703021ca423a87fd07f51afe2ac8c5c8bd31ce4529877280fb396403e879e845f17a41178dac8d7b30bc47b43f98aaa1d0a1a0c70507f2314c6b883408d673544217838f0589151622f84b30905010620b80408a7b16942b485b516961dba1b6c54506da14f21e0c3c111ed1a961b0801f006e2c52346c3930e25198633a86830c732c3447b42399d5208e4400461f8aba187a318cb4b06f5188e20c83b68c3f06b44f0461d975205a2307c449089e2d9c0ca82eb00dd182e1e788f68c0b178422986e08bef164c671423785ca08da0e6c3590afe36120dec1bd0399172664884f283db1ca40f643f58de611c43a98e690d410c8619083f48b87131426081068ae715042a9c1930b5d08e64c8898d12da08e41f38e88825b202c096817b1d520fa4031454f8afe1d52297c5c901a228c2264c4c90ee510862f7834d0dfd006e00d8a7c86ff06041fe407f8daa01fc36942e985d2111a19ec6d50da60b6403fc07f0fc50cee33f8420803b0d546cd8d2b06760cf400e837e87c30f84031451f88e239c2210cdb10c9e283c1738605189e115c376842089fb08d401c44ab8966147a244c9f90a3613041c48e66887b122c2ee440b992232821c5c35108ce126435243318ade2a2218ec1c90a4a15e42eb42cb9b9a340a10ac51504290b063418dd11422154a13ecc71073d09c6746893284df14a474a421d8716183a0f8c31d15a105fe2058da882430ce470040f9824203e44cb89308243048413e826f024e24ba07cc38b02fe03e42908a1d0c3d05fe0bf8d29126d05fe49984b7024212241c585e1059605fc00681f1043a2b1c74788f7081a24f4305891a82ff12242f084b707160d2c078817f143a28d4138893d130a246c06581370582233429488290efd0b2e2448707126604841c5802d044609c447b80f5169a385c165885d14261c4c3c588cd0efe14a2165c8f7127612242f0812104020e2c3248e171afe215449e8991081a18c422386b307b109c61c58a1d130a04ba137c121071609bc0228b53070104861c58121059612ac09b89a102420b2c1c584ab026e09c429442cb8596091427e42cb82420b2c1c58331169a10f46d444fd81ea0ddc412806e84e313f4138848907162bf4694893d126221a449b41218642048227ec2711d26103441244ab808a2d4c1388b5686e714d42d74271871612ac138828302420dcc22644bf805e0392138cdab04e20e2c38844ab86960d2436e44898ae609042b9838b0912011413e854f09f91226504852e86630e2c1418121008a187208ac51909821a32066c999019a04520efc76b0ede2d2c52982f903bd009e1e3846100b600cc013863908fa1a642fb87d51586022c19844778e720f1c0658c7d14a6106420d81c50d7111b625f80e909f106d64e5847708da32140da881488ef1d744d884770cc2325c23643218642261203ec07d0b8911a6115836108d2124223bc9cb106a165437584f70dca188c642407d80fa170a1f2c5290e2d0eae3458488851b0e141248e26841f083c05e8b1081070f041b487330646188459984050106021c1638283051a2a741d584ab08ee1bfa1adc0c1161e1ba41ad40598a2e155406082110cfe01641f28b0e84272ba44f54037842600da244c21704ed09ce259845f091100e606e8b26803f00e4139401d803e00741ae40cd84b2033235dc5770ea11ad621782c507311ace7038c551d1d07360e6806e8d6310141db46378c6e01ba2edc1c30b52176a356c57b0ea104fe5a6844c827b04f409f89788d4b1a8423d858a87c70f8c656469d883e16ac3b7433f867e0f7c57a8bc68d1b169c28346558386075c037462f87820da422381d70809028e39e814b0145135e034862e858b135c162435986b21954498467d872a19ee29487128ce30ae460282c486b30d64399891b06721cbc398847d17b608043388e1b119a19e6062835a8ce31974574466d83ae2d4a1acc7310e5e2f641ac87310e5e1bcc30d8759092611f21acc655126219b4399891b06722ba4000892111c20f441e788cd11ee03141ac466f9d2a1c4c1ca89088cdb1cc439786f308fa195c564466391960314486465f80da2ec232ec00112411956574800112421cbc3988a910de619545ed861b04022bf466988b68cb7321449946558e5e1cc44c088cd07a22f643ac4653898238522dac5d7011e174a00dc7050035016633f8058847f1c8c11f400f8e16003a090c391024108ce326823285970e1416541db8b6a076a0f0c5b503c1162e2da858a8b1316d42c444af8b6a12ba2d8c5b50b6116be2da85ae8bb7176c49a45d98bb224d22ebc5d71269174e2e989348bbb177449a41d783ae24d20dec1bd1269070e0e189348adb15b449a456b8ad624d22b4c569126907560ea89348ba3174449a45198a3224d2256c4ad1269173e2e789348b5316a449a45ab8b5624d22d2c5a51269169e2d389348aeb))) (q (q (ReplayFast.packedGroup 6 0x25e408585bb047908de132893d00021df419081eb0e52246c39287270cc20c04192854703ea084437386af046e0c4436188e486231c0432485e103ea082410c85950a2220bc2298979047a20a441a846d07f507d632485e10e0237440fa885510ba21644c889cb109e21e457f8da114ae1f6c25484a30b3233b44068179102a1714288846a86031abc3808e1705e21adc42a83010622128c41a899113962bfc2ce880d0fb633b440a818108d614443b441eb8d5e1784380800103d6229445488a712fa283c41f8e17067a12dc288877f0fc2233419c83d3123610a433085471ba20d4c26c433d926608de2908adb15b219bc1cb85e511bd07ae35787010ec60f743b085f7190a000411b86770d021984341891b07e21f3419e85990d5e19242f08701193207ac3ed8628867b1b1c1ca8adb0e0e239211bc6af0e021d842cc8763190a08dc5fe833c846f19242f0870110aa21644c8887915fe08dc52b846b09521e9219ec6af0c92178470b8dd10bfe086410483f710ea0cf216cc2d90da90fde32485e10e02264457f860508d626c468d8814879f08dc25487e2836b14442ca864f0d6221d443f81b5109e30fa134c1c911990996134877b064224dc3d48529127a1df41ca84cf09a626841c5830b0c9a0d6439f825b0b2a099448583cf0da61d4c48d86750e522742088c11111990c863be877b0a52312c49e42698ef624dc3d483951a4e23820d5c0ff09c209a43aa419f8b2a1444357877f064206ac414882d033e272c4268c8514fe30fc1fb8cea8f0b296c490409f808a027c71547818646182c227477d96761dee52d8642830b061403f47419d022382395c5470aba13cc306c0d311990cc612888cc84271c3c306833083bb182c1094133900a2264754856302660fa40ee46bd879a233228fc3930a3d01de0d88077023518fe02d80328bc732bc3c145d98af22332050c0a10bb102a618a8d89100626642f18d0f1a9602a2273c3d306b2161427341139332044a1f7c561018a0fba0e6c1cd1199073e0e788cc89c315ec13c4409906e246a164c6f30895048e33a82c88227096408981231a1e18fc40f43ed8e56221a162c3870c161af44c28409063e111a071c0e3058908ee50783ec803b007440140e38966117c0a084ff0b3e138424285fd01c607e411d462f962e09640d287828a3f0c8c31744cd88f6133428f46358de20d1c31a433b84220cea00eca0f0039170607f898085bb1a2c2e0427585ba09d2339c33901ba1c8c2aa88828ccb09c44874435829611dc1e380910e82003216ac555073e2264416823d113e202c44987f30e460ce41ef8b17130610cc21a80c705a90c361cf899f113e02dc405830d14f9109e05c84268beb230c01e8946868b0d1445b44f789ee246a04ec33901ba1fcc4d8866501390a762fa829d0ce5004e0098c788ecf2c8c49941fb8cae07ec5d943c98bfa12cc1218a9101c626f207fc72f0791028e05180fe8d9b125424c84ea87171b3447b4041808223da154c2a907150fd615483f483e307c447b41cd839a23da23bc47711ed09e613c88f68c5f18bc47b4213842623da07fc0ff11ed009e01388f68107020c47b465f8552197a04ac09511ed18b631688f68323064447b421b843623da1cec39d11ed1d965cd88f68ebf303447b46518ca223da298c53111ed1d765b988f68a5714ac47b43c9879223da192c32511ed0eee1dd88f682c7058c47b436986d223da1f9c2a907e5046615481188a33146447b43a7874e23da3a4c78f11ed03f607e88f68487090c47b47479bba23da3a0c87311ed1ae635c88f68e771d7c47b471f9d1623da048c09111ed1c6659c88f68e1b307c47b470b96f623da159c2b311ed0cae154832a8e1337ac47b4707966623da381c2a919450afe15f88f68df32e5447b46f3960223da24dc49b11ed1bc65cb88f68ddf0aa45a146ed96ea23da372caaf11ed1b7e56988f68dbb295447b405780ae23da02ac05511ed0ade15b88f6863f0c7c47b429f853e23da14ec29d11ed1a8e15486a28d271a4c47b46918d2223da15dc2bb11ed1a8615486a080b7016c47b429b853623da1e9c3d311ed0c8e19188f6865b0aa419641f383e623da167c2cf11ed0b3616688f680bf017c47b46998d3223da34dc69b11ed0b2616488f685a30b4447b46d792e623da1ecc2a907b11a5e34b88f68447088c47b4229845223da193c32711ed0f361e688f6878f0f1c47b43db85520f6a1eac2a907a91b4e20085a085f30be425345198bea1dea284c5190a111b3e3988e508d9b0d6450346c392a60004082892485330a6447b43218aae1654361410586420412163c2c711ed1b1e138890881171c9463040498a4a15e406985dd09e604c40458048813f04dc04f81388b8716ac2e184ec8aa70ee41db83b114ea154c3b946b585ee0952358c30b19b119ae0638ade8c2b1a0c5dc45e7916a0f8c2b6ce37060e1e0a1f0cb53088d06760ce83e089cf30ec47b4407999a38944c043ff89ce185216dc6db05b61b4a119c64d0d5e12a425185950b3232542f38bdf193208ca14bcdb910de13c437a86b084d315ac23e42618ada0a5a10fc7050cd611b440c4205840a10b411a822b0c8e39bc22f848506be096c10f4221844223da10fc1410d69081611a8647045639bc22f848504c2248415c821f080e3aba01bc3091016) (ReplayFast.packedGroup 6 0x1b5c24f875d08f9028e48d824d000224f4002825b007a24c408480a2806b246c1268001127a001412d803d1262042401a80a3927a1ce42168c911a8213cc277811d073215e42ba86fd098a105c34e8e07029e11f201ac91b0366000449e80051802093401e89311c8e0d7440188050402398c21387b30a8e233427983c70122143c051811b001a00d431f424d800224f40028315015e00f4498824d19223624600899f1006246c21388cd01ae033c2a1424d800200f449880af127a001412d8109085a1c3c38983991a2e082c4cf891b0e72381c20b80410ede23344e288031cc6109c2a3869d049a13ac5fb84c51cc205140d084d485d7169449e4279807a24c4084872d02cf059c0008b93000224f40b3856f04f2246c7518a3c84f31a5c45b8279126d0ace6488d410a7a0e6213cc001127a20dc002416782ce0e7448d88cd183222da0b3cea304f2059c23e42798b0209e2078c8cd0002024474880f1001a016c010893d1492347c38f888d082e00fc21b848d0566124c01940278452009a051c34f0145030e06180b512f10b76498803d169e0bec45b8937058b354447040f1878e03c43338413082a3a9435c42a987be0d92148c3c7119908761c681c1100507c61cb8657044a03cc021870903e20872144cee91d4a187200cc01910350a1e14c862284eb169c49e426588f61622130c77f1341094e31987031145092e26185250ad213b211bc1731199087e46683cd02d90656243848113b100a601488cc822b32dc35d401b866e006c4cf41018982169c08a85090e6a399421884c9032a0dd4053810083fb0c8c22241f5883a0a420efc5f5125904fe1c9813e8017002c081851c823b15a42d28737023904c62af86890e9504762eb85b503bd045e2678344806f082c343830f0aaa1d346de889f10061f7c01b82750865041e06085130b7e0d5a036c5471a4a227c40589670a8e1ce4692889b10ce0f743b6876f0d4e1734343830f050e1b52034c3cb0a9d00860108a3080bb1f7c41e402982a60982010c0d1022e008c0fe821f023a0d3c1a683470dfa1bdc19a86fb0eda1dbc3778069046e07d401080290a4e1c3c5428333193a13d471f402180461dbc0688529049a16942d5810700de04c4148802108fa15f40b5402981a2008c3b781f50eda01b406880230ede07d43b6805d005200ac12986a30495094e334824b8c36094a036c02301a205ac29c858908f21264249806c83eb010c1cb812f15b234e2036c06d0956094a036c4a700da16bc29081f4846f01a401186f701a2045c0fe876d0ede087c08e83350df60ea40a3814b00de0a44268847d00ba05cc08c857d092615cc56c8521072e07d63878c9d1292186a034c6f70046034408b81fd0ede04741a7834700d200fc02981f504960ea42b9817315b608da125c6f7068e0d3c03480d1022e008c0fe81f500a600fc3b7811d02d205ac1e18373046f2b641cb832b0126123425741fd94a60e940fe421f8046045c06886f7079614bc766847d0ea62dbc52981fd875a37f20b3c6930c71047608e820102cd07d60118529049a0bfa0b3c33506a9058666b8641122d04760b080d100b60f1c08b8169076612d408e83470e81058602d83c7022e03440b483b3059e05cc29d849908fa1a4449b411d8eca088c16341179d4a04741258117038e0d1c0b0890905f624a20b0c167022e08dc0e4819b066a0c3c0fa8355042e05844ae41f581a21bf419a8355042e250c2938e3e822f0d1c0b3811d008608dc068822703721a8c07981168373017475c411d823a059e11b896f00f504760e38347046e0714752811d121224b446f802314a62d3c14c821f04ca1904494411d804606e40e481c5046e3a940cd833514a607f40b3821f05320bcc2f483730a6a148423e8b41023a26a40fa41fd83fa072411b8ea50336034419a82650512118408e89a90d0e23b2144c3350df621bc2f5811c84cb0f1c02d8299045210d4167869908f907f60e28ea5066a07f452982530532087c21a81fd03923a940dc81c514a61bdc3b6876f09a216bc2908c9d0e1d094e5a8835484970f1c02d823c823b0c3c4d488ed023a238a11bcea5038a08dc49e8a53052108f611183a6846f1d6c011421f82ce108a051c749014507d633a86870d0623b447483590ea5075600088de836b01bc125863080cb085c16e40238642008c49e877d04ca01942fc84cf01ba190c1ca8adb0c0e11bc73c81d5126607d40da86a7043e1ccc1e282a907ea1b3c0e384a508920bd42008253069a0b4a10fc93d0efa099406e8321004601943218adb126607541ca84cf1cf207d40da86a7042211bc30385f912360ce433c88cd038e0f44224844f07ea0bac32f84a5065a10ac04483771a9907d62ca82c5012a08c4485891b1bc214dc23188ab045a20ec10f41d5872a14b43884065800214a43c2402383ea246c19080650a52099449e80ef046e0e540ea82c50c16113c372860f0646008a11bc0010e260e3c1cb890919ae237a0fac32100ca24f43be8265000207d411e807b046d08f6132877d0afe08de46680c5199107d619286390ad60a24085c3950129019649e86af04ca19242f0870106421df400081eb0e4a1ca4393891b0cc20c04192854703ea084410c8209046e218c4c8886512fa283c43a88a70bfe295c36a8453095220343f2831b00ca)) (q (ReplayFast.packedGroup 6 0x1bbc446403f86f203d431d8633082e0d1c39c856700de0bbc17b83bf028a2e12015c009071e0de43198417068e1ce4746806b007e015412a84b308be14044ee87191bae049425780ab0436024a013c38f0c76105c1a387391d1a195c2de8e93158e154c00683db0e11008601e803500160014001893d00960084013838f04da105c1bc863b005601042ad81a91d262b1c759811f024e003411381b900a601a4129826502d501a60a580ab1cca11f2020c005000624f40058035007a012c013802b071e18ec01081ef082e09b4020852700d2117c2668dd70156094a034c73905de0efc0a5857305a61ad43b94041806a3a54013402b80d2149c0204027809600d40028003127a10b4015852701a6156c03d84770122009c006407b806a00ac293855b00db242c01bcb4f11c100ae025800b007a00d40028003127a00ac034807b12620014001803705ba245a034c0210e720f1c23b8091050e0034752822900b6034425a816902e601bc0a5803f03721622015c03500960014001893d001601a423b8091005607c4006406985ba242a025c03d006a246c19c804b005e26a4034806d126201ec4458e7905aa242a03dc2dd11b901b6034804b12360ce401789a9006a149c2ad8aad11b901a6025891b067226a401a80870096246c19c89a911c200bc01e89310aaa00140018035127a3a3473c891b0e4609c425b8b230ce609f405785df08a20b0c6df8b028097002c49d891b00da012c01a803d12620e7c44f880b0aaa242c7468e79126612dc339827d0bbe114403488e107c60c32034c2251605012e48d803d006a0014001893d0096224c44f880b0fe61c8c19c803d00d201ea025c5270ab6034c48d87230e8a289433a85470e5626d450680d5196609445d28a3b152208841e48519053a1b0412b8ea5071e135c09c8151009606d203dc087006901b601e80350bf201ec017806d1262021e293855b11c101b6036899f14fa079c06380b70ee900be005893a80570e5c112888b0a62117c06c8523005600bc0fd828880f70f7c0028003127a0c545e38801100e263443380bb092e08ac10282730d4e1b5433a8d9309f501b619b80dd05522a1c1cf40498d66149c15c403d810e01ec01a85290572002c49d8005000624f4137867b0a521c3c3238739072e00f403688cd078e0124010893103d2044c1ee8bc880db0c540028003127a07044018877178e05ec21c83dd02f21db435386d50db21a1448582390eed00f60028003127a10b403688cd07b607041f98803007901b6343830f000a000c49e85290e1e191c33d839704de072403680490bba24c425080cd143d021e01a867b072e238203dc0350a5209bc33d839700f60ae2024c1c9063a034c2bc85c3009101ee470891b067e242a034c175116a179c61e835706aa1e7c72282030fb2025c04d83a3013a0a52005c005001622da027cea90bc5002e6a8800b11c100f61ee8966801700f4137800b12620014001893d0e5a013c19b82310e8e30040348662809f0d5c4d480c5039900f60058931007a3a3473c804f119a03142ab8a5d10060e32027c005000624f401e872d06061cec0e9891a807b0014001893d00161cb4027803d0e75013e49888cd00670314301400b800a000c49e872d001600cc27381670e8e23344cb8d5101c6246c0d682c512160f7c11a86ca806700140018033000a000c49e807b1bf6013c23e407b800a01ec1628003127a37ec458840708fa195c3a785ed07fe1c3a03dc035132e00f65a7890a806b001445b40339726084c29388b680171cb435d8c9104260452002c001127a002c13c8005041600f449880330b0a01ec7574033800224f4002800b04f207fc466400b927600d449d8033000224f4002825b007a24c4084842d1922350438780870732023c04c847d193a124c22e848b0bba174c0c685a7011a09440de841d00150236084803d1262000449e893b19221c3c216800504b635041cc808f0066021c04c8c9d08fa117407284930916174c2ee818d0b4e028c24a8403119a076405c806b011a30041eb81f281471ce420b8e07001611fc13d86fe813310b40848001127a001412d803d126235041cc80330132138c2bc88cd0172267c48d8417068e0ad204cc001127a10b4084800504b600f44988d4107321cd434e81f500de324438785b50b4e3274237836c811f10b40848001127a001412d893b007a24c46a08399010e324401982b908c22a440728735020207d46b6869d00de131427185b50206023c46681450342306448d408f807a24c40198001127a10b4084800504b6021c54887351a820e6423080e51ada138c648869d03ea01bc2da84c5001a139438786110572191c0de85dd094202140b5807500820d0c10582e104562edc6a140878e6e0aca019c087183200ca043c035049a00f449888cd0af2172201ac001127a02a40024033800224f4002891b006a02e446680a30066151c043832f011e26a2043c03d126215c42c1847d0a8e06cc1e380910e920a7c006805b010e0b3416782fd040236241aa808f900626645304087800224f400286751a0900ce126803d126213c401a80a3007a24c41268099000224f448d886f0e7202e446683c7050e02440d98109085a130c13d805b02c605c40c38a4503c2021c04780330402046c33a82bf076e0f74533812a8237) (ReplayFast.packedGroup 6 0xcdc05688e3110a158406280f71162041c4cf88e5123609d4055825281ef03142b080dd072a042c1f2891b0c8e1c8c5388a0b041208644498899132220b442c84dd0a5a02a407b40ad926e0206108864f0cfe0fbc4984011926e020410b80110052102c65d8647015a237448b868b13460c2c0f8833504621f74055828f02bd00ee066811c802324c40088081126e085c5504011815a020449b803b00e604043278010820304044584073917209bc486403b916e09bc48b401186161a2c10b81f313ca07c453381310fba0ac40398011007502b619b8081134e24da040c0810052073c35e85d9192200d42eb85dd022a1bcc0568256825303444864081810200a40e786bd006a246c5e68930818719045e688e2810322dc13e8028806b02ac12540298102002449b803511be00a400288b104de0bec46e4029806a237c0148005116214a40bc89311a82265c38788dd0c8e030c09488ec818724dc442813303e204b4104889f1306158c6878551018505e601a88df000a22c401480c504de260c46e41398a5a1c3a080c26f11b900d64908035124224dc32781010226335c4cb83150422245c57486bb0cea07c44028879178e06ec36a41138c8224da080c931005224dc030c21100c100c6018806e805300a4040c035124100a61198269005204044768ae90dc614a413785dd0eaa1d440bc848f0d4219a4040811c82030a5449b4029846600a44768ae9051100a6119893704d2084453e80290522246a014c21106ba335c53e8355015e246c19a8113020201bc02b82370dc600a409c8916852b335c137890a85131b8c0d08754850f02ac0e342459cde23820ddc3dd037508ce49b864111c1040e063838501f2070c32a8245143a0dec5bc834b03de09d408141fb872635020afcb5d02e60eda0adc29101560d1c562812b03f616ba09ccac50dd900961488057004a05a40448139025e14845d440d18d7a0e24119403181561c2c14c8113076a0d3c0af815d02b600344378031058d009602b823702d2052c0a485890936009414340cb82f61af422286f3028e0ed414d82b702d20344065800c850f0a6c006427d8d7a05ec1ca844f04f3112407286f284e70c8c1c2844484db033c06b800c8397051c0e540ad8bb2073425680ad192506560e78c050b52176c2eb81950961092e5ae8223823e112c08a86f282532ba42bb86bb0d261a6c23e824b05d604a42eb41c7869a071a0a6cb5d0239005606080148107182c04182bb04460532132c1250a91097e379844e84af038c225425396ba047a00ac01518f1076e37181da84a30bac0f7424d8ebe19b4113424782f608dc097816916362afa11cc187089d08ce3af8191030e1bcc1f0422f830e01ba113c44708920c7c32a422183ae333a10ec32901c5086e03a816e8427049c2e6871283eb2b141be4101815604040fd41138156044c0fa42058ea604463aa8e690d2604420fdc291028e0ee202ac0c70239009602a8499091a009416841f7818e11320fac299076d064e2b28236828b064c0a24007800e0ab20f9c89903e3216469540d981b20472071c0e501c601ba0f7c0c7023d07a61bb837105d1079e25e8b6c83c30e440bd844e82e3274c0b8875883b7274c3ac41d986a224820e6c05702dd072e0b782b70769072635386af01562b1408e412b958a04ac1d883b6830b1abc449889b1322272c433896d185a06145f041c785220a6c01f814b077907162b983b8825702ac562812a8133272c41a80dd01ce165428a809909f21a9c6db41bd89821b343294099906a26340738595001e026401c41978a2a1654073827f0f5e097a0a8c50b032e05420ddc6a7023903f6100821701fa1d94123863683730df4281811e836b049c17c811e82a7054c0ed41b382a6162a0d4c15307b105a60b488cc82df05bc466416b82d623320b6c16d119906861e988cc832b15f446641918376233202bc057119905960b288cc80b7016c46640d181a2233206bc0d71199056e0ad88cc830f072c466417f838a23320bdc1c7119905e61e588cc82e70f0c46640cb81962332067c0cf1199017e02f88cc82e3161c466414b829623320afc15f1199051e0a388cc82bb05744664149829223320b1c75b085505463ad85b0829f1d6c36441458eb616ca095c7731279049e3b5893c823f1dbc49e411d8eda24f208dc771127904562d5893c8227106449e4101883624f2072c4111279038e207893c81b3107449e40d5883e24f2069c5ad12790336268893c818f103449e40bb8e6e24f205bc735127902ae39c893c80fb17cc03e40a98dd61b82051c05906750276380823281330d8c23440938ab20652048c6490581023e32684ca811b03e41dd4087869a18b2042c5131c090056289801480f7193c30a40698c9e1ac2029c701045d012e28b82de80831cf4263403f869a064201ec3c106d100ce07c8a14805f0e1c0bf402384da008a013c0850849008623e82af0d5900261cb867a800700d401088cd0006002432b839713ba002e019893080130084466803d005e08744704003807a00840058035000a000c49e842d1d1a002448d8997004d00ae15e893a804f233449880c512761c8c3b34009871e3a3439c8347082e18cc1bc863b001200342f7842103ee2a9c05583be80130e3c013803f00d618cc746846f001200ac12a83db0a8a)))) (q (q (ReplayFast.packedGroup 6 0x274c224821d03c100164908005116e00640038017126e018402180c5042e0bec09080911216072448d40199242001445b8921000e005c1878009126e1a0c10b801915d2008c1cb804315b2242c70b82f110be1a9c0e487df023a049c06c891b056203542b9837300de0484026817f015e05aa011c0ed000d0076115836a803324840038017001224dc002801d116e085c1878683049e192470b80911276217c42c86a91be20d743ef88790e420ac400c86da803b001c00e83d5002e03b44908931022e0e5c49b890b068e2b142d18649075624ea00ec0170012001c0768931126e248408b82171d5e0e5c055890b00460d1c562801d0b45001e4908007002e002449b8063009e001445b80dd035a0e5c57d80430e262b64498850f0cca155c0628261096e242c4148833105a00a43e2884d123629c40ab896906720fb410c82090279018e490800715d2018c0b3834480c7013c00b8eb500c32bec498405195d21d4a027c097000d010e1cb862480532ba47518347158a00760e2812a800f2484002893b116e24dc00386491242005c004867f003a15743a68899105a00a43bf8eb504e2242a00ec01d0053093c498401d872e007401480671235007633f8cfd113e096440588b5162e06940274007926e002400b8921003a001c45b867f0aba1d3444c8859113e202c622889d109e1f1430f8319060e0bf40d682770412086410084cf00860d7c13882410bc2067403185970bfe05f42e38481175602d422b4043825a242a003c8b7126e2484004867f04ee082410c8017003a133c003835f071e00a40214007802e248449b8009003a19fc13b82090432133c003804380e6246a003c60d126e19fc00b8287126e093c29383970bc2001c6fc84c104f6010c06f401d8cfe24c42aa8cfd113e226444d87c5105a21644338a77003a06b406283ef09ba056410c80510f3609640d2401d92620074030891a80cf242c13884b70ce617842de40618cfe33f444d886714ee227c405827704b20f8c0d2856c80530a44055890b158a0d1c042802302b6168a00ec67f126233f444d886714ee227c405827704b20d1414880ab003a2b141a380850046056c309401d834a013c485401791c224840148017001224dc00e80c51801005e49089370052002410683090c9e1a0c0f8880510f21f745e2843900f601a415881a309460b94033801704761f42014c02900c224c4490809b0012007449b409b95d2068453d875480c324dc0308097005102165628084812f2ba40d08204805300a40028920810b052c1dc402980522382039c0dd06721c8c4ba8893113e1fcc4058175116a0d5c064809b012e31b2014c92100e6044c49b800900520d7c10888c3099e193c18a801d010a1a0c41b81f1100a21e469d8bc7087201a40d18ea0803b0c543278211003a06ba042c64b014a0a4437680f080e7238403989211262002449b864103be0c54325864f071e084406e80a5068e008c0fa837b12a2036c11585111a3a1f3c3e88835141e19ac3b483551a56225c2c88c3280e700244988921126e0214476888511ba01cc2aa874d066e224c44f898d1016125c45a8ea9195e2c5c231825910f902160b0893680e724dc476888511ba33f41f383e9113e202c45a862e8053335c48b4009805200240428073116e04543054085813e002401480f715d2021408e40f7813e00a407181d7089e03dc19340a18dc608dc050816e81ef027c0048ae90eaa02fc10940f5839a30ac11b409f80520e2404f40bf817e1d4a04fc00915d2027c07a811e817f39a405f40f585d603d40048ae9013e01cc45b811d01ee04560148009078a24dc4e98103923602e409040f78eaa15ec15240f5801200a4574809f0c161d5408f81150b9e0b2205fc6690d41027e49b802900122d7404f80ad8462269a04fc43b15d206aa008ce6908f9002649d8011005224dc04f8008810b112422381c3150500261c98009018e040c0f782930236113405b82ec80130e4c65f867f03f602b408d811f0e3602dc303800905da11340e788b7126602142cd890c815b2d741c980e3044202fc0d480f5072632fc05640bf81ea0e4c0718221197e1af405f893281eb0e4c07181d7197e03d445b409f802200a408a8b4d013e0e1408181f6813f027c00880f7005104c60e78173089503de08a80f6813f00a40988937013e004409980bf96ba246c1ee81fb017e0bec48640bf817e242a099c275126504c6014809f04ea004449b80ad92662d7448d872301c6075c1ee81fb072619fc11086bd046202b404287e9160a243204fc115002200a404f80f7827e1744346409f8052004413a811501ee038c45b81d70a520e4404f40f7818e040c09f40f58a52027a056c7230fea26644cf83a10e9602bc09d81550a8e087a017c0f5005e09541a487c680cb073c35e844a802300a4032840b002202b407b859b11b903de014840b1d0502b6014808195fa22da032c065127501ce33e802880cb02b40088029126e03dc039808111c6237403287970a262392039c011015a03dc49b868b042e04c403940f78b3603da098c24507dd03de49b868b042e00a474f88e311620fbc1ca864707c902b6008893b005224dc056808111c6237444280c5018e1e5c1c4822711ca0f0448d83390e4629c407b808516e10406108864f0cfe0fba056c029126e) (q (ReplayFast.packedGroup 6 0xb41634065839e01dc032407b8012001400e80011242017435e81cf00e603440108937123608c44d18937018622c203cc0050e3a24dc33f8743026a226203bc6bd03961bca039c3230c79017600280011242002449b8c150782008475a851f00ba040446e4021801200140008921182a24ec0ec873308ce15ac349802080d71d64349869b146d019e002893712f21de40458c25062e314a00ec0050cba2bf400e403f8dea130c01f405d8712093200ec937003a1904004840b1922019c2ec86bd039e064c02e85dd0bae035c06786f5001a009c0e3821a80cf22dc05c801d126e002458989170c1615dc48b80638dbe017e5df82ae80bb13ac21e8c92803b001402e81d515fa01744588009000a102c64888dd0b36176435e81cf0bba175c013801d02de15040a2405d800a00040fd892080a332cc25f8cee809b2d54022c1510a0d00a601480071262037449b867f000a1c7445b83f90a2e0304449889f1132226c1ad84df0a66272c3c6885910ce17ec22984b9097601e403b8d0d06de0b643b14007800e238201dc731055e05c423e4007800a000449083930c4a00a4003893a8063387c51a8273031208ba003c931000a0004490839300121c1c3c0818b07ba001c6e181530062155c3108ca11236143c5f58a5d114900c61c980090f0201ac383818b000a058c23381d901060aba003c39300121e0438383dd0c1624dc32485e1000a0c8c0038187123628bc5f588a5141e1c340b2805f14721d52015c06f05320ed2014c8e1000a00a40008921072a00ac49889370cfe001438e855507f2224c44c889d139620b4427803104c2189a018c0090646001435e82a31342189a015c029126e19fc00280011242002438e85e10c9200c4015818514e500c649b86490bc219fc49080f90012001438e83f9030a242a014c8e1000a000449083951262189400480050002248449b893b03d6042c70c401d99de122c32940178cbe1132004c009126e190400e400981da002400e893b1216005c137801983fe22da004c005000224840048afd126e03b449d890b071227e454f86088013007449b80ed041a24ec498890b00122a8445b4009800a00044908ca1003a0c2c49b85b904ca2684004891b078a0a82004c0050b2a00044908ca1003a0c2c49b85b904ca143c1c480dd041a1a0c1cd87290032274c224844f07ba2d4c0448a470012229c0578134803b24dc002801d0e3a085c6f880ed00022484470890b051a3aba00ec93b01da00140008921126e238448586210c11005e00280011242073c37189d303b60d443aa872f0d422bbc00b4019818a29c200bc49d014100264e9817b025e091c06d804d0ed201741584007889e111c0c38404800b005c00c8007000a002449b801d0172069c2ae867f0e9a227c3e281570276267c1ab891b066a02ac5ae83c10771007600380050052005c02889370032001c002800900b2193c33f8837008a246c055806100ce06440c3844300de00c401d801d0251018633f864f042221dc01c855901450146003800500a200a635e802908920644379844680531af407286f30051014603088e0808b1af41ee8b5d018e038c220891b0462015c11f813b169205a201cc999141e2aea00bc017116e24dc00c800500e60404011401d842208d46af8063092e0dfc01c401780a222dc00e800500f622dc0038005002e025448d40178032002449b8007000a238419180c50cfe29c410080f9121633f444c8859105a227c3e28893132226343918b231342082410c833901ba157400b819b037e097402284dd0e2e14b409e80a907d90116323864901f9005e22683dd01c601141418017026d00c65ae86bd0322061c018406796ba1af422582fd0daa1a9c0334051800e001403d86bd00a200a419188b080f70e541c988b080a300a40bd827880330064028893a80c717843f487ed141e1e2441f817705cd014600381dd0009006649d8019000e001403d8063000a24dc1088dc3000e182c574800900a21a6c3aa81b30a6a047c5ae808594e2246a031c0630c162ba40288693055e1d5429a81b48033001c002860b15d20e54042805100320abc3aa8535024e047c06680e5130a097a042c7810e0e0744071407b9276001c00286bd15d204440284073800e09f40024069832208ba033c0ab029900ae47180f91219001e0048937000e019c034864f0d06085c0f9802a80d3001c49b8409000a2ba41e280bf0299019e003893700ce190449d4067800a24dc57489d3017e01540a680ac800f001400380638c0e2382030c393000900a6223844f030e038a003c005126e001c70b885910f203bc48d80ab029a1a9c0344007926e085c01486830c92001c13b88ec809f05cc2d04007926e00a400280071162085c574804f017e274c1e28102809f01540a682aa805324dc10b8007000a0024014804f1c2e216444c82bd19a6230a027c3930c1202ac5ae8173029a047c2248447031a2a0a014c007000a24dc0148043116e18840814043840e22da014c00515d2274c1c980bf023a03940718b4d0471006600c8004800f002449b8e1710b2226400382bd1276001400c8005000e24dc082891b0242031400ec0230009001e49b80050012001c00e802395fa24c200ece1710b222643418cfd1275001e002800700333274300401781b60072003c17b0722) (ReplayFast.packedGroup 6 0xd5a01dc02b00c602040378009007211f44e98b1b0ea900ae0158063181e000a015c009000601240158607010900ae015893b1b0222da015c00912610076040801d0d5900a604086e31721003632a800c804708b410182668043061c0c884050055006e28580a70ba9004e53d81a100d500360558b5d0782088a004c00300120204031807700fa003438781410b3e13fc242803d03cd00260018009001b018c60740098006018c03b800d0e1e0504303859f090613fc2428009004600f433481f9007602ec26d400d80c601dc0068013003619a40a084828037018c001860700ee1a8c08c801b021e0184237859e8027018c03b8067012e181c001400d800602240108029002636d40064013811224ec48d86750132242a006c01300ee0f04043800d008211f2009c0130122018204cc06300ee25d40f688928113018c03b80670112025e0a0859e812b020453d89d30ead000e0018920812702dc01d40019aaa0002001c003000102461148000811b0894000408b87160002044c6510001021633880008093012400040839c4a0002040c359000101fe232800080fb0a2c000407b885e000203cc58d000101de22f800080df0e0c000406789f60002031c4b3000101862fe800080bf35b4000405d8486000202dc313000101662398000809703cc000403f9766000201ec9ef000100ee54880008073143400040319a520002014c6910001009634780008047186400040218d32000200ec6950001006e22d80008027118400040098c2e0002003c6570001001605d82508003001c49880050cba2bf445b8937004200041088cd300250006004800501ba0004009801d126e006c3578649004624ec38e855d10461414165867f1126226c44e82d71b92272c433884f0be601fa00dc0050cba006c4704021800e00844984023800a1974004860b0b82018a010c90b0026166c00280810cb9004e002865d0026008c00486bd00be004c004802314f61b7a00dc3890075004e49d89370c820074002871d126e006c216800900520e2406e867f00621d0c449889b113a26444e58867109e004c2f086490d5e37245f08a570daa17cc1e74013926e19fc00e80050e3a1d0c44e884f1136219c44c88591126272c00980090d7a10b401280390be6008401f84a3007a238461483230402090201fc01d0012172c16d86db03621f8a010c02111c100f600e8039126e19fc002871d0e86227442788931396203401e807c806300c400286af126e192438e803f185a22944cc8d02806324dc00d867f0012007401480dd0712001401280310d5600fc70488a5133223844ba801f123500fe002801d126e19fc38e85b7190500c60098031003500e6287852d0e2900c600e854b0ab2207c49b80310162069401c4031933e00c201ec5950a5a36444994039803a00a41c48025126e19fc13b403192360a344704025800a191c12281e5006609240124021803a00240028593033217141ee819b04e5007e1c286bd080200c200dc93b1216007c216801b000a24dc324867f0bc21c7400481851a05006e0098009007a007c00289370cfe008448d8975112626343f989cb0035008600486bd007206440c3840500de0a641da815d0292238429580208073004c004803901ae033c01f804b00b22394295800c80b3002435e851b021e100c0de800d02de0a6c0a386f30599012e00486bd003a001400783dd00ee112a01fc4e9027100e649b867f00260074002871d00121af401f85470e86224c2968099126614b46c8839311c1008611e800c803f24ec009803d00260074002871d00121af449b88371236007c070826d0042243c28a85950072151c01f8191030e1bcc037840505320ed40ae8149052e0b1a01cc9370c9e19fc108801d000a1c74003807905c61d0c05880bd0126226422b8859189d007e00e89370cfe193c03083eb126e36c4107801d00721564002871d066e1b1406e80a30fd21f445dd834106c2007a01fc00902da08dc0a4805b0806003401f84f0807b001c00e8005126e24344a380290e0a19fc327833700c20fac01c854b0ab2028c1078b131b621fa43e888a500ce2eec1a0822d021a0a0201cc0050e3a0cdc36289370c9e084433f870500f21d0c01c80b1017a22643f487d110b22eec1a08c4f0d4900ee1248a0900660794012c485092211c40a74023800e24c2010c51b0982363c277854708a20b8a009c8b70046001e49b801d099e00840038211000a193c01d8557018a00f428b8c17034e395c22a80130fd21ec442588a517ba17c463780590096009202cc0dd0f9a2f0c0c1404b800a133c0008937003a00f428b8021000e193c60b84530076069c1088557018a395c425854d0f622f742f88c6f1a1a012c452887701ba246c33086d5060a1b4458987a280af023431a403d926e00742678021000e084401d80c5010a001400089210012042c45b403b801200140008921004a03fc35e803b0eaa004658d8010804b24ec010c01d126e008402c89370042040445b8005099e0004490817b072a24dc0108009042200742aa873f14fa246c06586f1080a009405780788043133c014801d803a24c40028001124219f4002801d00020084490800900ba1af40e7807300f600b42a388e1126e084403c80c1116d00b60e7803d0d7a019421f840500ae073407a8237075e))) (q (q (ReplayFast.packedGroup 5 0x22c0008e8d00ae246c394893b000e208c44986af1396196a003c0090002003c07c802b16a60f7435e817b00ae246c394833917c222b445287f913320e84512813b0a8e0732000c08b1276003c0008afd072a19ec00480dd0d5e208c44989cb1c12166438e8c851136219c4c880070c56238402084590db2344c18b8782800f03ac3328eb5127d0006045893b0002003c1ca802f1215000600788e100121af40bd839515fa001c191808d0df2012c142803f05ea0002008c1cf0d7a17642eb85dd004e08dc0b780cf01ae01d4198805b038d003e00788b70022004c01888e100c224ec0ff80288027003c45b8011002606dc498401388163244485868d006d004645b800f011624ec0088931002615843fd8899105a010c1b382631941004e004800f116e0044498808b12761c740e786bd01a201cc48588e118e6196448d83dd005a04c42a386f3064e00540ca893280230024045893b0e3a102c648890b0d1a2384639865912360f742cd85d900c9003e00788b7126200cc0098d81127600c447081ff0021004e0078013116d00ce498890b1b023ad400fc93b0023274c040875501060042009c931011602ca007c009003e10c40078389002622dc4998595004224ec0188a9f11c2246c185872913a219d40ff80948043002435780dd1c1227dc0c7401f801210c400783890026022c49d871d0d5e22dc4998215190a1af445288a9133220fc35f801f11c218ac0298021123610040234021933e353c687888f08e9007e35e8389000e007c191808d13e200cc48d805d054e048c4ba40139956130428d8d91008a013429f805100b1003e004843100c6242c0098009001e10c4031890b116e24cc2ca80e70a2a31dc13f891b112601c407d893a801f002421880631216003c009c009116e065c499400f801210c4031890b002624ec38e80090d7a1abc45b8933001e039c63b8c8507ba246c45687f109fa2384010803880c7130428d804d189101860478008809f0e041a486b4809300240638048805700240bd83870d7a00aa024c0ab009d0106004809d11c100860468069004205741d34017837e005a006c00d01560f0436e403d8efe20b444c869f04b615745308a250cf2246c1058009018e02ac1e085a0804700242ae81c10fd21f4442584fd16be22440c080e900460c141fe87831c8a29f2011c009046a008c621879104d500ee05c8427133e212c48d89ab0156163c0f7402f80121c74017865912360f740654039872607f2017cc73001100ae222831f005e1bca010c173004100260018009005601fc040806300ee01f403d83890e1e01bc01c807903c611f4322803b1b86) (ReplayFast.packedGroup 4 0x4003800b0712031c009801900121bdc0408a4916f21f1c0d481e880130024000800b018e0e2403e80130032005c00a8ca103de01542d7847b094e0bb417b844d024a0e0200cc00f00262bf4003808b021613dc4a340158016001c00a80811275005600480011942031c1c4807d03de01540dc8503009d002e0098afd0016003a009c015000e003c49d80190115001e00a801b15fa004c1c48007001e24cc01e8930803722dc00080131942143c01d800e80270024003800f000201f4008810915fa39e431580131216008c499401391ca3b9447140118086003a003cadb116e000400780071942143c01d400795b6001c61c88b6801f003c000801300fa004200ac07d11c1004e007807d00d900461c480491236074c470400f8022000413e86bd001e073c01a8c1a8023003c6488010801f022c49d80090002034413e807d116e242c4708337001e24cc07384fd0fd2266410783550286353c6a58d0f040625e2007c00104fa22dc0688c39000f002400084310a3632ac260848901a6006c049805e800300240078afd072a19ec000801301f23a3400386af11c2082c49889330cf21dfc3748d5c8027003c1ca867b15fa001c56c890b001224c40cf8932800f007c000800f072a19ec01080610b2a238407589328003002400783950cf6)) (q (ReplayFast.packedGroup 1 0x3600780010012001c33e840b1b861e5c45b893312621584083899f0d0e003448d400b810200740f7847d0b9a00943a84009800e19f40084007801e) (ReplayFast.packedGroup 0 0x6003400080091942001c002800b1275))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478545 : (runProg 6 (evenMask 217) (s2478545,get4 s2478545 0) p2478545).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h36 h56 h58 h64 h90 h100 h122 h123 h124 h128 h154
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u154 := negOk (f:=f) (i:=154) (fun eq => h154 ((endpointIff z 25 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3915 u36 36) u100 100)
  have u67 := (R (R Z3916 u36 36) u100 100)
  have u26 := (R (R (R Z4022 u36 36) u90 90) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u39 := (R (R Z4103 u36 36) u100 100)
  have u103 := (R (R Z4104 u36 36) u100 100)
  have good : Claims4 f s2478545 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3614,(R u1 Z5 1),(R u1 Z5 1)⟩,Z864,Z1580,(R Z2563 u58 58)⟩,⟨⟨(R u71 Z361 71),Z3832,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1016,(R u37 Z1906 37),(R u56 Z2765 56)⟩,⟨⟨(R Z540 u67 67),Z4012,(R Z540 u67 67),(R Z540 u67 67)⟩,(R u56 Z1186 56),Z2201,(R u57 Z3010 57)⟩,⟨(R u7 Z722 7),(R Z1392 u123 123),Z2372,Z3324⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3666,(R u65 Z62 65),(R u65 Z62 65)⟩,Z897,Z1600,Z2601⟩,⟨⟨(R u65 Z418 65),Z3880,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1060,Z2011,(R Z2802 u120 120)⟩,⟨⟨Z577,(R (R Z4067 u36 36) u100 100),Z577,Z577⟩,Z1213,(R u124 Z2259 124),(R u57 Z3111 57)⟩,⟨Z764,(R Z1470 u30 30),(R Z2406 u39 39),Z3385⟩⟩,⟨⟨⟨Z179,Z3746,Z179,Z179⟩,Z945,Z1638,(R Z2644 u123 123)⟩,⟨⟨(R u26 Z456 26),Z3955,(R u26 Z456 26),(R u26 Z456 26)⟩,Z1115,(R u121 Z2093 121),Z2847⟩,⟨⟨(R Z621 u5 5),Z4133,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u57 Z1250 57),(R u101 Z2317 101),Z3166⟩,⟨Z791,Z1528,Z2453,Z3449⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3784,(R Z296 u69 69),(R Z296 u69 69)⟩,Z974,Z1758,(R u37 Z2712 37)⟩,⟨⟨Z497,(R (R Z3987 u36 36) u100 100),Z497,Z497⟩,(R u7 Z1146 7),Z2145,(R u57 Z2921 57)⟩,⟨⟨Z685,Z4160,Z685,Z685⟩,Z1358,Z2348,(R Z3232 u64 64)⟩,⟨Z809,Z1555,(R u57 Z2490 57),Z3540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3618,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u26 Z873 26),Z1584,Z2570⟩,⟨⟨(R u71 Z366 71),Z3841,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1020,(R u37 Z1913 37),Z2770⟩,⟨⟨Z546,Z4035,Z546,Z546⟩,Z1193,(R Z2219 u123 123),(R u57 Z3014 57)⟩,⟨(R u71 Z736 71),(R u124 Z1427 124),Z2376,Z3335⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3707,(R u65 Z67 65),(R u65 Z67 65)⟩,Z909,Z1604,Z2615⟩,⟨⟨(R u65 Z430 65),Z3884,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1076,(R u56 Z2031 56),(R u56 Z2807 56)⟩,⟨⟨Z584,Z4073,Z584,Z584⟩,Z1225,(R u124 Z2268 124),(R u57 Z3118 57)⟩,⟨Z772,Z1479,Z2415,Z3424⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u100 100),Z3758,(R (R Z190 u67 67) u100 100),(R (R Z190 u67 67) u100 100)⟩,Z952,(R Z1655 u128 128),(R u56 Z2648 56)⟩,⟨⟨Z462,Z3961,Z462,Z462⟩,Z1124,(R u121 Z2106 121),(R (R Z2856 u103 103) u120 120)⟩,⟨⟨Z631,Z4139,Z631,Z631⟩,(R u121 Z1276 121),Z2330,(R (R Z3182 u30 30) u64 64)⟩,⟨Z797,Z1535,(R Z2460 u64 64),Z3488⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3791,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z994 u28 28),Z1765,(R u101 Z2729 101)⟩,⟨⟨Z509,Z3993,Z509,Z509⟩,(R u71 Z1161 71),Z2156,(R u57 Z2925 57)⟩,⟨Z699,(R Z1365 u28 28),Z2356,(R Z3236 u64 64)⟩,⟨(R u1 Z817 1),Z1559,(R u57 Z2503 57),Z3574⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3635,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u26 Z879 26),Z1589,Z2583⟩,⟨⟨(R u71 Z370 71),Z3868,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1025,(R u101 Z1935 101),Z2786⟩,⟨⟨Z557,Z4043,Z557,Z557⟩,(R u56 Z1198 56),Z2224,(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128)⟩,⟨(R u71 Z745 71),Z1437,Z2383,Z3351⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3713,(R u65 Z71 65),(R u65 Z71 65)⟩,Z922,(R (R Z1627 u28 28) u30 30),Z2621⟩,⟨⟨(R u26 Z443 26),Z3940,(R u26 Z443 26),(R u26 Z443 26)⟩,(R Z1102 u30 30),(R (R (R Z2060 u100 100) u103 103) u120 120),(R u56 Z2813 56)⟩,⟨⟨Z594,(R (R Z4105 u36 36) u100 100),Z594,Z594⟩,(R Z1233 u120 120),(R u37 Z2291 37),(R u121 Z3137 121)⟩,⟨Z776,Z1489,(R Z2432 u103 103),Z3433⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3763,(R Z270 u5 5),(R Z270 u5 5)⟩,Z961,Z1712,(R u124 Z2675 124)⟩,⟨⟨Z477,Z3972,Z477,Z477⟩,Z1128,Z2124,(R u56 Z2869 56)⟩,⟨⟨(R Z651 u69 69),Z4145,(R Z651 u69 69),(R Z651 u69 69)⟩,(R Z1282 u90 90),Z2339,(R (R Z3205 u122 122) u128 128)⟩,⟨Z801,Z1542,Z2468,Z3509⟩⟩,⟨⟨⟨Z334,Z3821,Z334,Z334⟩,Z1003,(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),(R u101 Z2742 101)⟩,⟨⟨Z522,Z4000,Z522,Z522⟩,(R u71 Z1169 71),(R Z2168 u122 122),(R (R u57 Z2929 57) u58 58)⟩,⟨Z703,Z1375,Z2362,(R (R Z3262 u123 123) u128 128)⟩,⟨(R u65 Z840 65),Z1566,(R u121 Z2525 121),Z3579⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3651,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u26 Z884 26),Z1594,(R Z2591 u122 122)⟩,⟨⟨(R u1 Z395 1),Z3876,(R u1 Z395 1),(R u1 Z395 1)⟩,Z1051,(R u101 Z1939 101),Z2798⟩,⟨⟨(R Z571 u28 28),Z4049,(R Z571 u28 28),(R Z571 u28 28)⟩,(R u56 Z1202 56),Z2250,(R (R u124 (R Z3104 u122 122) 124) u128 128)⟩,⟨(R u71 Z751 71),(R Z1441 u90 90),Z2392,Z3373⟩⟩,⟨⟨⟨Z158,Z3719,Z158,Z158⟩,Z935,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2630⟩,⟨⟨(R u26 Z452 26),Z3951,(R u26 Z452 26),(R u26 Z452 26)⟩,Z1107,(R u57 Z2070 57),Z2824⟩,⟨⟨Z598,(R (R Z4109 u36 36) u100 100),Z598,Z598⟩,(R u57 (R u26 Z1242 26) 57),(R u101 Z2310 101),(R u121 Z3144 121)⟩,⟨Z785,Z1496,Z2439,Z3439⟩⟩,⟨⟨⟨Z288,Z3778,Z288,Z288⟩,(R Z969 u67 67),(R (R Z1735 u33 33) u36 36),(R (R Z2696 u100 100) u120 120)⟩,⟨⟨(R Z490 u90 90),Z3978,(R Z490 u90 90),(R Z490 u90 90)⟩,(R u7 Z1137 7),(R Z2140 u58 58),(R (R u56 Z2884 56) u64 64)⟩,⟨⟨(R Z678 u30 30),Z4151,(R Z678 u30 30),(R Z678 u30 30)⟩,(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),Z2343,(R (R Z3210 u122 122) u128 128)⟩,⟨Z805,(R Z1551 u90 90),(R Z2485 u128 128),Z3519⟩⟩,⟨⟨⟨(R u7 Z341 7),Z3828,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1009,(R u101 Z1892 101),(R u56 Z2755 56)⟩,⟨⟨Z529,Z4008,Z529,Z529⟩,(R u71 Z1175 71),Z2193,(R u121 Z2942 121)⟩,⟨(R u7 Z713 7),Z1388,Z2368,Z3319⟩,⟨(R u65 Z851 65),Z1572,Z2541,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3615,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u26 Z866 26),Z1581,(R Z2565 u58 58)⟩,⟨⟨(R u71 Z362 71),Z3833,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1017,(R u37 Z1907 37),(R u56 Z2766 56)⟩,⟨⟨(R Z541 u67 67),Z4015,(R Z541 u67 67),(R Z541 u67 67)⟩,Z1187,Z2203,(R u57 Z3011 57)⟩,⟨(R u7 Z723 7),(R Z1393 u123 123),Z2373,Z3325⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3670,(R u65 Z63 65),(R u65 Z63 65)⟩,Z902,Z1601,Z2606⟩,⟨⟨(R u65 Z422 65),Z3881,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1067,(R u56 Z2025 56),(R Z2803 u120 120)⟩,⟨⟨Z578,Z4070,Z578,Z578⟩,Z1219,(R u124 Z2261 124),(R u57 Z3112 57)⟩,⟨Z768,(R Z1472 u30 30),Z2409,Z3386⟩⟩,⟨⟨⟨Z181,Z3752,Z181,Z181⟩,Z947,Z1649,(R Z2645 u123 123)⟩,⟨⟨(R u26 Z457 26),Z3958,(R u26 Z457 26),(R u26 Z457 26)⟩,Z1117,(R u121 Z2096 121),Z2850⟩,⟨⟨(R Z625 u5 5),Z4134,(R Z625 u5 5),(R Z625 u5 5)⟩,(R u57 Z1251 57),(R u101 Z2320 101),(R (R Z3179 u58 58) u64 64)⟩,⟨Z794,Z1529,(R Z2456 u64 64),Z3452⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3786,(R u7 Z304 7),(R u7 Z304 7)⟩,Z982,(R (R Z1759 u97 97) u100 100),(R u37 Z2716 37)⟩,⟨⟨Z499,Z3990,Z499,Z499⟩,(R u7 Z1148 7),Z2148,(R u57 Z2922 57)⟩,⟨⟨Z687,Z4161,Z687,Z687⟩,Z1359,Z2349,(R Z3233 u64 64)⟩,⟨Z810,Z1556,(R u57 Z2493 57),Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3619,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u26 Z875 26),Z1585,Z2573⟩,⟨⟨(R u71 Z367 71),Z3854,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1021,(R u101 Z1932 101),Z2771⟩,⟨⟨Z547,(R (R Z4038 u36 36) u100 100),Z547,Z547⟩,(R u56 Z1195 56),(R Z2220 u123 123),(R u57 Z3015 57)⟩,⟨(R u71 Z739 71),Z1428,Z2377,Z3337⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3708,(R u65 Z68 65),(R u65 Z68 65)⟩,Z917,Z1605,Z2616⟩,⟨⟨(R u65 Z431 65),Z3885,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1077,(R (R Z2033 u36 36) u39 39),(R u56 Z2808 56)⟩,⟨⟨Z586,Z4074,Z586,Z586⟩,(R Z1230 u120 120),Z2276,(R u57 Z3123 57)⟩,⟨Z773,Z1484,Z2418,Z3425⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u100 100),Z3759,(R (R Z191 u67 67) u100 100),(R (R Z191 u67 67) u100 100)⟩,Z954,(R Z1656 u128 128),Z2651⟩,⟨⟨Z467,Z3963,Z467,Z467⟩,Z1125,(R u121 Z2109 121),(R (R Z2857 u103 103) u120 120)⟩,⟨⟨Z635,Z4140,Z635,Z635⟩,(R u121 Z1277 121),Z2332,(R (R Z3183 u30 30) u58 58)⟩,⟨Z798,Z1536,(R Z2461 u64 64),Z3501⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3792,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z995 u28 28),(R (R (R (R Z1787 u3 3) u33 33) u36 36) u39 39),(R u101 Z2732 101)⟩,⟨⟨Z512,Z3994,Z512,Z512⟩,(R u71 Z1163 71),(R Z2164 u122 122),(R u57 Z2926 57)⟩,⟨Z700,Z1367,Z2358,(R (R Z3258 u123 123) u128 128)⟩,⟨(R u1 Z821 1),Z1560,(R u121 Z2516 121),Z3575⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3641,(R u1 Z37 1),(R u1 Z37 1)⟩,Z880,Z1590,Z2586⟩,⟨⟨Z386,Z3873,Z386,Z386⟩,(R Z1044 u5 5),(R u101 Z1936 101),Z2788⟩,⟨⟨(R Z567 u28 28),Z4044,(R Z567 u28 28),(R Z567 u28 28)⟩,Z1199,Z2227,(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128)⟩,⟨(R u71 Z746 71),(R u124 Z1438 124),Z2385,Z3352⟩⟩,⟨⟨⟨Z87,Z3715,Z87,Z87⟩,Z924,(R (R (R Z1628 u28 28) u30 30) u64 64),Z2624⟩,⟨⟨Z444,Z3943,Z444,Z444⟩,Z1103,(R (R (R Z2062 u100 100) u103 103) u120 120),(R u56 Z2815 56)⟩,⟨⟨Z595,(R (R Z4106 u36 36) u100 100),Z595,Z595⟩,(R Z1234 u120 120),Z2299,(R u121 Z3138 121)⟩,⟨Z777,Z1490,(R Z2434 u103 103),Z3434⟩⟩,⟨⟨⟨Z284,Z3764,Z284,Z284⟩,(R Z964 u67 67),Z1729,Z2677⟩,⟨⟨Z479,Z3973,Z479,Z479⟩,Z1129,Z2132,(R (R u56 Z2880 56) u64 64)⟩,⟨⟨Z652,Z4146,Z652,Z652⟩,(R u26 Z1296 26),Z2340,(R (R Z3206 u122 122) u128 128)⟩,⟨Z802,Z1546,(R Z2482 u128 128),Z3510⟩⟩,⟨⟨⟨(R u7 Z335 7),Z3823,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1004,(R u37 Z1875 37),Z2748⟩,⟨⟨Z523,Z4001,Z523,Z523⟩,(R u71 Z1171 71),(R Z2169 u122 122),(R u121 Z2939 121)⟩,⟨Z704,Z1378,Z2365,(R Z3263 u123 123)⟩,⟨(R u65 Z843 65),Z1568,(R u121 Z2529 121),Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3661,(R u1 Z43 1),(R u1 Z43 1)⟩,Z887,Z1595,(R Z2592 u122 122)⟩,⟨⟨(R u1 Z396 1),Z3877,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1054,(R u101 Z1940 101),Z2799⟩,⟨⟨(R Z572 u28 28),(R (R Z4053 u36 36) u100 100),(R Z572 u28 28),(R Z572 u28 28)⟩,Z1203,(R u124 Z2252 124),Z3105⟩,⟨Z758,Z1447,Z2394,Z3375⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u36 36),Z3722,(R (R Z163 u3 3) u36 36),(R (R Z163 u3 3) u36 36)⟩,(R Z938 u3 3),Z1633,Z2633⟩,⟨⟨Z453,Z3952,Z453,Z453⟩,Z1109,(R u57 Z2074 57),(R Z2832 u39 39)⟩,⟨⟨Z599,(R (R Z4112 u36 36) u100 100),Z599,Z599⟩,(R u57 (R u26 Z1244 26) 57),(R u101 Z2311 101),(R u121 Z3149 121)⟩,⟨Z787,Z1497,Z2440,Z3443⟩⟩,⟨⟨⟨Z290,Z3780,Z290,Z290⟩,Z970,Z1755,Z2700⟩,⟨⟨Z493,Z3980,Z493,Z493⟩,(R u7 Z1139 7),(R Z2141 u58 58),(R (R u56 Z2885 56) u64 64)⟩,⟨⟨Z679,Z4153,Z679,Z679⟩,(R (R (R (R u26 Z1313 26) u30 30) u58 58) u154 154),Z2344,Z3211⟩,⟨Z806,(R Z1552 u90 90),(R Z2486 u128 128),Z3524⟩⟩,⟨⟨⟨(R u7 Z342 7),Z3829,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1011,(R u101 Z1901 101),Z2758⟩,⟨⟨Z531,Z4009,Z531,Z531⟩,Z1177,Z2195,(R u121 Z2943 121)⟩,⟨(R u7 Z714 7),(R Z1389 u123 123),Z2369,Z3321⟩,⟨(R u65 Z853 65),Z1574,Z2557,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3616,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z868,Z1582,(R Z2567 u58 58)⟩,⟨⟨(R u71 Z364 71),Z3835,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1018,(R u37 Z1910 37),(R u56 Z2767 56)⟩,⟨⟨(R Z544 u67 67),Z4016,(R Z544 u67 67),(R Z544 u67 67)⟩,(R u56 Z1189 56),Z2205,(R u57 Z3012 57)⟩,⟨(R u7 Z725 7),Z1425,Z2374,Z3327⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3689,(R u65 Z64 65),(R u65 Z64 65)⟩,Z903,Z1602,Z2607⟩,⟨⟨(R u65 Z424 65),Z3882,(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1072 u69 69),Z2026,(R Z2805 u120 120)⟩,⟨⟨Z579,Z4071,Z579,Z579⟩,Z1220,Z2262,(R u57 Z3116 57)⟩,⟨Z770,Z1474,Z2411,Z3390⟩⟩,⟨⟨⟨Z184,Z3756,Z184,Z184⟩,Z948,Z1653,(R Z2646 u123 123)⟩,⟨⟨(R u26 Z459 26),Z3959,(R u26 Z459 26),(R u26 Z459 26)⟩,Z1121,(R u121 Z2100 121),(R (R Z2853 u103 103) u120 120)⟩,⟨⟨Z626,Z4135,Z626,Z626⟩,(R u57 Z1254 57),Z2325,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨Z795,Z1530,(R Z2458 u64 64),Z3458⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3787,(R u7 Z314 7),(R u7 Z314 7)⟩,Z986,(R (R Z1760 u97 97) u100 100),(R u37 Z2719 37)⟩,⟨⟨Z500,Z3991,Z500,Z500⟩,(R u7 Z1149 7),Z2152,(R u57 Z2923 57)⟩,⟨⟨Z693,Z4167,Z693,Z693⟩,(R Z1363 u28 28),Z2351,(R Z3234 u64 64)⟩,⟨Z811,Z1557,(R u57 Z2497 57),Z3546⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3620,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z877,Z1586,Z2579⟩,⟨⟨(R u71 Z368 71),Z3861,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1022,(R u101 Z1933 101),Z2773⟩,⟨⟨Z548,Z4041,Z548,Z548⟩,Z1196,(R Z2221 u123 123),(R u124 Z3098 124)⟩,⟨(R u71 Z740 71),(R u124 Z1429 124),Z2379,Z3339⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3710,(R u65 Z69 65),(R u65 Z69 65)⟩,Z919,Z1606,Z2618⟩,⟨⟨Z436,Z3886,Z436,Z436⟩,(R Z1097 u30 30),Z2052,(R u56 Z2810 56)⟩,⟨⟨Z591,Z4077,Z591,Z591⟩,(R Z1231 u120 120),(R u37 Z2278 37),(R u121 Z3132 121)⟩,⟨Z774,Z1485,Z2420,Z3427⟩⟩,⟨⟨⟨Z247,Z3760,Z247,Z247⟩,Z956,(R Z1657 u128 128),(R u56 Z2654 56)⟩,⟨⟨Z470,(R (R Z3968 u36 36) u100 100),Z470,Z470⟩,Z1126,(R Z2112 u97 97),(R u56 Z2860 56)⟩,⟨⟨Z644,Z4141,Z644,Z644⟩,(R u121 Z1279 121),Z2333,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨Z799,Z1540,Z2462,Z3503⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3801,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z996 u28 28),(R (R (R (R Z1788 u3 3) u33 33) u36 36) u39 39),(R u101 Z2736 101)⟩,⟨⟨(R Z515 u3 3),Z3997,(R Z515 u3 3),(R Z515 u3 3)⟩,(R u71 Z1165 71),(R Z2166 u122 122),(R u57 Z2927 57)⟩,⟨Z701,Z1372,Z2359,(R (R Z3259 u123 123) u128 128)⟩,⟨(R u1 Z823 1),Z1562,(R u121 Z2519 121),Z3577⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3644,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u26 Z881 26),Z1591,(R Z2588 u122 122)⟩,⟨⟨(R u1 Z389 1),Z3874,(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1046 u5 5),(R u101 Z1937 101),Z2796⟩,⟨⟨(R Z569 u28 28),Z4045,(R Z569 u28 28),(R Z569 u28 28)⟩,(R u56 Z1200 56),Z2230,(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩,⟨(R u71 Z748 71),(R u124 Z1439 124),Z2388,Z3353⟩⟩,⟨⟨⟨Z141,Z3716,Z141,Z141⟩,Z926,(R (R (R Z1629 u28 28) u30 30) u64 64),Z2626⟩,⟨⟨(R u26 Z446 26),Z3945,(R u26 Z446 26),(R u26 Z446 26)⟩,Z1104,Z2064,Z2817⟩,⟨⟨Z596,(R (R Z4107 u36 36) u100 100),Z596,Z596⟩,Z1235,(R u101 Z2304 101),(R u121 Z3142 121)⟩,⟨Z778,Z1494,Z2435,Z3436⟩⟩,⟨⟨⟨Z285,Z3775,Z285,Z285⟩,(R Z966 u67 67),Z1732,(R u124 Z2682 124)⟩,⟨⟨Z481,Z3974,Z481,Z481⟩,(R u7 Z1132 7),Z2135,(R (R u56 Z2881 56) u64 64)⟩,⟨⟨Z659,Z4147,Z659,Z659⟩,(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),Z2341,(R (R Z3207 u122 122) u128 128)⟩,⟨Z803,(R Z1548 u90 90),Z2483,Z3512⟩⟩,⟨⟨⟨(R u7 Z339 7),Z3826,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1005,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2753⟩,⟨⟨Z525,Z4002,Z525,Z525⟩,(R u71 Z1172 71),Z2170,(R u121 Z2940 121)⟩,⟨(R u7 Z707 7),Z1379,Z2366,Z3317⟩,⟨(R u65 Z847 65),Z1569,(R u121 Z2532 121),Z3591⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3663,(R u1 Z44 1),(R u1 Z44 1)⟩,Z891,Z1597,(R Z2593 u122 122)⟩,⟨⟨(R u1 Z398 1),Z3878,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1056,(R u101 Z1941 101),(R Z2800 u120 120)⟩,⟨⟨Z575,Z4060,Z575,Z575⟩,Z1209,Z2253,(R u57 Z3106 57)⟩,⟨Z761,(R Z1468 u30 30),Z2401,Z3382⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u36 36),Z3724,(R (R Z164 u3 3) u36 36),(R (R Z164 u3 3) u36 36)⟩,(R Z940 u3 3),Z1634,(R Z2641 u123 123)⟩,⟨⟨(R u26 Z454 26),Z3953,(R u26 Z454 26),(R u26 Z454 26)⟩,Z1110,(R u57 Z2076 57),Z2843⟩,⟨⟨Z605,(R (R Z4113 u36 36) u100 100),Z605,Z605⟩,(R u57 (R u26 Z1245 26) 57),(R u101 Z2313 101),(R u121 Z3150 121)⟩,⟨Z788,Z1498,Z2442,Z3445⟩⟩,⟨⟨⟨Z291,Z3782,Z291,Z291⟩,Z971,Z1756,(R u37 Z2703 37)⟩,⟨⟨Z494,Z3982,Z494,Z494⟩,(R u7 Z1143 7),(R Z2142 u58 58),(R u57 Z2919 57)⟩,⟨⟨Z680,Z4156,Z680,Z680⟩,(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),Z2345,Z3226⟩,⟨Z807,Z1553,(R Z2487 u128 128),Z3530⟩⟩,⟨⟨⟨(R u7 Z343 7),Z3830,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1012,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2762⟩,⟨⟨Z535,Z4010,Z535,Z535⟩,Z1182,Z2197,(R u121 Z2944 121)⟩,⟨(R u7 Z719 7),(R Z1390 u123 123),Z2370,Z3322⟩,⟨(R u65 Z856 65),Z1577,Z2560,Z3612⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3617,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u26 Z869 26),Z1583,Z2568⟩,⟨⟨(R u71 Z365 71),Z3837,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1019,(R u37 Z1911 37),(R u56 Z2768 56)⟩,⟨⟨(R Z545 u67 67),Z4034,(R Z545 u67 67),(R Z545 u67 67)⟩,(R u56 Z1191 56),(R Z2217 u123 123),(R u57 Z3013 57)⟩,⟨(R u71 Z733 71),Z1426,Z2375,Z3328⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3696,(R u65 Z65 65),(R u65 Z65 65)⟩,Z906,Z1603,Z2613⟩,⟨⟨(R u65 Z427 65),Z3883,(R u65 Z427 65),(R u65 Z427 65)⟩,(R Z1075 u69 69),(R u56 Z2027 56),Z2806⟩,⟨⟨Z581,Z4072,Z581,Z581⟩,Z1222,(R u124 Z2265 124),(R u57 Z3117 57)⟩,⟨Z771,Z1477,Z2414,Z3412⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u100 100),Z3757,(R (R Z189 u67 67) u100 100),(R (R Z189 u67 67) u100 100)⟩,Z950,(R Z1654 u128 128),Z2647⟩,⟨⟨(R u26 Z460 26),Z3960,(R u26 Z460 26),(R u26 Z460 26)⟩,Z1123,(R u121 Z2102 121),(R (R Z2855 u103 103) u120 120)⟩,⟨⟨Z628,Z4138,Z628,Z628⟩,(R u121 Z1274 121),Z2329,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨Z796,Z1534,(R Z2459 u64 64),Z3469⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3789,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,(R Z992 u28 28),(R (R Z1761 u97 97) u100 100),Z2722⟩,⟨⟨Z503,Z3992,Z503,Z503⟩,Z1151,Z2154,(R u57 Z2924 57)⟩,⟨Z694,(R Z1364 u28 28),Z2354,(R Z3235 u64 64)⟩,⟨(R u1 Z814 1),Z1558,(R u57 Z2499 57),Z3572⟩⟩⟩,⟨⟨⟨⟨Z35,Z3632,Z35,Z35⟩,(R u26 Z878 26),Z1588,Z2580⟩,⟨⟨(R u71 Z369 71),Z3866,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1023,(R u101 Z1934 101),Z2784⟩,⟨⟨Z550,Z4042,Z550,Z550⟩,(R u56 Z1197 56),Z2223,(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128)⟩,⟨(R u71 Z742 71),(R u124 Z1430 124),Z2382,Z3341⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3712,(R u65 Z70 65),(R u65 Z70 65)⟩,Z921,Z1614,Z2619⟩,⟨⟨Z440,Z3939,Z440,Z440⟩,(R Z1098 u30 30),(R (R (R Z2058 u100 100) u103 103) u120 120),(R u56 Z2811 56)⟩,⟨⟨Z593,Z4078,Z593,Z593⟩,(R Z1232 u120 120),(R u37 Z2285 37),(R u121 Z3136 121)⟩,⟨Z775,Z1487,(R Z2430 u103 103),Z3432⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3762,(R Z269 u5 5),(R Z269 u5 5)⟩,Z958,(R Z1658 u128 128),(R u56 Z2660 56)⟩,⟨⟨Z473,Z3971,Z473,Z473⟩,Z1127,Z2117,(R u56 Z2863 56)⟩,⟨⟨(R Z647 u69 69),Z4142,(R Z647 u69 69),(R Z647 u69 69)⟩,(R u121 Z1280 121),Z2335,Z3204⟩,⟨Z800,Z1541,Z2465,Z3508⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3803,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,Z999,(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103),(R u101 Z2738 101)⟩,⟨⟨(R Z519 u3 3),Z3998,(R Z519 u3 3),(R Z519 u3 3)⟩,(R u71 Z1167 71),(R Z2167 u122 122),(R u57 Z2928 57)⟩,⟨Z702,Z1373,Z2361,(R (R Z3260 u123 123) u128 128)⟩,⟨(R u1 Z830 1),Z1563,(R u121 Z2523 121),Z3578⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3645,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u26 Z882 26),Z1592,(R Z2589 u122 122)⟩,⟨⟨(R u1 Z392 1),Z3875,(R u1 Z392 1),(R u1 Z392 1)⟩,(R Z1049 u5 5),(R u101 Z1938 101),Z2797⟩,⟨⟨(R Z570 u28 28),Z4048,(R Z570 u28 28),(R Z570 u28 28)⟩,(R u56 Z1201 56),Z2236,(R (R u124 (R Z3103 u123 123) 124) u128 128)⟩,⟨(R u71 Z749 71),(R u124 Z1440 124),Z2389,Z3372⟩⟩,⟨⟨⟨Z155,Z3718,Z155,Z155⟩,Z928,(R (R Z1631 u28 28) u64 64),Z2627⟩,⟨⟨(R u26 Z450 26),(R (R Z3948 u36 36) u100 100),(R u26 Z450 26),(R u26 Z450 26)⟩,Z1105,(R u57 Z2067 57),Z2821⟩,⟨⟨Z597,(R (R Z4108 u36 36) u100 100),Z597,Z597⟩,(R u57 (R u26 Z1239 26) 57),(R u101 Z2307 101),(R u121 Z3143 121)⟩,⟨Z780,Z1495,Z2437,Z3437⟩⟩,⟨⟨⟨Z287,Z3776,Z287,Z287⟩,(R Z968 u67 67),(R (R Z1734 u33 33) u36 36),(R u124 Z2688 124)⟩,⟨⟨Z484,Z3975,Z484,Z484⟩,(R u7 Z1135 7),(R Z2138 u58 58),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨(R Z675 u30 30),Z4148,(R Z675 u30 30),(R Z675 u30 30)⟩,(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),Z2342,(R Z3209 u122 122)⟩,⟨Z804,(R Z1549 u90 90),(R Z2484 u128 128),Z3515⟩⟩,⟨⟨⟨(R u7 Z340 7),Z3827,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1006,(R u101 Z1891 101),(R u56 Z2754 56)⟩,⟨⟨Z526,(R (R Z4005 u36 36) u100 100),Z526,Z526⟩,(R u71 Z1174 71),Z2191,(R u121 Z2941 121)⟩,⟨(R u7 Z710 7),Z1384,Z2367,Z3318⟩,⟨(R u65 Z849 65),Z1571,(R Z2537 u97 97),Z3593⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3665,(R u1 Z45 1),(R u1 Z45 1)⟩,Z894,Z1598,Z2594⟩,⟨⟨(R u65 Z415 65),Z3879,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1058,Z1957,(R Z2801 u120 120)⟩,⟨⟨Z576,Z4063,Z576,Z576⟩,Z1210,(R u124 Z2255 124),(R u57 Z3110 57)⟩,⟨Z762,(R Z1469 u30 30),(R Z2404 u39 39),Z3384⟩⟩,⟨⟨⟨Z178,Z3739,Z178,Z178⟩,Z944,Z1637,(R Z2642 u123 123)⟩,⟨⟨Z455,Z3954,Z455,Z455⟩,Z1112,(R u57 Z2080 57),Z2845⟩,⟨⟨Z609,Z4132,Z609,Z609⟩,(R u57 Z1248 57),(R u101 Z2316 101),Z3158⟩,⟨Z790,Z1499,Z2444,Z3446⟩⟩,⟨⟨⟨Z293,Z3783,Z293,Z293⟩,Z973,Z1757,(R u37 Z2710 37)⟩,⟨⟨Z496,Z3984,Z496,Z496⟩,(R u7 Z1145 7),(R Z2143 u58 58),(R u57 Z2920 57)⟩,⟨⟨Z682,Z4157,Z682,Z682⟩,Z1341,Z2346,Z3230⟩,⟨Z808,Z1554,Z2488,Z3534⟩⟩,⟨⟨⟨(R u7 Z344 7),Z3831,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1014,Z1905,(R u56 Z2764 56)⟩,⟨⟨Z538,Z4011,Z538,Z538⟩,Z1184,Z2198,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨(R u7 Z720 7),(R Z1391 u123 123),Z2371,Z3323⟩,⟨Z859,Z1579,(R Z2562 u58 58),Z3613⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478545 ok2478545)
