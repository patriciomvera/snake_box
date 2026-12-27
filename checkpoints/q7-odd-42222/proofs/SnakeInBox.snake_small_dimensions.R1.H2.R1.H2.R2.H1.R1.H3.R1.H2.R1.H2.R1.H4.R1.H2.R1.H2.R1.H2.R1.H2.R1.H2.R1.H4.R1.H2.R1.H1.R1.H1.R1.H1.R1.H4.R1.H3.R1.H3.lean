import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s2294978 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 12483354682) (lf 57349) (lf 57349)) (lf 3557072901) (lf 468414498119122952) (lf 62129454243913)) (node (node (lf 927837191354318982) (lf 13892911144) (lf 927837191354318982) (lf 927837191354318982)) (lf 4228243495) (lf 132506252353737) (lf 1974385)) (node (node (lf 118208171548823) (lf 14228676692) (lf 118208171548823) (lf 118208171548823)) (lf 12349513876) (lf 136904298930329) (lf 8255299679)) (node (lf 14966595743) (lf 532543) (lf 6376054815) (lf 3178801))) (node (node (node (lf 1105927) (lf 15435874311) (lf 1105927) (lf 1105927)) (lf 1384489) (lf 1695949) (lf 7449976939)) (node (node (lf 14026940553) (lf 116559775957036) (lf 14026940553) (lf 14026940553)) (lf 62125695688745) (lf 1744981) (lf 132506990543024)) (node (node (lf 119307817394313) (lf 123158724870216) (lf 119307817394313) (lf 119307817394313)) (lf 106115288604825) (lf 14832853147) (lf 3293443)) (node (lf 53328528777241) (lf 35738289045536) (lf 123709890961569) (lf 3227975))) (node (node (node (lf 40134926082057) (lf 10201194520) (lf 40134926082057) (lf 40134926082057)) (lf 32438747504683) (lf 3984911095072614285324) (lf 7584194637)) (node (node (lf 46731190509587) (lf 126455917625396) (lf 46731190509587) (lf 46731190509587)) (lf 106114751783085) (lf 1761367) (lf 16712130775)) (node (node (lf 119857371906203) (lf 126458065109076) (lf 119857371906203) (lf 119857371906203)) (lf 1126002723126591642) (lf 51132995575837) (lf 3178773)) (node (lf 123705863938201) (lf 1728707) (lf 6644342821) (lf 3178845))) (node (node (node (lf 112711552966797) (lf 10469629980) (lf 112711552966797) (lf 112711552966797)) (lf 7315267629) (lf 1827023) (lf 1080994218401956012)) (node (node (lf 117108525703317) (lf 12885450816) (lf 117108525703317) (lf 117108525703317)) (lf 3959857203) (lf 136903762043093) (lf 16980599019)) (node (node (lf 990879889489084564) (lf 136355548954736) (lf 990879889489084564) (lf 990879889489084564)) (lf 8389140509) (lf 121510330736797) (lf 3293473)) (node (lf 6644097059) (lf 98530627489893313900199942) (lf 495453140528414790) (lf 3309935)))) (node (node (node (node (lf 286739) (lf 1105987) (lf 286739) (lf 286739)) (lf 2751782947) (lf 119311039013001) (lf 57731273269289)) (node (node (lf 5435957261) (lf 126455112319016) (lf 5435957261) (lf 5435957261)) (lf 16040468655) (lf 8265082710607389065360) (lf 62129856716849)) (node (node (lf 18143619768341) (lf 15033983072) (lf 18143619768341) (lf 18143619768341)) (lf 4228177943) (lf 9150562459341049888920) (lf 8188182590)) (node (lf 12819095703) (lf 4228341791) (lf 1008928926708908190) (lf 3178813))) (node (node (node (lf 581639) (lf 16644104312) (lf 581639) (lf 581639)) (lf 26940786647049) (lf 1794255) (lf 4501501009324950700074)) (node (node (lf 1543675923) (lf 131952938975276) (lf 1543675923) (lf 1543675923)) (lf 62125695672361) (lf 51132995510293) (lf 811091)) (node (node (lf 7969822190145161576596) (lf 138551887888456) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 864792845361676440) (lf 53332555817045) (lf 3211529)) (node (lf 35736342700049) (lf 106115624272048) (lf 1013431976714698912) (lf 3195211))) (node (node (node (lf 92919001391241) (lf 126454038577176) (lf 92919001391241) (lf 92919001391241)) (lf 10994520702001000833058) (lf 14832738501) (lf 8389501005)) (node (node (lf 46731190542357) (lf 105565599039546) (lf 46731190542357) (lf 46731190542357)) (lf 132504104607919) (lf 51682885648406) (lf 16712122552)) (node (node (lf 2214830107) (lf 123159664394326) (lf 2214830107) (lf 2214830107)) (lf 8389140539) (lf 105181121517887267174711324) (lf 3211543)) (node (lf 106113677861009) (lf 5704851525) (lf 59380608024644) (lf 3342685))) (node (node (node (lf 253969) (lf 126454307012636) (lf 253969) (lf 253969)) (lf 130303739125901) (lf 62128917192781) (lf 62129856929839)) (node (node (lf 116560313385109) (lf 116561118134336) (lf 116560313385109) (lf 116560313385109)) (lf 417827) (lf 123709622509721) (lf 16846119099)) (node (lf 2214846491) (lf 8388976669) (lf 8265136760400524181660) (lf 3260709)) (node (lf 2751766563) (lf 7896134315035445444742) (lf 131407143297191) (lf 3219847)))) (node (node (node (node (lf 872488965) (lf 1105999) (lf 872488965) (lf 872488965)) (lf 6912548903) (lf 972888033719779464) (lf 8121032777)) (node (node (lf 3288604689) (lf 98967589650476) (lf 3288604689) (lf 3288604689)) (lf 12819226791) (lf 6107603027) (lf 508967238012370992)) (node (node (lf 17593863946260) (lf 16107724912) (lf 17593863946260) (lf 17593863946260)) (lf 4161060886) (lf 6376104027) (lf 3162371)) (node (lf 18144022470681) (lf 516143) (lf 53332690051105) (lf 3309885))) (node (node (node (lf 1630343) (lf 92369177608216) (lf 1630343) (lf 1630343)) (lf 468400752277356552) (lf 1053962173398220994) (lf 1941613)) (node (node (lf 1812127763) (lf 105565196386356) (lf 1812127763) (lf 1812127763)) (lf 35737416572945) (lf 414377900465750036) (lf 2056439)) (node (node (lf 1269787) (lf 14362992726) (lf 1269787) (lf 1269787)) (lf 1531963) (lf 51133398294557) (lf 3195149)) (node (lf 87045020344130017658339344) (lf 106115221553312) (lf 876643) (lf 3342667))) (node (node (node (lf 756688309946753158) (lf 92369446043676) (lf 756688309946753158) (lf 756688309946753158)) (lf 102816082665643) (lf 14832738445) (lf 110016824881924623630434348)) (node (node (lf 29139004465157) (lf 12482895930) (lf 29139004465157) (lf 29139004465157)) (lf 132504104607917) (lf 9076798002144061571270) (lf 2056315)) (node (node (lf 6241361933) (lf 138552827412566) (lf 6241361933) (lf 6241361933)) (lf 3959791645) (lf 139103053766869) (lf 3195163)) (node (lf 8265006124671624773784) (lf 46734412128261) (lf 59380607778852) (lf 3277151))) (node (node (node (lf 385055) (lf 94569274638376) (lf 385055) (lf 385055)) (lf 1062946280693907596) (lf 62127843385361) (lf 7449960551)) (node (node (lf 1677910035) (lf 131954281152576) (lf 1677910035) (lf 1677910035)) (lf 12550840499) (lf 123709622493385) (lf 8389501021)) (node (lf 2080595991) (lf 11658900736126495326236) (lf 1826911) (lf 3227943)) (node (lf 29140078370853) (lf 44535120453701) (lf 135255433986214) (lf 10470088732)))) (node (node (node (node (lf 2483200005) (lf 14362001415) (lf 2483200005) (lf 2483200005)) (lf 88859811084653856798556166) (lf 876621) (lf 66528037642281)) (node (node (lf 11879456909) (lf 13087637548) (lf 11879456909) (lf 11879456909)) (lf 26941189365801) (lf 6107586579) (lf 132507124990128)) (node (node (lf 119307280507029) (lf 16913031292) (lf 119307280507029) (lf 119307280507029)) (lf 136902151184565) (lf 4501428942933745877018) (lf 3227907)) (node (lf 53328528793625) (lf 105015844126878) (lf 53332622934048) (lf 3195205))) (node (node (node (lf 40134925950981) (lf 105563317338136) (lf 40134925950981) (lf 40134925950981)) (lf 101166412513416) (lf 5436448781) (lf 8389501035)) (node (node (lf 15944596496403) (lf 12080242740) (lf 15944596496403) (lf 15944596496403)) (lf 91880723694654925561987088) (lf 990910679573217428) (lf 2056371)) (node (node (lf 10404369013426501156891) (lf 16107044943) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 855786745484361882) (lf 68725987057741) (lf 3244303)) (node (lf 123705863954589) (lf 680003) (lf 7181459491) (lf 3342673))) (node (node (node (lf 24740957888517) (lf 105563585773596) (lf 24740957888517) (lf 24740957888517)) (lf 1417261) (lf 778319) (lf 139104396091597)) (node (node (lf 83417800140907063963435012) (lf 123157785346106) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 132504104607889) (lf 9076798002144061472918) (lf 8389615675)) (node (node (lf 86322065875085) (lf 138553498501216) (lf 86322065875085) (lf 86322065875085)) (lf 4362510365) (lf 123709890928797) (lf 3178785)) (node (lf 2885984291) (lf 112163609419970) (lf 61029808365639) (lf 3309933))) (node (node (node (lf 1433745) (lf 11274838056) (lf 1433745) (lf 1433745)) (lf 3288719399) (lf 101553901350691461298487312) (lf 132507192090855)) (node (node (lf 2080563219) (lf 13423370312) (lf 2080563219) (lf 2080563219)) (lf 12349513906) (lf 119311307448473) (lf 16980590828)) (node (lf 6375858207) (lf 4362592315) (lf 53332690001951) (lf 3195179)) (node (lf 3557105701) (lf 44535120453641) (lf 8121032807) (lf 11543830572))))) (node (node (node (node (node (lf 155653) (lf 12885426183) (lf 155653) (lf 155653)) (lf 88253503491431971867082756) (lf 468418346611163144) (lf 62129454243881)) (node (node (lf 1187857) (lf 116559507521576) (lf 1187857) (lf 1187857)) (lf 7449468967) (lf 123709085524113) (lf 62129856946257)) (node (node (lf 86871620378758) (lf 14362001475) (lf 86871620378758) (lf 86871620378758)) (lf 4228276263) (lf 136903761928345) (lf 8255299647)) (node (lf 10671579287) (lf 4362592303) (lf 105784551419033653416149022) (lf 3211569))) (node (node (node (lf 73735) (lf 15436144742) (lf 73735) (lf 73735)) (lf 26940786663461) (lf 1679555) (lf 7449960547)) (node (node (lf 14027071633) (lf 117659287601196) (lf 14027071633) (lf 14027071633)) (lf 62126769446959) (lf 51132995625029) (lf 1007715)) (node (node (lf 119309428072601) (lf 126457259802696) (lf 119309428072601) (lf 119309428072601)) (lf 136902151184553) (lf 14967070875) (lf 3326211)) (node (lf 35736342732817) (lf 106115691389105) (lf 1013431976714764496) (lf 3260743))) (node (node (node (lf 79790579942186610048679940) (lf 13892780056) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 32438613270563) (lf 14027432133) (lf 7584194605)) (node (node (lf 46732801122323) (lf 131953475846196) (lf 46732801122323) (lf 46732801122323)) (lf 132503030849709) (lf 47834326425623) (lf 16577781975)) (node (node (lf 119859250970779) (lf 131955623329876) (lf 119859250970779) (lf 119859250970779)) (lf 4362559541) (lf 68725718556701) (lf 3195157)) (node (lf 106113677893777) (lf 1613893) (lf 7315726373) (lf 3195229))) (node (node (node (lf 112160656195725) (lf 116558702215196) (lf 112160656195725) (lf 112160656195725)) (lf 7315234853) (lf 1958095) (lf 1957999)) (node (node (lf 117110136316053) (lf 13087801408) (lf 117110136316053) (lf 117110136316053)) (lf 3557187619) (lf 119311441764505) (lf 16980599003)) (node (node (lf 990879889489084556) (lf 138554572243056) (lf 990879889489084556) (lf 990879889489084556)) (lf 3557138461) (lf 139103053717661) (lf 3326241)) (node (lf 3615787041520735256611) (lf 98531217785703672605851654) (lf 495453140528414758) (lf 3342703)))) (node (node (node (node (lf 548883) (lf 1597575) (lf 548883) (lf 548883)) (lf 56627600613411) (lf 972891882211819716) (lf 8121098345)) (node (node (lf 2214731785) (lf 131952670539816) (lf 2214731785) (lf 2214731785)) (lf 11745452199) (lf 8855446076609906966672) (lf 62129722499121)) (node (node (lf 13745439023113) (lf 15435874371) (lf 13745439023113) (lf 13745439023113)) (lf 4161159206) (lf 9150593986187843141784) (lf 8188051518)) (node (lf 14966579351) (lf 516155) (lf 1004422578034032798) (lf 3195197))) (node (node (node (lf 1122439) (lf 16912449543) (lf 1122439) (lf 1122439)) (lf 468400752277372964) (lf 1794243) (lf 16040960235)) (node (node (lf 1812111379) (lf 136350985551916) (lf 1812111379) (lf 1812111379)) (lf 35737416605713) (lf 50583239802948) (lf 811059)) (node (node (lf 7969822186296669536392) (lf 14227767375) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1116998273120764072) (lf 68725987057755) (lf 3227913)) (node (lf 53328528744465) (lf 106115624272032) (lf 1013431976446263456) (lf 3244363))) (node (node (node (lf 110511187435657) (lf 131951596797976) (lf 110511187435657) (lf 110511187435657)) (lf 10994736874783114616866) (lf 15906480325) (lf 8389500973)) (node (node (lf 29138736029701) (lf 12482797626) (lf 29138736029701) (lf 29138736029701)) (lf 106114751766697) (lf 47834259308566) (lf 136905708208312)) (node (node (lf 2214830101) (lf 126458199326806) (lf 2214830101) (lf 2214830101)) (lf 3959857197) (lf 123709890978005) (lf 3227927)) (node (lf 123708011454617) (lf 46734143692805) (lf 59380608024612) (lf 3162463))) (node (node (node (lf 385041) (lf 131951865233436) (lf 385041) (lf 385041)) (lf 130304007577741) (lf 53331750395921) (lf 7584211047)) (node (node (lf 116560313417877) (lf 117660629778496) (lf 116560313417877) (lf 116560313417877)) (lf 417811) (lf 136903762043081) (lf 2072701)) (node (lf 2214846487) (lf 11658630516849915559964) (lf 9298167940976811344028) (lf 3309861)) (node (lf 29140078338083) (lf 8486430125394151096454) (lf 135255904018630) (lf 10200743943)))) (node (node (node (node (lf 1409359877) (lf 1695879) (lf 1409359877) (lf 1409359877)) (lf 3154436131) (lf 972891882211819656) (lf 8121032745)) (node (node (lf 5436088337) (lf 102266124582956) (lf 5436088337) (lf 5436088337)) (lf 16040452263) (lf 5704933395) (lf 508966138500743216)) (node (node (lf 13745371906056) (lf 16643981379) (lf 13745371906056) (lf 13745371906056)) (lf 34088216215574) (lf 6241869907) (lf 3187075)) (node (lf 35736342749213) (lf 516127) (lf 53332689952801) (lf 3326269))) (node (node (node (lf 1122313) (lf 94568200896536) (lf 1122313) (lf 1122313)) (lf 828759099802173576) (lf 5436448837) (lf 7584194667)) (node (node (lf 5570224147) (lf 12080144436) (lf 5570224147) (lf 5570224147)) (lf 62126769446953) (lf 50583239688212) (lf 2023635)) (node (node (lf 50031738724379) (lf 15033172047) (lf 50031738724379) (lf 50031738724379)) (lf 8254873627) (lf 53332555767885) (lf 3326221)) (node (lf 87046200935750735069642768) (lf 1597507) (lf 811043) (lf 3178833))) (node (node (node (lf 900803498022609030) (lf 94568469331996) (lf 900803498022609030) (lf 900803498022609030)) (lf 129205167038635) (lf 15906480269) (lf 139104396091627)) (node (node (lf 46731190509573) (lf 13893058618) (lf 46731190509573) (lf 46731190509573)) (lf 132503030833297) (lf 8191327264458147414166) (lf 1024123)) (node (node (lf 3394345040695296950284) (lf 126458870415456) (lf 3394345040695296950284) (lf 3394345040695296950284)) (lf 8389091373) (lf 121510733455517) (lf 3244315)) (node (lf 8265006124671624773776) (lf 5704818693) (lf 1892455) (lf 3318163))) (node (node (node (lf 9961593105864873607174) (lf 98967321215016) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1062946280693907596) (lf 62128917192721) (lf 7449960495)) (node (node (lf 47830433718291) (lf 136352327729216) (lf 47830433718291) (lf 47830433718291)) (lf 1482805) (lf 136904298930389) (lf 68727664902236)) (node (lf 6375596059) (lf 11658900732827557789724) (lf 53332690034775) (lf 3309863)) (node (lf 24741763391493) (lf 57729259987013) (lf 1108016365720617126) (lf 11274616839)))) (node (node (node (node (lf 4630683653) (lf 14362402902) (lf 4630683653) (lf 4630683653)) (lf 127005338443943) (lf 876611) (lf 62129453998121)) (node (node (lf 14026940557) (lf 109962706092076) (lf 14026940557) (lf 14026940557)) (lf 35737416622125) (lf 102157552558725185994768402) (lf 1085498367919390896)) (node (node (lf 119309428007063) (lf 13422420040) (lf 119309428007063) (lf 119309428007063)) (lf 101716973658265) (lf 14967087323) (lf 3252619)) (node (lf 53330676293663) (lf 1581121) (lf 53332622835744) (lf 3227973))) (node (node (node (lf 22541666230281) (lf 10201096216) (lf 22541666230281) (lf 22541666230281)) (lf 828759099802173576) (lf 6241755205) (lf 7315742765)) (node (node (lf 29138736029715) (lf 116560312827956) (lf 29138736029715) (lf 29138736029715)) (lf 91882494582086001678942224) (lf 972894631594852500) (lf 1728691)) (node (node (lf 10404369013426501148690) (lf 16912449615) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 1126004372998078634) (lf 53332555702301) (lf 3260687)) (node (lf 106113677910169) (lf 811075) (lf 7047241765) (lf 3227987))) (node (node (node (lf 9887797112474236461060) (lf 10469531676) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 3288703019) (lf 909391) (lf 139104396091565)) (node (node (lf 83418980732527781374738436) (lf 126456320278586) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 8855234388183685070992) (lf 9076798001593970114710) (lf 1007723)) (node (node (lf 121506572230805) (lf 131956831289446) (lf 121506572230805) (lf 121506572230805)) (lf 8389140533) (lf 123709890863261) (lf 3211553)) (node (lf 3422855203) (lf 116561924366530) (lf 61029808365607) (lf 3211631))) (node (node (node (lf 1302663) (lf 13087604776) (lf 1302663) (lf 1302663)) (lf 4228259887) (lf 123709085556937) (lf 132507192058031)) (node (node (lf 5838659603) (lf 1597519) (lf 5838659603) (lf 5838659603)) (lf 101167217918100) (lf 136903762026649) (lf 16980590812)) (node (lf 3468267126628559306774) (lf 4362592315) (lf 6510338079) (lf 3260715)) (node (lf 2751766533) (lf 44535120437257) (lf 7047274569) (lf 12080021511))))) (node (node (node (node (node (lf 155655) (lf 12886007872) (lf 155655) (lf 155655)) (lf 1368103) (lf 468418346611146760) (lf 66527500755017)) (node (node (lf 1140957193) (lf 117659019165736) (lf 1140957193) (lf 1140957193)) (lf 7449600047) (lf 132505178546321) (lf 62129856946225)) (node (node (lf 117658348609670) (lf 14362894422) (lf 117658348609670) (lf 117658348609670)) (lf 4228276247) (lf 9150593986187843240136) (lf 7449862207)) (node (lf 12819095707) (lf 4362592287) (lf 123710025195735) (lf 3309873))) (node (node (node (lf 188423) (lf 16107044871) (lf 188423) (lf 188423)) (lf 22542605918217) (lf 1794253) (lf 8255299691)) (node (node (lf 14027202705) (lf 123156845821996) (lf 14027202705) (lf 14027202705)) (lf 35737416605737) (lf 51132995624981) (lf 1007699)) (node (node (lf 6789122479188201341064) (lf 131954818023496) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 136902151184537) (lf 9224371956933029675162) (lf 3350935)) (node (lf 53328528777233) (lf 106115691389089) (lf 8302034753247350751392) (lf 3342663))) (node (node (node (lf 79791760533807327459983364) (lf 116558433779736) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 58827831877675) (lf 14832771277) (lf 68727060930637)) (node (node (lf 15944596496389) (lf 136351522422836) (lf 15944596496389) (lf 15944596496389)) (lf 106114751783081) (lf 52232641372183) (lf 2039929)) (node (node (lf 1286173) (lf 136353669906516) (lf 1286173) (lf 1286173)) (lf 4362559533) (lf 105180088500219139439820828) (lf 3227925)) (node (lf 123705863938193) (lf 46734412161093) (lf 7046996005) (lf 3244381))) (node (node (node (lf 112161729937549) (lf 117658213859356) (lf 112161729937549) (lf 112161729937549)) (lf 3984712917445207425036) (lf 1712209) (lf 62129856929895)) (node (node (lf 117110136348821) (lf 109964048269376) (lf 117110136348821) (lf 117110136348821)) (lf 3557187603) (lf 123709622509769) (lf 16980598971)) (node (node (lf 990878240020267148) (lf 138555109113976) (lf 990878240020267148) (lf 990878240020267148)) (lf 8389042221) (lf 139103053652125) (lf 3178789)) (node (lf 24741763391523) (lf 98531217821735768159698950) (lf 468430992672604198) (lf 3252619)))) (node (node (node (node (lf 9518817198302440767492) (lf 13422362631) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3154452519) (lf 7969930299079227113608) (lf 7584161865)) (node (node (lf 3288473609) (lf 136350717116456) (lf 3288473609) (lf 3288473609)) (lf 12819226795) (lf 1728595) (lf 508967238281003088)) (node (node (lf 18143619768329) (lf 15436636262) (lf 18143619768329) (lf 18143619768329)) (lf 4161159190) (lf 9150593986187708924056) (lf 7382745150)) (node (lf 14966841503) (lf 4228341807) (lf 1843297) (lf 3244349))) (node (node (node (lf 1237127) (lf 16912539772) (lf 1237127) (lf 1237127)) (lf 468396903785332744) (lf 1925315) (lf 15906726059)) (node (node (lf 3422724115) (lf 138550008840236) (lf 3422724115) (lf 3422724115)) (lf 62126769446957) (lf 50583239802900) (lf 679987)) (node (node (lf 7969822190145161576584) (lf 14228774996) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1116994424494424216) (lf 53332555816989) (lf 3326217)) (node (lf 53330676293657) (lf 106115624206496) (lf 1013430876934635680) (lf 3260747))) (node (node (node (lf 110512261177481) (lf 136349643374616) (lf 110512261177481) (lf 110512261177481)) (lf 10994736881380318609451) (lf 13758931085) (lf 7315497005)) (node (node (lf 46730922074117) (lf 13087752250) (lf 46730922074117) (lf 46730922074117)) (lf 132503030833321) (lf 51682885550102) (lf 136905708208312)) (node (node (lf 6241394717) (lf 131955757547606) (lf 6241394717) (lf 6241394717)) (lf 3959857181) (lf 139103322218715) (lf 3277079)) (node (lf 123708011454609) (lf 4899512325) (lf 57181181870116) (lf 3211615))) (node (node (node (lf 647185) (lf 136349911810076) (lf 647185) (lf 647185)) (lf 96768634470540) (lf 62128917192777) (lf 62129856897071)) (node (node (lf 1237015) (lf 123158187999296) (lf 1237015) (lf 1237015)) (lf 3959840803) (lf 119311441666201) (lf 8389615725)) (node (lf 4228128799) (lf 11658900736126495391788) (lf 9298154428528259072156) (lf 3326245)) (node (lf 3020202019) (lf 8486466157489704943750) (lf 135255904018598) (lf 10201653272)))) (node (node (node (node (lf 2483101701) (lf 14227767303) (lf 2483101701) (lf 2483101701)) (lf 6912532515) (lf 972891882211803272) (lf 7047028777)) (node (node (lf 5436219409) (lf 105564659515436) (lf 5436219409) (lf 5436219409)) (lf 16040583343) (lf 6107619411) (lf 132507192107185)) (node (node (lf 17593863946248) (lf 16644595832) (lf 17593863946248) (lf 17593863946248)) (lf 106115288703145) (lf 6376087635) (lf 3195139)) (node (lf 53328528793629) (lf 106115691405487) (lf 53332555735073) (lf 3350935))) (node (node (node (lf 22541666164741) (lf 98966247473176) (lf 22541666164741) (lf 22541666164741)) (lf 101166882300070) (lf 6241787981) (lf 68727060930667)) (node (node (lf 3025491222364862709779) (lf 13087703092) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 62125695639569) (lf 121510599237781) (lf 2023603)) (node (node (lf 10404224882845128286226) (lf 15435874383) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 4501284809600976371738) (lf 68725987057749) (lf 3162383)) (node (lf 87046201075363972919820304) (lf 565315) (lf 7181492323) (lf 3211601))) (node (node (node (lf 1155085) (lf 98966515908636) (lf 1155085) (lf 1155085)) (lf 128654538801323) (lf 663631) (lf 132507057873069)) (node (node (lf 46732801187861) (lf 116560715481146) (lf 46732801187861) (lf 46732801187861)) (lf 106114751733905) (lf 9076798002144061571222) (lf 8389615723)) (node (node (lf 88521223397517) (lf 131956428636256) (lf 88521223397517) (lf 88521223397517)) (lf 8389091357) (lf 139103053766813) (lf 3277083)) (node (lf 8265006124671490523280) (lf 97926090784102505085681668) (lf 61029942616135) (lf 3342687))) (node (node (node (lf 1187975) (lf 102265856147496) (lf 1187975) (lf 1187975)) (lf 129754184654988) (lf 101553310987325458780586000) (lf 7449927727)) (node (node (lf 2080579607) (lf 138551351017536) (lf 2080579607) (lf 2080579607)) (lf 3557072917) (lf 123709622493337) (lf 139105067180253)) (node (lf 4228112407) (lf 11658900736126092673052) (lf 6510338139) (lf 3326247)) (node (lf 3020234789) (lf 40136939708425) (lf 1108016365720617126) (lf 11275395112)))) (node (node (node (node (lf 4630814725) (lf 15033171975) (lf 4630814725) (lf 4630814725)) (lf 95668787273862) (lf 876635) (lf 66527500509225)) (node (node (lf 10805715081) (lf 11543371820) (lf 10805715081) (lf 10805715081)) (lf 62125695688749) (lf 14430150867) (lf 1085498367919390896)) (node (node (lf 88520954912905) (lf 116561655005256) (lf 88520954912905) (lf 88520954912905)) (lf 136901614280873) (lf 14832853203) (lf 3260675)) (node (lf 18143888220177) (lf 4362592289) (lf 53332488618016) (lf 3260741))) (node (node (node (lf 40133852274697) (lf 13087473688) (lf 40133852274697) (lf 40133852274697)) (lf 101166882300040) (lf 7315497029) (lf 68726792478765)) (node (node (lf 46730922074131) (lf 117659824472116) (lf 46730922074131) (lf 46730922074131)) (lf 91882494649641645491191824) (lf 990909030104334484) (lf 137455463973042)) (node (node (lf 102815008792731) (lf 117661971955796) (lf 102815008792731) (lf 102815008792731)) (lf 1126004372998078618) (lf 68725987057693) (lf 3293455)) (node (lf 123708011454623) (lf 1614019) (lf 7315677253) (lf 3277139))) (node (node (node (lf 9887797121270329483268) (lf 13087506460) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 7315234859) (lf 1712335) (lf 132507057627309)) (node (node (lf 83418980840616371454885892) (lf 131953878499386) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 1466419) (lf 123709622509781) (lf 1007707)) (node (node (lf 121506572181645) (lf 136354877866086) (lf 121506572181645) (lf 121506572181645)) (lf 4362444829) (lf 139103322218653) (lf 3244321)) (node (lf 6644080675) (lf 1630279) (lf 56631493189671) (lf 3244399))) (node (node (node (lf 1433735) (lf 109962437656616) (lf 1433735) (lf 1433735)) (lf 7449485359) (lf 132505178579145) (lf 1080995317913600174)) (node (node (lf 5838725143) (lf 1695939) (lf 5838725143) (lf 5838725143)) (lf 101167217918100) (lf 136904298930377) (lf 139105000063196)) (node (lf 10805829783) (lf 4362592303) (lf 6376087639) (lf 3309867)) (node (lf 3557138469) (lf 468418346611163204) (lf 7047274537) (lf 12080701492))))) (node (node (node (node (node (lf 286727) (lf 1597447) (lf 286727) (lf 286727)) (lf 25841275035683) (lf 114912455614601) (lf 66527500754985)) (node (node (lf 2214731789) (lf 123156577386536) (lf 2214731789) (lf 2214731789)) (lf 12819243183) (lf 132506252353681) (lf 62129856913489)) (node (node (lf 1253401) (lf 15033172035) (lf 1253401) (lf 1253401)) (lf 3422871575) (lf 8265118743802991411352) (lf 8188182622)) (node (lf 14966579355) (lf 4228341807) (lf 123710025162911) (lf 3326257))) (node (node (node (lf 319495) (lf 16107233392) (lf 319495) (lf 319495)) (lf 26940786663433) (lf 1925325) (lf 7449960491)) (node (node (lf 7674638256168252833928) (lf 126455380754476) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 26941055115281) (lf 46734814781461) (lf 1007667)) (node (node (lf 7969714099905612644488) (lf 136352864600136) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 136901614182553) (lf 1810525) (lf 3178761)) (node (lf 53330676293661) (lf 869299194036617376) (lf 1013431976714764448) (lf 3162443))) (node (node (node (lf 79791760605864921497911300) (lf 117657945423896) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 32438747488291) (lf 15906513101) (lf 62129722466349)) (node (node (lf 29139004497941) (lf 138550545711156) (lf 29139004497941) (lf 29139004497941)) (lf 132503030849705) (lf 51682885648454) (lf 16712122584)) (node (node (lf 18143888236565) (lf 138552693194836) (lf 18143888236565) (lf 18143888236565)) (lf 4362559517) (lf 105181121531399715726917660) (lf 3277077)) (node (lf 123708011454621) (lf 5167980613) (lf 7315431461) (lf 3277149))) (node (node (node (lf 139271) (lf 123155772080156) (lf 139271) (lf 139271)) (lf 97318390292621) (lf 53331750395977) (lf 7584211051)) (node (node (lf 116558702772373) (lf 12885549120) (lf 116558702772373) (lf 116558702772373)) (lf 483379) (lf 136904298930391) (lf 16846250171)) (node (lf 990879889489035404) (lf 8389042205) (lf 9298167940976811344076) (lf 3227941)) (node (lf 29139809902627) (lf 127008023060679) (lf 495453140528185382) (lf 3187075)))) (node (node (node (node (lf 1589382) (lf 13422878792) (lf 1589382) (lf 1589382)) (lf 56628003282983) (lf 936859236700815496) (lf 7584161833)) (node (node (lf 5435957257) (lf 138549740404776) (lf 5435957257) (lf 5435957257)) (lf 16040452267) (lf 5839167571) (lf 508967238281003056)) (node (node (lf 18143619751945) (lf 16107044931) (lf 18143619751945) (lf 18143619751945)) (lf 3355754518) (lf 1794139) (lf 67077592039486)) (node (lf 1318945) (lf 4228341791) (lf 53332690051153) (lf 3277117))) (node (node (node (lf 1368199) (lf 85772107743256) (lf 1368199) (lf 1368199)) (lf 468400752277372936) (lf 1925339) (lf 16040943787)) (node (node (lf 5570207763) (lf 102266661453876) (lf 5570207763) (lf 5570207763)) (lf 62125695672337) (lf 46734747664404) (lf 67076786634802)) (node (node (lf 7969822190145161560200) (lf 14362001487) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1116998273120665752) (lf 68725718605909) (lf 3178765)) (node (lf 53330676293649) (lf 869299194036617376) (lf 843875) (lf 3293515))) (node (node (node (lf 110512261243017) (lf 138548666662936) (lf 110512261243017) (lf 110512261243017)) (lf 10994736881380318601250) (lf 15906611405) (lf 68726792233005)) (node (node (lf 46732801155093) (lf 109963645616186) (lf 46732801155093) (lf 46732801155093)) (lf 106114751766673) (lf 135804653084887) (lf 16711876792)) (node (node (lf 6241361941) (lf 136353804124246) (lf 6241361941) (lf 6241361941)) (lf 8389091381) (lf 123709890977949) (lf 3326231)) (node (lf 8264866511433774596240) (lf 5704884293) (lf 59380205125668) (lf 3244383))) (node (node (node (lf 385031) (lf 138548935098396) (lf 385031) (lf 385031)) (lf 129754184655018) (lf 53331750363153) (lf 7584210991)) (node (node (lf 17044108140563) (lf 126456722931776) (lf 17044108140563) (lf 17044108140563)) (lf 3959840787) (lf 136903762043033) (lf 8389615709)) (node (lf 6375612447) (lf 11658900736126495391772) (lf 9298167940976408625308) (lf 3211559)) (node (lf 3557072931) (lf 1646665) (lf 130857387475110) (lf 10469212167)))) (node (node (node (node (lf 4630585349) (lf 14228185172) (lf 4630585349) (lf 4630585349)) (lf 6912598055) (lf 630851) (lf 66528037642313)) (node (node (lf 10805715085) (lf 11543273516) (lf 10805715085) (lf 10805715085)) (lf 1450033) (lf 5839151123) (lf 132507124990160)) (node (node (lf 17593863929864) (lf 16912449603) (lf 17593863929864) (lf 17593863929864)) (lf 106115288703129) (lf 6376087579) (lf 3219847)) (node (lf 35736342749209) (lf 106115691405471) (lf 53332622934096) (lf 3178821))) (node (node (node (lf 40133852209157) (lf 102264782405656) (lf 40133852209157) (lf 40133852209157)) (lf 96768366002312) (lf 7315529805) (lf 62129722712109)) (node (node (lf 1220629) (lf 109963242962996) (lf 1220629) (lf 1220629)) (lf 62126769446929) (lf 990910679573217476) (lf 2056403)) (node (node (lf 10404368998033204142098) (lf 15436734566) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 105015911211163) (lf 53332555767837) (lf 3211535)) (node (lf 106113677910173) (lf 581699) (lf 6913024035) (lf 3244369))) (node (node (node (lf 24740152582149) (lf 102265050841116) (lf 24740152582149) (lf 24740152582149)) (lf 128655344124075) (lf 647239) (lf 139104127639725)) (node (node (lf 46732801122309) (lf 117660227125306) (lf 46732801122309) (lf 46732801122309)) (lf 132504104607913) (lf 9076770979996205891734) (lf 8389615707)) (node (node (lf 121506840682651) (lf 136354475212896) (lf 121506840682651) (lf 121506840682651)) (lf 4362510381) (lf 139103322218709) (lf 3326235)) (node (lf 2617548835) (lf 117111747322053) (lf 61029942616103) (lf 3178861))) (node (node (node (lf 1302673) (lf 105564391079976) (lf 1302673) (lf 1302673)) (lf 1433647) (lf 101553901283135817486237712) (lf 110620845065368920025317422)) (node (node (lf 5838675991) (lf 13422362691) (lf 5838675991) (lf 5838675991)) (lf 29140413874196) (lf 136903762026697) (lf 139105000063196)) (node (lf 6375596055) (lf 1564735) (lf 6510338135) (lf 3162411)) (node (lf 29139809902597) (lf 57729796874311) (lf 7584161895) (lf 11543085063)))) (node (node (node (node (lf 2508919334607006007301) (lf 15033491552) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 126455515504774) (lf 12175328519692063703106) (lf 1925227)) (node (node (lf 11879456905) (lf 13892943916) (lf 11879456905) (lf 11879456905)) (lf 35737416622121) (lf 14698586323) (lf 132507124760752)) (node (node (lf 119309428007061) (lf 117661166649416) (lf 119309428007061) (lf 119309428007061)) (lf 136901614280857) (lf 16846135515) (lf 3285391)) (node (lf 35736342732825) (lf 4362477601) (lf 123709890961617) (lf 3211591))) (node (node (node (lf 40134926016521) (lf 109961363914776) (lf 40134926016521) (lf 40134926016521)) (lf 1400875) (lf 7315628109) (lf 8389533805)) (node (node (lf 29139004465171) (lf 123157382692916) (lf 29139004465171) (lf 29139004465171)) (lf 91882494649641645491159056) (lf 990910679573102740) (lf 16712130791)) (node (node (lf 120409073885339) (lf 123159530176596) (lf 120409073885339) (lf 120409073885339)) (lf 1126004372998013082) (lf 68725718556749) (lf 3326223)) (node (lf 106113677893785) (lf 1630403) (lf 7315677221) (lf 3342675))) (node (node (node (lf 95118293082253) (lf 109961632350236) (lf 95118293082253) (lf 95118293082253)) (lf 3288703013) (lf 1695943) (lf 139104127393965)) (node (node (lf 99516339658901) (lf 138550948364346) (lf 99516339658901) (lf 99516339658901)) (lf 434227) (lf 119311441764553) (lf 1007675)) (node (node (lf 720662262378037388) (lf 138553901154406) (lf 720662262378037388) (lf 720662262378037388)) (lf 8389140525) (lf 139103053717709) (lf 3277089)) (node (lf 2886000675) (lf 56630687899719) (lf 61029808136231) (lf 3285391))) (node (node (node (lf 1433759) (lf 11274936360) (lf 1433759) (lf 1433759)) (lf 7449468971) (lf 132506252353741) (lf 1076488969238724782)) (node (node (lf 84023517438318590189256710) (lf 14227767363) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12148162708) (lf 123709622395033) (lf 16980476124)) (node (lf 12819112095) (lf 4362592287) (lf 6376087583) (lf 3326251)) (node (lf 3020201989) (lf 360328107062231048) (lf 66528037642343) (lf 12482723847))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x16724b3c6b505f1 0xc324b4c4690a76 0xdfc4b5c4c90d5a 0x178a1bfc0fd0af2) (w 0xc2a4b6c2170cda 0x8442f1896f8d56 0x1c54104800c92e3 0x25ce39b87178e2e)) (q (w 0x1b324bac3c90955 0x71c1d64977863a 0x7140dc808092f3 0x71619b82728373) (w 0x25ee39a87e70f01 0x1c8a4bec0730576 0x15b2391c00d0e4a 0x1f943d5497f885e))) (q (q (w 0x2606006841f0e32 0x2dc17f4983879e 0x1c6638d8718930b 0x1fa439b471b801a) (w 0x261e00680730e2a 0x23e640788f9001d 0xbf24c4c3150751 0x37c17e498b81c6)) (q (w 0x263e27d86ca931b 0x2024c8c2050469 0x29a4c9c1bd039a 0x14f42cc499580be) (w 0x1cc392873e932f 0xc0239fc7a50e4b 0x266e07189998636 0x26762f186ab061d)))) (q (q (q (w 0x1c9a4cfc0e505fd 0x1cc02387350fce 0xb5c0dd83ae9343 0x269619286c89347) (w 0x269e2ad854f0861 0x16624d4c5630df9 0x1b9435e49ab8aee 0x14dc0d38598935b)) (q (w 0xbf635d82fc935f 0x135a4d8c0e30601 0x1afc36449b3893a 0x26de2b186fa936b) (w 0x12ea4dcc5590971 0x1afc36349bb8786 0x26fe35a86c8937b 0x1cdc4e0c7e90f51))) (q (q (w 0x1c2a4e1c073083e 0x138436549c58716 0x61c0a049c78d82 0x272e18c86ce9393) (w 0x1b3a4e6c31d0d9d 0xb5c34f49cf863e 0x274e18a823893a3 0x275628184ed129d)) (q (w 0x275e18b831b10ed 0x276627f81cb0259 0xbe24edc0e3097d 0x277e37d89dd8d72) (w 0x3a3bdc7df0ef5 0x2024f0c8cd1002 0x2732496c817125a 0x120420949e389fa))))) (q (q (q (q (w 0x279e28186ce93cb 0xc544f4c2f105f1 0x22c24f6c83713d7 0x3a4f7c31b0642) (w 0x27a243dc87b0fea 0x1ae437e49f18636 0xc84165823293e7 0x1de63f4877893eb)) (q (w 0x22a24fbc2cb046d 0x23c24fcc89505ae 0x27e64fc82cb059a 0x8ce16583150465) (w 0x3a4fdc3250d9d 0x3a48ac829122a 0x1d424fec8271222 0x27fe3a487518fd2))) (q (q (w 0x17c2500c5370965 0x238c0074a0387ce 0x123c25748e3900a 0x281e0e58126940b) (w 0x104c208844307b5 0x282632d86f88887 0x282e3fc8899001d 0x8e2506c2c50101)) (q (w 0x1afc2f64a0f805e 0x284e165823c9423 0x104250ac3970101 0x3c50bc3bd077e) (w 0x72c280812c9433 0x16bc2fc85cc9437 0x287e16f82f6943b 0x3a510c3210479)))) (q (q (q (w 0xcf2511c7ed107a 0x1b041f64a258d62 0x22d40074a278d7e 0xf9c36184d6916b) (w 0x28ae18d898a9453 0x1b3a3d1c7df0f45 0x112437b4a2d8a02 0xb3411e4a2f8896)) (q (w 0xb3432d86a09463 0x28d6318869a9467 0x259251bc65b0dfd 0xb1c11d4a3986b6) (w 0x205e40b800e858f 0x167251dc35b109d 0x1fc40074a3d8a6a 0x29062ae86fa947f))) (q (q (w 0x28fa45ac7fd1169 0x240440b485d90ba 0x207c484800e902f 0xbe2484c1c11203) (w 0xc9c4f34a3f863a 0x29162bb870a9487 0x3a50ac3951429 0x7040934a47919a)) (q (w 0x158c24e84b89493 0x14d42594a4b81c2 0x23f647e800e949b 0x107a527c34511bd) (w 0x39c17f4a518f52 0x29562ae882e94a7 0x1a3252bc3e709b5 0xc545094a598cd6)))))) (q (q (q (q (q (w 0x296e148823a9427 0xec252ec4ff1491 0xe2c1864a5f8396 0xa4c144823a94c3) (w 0x2996353870a94c7 0x299e200808f07f9 0x1622534c48f0991 0x1722535c1870a46)) (q (w 0xe82536c6210c46 0x752537c08d0116 0x1a4a0e8c1d100ee 0x8544c341d588e6) (w 0xc3418580fb042e 0x29ce2d785ca94e3 0x1c4e38987a7083d 0x1e9e16c82c90101))) (q (q (w 0xc8453ac04f0479 0x17aa53cc2d714ef 0x40426a4a7b87ce 0x127c25e4a7d8b0e) (w 0x1c443f3874094ff 0xeba06dc00d01b6 0x72416a8a818642 0x29fe2a88a7e9507)) (q (w 0x2a1610886090459 0x2a1e2fe82110455 0x2a260128027061d 0x280a545c2110615) (w 0x11b42014a038d86 0xf742fa4a8d8c36 0x1a8c2e54a8f8cc6 0x2a4e02081129523)))) (q (q (q (w 0xc2a12bc28b04ad 0x9d2145c20d070e 0x1c7c3d6438780c2 0x1eb63e3871f883e) (w 0x1a8254ac1f30461 0x114c0b34a9785ae 0x12ba54cc1bf0dfe 0x14043654a9b819e)) (q (w 0x2a7e0208116953b 0x2a7a550c4fd0d8d 0xf242594aa38342 0x2a9e1e48a04954b) (w 0x12ba554c4eb0d8d 0x2a92555c5cd0d52 0x2abe06a8aad8a6e 0x2ac61e4860d0ba1))) (q (q (w 0x9d2559c5910221 0x16bc2e44ab588a2 0x1eae3d5841e956f 0x2a8a55cc46d0b39) (w 0x37c17f4abb8192 0x2afe18a82f8957b 0x1b22560c48f0959 0xcc11b4ac38d62)) (q (w 0x1ecc3f38734958b 0x61c0a14ac780e6 0x12dc08f84bc830f 0xf0c2004ac98d6e) (w 0x39417d4acb897a 0x263e192898e959b 0x1ca567c5af0bc1 0x198c34e47378e6e))))) (q (q (q (q (w 0x2b4e0d0859c95a3 0x25ee15c897b00e5 0x2b5616782c10101 0xc3256bc3df0bc9) (w 0x82c2f24ad981ee 0x2b7627386ca95b7 0x2b7e17b86ad0959 0x2ada570c46d0809)) (q (w 0x7e450f4ab78792 0x3d4078898695c7 0x2b9e35284ac95cb 0x12b2574c4fd0d9d) (w 0x16dc4c04aeb8a6a 0x33c08b4aed8b6a 0x2bc635d82fe95df 0x12e2579c46f0805))) (q (q (w 0x1acc25b4af58ac6 0x2be636086c695ef 0x1bf257dc2df061d 0x183c1184afd8c62) (w 0xbc417f4aff83f2 0x1ec63d8841e9603 0x142a581c3150601 0x2c1625e84bf093a)) (q (w 0x14a583c6bf0d99 0xea208ec09d023a 0xc741804b098596 0x2c3632c86f69617) (w 0x2bac37982f51521 0x1f943954b0f8a6a 0x33c06a81b08e57 0x2c4e13c868e9623)))) (q (q (q (w 0x323cdc7e50f35 0x1c2a388c7e70e22 0x15cc2634b158da6 0x18bc12a4573892a) (w 0x3b42b884d4962f 0x2c6e40080809633 0x15aa58ec0ed09a9 0x1a4a2b5c56f084a)) (q (w 0x2414007456f88da 0x108c2158566920b 0x2c8624784ca963f 0x1a942554b2387ba) (w 0x118c22e869e964b 0x2ca60158124964f 0x2b024bfc42712fd 0xb545064b2b81aa))) (q (q (w 0x1fd430e880e965b 0x21f43038922965f 0xef41df840a9663 0x187430288889667) (w 0xc42f94b319662 0x1b0c53d4b35805e 0xec40c48a0c94f7 0x1aec26a4a0d8756)) (q (w 0x2ce633185ea966f 0x2cee22484450815 0x2cf628e851b09a1 0x15aa59fc1890101) (w 0x10c25a0c1bf0396 0x1a7c350844f0c56 0x2436486800e9687 0x17325a2cb1f001d))))))) (q (q (q (q (q (q (w 0x1aba253c6a9094e 0x12ac3768b478b7a 0x1bb617a84a7161e 0x12b42e386a50de5) (w 0x1bb4587ca1f0966 0x123c25546ed85be 0x2d2e01984129693 0x123c5a6c0cf0959)) (q (w 0x2d4619083b0969f 0x1fb25a9c2d1164d 0xb401587f114ba 0x23344d3885696ab) (w 0x2d5e1b38852919b 0x2d662478b471691 0x1c2c3d383770759 0x13942d585710b0e))) (q (q (w 0x71c3798b591146 0x1204293836710a6 0xb7c369889f0ff2 0x10ae215800e96b7) (w 0x134053805f0ada 0x2d762278075039a 0x2d7e59983db0829 0xc41f685e9046d)) (q (w 0xf6a2f4c69f077e 0x17a420743db877a 0x12845af84e507b6 0x2d4c24086a1089e) (w 0x285446645e985a2 0x16841b3834f075a 0xd3c19f88cc96bf 0x264c14a828f06ce)))) (q (q (q (w 0x147c290851b0b56 0x1a7c5af8b331686 0x2d742f4802b0902 0xb4424086a10caa) (w 0x17a637584a116a6 0x29c228805f0ad9 0x2cce5998b429327 0x2cca5a1c3771629)) (q (w 0x2d0427f85ab0a36 0x2d7616884810dd6 0xec25afc1cd0761 0x285442b4b6185a2) (w 0xd3c1d48b638fe2 0x2d7c5b081c706ce 0xb4436282f3065a 0x2d6c5a985e916ba))) (q (q (w 0xb5c51045e98942 0x265624289949443 0x2d4e46c857711ad 0x285440f85771035) (w 0x159a5adcb4316a6 0xcf25aec4210852 0x2d1228fc51f0a42 0xeb25afc6eb0942)) (q (w 0x2d74276834f16b6 0x15ac5a082d1132a 0x2d6e37584a10bd2 0x236c5b2c2df1515) (w 0x2b8a5b3c34f10ea 0x1fd40938b69816e 0x2d045ad8b5f005a 0x12842f48a210dd6))))) (q (q (q (q (w 0x2d6e3fc8b5e9443 0x11460af845100c9 0x28862f48a2116b5 0xb7c3698b590de5) (w 0x2d7a5acc34f11ae 0x17a45108b5b8056 0x2dae10282369443 0x2db61bb82df0616)) (q (w 0x265616881c31329 0x17ca5b7c02f046d 0x2dce1028b718cc6 0xb7c18586d30e12) (w 0x2d645b383e70d86 0x2b8a5acc377142a 0x1fb43fa8b75819e 0xb445b68b5916ef))) (q (q (w 0x2db631886f296b3 0x57425686a504ea 0xce20aec527016e 0x2d7a19cc33f0d72) (w 0xea219fc2d116de 0x26545ac833f065a 0x149c36282f305a2 0x1bac2508b5d0ad6)) (q (w 0x2c3a19fc5e91442 0xe9a4cac833019e 0x2c3e0e1804d065a 0x28844ca8b5b067d) (w 0x57a19fc5270bd2 0x11142b3852102ba 0x12c02f85e9814e 0x12842b58b41059e)))) (q (q (q (w 0x11142454a218dd6 0x159c2278274888b 0x1792245c15f0a42 0x1f7c39d4b59898a) (w 0x2d6e1e1840e8e77 0x49c276881b1692 0xb4015803102ba 0x15ac5a0852716be)) (q (w 0x12845ae8a21088a 0xd94471833f0dd6 0x1fd430c86ec888b 0x2d7c510c81f104e) (w 0xcfc22282cb0a4e 0x3a222c8e306ca 0x128458f83650ff2 0xcc0934b798dd6))) (q (q (w 0x2de25bec0ed16f7 0x5742454445888a 0x15ac0e182cf00be 0x2b92245c6eb0942) (w 0x1a0c3378a3d0356 0x1c2400e81d70de6 0xc3456f84b30da6 0x28f606782df0616)) (q (w 0x236446587ff11a2 0xddc1a7883711ba 0x209c51e87ec96f3 0x844088809103e) (w 0xddc2458b79142a 0x1bac2508b5d0a4e 0x17c58785e8947b 0x1b1417981c3059e)))))) (q (q (q (q (q (w 0x17a637584a10ad6 0x2d7c587c02b16dd 0x1b1417983a7065a 0x28840074b6f947a) (w 0x128458f8b6f0596 0x28825b7c5270dd6 0x2c3e2938b5f161e 0xb2c1608a210101)) (q (w 0x17a45b781b7161e 0x2d742b58527147a 0x11144ca86eb0942 0xd94471833f0a4e) (w 0x264c28d85aa888b 0x13fc5a084830096 0x17a607681288097 0x2656230845d0b55))) (q (q (w 0x16ac510c4070bdd 0x198c3358a5d11b6 0x1b4c384820501da 0x15c416f830b061a) (w 0x265450a8b4311ba 0xddc27f8b4102ba 0xd3c37584a10096 0x1084214856c947b)) (q (w 0x28f40ae8b548843 0x2d8a214c367020e 0xd3c1b384290842 0x12e37584a10096) (w 0x10a636183e709b1 0x2332025c33f0095 0x21722b6c34f06ce 0x28542b64a3d86ce)))) (q (q (q (w 0x1bac250842112fe 0x134c35984d88843 0x12e025897889a7 0x269c0ad82530671) (w 0xd3c42b415b96aa 0x12c51e44d986ce 0xb401589d88097 0x25fe33185ee8adb)) (q (w 0x1b4c3848b0f840a 0x101c16f8b670616 0x6340c485ab13b2 0x15b44ca8a150102) (w 0x12845a083770746 0x1bca1d1c4ff0dd6 0x15b636984078c7e 0x56a488c00f1222))) (q (q (w 0x149c48881451016 0xb0416783a3020e 0x12e19f804b0596 0x8141088a03126d) (w 0x118426980ed061e 0x15b446e415b88be 0x26540258527069e 0x1bac2508b4109fe)) (q (w 0x15b4435404b867e 0x12c293833f06ce 0x1344c9404b9416 0x28544bc43a38906) (w 0xe8e2a781c70746 0xf0c49884e50815 0x33c25684b3091e 0x120e22e845f1086))))) (q (q (q (q (w 0xd3c41b8ad911ad 0x13941d68377126f 0x19ac46d499385be 0x235c384848d1452) (w 0x33c56c86d3095a 0xd3c076883711ba 0x26561bb82df061a 0x120c1d1899312f2)) (q (w 0x71c29384a10dd6 0xcde19b826c8747 0x22045a7815b1261 0xec20adc2df1086) (w 0xbcc1d18483865a 0x2db21d1c1c70d8a 0x94c256826f0d4a 0x33c1a788011103))) (q (q (w 0x202c40987ed134e 0x57a1d1c5270746 0x4f419c826701d2 0xb040e38081142a) (w 0x2b044984993859e 0x210c0ad80cf09ca 0x2654272893682b7 0x264c1d582df06ee)) (q (w 0x56c0e384a105e6 0xcb45bb85270596 0x1b1417983a30596 0x12b4352840682b7) (w 0x21ac498c0cf0747 0x149c0ad8367105e 0x22a4498883282b7 0xcfc222804b02b6)))) (q (q (q (w 0x12e1b2852711c6 0x56e38486630d31 0x2d120e2c1c502bd 0xcfe25086eb100a) (w 0x1d62222c6c30bd9 0x6c43acc7350fce 0x3b4594493180e6 0xe54245830d0102)) (q (w 0x2d741d38377072e 0x15ac0ae82df1682 0x2cd2245c6eb0942 0x208c38486c30cc6) (w 0x136a49bc3771516 0x146c28f89958d6a 0xe1c2b3451d8a3a 0x1bcc31889370a3a))) (q (q (w 0x14143fa803105be 0x574016802b024e 0x1b143758b410ad6 0x149c24583210942) (w 0xcfc02586d316be 0x134c28d85888917 0x33c575848f1036 0xc403d881f0fda)) (q (w 0x122c2868b5f005a 0x1bac2508b5d0d8a 0x2dc093448b8096 0x206c2828ac10a3b) (w 0xac01686c50942 0x15ae36185f48acf 0x159c2b5866b1045 0x2cbc23686910cc6)))))))) (q (q (q (q (q (q (q (w 0xc440f880f104e 0x1bac5a08b5f005e 0xb4414b85270942 0x15c426945678596) (w 0x2b042cb89379036 0x1fb441380cf08da 0xb4018881f101e 0xb442b3850d001e)) (q (w 0x2c7c29386c50916 0x12c19f86eb0942 0x122e30886ec867f 0x159e2cb83f1098d) (w 0x2362376c75900e5 0x12c1a788cf0916 0x8ea19fc33f0a4e 0x226a3acc049040a))) (q (q (w 0x149c19f88a50916 0x12aa19fc04b06ca 0x117434e448b894e 0x71402f8a1508c6) (w 0x1bca0e2c2d1075a 0x714318881f8da6 0x2d04168852702ba 0x28d20e2c6eb0942)) (q (w 0x1b4c38486f30cc6 0x149c0e28421090e 0x2d0416883ad06ee 0x1a720e2c6eb0942) (w 0x195409386630b3e 0x269c0ae86d30e12 0x202c409802b0fe2 0xddc18680ed038a)))) (q (q (q (w 0x12845a082d1075a 0x7161b382df0dd6 0x18c437986a512e9 0x149c48844218a4e) (w 0x25ce4b980729223 0xfd410684cb01fa 0xbd4118822b007e 0x2d2456083cb0186)) (q (w 0x276616f8a89091e 0x270a488c1c51221 0x1c1c51ac5810afa 0x276415082b50d0a) (w 0x2c7e30b82df1512 0x79c24984911301 0x2ca656f84ad03ee 0x1bca59acb7b0461))) (q (q (w 0x2d241e286d3163e 0xc8427487f51036 0x2d040ae8125024e 0x204401686eb0942) (w 0x269c30f802b1012 0x149c1b387f11016 0x13a428e4b459026 0x2764322881b1652)) (q (w 0xb7c54486d30de6 0xac4048811005a 0xa5c16587f50c2e 0x209c4d3861f168a) (w 0x244440588130fe2 0x1bac2508b41038a 0x56a0e2c52706ce 0x1476369897906ee))))) (q (q (q (q (w 0x2cd22f4c5e90619 0xc3438480ed0d0a 0x8c434584028fe3 0x49c269803307ba) (w 0x1fc41bb89788d17 0x2ca446b82f509d2 0x237430b8645163e 0x108436986f30a3a)) (q (w 0x187c46888cb1512 0x21d41b388d3119a 0x13640ae83b10642 0x1bac2508b4105be) (w 0x576293834f038a 0x40405b82f50d15 0x235c59484e90b0e 0x1b4c37989d90c8a))) (q (q (w 0x234446582df1512 0x21d40408617069e 0xb2c16082cf11ba 0x187c0ae829705a2) (w 0x7144698801119a 0x12844718b41067e 0x149c1a783670dd6 0x2a92080c04b11f2)) (q (w 0x3c41e815d819e 0x33c44041c58a4e 0x71440587ed134e 0xf1459441c58a4e) (w 0x269c067861f0966 0x202c40888090fda 0x71416589930fea 0x2a2429384a105e6)))) (q (q (q (w 0x57442141c585be 0x71647c8527038a 0x149c1a7815d106d 0x10841a788ce8843) (w 0x57442f41c5838a 0x238c0e28367105e 0x149c080804b067e 0x1c242438ad08203)) (q (w 0x5761d68377142a 0x276445184e914f9 0x187419686b50d76 0x4f443883ab067a) (w 0xa5c3d389f9072e 0x1b4c379863102ba 0x149c36282f30dce 0x226c3fc889d112e))) (q (q (w 0x22644d381c70096 0x225419f88a9113e 0x224a025c3650202 0xd94080804b069e) (w 0x4045ab85270ada 0x33c56f404b86ca 0x57616883868203 0x1a6a0e2c34f11b9)) (q (w 0x234c58d433f8902 0x17c19b8162872f 0x13fc24085a4866f 0x1ea43f487da8843) (w 0x1d4a26cc41f0cee 0x147609b800d0e32 0x202345c6e70675 0xbda161c2d30586)))))) (q (q (q (q (q (w 0x13c47242d38d56 0x1ea629a8ade8e33 0x169a19bc3371429 0xf242e847f1823e) (w 0x56a41ec6131003 0x14d4379415b8da6 0x22061a78a469087 0x270a44cc0b7143d)) (q (w 0x1a343498667056a 0x227e0478230913b 0x210a466c3c90801 0xcdc1d648d38da6) (w 0x3219bc8e30096 0x27043e647158e2a 0xcdc4404911883e 0x220607b830e866f))) (q (q (w 0x1aba19bc8fd066d 0x1cec03949798926 0x264e31087068e77 0x123c4d3c0f70991) (w 0xd9c19b885c9383 0x27662d785e2866f 0x11845354a478cd6 0x476015811c94d7)) (q (w 0xfaa147c28f162d 0x118c33f43eb877e 0xfa61df83e88cff 0x162a1f6c3bf07d9) (w 0x118c33e458b88c2 0xf661de83d888c7 0x87a230c4610b11 0xbc10e421f805e)))) (q (q (q (w 0x40e0168102843b 0x1222082c02d0209 0xac029445d88ba 0x146015805080a7) (w 0x2b0a244c3bf144d 0x9407f45898646 0x11e622a847881ff 0xf8223ac45508e9)) (q (w 0xa41f143e18052 0xf9601483e487c7 0x112021c0230085 0x8c02340458046) (w 0xf561da83d4808f 0x19da2c1c4590b05 0x115423b467788b6 0x126e1dc849a88ef))) (q (q (w 0x286a10cc0270431 0xb9c530467d864a 0x289e2fc8a729437 0x279a4d1c3211345) (w 0x159454c4a61864a 0x268601189a094fb 0x2bb2221ca170885 0x116c26c4a178776)) (q (w 0x2a660128ae489b3 0x2832568cb271665 0x1c740064a0d805a 0x36390800c8e3b) (w 0x1ca390c73900e5 0x1cf403947358e6a 0x107e3d7841e80e7 0x126a39cc7bd0935))))) (q (q (q (q (w 0x1eec24d473d8f7e 0x1ebe3f387ca8937 0x1cd23bbc7e70eed 0x1fa439847358fce) (w 0x1d0e3f487428e63 0x1e623c5c7e90f15 0x1fa43e147998fd2 0x1c563f487148f77)) (q (w 0x1e823dec7e914a1 0x1f943a247a18fca 0x1d2e3f2874a8e8b 0x1dc23b3c7e50ecd) (w 0x1f9424d47718fca 0x1da63ef87688937 0x1c723cec7df0f39 0x1f4c3b0471d8fbe))) (q (q (w 0x363e9800c8ec3 0x107a039c7d300e5 0x1e54396441f8fa6 0x1cce3ca87328e5b) (w 0x1d5a3a7c7950e9d 0x1e543b147578f2a 0x1db63ca876c8ec7 0x1dfa3bac7950ee9)) (q (w 0x1e543c3477f8f2a 0x1e4e3ca87928f0f 0x3a1dec3bd001d 0xf0400744238846) (w 0x10b6216800e8783 0x3a1d9c3b3001d 0x201c00743bf877e 0x1efe47d800e8f2b)))) (q (q (q (w 0x10c2007c919001d 0xedc1f044319016 0xf8e1db83e287c3 0xf821f2c3b707c9) (w 0x115c1f143e188ae 0xf9622b83e487c7 0xfaa3e1c81311f9 0x117c1f443eb88be)) (q (w 0xfb622f83ec87d3 0xeca22fc45f0911 0xc41df43b39012 0x12260108794877f) (w 0x10c23cac8110f7d 0x208c48644319026 0x1f2e40d89048f7f 0x202007c82d001d))) (q (q (w 0x1f7e12887d38f86 0xc2a3f2c3bd0979 0xb7c18647e785be 0x201e35d84bc8fd3) (w 0x4bc09284e30209 0x204e35b84ba9017 0x2854040813d0671 0x23f62d986ae91f7)) (q (w 0x1ec438f87390e46 0x2892482c5750aee 0xb3c47d490d8d6a 0x112c25e42c18582) (w 0xb9438d48fb889e 0x1b0c1f5491985c6 0x1492512c4d309aa 0xb441d64a518dd2))))))) (q (q (q (q (q (q (w 0x2a061658a8095cb 0xecc4c3c795130d 0x2c5e35b84b895db 0x221a082c1830209) (w 0x1dc16d41838c26 0xc6456186fa80ef 0x115c39f83e49637 0x8240f2822c963f)) (q (w 0x2ca61548692964f 0x2a62599c1f5150d 0x1d4c09b4b358412 0x2cd61068b348ea7) (w 0x2a325a0cb710e11 0xd1c42e4a8d8082 0xc2a5abc9e1168b 0xe2c1738a1b166a))) (q (q (w 0x2d7e35886c696bb 0x2c409b89ff01fd 0x2d8e33185ec93ff 0xd145054b678e12) (w 0x1df41254b6d93c2 0x24025b7c627001a 0x1fc2314b778b52 0x139c26d85f508c2)) (q (w 0x3b43e587bf040a 0x286c56c8a8b0616 0x1b1c1bc83bf05ce 0x1ac437086e30cb6) (w 0x2de637d86ff0d6e 0x2dee2b883dd09a5 0x6b45bfc2b30741 0x135401883c09703)))) (q (q (q (w 0x11a44e144d589a6 0x2e160768a1a9707 0x2db44f08b791445 0x1cc3f0867696db) (w 0xcd413f862716f3 0x2ac25c3c6df0e12 0x2db40074b898c86 0x2e2e1a189e096db)) (q (w 0x24525c6c4e70d8d 0x2dc1804b6d96da 0x2e46106830a971f 0x2e4e3858517026d) (w 0x1bec5cac6b905fd 0x238c58d88b4972f 0x2e660fc82f69637 0x1b225cdc4930959))) (q (q (w 0xb9c5cc4b9d8d82 0x17b25cfc0cf1733 0x2e7c40b4ba18d62 0x124c07880b4973f) (w 0x2e8e01a822c816b 0x2db45118b9f1635 0x44401d8a989637 0xf9c2fa4b6d822e)) (q (w 0x186c1184b9f8d86 0x6ac08b4ba58082 0x15ec4e14ba78076 0x1b8c37d4ba98aea) (w 0x2c6e58d89149757 0x27825c6c6c11719 0x7dc5ae4b1b9636 0x2eb61738ba705ee))))) (q (q (q (q (w 0x18545d7c3c91555 0x2ece06782f69763 0x8442fe85af0bc9 0x2ede3d083e2976b) (w 0x2c6c0074bb98e42 0x2eee33587089637 0x1af25dec4eb0d99 0x199c3de4bbf8782)) (q (w 0x11bc2338ba89783 0x2f1623285a89787 0x2f1e29485330f61 0x17425e4c3c90b99) (w 0x35c4c04bcb8c86 0xa4c10e4bcd8186 0xa4c2314bcf8bd6 0x2f462f585f10527))) (q (q (w 0x19ac36f837b0e11 0x2f5636f8bba97a7 0x2aa25ebc6df1489 0x6b41d04aa98d82) (w 0x6b40cf886697b3 0x2f760fa85ca97b7 0x2f7e36f837b1489 0x11e623c87230f71)) (q (w 0x2f8623b87130f65 0x2f8e2d785fd0b95 0xe161c183850e41 0x103a59cc3dd1671) (w 0x44a5f2c3c308ca 0x27f25f3c0250046 0xe3c3854be98cb6 0x199c319868e871f)))) (q (q (q (w 0x124429484ac97d7 0x2fbe076811097db 0x2fc631985b10b95 0x2fce2cd86890e19) (w 0xe9a5fac66b0e0d 0x88c2e64bf786ee 0x2fee32087aa97f3 0x2ff620580a100a1)) (q (w 0x21ea56ec6c115b9 0xf3c3de4b1b9636 0x30065f885d117ff 0x300e35785c1095d) (w 0x7a40fd87150926 0x2fc45ff8aaa980b 0xf4c38a4bff980a 0x1ab417682ef095e))) (q (q (w 0x19bc3844bff97fe 0x302636f838d180f 0x1a4c34784691781 0x18dc32387bc9783) (w 0x1aba605c2a91782 0x30360f485b3094e 0x303e36f857b071d 0x1aba606c2ed1819)) (q (w 0x1c1a608c3b90776 0x1472609c45b08b2 0x1bb40da4c158162 0x5b40b7870a982f) (w 0x1b7c0bb838e9833 0x305628b8c14871f 0x124429485750a31 0x2ffe5f68bfe9837)))))) (q (q (q (q (q (w 0x2f40668c0d0e29 0x14442564bff97fe 0x5dc0884c1d8922 0x22d2610c197183f) (w 0xe3c0884c238686 0x160a612c6df1832 0x33c45a4c278f9a 0x22744c987bc9853)) (q (w 0x14cc2ca8591076a 0x2fb460984ad095e 0xee46058374913b 0x186417981a1113a) (w 0x302439b87350f12 0x2f9c61286df1826 0xd45ae489d97da 0xed42574993822e))) (q (q (w 0x30742c14c0b8772 0xe2c56c870b1857 0x307428c4c2d8dbe 0x4ce24881330a62) (w 0x1672617c14d0959 0x1f346164c318866 0x301660586df180a 0x3012616c7150edd)) (q (w 0x2f9c30c823105ce 0x45c0488ba7184a 0x10ec2a34c058076 0x160c2478a05095a) (w 0x1cd439d87c10fa2 0x1f1c2a34c33983a 0x10ec2574c358e3e 0x14cc2cb4c37895a)))) (q (q (q (w 0x8240f14c3988d2 0x30f661b87bc9877 0x30fe22a84590b35 0x1c8c47ec2ed11f9) (w 0x343c84c418f62 0x8ac2e3868e9887 0x31161508281050a 0x12ca623c035022d)) (q (w 0x1a42624c4350866 0xc02625c45508b6 0x8c08a4c4d865e 0x16dc2f24c4f804a) (w 0x2e1e1738b8698a3 0x3042629c5290b31 0x1041164c5585ce 0x316613e870898af))) (q (q (w 0x1c6c39b86690f55 0x541174c5b8e2a 0x30dc61a4c5d8456 0x318660e84ad18bf) (w 0x1a4c5e084730e6d 0x318e0d2859c9783 0x664632c1750221 0x31a60f485ca98cf)) (q (w 0x31ae1c983910e6d 0x22725cccb991161 0x30146058993035a 0x305a44ec6df1826) (w 0x199c54f87bd0266 0x1a4c3478c4908ea 0x1ee439b8c0b0dbe 0x30f2099cbe70e4a))))) (q (q (q (q (w 0x30742c18667091e 0x302c609870b0e12 0xa5c1d688e29327 0xdec37f86310266) (w 0x1cdc44e899306ee 0x302460287250faa 0x1b7c6098c2517ce 0x302c5ff489d8c32)) (q (w 0x30246098c050e6e 0x186461286df17ce 0x4cc14b83ac97ff 0xdec37f86311732) (w 0x22745ff899306ee 0x309439b87250faa 0x304c6048c0517ce 0x2e5a099c6190dbe))) (q (q (w 0x33c45a889d816e 0x16a2099c1331327 0x16c13245a98902 0x1cdc39982990482) (w 0x14a45d387bd0f62 0x31844e2405b97ce 0x1aa42d884ad00b6 0x2aac2e583cf07a6)) (q (w 0x309436f8c1303ea 0x18c45f48a0b1816 0xd44505405b8dfe 0x16e37f805b17d2) (w 0x90601d819d022d 0x16a399c2a70461 0x278409986131326 0x1c2a02dca231636)))) (q (q (q (w 0x16c40b41338ae2 0xa0c563847480b7 0x3a4c9c68f0d26 0x2f4257405b80b6) (w 0x171c3d887230926 0x442563c6410c66 0x1ef2077c0bd01de 0x2fc46008b1b8c82)) (q (w 0xe261c4830c9733 0x8ba334c6690d1d 0x8c25ffc23103ae 0x1792600c03503f6) (w 0x2cd41864c0587c2 0x8241154c6d8616 0xd454a41e583ca 0x31be0f2871b152b))) (q (q (w 0x1782638cc371301 0x1b0c52b46658cca 0x31ce02d887a94af 0x31d65f38c0b1385) (w 0x1c8a634c5b318d1 0xbfa63bc7b11512 0xed42554c7985ba 0x42c1164c7b8772)) (q (w 0x115422c859698fb 0x320632286f298ff 0x1eb42a24c838a7e 0x1eb633387088a8b) (w 0x32160cc80f50229 0x1aba643c6730e11 0x3cc6204c8985ce 0x1c2c01a8583091e))))))))) (q (q (q (q (q (q (q (q (w 0x6d41c68111022e 0x1ec43b18c2518ea 0x12aa079c7bd0f9a 0xd244714c258922) (w 0x32361c587089917 0x19c03782bd045d 0x1e1c3918023004e 0x107c3ec4c8f8f62)) (q (w 0x324e3c282bc9923 0x22c264ac38b0669 0x325264bc349069e 0x7ec5554c9985ce) (w 0x3d40884c9b87a6 0x270a64fcc19193b 0x32863de8c6b180e 0xcda651c309045d))) (q (q (w 0xf7426d4ca585a2 0x322e6458c72994f 0x1c6a654c79518e9 0x78a655c7ab0b66) (w 0x1c6c123c207048e 0x1ab435484930b8e 0x31ec25684b31936 0x7a42d98246995b)) (q (w 0x2f4066871b05da 0x8c2123cc7b195a 0x12cc08b85c70122 0xa8433442ed8076) (w 0x32b635485e48cd3 0x172435583bb18ed 0x128c6444c7798d2 0xe22657c5b10b92)))) (q (q (q (w 0xa2a1c4c2e701ea 0x16c42e4428b85ce 0xe6c60980f29963 0x8c2079cc0b17ce) (w 0x24417784931806 0xec3d581170e36 0x31a464d80f300da 0x31da036cc0b17ce)) (q (w 0x9f426c40f39826 0x33425480f29807 0x14fc657806d017a 0x1bcc1aa85350a5e) (w 0x3ce378806d8db2 0x1eac123838918e9 0x12441768c0b17ce 0x1b640798c13095a))) (q (q (w 0x3ce03686490c72 0x91e141827d0455 0x124425585bd1911 0x303462a839b191e) (w 0x33432480bd0c72 0x1b64036864b0de2 0x3ce36c8c1301e6 0x3ca176c2ef12f1)) (q (w 0x31cc645806d0c7e 0x3ce01a811280db 0xbbe3bc87db0ced 0x1662036c06d102d) (w 0x288a2dec16b02ee 0x59a036c9e100da 0x16c45ee4c7780be 0x322e24984ae9913))))) (q (q (q (q (w 0x323e24084e50b59 0x2c52657c06502cd 0x184c0364cb38ae2 0x32d61c58a8a80db) (w 0xe2c5eb4cb785ce 0x32ee31f88429973 0x2ef265ec6230d5d 0x13f42d64bbd8d82)) (q (w 0x1aa42554cbf8902 0xf2430a8cc18b92 0x1afc5e785f09987 0x33163258bdc979f) (w 0x1c1a663c6c10a0d 0x8441174cc98aee 0xf2435185c89997 0x1342666c63f1976))) (q (q (w 0x38c5804ccf8d6e 0x334e10885e499a3 0x182466986ab1515 0x335607b831099a7) (w 0x335e1ea87990e51 0x336617482eb0e29 0x336e24a84971301 0x1c22644c63b1911)) (q (w 0x31408b4cdd8d4e 0x112458b4cdf806a 0x1cfc1f048139026 0x1cfe2f185e1041e) (w 0x1eaa670c1f90b99 0x33961f08ce38f42 0xb4e0fc82d319c1 0xc32670c68307f9)))) (q (q (q (w 0x237a673c2df0702 0x5417b4ce98dbe 0x33b610082f699d7 0x27a2677c79f07c1) (w 0xd244f04cf1863a 0xd6c1a488ae99e7 0x5d43a680fe99eb 0x33de187830b0e3a)) (q (w 0x33e607685711449 0xf62517ca2f07b1 0x1bea224c4b90892 0xc7c54e4cfb8aae) (w 0x334e1ef8cd2953b 0x2a6267ec1a10221 0x6b454f4cff92da 0xb4e06782d29a03))) (q (q (w 0x2b02681c2111101 0x1b8437c4d058a6e 0x342616a83b09a0f 0x1b1a685c6a51991) (w 0x343e35f8d0d89ee 0x2f32688c3270d91 0x13325e6c5290a66 0x7e45f14d1387ba)) (q (w 0x1a5c144867e97c7 0x1ab426442898d42 0x2e0a34bc0f715b2 0x1b743834b8388e6) (w 0x345e07684d29a2b 0x270a68cc3c707f9 0x1b6c5d44d1b8dba 0x34763358bbb0e1a)))))) (q (q (q (q (q (w 0x2fea68fc49d096d 0xa8c1d04bfb8c66 0x29941854d218706 0x349624784c69a47) (w 0x346a693c1f9115d 0x10fc2cb4d1b8db6 0x1b744e18bc11706 0x66c0d7866f0cce)) (q (w 0x34a61d0870d148a 0x1a245c186db0e11 0x2eec35185e09a57 0x13440c581029a5b) (w 0x11b42cd4d2f89ae 0x34ce35186f29a63 0x291a69ac3e30ae5 0x19ac5674a478bee))) (q (q (w 0x6844cb4d378bee 0x11b43008a589a73 0x19bc33389c29a77 0x34fe1e184bc9a7b) (w 0x18a26a0c2e50e29 0x7e41154d438492 0xf241694d458c1e 0x351e1e488ce85a7)) (q (w 0x29ca6a4cd330b91 0x12e26a5c63f03f2 0x13bc3674d4d8a4e 0xddc0c783a69a9f) (w 0x354e66c830e9aa3 0x35560728af11371 0x44a6abc0b90e35 0x33438a4d59817a)))) (q (q (q (w 0x35760898d5b817a 0x31e26afc6bf0be1 0x2dc08b4d61816e 0x359607289b89ac7) (w 0x359e07b83df1641 0x35a631c81e91301 0x35ae27086c11a5d 0x1ab42654d6d893a)) (q (w 0x16ac28d8ad09adf 0x14404e809f197e 0x32fe27e84810826 0x16626b8ccd90e6d) (w 0x1ab41874d738a6a 0x35d607b83df0996 0x44a6bbc31905f1 0x149c69f4d79844a))) (q (q (w 0x25ce10689729a7f 0x1b3a6bdc1ab0229 0xb3434c4d7d8646 0x32b665684c69aff) (w 0x3606047808b0b35 0x360e046808f0d25 0x341a6c2c13b02a5 0x11440b04d878ca6)) (q (w 0x2060db808088a3 0x362616b83150469 0x2026c5c6c30be1 0x7e42e840818386) (w 0x363e0f7871a9b1b 0x1e5e388879707a9 0x364629685750b2d 0x364e0a5814f0b39))))) (q (q (q (q (w 0x297a6cac5270dfd 0x32aa52fc3210596 0x11b42cb4cab8b62 0x1ce436d86ae9b2f) (w 0x15d42cc4d998f56 0x1aac2e5452d8a5a 0x2b1c24884ae9b37 0x1aa42e44d9d8b8e)) (q (w 0xbda6d0c4af1b3f 0x36961728da38176 0x2b9c3794da783f2 0x35e66bc830e9b53) (w 0x123435281330a49 0x36ae1c0870a8a4b 0x15dc2f086a30e0d 0xd6447a4dad87be))) (q (q (w 0x27c11c4daf86ce 0x18541694db1846a 0x36ce2a18ac085a7 0x36d62d785f70bc5) (w 0x36de173838b0625 0x172a6dcc62b0cfd 0x1c2a6ddc5af0bee 0x36f663587370af6)) (q (w 0x12da09dc5170275 0x149c37d4dbf877a 0x370e4f48cf29b83 0x2eea6e2c4fd1af9) (w 0x19d43844dc78da6 0x112425d4dc98706 0x372e1ef85e08893 0x36e63508db90d3d)))) (q (q (q (w 0x11726e6c291043d 0x1a6434f84470146 0x373e36987068147 0x131a6e8c0530471) (w 0x374e2bb8a450d4a 0x37561e383cd1301 0x2c2a6ebc46f0809 0x16bc56b4dd981ca)) (q (w 0x11bc2cd4ad78bf6 0x11bc0d7859c9bb7 0x36c66d88dd09bbb 0x27826e8c3d90979) (w 0x378617c8ddf85e2 0x1806300866b1b59 0x7f46d6c6431b75 0x379635d84d09bc7))) (q (q (w 0xfa26f3c6df13c1 0x7bc6ce43e98062 0x37a6318868c9b3b 0xa76321829d0d1d) (w 0x33926f5c6d10df9 0x12ba672c5770aea 0x195c37f4ded8792 0x22dc30088bc9bdf)) (q (w 0xf3410085cc9be3 0x35d61088d749be7 0x33f26fac9850221 0x94c1a04cfd81ee) (w 0x16bc2fd8bc89bef 0x1be43188ab69793 0xd46b84df98d62 0xf843324d718076))))))) (q (q (q (q (q (q (w 0x124c39187a50f62 0xc41f546658922 0xfb601883ec87d7 0x288a22fc03108bd) (w 0x39440b4dfb81be 0x37fe5f48a0a9bfb 0x306a58fc029163d 0x1afc2f94c1b8dba)) (q (w 0x29d61938a748be7 0x2d255bc5fb156d 0x88402d40b585d6 0x336e1dc8cda80b7) (w 0x352a3cbc3b50f2d 0x11646724d4b8c06 0x2ea622c8ba899cb 0x28d2576c48915d9))) (q (q (w 0x35c6754a3588b2 0x25ce013897299d7 0x34f25c1c4551705 0x11645e14d3d88b6) (w 0x37561da8dd49787 0x2f2a6b8c0231ae1 0x183c6224bcb8c36 0x380616f8bb2988b)) (q (w 0x318262dc45b18b5 0x11646194c6188b2 0x264e62589929867 0x3102625cc131941) (w 0x15dc6944c41876a 0x241622c89049943 0x34a601780310bdd 0x1b1a05ac0bd0169)))) (q (q (q (w 0xedc672445f88be 0x33363068ccc99cb 0x31825e5c1f51795 0xec6bd4c619816) (w 0x264e01389929c07 0x2412695c4551a55 0x4fc52849059822 0x381619386ce94a3)) (q (w 0xa7c54c4e078a02 0x8bc17481fb0562 0x1045458311150a 0x8441874e098422) (w 0x29945454e0b85be 0x383e05b8b009c1b 0x1e92376c6ed0365 0x1c6a708c0450e5a))) (q (q (w 0x452709c1f703ce 0xbc44cf4e158082 0xa1c04f8b3e9c2f 0x2cfe01583b10756) (w 0xcf2345c62d0d15 0x9b270cc6e9027e 0xb5c1d84e1b84a2 0x2ba41928cbe9c3b)) (q (w 0x38761918e1c9c3f 0x1c1a710cddf05fd 0xbfa711c70b050a 0xf246d04e25900e) (w 0x1a62714c6111c4f 0x227a715c69f088e 0x33942f0489f812a 0x2f2e1e48bca9c5b))))) (q (q (q (q (w 0xce2717c48d0959 0x1a0c2cb4395872a 0x38c636e85750e0e 0x16742cb81ab1751) (w 0x2ea2719c6830cde 0x2e6a71ac2b50542 0x33464d4e37817a 0x33b46ce82f69c73)) (q (w 0x366c17b4d9d819e 0x38f617882fa9c77 0x2bca71fc38b0615 0x27cc17f4e41807e) (w 0x1be422786fa93e7 0x391618e89b49c87 0x391e277850307d1 0x2302724c63f0ba1))) (q (q (w 0x20d2725c8c31776 0x2b6251dc1ad1476 0x28ec1d04e4d85be 0x393e3698a449477) (w 0x255644382b312a9 0x25ca728c6e5136d 0x2c643854e538152 0x3956020822e9633)) (q (w 0x38fa72bc0df0601 0x1afc2f54e3f85ce 0xbac078830e9cb3 0x39760b3885c9cb7) (w 0xc2a6a7c3251a9d 0xc3a72fc2df0702 0x174c10f4e618152 0x398e0718b02843f)))) (q (q (q (w 0x1ef2732c1f90459 0x130c2f24e678ce2 0x39ae10883109cd3 0x1c82736c1af0e49) (w 0x2af2737c0450e56 0x157437f4abd85e2 0x39ce070885c9ce3 0x217273ac5b303c5)) (q (w 0xbc45664e779cae 0x39ee2bb89ae9cf3 0x34c273ece130f55 0x1b9437e4e7f835a) (w 0x3a0e3528bf49d03 0x30ba742c11f05f1 0x5140a04c2f8296 0x3a260fc8e3a9d0f))) (q (q (w 0x1c6a745c1bf074d 0x52c2cc4da39b46 0x8445234e8d829e 0x3a4618b898a9d1f) (w 0xc3a749c31705f1 0x13bc2694e9592e6 0x3a661ef84c69d2f 0x1dae006876b0405)) (q (w 0x2a0274dc2cb066d 0x1c8c3d24e9d837e 0x2fbe5f784d29d3f 0x318a750c79306e1) (w 0xf2454d4c6388e6 0x21b472889e09d47 0xd6c1ac834312ca 0x3a9e12681e29d4b)))))) (q (q (q (q (q (w 0x166a754c56310b9 0x2592755c599086a 0x3ab64a2886d0ac6 0x21b2757c35910c9) (w 0xca45834eb186b2 0x3ad61de8d1e9d67 0x24f275bc60f0b95 0x278275cc91f05a6)) (q (w 0x29411d4ebb869e 0x28bc25b40a18142 0x3af61a689e0945f 0x290442e4ebf90b2) (w 0x3b0e2188bbe9d83 0x3b163df83bf179d 0x36bc437835b10b1 0x3b261ad800e9d8f))) (q (q (w 0x57c0b385210285 0x3b2e1ad88e282bf 0x23d24bac53512e9 0x3b364f08343192e) (w 0x238c767c3571415 0x6e63e181b89da3 0x1e9a50ac7c31429 0x1f0c16147a78f86)) (q (w 0x28363e18a0c8587 0x2b52160c7c30581 0x1f0c0404ad58f86 0x2cb63e18b2c8103) (w 0x248a3e1c7c3167d 0x222259fc6150bfa 0x2cfe59f887d0bf6 0x28ba769c527097d)))) (q (q (q (w 0xf0c7694ed58aae 0x5d408a4ed3816e 0x24a4504889a9daf 0xb401884d69137) (w 0x3b6e6e085989db3 0x45276ec34310e9 0x10c41de4edf81da 0x3b8e23b85969dc3)) (q (w 0x2ae2772cea9001d 0x3b45bd4ee78a4e 0x3ba632f825496f7 0x3afc1ac834310ad) (w 0x3b361798ecc9d7f 0x25fe10283dd12fd 0x300a775c37b13c1 0x138c5254eed8c42))) (q (q (w 0x7240dd87d29ddf 0x136c37184609de3 0x3bd658f84029de7 0x10a77bc35910b9) (w 0x2942021c40114ce 0x1b945df449f893e 0x2efe32b8bd094a3 0x1c1a1cec39d0b31)) (q (w 0x218a77cce2309b2 0x1b9437c4efb86b2 0x3bfe5c588b49dfb 0x1d0276ecedd10e5) (w 0x3b2445a47118e22 0x33d476688c68e83 0x3b360cd859899eb 0x2a92780c3cb0955))))) (q (q (q (q (w 0x2f32781c3c90916 0x3c0c5d885b10b66 0x2f360fc83c90b9a 0x232c3ff88d1119e) (w 0x3b7676e83430c26 0x205a782c6811bfd 0x11341ec4f0781c2 0x3840b38ac9089b)) (q (w 0x2f7c45e4ac98ac6 0x228c5ef88929e13 0xe1414f83a09e17 0x7a438d43858e42) (w 0x3c0c06080d31e1b 0xe14787c537155a 0x37742cc8f118af6 0x22e445987fb0a6e))) (q (q (w 0x3c4e45b861d034e 0x3c564f083471d51 0x1b741f1843319c5 0x374c5a485970db6) (w 0x2062671c577148a 0x2c8601280291642 0x3c5e1db8dd31205 0x34925dcc4571771)) (q (w 0x18842e54f198aee 0x14a43de4f1b8b62 0x2de278ec5991d56 0x1c34385829f0db6) (w 0x1c8278fc3a116fe 0x19da790c1930346 0x1f243f18549083a 0x1f260d28dda883b)))) (q (q (q (w 0x2caa06dc0a901b5 0x15dc4a84ddb8a6e 0x3c8e384870d0da6 0x3a792c34713c1) (w 0x15540b04f2786c2 0x218c5e6885e8aab 0x215442d87ef10c2 0xd1c75f88ae9e53)) (q (w 0xacc30c8ca09e57 0x166c1588be09e5b 0x1bea797c3a11d56 0xf7c26c4f318d62) (w 0xe847558f2f053e 0x3abc45e4f3388ae 0x3cd677d88ba9d5f 0x3cde01280290999))) (q (q (w 0x1aba79cc08b0dd9 0x131a79dccc90bb2 0xedc1dc89030aee 0x3cfe6c082309e7b) (w 0x2c527a0c5770f95 0x13ec4314f43873a 0xd6c4a84f4590da 0x3d2629a8f429e8f)) (q (w 0x15dc7a5c48f1d31 0x25441b088649e9b 0x1a8c38085e29e9f 0x37243388ba89ea3) (w 0x14dc42e4f538e12 0xd641b088c69eab 0x3d1e7a388bc9eaf 0x22ba3f2c3c10fc9)))))))) (q (q (q (q (q (q (q (w 0x26bc4324f099e12 0x37c44614f59927a 0x3d6e27787ca9be3 0x314a7a4c5771e91) (w 0x11942ce4c538aea 0x3d7e04a859a9ebb 0x2c5e2b18b170df5 0x3ca27b0c2a71e7d)) (q (w 0x3caa794c85f0c3a 0x159c5a44f2b828a 0x36041174f63891e 0x3d9e0ba84c89ecb) (w 0x4ca7b4c0e1162d 0x37c446041338dbe 0x28660278a189be3 0x2bd27b5c48d0971))) (q (q (w 0xac0954af581c2 0x3a0e74184c89edb 0x3dbe2f186a317e9 0x38ba466c3df1199) (w 0x1ca40224f71816e 0x3dd616e8a8a9ee7 0xbc426d813310e9 0xbfa099c2ff0d76)) (q (w 0x4ce1c081331eea 0x3dd639d82b118b9 0x3fc3a4874d19b2 0x116c33a83b70af6) (w 0x17941758a65004a 0x2a2c735897112de 0xfac0994f778422 0xf2450e413387de)))) (q (q (q (w 0x4cc35a82fe9ef3 0x38fc58088c88267 0x4cc7bdc8770422 0x46c08f83ef0a0a) (w 0x2cc47bb41338656 0x3df643e89270702 0x3dfe30383811eed 0x3df427689d5110a)) (q (w 0x13b447549d5820e 0x4ce09989d511ca 0x236c2b886df1b55 0x1ad435d82f109b6) (w 0x252c27683eb05fe 0x46c08f813311de 0x15dc70641338656 0x3c642ef870c9efb))) (q (q (w 0xe046d586a70616 0xbfa7c0c5771106 0x3df27c1c32b023e 0x3e160998f810702) (w 0x3e1e35787030bc5 0xcac08f8f851ef5 0x3e1610684d89ef7 0x1b74299870d0616)) (q (w 0x3e2679686a70db6 0x25041c08dab19c6 0x242c49a888911de 0xfbc7bd895d1042) (w 0x4cc26085770a0a 0x66c0d78e528267 0x29942cc830b061a 0x2a42564e5398fe))))) (q (q (q (q (w 0x1c5466c8493061a 0x2c7c68c4f7b98f6 0xe841148f029a33 0xff420085930b1e) (w 0x4c64d4f8b8792 0x834390872b008a 0x8ac118819b035e 0x17327c6c6130742)) (q (w 0x116c5bc4f8f87a6 0x299438686db1512 0x33641854b799b56 0x3e4e1a289e09f23) (w 0x136c7cac5711b55 0x1ad46ef83bf0dbe 0x46e08d8f978d76 0x1b7c5b3c20516cd))) (q (q (w 0xb7408d88d70616 0xcac7c182f10d6a 0x1ef208dc3810266 0x1b74671879f0a66) (w 0x291422b83e30db6 0xcae2608f171e32 0xc2c263897f0e19 0x174c195881688af)) (q (w 0x394c256497f87de 0xc3407d897299c7 0x25fc0994e538616 0xe0408d84c10a0a) (w 0x124c3a280d88237 0x4ce25587ab0032 0x3d7a3a2cbc307f9 0x46c47140918122)))) (q (q (q (w 0x22f45b2894a8237 0x230459f8bcc92ff 0x334c410890b126a 0x3e0e5b289229ebf) (w 0xe044bf8f5f116e 0x3d7e30a8bcc92ff 0x21ec40b8bcf12fd 0x3d345e788ee92ff)) (q (w 0x3d3647488eb11ca 0x140c723831f12fe 0x1c5208dc11b09de 0x3fc3a4874d1eea) (w 0xba417581770cea 0x2a2c7068e6b12e2 0x26b24b8c3810422 0x31e4185497f85e2))) (q (q (w 0x39ac4b78b58935b 0x2d6610886071c1a 0x1bb25b3cb671c7d 0x4fc2aa46ed8126) (w 0x31e621f85d08aab 0x26b27bac3cf1692 0x46c4804f998702 0x3e6e5e789528237)) (q (w 0x3dec3a5800301fd 0x37742de87370e42 0x23045e689229ef7 0x3ddc410890b126a) (w 0x14142608107179b 0x257430489269f3b 0x3e767ce8b319662 0x2cc47ce8f771281)))))) (q (q (q (q (q (w 0x2cc608385050982 0xcaa4eac9d51295 0x10cc2554f779efa 0x3ddc7be89409f3b) (w 0x2cc41f784ed13aa 0x2cc637289e093ab 0x1bec31885271985 0x330e76e86e51dfa)) (q (w 0x124c38e874701b1 0x2a9425581e903f6 0x3e2a3a3c3c91e06 0x1b446d587091672) (w 0x22cc3a385270df6 0x5140838cc30ff6 0x2ce64ea85050d86 0x149c15885bd12e5))) (q (q (w 0x1bec7c680c301ae 0x3b7437281f915c6 0x23dc48d87e90fce 0x41c59c88b7101a) (w 0x1b4c6418d3c9673 0x2ce659c87409dbb 0x1a8c1dd8c131955 0x35c29985291f3f)) (q (w 0x2b8c78185cd0186 0x3e2a7d0c1f90792 0x29940768571194e 0x2ce27d1c30b0622) (w 0x16541d04b398c26 0x3e9620083fd044e 0x2ce640b8b391229 0xfbc2e9832b0f95)))) (q (q (q (w 0x3a7e74f83e29f4f 0x2de27d4c4ed1f4d 0x3cbc1068fab835e 0x1b6c36e87e706fe) (w 0x25142bb8dab1e5a 0x205447f892b127a 0xfbc2768fa91176 0x238c4ea85d31672)) (q (w 0x2ce63698daa93ab 0xe0408d8e5713a9 0x32824eac87b11c6 0x28244ad861b0566) (w 0x20844858935114e 0x3e0c1c0835719a6 0x2302410c381136a 0x24d645b8cd3136a))) (q (q (w 0x24d441086e51715 0x13bc72b83810f96 0x2f3c4af48218a06 0x24d61c0835b16ca) (w 0xe0449a8e4f118d 0x38f467949359e8e 0x208472b89349717 0x46c7a68e4709de)) (q (w 0x2754723850309de 0x26da08dc90110f6 0x208627c81231592 0x235c49ac6e50df5) (w 0x1bea4eac8bd0686 0x15dc6d58ac98da2 0x46c271856313aa 0x46c07088210602))))) (q (q (q (q (w 0x3d1e2718f4693ab 0x8345bc81af1e65 0x1c347c1cf2d1e9b 0x24ec72f837f098e) (w 0x1b6c36e8f1716b2 0x15dc6d586a50da6 0x3a941c082df1512 0x3a967a384e309f6)) (q (w 0x15dc7528b39118d 0xd2446b4ea59e8e 0x138c4a88b011e8f 0x3e0c1854fa981c2) (w 0x1c3449d86db0dba 0x393c5228dd314ca 0x3c5c5ac8f3706fe 0x2c027c1c5770702))) (q (q (w 0x25941a489e101c2 0x138c7528fa91f06 0x15dc59c4ea589f6 0x3e0e442888f1673) (w 0x46c27189d51d4a 0x24d446c49d591c6 0x208418088bf0686 0x23b408d80e10ac6)) (q (w 0xd2446c482193aa 0x25641ad88bf19a2 0x46c4ea88ed1042 0x20861ac8f288237) (w 0x208445d8f1310a9 0x3cd2410ceaf09da 0x130428283ef1eee 0x2312410c3811042)))) (q (q (q (w 0x26ba410c8211d62 0x2c0446a88cb1e22 0xe841588c3f068e 0x9c18849d5834e) (w 0x27544104ea5804a 0x2ab440b48218702 0x217430e8821016e 0x3e42410c3811d4a)) (q (w 0x312406980c112e6 0x1c9439b87b908ee 0x14dc4d7859d0af6 0x3a9441088f7123a) (w 0x2dfc1d082b1053e 0xe0442e81a7187e 0x2c94384482189da 0x11dc331843313ab))) (q (q (w 0x1c9432d87b90d36 0xa942bd84651146 0x167414b82b1053e 0x2dfc4a683a11eb2) (w 0x21941f78537034e 0x14144978819127a 0x208608d83811042 0x36ac36d86dd1e5d)) (q (w 0x69c758c38116fe 0x3ddc47f892b10c6 0x13042bb850507de 0x208608d83811042) (w 0x3a161788e851601 0x1d1a410c8211229 0x3d3c276885f0c3a 0x218c43785351e92))))))) (q (q (q (q (q (q (w 0x3c4608387ef10b6 0x13b4494861d1e1d 0x15ec2bb838512a2 0x251c48b882b135e) (w 0x30fc1d083610562 0x3b1c7888381034e 0x25941b0886c9d8f 0x208608d88211d8e)) (q (w 0x21a2436c19b1cd9 0x217c1c08cd3179e 0x391c28184ef10ca 0x39ee73d87ca9cdb) (w 0x24746698bcf1281 0x39b41c08e7b127a 0x2084723850309de 0x3a1443a48218236))) (q (q (w 0x39b61ac8873068e 0x214273dc0b71c79 0x208608d88211cda 0x39b635689730615) (w 0x3b1e06983cb1401 0x2ab425580c11cd9 0x16742bd846f0792 0x14dc47088e70b32)) (q (w 0x39b647488e51d8e 0x1b7418584671f09 0x1c342cb8d970db6 0x3b1e3858e0d14ca) (w 0x101435682250615 0x164c1e48f030956 0x239430e8e6d1d8e 0x23a442c853711c2)))) (q (q (q (w 0x654729459391e6 0x2994256801b034a 0x15dc2478b490b32 0x239c2c984ed11d6) (w 0x23a442c853711c2 0x2b7c2498e128b27 0x39b629b80d5185e 0x16742378f0f0e41)) (q (w 0x14dc40188e111ce 0x3b1e30e88e910b2 0x1c847368e851161 0x23844738ec7034a) (w 0x23cc47488591006 0xe2c46483910726 0x399c3834e6d8b26 0x346c6358bb91836))) (q (q (w 0x12b421981a5028e 0x2d2478c85990b2e 0x13b44758577091e 0xe4c1c88e6d11ca) (w 0x200c47088e70b26 0x164e47488590a6e 0x23a2473c31f1c79 0xc7c17c4e679bb6)) (q (w 0xe2c4648e6d85e2 0x2f5c4f488c89d8f 0x399c4588ec7063e 0x21642c984ef11d6) (w 0x164e08d882110ee 0x149c255848d12fd 0x2362410c6e50df6 0x22fc1e48821068e))))) (q (q (q (q (w 0x25c44a986c306b2 0x24cc26089210c3a 0x20744ab893f120e 0x2076282810711da) (w 0xe042478a6508ad 0xac40d183a088af 0x3044b98f989043 0xe0441080b701a6)) (q (w 0xb9c37288d89243 0x326c2938e530df6 0xd844ac89211582 0x24cc4838359117e) (w 0x60c47683811042 0x2d644a984570b02 0x256440e84ed1292 0x219c49f895706c2))) (q (q (w 0x23b444383810236 0x3a1446c41838b26 0xbc45284457996e 0x221c22b8f9a903b) (w 0x60c7238359117e 0x46c2c988ed10ce 0x1b747a6830a8307 0x2914532870d0db6)) (q (w 0x115e796837f1ba6 0x217c1c0857719a6 0x1fbc430885b10ca 0x1c322c9cf4510a2) (w 0x1b7478b84c71e66 0x2dfc6d586a50db6 0x69c3e585770702 0x13e408d84a10b26)))) (q (q (q (w 0x346a3f7c18309c6 0xe843e48eab04f2 0x36ac353830b06fe 0x21f42bb8381034e) (w 0x21fc43c87f3110a 0x128408d85930fde 0x46e0c184f909c6 0x238a0c1c21115ad)) (q (w 0x379208dc9010236 0x324432845938d6a 0x289c50e83cf0fdf 0x13644368b7e90c3) (w 0x22cc6e0874691b3 0xe0475281071986 0x15ec75848ed8c26 0x35c158839f12e6))) (q (q (w 0x7e45718f8d0186 0x23dc48d88b70fce 0x2a3a483c3811d4a 0x3e8c3848fa5040a) (w 0x1adc36883c90e8e 0x241c66188ed1166 0x41c2608bcd0d86 0x205c30983811d4a)) (q (w 0x8143538b4091db 0x246e3618311061a 0x29943868b730615 0x246c07684290ae2) (w 0x23b43df86c307ce 0xe0408d81071efe 0x1d0443d89150982 0x3ddc7bf894a91db)))))) (q (q (q (q (q (w 0xe0408383ef1f4e 0xe047528fa09243 0x2526141830a9267 0x15dc5228f7d1f11) (w 0x24cc45e88b90e8e 0x41c4908613120e 0xe044768ea51e2e 0x1b6c36e8f4c920f)) (q (w 0x3df479687e70e1a 0x15dc1bf8dd3148a 0x3c5c495893d1176 0x23b448383811d4a) (w 0x63c15883a0920f 0x241e48389149243 0x2f1c26c886d1a61 0x3d8c38682830a66))) (q (q (w 0x36ac36d86dd0fce 0x21cc2bb8f810656 0x21e43f98883110a 0xe04476890710fe) (w 0x241e3688dc091db 0xc3466c86ad1e01 0x3a946ee8f7b0e6e 0xac41138ef49257)) (q (w 0x24ce2c8858f0742 0x1adc3688f9509a1 0x1d1c29386fb1e62 0x3dfc48583eb1246) (w 0x184c1c08ea50982 0x248e1db8f8a8e8f 0x24aa4a9cde71b55 0x116410682091266)))) (q (q (q (w 0x248c2bd8381135a 0x37c1c08abd12a6 0x184c08384c11efe 0x15c407684d49247) (w 0x2af446789531436 0xbcc3a386c31246 0x3b448d44d5820e 0x236c1028b9e8e8f)) (q (w 0x1c3436f830b0cc6 0x246e1c08dab14ca 0x3b417f86b5166d 0x13047bf88db1436) (w 0xf9c3a384289247 0x246c2b889230853 0xe0408d84d5157a 0x13047bf88ed01be))) (q (q (w 0x33a46d544d5820e 0x236a48dc381162a 0x112491c95f0692 0xc32495c22f18ba) (w 0xbfc16e86bb163a 0x246c49185710d86 0x41c7bf84d5157a 0x23b406f83810236)) (q (w 0x18846ea44d58982 0xbac6cd87090b9a 0x246e35386ab05d2 0x3e3a26ac4d5102d) (w 0x135448a493383f6 0x149c436859889ab 0x18c432686fd0f62 0x1bac3358a2710c2))))) (q (q (q (q (w 0x1b6c3808e2c92a7 0x6bc15583a08e03 0x3d4c338886112af 0xf3c38087091776) (w 0x17e42ba8a1d0792 0x135443d47018b5e 0x2f1c29988d889ab 0x834309893319c6)) (q (w 0x1b6c36e830b08b6 0x299438686a30d4a 0x3a9478b870b1c1a 0x135448a8f410702) (w 0x2f7c58088d490c3 0x23b406f8861127a 0xfa4587486189aa 0x1a9c1f7870d0616))) (q (q (w 0x3e046d588890656 0x218444188850aee 0x135642e838109aa 0x11dc1e784371981) (w 0x1ee458f86131f16 0x15ec2bb87251efe 0x26bc61f859d053e 0x2dfc75288210742)) (q (w 0xe040d381070a6e 0x218648a881709aa 0x1cc69587850575 0x33741854785812a) (w 0x236613c827d1113 0x16741ae857b0f0a 0x14dc1d089af0a5a 0x21e43f988830702)))) (q (q (q (w 0x13540d3886110fe 0x8444ec44d591c6 0x23b61ee8d1690c3 0xc024bfcf7105fd) (w 0x276606f89ad863e 0x3b12528c31f0d99 0x2a3e26a838116ca 0x2f3a58ec66b0e19)) (q (w 0x26f44604b3787d2 0x229c504895a9683 0x37c18f82fa914f 0x27664ec88b496e7) (w 0x36a547c4d5151e 0xefc2f540db8412 0x2eec3538a8a979b 0x2a3e547885c97af))) (q (q (w 0xe0470689cf1681 0x2be445e4b4186b2 0xd645a089cf0aee 0x135626a811b151e) (w 0x3fa547c0c31735 0x1aba57cc48f0926 0x135443d4b419a36 0x2e6e5f983a089ab)) (q (w 0x1c2c3378c391a35 0x1b7469e4bdf8e1a 0x1c22648c70d0e16 0x238a661cd3d1a36) (w 0x19ac7b744d589aa 0x13545258ef699a7 0x3dfa671cec90236 0x1352674c38116b2)))))))))) (q (q (q (q (q (w 0x1bea68bc11b1ed2 0x37763728d2b9d52 0x3c8a68bcd171ded 0x3cb472f84c71e9a) (w 0x1a9436d86dd01fa 0x25442bb8dab0fd2 0xd6c48b882b1276 0x41c51c838119d2)) (q (w 0x28e66718d171f06 0x3c523f7c4370fdd 0x22d407184b919a2 0x135451c811b093a) (w 0x22b41a4889299c7 0x28a41f387469127 0xe0470b89230892 0x38c24e810719d2))) (q (q (w 0x246a3a3c8b510ba 0x3c9c3a3491b8446 0x135451c811b122a 0x115a3a3c87b19c6) (w 0x22cc45c88bd0aee 0x3c7a22bc3810ff6 0x235c4688b5306fe 0x21740d383471042)) (q (w 0x248c0718b169247 0x33a422b8ea519a2 0x28e426a811b020e 0x1c9222bc3810e8e) (w 0x19dc26c87e308d6 0x115c48a446b9706 0xa0c2ef846a88af 0xdfc263870d0b36)))) (q (q (q (w 0x1a9436d86dd0616 0x15dc1c08dab0d4e 0x115e22b887a9247 0x231c58bcb391179) (w 0x254470b8f469673 0x248c7968faa96a7 0x2a2449d837f041a 0x1a9c3698f170616)) (q (w 0x338e1c085771b56 0x25445a9836110b9 0x2ce40838ce919c6 0x23146688cf29673) (w 0x115c7c18b3912ca 0x115e26a8a390e8e 0x239a3a3c0e31359 0x22d2462c8b501c6))) (q (q (w 0x239e57a86bb16e6 0x239c1a3874710a9 0x46c68b88c513c2 0xf0208dc45709aa) (w 0x1b4c60848c5905a 0x46c76448e7922e 0x276622b89d9135b 0xc7c51cce3d13c1)) (q (w 0x231c437834701c6 0x38c18f8b8a95eb 0x276457a836110aa 0x46c22b84d5135a) (w 0x2874477411b91c6 0x135667c870a88af 0x1fa228cc4950a31 0x15dc6cb48ef9632))))) (q (q (q (q (w 0x18241ef8cac935b 0x46e08d890093b3 0xe043038b5912e1 0x2bd61c08bd692e3) (w 0xf943908a6f15e5 0x1c543d18213042a 0x3fc3a4874d0e96 0xaec3c38bc69633)) (q (w 0x36ac69883a10db6 0x1a42bd819b0b7a 0xe047528b1900e2 0xed41dd85cc8337) (w 0x41c308819b0577 0x1c3258cc2590442 0x23e259cc45b08b2 0xbdc06b80c31632))) (q (q (w 0x339c27684c105be 0x2c661c08b391cbe 0xe0459c86110335 0x2d4e17a8c0a8337) (w 0x66c06184931bd9 0x964110810716a6 0x80447c8e5f19ce 0x1304768811b1632)) (q (w 0x29c20cdc91509da 0x248c195837f035e 0x2a2406b8a718f96 0x2ce478b83ef05be) (w 0x8045384b198702 0x3c5c59c8b19143e 0xfbc1c082df1512 0x2f1a0cdc19b0a0a)))) (q (q (w 0x1a42de8dbd0db6 0x1c543a680ff00e2 0x322a034c7230e3a 0x66c4714a718186) (w 0x6c4ea419b902e 0x1d0c39d80d90506 0x2a407f87490e9a 0xa0c39d40d99672)) (q (w 0x1a9457c87090e9a 0x36659c80d9095a 0x26623a1c31b1319 0x3d54256499981be) (w 0xb7435682fb016e 0x9d58636 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(6,14942159955973048942596),(7,2064508),(33,653663775507530689626870317060),(34,9740205143287027277828),(35,9740205152083120300036),(37,8154023897059201384501),(40,92369178460297),(41,109961364504713),(45,66498742336049359281422377),(52,132043849290476766574474079305254983221252),(54,544757697216952384430357291049),(57,14942214005766452543494),(59,8855234388183685071007),(64,869290396399935622),(72,53332622581777),(80,941353488532947089),(81,8892402623398043582625),(90,46730989215763),(108,1025951350390934560709784213927565534383177734),(109,13958232696298328957006146992294903812),(119,382823562593116179),(121,184661330094096389),(127,10256777031044749778962),(128,414377898519330841),(129,10604445847),(130,14362566807),(141,123158188589209),(142,109961968525449),(153,9683474304112140962973120762726187198921228615701),(157,10404391531424638001170),(173,1085497264380551230),(174,8892393605752958591133),(175,6862909458232288379020),(193,56630687899689),(195,122610177753243),(205,614085967338288832258081824821),(220,1013405584475791494),(226,1080966173539827765),(232,1008911880453062808),(234,4169450606599229276177),(242,468400752545832995),(268,10847144907794660253730),(270,11678318759),(271,11678310503),(281,7121258459103539544200),(288,184663529318678545),(291,499956736397221924),(299,128655344099495),(324,1085497268273725648),(325,3959808041),(327,16040427691),(329,131957436268711),(334,508967238012100653),(349,6979870756),(352,58337570675921678262050950),(353,1085464828586475654),(355,8892159402078050238600),(361,382846104058011673),(374,549493036313698323),(375,11031657420266587078702),(382,116010826244244),(405,3763572688035064119358),(411,3570132465858263811203232050970677),(412,104466155389082),(415,8892402629996791275696),(447,53332152950815),(450,980472087565765057750176497670),(451,1062962223813861533),(452,3959676953),(455,3959676951),(458,869297544165146778),(459,837765198806908986),(462,436900847075991615),(465,563012082002993172),(473,67),(478,1613958),(479,199),(480,1728646),(490,11953868503918762827780),(492,13691846853),(493,14228750533),(496,179226167279687),(497,179227241021511),(498,179227241136199),(500,14362935495),(501,15436677319),(502,15436792007),(515,68727664943196),(526,67793143081153682580200889057141964828),(527,14942340130748496445506),(528,72846082666534654119772313),(529,1679494),(532,8523395679932774948926),(533,1794182),(534,1925254),(536,128657491853447),(545,972894081235075208),(546,130857387614374),(548,972894631594885268),(550,13423386765),(552,6346400623618463793296),(555,8486367031559866286116),(558,1008921229187940496),(559,16711876807),(560,123160269373598),(561,131957436268718),(565,151102985252886795056965713345359145844742),(570,12396644407632368042000),(571,12396716465226405969936),(572,18611139252880031170941630281695674372),(577,74960522070064161944240280),(580,7),(581,3837337145231112699925),(589,14647120165776485146642),(591,8191345281055881388189),(595,468421096061042709),(617,999917878962077846),(618,534855084482621869633514749975),(620,277332120402588647808542720046),(652,4501428942933745917978),(654,1825580282690812405835944039596036),(655,995415926924337330),(658,9224362949179656003646),(662,53332421115933),(674,2150173130585465956269840052797468),(682,9335038892430503157908),(691,29319919527919614859747397),(693,1071983719337214118),(694,8389533788),(695,4169450606599229481008),(697,53332421566534),(705,12913153249393756520478),(708,138005420974249),(709,122610177982622),(713,999917878962077875),(724,8892344075504718520480),(734,53332488216599),(756,65288783381669163500552242),(761,1121527164602728614),(768,508963389251969097),(818,84566139638681152807645978325592464899312247187226628),(820,4169450608248966471721),(827,13503521126143666995246),(830,9187491964736656031880),(831,131407344877742),(837,1067482317055287474),(843,51682885484569),(886,1947311891812675323878802223988742),(896,1382810916090266443688176897760246086850871302),(904,10219793473103403728900),(905,14352044320389790793794),(906,14499438098204019703812),(907,118779396932024072482635780),(908,7084310916763327463488),(909,14647012050793696116740),(910,14794586003383372529668),(911,14794766178158820032578),(912,14610172612439680614406),(913,15089733908562725355524),(914,15089787958356128956422),(917,3252489),(918,3350793),(920,3219725),(921,3837125451857222836232),(922,14351918195407746891782),(923,14462598659850004201478),(924,14757800630218742456338),(925,14794640053176776130566),(926,15052948535398095282194),(927,149741523498488979248837703033949887004678),(928,16912908353),(929,815249400431616153),(930,17614380554937997392819078959513059334),(931,136903493329049),(933,3252503),(935,3350807),(936,3219739),(937,14610226646838981910546),(939,3350811),(940,6789194545578533593127),(944,3318049),(945,3350817),(947,3252517),(948,3285285),(949,1338767792904755849467804898082820),(950,3350821),(952,3252519),(954,3350823),(955,3186987),(956,3219755),(957,3285291),(959,3350827),(962,1081708657240842408909512538388567377762828294),(963,3350833),(965,3219773),(969,3350845),(970,79),(971,207996898847158477818741964804),(972,3219781),(973,3252549),(974,3285317),(976,3252551),(977,3285319),(979,1085473624947933318),(980,4612122914324044087316),(981,14610298737421724516418),(982,67077793472574),(983,3187039),(984,15053020595190753755202),(989,3219805),(990,14499618272979467206722),(991,1884262),(993,869295893890916489),(996,436900845800628241),(997,1753174),(1001,95668115996806),(1007,6899861500321755955334),(1010,120960574455942),(1011,4161183782),(1012,4161183766),(1015,2515296122368746757361809918279724),(1016,68010268698585251703890069),(1024,486445940065509412),(1027,990909029164671124),(1029,64382089016960940734840968),(1033,1130522268021661844),(1035,1736788),(1038,1139545958205792390),(1039,8389492828),(1040,292768063391244305),(1054,4464598501331610968100),(1057,563017030879158357),(1070,1277980),(1072,60480119693353),(1078,123616244075262640916799494),(1085,1376296),(1088,47832111562777),(1092,7382482982),(1097,1135009372222005292),(1100,9999654948),(1101,9224457514324456964140),(1102,139102986346517),(1103,468418894219214865),(1107,9335178527655229964332),(1114,1474612),(1122,16913162364),(1126,3837386685927666556936),(1129,68726725288021),(1132,4161151023),(1137,1572928),(1139,16911982642),(1142,999917878961037335),(1143,74356907868128913564090421),(1148,1638472),(1149,1067470223769706644),(1150,67075712704547),(1152,1835104),(1154,20272877111327036847822922295124475908),(1155,16979550301),(1156,88521223381088),(1158,135802438246554),(1160,12950091770787864870978),(1162,2031736),(1164,14647012061241271173124),(1165,17281789555208946310440912564728946694),(1168,725115278295638033),(1169,29319661210440642129559558),(1173,653663775470538107444107870224),(1174,954858789118541908),(1176,1582186419313723367543556622385158),(1177,468428243020881925),(1178,16980345019),(1179,7969885235041178214486),(1188,61027056500783),(1193,12706386498516597540474784843239859353428738797636444347465734),(1194,8855446054062535483441),(1195,436884902143959057),(1203,16577396917),(1204,508960089374457885),(1205,51682885484566),(1206,508963939410526255),(1207,6644285478),(1208,299612622224906452037812813830),(1209,193138594917351635189179219972),(1210,563003285440184393),(1211,1121531561642467497),(1212,549493036313624595),(1213,1582186420220897410657437207363590),(1214,2271823009066154195719340926566406),(1215,950359039123619925),(1216,2150158270771006118228631549427716),(1217,17614096571487847244258669243318452228),(1218,12148162581),(1219,163421989087109479419942584324),(1220,869299193835290793),(1221,959367887847833753),(1222,828761849185149081),(1223,1121531561441239193),(1224,101166882299943),(1225,18777536198219676280431294076728623120),(1226,8191322758108935512214),(1227,563003286043754525),(1228,99517144998041),(1229,117110136447129),(1230,495453140527923222),(1231,117110136520861),(1232,193140408490553001469529890820),(1233,8892199942721033724057),(1234,136905708019865),(1235,51682885648409),(1236,1139548160517644445),(1237,53332488675360),(1238,508960090381541449),(1239,436900846606229533),(1240,117110337872025),(1241,9076770979996407218326),(1242,16711999672),(1243,139104999874717),(1244,8302007727800892760212),(1245,972894631594459205),(1246,16711999704),(1247,16711614643),(1248,51682885672985),(1249,2150158270771006118235229424582662),(1250,8188051515),(1251,136903627808952),(1252,122610177507483),(1253,136903694753973),(1254,136903694655657),(1255,136903694655641),(1256,1085498366040219817),(1257,869294245227577480),(1258,54710129039704545003479091),(1259,833265447134036008),(1260,3800452665382795550758),(1261,8117540287062857916569),(1262,16845832373),(1263,139102986371253),(1264,1523770),(1265,1121520015763742889),(1266,8892344072204908544136),(1267,136902688047257),(1268,12550865077),(1269,106115422920873),(1270,7121258456903374553112),(1271,833258850064269364),(1272,102816485286041),(1273,1139540462862246036),(1274,7121222428107295891592),(1275,869289847181066376),(1276,797230050293841964),(1277,136903694753945),(1278,1966192),(1279,27204003916433218269806615),(1280,436895897662758932),(1281,127008023060646),(1282,47834460618772),(1283,68010047216041584393093256),(1284,139105000104109),(1285,1409068),(1286,7121271967702794297488),(1287,101166412267655),(1288,136905171460262),(1289,869294245496037512),(1290,869299743993495686),(1291,255045572327589054522597621764),(1292,972888031773270150),(1293,483350),(1294,66527366250532),(1295,3557064724),(1296,8781690625512124498057),(1297,1245208),(1298,67103352950441143751065734),(1299,66527702081572),(1300,8523368657784919367830),(1301,959366238378991769),(1302,136904298659993),(1303,76473782453572829649191112),(1304,1085468676877262984),(1305,1139543210835943593),(1306,262472003526792244405626601478),(1307,139104395952301),(1308,101167217672250),(1309,76168968148188647481917488),(1310,10470006837),(1311,136901345820841),(1312,139104999973021),(1313,136902687924377),(1314,67076719566910),(1315,7584145446),(1316,68010047053911997807755400),(1317,9335025397028340605081),(1318,563003285440069652),(1319,1135009369000779821),(1320,1121531561642467481),(1321,954862638751514776),(1322,9335065932719427125272),(1323,8523395679382683590806),(1324,508966138500931664),(1325,7047484995257253568648),(1326,68009493651589786521206920),(1327,1013416030641660057),(1328,136902688120985),(1329,1076461477756739720),(1330,6308741171),(1331,468414498119122961),(1332,51682885672982),(1333,15034212507),(1334,61030076842052),(1335,35738288791561),(1336,46733808017427),(1337,59380608065572),(1338,1121506819946389657),(1339,905329639786094745),(1340,1085478024068276377),(1341,130857387614409),(1342,9334975845334053494932),(1343,1139531116543770772),(1344,7121298991500185829529),(1345,869299193029795985),(1346,463910896545333256),(1347,56628070391844),(1348,409607),(1349,56629009989673),(1350,4169401049959085973529),(1351,50583239565331),(1352,67627213717540),(1353,328785314464317460),(1354,3837138964855463813125),(1355,1085497266528592041),(1356,193138595101796555179694358532),(1357,382851052867067929),(1358,1121531562246447257),(1359,328785314934104084),(1360,136905708282057),(1361,3578997135614385790996),(1362,50583239729172),(1363,47834460659732),(1364,16711868617),(1365,468421095054409748),(1366,436895897998303252),(1367,436895897998499869),(1368,508966137225617444),(1369,3579096243393221804052),(1370,1062971021853065389),(1371,59380540809289),(1372,508960090381426720),(1373,3579051196402905620505),(1374,102816485187737),(1375,106115020243113),(1376,50583374045204),(1377,16846364856),(1378,96768366002185),(1379,153825742405334092676031109087219173867524),(1380,16980344955),(1381,544758000333760900841534439432),(1382,959367887847833757),(1383,60480119693382),(1384,72845935074565467380719792),(1385,436899746758762521),(1386,869292046472691846),(1387,56630687899686),(1388,47832916967449),(1389,3837386691973973614627),(1390,136904298913976),(1391,414377898519330836),(1392,4169432588350818648072),(1393,3557105684),(1394,1085473625820471456),(1395,67626139820052),(1396,136904298799288),(1397,563003285440184340),(1398,1697253593662491852804),(1399,382835107532316680),(1400,14161453204),(1401,3837359656632313847816),(1402,62129319714857),(1403,1112510068736827588),(1404,10256772556582583205911),(1405,3557081110),(1406,139104999932013),(1407,508935898172563464),(1408,12550840468),(1409,106115020169364),(1410,614085967448973804700899147924),(1411,136904701575352),(1412,869299194036592809),(1413,136901345747092),(1414,1139548160853246157),(1415,127006881472551),(1416,713079154663467799570886598672),(1417,4169459615997977026599),(1418,8389378110),(1419,7896017180206601609268),(1421,118781131232248614313640002),(1422,62129319952446),(1423,3763523139640452431888),(1424,14361993223),(1425,109407246131222),(1426,67626139820100),(1427,468399103009906696),(1428,4169450606598088400937),(1429,414379000178581533),(1430,869292046204256390),(1431,900812293511520361),(1432,16980598842),(1433,56628070424617),(1434,193138594917351632440735694852),(1435,1121523315171197096),(1436,647230),(1437,995414278663643334),(1438,9076793500193768792262),(1439,126457260343401),(1440,16284706299094337034333824003432644614),(1441,12818817118),(1442,10469515323),(1443,549499083426406450),(1444,50583374045252),(1445,972891882211819529),(1446,414377900465627161),(1447,414379000178581529),(1448,869291496448458905),(1450,8301940138067320078360),(1451,12483526721),(1453,936859236700323909),(1454,23576488718437918248665092),(1455,16846364888),(1456,1085473625417818272),(1457,135255433724015),(1458,56629010014249),(1459,1108012510113939515),(1460,9999654953),(1461,96768365756455),(1462,1582191371074175674986433171587076),(1463,2251510887994791519974630409420804),(1464,1108012515215065199),(1466,46732801286169),(1467,999920077515260000),(1468,277329399876606008542481334288),(1469,972895723387936791),(1470,7969714099905477402633),(1471,508942496181854240),(1472,4169401045560502591513),(1473,2292174757820739162940200003551238),(1474,1237051),(1475,2271882438953342449537452890783750),(1476,508953492036362276),(1478,16711950551),(1479,12349513749),(1480,34088216289321),(1481,85233771567625013398036498),(1482,16845807764),(1483,139102986346644),(1484,973055026870041147377426382884),(1485,4169401061503622692896),(1486,16711868600),(1487,1071983719337238694),(1488,138004683088038),(1489,3837107435809445978117),(1490,4169292949822187536409),(1491,436871705521192977),(1492,262472608284849956899566780422),(1493,16980345051),(1494,240183944110082217846822346772),(1495,468421095389954068),(1496,382846103252664340),(1497,382835108740366361),(1498,6912786473),(1499,218259903807559),(1500,30830265051100522454581254),(1501,67077793439806),(1502,136903627710648),(1503,76473634969703778600140973),(1504,153825576535818068200833542486939473788934),(1505,262472608284872478747336753158),(1506,1013431976714305617),(1507,123314344747336099095494722),(1508,56630553681956),(1509,508953492036362281),(1510,16510730471),(1511,136904701427880),(1512,1108017465433841862),(1513,62129319714875),(1514,62129319690299),(1516,436884902143983641),(1517,1008892082800304153),(1518,486445940937695273),(1519,18777313066951910854105047321802833926),(1520,2271892346101135253292025345753104),(1521,59380540547113),(1522,905332385880088645),(1523,1677885447),(1524,139104127131760),(1525,62129588469808),(1526,53332421550100),(1527,67103352950434535405985812),(1528,62129588469796),(1529,4169401061503421259808),(1530,67077793439838),(1531,869295894964731967),(1532,3837364157481753059367),(1533,14610330273065281896514),(1534,65289410742128096308297865),(1535,468400752277348360),(1536,468400752277266437),(1537,277332120402588647808542720049),(1538,98531291685284252786163750),(1539,67077793103919),(1540,7583785007),(1541,5704802324),(1542,36876074803851928086536213),(1543,6510043167),(1545,999503),(1546,1926992330709070757955680631570436),(1547,1947304459941199242945950717706246),(1548,8187551775),(1549,53332421550106),(1550,52232909922324),(1551,427859558866821140),(1552,427877700808679444),(1553,12080128059),(1554,50583642480708),(1555,14462679751585358856222),(1556,98961750958101),(1557,105784551419031454325391380),(1558,10883876259756947587076),(1559,46734747377693),(1560,436899746557763616),(1561,20604981281222445425494349635869868038),(1562,2515281263158786803703400460992540),(1563,46734747738132),(1564,508960090515742797),(1565,3615787041520936583203),(1566,973052910733325468065098907668),(1567,6510207008),(1568,166075409153982030377393622755871522078724),(1569,11695532999000167858180),(1570,508944695272267817),(1571,184665178586120197),(1572,46734680629268),(1573,2474733778134237263694490285244422),(1574,9150449851205470584980),(1575,2147688455),(1576,468430990793293859),(1577,53332421550112),(1578,8187830331),(1579,3837251552646923583513),(1580,67074370445359),(1581,153826074712310752356334116195437035700228),(1582,468400752277372933),(1583,168797668211071234014984479319514989953044),(1584,307041169819196846699693965332),(1585,508960090381066257),(1586,283744370790965268),(1587,436883800551792660),(1588,59380607557667),(1589,1765453939110707206),(1590,193138595692164431928665178116),(1591,8052374124126931631161220175904774),(1592,144294679113638350865364395617479913684996),(1593,66498742336053757865033852),(1594,17614096571487847502423012084151386128),(1595,8117346603139205333137),(1596,468425493705162788),(1597,6174711875),(1598,31433584114150981452881941),(1599,6510313551),(1600,563017031214661709),(1601,563017031214604365),(1602,53328394526728),(1603,67077390450735),(1604,58830851776553),(1606,8188182587),(1607,8892344074404871348384),(1608,279802861439459256778939826182),(1609,122105640140007374858846224),(1610,549471593488007194),(1611,105565196886075),(1612,67074169061402),(1613,468421093242339333),(1614,17594266624020),(1615,67072289873940),(1616,18777455051247381114420105567959121926),(1617,3837206520499141795848),(1618,40046908306449711013435598026268213301),(1619,9076798001593969721415),(1620,2150158272886626212480041504374800),(1621,245139331487481008941919420420),(1623,66498447125093785481150608),(1624,59380809400388),(1625,14966300734),(1626,56628808663081),(1627,6912696361),(1628,6510272571),(1629,563017031214702677),(1630,549500184615862322),(1631,75264524615074624495222936),(1632,486445940535369796),(1633,18777171050467883509445897014997024774),(1634,563007134602993705),(1635,75264745971508706415280280),(1636,67077592064087),(1637,468430989316923400),(1638,563012082338537545),(1639,9261373532570816012486),(1640,117110539198617),(1641,508963939410493478),(1642,47832916869145),(1643,9777152703221035737092),(1644,1769950940862922756),(1645,262469585527588075253608267780),(1646,7382482995),(1647,184665178854596613),(1648,34156250072247176593457220),(1650,3911146645022183063623),(1651,4362510358),(1653,382835108740145157),(1654,29140413743109),(1655,215510050996295),(1656,136901748498601),(1657,12483272769),(1658,1135012671697354817),(1659,1744450649112204177523799582883844),(1661,139104999973077),(1662,436896994557108244),(1663,153824911901540238392103666090521324027908),(1664,3578997148809330630676),(1665,463918593730748441),(1666,436896998315237396),(1667,16980476139),(1668,869295894494970001),(1669,60479649800275),(1670,136905708183753),(1671,136904701550793),(1672,136905707823257),(1673,109407715909654),(1674,7382745179),(1676,2109623164542644889250220908724240),(1677,304556826521888394964130463750),(1678,18777434768835057305868570759885094918),(1679,990910679707459780),(1680,62126769430560),(1681,6308741158),(1682,51682885673030),(1683,837768490630062117),(1684,15973802119),(1685,139104999874588),(1686,4169459613798886850622),(1687,9076770979996205891736),(1688,508960090515644448),(1689,68726725304412),(1690,12027736556553041010760),(1691,7584145478),(1692,563003286043729945),(1693,508966138433773641),(1694,279807999890746491212096733190),(1695,959382179283705925),(1696,118779396986073866154590212),(1697,49516217569339215357416406451875053602),(1698,508935898172563494),(1699,900822185760301114),(1700,563009334029287492),(1701,563012082740928553),(1702,972894631594459229),(1703,136903627645081),(1704,869295894963937313),(1705,14499438100403311394820),(1706,1013428677709832349),(1707,982944339723124794798035222532),(1708,382819713698390024),(1709,118780098020886115820675078),(1710,973046562987099060803037364230),(1711,136904701427878),(1712,12147122197),(1713,81915763957768),(1714,8302007727800892956829),(1715,463918596079820825),(1716,170159296017521807157260203128828180086788),(1717,9187446939739324203160),(1718,1121514519011049624),(1719,47833453846550),(1720,193138595286318047908881178633),(1721,563003286044188704),(1722,463918595274252313),(1723,136902151151794),(1724,1844859075298320367636),(1725,436862909226819592),(1726,136903694753961),(1727,1085498367919104169),(1728,53332622319625),(1729,508966138500227081),(1730,46857153055948558150017808277369405452),(1731,16980517099),(1732,1085473625216458918),(1733,127008023036070),(1734,486445938924494889),(1735,119988322805680797674160132),(1736,53332421509149),(1737,53331682893845),(1738,16980475997),(1740,544517585847191891237047706378092750979090),(1741,59380607639588),(1742,2292182181833754626959051877195782),(1743,59380607901764),(1744,486445940065468436),(1745,8052280036755010774952832925745156),(1746,29139474259987),(1747,29139809804307),(1748,563009333223923732),(1750,62129319551012),(1751,138551350435869),(1752,900821091886612632),(1753,562997787881611284),(1754,62129789788198),(1755,3959734294),(1756,1085493967993569454),(1757,62129655570468),(1758,118479231764679692147359750),(1759,990910679573217414),(1760,16980590685),(1761,101167217483841),(1762,1121520015763841193),(1763,68727060881470),(1764,67077122039855),(1765,4058752127208774099017),(1766,15436603559),(1767,8389509214),(1768,8117526774615245389972),(1769,53332152991806),(1770,262470492037462823641966329862),(1771,3837359656632179630088),(1772,1121513417351700637),(1773,436896998315434013),(1774,139102516633628),(1775,12148170810),(1776,12349513786),(1777,62129319616557),(1779,1523835),(1780,1067415241476603984),(1781,139104060407931),(1782,46734747705364),(1783,139103993299117),(1784,72544035643031940376567860),(1785,468428242215673861),(1786,815249391236620310),(1787,9224430485583491866778),(1788,9335164947586511183945),(1789,99516339626008),(1790,99516339626068),(1791,139104126631980),(1792,46732801245209),(1793,436871705521209361),(1794,136903694557337),(1795,136904298537113),(1796,2109625638004613516820487550083097),(1797,56628405936150),(1798,56631157571625),(1799,12550840341),(1800,12064494896574430781444),(1801,119988322805682997972582406),(1802,328785314934104086),(1803,117110539198621),(1804,986392784549593245),(1805,842269899086995596),(1806,1121528811319795872),(1807,75264524615074624495427752),(1808,12147916858),(1809,8188051503),(1810,990909029164687508),(1811,486445940065509396),(1812,544994934244581396),(1813,132507124736176),(1815,116004651442196),(1816,508966687786893403),(1817,18777597057830910717698743723733753862),(1818,2292174757820923607862939163631622),(1819,50583239335955),(1820,468421093242380293),(1821,486445937917722644),(1822,102816686710932),(1823,483366),(1824,3837359656632314044433),(1825,16980590797),(1826,136904701288617),(1827,136903761911961),(1828,563012082808160292),(1829,8855473082259114278964),(1830,47832916992025),(1831,68725987008574),(1832,139102516633757),(1833,1764762774113387491315339862605828),(1834,3837251556495415623705),(1835,101167217746073),(1836,136905171460294),(1837,2550341651),(1838,990879888884989980),(1839,4362510374),(1840,27490341003283),(1841,959372835650085017),(1842,468403501056442376),(1844,31435871780660140518457367),(1845,56629009915926),(1846,136901748498585),(1847,1582206226354241226135316910358532),(1848,139104060448925),(1849,117108257234972),(1850,225203073663139875),(1851,101167217713180),(1852,959369537316626589),(1853,102816686710805),(1854,17614096554156082120614530692296097798),(1855,4169401061504159588377),(1856,139104060407995),(1857,508963389050642454),(1859,119857371897885),(1860,486445937917763604),(1861,7121298997547969519769),(1862,53332622417941),(1863,7584145449),(1864,959372835650158745),(1865,106115020243097),(1866,1582191372283101476581165808877572),(1867,9187478466035421749398),(1868,463922444504809545),(1869,32071134673644622428321234520367431733),(1870,7121298991500185804953),(1871,252561531298705554139634515972),(1872,15089995133836471926812),(1873,382851053202612249),(1874,507911),(1875,49515893021059882311932294552961187875),(1876,139103053717532),(1877,53332622811168),(1878,9150580424255361155100),(1879,963869286773473345),(1881,75264155639655804647571608),(1882,990910679707459718),(1883,508966138097770532),(1884,64685353669637121727864857),(1885,12483272757),(1886,12482682909),(1887,105565599793205),(1888,139104999972892),(1889,9224480051020600803506),(1892,16911966261),(1893,12885925941),(1894,436900847075991583),(1895,11543257141),(1897,972894623742074901),(1898,76473782476090827786043592),(1899,283744370790965256),(1900,1108004270019068039),(1901,1139548151188537376),(1902,2535581008456349590017015153819654),(1903,83015275585544),(1904,128657491853509),(1905,831929559901816493596364832784),(1906,121510330073116),(1907,995357646566006816),(1908,9335119983065339117739),(1909,12482781247),(1910,277332120513269112250800029745),(1911,1139528917520195737),(1912,869290396399902854),(1913,5132071149980796894190751953698966),(1915,10469515317),(1916,302091223419751159163781742658),(1917,954848888547188789),(1918,16980476091),(1919,12483723329),(1921,468424944486260772),(1922,139104396091436),(1923,86321931657300),(1924,7896044232040935596084),(1925,7896044227642889084972),(1926,119988322751637602145714180),(1931,117654254280766),(1932,53332153114694),(1933,61030076842020),(1934,973052910991620419142946406432),(1936,119686534126683053747314694),(1938,12482781213),(1939,16911966237),(1941,864793395116646429),(1944,16980566236),(1947,6308945927),(1948,1947304454500553425822304320954374),(1949,36876037964422372110426162),(1950,14362091587),(1951,31435650401695414199025681),(1953,563003286044246081),(1957,463922444504834121),(1960,553999935684206630),(1961,20272816264098225597618717527034167302),(1963,138550545227805),(1965,136903761535062),(1966,114905475416096),(1967,240186060173051458759321526278),(1968,31435650401693764931584017),(1969,3579091739247999885385),(1970,31435650401695414199042065),(1971,423386199232077855),(1973,990910679572709459),(1974,7969822186296669536391),(1977,14462571626156672491524),(1978,468422195707224100),(1980,544992185465511972),(1987,31435871780657390397308966),(1992,14499438113598524669956),(1993,12482781229),(1995,968373437700685889),(1996,99515734958118),(1998,414377900465856589),(1999,3652860692343604428804)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2294978,get4 s2294978 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2294978 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc2a58ccf9705f1 0x3c643868a650bbe 0xcae1c085770656 0x2c625a9c19b1169) (w 0x2d4c18d83010232 0x26645ab41198236 0xcac45e831b13d2 0x46c08c850507de)) (q (w 0x46640b88e30336 0x287a0cdc0d719d9 0x167258cc0d70402 0x2d4e0d783a1012a) (w 0x1a43a682130e76 0x31ec54785bd01fe 0x2ce472f8ce71d4a 0x1b4447740698702))) (q (q (w 0x149c79886fb0d6e 0x4640838b1900d2 0x2e6a034c4c10702 0x2ce45e384d910da) (w 0x2de208cc5330e1a 0x6bc1ef828317be 0xcac1bf8f190e1a 0x2ce475285771246)) (q (w 0x3c5c3e5832b8702 0x1a61c08e5f00d2 0x1e12436c2790f09 0x23be1d0859d04fa) (w 0x278258cc57b1d99 0x3641864b57926a 0xcac69140d98616 0x1672195c3810aee)))) (q (q (q (w 0x69c29683a110da 0x2d4c58c830b01b2 0x1a445a41a78702 0xcac1da8b4880d3) (w 0xb743a189d48657 0x3641ae81a690db 0xcac63d8b1916a6 0x3661c08b391d4a)) (q (w 0x14dc0d3c99910b9 0x884083886d01b2 0x1a6034811b05e6 0x3c0a195c1d70431) (w 0x17e4567486d8c22 0x205c03488e293ab 0x177c2f987be80d3 0x3c6438682050cc6))) (q (q (w 0xe042bb8e471cbe 0x1a22f9c8b51eb6 0x1a42f9811b1c0a 0x2b3e06f8b0a8be7) (w 0x1f2c277859305f1 0x21744d785710aee 0xc9c2f983bf159e 0x205c47180690236)) (q (w 0x164e18d88b480d3 0x22d22f9c0df10b9 0x3b242c9c5931cee 0x2e3c25649af91c6) (w 0x36446386ad0636 0x14dc110810706c2 0x46c4d788e306b2 0x235a034c81700d2))))) (q (q (q (q (w 0x328206cceaf1ca2 0xa0c5bc8bb90c2e 0x1c340d7839f0bbe 0x2ce4491837f1ba6) (w 0xb7c5448f171cbe 0x2d5a0d7c5770702 0xd0c06c81af1d5a 0xbcc37584a106b2)) (q (w 0x6be03484e301b3 0x3621bfcddd1d7d 0x1a41ac837f1496 0x13ec70240d9835e) (w 0x366034811b01b2 0x46c06c899b1169 0x266c45a8ec900d2 0x1a647180690236))) (q (q (w 0x346a06cc7230e79 0x1844536411b8506 0x1a60348900835f 0x25ca1bfc66b1a59) (w 0xe74385439f807e 0x31e21cec6dd0aea 0x2a6c41d49238876 0x26be1dc83b511fe)) (q (w 0x292e36e85750e15 0x288a567cb311b81 0x1b6c6304b5980d2 0x23bc3844b738d4a) (w 0x1c54394804696f3 0x1b6c1c08c868e53 0x2c643528b789717 0x33c5f681ad169a)))) (q (q (q (w 0x2f5e2998cc29737 0x34f25efc65f0df9 0x15ec5f94c118af6 0x2fce69083a11986) (w 0x318629984690b39 0x2e6a63cc2b70741 0x6b46908bd71672 0x3d40678bed1672)) (q (w 0x2e6e1ab8b810fd2 0x1fa25ebc0cf1815 0x2f5c5cd4c8b804a 0x2d640d68c791916) (w 0x149c5f48e809737 0xf3c2594bd795be 0x2e2c3d58bc71917 0x3c454c871b0e46))) (q (q (w 0x2fb40f782010fd2 0x243c41280cf17ae 0x1b947678a091272 0x45a49cc34313c2) (w 0x24e406781ad14de 0x24041c08b591736 0x1c6c3e285469273 0x3b2449c88168f8b)) (q (w 0x246424d86ae9273 0x2e6e6c081149717 0x238a5e3c46918b5 0x304438549399272) (w 0xf4c48c4bd78e12 0x316e3c683709823 0x11c650c72d0f71 0x23c62483fb08ee)))))) (q (q (q (q (q (w 0x32b6259859d022e 0x34f2671c2810bc5 0x1ee47714ce78c8a 0x39f2674c7251752) (w 0x1a3267ccbed1c6e 0x33c67c4d179a7a 0x110c1ed8bfc99f3 0x18c46f5870a97fb)) (q (w 0x1c063758a270e02 0x32b2691c9391169 0x34b65008117002e 0x2fce1d082b717e5) (w 0x2cd241ec83d1155 0x45c08a822d019a 0x20f432d869a9157 0xa9414b8bc30c42))) (q (q (w 0x6b4627829f08ca 0x20f636f87090cc6 0x365e33b8651144d 0x1c2441e841b1226) (w 0x1f5c15286810dd6 0xa7c03987e10e6a 0x1b7c0d68c4f0562 0x20f60d683a108ce)) (q (w 0x12ac6ad86a915b5 0x174256dc6070966 0x11ac3844dab8bfa 0x106421984371b56) (w 0x1b7c41e8477082e 0x1cd43c787b306e6 0x2c642cc859d0e76 0x313c34081450dd6)))) (q (q (q (w 0xa7c1528c53187e 0x20f60d683a10562 0x10126d5c9070e15 0x10430e8d010952) (w 0x18541e48a6c9a03 0x1c2468089131752 0x313c6d5858f120e 0x6b41d082b1053e)) (q (w 0x24e45ac883d0a66 0x1cd460783729a03 0x11dc3da87b30f16 0x30fc34086eb0b36) (w 0x184c78d8ba89b57 0x2e1a6e9c92711ee 0x3d4c31182ed026e 0x1cec3aa8c531752))) (q (q (w 0x1c240d68c3f0af6 0x2e1c20d8d96970f 0x1cc3f087350fae 0x1c240d68c3f0af6) (w 0x3d4c53d895c8837 0x374c20d8913129e 0x1a0437587090cc6 0xdcc2bb81ad189e)) (q (w 0x15ec39d878f120e 0x20f42998d011b56 0xe84152829f0562 0x313c0a286eb1272) (w 0x106e5ac81ad187e 0x1ef439a86db190d 0x1f5e23b87b50f66 0x11dc36d8f1d0f69))))) (q (q (q (q (w 0x20f661f859b0e16 0x1b741b987930f61 0x1c24483c6df0db6 0x21ea489cb1911de) (w 0x31644be441b8836 0x245262cc90712bb 0x8540f14c8790da 0x11ac12d871b1a03)) (q (w 0x1c2413e88ef0e42 0x33435686a50d52 0x10642198c490956 0x2ce471b8c7b0fae) (w 0xe842ce8b1918a6 0x1a0412dcb53035a 0x321c0d68c4f0442 0x1012643cb590836))) (q (q (w 0x29bc08b84a90c22 0x15ec2c7827d12fa 0x313c564870b0e12 0x6b41d08b390a4e) (w 0x14cc4a984d89b2f 0x1b443868b390a52 0x173a4a9c70b0db6 0x1a8c4a98dab876a)) (q (w 0x346a4a9c6810e16 0x17226e9c6a31b56 0x270c31183c90c22 0x3796384857b1672) (w 0x37946f5c3bb1b55 0xa6c4a9857b1ba6 0x1a046cb895704c2 0x14a42998c4f0442)))) (q (q (q (w 0xe8459c841b190e 0x1aba4a9cb59035a 0x1c6c38f82e90b72 0x45a2dcc78d0f1e) (w 0x9f44be8a6f113a 0x2b2438587090af6 0x149c62782210d02 0x22760d683a11672)) (q (w 0x1c2c41e86a31b55 0xf4c4d08116907b 0x188c564c5cf0952 0x365c6f58ba89b2f) (w 0x20f42bd8dd30e12 0x22744ab82610536 0x1a0459c83a112a6 0x2d640d68c4f0442))) (q (q (w 0x348c20d8c870a66 0x3e74483441b922a 0x2b6a41ecc7b0d4a 0x1064219846b07c2) (w 0x2ce439b8c7b0fae 0x10430e88aa92a7 0x9f41c287a112a6 0x20f4384868911de)) (q (w 0x2d4c62983a11672 0x15dc2ce8b1918f6 0x96a1c2c1ad0b32 0xa94156825b90da) (w 0xe840a286eb070a 0x37ac5f94689835a 0x22ae3188b391bfe 0x22ac156834511b9))))))) (q (q (q (q (q (q (w 0x149c29989350dfe 0x313c1d08c530d12 0x24e420d8915035a 0xfec3eb441b96b2) (w 0x3245008c49022e 0xe1458c859d16a6 0x6b46298b3918f6 0x1b9444e8c72870b)) (q (w 0x24e41c285270df6 0x106c0e88d230dd6 0x2d640d68c4f00d2 0x1a0412d41d18d02) (w 0x14cc5d4811884b7 0x15ec3088ac88233 0x1b6c2d8870b0b96 0x96c29387010232))) (q (q (w 0xa6c15582a510b6 0x106c0e8835d04c2 0x314c1d08b39189e 0x2fca08ccb59035a) (w 0x31ec2ce838508d2 0x7460d68c531672 0x14cc42d8bf310d5 0x96e6298b390a6e)) (q (w 0x7441ae82ad10d5 0x313c1d0811904b6 0x2d640d686eb1272 0x4661c089150836) (w 0xffc202860507c9 0xa6e66c8c6c84b7 0xaae4388a091115 0x261408b429b8536)))) (q (q (q (w 0x1ee455d8476870b 0x1e3c1b98c490e4a 0x1bac14f82b30e76 0x222c151878487ff) (w 0xffc43888791412 0x6b461f8c530b3a 0xbc43728331147e 0x20921ffcbd91c1e)) (q (w 0x33c450487f30566 0x45a20dc6e50fee 0x2c6420d83ff011a 0xffe0d68bd91c1e) (w 0xacc63088791225 0x1b7c385857508b2 0x116414d441b8742 0x225c504890e8537))) (q (q (w 0xa7c14d87368d13 0x6b41d0857b08b2 0x2d7214dc2ab0d12 0x2e5414d42ab88b2) (w 0x1b7c38586eb0836 0x2dc06689e1068e 0xa6e05b8b0b035a 0x106e1a381ad0835)) (q (w 0xaac20b8aa508ed 0x1ee462386df0e16 0x15ec22c829f0e4a 0x6b41d086df0e16) (w 0x1164375841b12ba 0xe8436f870b0af6 0x16741ff829b13c2 0x13ac269429b835a))))) (q (q (q (q (w 0xaae1df88f90f96 0x3b4155846d12b9 0x167414d82211436 0x15dc2bd84590ae2) (w 0x6b41d086df0e16 0x2d4c24483ff13c2 0xaae51f887a8537 0x6b462783b317ad)) (q (w 0x2aa405143ff8dbe 0x1c2433188a91e16 0x28c5f486fe8147 0xcc40d683a1052e) (w 0x1bac0348c730dbe 0x2ce462c40a38662 0x6b462783a10837 0x8841d98a1b01ea))) (q (q (w 0x1bac56783ff0146 0x14a429985370a4e 0x2d6469181190536 0x27746e040a39272) (w 0x2dc5d3887b063a 0xa6c29380a3172e 0x4645ac8d231272 0xa6e0738b008147)) (q (w 0xe82051c3810145 0x21ec1ffc1ad054a 0xe047c982f1147e 0x4645ac8d230146) (w 0x317c57340a39202 0x30dc08d870c8233 0x1a9c3528b730616 0x28ec7a98eec8237)))) (q (q (q (w 0x10dc5bf8b530e12 0x1fec43983810b3a 0xe747a186d31166 0x1a2641a81ad118e) (w 0x1a82380cb1916f1 0xe043804785859a 0xd7c1ce86890442 0x6b436985351086)) (q (w 0x231c3fd88b31172 0x37ec17f4689906a 0x1f5e417883705e2 0x213c3fbc3610692) (w 0x19142ba8bf2913b 0x21fc36988430e16 0x313c5c0888f10f2 0x14cc4834645835a))) (q (q (w 0x1b4c48b896503a2 0x18c47ae869c9157 0x167245cc5351086 0x210c3108ba9086e) (w 0xa7c15881ad189e 0x14d4385870917b2 0x23bc45c890e91df 0x15ec39d878f06e6)) (q (w 0x22ac384870b0cc6 0xa5c0d68c4f1672 0xcc45ec829f0562 0xdcc2998b869173) (w 0x1e3c48b896503a2 0x22ac385857b0e76 0x33cc0d68c4f1672 0x2f64158829f1172)))))) (q (q (q (q (q (w 0x15d438046458c8a 0x21fc36985350e16 0x259243fc88f10f2 0x191429b836103a2) (w 0x19160d68c4f10fe 0x19141af83ff111d 0x24e40518689113a 0x192437943ff80d2)) (q (w 0x1a2631c86f28c8b 0x1b4c62986451386 0x1874118487f8a6a 0xe041ff48b98082) (w 0x339c6bf884a87ff 0x2d4c1ce8b190cc6 0x14d442186310e12 0x1fac42788330da6))) (q (q (w 0x32ac357439d9076 0x12942dc837305ce 0x23408b80cd017a 0xe845f9857b0836) (w 0x14cc29488ab0e16 0x24ec4b281d10a6e 0x6b46278221122e 0x116463d870083a3)) (q (w 0x14d4380c70b0aea 0x6b462781d10da6 0x3a0e8c221073a 0xffc1c081d106be) (w 0x74603489390146 0x22d41cec0691139 0x27021ffc0a31272 0xa7c43f489d8aee)))) (q (q (q (w 0x15ec22c8bd90562 0x6b462786d30e16 0xc7443d853518f6 0x128449c81d1116a) (w 0x278417882f90736 0x128449c88b50692 0xe6c25083ff0736 0x1284051800f0702)) (q (w 0x2e3c25940a38736 0xffe1148bd883a3 0xe76375839b0739 0x45a099c1330965) (w 0x2dc43d83ff87fe 0xd244f082f105fe 0x11660d6831d0702 0xe6c62680b707fd))) (q (q (w 0x1c0422c8221035a 0x6b4627838106be 0xe6c0348dc3073a 0x22d429a86d30146) (w 0xe761cd84a11272 0xffa22cc39b16b1 0xbc417f80b7035a 0xffe22c83810146)) (q (w 0x28c5ec82231c7d 0x11641c083ff13c2 0x21fe573870087ff 0x2fcc385857b0835) (w 0x21fc29b8533120e 0x314c1d0811714de 0x20f42ce441b835a 0x188c26c47018e02))))) (q (q (q (q (w 0x38fc35785db107b 0x9f42dc837305ce 0x12945f989070e12 0x2f406687010a66) (w 0x314c12f841b0192 0x313c48b893b0742 0x97c1d044a5835a 0x302c20d45b9835a)) (q (w 0x2dc20dcb390b72 0x11641ff81ad189e 0x24e4051839d0702 0x1c0243fc39b0942) (w 0x32459c85b91b82 0x313c17f86b90836 0x11641ff84a5035a 0x24e4051839d0702))) (q (q (w 0x28e43f839b0942 0x28c1cd84a11a45 0x1cda1cec9010147 0x17f45ee43ff8352) (w 0xa5434f441b8b5e 0x395c42f44598fa6 0x16e603581b2894b 0x4ba380cd9f0961)) (q (w 0x19fa43fc1c101be 0x22ae34f86a10ca6 0x23be250810701cd 0x257a483c35b1169) (w 0x244e447896315ea 0x21ec4fe8af50f7d 0xd843eb88349277 0x6e40b147d78692)))) (q (q (q (w 0xeec2e4495384a2 0x198c5e64957876a 0xe0435f86d30e12 0x273a49dc00f1276) (w 0x2e3459b495d8a02 0x1fda4e7caa112bf 0x1fde45a839d12ba 0x252c49789031c11)) (q (w 0x3352466c041119a 0x233448f892f8422 0xe045c68b3f0f7e 0x32fa466c7f7073a) (w 0x23344aec4fd08be 0x1fdc083839d1276 0x1afc4e7839c8fef 0x3c1ad887b0fee))) (q (q (w 0x230c57a88c08fef 0x24d2466ca2d063e 0x2a7445a493b8aba 0x288c46686bf139f) (w 0x259c54e48cd873a 0x2cc41ac8ec092cf 0x1fdc46689dd8686 0xa9459948cd873a)) (q (w 0x2b7456b88a2945b 0x273a451c891063e 0x28b44518a090d62 0x226a451c211073a) (w 0x22dc54e86b1145a 0x226e1ce86eb1146 0x2634434835d114d 0xc7c54e86b50d62)))))))) (q (q (q (q (q (q (q (w 0x26f4340889b1182 0x288c3fb839d0a02 0xe743fb89dd119a 0xbfc05b84b29137) (w 0xbc437d85271147 0xe82453c3c90dca 0x21742ae8c73031e 0xacc45389e1068e)) (q (w 0xe743fb86eb0942 0x22d44fe8381020e 0x294a453c8f91136 0x1bfa466c2f11276) (w 0x21742ae898d9bfe 0x27841a38345139f 0x1a0408384a1119a 0x229c1ce87f7116a))) (q (q (w 0xe743fb89dd1136 0x22d47368a229137 0x1146508474914f 0x13f45af8a40945b) (w 0x229e4ee88a69477 0x27841a38a3b10b9 0x1fdc1ce889b114e 0x24ec14d88b4914f)) (q (w 0x37fc5dd87be8537 0xd1442e855d0dfe 0x278436f837b068e 0x229c08384a10536) (w 0xe7444d84fd137a 0xe743fb89dd0fee 0x33cc007429b90f6 0xffa1bdc29b19e2)))) (q (q (q (w 0x1dbc10c43ff832e 0x32c42d9896f0f7a 0x23b418647f78b92 0xdec3a0489b86fe) (w 0x14041938b0686f7 0x20d2453c8351182 0x288a476c327063a 0x28ee1ce829b1c0e)) (q (w 0x1f2a51fca1b13c1 0x278c48f4a9d9ace 0xb7417c49e3917a 0x22d418e838115b2) (w 0xa6c1ce8a9d13c6 0x4424f1c39d171a 0x28ea54ec19f0192 0x259c42449e393c6))) (q (q (w 0x229e45388ed1c8a 0x252c07b8cf1147d 0xa6c18e8e4515ba 0xa6c45388b5073a) (w 0x324553429b873a 0xa6e4f1829a914f 0xa6a476c65b1df9 0xa6e1ce837b13ba)) (q (w 0x19121bdc0df0251 0xa6c48a46458a7e 0x1a4c2938bc49297 0x15c40c7863f103e) (w 0xe741c0870b0742 0x252c36982b30c26 0x278e0118f3892cf 0x259e4fe896710f5))))) (q (q (q (q (w 0x1d7208cc6a50231 0x278c0d982070e36 0x1c2c3378c32840f 0x1b7408c475d8e12) (w 0x259c00741198db6 0x21fe027887e92cf 0x215a51dc9f11169 0xe6c1a48cf51332)) (q (w 0x259c1b087d71476 0x6a60d48c788faf 0x259e6108c1d18e9 0x19bc0d48c131c1e) (w 0x2c5464187090cce 0x27841c087d70da6 0xba454c4aa18692 0x111410283110616))) (q (q (w 0x1fec7258a35117a 0x259c0668aa11166 0x198c333866f0352 0x304c58a87091906) (w 0xd6c36987d70702 0x13142c1444593fa 0xdfc35386dd061a 0x111400747d78e1a)) (q (w 0x21fe27f887e888b 0x327208dc11b0eb9 0x2b9a08dc11b032e 0x30ac3858c910a82) (w 0x3dc07a873b0fa2 0x67c0648a9d1a42 0x65e0d4839d0b1a 0x8ba3aeccd90619)))) (q (q (q (w 0x1fcc15989678c32 0x217251ac023004e 0x2b043e54a9d8aba 0x2b2635484b09543) (w 0xb9460c8933040d 0x3dca567c6a70d56 0x1b742e68b990792 0x30c1038c190d46)) (q (w 0x29bc56782f70336 0x16340fc8d4515fe 0xacc1d08b39073a 0x3a103c1f90576) (w 0xc5c72b42bb8cb6 0x2b3e2ab890094df 0x387a56dc0df1169 0xa45dc4add9b8a))) (q (q (w 0x17f62fe886095ff 0x1b2430ce51102d 0xeec655406d8442 0x1fbe22a87ee960f) (w 0x2e4222ac4550dd9 0x13e450c46ed8722 0x116e22d846a9633 0x38ca08cc6d30231)) (q (w 0x2ce4661446b8cce 0x2cce63f8ce89663 0x200259bc39b1e55 0x17ec6fc4b3f8c22) (w 0x1996247866496a7 0x7ec2df82ed0e29 0x19ac3eb8bba96b3 0xf3c32087008faf)))))) (q (q (q (q (q (w 0xcbe19789e88e03 0x3244186800b01fd 0x2b043808c2b14ca 0x2ce439287d50c32) (w 0x30ac573870a8017 0xe742c687250faa 0x2b040c983811672 0x244251ac221146a)) (q (w 0x10dc2588583076a 0x1a4435286db0dba 0x2ce438687090d1e 0x12c43378a348963) (w 0xe742c686191582 0x30aa488c1930702 0x28d63928c910faa 0x1c0459c87f310f2))) (q (q (w 0x3a944598a3496bb 0x2ce43808b5d13e2 0x19bc2584a359582 0x24443058ac1146a) (w 0xe840a5814d0326 0x252c1ce858d0702 0x2e7c45b44b19446 0x28ec43d49119182)) (q (w 0x75c3b54a358566 0xe840d184b096bb 0xd641c08a23146a 0x5c4532830c8347) (w 0x83444444b182e6 0xf4425948898cde 0x3c843a5800a87a3 0xe840a5814d0326)))) (q (q (q (w 0x22247528b391042 0xe742c683810566 0xc6c6f0400b9296 0xd1c59b883710ea) (w 0x2e0d1800b146b 0x5ac60c86a70619 0x1b9454e86fc82d7 0x5ac22a86930c62)) (q (w 0x18644448ea50742 0xe04222829b122a 0x2c1ce858d0d02 0x295403641a38566) (w 0x157406f89f294ab 0x1d2457c49f390ba 0x286c2df8b590d5e 0x22bc45982e70dbe))) (q (q (w 0x18c452a89f3040e 0x278c349823117fe 0xe840c7816b08aa 0x18644448ea51672) (w 0x128415981a31296 0x16343408381088a 0x1a4a0d1c00b073a 0x1a42103c16b08aa)) (q (w 0x11563f5845516c6 0x2d024f9c6dd1635 0x75c0f080ff1eea 0x1f5c57c82190012) (w 0x1cec3b987d50e9a 0x1fac0f0c0730e4a 0x1f5e305883b1082 0x21ca420c00b10b9))))) (q (q (q (q (w 0x17d43df4a55957a 0x2af657e8206953b 0x1114752855d0dca 0xe041ce858d0016) (w 0x151c63d4afd8d02 0x1b7421b87bb0f62 0x1a443ad87630db6 0x19bc0d987090d1e)) (q (w 0xe840b58afd00d6 0x2c4208b390dd6 0x11141c0839d0b1a 0xbc43a145478d02) (w 0x23e23a1c8b514aa 0x17243df83c9173e 0x1a8c331866b0d0a 0x3f4385870d0f96))) (q (q (w 0x8141d981e102ee 0x1d0c16f87e91cbe 0x2ce42a382b70546 0xe040d1858d1d4a) (w 0x182c420839d1446 0x11522a3c29b122a 0x81c31886fd0d62 0x21243eb82b70742)) (q (w 0x30245e98205071e 0x1fac2ae8e3f1436 0xe742c6800b10ba 0x1a0422283810346) (w 0x20dc173829b109a 0xa6c426860b0a8e 0x1d0e0d1887a88ab 0x81c3188ba10df9)))) (q (q (q (w 0x198c0f082b70742 0x1c247258205071e 0x1b7c71f8a1b1812 0x157445788b305ce) (w 0x1d0c4cc8b391d4a 0x1634005885d08aa 0x151c22281a3073a 0x236a103c6810702)) (q (w 0x1c2433183431742 0x397c10286d11776 0x235c274889a8e87 0xdfc38684c50ae2) (w 0xe821bfc66b17aa 0x3a9442e855d157a 0x163400582070e86 0x1a041c08547088a))) (q (q (w 0x351c2e44743873a 0x1a8c3318685173e 0x3f4385870d11ae 0x1d0c15b81e102ee) (w 0x3a941a188cb11b6 0xdfc72f82051672 0x68c10382df0fd2 0xe042a384550b1a)) (q (w 0x2fac4f941a3873a 0x232c384868f0eb6 0x3024690866f0366 0x68c03580710546) (w 0x163400585471672 0x24543058381073a 0x1a04222400b8536 0x6ce0dc8c768347))))))) (q (q (q (q (q (q (w 0x65a0f0ccdd15b1 0x313c60583811672 0x81e005819f0192 0xade250814514a5) (w 0xdfe178800b020e 0x16340d186eb0235 0x2c0d48b39073a 0x46e0058be71816)) (q (w 0x33643538c0707fd 0x182c2e64455861a 0x46a2a3c3b50776 0xbc41bf8381130a) (w 0x23441c0819686ff 0x3241a38c4f1816 0x65e1bf800b033e 0x286c59c88cb08a9))) (q (q (w 0x115677583a10212 0xdcc36f8b930669 0x77c39b87510f16 0xc2c1868a9901ea) (w 0x2ce417982ff05ba 0x1d0e06680bd016e 0x1d6e46586df18a9 0x115415182ad0e85)) (q (w 0x1d6c06681a90dd6 0x68c0cb8eeb0236 0x3bac752800b06fe 0x30a408d419786fe) (w 0x65c103800b0702 0x46e32485c88017 0x65e01480270bc9 0x11220d1c94b102d)))) (q (q (q (w 0x1d1c0d141a98d76 0x13c22442079446 0x81e10389148547 0x28ba156c50100d1) (w 0x241a1bfc6b30d62 0x23144dc4449840e 0xd644ee886f01c2 0x22d41cd8069055a)) (q (w 0x11241038a230346 0x81e01c839e8347 0x155c574837f0d95 0x68e0d18914855b) (w 0x26021bfc65b1ce1 0x112c138439f83d6 0x2c02138c44d07b2 0x235443184499bfa))) (q (q (w 0xc4222ac34906c2 0x1d0e07b81e1161e 0x10023a3c3811489 0xa6c40b47d7879a) (w 0x212627989bc9083 0x1322426c0e510b9 0x1c142f1489b892a 0xf042ac8dbe918b)) (q (w 0xbc44cf88649197 0xbc44cf885e91a3 0x35d442487be91b7 0x236e1b088d111b6) (w 0x234470b874710cd 0xd8436988db1297 0x230442488be91b7 0x22dc45e8d750e8e))))) (q (q (q (q (w 0x2172424c6d311b6 0x236e24e84e11aca 0x1c2c2b88edf1449 0x2f6c02083810da6) (w 0x1b0424e8ed910be 0xbc446d899f09c2 0x13846b683eb1d66 0x41c1cd82211092)) (q (w 0x27841b088410346 0xbc415548498692 0x1ff427988ca8557 0x212415588b49197) (w 0x2b62155c34913c2 0x113425f48499ade 0xaae155800e91b7 0x135636f84d51435))) (q (q (w 0x266601480230805 0xaae007835b0555 0x21524dcc3290d9d 0x3dc42448cb9196) (w 0x232e1b088ca9093 0x35b24f9c6c11365 0x113425e4a25877e 0xaae1558914945f)) (q (w 0x1ec2529c0e50601 0x359231ec64f0c7a 0x24ec77d464f89ba 0x35b255ec39b1272) (w 0x41c4664afd87d6 0x233428389bc919b 0x24f448e8d751282 0x2336083829b1106)))) (q (q (q (w 0x233414d8abd1175 0x1a5e2bb8696919b 0x23e402080f70229 0x21845ed887b0f96) (w 0x233425086e519f6 0x2af62bb8e7e919b 0x24fa4a1c29b1285 0x1adc6b2493f8536)) (q (w 0x21a2520c4f31482 0x2d12434c8651aea 0x286a520c8411482 0x1ae437d4b0f81ee) (w 0x3942b18b969637 0x2d161738ad89683 0x1b7c48087470f95 0x22ea520cc231482))) (q (q (w 0x29044f049399272 0x233615581a3119a 0x290648e800b1249 0x2bf627089bd15f9) (w 0x23340d181071082 0x2d6614d8882919b 0x2c2a316c62d0681 0xa6c1a388631bfa)) (q (w 0x2c2e4668cf113c2 0xa6c49c89dd1175 0x277658582ab0736 0x24e614d8b8d1271) (w 0xab618e84f30559 0xd1c65c8dd910c9 0x33c44f082ad1202 0x271c15588cd13ba)))))) (q (q (q (q (q (w 0xab64ee88cd063a 0x1b1c35986b11da9 0x1b1e4ee82ab09e6 0x37c2466c7e9117d) (w 0x1f2c07b88cd1c9a 0x22dc726891e919b 0x39643158bd09617 0xd6443285630dfa)) (q (w 0x2d7e35f86e5117a 0x158c4528bbf0df9 0x22fc1ac886706ae 0x1afc5af8abd0dca) (w 0x253472688c290cf 0xfa44668b0b10ce 0xd74504889090cf 0x393475748a590aa))) (q (q (w 0x1b944338861114a 0x3c2445f48678942 0x1b1c43389e10686 0x27741c082ab0346) (w 0x41c4ee8a25055a 0x442155c9150346 0x2572156c0bb0162 0x251a18ecae9063a)) (q (w 0xa6c22a46c78536 0x27f2363c6c708ab 0x1b4c3df83811776 0x41c155831d1226) (w 0x81418848678346 0x3dc38486631422 0xd844f088d10702 0x22960d186d30692)))) (q (q (q (w 0xe840cf8d5510dd 0x22944b182b30702 0x41c18e86c709ee 0x21ec15588670346) (w 0x219e1e08dbe863b 0xd241b0894b13c1 0x1a9c3a348a58da6 0x1d1e07b8381061a)) (q (w 0xc74452895912a2 0x3c48381a30d8e 0x41c5128454863b 0x2ef222ac31d0346) (w 0x1154155831d0652 0x3c1cd81a3020e 0x250c57a8940863b 0x68c083895d16b2))) (q (q (w 0xaac27e89bd0536 0x12dc1eb8ee08653 0x1adc37086e307af 0x115627e855719f6) (w 0xca618e82ab0652 0x1b944a18a091141 0x2f644f082b3054a 0xa6c49e83811972)) (q (w 0xc745ac8329127e 0xa6e1558aa90346 0xace1c089550741 0x2e044a6892f12b5) (w 0xca45ed82b30702 0xa6c18e8b410346 0x3aa41ae8dfe8567 0x343435886fb0df2))))) (q (q (q (q (w 0xc7415582b30d02 0x1d1c44242b38536 0x26f4159431d910e 0xa6c27b8329063a) (w 0x41c4dc81a30556 0xa6c27b839b0346 0xa6e1558aa90556 0xace15584f7139a)) (q (w 0xacc007835b1195 0xd6c45f431d9082 0xd6c58b432992b2 0x254472688c6896f) (w 0xacc1948381096e 0xace42081a3063a 0x1f2a18ecacf0df5 0x68c1c089010d2e))) (q (q (w 0xaac42082b308aa 0x25dc1cd89388567 0xacc36082ab09d6 0x41c512429b8536) (w 0x2454159829b0346 0xa6e2ef83108347 0x2a62155c6e51db5 0xc2c1868217042a)) (q (w 0x1ef46138ef88567 0x184c43d43299826 0x1a41ce884488ab 0xd5c4e744b78736) (w 0x184447c46c7916a 0x21066ff869c8e8f 0xe840a5814d0965 0x2cfc17a8da0910f)))) (q (q (q (w 0x1362450c3c90c22 0xc42452c32900e2 0x5dc2bf830d1236 0x29b433b87e30e4a) (w 0x184c59c87090e16 0x1a8c5fc830a8aff 0x221c14f857f0d4e 0x184c410800b0792)) (q (w 0xedc5da457f8346 0xe82443c1a312e2 0x300c26c875f0b72 0x2c2be85810e3e) (w 0x14bc612457d9672 0x2c2be88a48b73 0x1bc44ab48a58e12 0x29b42dc88a518f6))) (q (q (w 0x1c243228b150792 0x248439b48a58da6 0x1abc2938cd90842 0x16c433986f31266) (w 0x123c2c0857d0c72 0x15c436987090c8a 0x221c45288f9162a 0x68c3098b391d4a)) (q (w 0x1efc21487cb0b1a 0x23e427f8b150ae2 0x2ce47528887114a 0x10862c681a30c26) (w 0x10a43788b491205 0x10841da890b12ae 0x15c445288f909fe 0x3a94443858d162a))))))))) (q (q (q (q (q (q (q (q (w 0x10860d186131672 0x1724202822512dd 0x2d247ba843f086a 0x2ce475288870afa) (w 0xf243848a6d0e16 0x3a21ac1a30c26 0x10862228f270842 0x16c44998cd90d5d)) (q (w 0x1cc39b87e10cee 0x160461783a1053e 0x208459c800b091e 0x68c309870b1d4a) (w 0x253427f84288afb 0x2102214c95b1482 0x16ac0c783a1052e 0x160647c84ff0902))) (q (q (w 0x1604487857d0851 0xd74005870b0ae2 0x15f63318ea50afe 0x3411183b50b99) (w 0x1c940c980f90742 0x82433b87e30fc2 0xc341858933041a 0x2c35386a30db6)) (q (w 0x184c75288211672 0x255a07cc57d0346 0x160c72984170ca2 0x1cec03987d10fb2) (w 0xc2c4998177041a 0x1a8c36d86dd061a 0x3e4384870d0d4e 0xd744108ea5110e)))) (q (q (q (w 0x184c59c800b0b1a 0x288c21086eb0346 0x5ac4f140f9896e 0x8ac1d08231041a) (w 0x2ce430981f5054a 0xe3c39241938346 0xf941b98a671436 0x1f6c3f187a10f16)) (q (w 0x310a152c6770fba 0x31741b981e905d6 0xa2c14f82470616 0xa921c7cea5041a) (w 0x2c1e4843514da 0xe3c59c8ea5110e 0xa960d186130326 0x8140828a2114b9))) (q (q (w 0x15742d28f9902c2 0x13fc06f84c10382 0x2904461842910d6 0x2c152858112b6) (w 0x2ce475288870dd6 0x3e451184210326 0x15c433184b70b1a 0x16c433b41058e16)) (q (w 0x129c00686af0fc2 0x66c12382090186 0xb7c0fc8e5f15c6 0x3a94443800b020a) (w 0x360d186131672 0x243c42d837f112d 0x1e2c0fc8372820b 0x19dc1e787db0b9a))))) (q (q (q (q (w 0x1b7c185820d09b2 0x1a9c35186db0dba 0x3a9444386eb001a 0x16340c981051672) (w 0x184c511842101f2 0x360d184b70016 0x1c6c3d780fb0b05 0xa960bb878d0f12)) (q (w 0x2b8c2e680c31305 0x824152837303f2 0x1b7c186830b1266 0x1a9c35186db0dba) (w 0x41400687090e1a 0x1bac07c8ea50326 0x16343098b390842 0x288c0d1800b096e))) (q (q (w 0x27c41ac88c6801b 0xd84447834711be 0x1bc463d813281f3 0xf2455b8f790b72) (w 0x22dc18d84a4820b 0xc6c16688908267 0x17941028239046e 0x13fc02789e507ba)) (q (w 0x19c4082887b0266 0x19141ad835f0b5e 0x214a082c1a30da6 0x13c18d887f1462) (w 0x23e443d8133916a 0x2ce43848105114a 0xd7c36984450b1a 0xd7c099410586b6)))) (q (q (q (w 0x184447c887b06b6 0x3c0d18445020a 0x3451184b701f2 0xf9c45e40f98702) (w 0x27c446141059182 0x282443841339116 0x28d437281331476 0x288c005835906ba)) (q (w 0x4ce07c8381001a 0x64e438837f10a1 0xa964288a5510e9 0xc6c72b89e910ad) (w 0xd5c1a282a5116a 0x64e0c9888a854b 0xc6e42a837f1121 0x2d5a1a2c13310b9))) (q (q (w 0xc6c1a183450aba 0xa940c989fd034e 0x288c00680f90266 0x205c0058381096e) (w 0x224c1af8a4e801b 0x1c2c1418c3281f3 0xd7c50541338e12 0x2c36387408327)) (q (w 0x23b444842a5873a 0xd7459b8f571186 0xa9600582a506b2 0x6ce12881b30fbd) (w 0xe6c0838221065d 0xc6e15281a30d8a 0xf2471386f10965 0xb3419f88f90c22)))))) (q (q (q (q (q (w 0x1c24331898510f6 0xbc40d1839d0702 0xa94007831b0da6 0x9a44a9432f888a) (w 0xcfe70c83390862 0xa6a1a2c1591601 0x1f2c3df884901ee 0x40c14884db0bea)) (q (w 0xddc1df81070fa6 0xffa14dc4310cc6 0x336408883110506 0x281456c80f707a6) (w 0xa6c0c484db0f96 0x1ac437482ff016e 0x9a402f83410d6e 0xecc1df84891826))) (q (q (w 0x2c542b886d30e12 0x207c293833f06ee 0xe7415282f10c62 0x9f4046897c84d3) (w 0x2dc1d081171842 0x9a40b18165031e 0x12241bb8b150e12 0xbc41ce800b067e)) (q (w 0x1b4c6098259054a 0x596318881f0a4e 0x29c0268e2911f1 0x1f7c0dc80b7090e) (w 0xd1413682510366 0x4f4218887b0586 0xc6c2938165027e 0x195432e800f103e)))) (q (q (q (w 0xa941ce832f0c62 0x37da053c1a3088a 0x35a42e441658dce 0x6ce2dc8b070b9a) (w 0xd7c50580a710b9 0x6e6373862c814f 0xe72053c0a7001d 0x29e42e80a71276)) (q (w 0x37fa134c00f19e6 0x9a42ae86ff1f26 0x2174005839d014e 0x2c0a288ee8017) (w 0x3c9415282f105fe 0x2c1c2e6400b8016 0x9361268e74814f 0x110a134c0cd07a1))) (q (q (w 0x2dc550429b89d6 0xb0e29189c8854b 0x319218dceb91109 0x7d4115432f82da) (w 0x1244256433f8c1e 0xd162ff85e28683 0x322a026c04d081d 0x3dc3e5435d8a66)) (q (w 0xdfe0648db286e7 0x172a1c7cbb70f55 0x64c416439d9a66 0xf461e4880e8327) (w 0xffe2ad854f0861 0x14cc29484a9014d 0x105e00a8046814f 0x12f2210c2011b1d))))) (q (q (q (q (w 0xefc69744298d66 0x11162798900886b 0x2b62252cbe91df9 0x237a25bc2e706f2) (w 0x127432744eb9c2e 0x156e0b68ed68a9f 0x17922bec1f90461 0x1fa22bfc3df0c0a)) (q (w 0x13d4097417782ee 0xd4c464458181c6 0x3e607c88f5112a 0x21da316c02b141d) (w 0xb47b6464f83ea 0x35c0538f028d8f 0xf243088aab0186 0x1b9437181428e83))) (q (q (w 0x2b605686ae8f5f 0x1c1c386827b1a35 0x180c108899c8fbf 0x2dec2f348218cd6) (w 0x844301882119a6 0xaa419f48418cd6 0x131c07e8afe867f 0x3ec74f48538992)) (q (w 0x21562478a69098e 0xe5242dc4e11a3d 0x20ba1cac08104a2 0x15dc26648719c2e) (w 0x221e3cd87b690ff 0x270a344c6d50d11 0x1b3a36ac2b50542 0x36e2448c6c9198e)))) (q (q (q (w 0x27e04f8079090a 0xa22449c6091ca9 0x104542447d88fa 0xec6ae879e912f) (w 0x8340bc8aff07c6 0xc3c56c82090422 0x3dc24784cb1382 0x7f44fc823c914b)) (q (w 0x23060638cfc917f 0x1aba465c03d1af5 0x1b7c64646d98db2 0x13561c584d4919b) (w 0xfc468c2b5045d 0x19b410785e691df 0x896112832a8cdb 0x1adc25e88fb07b1))) (q (q (w 0x23ee3598ec28657 0x20b2433c43110cd 0x242e40287fd06b6 0xc3c185817501fd) (w 0x246e27d89fa9227 0xec41d481c91429 0x1c5401c84028393 0x39044e1873708ce)) (q (w 0x24be571887a9243 0x148c0c34939816e 0xa1407d8920830f 0x16dc2da896f061e) (w 0x15cc2f385790d56 0x8441ef89d90afe 0x34fc40f43df8c3a 0x254118457f8ba2))))))) (q (q (q (q (q (q (w 0x179e0d5803b0b3a 0x248613082631171 0x24fe31f860d0b91 0x13324a0c46f0b2d) (w 0x3840b3494395fe 0x37c18b82fa9297 0xe540b149538d72 0x824177824a92ab)) (q (w 0x256616483a885df 0xa724adc5430ad9 0x26fc6bb495d9a7a 0x25c613c8b1e92df) (w 0x25de07a81910221 0x2bfc3cf820d1aa5 0x125c74a497d87c6 0xd44be84cb0d5a))) (q (q (w 0x9044bb8a930226 0x5bc4b5403581ee 0x5be07a8111065e 0x14e42ce81ab0e49) (w 0x15d42bd845b09b2 0x27124bec6770fc6 0xe4444449838dbe 0x1b5c29586f29113)) (q (w 0x32c05d89729373 0xb7c7018113061e 0x138c25c49bf990a 0x55413949c5893a) (w 0x9ce040839504a2 0x5fc04e840908b1 0x10246e6823a8813 0x102616b83a90762)))) (q (q (q (w 0x285222cc3210391 0x27261d583b105b2 0x70c0408a1512b1 0xb3c50a49599392) (w 0x2f024e6c3b10756 0x33ac1cf49cf855e 0x1c2c53286db05ee 0x319c630811701de)) (q (w 0xe7e5f681990af6 0x276669e87df0d1d 0x27624e7c06b139d 0x97c56f49d99872) (w 0x1a34347858f13bb 0x2f0429989dc93c7 0x27644f1866f1a7a 0xe7e5f6839f139e))) (q (q (w 0x1eaa4e7c2190fcd 0x10843c649d98842 0x278e2108bf093bb 0x65469e87df0d21) (w 0x15dc29d859b0f92 0x27962368d91135a 0x278e39089e31385 0x27c623982b50d25)) (q (w 0x283e2e084a30d5d 0x2852508c2950cfd 0xc840e483ab05aa 0x137465984d29443) (w 0xc40168ad91036 0x1b0c58e87be9463 0x147c3458430946b 0x1a2c77484308a3f))))) (q (q (q (q (w 0x1f44d4833b1c32 0x2906005800c9477 0x17bc4114a4f902e 0x29765048a0a94ab) (w 0x494533c1bf10b9 0x10c255ec0b701aa 0x1bfc6f786e30cbe 0x2172574c563136e)) (q (w 0x1ac45044af5869a 0x2c2e69488229413 0x1fd258bc13f10b9 0x17fc4134b1d846e) (w 0x28d44134b378f7e 0x282c19e8a0906ee 0xd341b1882d072e 0x38c42e87fd06ce))) (q (q (w 0x118428d89c51e0e 0x1ad4358857114d6 0xc401689b309a6 0x128403e807b00ea) (w 0x2b8c4fa87f4938b 0xbc01583631416 0xaae0c782aa9413 0x20b450480b7024e)) (q (w 0xe5c015802d06ce 0x1ec03a807d1306 0x3840df8126946b 0x1a42bb8a3510ba) (w 0x2404015802d0ffa 0x267a4e2c9c51036 0x59251ac4b90d76 0x10c41a483971bbe)))) (q (q (q (w 0x154c0ab882d0326 0x74c51a85630ac2 0x1b1c093831711c6 0xac01689c501c6) (w 0x55e03e807b00ea 0xb456089370b31 0x217429b81658062 0x1b1c0c781bf016e)) (q (w 0xb40348317025a 0x55c40b89010056 0x29c42108bfa8327 0x204401083c91c52) (w 0x110c40741d39012 0x28dc41381d30d8f 0xac50f83571416 0x205c0c987fd0062))) (q (q (w 0x1d0436341d382ae 0xac408802105ea 0x238c0e988170062 0x14a442e882d037e) (w 0x240429385370a6a 0x64c3fe8157102e 0xf0c20683d086af 0x1194269881b1692)) (q (w 0xd5c2cc859d0ae2 0xc4015802d031e 0xd5e0ab88171202 0x28c60c8e231261) (w 0x134c2b885970126 0x5945608ae71036 0x240401888110042 0x51405b8817020e)))))) (q (q (q (q (q (w 0xb41ab812701d6 0x28e0ab81930056 0x24e419081d311c5 0x28c2938535105a) (w 0x49c09680b717da 0x205c0c987fd06ae 0x2404015802d02ae 0x3d40cc81108147)) (q (w 0x270407b8ab282af 0x64e35b86fa82cb 0x287c00a81d715d9 0xa0425c8dfd0ffa) (w 0x12343568497061e 0x22c2c884c912d6 0x44c088885d125a 0x3dc67e816f02ca))) (q (q (w 0x149c03e807b00ea 0x74e1bb890c82cb 0x260c1cb86b10a4a 0xd5e03d807500fa) (w 0x3a042eb86310b91 0x1c34416830b0d46 0x74c58a8a650e16 0x1efc5358983072e)) (q (w 0x26cc68f86c30786 0x15c403e807b00ea 0x74e018802d09a6 0x20b40c98f311db1) (w 0x24040e988170a6a 0x15dc26441938a4e 0x14d449684b9091a 0x149c03e807b00ea)))) (q (q (q (w 0x149649a882c87a3 0x206c293890107a2 0x59405b80f7147e 0x288c0c989011036) (w 0x58442e41658146 0x10c432b80648327 0x227448043d188a6 0x1b1e0518a230baf)) (q (w 0x116a44ecaf10971 0x15842ef84310c3e 0x12e41878cc90a42 0x1a9424a833d10ba) (w 0xddc0d0848d0d5a 0x165c26483971bbe 0x21fc1c983911356 0x842bb8cb90d2e))) (q (q (w 0x3dc0b289011012 0x1b1c49680a31446 0x148603a807d00f6 0x332433185df1615) (w 0x21fc26486a50d8f 0x3dc16f830f0aee 0x2e0c0d5859c926f 0x27160658cec92d7)) (q (w 0x240429089370ff9 0x582290c0a31446 0x28d653584610a36 0x16640c781a110ba) (w 0x148440d84d30ae2 0x240403d8031005a 0x14860b280a31446 0x134c230851b03a5))))) (q (q (q (q (w 0xc401689371036 0x28c511890100f6 0x74e05187fd01d2 0x2b0449bcdfd10b9) (w 0x205a59cc0b719fa 0xb44d98d2f1c5e 0xd5a4d9c0b70062 0x29ac23084ad0a36)) (q (w 0x6844d9885d1bfa 0x206c26985710b32 0xb405b81d31672 0x288c480807b0062) (w 0x27820b2c1650146 0x10c20e9c6e71972 0xe5c49686e91026 0x1d42bb8cb91382))) (q (q (w 0x206c0e9807d00f6 0x1adc01686b109ae 0x288c0b285210062 0xc3a051c9010146) (w 0x132435686a50d8e 0x59607b857710fe 0x74e513801d0b91 0x1a421abc1ab1735)) (q (w 0x84457f45218c16 0x3dc56c830f0502 0x288c0b289008d8f 0xdac210810082cb) (w 0x4d440f8c1b0c7a 0x1c940d081ad1012 0x1cec3c787550e42 0x20440d580210502)))) (q (q (q (w 0x18f629a8e370332 0x8244b98d5b01e5 0x1ff450582330fea 0x38dc31e834f06a6) (w 0xbc01588090a6a 0xa0439b81ad100a 0x6ac40881990042 0x287c0fc841681e7)) (q (w 0x1cec3af8b110226 0x204401087350e4e 0x205c0798a1b06de 0x206c05183ef09be) (w 0x1e3c0d081ad02ca 0x840cc82810e76 0x20444808a230356 0xbec0c3899481e7))) (q (q (w 0x8cc18a84511cf2 0xc4017802b005a 0x12846fe849d00ea 0xdbe51a84da830f) (w 0x1fd410888230d86 0xc40168dfd030e 0x6b4402818f00f6 0x128448081a110ba)) (q (w 0x26fa0c3c81b093a 0x105e40488110082 0x2bb410a8d8b1045 0xbc08980cb0176) (w 0x206c0cc81ab0062 0x28c28681870ffa 0x3cc36281650502 0x2404511830d061e)))))))) (q (q (q (q (q (q (w 0x282c16583ac88a3 0x1ac451d882d06ca 0x1924220463d8d6a 0x270c2338539078e) (w 0x9641b88dcf0ce2 0x143c0b1825500aa 0x118425a8339085e 0x136c2b88a3514d6)) (q (w 0x89450d83970c7a 0x1fd4228810f143e 0x12740c387fd082e 0x1dcc079880f0a1a) (w 0xa0439d80730f1e 0xb4186830f06ee 0xc440488110042 0x1b1403e807b00ea))) (q (q (w 0x63c0b2881b0146 0x6b440281990356 0x240451181a110ba 0x84210872081e7) (w 0x1fd20c3c8091022 0x956571822593ee 0x287c0788391030d 0x7dc59a41879446)) (q (w 0x1a4a140c8091022 0x1fe4236861704c6 0xa5c16b82cb104e 0x1f9c14087f5046e) (w 0x6ac017802b030e 0x24040d688050332 0x288c0798109143e 0x206c05184df101e)))) (q (q (q (w 0x280c411441782ca 0x280c16b8b36885f 0x1106017802b046e 0xbc01582d7046d) (w 0x1fe4131839e88a3 0x114441382370596 0x1f9c14087f50882 0x105c40b850d030e)) (q (w 0x20244088021143e 0x28c362802f0056 0x6640d581651036 0x42448081ad100a) (w 0x274a0c3ca2301e6 0x10ba140c02b005e 0x30f21cfc02f0c0e 0xf842f286a90b6a))) (q (q (w 0x9ec39287370f4a 0x845458211045e 0xe7c21788091022 0x205c5f682810fea) (w 0x28c01783ef09be 0x6640d581651036 0x42448081ad100a 0x1ff451180f3021a)) (q (w 0x1ad41b740f3830e 0x267c03d8031005a 0x594072881b093a 0x68442e80a30a1a) (w 0x1b140c78a231202 0x4364ca82fe8213 0x61c3fe80f30211 0x1b141ec8b0481e7))))) (q (q (q (q (w 0x137c0178db08213 0x2dc54f87f5062a 0x137c40780f30212 0x10940b2881b0146) (w 0x25c411641099446 0x61e02088b9150a 0xa061d083791c41 0xa0414b82371899)) (q (w 0xbc0158117016e 0xa064718a230d8a 0xbc01580411639 0x28c26f880f0502) (w 0xe8414b81651036 0xe044718a2301e6 0x426084828191c6 0x42425a851b0219))) (q (q (w 0x28c24e8031005a 0x136a084c1651036 0x1ec018802d08c2 0x2a7c3fa410d893a) (w 0xbfc17c80b7062a 0x3cc511810d0d6a 0x206c05184df101e 0x426140810902ca)) (q (w 0x195412982d104dd 0x158455c8431104e 0x10c2086c5270aa6 0xa061c3826f04a6) (w 0x15c4413849f05a2 0xdbe08685991572 0x270c2fa86710f7d 0x373c71183930cc6)))) (q (q (q (w 0x133c2cd846f162a 0x2044010849f0ae2 0x203c018802f1012 0x1d403e839709be) (w 0x15bc413437980f6 0xa5c16582d1165e 0xde41408387901e 0x14e429586ef0de2)) (q (w 0x1f41cb810d06de 0x137c407807b00ea 0x24040b2881b0146 0x1ad40ac81b88503) (w 0x34c42b884db160a 0x94c413826d04e2 0x2404018802d0caa 0x566407881b093a))) (q (q (w 0x136c3618d3b0f7d 0xc40168d310ae2 0x3aac377837884e3 0x10c424f85710b32) (w 0x56413888270cba 0xa0431889b9070e 0xd941cb8a0b021a 0x1ec03a890b069e)) (q (w 0x203c24e86c500fa 0x59440d80a309be 0x1ff4416836710ba 0x43607981091202) (w 0xb437e86b11de5 0x10c20acc07b0062 0x5642a8855f1a0e 0x5660b2881b093a)))))) (q (q (q (q (w 0xf640fe889914fd 0x194c32c87f90862 0x18c413888270cb6 0x3cc480810d02b2) (w 0x28c26f880f093a 0x4243fe81651036 0x4363188efc8213 0x566178897f102d)) (q (w 0xddc54589eb0fe9 0x56452b87bf0a3e 0xb437d8efd1c86 0x16642b886e505e2) (w 0x143407981651036 0x2c40286c50146 0x24045118109102e 0x29645cf882282b3))) (q (q (w 0x562138c02f0b1e 0x1fd20acc6e51b82 0xa06413821113a2 0x1efc0668433142d) (w 0x17b425684ab0d5e 0x2044010848d0d66 0xa021b7ce37005e 0xdbc52b87bf0cd6)) (q (w 0x38fc36f88cd0cc6 0x16742b884650aea 0x201440d802d0b32 0x3cc426d42818016) (w 0x1efa1b7c031005a 0x1acc2f686af0bb6 0x198c2b8836f091a 0x38fc36f88cd1306)))) (q (q (w 0x5644f082810a4e 0x3cc0b2881b005e 0x205c36280a30a1a 0x5664808a230212) (w 0xc40158b5b0955 0x103c1e188a28503 0xa0424684db0d6a 0x14d4018802b005a)) (q (w 0x35cc2ce84650ae2 0x206c0ac882d0a6a 0x28c28680f302ca 0x240408488170d8a) (w 0x2b3 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(5,5704785945),(6,14227611672),(7,2064508),(26,2069021204715794676776979965050886),(33,653663775507530689626870317060),(34,9740205143287027277828),(35,9740205152083120300036),(37,8154023897059201384501),(38,7674750867053080813713),(40,92369178460297),(41,109961364504713),(45,66498742336049359281422377),(52,15033958553),(54,66498742336049359281397801),(57,14942214005766452543494),(59,8855234388183685071007),(64,869290396399935622),(72,53332622581777),(79,1085493967523553417),(80,941353488532947089),(81,123159798931577),(83,17281931569218000418382373299574325252),(86,549493036112060435),(90,46730989215763),(108,1825629815405912092242252031639556),(109,13958232696298328957006146992294903812),(119,382823562593116179),(121,8264825966390394896417),(124,138551351525548),(127,10256777031044749778962),(128,414377898519330841),(129,10604445847),(130,7416487432919978786868),(132,8265100695314453438514),(134,16980074605),(140,37178011110860853065515028),(141,563007134603255876),(142,109961968525449),(153,168800326667042988341923648877380161896454),(157,10404391531424638001170),(171,53328394526740),(172,8264956580126377582642),(173,1085497264380551230),(174,8892393605752958591133),(175,6862909458232288379020),(178,123155503964247),(181,4161019935),(183,47830836387860),(187,52230963503135),(193,56630687899689),(195,20106683019793384624309872410663002128),(201,990879889287708700),(203,57181517660167),(205,46732801359877),(209,983105),(211,99517144965148),(212,972894630923624596),(215,544996584988418116),(217,170158465148612393566655185698163794165764),(220,1067482316853887130),(226,1080966173539827765),(228,7121285486749087375494),(232,828761843413196868),(233,4464598511778985164805),(234,4169450606599229276177),(240,60478978506777),(242,468400752545832995),(259,193140711459882176623574925321),(268,10847144907794660253730),(270,11678318759),(271,11678310503),(274,7121222426456015036456),(281,7121258459103539544200),(288,184663529318678545),(291,499956736397221924),(294,6044420522707795552963828151255075),(298,58337054117527675178754068),(299,128655344099495),(301,98531918798011668768522248),(308,414377900129853445),(312,39548894090358733536614879545690677341),(313,584366036113370907830417334406),(324,1085497268273725648),(325,3959808041),(327,16040427691),(329,131957436268711),(333,9187446939188964409480),(334,508967238012100653),(337,65289853518014216452341897),(338,117657744146517),(341,1139513520867254366),(342,238708374248824851),(345,255039224581520290294152691716),(347,815249399290175517),(349,132507057365116),(352,58337570675921678262050950),(353,14966554779),(355,8892159402078050238600),(361,382846104058011673),(374,549493036313698323),(375,2271904730338006004671604628725799),(382,116010826244244),(397,64685353669682203919294489),(398,139104999874656),(404,20272998828069695527951564486786695198),(405,9261332999074456600724),(407,34636696854548),(411,3570132465858263811203232050970677),(412,104466155389082),(415,62125427204134),(416,50583642480660),(418,4464621033075656900646),(427,436900842579345425),(430,53332018831380),(441,14361501719),(445,65288783476248604570755222),(447,562997787881611289),(450,815249391236620296),(452,3959676953),(455,262474119257666047147497807938),(458,58337570657900681810362502),(459,837765198806908986),(462,563009334029287460),(463,7933005249445364572201),(465,563012082002993172),(473,67),(478,1613958),(479,199),(480,1728646),(488,9335119974265152184455),(490,11953868503918762827780),(491,70730277996751719241498825),(493,14228750533),(495,2454426607009606120078737112637446),(496,179226167279687),(497,179227241021511),(498,179227241136199),(500,14362935495),(501,15436677319),(502,15436792007),(511,1053966022695166087),(515,68727664943196),(516,596756620176973391309191848070),(525,59380540481577),(526,67793143081153682580200889057141964828),(527,14942340130748496445506),(528,14647012061240331747334),(529,1679494),(532,1112510068535361684),(533,1794182),(534,1925254),(536,128657491853447),(538,1108004270019068056),(544,64987179264691595255947369),(545,972894081235075208),(546,136903762026592),(548,102816485187668),(550,13423386765),(552,132504104542343),(554,11275280489),(555,8486367031559866286116),(556,7121285482350571102342),(557,18445188629502782599727253331441336326),(558,1008921229187940496),(559,16711876807),(560,123160269373598),(561,131957436268718),(565,2292187140848167779548963253985286),(570,12396644407632368042000),(571,12396716465226405969936),(572,18611139252880031170941630281695674372),(574,8892393621698360484041),(577,74960522070064161944240280),(580,7),(581,3837337145231112699925),(589,14647120165776485146642),(594,139100771688560),(595,468421096061042709),(600,4161003547),(603,47833118367769),(617,999917878962077846),(618,7969961829224554741819),(620,277332120402588647808542720046),(629,9298118379386583351354),(652,4501428942933745917978),(654,1825580282690812405835944039596036),(656,544997684701429808),(658,120958829518972),(662,53332421115933),(674,2150173130585465956269840052797468),(675,66528037330980),(679,1013428127954018461),(682,9335038892430503157908),(685,34636696854536),(691,29319919527919614859747397),(693,1071983719337214118),(694,8389533788),(695,4169450606599229481008),(697,53332421566534),(702,468403501526229000),(703,64383048193591433140961316),(704,68009936495060139323367560),(705,12913153249393756520478),(708,138005420974249),(709,122610177982622),(713,92919000629276),(724,8892344075504718520480),(732,68725584339012),(734,53332488216599),(747,123151141478425),(755,31435650392684366317953041),(756,65288783381669163500552242),(761,99516071190556),(766,7382818857),(768,508963389251969097),(790,12349415559),(802,68727664713805),(807,864783491727204389),(818,10323015092612445390802234088533407480576980598788),(820,4169450608248966471721),(822,4169432591649152032809),(827,13503521126143666995246),(830,9187491964736656031880),(831,131407344877742),(836,8389484636),(837,1067482317055287474),(843,53332152926233),(867,215423330120072092147719020560),(874,18777495598732707710884511605890203654),(876,563003834994483250),(886,3355828265),(896,4169432585602844958740),(904,10219793473103403728900),(905,14352044320389790793794),(906,14499438098204019703812),(907,118779396932024072482635780),(908,7084310916763327463488),(909,14647012050793696116740),(910,14794586003383372529668),(911,14794766178158820032578),(912,14610172612439680614406),(913,15089733908562725355524),(914,15089787958356128956422),(916,1460496911638618596537382763282436),(917,3252489),(918,3350793),(920,3219725),(921,3837125451857222836232),(922,14351918195407746891782),(923,14462598659850004201478),(924,14757800630218742456338),(925,14794640053176776130566),(926,15052948535398095282194),(927,149741523498488979248837703033949887004678),(928,299610809094485494720364838918),(929,1040440371412713497),(930,17614380554937997392819078959513059334),(931,13422764137),(933,3252503),(935,3350807),(936,3219739),(937,14610226646838981910546),(939,3350811),(940,6789194545578533593127),(941,1523779),(942,14499438113597450928132),(944,3318049),(945,3350817),(947,3252517),(948,3285285),(949,1338767792904755849467804898082820),(950,3350821),(952,3252519),(954,3350823),(955,3186987),(956,3219755),(957,3285291),(959,3350827),(962,1085497266528428201),(963,3350833),(965,3219773),(969,3350845),(970,79),(971,207996898847158477818741964804),(972,3219781),(973,3252549),(974,3285317),(976,3252551),(977,3285319),(979,1085473624947933318),(980,4612122914324044087316),(981,14610298737421724516418),(982,67077793472574),(983,139105066533019),(984,15053020595190753755202),(989,3219805),(990,14499618272979467206722),(991,1884262),(993,869295893890916489),(994,168796006615221842187011064880922290601988),(996,436900845800628241),(997,1753174),(1001,95668115996806),(1003,468414498118631429),(1007,2231297812705927082974866890162182),(1010,120960574455942),(1011,4161183782),(1012,4161183766),(1015,307042983687591156904517713964),(1016,68010268698585251703890069),(1019,147019264542819252478925025459944450015272),(1024,486445940065509412),(1027,990909029164671124),(1029,64382089016960940734840968),(1035,1736788),(1038,1139545958205792390),(1039,8389492828),(1040,62129319518230),(1054,277332120255001184419984195630),(1056,972895724596158505),(1057,563017030879158357),(1060,47833453936665),(1062,117110136283164),(1065,30831076779917153740898320),(1066,2069038538597128882140475176304644),(1069,1121517267924459716),(1070,1277980),(1072,139100771557460),(1075,8634067138275356352716),(1076,69521130536906402029600793),(1078,544986138151559204),(1080,7859155248046590361624),(1085,1376296),(1087,53332152991766),(1088,47832111562777),(1091,2761029),(1092,7583686697),(1096,9187487471585543520408),(1097,3800358068347996520473),(1099,463910896545333273),(1101,51683154124822),(1102,990910679572979860),(1103,468418894219214865),(1104,544994934244581429),(1106,215427259165951390382534369286),(1107,391859901724598297),(1109,9335137995265026687150),(1114,1474612),(1116,4464440855001540362265),(1119,55616823314320982133874725),(1120,436896996167753753),(1122,3837386691975651516454),(1125,436889297707253777),(1126,901179),(1128,4169432557562143842312),(1129,68726725288021),(1132,4161151023),(1133,8117540287063126081677),(1137,1572928),(1139,16911982642),(1142,139104395681965),(1143,4169432575154531385361),(1148,1638472),(1149,9224425999028509573298),(1150,67075712704547),(1152,1835104),(1154,20272877111327036847822922295124475908),(1155,12080619585),(1156,88521223381088),(1157,138551351476359),(1158,135802438246554),(1160,71939019177761330239701044),(1161,10256777042040805589010),(1162,2031736),(1164,14647012061241271173124),(1165,136903493427353),(1168,4464602998332289523737),(1169,57180846399524),(1173,653663775470538107444107870224),(1174,954858789118541908),(1175,11274723348),(1176,1582186419313723367543556622385158),(1177,468428243020881925),(1178,16980345019),(1179,99515802222620),(1180,11275509813),(1181,139103321940125),(1183,563012082405548100),(1184,436900847076057105),(1185,252568180981036273154440478736),(1188,61027056500783),(1189,8117526747124300193932),(1193,1130509621490065561),(1194,544751954856225219438200324230),(1195,7248609347),(1196,8892199941072772898950),(1197,68727060733981),(1198,18777455033912895575613404329927639046),(1199,1121523315909394600),(1203,4464620998986635198472),(1204,508960089374457885),(1205,153825244086829875345467957825136062767110),(1206,508963939410526255),(1207,136902151176373),(1209,193138594917351635189179219972),(1210,563003285440184393),(1211,17044376592404),(1212,549493036313624595),(1213,1582186420220897410657437207363590),(1214,1393949039853733156280396768045835295937208326),(1216,2150158270771006118228631549427716),(1217,770107),(1218,12148162581),(1219,163421989087109479419942584324),(1220,869299193835290793),(1221,959367887847833753),(1222,139102985781292),(1223,1121531561441239193),(1224,101166882299943),(1225,18777536198219676280431294076728623120),(1227,563003286043754525),(1228,57179973951495),(1229,117110136447129),(1230,495453140527923222),(1231,117110136520861),(1232,193140408490553001469529890820),(1233,8892199942721033724057),(1234,136905708019865),(1235,51682885648409),(1236,1139548160517644445),(1237,53332488675360),(1238,508960090381541449),(1239,116558433640501),(1240,117110337872025),(1242,16711999672),(1243,139104999874717),(1244,68726725288027),(1245,972894631594459205),(1246,16711999704),(1248,51682885672985),(1249,2150158270771006118235229424582662),(1250,29140413784069),(1251,136903627808952),(1252,8892199941072772923526),(1253,136903694753973),(1254,7121285486748886106246),(1255,88859811156718598131875874),(1256,1085498366040219817),(1258,66527836299334),(1259,833265447134036008),(1260,2150158270771006118239078185058310),(1261,8117540287062857916569),(1262,11695533009446803488774),(1263,139102986371253),(1264,1523770),(1265,1260133676137016486613792449665718410421600262),(1266,2292169806060471327447708900499462),(1267,136902688047257),(1268,12550865077),(1269,106115422920873),(1270,7121258456903374553112),(1271,833258850064269364),(1272,4169450606599229218833),(1273,9187451444438664528022),(1274,7121222428107295891592),(1276,797230050293841964),(1277,136903694753945),(1278,1966192),(1279,27204003916433218269806615),(1280,436895897662758932),(1281,127008023060646),(1282,47834460618772),(1283,68010047216041584393093256),(1284,7121132337415466491924),(1285,1409068),(1286,7121271967702794297488),(1287,4501424435484351152165),(1288,131407344877759),(1289,869294245496037512),(1290,869299743993495686),(1292,972888031773270150),(1293,483350),(1294,66527366250532),(1295,3557064724),(1296,7121285478501676425350),(1297,1245208),(1298,136903627808920),(1299,66527702081572),(1300,8523368657784919367830),(1301,959366238378991769),(1302,237708971094869580593655521284),(1303,8117526774614976528525),(1304,68009936274352964679122969),(1305,1139543210835943593),(1307,139104395952301),(1308,101167217672250),(1310,10470006837),(1311,1523734),(1312,14227775553),(1313,136902687924377),(1314,67076719566910),(1315,7584145446),(1316,68010047053911997807755400),(1317,6510305342),(1318,563003285440069652),(1319,1736769),(1320,1121531561642467481),(1321,117110337872029),(1322,1071965574106505318),(1323,8523395679382683590806),(1324,508966138500931664),(1325,7047484995257253568648),(1326,139105000103980),(1327,1013416030641660057),(1328,136902688120985),(1329,1076461477756739720),(1330,6308741171),(1331,106113677860892),(1332,51682885672982),(1334,61030076842052),(1335,106115020071065),(1336,46733808017427),(1337,59380608065572),(1338,1121506819946389657),(1339,905329639786094745),(1340,1085478024068276377),(1341,130857387614409),(1342,9334975845334053494932),(1343,1139531116543770772),(1344,7121298991500185829529),(1345,869299193029795985),(1346,463910896545333256),(1347,56628070391844),(1348,409607),(1349,56629009989673),(1350,4169401049959085973529),(1351,50583239565331),(1352,67627213717540),(1353,328785314464317460),(1354,3837138964855463813125),(1355,1085497266528592041),(1356,193138595101796555179694358532),(1357,382851052867067929),(1358,1108016363505762406),(1359,328785314934104084),(1360,117653918883860),(1361,3578997135614385790996),(1362,50583239729172),(1363,47834460659732),(1364,16711868617),(1365,468421095054409748),(1366,436895897998303252),(1367,436895897998499869),(1368,508966137225617444),(1369,3579096243393221804052),(1370,1062971021853065389),(1371,59380540809289),(1372,508960090381426720),(1373,3579051196402905620505),(1374,477900471397238360324822179861),(1375,106115020243113),(1376,50583374045204),(1377,16846364856),(1378,96768366002185),(1379,153825742405334092676031109087219173867524),(1380,445906946349367316),(1381,544758000333760900841534439432),(1382,959367887847833757),(1383,139103053717600),(1384,72845935074565467380719792),(1385,436899746758762521),(1386,869292046472691846),(1387,56630687899686),(1388,47832916967449),(1389,86321931657268),(1390,9187564039926101622977),(1391,414377898519330836),(1392,4169432588350818648072),(1393,3557105684),(1394,1085473625820471456),(1395,67626139820052),(1396,1139527815324213383),(1397,563003285440184340),(1398,1697253593662491852804),(1399,382835107532316680),(1400,14161453204),(1401,3837359656632313847816),(1402,10469466165),(1403,1112510068736827588),(1404,10256772556582583205911),(1405,3557081110),(1406,1121514519011066008),(1407,3763460089245669244944),(1408,12550840468),(1409,106115020169364),(1411,29924234800717893378031620),(1412,869299194036592809),(1413,15973015654),(1414,1139548160853246157),(1415,5838954521),(1417,4169459615997977026599),(1418,8389378110),(1419,120409073868828),(1420,959377232891158662),(1421,16980345011),(1423,3763523139640452431888),(1424,14361993223),(1425,109407246131222),(1426,67626139820100),(1427,468399103009906696),(1428,4169450606598088400937),(1429,414379000178581533),(1430,869292046204256390),(1431,900812293511520361),(1432,2292135137391735948499672895717382),(1433,152464114619146117260595541753880369037318),(1437,995414278663643334),(1438,9076793500193768792262),(1439,544994934244581412),(1440,139102516584605),(1441,12818817118),(1442,47832917041177),(1443,549499083426406450),(1444,50583374045252),(1445,972891882211819529),(1446,414377900465627161),(1447,414379000178581529),(1448,869291496448458905),(1449,1139546502323675209),(1450,8301940138067320078360),(1451,16980344890),(1454,1338767792904755858476653420265476),(1456,1085473625417818272),(1458,56629010014249),(1459,1108012510113939515),(1460,9999654953),(1461,96768365756455),(1462,1582191371074175674986433171587076),(1463,2251510887994791519974630409420804),(1464,1108012515215065199),(1466,46732801286169),(1467,999920077515260000),(1470,7969714099905477402633),(1473,2292174757820739162940200003551238),(1474,1237051),(1476,508953492036362276),(1477,540388671385284996306840201641253796888580),(1478,16711950551),(1479,12349513749),(1482,16845807764),(1484,973055026870041147377426382884),(1486,16711868600),(1489,3837107435809445978117),(1490,4169292949822187536409),(1491,436871705521192977),(1492,262472608284849956899566780422),(1493,16980345051),(1494,240183944110082217846822346772),(1495,468421095389954068),(1496,382846103252664340),(1497,382835108740366361),(1498,6912786473),(1501,67077793439806),(1504,153825576535818068200833542486939473788934),(1505,262472608284872478747336753158),(1507,1260143205206608170497214324796108801478541316),(1508,56630553681956),(1509,508953492036362281),(1511,136904701427880),(1514,62129319690299),(1518,486445940937695273),(1519,1139548159443837101),(1520,2271892346101135253292025345753104),(1521,59380540547113),(1522,905332385880088645),(1523,1677885447),(1525,62129588469808),(1526,53332421550100),(1527,67103352950434535405985812),(1528,62129588469796),(1530,67077793439838),(1531,869295894964731967),(1533,14610330273065281896514),(1534,65289816597522066475122840),(1535,468400752277348360),(1536,468400752277266437),(1537,277332120402588647808542720049),(1538,98531291685284252786163750),(1540,7583785007),(1541,5704802324),(1542,36876074803851928086536213),(1543,6510043167),(1544,119989023854029137942831110),(1546,1926992330709070757955680631570436),(1547,1947304459941199242945950717706246),(1548,8187551775),(1549,53332421550106),(1550,52232909922324),(1551,427859558866821140),(1557,105784551419031454325391380),(1558,10883876259756947587076),(1560,436899746557763616),(1562,2515281263158786803703400460992540),(1563,46734747738132),(1565,3615787041520936583203),(1568,166075409153982030377393622755871522078724),(1569,11695532999000167858180),(1570,508944695272267817),(1573,2474733778134237263694490285244422),(1575,2147688455),(1576,468430990793293859),(1577,53332421550112),(1578,8187830331),(1579,3837251552646923583513),(1581,14610379787920023584796),(1582,468400752277372933),(1585,508960090381066257),(1588,59380607557667),(1589,1765453939110707206),(1590,193138595692164431928665178116),(1591,8052374124126931631161220175904774),(1592,144294679113638350865364395617479913684996),(1597,6174711875),(1598,31433584114150981452881941),(1600,563017031214661709),(1601,563017031214604365),(1602,53328394526728),(1604,58830851776553),(1607,8892344074404871348384),(1608,279802861439459256778939826182),(1609,122105640140007374858846224),(1610,549471593488007194),(1611,105565196886075),(1612,67074169061402),(1613,468421093242339333),(1615,67072289873940),(1617,3837206520499141795848),(1618,40046908306449711013435598026268213301),(1619,9076798001593969721415),(1620,2150158272886626212480041504374800),(1622,2271870063785038429046003174899716),(1623,66498447125093785481150608),(1624,59380809400388),(1626,56628808663081),(1627,6912696361),(1628,6510272571),(1629,563017031214702677),(1630,549500184615862322),(1632,486445940535369796),(1634,563007134602993705),(1636,67077592064087),(1637,468430989316923400),(1638,563012082338537545),(1639,9261373532570816012486),(1640,117110539198617),(1641,508963939410493478),(1643,9777152703221035737092),(1644,1769950940862922756),(1645,262469585527588075253608267780),(1647,184665178854596613),(1648,34156250072247176593457220),(1649,4058752127208773902383),(1650,3911146645022183063623),(1654,29140413743109),(1655,215510050996295),(1659,1744450649112204177523799582883844),(1660,1182071540368334500109677942478795286432129030),(1661,139104999973077),(1662,436896994557108244),(1663,153824911901540238392103666090521324027908),(1664,3800470659438259503139),(1665,463918593730748441),(1666,436896998315237396),(1668,869295894494970001),(1669,60479649800275),(1671,136904701550793),(1672,136905707823257),(1673,109407715909654),(1674,7382745179),(1675,18777536198217863039293849016153014278),(1676,2109623164542644889250220908724240),(1677,304556826521888394964130463750),(1678,18777434768835057305868570759885094918),(1682,51682885673030),(1683,837768490630062117),(1685,139104999874588),(1686,2271870063785038429046003443376148),(1687,9076770979996205891736),(1688,508960090515644448),(1689,68726725304412),(1690,12027736556553041010760),(1691,7584145478),(1692,563003286043729945),(1693,508966138433773641),(1694,279807999890746491212096733190),(1696,118779396986073866154590212),(1697,49516217569339215357416406451875053602),(1700,563009334029287492),(1701,563012082740928553),(1702,972894631594459229),(1703,136903627645081),(1704,869295894963937313),(1707,982944339723124794798035222532),(1708,382819713698390024),(1710,973046562987099060803037364230),(1711,136904701427878),(1712,12147122197),(1713,81915763957768),(1715,463918596079820825),(1717,9187446939739324203160),(1718,1121514519011049624),(1720,193138595286318047908881178633),(1721,563003286044188704),(1722,463918595274252313),(1723,136902151151794),(1724,1844859075298320367636),(1726,136903694753961),(1728,53332622319625),(1729,508966138500227081),(1730,46857153055948558150017808277369405452),(1731,16980517099),(1732,1085473625216458918),(1734,486445938924494889),(1736,53332421509149),(1737,53331682893845),(1738,16980475997),(1740,544517585847191891237047706378092750979090),(1741,59380607639588),(1742,2292182181833754626959051877195782),(1744,486445940065468436),(1745,8052280036755010774952832925745156),(1746,29139474259987),(1747,29139809804307),(1748,563009333223923732),(1750,62129319551012),(1751,138551350435869),(1753,562997787881611284),(1754,62129789788198),(1755,3959734294),(1757,62129655570468),(1758,118479231764679692147359750),(1759,990910679573217414),(1763,68727060881470),(1764,67077122039855),(1765,4058752127208774099017),(1767,8389509214),(1768,8117526774615245389972),(1770,262470492037462823641966329862),(1771,3837359656632179630088),(1773,436896998315434013),(1774,139102516633628),(1775,12148170810),(1776,12349513786),(1777,62129319616557),(1779,1523835),(1780,1067415241476603984),(1781,7248306212),(1782,46734747705364),(1783,139103993299117),(1785,468428242215673861),(1786,815249391236620310),(1790,99516339626068),(1791,139104126631980),(1792,46732801245209),(1793,436871705521209361),(1797,56628405936150),(1798,56631157571625),(1799,12550840341),(1800,12064494896574430781444),(1801,119988322805682997972582406),(1802,328785314934104086),(1803,117110539198621),(1805,842269899086995596),(1806,1121528811319795872),(1809,8188051503),(1810,990909029164687508),(1811,486445940065509396),(1812,544994934244581396),(1813,132507124736176),(1816,508966687786893403),(1818,2292174757820923607862939163631622),(1819,50583239335955),(1820,468421093242380293),(1821,486445937917722644),(1822,102816686710932),(1823,483366),(1824,3837359656632314044433),(1825,16980590797),(1826,136904701288617),(1828,563012082808160292),(1830,47832916992025),(1831,68725987008574),(1832,139102516633757),(1835,101167217746073),(1837,2550341651),(1838,990879888884989980),(1840,27490341003283),(1841,959372835650085017),(1842,468403501056442376),(1844,31435871780660140518457367),(1845,56629009915926),(1847,1582206226354241226135316910358532),(1849,117108257234972),(1850,225203073663139875),(1851,101167217713180),(1852,959369537316626589),(1853,102816686710805),(1856,139104060407995),(1857,508963389050642454),(1859,119857371897885),(1860,486445937917763604),(1861,7121298997547969519769),(1862,53332622417941),(1863,7584145449),(1864,959372835650158745),(1865,106115020243097),(1867,9187478466035421749398),(1868,463922444504809545),(1869,32071134673644622428321234520367431733),(1870,7121298991500185804953),(1872,15089995133836471926812),(1873,382851053202612249),(1874,507911),(1875,49515893021059882311932294552961187875),(1876,139103053717532),(1877,53332622811168),(1882,990910679707459718),(1883,508966138097770532),(1885,12483272757),(1886,12482682909),(1889,9224480051020600803506),(1892,16911966261),(1893,12885925941),(1897,972894623742074901),(1900,1108004270019068039),(1902,2535581008456349590017015153819654),(1906,121510330073116),(1907,995357646566006816),(1911,1139528917520195737),(1912,869290396399902854),(1915,10469515317),(1916,302091223419751159163781742658),(1918,16980476091),(1919,12483723329),(1922,139104396091436),(1926,119988322751637602145714180),(1932,53332153114694),(1938,12482781213),(1947,6308945927),(1949,36876037964422372110426162),(1950,14362091587),(1951,31435650401695414199025681),(1957,463922444504834121),(1960,553999935684206630),(1966,114905475416096),(1967,240186060173051458759321526278),(1968,31435650401693764931584017),(1969,3579091739247999885385),(1970,31435650401695414199042065),(1971,423386199232077855),(1973,990910679572709459),(1987,31435871780657390397308966),(1992,14499438113598524669956),(1999,3652860692343604428804)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2294978 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8412c89dd06e1 0x7ac39442819012 0x14dc14087f903e2 0x35cc2cc89831b02) (w 0x5400588090042 0x209c231827086df 0x260422884410c3e 0x98c0f881eb0fea)) (q (w 0x1f440488110042 0xa045d6822483d7 0x14cc29b81eb1416 0xbc01588091022) (w 0x545f6800b100a 0x287c08880f106de 0x7ae1f78aef019e 0xac2ce8be50965))) (q (q (w 0x7aa112c0cf0062 0x5643fe82250a6a 0x3cc08488170a1a 0x288c05189010d8a) (w 0x1492079c1651036 0x26142568aeb0a4e 0xb7c3fe86ad05ba 0x1f407982e7072e)) (q (w 0x426480807b00ea 0x1ff20acce1710b9 0x7ae07982df1ac2 0xf4384867515d9) (w 0x44408b8305006e 0x89617582e90d4e 0x7ac11281a102b1 0x136c40786c30f7e)))) (q (q (q (w 0x424496849d09be 0xc401685710af6 0x206c51180a31202 0xe5c16f87fd02ca) (w 0x1d403e80f305ce 0x137c496410980f6 0xdc00b880f095e 0x1f403d80750226)) (q (w 0x3140ac892c83d7 0xd5c57681eb019a 0x388c3858393060a 0x288c05189010212) (w 0x1ab435381651036 0xb7c3fe82eb05d2 0x1f407982e7072e 0xc02079c07b00ea))) (q (q (w 0x3cc084c0e3062e 0x154c2b0843082b3 0x7ae03480f282cb 0x4fc218415982b2) (w 0x5940b3816100c2 0x1c1c35a8b7082cb 0x94c5a1833b0da6 0x208c2bb81650dce)) (q (w 0x202c19087f507be 0xe5c50580e1037e 0xd9c1a7836510ba 0xac40488110042) (w 0x1ec03a8031005e 0x13e4407890100fa 0x28c07984e31036 0x5960f581590ffa))))) (q (q (q (q (w 0xe5c4d4855507a1 0x252c0b08cb90f5e 0x1d407081bf0ac6 0x1292112c07d00f6) (w 0xe5c5048d9308da 0x21741b1834d1416 0x1f403d8075044a 0x206c27c880f1202)) (q (w 0x1ff405180f309c6 0x59441681eb02b2 0x25cc14c822a82b3 0x16647b080fd1262) (w 0x30c053857714d2 0x184c0f88a1f01ae 0xb409283210fea 0xac40488110042))) (q (q (w 0xe6c40b81071202 0x56442e80f3037e 0x8e449c41658ff2 0xbc0158165023e) (w 0x27d20b2c0a301e6 0x112112c02f0056 0x824115822d011a 0x2024010872b0e36)) (q (w 0x8ac046822c808b 0x1e3465c837084e3 0x2b8c0fc80c3008a 0x66c11287f50c26) (w 0x205c07981071202 0x14141f7839b0dd6 0x56405186c50982 0x5960b2825905be)))) (q (q (q (w 0x1ff456d83170249 0x8960df802b005a 0x49411c80f31272 0x6fc017802b005a) (w 0x3d7c3fa436f81e6 0x894480836f0642 0x205c40488110042 0x28c276880f02b2)) (q (w 0x8940b2881b01e6 0x5960f5885d01e6 0x377c0798adb05fd 0x238c1a48ecb0ffa) (w 0xdbe42e8165105a 0x14141f786130089 0x260410489130982 0x1d347098a1f01ae))) (q (q (w 0x2044010871f0f56 0x41c05186c51012 0x20b429a8a8f05be 0xdbc112890102ca) (w 0x56440b80f310ba 0x205c29a8688808b 0x594416890102b2 0x5641e7881686f3)) (q (w 0x26e42488b46870f 0xde41c380450dae 0x282c74e87f505be 0x205c0b2882d06ca) (w 0x2174112890102b2 0x203a022c36f01e6 0x206c17a84ed0e82 0x840228b490966)))))) (q (q (q (q (q (w 0x205c29a80a31022 0x594416890102b2 0x3cc42e836f044a 0x1674045825a808b) (w 0x1e8c39d8bc3078a 0xa0c310880f0f7a 0x1c2427687490e9a 0x207c2ba881b01fe)) (q (w 0x2d0c2de8e4f0da6 0x1141bb87e90fce 0x14d41b78225151e 0x8442e8165105a) (w 0x28c48088091022 0x56440b80f3020e 0x7ac74980f2808b 0x14dc5c78ac081ff))) (q (q (w 0x3cc18b8159102e 0x596022890103d6 0xb426d85711305 0x59440d41eb8062) (w 0x1ad435d8ddf03d6 0x2abc40740ff81fe 0x1ff46ed881b09da 0x11407980a301fe)) (q (w 0x1160ac88171202 0x149c051c935147d 0x3241bf84ad105a 0xeaa079c48f01ee) (w 0x149c41689350732 0x1f403d84ad1b66 0xc5c09280b7091e 0x1140e5802b005a)))) (q (q (q (w 0x209a079c0f30fda 0xfcc40785a90c16 0x71c25684af0a4e 0x3dc265804510ba) (w 0x3fe4e08571091e 0x2cbc30c85a9104d 0x19e42f741598fea 0x18641ff8823104e)) (q (w 0x2c0c3fa81590c0e 0xc401780ff016e 0x27042b88045038e 0x3cc42e82251446) (w 0x167c20840ff85e6 0xf0c1e4880f081e 0xc401585271692 0x2c040364159808a))) (q (q (w 0x11ec0328a130fea 0x1d4018802b081e 0x203c02281c70942 0x2d241e184c1054a) (w 0x596179885d044a 0x59a0f5c78f06d5 0x71c26082a502ca 0x1140ac80f310ba)) (q (w 0x199c335838e82cb 0x1aba152c8091022 0xc0e4ce83030bba 0x1e7c231861f0f79) (w 0xc0c41183e30bde 0x204436982a503c2 0x1f4018802f1012 0x123c29f882701ee))))) (q (q (q (q (w 0x14442b8880f0b52 0x14241f781651382 0x564051882d0b4e 0x2704265857101fe) (w 0x71c1128a2301ee 0x11436280f310ba 0x123c26084a105e6 0x3fe52788e281e7)) (q (w 0x281a079c4a101e6 0x566015802d09d2 0x8cc39d82410fe9 0xa0c6158a0b0fa2) (w 0x3241c48e3f06a2 0xac40880211446 0x260c466858d005e 0x134a0b2c04501e6))) (q (q (w 0x260c2b8816509d2 0x206c0228031005a 0xc5c096416581e6 0xac01684e90396) (w 0x5946ef82b683c3 0x114079881b03c2 0x1046518a9282cb 0xa5c18a87f5165e)) (q (w 0x288c1f783ad0756 0x71c079881b03c2 0x5940228b1510ba 0xc4017856a844b) (w 0x1fe4131881e854b 0x8ac6478ae50a4e 0x1efc4208211104e 0xc543fa839f054a)))) (q (q (q (w 0x13941d683ab052e 0x1c1c3318225101e 0x71c079881b0ae2 0x2044404811910ba) (w 0x98e0b280450b1a 0xb5c3fa82111125 0x1a3215bc3ad052e 0x1ef439d863508e2)) (q (w 0xe4461587cd0fa2 0x2eec3358c8302f2 0x8430282b7104e 0x1142c688091022) (w 0x2b942314303983a 0x17d419d862f051e 0x208c36184db0d6e 0x139440782250606))) (q (q (w 0x24ec416826309a6 0xbc01683971bbe 0x1f403d80750062 0x3cc40d81e11446) (w 0x202408c885d038e 0x594022858d1022 0x24c1e2825a844b 0xf431381170f7a)) (q (w 0x139409b880f066a 0x134c3d087510e76 0xa0c3e787cd0fa2 0x30ac0788571183a) (w 0x38fc4c1838b119a 0xb417383891436 0x46440d80310042 0x1142c688111012))))))) (q (q (q (q (q (q (w 0x1ef43388b0a84c7 0x45c049825b078a 0x30744048811007a 0x134c272880f0cc6) (w 0x206c018802d0ae2 0x1f3c3d087cd008a 0xa0c01b8f9084b7 0x96c0da873b022e)) (q (w 0x1f343e887d50ec6 0x46438480211856 0x203c2c688111012 0xb42b884d309ca) (w 0x327c022881b0062 0x24ec1bb882d162a 0x4641318397044a 0x1ec03a88091022))) (q (q (w 0x784511858d00fa 0x217402280f31036 0x209a0dac80502ca 0xa943df8bd5056e) (w 0x198c26984e5101e 0x260c1c588cd0ae2 0xc401689e10732 0x2dc580807d00f6)) (q (w 0x59442e81c7036a 0x206c40281e11446 0x1284527804501e6 0xe5c5a1890c81e7) (w 0xb0c67d882d1306 0x3b6426986b10ae2 0xb42a7849d09ba 0x3cc49680450062)))) (q (q (q (w 0x59603a807d00f6 0xc545118d030fe9 0xddc56c41b5862e 0x72c18b858083c3) (w 0x35c414285e2844b 0x8443038e6b0d56 0xd4089816f036a 0x844f48b01016e)) (q (w 0x288c07b88091022 0x1ec079892d044a 0x206c022807500fa 0xbc11987f502ca) (w 0xe5c1b48a0b0056 0xd5403d807500fa 0xe5a01ac80510ba 0x3cc49680351c2e))) (q (q (w 0x286c03a807d00f6 0x20141128a2301ee 0x1f403d80f3125a 0x206c015804500ea) (w 0x155c051403582ca 0x288c07b8035105a 0x1140158805044a 0x1f403d80f3125a)) (q (w 0xd60b2881b00ea 0x28e42e819f1be9 0x1f403d899f1259 0x12dc6ef80a300ea) (w 0xd40b2881b01ee 0x33443f640a381e6 0x1ec079892d0146 0x2174792807500fa))))) (q (q (q (q (w 0x13d407181270382 0x24b401a80a30fda 0x1d4015802d01e6 0xd6022807d00f6) (w 0x28e01a834d0ff9 0x3ce015802d1491 0xd2c4168ae91415 0x1ff4051885d069e)) (q (w 0x1fd2051c9e1006a 0xd2c5058a5f15c6 0x2dc0748343100a 0x278401a87fd008a) (w 0x2eac21840a38146 0x282c030855d1bde 0xd3c1a5815f105a 0x1140e389e100f6))) (q (q (w 0x28e05180350ffa 0x2bd2093c0351dfd 0x278409388050146 0x281a051c0350ffa) (w 0x31c49687ed09ea 0x1d4015802d01aa 0x49e05b807d00f6 0x15f44b980950809)) (q (w 0x3f4103819b0792 0xddc3f487e701f6 0x1ff416f88091022 0x365441640fd806a) (w 0xf2472486311692 0xd43fe88a103f2 0x2cbc07e8ae5104e 0xb409283210fea)))) (q (q (q (w 0x56440d81c70056 0x2d5440788050fda 0x32ba07ec145008a 0xd94416855d14fa) (w 0x1d43f680fd0ff2 0x20140e380350ffa 0x2d414040fd808a 0x59c229813100ca)) (q (w 0x20b42ae86ff02c2 0x20140e3814500ea 0x14fc29789d880cb 0x204401086311b52) (w 0x2d0a0acc61f1012 0x3dc07a87cf1856 0xcb46bc8e130756 0x56413782cb0fea))) (q (q (w 0x18405a843104a6 0x59c5058131027e 0x194025836502c2 0x163436288090042) (w 0x71c051833105be 0x287c0838045100a 0xd43fe80fd019e 0x3f6297834080cb)) (q (w 0xddc2b887f10755 0x2952098c7090e0e 0x46409886630ce2 0xc401788091022) (w 0x20140e381450b1a 0x128403280e9016e 0x11430f83ff006a 0x1a4c3788a8e8263)))))) (q (q (q (q (q (w 0x3f430c8c831302 0x24d4572882d104e 0x7c40f381f71416 0xc842d687f508ca) (w 0xeb41d58297023e 0x20140e380a30042 0x4c450f84a101d2 0x2dc40888090232)) (q (w 0x1ff4022858d00ca 0x31c208fc145006a 0x123c50280fb0796 0x13a427f881b101e) (w 0x75c2b88c1d0b4e 0xddc3f487e70e16 0x20140e38021023e 0x4c450f84a101d2))) (q (q (w 0x2dc40888090232 0x1ff4022858d00ca 0x20b2010c145006a 0x114010804b0aba) (w 0x3ca010c0350ffa 0xcb2032c4f501c2 0x3a61d683ab0596 0x71c1b28a0b06ee)) (q (w 0x1945118a310d8a 0x84496893b105a 0x201403a807d00f6 0x1ff416f80450146) (w 0x9545054021806a 0x8442e812706c6 0x114017802b100a 0x1ff2010c0350ffa)))) (q (q (q (w 0x19601080351dee 0x1941cd893b1215 0x11401a80a30042 0x35b46ba881a8043) (w 0x8441480311446 0x7d40ae8a0a806b 0x11655d889710ba 0xa22032c42708f9)) (q (w 0x1fb2051c5d3084e 0x2b5c022881b1d2e 0x844148031005a 0x118422887f50422) (w 0x1ec051847f1202 0x1944078805084a 0x11601081a30ba6 0x114051cd5f1045))) (q (q (w 0x844148031005e 0xc40178d5e808b 0x1efa079c0211052 0x201422887f5006a) (w 0x20a448d80210346 0x203c01081a3100a 0x11449680f300ca 0xd603e807b00ea)) (q (w 0xc401786090145 0x238a022c0211052 0x8422880658346 0x47e6ef8d768147) (w 0x11843008e971035 0xac016867d1202 0x84414807b0062 0x17bc74787be824f))))) (q (q (q (q (w 0x109c2318031005e 0xd601a882700fa 0xb4269857119a5 0x35d440d82110062) (w 0x4fe01081a28263 0x20a47228d670f7d 0x18b20acc80f0042 0x20a401a87f50646)) (q (w 0xc8c11c40358042 0xbc01580211052 0x18b20aec7f5005f 0x57e0108829064e) (w 0xd409fc13f11c5 0x49e09387be806b 0x586010898f1051 0x1ff40b0835911c5))) (q (q (w 0x2bdc07080e310ba 0x8441484fb097e 0x58601a844b089e 0xc401585030819) (w 0x111c22580211052 0x2adc3df4165806a 0xd431889bd02cf 0x58440b8165101e)) (q (w 0x5be3f680211052 0xd432c89751059 0x209c5e78126833f 0x13bc40d848f033e) (w 0x594407813f02de 0x1fb40af8161102e 0x109401088290062 0x2f3c41141279202)))) (q (q (q (w 0x20a401882211aea 0x1a94421415f8042 0x59a0b0c63112ea 0x2f2c3fa8323136a) (w 0x20a400588050c62 0x20b432f87f90042 0xd4480812702c2 0x2a9418c8b8e82c3)) (q (w 0x20b416985350ffa 0x209c05186590fea 0x20a4005880502c2 0x49c48080350042) (w 0x1efc6ba815c8147 0x112c42d881b01e6 0x28c4968035089e 0x20a403a807d00f6))) (q (q (w 0x28e09f81270042 0xac051840f101d 0xd4223844b0062 0xac27e840c8147) (w 0x112c01088290062 0x3ce0518035088e 0xe943fe833d1d79 0x1b2c35d86b70632)) (q (w 0x168c2c586c11db2 0x16b40e3814110ba 0x111c22780211052 0x1ec21280a3006a) (w 0x1fd201ac02100ca 0x57c407412782be 0x288c273881b01e6 0x28c01088290a02)))))))) (q (q (q (q (q (q (q (w 0x5760678aa68283 0x1fd40acc1590ffa 0x288c40b881b0282 0xd428084f309ce) (w 0x203c05180211052 0x26d43df403581e6 0x3ce2e983ea8147 0xfb20a0c5d30cfd)) (q (w 0x17ac3df415f8ba6 0x5962f887be82c3 0x1efa0b3c5ed0f7d 0x1afc3df416f8bde) (w 0x6d636187be833f 0x1efa0e0c67b0f7d 0x86c3df41f187ce 0x8964de87be8437))) (q (q (w 0x1efa11cca290f7d 0x343c3df42539406 0x96e53d87be84ab 0x1efa131ce450f7d) (w 0x174c455428194ae 0xa3e3a187be8513 0x21a2152cb670f7d 0x174c22b42b78ba6)) (q (w 0xc0e4af87be8587 0x102204fc5d3013d 0x174c50843438ba6 0xde6010882886df) (w 0xc4747825517f9 0xac33e887b006a 0xd61bc813f005a 0x23e402281310605)))) (q (q (q (w 0x19f4511887b006a 0xde4016802b027e 0x1166ba87ca806b 0x288c43d8b8d0606) (w 0x23e4016802b0cfa 0x27f4018837915ba 0xde201ac13f006a 0x8403280351afa)) (q (w 0x139c0ac87ca806b 0x13cc49684fd11f2 0x288c03a807d00f6 0x49c1bc80350a02) (w 0x14043e588f91446 0xde401a84e709fa 0x4c64b788b4806b 0x1ec49680350bad))) (q (q (w 0x22d20acc07500fa 0xa6c47c430396ea 0xac18c88b505a6 0x238c43d83790062) (w 0x1f403d892d0016 0xa6e0ac87cb00ea 0xd41bc8aa91121 0x5643e5829b020e)) (q (w 0x5664f38378806b 0x1b040cf81830f95 0x4ac0df80eb14a2 0xde4015802d025a) (w 0x2a9a095c15911f2 0x4c4015802d157a 0xde409584ef0f96 0x1ec496815911f2))))) (q (q (q (q (w 0x288c43d807500fa 0x192015c13f006a 0xd4511802b064a 0x27ca015c3790042) (w 0xde4018802d09c2 0xc6331816e805b 0x1f2a01ac3671169 0x1d6015802d024e)) (q (w 0x238c03a891b1445 0xac1bc80210346 0x1f2c4408a2280eb 0x21ec108802b005a) (w 0xac1bc891b05be 0xb601081a311c6 0x13dc01689cb1169 0xac1bc807511f2))) (q (q (w 0x95401081a311c6 0xde4015807511f2 0x84017813e8043 0x198c2b8870e8043) (w 0x3b454e87cb09b6 0x286c5458ad9040a 0xb9c1e083bf1c7e 0xae01086df0716)) (q (w 0x132016c3150761 0x377440b402f890a 0x238c1ac88e30016 0x1364718eff116a) (w 0x163427a8acf10cd 0xd246ef899e80eb 0x2c40b836110ba 0x1ee0078907001e)))) (q (q (q (w 0xbfc05b84b517dd 0xd1c2b887cb1bbe 0x3aa40d685991356 0x2c40b83bf159e) (w 0x21741a38b5680fb 0x2c40b87e51bfa 0x149c03e41278042 0xe6c03d804d024e)) (q (w 0x10b403a800c809b 0x288c03484230856 0x36010839b009a 0x1662034c4df09a1) (w 0x314203ac57b1832 0x7d459f407b87c2 0x49e01087d280fb 0x1e9a095c0211429))) (q (q (w 0x8421541318042 0x5660108336827f 0xb020c1c0210845 0x841e041ad8042) (w 0xb06010842c8537 0x2b5219bc0210779 0x8404043478042 0xd260108dbe8103)) (q (w 0x3bc21acc0211659 0x8440e43798042 0xe3e0108b18870f 0x28621cbc0210fc9) (w 0x8474d439f8042 0x72601081c8874b 0x3ad21dec02109a9 0x841ca43c18042)))))) (q (q (q (q (q (w 0xf160108954872b 0xd0a139c02104e5 0x8422c43438042 0xf4601089c88797) (w 0x27321ecc02112b1 0x8451043df8042 0x860108ca487cf 0xfae24e81b50d79)) (q (w 0xfb61ee85df02dd 0xfce116825f045d 0xf7c0e481bb068d 0x9ec0468e6e87ff) (w 0x2d940ba8a871cca 0x9ee10882df061e 0x2c1a204c03d15e5 0x49a206ca7101ae))) (q (q (w 0x28a11ac2350436 0x140c11244118646 0x108e33588cc882f 0x28da212c2051539) (w 0x8140b2442b8a4e 0x10b6095833c82cb 0x40c0c4817d0759 0x5f66ca8ade8207)) (q (w 0x28da217cacf0df9 0x2dc53f4431959e 0x8640788c2c8883 0x2a62223ce3f1436) (w 0x67608b8113033a 0xe443378b130fcd 0x113e56789348897 0x34ba1ebcacf07ad)))) (q (q (q (w 0x114e0f88451836a 0x5140734457893a 0x11ee13085d088b3 0x4c223ec4df0471) (w 0x4f41e241bb8376 0x6b60d6834704ce 0x2a721e2c2e70db1 0x221c23a447f8cc6)) (q (w 0x2b32242c43307aa 0xcdc25d449f862a 0x133e19b84bc896f 0x3012269c2cb1311) (w 0x386a26ac20b0f3e 0x2060db8081068e 0x2ed2277c527072d 0xfd650e8a8507ea))) (q (q (w 0x13ce511804d11c5 0x138624e84e10691 0xd22152c38b0549 0x140e29384fb8536) (w 0xf5a27ec4fd1201 0xf5e35b86e10dc6 0xf2a284c2d70759 0x13c4480450d85ae)) (q (w 0x71e0e3890089e3 0x2402273c4e71201 0x13d448045018a02 0x146e2ae890089eb) (w 0x240228fc5591201 0x120448045258b0e 0x121e24389008903 0x240227fc4ff1201))))) (q (q (q (q (w 0x13a448044e589ca 0x137626e890089d3 0x24020e5c1cb1201 0x152c480454f8b42) (w 0x15362a689008a97 0x24022a8c5851201 0x73448041bd837a 0x15562d68900839b)) (q (w 0x24022abc5a71201 0x16ac48045598b4a 0x11862c684608abb 0x141a22ec58d08b9) (w 0x163428545078b1a 0x15a62c685688a17 0x14120e7c58d039d 0x13c41eb45058b1a))) (q (q (w 0x15ae30d88ee87af 0x3d7a2c0c6030cd9 0x5b40b545858f2a 0xe961cd83a482d7) (w 0x822c3c7950e81 0x70434f40218736 0xc722c6c1270262 0x1114112458f87ae)) (q (w 0x168624086a08b3f 0x1b2a2d1c337097d 0x1696360831909ce 0x1b3a034c1f100d1) (w 0x139420545a789fa 0x13fc1cf45a983e2 0x1aac18385e48b57 0x16b600688e2860f)))) (q (q (q (w 0xbda03bc07f00ed 0x1e544d045d385c2 0x176e3ca8a988baf 0x1c822eec79516d9) (w 0x1e543d545eb8f2a 0x17be3ca87348bdb 0x1cda039c79500e5 0x1e5439d45f18f2a)) (q (w 0x18163ca87248beb 0x1ef2304c7950f61 0x1e5438f461f8f2a 0x18be3ca87128c5b) (w 0x2e6220fc795083d 0x1e542a246358f2a 0x18f63ca8c408a8b 0x31aa329c7951385))) (q (q (w 0x1e54636465b8f2a 0x19b63ca8c168cbb 0x2b1a33cc7951781 0x1e5439f467b8f2a) (w 0x19fe3ca8cfe8cfb 0x25ca353c79519b5 0x1e5468e46bd8f2a 0x1b0e3ca8dbc8d7f)) (q (w 0x366236bc7951ba9 0x1e544bd46d98f2a 0x1ba63ca8d708dcf 0x1992377c7951b39) (w 0x1e5449846658f2a 0x1c7e3ca8d1a8e27 0x462390c79519f1 0x1e5410341198f2a))))))) (q (q (q (q (q (q (w 0x1c963ca87f6840f 0x2602159c7950565 0x1e540d947298f2a 0x29e3ca80a68367) (w 0x2f8239ac7951869 0x1e543ef47378f2a 0x1b563ca86d48e77 0x278a39fc79517f5)) (q (w 0x1e544f247418f2a 0x1d363ca897c8e87 0x103213dc79504f5 0x1e540ce440d8f2a) (w 0x1d7e3ca89d8833b 0x1102045c08b0cd9 0x10e402e44418786 0x1e641ea40118022))) (q (q (w 0x19b666b80468873 0xf543b1c79b0bd9 0x6d424e80688ee7 0x1e561548ba480d3) (w 0x16360e681bd0b19 0x16a42aa8b3b07b5 0x120427281f10b1a 0x1636240858c87b7)) (q (w 0x19da2d4c66304b5 0x73409547a38fba 0x49a1efc3df0752 0x594732428d851a) (w 0x71c1d641658c2a 0x104c04f80508f4f 0x104a04fc48100a3 0x18bc3e044138902)))) (q (q (q (w 0x1a8c75b47ab8a92 0x49a3d7c63f0de6 0x2cf23d8c1bd039a 0xa323dec1b503e2) (w 0x9d404b826f02fe 0xa361f48160812f 0x360c00b83fb0909 0xaa411885d10d26)) (q (w 0xd621fdc64303ea 0xc541d483ab037a 0xfee30583fa8f7f 0x1a8c1ea87990d85) (w 0x11b42348473002e 0x1a4c1188bdd0ba2 0x182c32183fb1112 0x13223ccc2a903ea))) (q (q (w 0x15a40e546a78d4e 0x7fc1e685cc8ad3 0x1f4604182b28f83 0x59a3e9c7370b39) (w 0x15043044167840a 0x30425587230a62 0x32c435485b30032 0xf242e48e270ba2)) (q (w 0x86c16347df8c22 0xb1e24987288437 0x36823f2c4810829 0xc3a3f6c60b0c7e) (w 0x1fc616f8e6516fa 0x1af235dc6bb1a5d 0xad410485db1ab2 0x3214118822d0542))))) (q (q (q (q (w 0x2fb40ab8ca88feb 0x1fde24980bd186e 0x17c23fcc03b11a1 0xa843fec5db1aba) (w 0x32143fa822f03d2 0x1fd630787f91c72 0xc442cc81790dd1 0x42c08780a7061e)) (q (w 0xd740ab86d4821f 0x2fc43fb810f17da 0x1fe471c82a10452 0x1a3a087c7f50c1e) (w 0x1b5633d8693178e 0x42c2558c450621 0x1b542488bed0a52 0x1c6c3fa87f90bd6))) (q (q (w 0x43c11581e91cb6 0x2e8a085c60f1c72 0x2b9c421410f83f6 0xc4629a80cf0c7e) (w 0x2061ca81550101 0x1af21cac12b0759 0xba461d46d5990a 0x1ba638d8f9f03d2)) (q (w 0x34c1e98ac91265 0xc2c07887168feb 0x1ea38bccd90eba 0x3d42f585db0f42) (w 0x32c50f407b81ee 0x22c08947f783ee 0xcc4036408b8222 0x20261588cca900b)))) (q (q (q (w 0x3d94048c5770121 0xfcc15e480b8aee 0x81401843f3845e 0x24c2cb40319992) (w 0x21c044859a901f 0x22610283ec810f 0x1a94331830b098e 0x15dc522870d14ca)) (q (w 0x20464d8888287db 0x2c0c409c0e31445 0x13c27c812e9037 0x20dc73188c8903b) (w 0x208e457887511aa 0x27f2413c81305fd 0xd8c44a48298a1a 0x23a472884a510b2))) (q (q (w 0x238c4148a22894b 0x334a416c9e110f6 0x17fe74185ff0612 0xe2c1c08577105a) (w 0x15dc2ff482d87da 0x176466445ff87da 0x39a47c348418d46 0x1aa442084c690b3)) (q (w 0x2164187485b8aee 0x1ab418284c890b3 0x181c42d8859060b 0x15dc41688698422) (w 0x177c664482d87da 0x1324266830f0d4a 0x15dc41680f7060a 0xf74018482d87da)))))) (q (q (q (q (q (w 0x1324266830f0d4a 0xfb42bb80f7060a 0x15242cc4031905a 0x5342cd48818e26) (w 0x7c1f888878b2e 0xaf444080591d1a 0x17bc35e87bb0f02 0x81c11880910cb6)) (q (w 0xe441c983810aee 0x24479f401f87da 0x106400f40598aee 0x12546648aff0cee) (w 0x132426686a5092e 0x20b4375830914d2 0x1f842608f3d0062 0x15dc79b805900e6))) (q (q (w 0x7e1f683910726 0x1c7c30f8cbd0e75 0x166c3898d910a76 0x3cf426183f90b2e) (w 0x81e2bb8f370982 0x33240f186270ced 0x81c26386a50d52 0x130479e80390e2a)) (q (w 0x15dc79b80730fc2 0x220423b8886840f 0x1a9466486770832 0x2bfc4298d250ae6) (w 0x8b411580fb040e 0x1ecc3f0801f061e 0x196c2f780730f76 0xe441c9838100b2)))) (q (q (q (w 0x3cdc018882d0dd6 0x7e2bb83ed060a 0xaf40f98b270e29 0xc2449580598452) (w 0x2bfc429887f092e 0x1c9c32d83810aee 0xe4c1c885ef0f02 0x1c540f2836c840f)) (q (w 0x125c709878b002a 0x1af40f9836c857b 0x384c02c82bd045e 0x1e043c585eb092e) (w 0x14ec38f42bd8bde 0x165c2cd86af0e26 0x8bc38a83f903ba 0x3ec184805918ba))) (q (q (w 0x81c15e84c9098e 0xe0432d85ef0f02 0x3cf41c883930716 0x15dc1828f370982) (w 0x166c0d2854880b3 0x7dc1b641dd8b2e 0x7de3c5871503e6 0x106420e801d0e45)) (q (w 0x19dc3e489411bae 0x7dc3cf87db07c6 0x133435284971992 0xc241048a690992) (w 0xe0402c880b1b02 0x1bac1f683910716 0x130479e8031105a 0x7e00f85771e6e))))) (q (q (q (q (w 0x1c7c429843f1359 0xfb41c883930d4a 0x15dc79b84c11e7a 0x1d0c3898d3080b3) (w 0x15dc79b84c11e7a 0x165c29d871283ef 0x34f45c182079d56 0x15cc68582bd8cce)) (q (w 0x3cf40fb8aff10a6 0x7de2bb8f370982 0x125431687c703b9 0x29a42648621087e) (w 0xc2434885970d26 0x7dc40582b508e6 0xe4c1c08577003e 0x20b437583ed0722))) (q (q (w 0x7e2608f3d0062 0x8141848d1302dd 0x7e309801e86db 0x1814048826506e1) (w 0xfe6375841d0f26 0x287a24ace811045 0x1e0415f45499d1a 0x1c8a15fc0910bde)) (q (w 0x54420e860500ae 0x152424a405784ca 0x21c302841d02a3 0xe441c9838b0702) (w 0xfe224ac5270dd6 0x15c6ff849502a2 0xc4375838b0a4e 0xc3c07d84c11e7a)))) (q (q (q (w 0xdb40f186210832 0x123c313882d0cc6 0x1c0c18286230d5e 0x15dc79b8667057e) (w 0xe041c98391003e 0x184423b405787da 0x165c04985ef0f66 0x106433380570b32)) (q (w 0x15dc79b83910726 0x203c2cc405787da 0x116c2378d348127 0x1f8c30287dd0f42) (w 0x10fc21d85ce81f7 0x15cc0ee86a902a3 0x24c1f18d25098e 0x1eec30280fb0c22))) (q (q (w 0x1f743ed87e30f42 0x130479e86eb0cee 0x282a07dc5771e6e 0xe2c5ab41dd84a2) (w 0x1a1c2cb852707da 0xe44416805701f6 0x15e2bb83ed0726 0x2bfc38f83f7040d)) (q (w 0x1e7c0a8861e81f7 0x3ec049861107c6 0x1a9436e86db098e 0x3cdc02b8cc90d46) (w 0xe042bb84c11e7a 0x20b41f683910726 0xc5441840578062 0x27a407dc9d71072))))))))) (q (q (q (q (q (q (q (q (w 0x10ac2cc415193c2 0xeb40fe818f1066 0x182c425420785ae 0x20e441a8831040e) (w 0x7bc42a84a4840f 0x27bc30586110402 0x27f2128cf370642 0x21ec28682bf8c16)) (q (w 0x7c1c58151040e 0xe0402b83770062 0x22fa1b6c57707da 0x22c430586110e32) (w 0x81c43d825106da 0x130479e882d06ee 0xe0402b81510aee 0xfb41c58031003e))) (q (q (w 0x268c541823480af 0x2782103c32105ae 0x15e1f6838b00ae 0x149c34986310dfd) (w 0x7dc048809308e6 0xe441c983810aee 0x15c018882d07da 0xb5c15583ac80af)) (q (w 0x20e441b88311096 0x12ac2b3885283ef 0x237211ac093091e 0x15c0fb8829040e) (w 0xe2c4168031003e 0x15dc1f683770702 0x21ec1f6838111c6 0x15dc434401f803e)))) (q (q (q (w 0x24c57f403187da 0xc1478c8f3b1a4a 0xe4c2bb848f0a6a 0x15e36983ed0722) (w 0x194a0fbc2c506f1 0x52431084670a32 0x265c3e4881f0b2e 0x52636985770a7a)) (q (w 0x119c07b889b0ca5 0x24c2cb86210e26 0xe042bb881f0b32 0x81e1f683910726) (w 0x1a9a128c5350891 0x2ffc07b843f152a 0x213c34988ad0082 0xc5c14b81ad111e))) (q (q (w 0x23d41d689eb0756 0xfb41c0837704a2 0x149c2368617003e 0x15dc698818f1e6e) (w 0x6ac625425190ba 0xc5c2958539106e 0x94446488df0756 0xe4c1c5838106ee)) (q (w 0x130479e801f07da 0x15dc698818f1e6e 0xfb438189ad0cce 0x1abc2858f6a84a3) (w 0x39e40728623062e 0x14ac29c88171df2 0xc1410385270a6a 0x13044f5888b0062))))) (q (q (q (q (w 0x23c438183ef0aee 0x20944b183ed0702 0x1b14128886b121e 0xe2c12888dd003e) (w 0x373c4b1425187da 0x1a3404880588557 0x185c2368cc90d22 0x15dc12882ab0c02)) (q (w 0xc5c7454059803e 0x9444d3884e84a3 0xbc419e813d0262 0x1a9447a88df10de) (w 0x15dc6648dcf0da2 0xe2c1c0801f06ee 0x39e4441425187da 0xe9a155c87510a2))) (q (q (w 0xe04471433d85ae 0x20f4357436d87da 0x14e425c848d1d32 0xe4410385270a56) (w 0x3cdc2608f3d0e06 0x13ac2bb83ed060a 0x1a0400f838b01ca 0xc5c285805904a2)) (q (w 0x1b141f784c106da 0x6c35e43f787da 0xc3c2ca8497080a 0x44c08a83570992) (w 0x81c30e804101ee 0xe4c4a38883108a 0x3cdc2608f3d003e 0xfe62bb83ed060a)))) (q (q (q (w 0x3d2c42785350469 0x21741fb83f91382 0xe442bb8317062a 0x164128801f07da) (w 0x14d440b43f786da 0x16412883f9840e 0x15dc79b84c11e7a 0x3b40df837a80b3)) (q (w 0x251c4e08a69109e 0xdb400f857700b2 0x1304362850507ee 0x14d4427405987de) (w 0x294c02c42519382 0x373a02cc85d07ee 0xe2c6f041498292 0x3cf40a4436d87da))) (q (q (w 0x5262bb8f370982 0x223c07b81a11c29 0x23d418b8315109e 0xe441c983810292) (w 0xdb402c801f07da 0x10cc38f86ae80b3 0x12ac04985971082 0x123c29b8d25046a)) (q (w 0x130479e83910726 0x15dc1f683051e6e 0x17542ef88588293 0xe441c98aff10b6) (w 0x17921b6c577060a 0x11dc20c845b0bf2 0x15cc18486a9057a 0xe041b6887f098e)))))) (q (q (q (q (q (w 0x165c2608f3d00b2 0x17bc3d985990342 0x22d479b83910126 0xaf61f683930aee) (w 0x213c4a382f11d21 0xaf46e788f511be 0xe042bb85990342 0x52400f83ed0716)) (q (w 0x33f442742bd916a 0x250a1bdc0b701c6 0x223c07b803106ae 0xbec18b8315109e) (w 0x237c4a382f106f6 0x52415e853d11ea 0xe4c1c583810aee 0x16400f83ed0722))) (q (q (w 0xc143634149916a 0x213c07b8357099a 0x39e424f8317111e 0x237c437894705e2) (w 0xdb426642bd91ea 0xdee2bb80f706ae 0x75c10c81f30e29 0x189c310836b04ca)) (q (w 0x1e943c5861f0eea 0x125c2ef83e30f3e 0x7ce79b84c9061e 0xf8c1fbc7a10bd9) (w 0x106635788410c46 0x14e429581f30986 0xdb404980870122 0x1641c8838b0702)))) (q (q (q (w 0x3cf43698149116a 0x373c1f683050982 0x21c442240878aee 0xdec4718317106e) (w 0x1640a482bd1b9e 0xe2c1c9801f116a 0x2462bb83ed0702 0x211441b8e79105d)) (q (w 0x218c178898a83e7 0x21fa1b6ce5710ae 0xdb40f980f7010e 0xe042bb82bd0122) (w 0x7c1f683930716 0x1660a488b500b2 0x23d44378a6f109d 0x52400f8d25010e))) (q (q (w 0x27041f688b50702 0x3a02cc57700b2 0xdc38a4087803e 0xd5c1bd81130cb6) (w 0x2462bb84c9092e 0x3dc04881d715f5 0xfb405b8a1f1446 0xb7c544801f11ce)) (q (w 0x16404385771b9e 0x12342858d4c8123 0xdec26483ef040e 0xfb426086c501ee) (w 0xb7c544801f11ce 0x15dc0438dcf06ce 0x1332048c09100b2 0x288a044cafb0112))))) (q (q (q (q (w 0x3d8c02b40918122 0x21c00f857704a2 0x211407b80888293 0x373c33180910292) (w 0x22602c8577010e 0x2a2400f88e707f1 0xd9c2bb8dcf05be 0x15c40b409180b2)) (q (w 0x1c0c20c40578122 0x526190833c8123 0x17fc0188963111e 0x376c43781bf06ee) (w 0x15c47a8059128e 0x22400f83ed0702 0x1e7c36d861e8063 0x24604883e31992))) (q (q (w 0x7ce36d8cbd1991 0x15ac44783210755 0x223c30e880a840f 0x194c10389630292) (w 0xddc29985290122 0x7cc2bb8d2511ce 0x6fc0188235091e 0x376c534886f0612)) (q (w 0x15dc02b88f5128e 0xfb41c883930702 0x16416f8a89003e 0x1c4c2cc401f8112) (w 0x6b446e40318126 0xc202bc86b1152 0xe4c1c88a8909de 0x21c1b383ed0702)))) (q (q (q (w 0x15dc02c82df020e 0x217400f808901c2 0x7e02c808706ce 0xddc09587590fcd) (w 0x21e750860880b3 0x22627884810aa9 0x4b2048c4f50b45 0x1b3a070c04f09fe)) (q (w 0x13fc209412d8a02 0x18ac1b74149809e 0x126a0f9c69f0d42 0x892103c0b301ee) (w 0x67c4d2423589fa 0xaf628089fa84a3 0x1b5a111c2230d1d 0x31a46c68bf11372))) (q (q (w 0xc2631f861b1b4e 0x31a43cb86ab1389 0x183c1848eb70ba2 0x1d438943099b4e) (w 0x1b746298e230126 0x3d44386433d8aea 0x19d410783831b92 0xdb627884fa86af)) (q (w 0x1a321bdc43f0b91 0x19ac69b85c907e2 0x18fc18443838b5e 0xfb604a86e68613) (w 0xa3627884dd0519 0xfe621e84370809 0xeac1d481bd0261 0x6f630e8c568263))))))) (q (q (q (q (q (q (w 0x1c1c38483930b05 0x106632d865c8827 0x3682215c2eb12f1 0xfb4346443b941e) (w 0xbac73043ed8d1e 0x4c00c822c887b 0x46e08d81b28027 0x24fa224c6a90926)) (q (w 0x1dc42f5445b8dae 0x125601e85da891f 0x1a2437986490c11 0x1b5c01b8400893f) (w 0xc2c1f282e90e36 0xa0c33a87a11cb6 0xe442ba87090bda 0xc2e308801f1752))) (q (q (w 0x1006346827d0dcd 0x49609280ed0fd1 0xf5e35b83d7145d 0xf5400d8017022d) (w 0x12c42bd817a894b 0x108412644b981ea 0x17c42f587790e2a 0xb7c57d87e702ea)) (q (w 0x9361be894882eb 0x10621bec6251979 0x65437344198e2a 0x16340444195834a) (w 0x1a62261cacf034b 0x1ea263c68113f2 0xa140f4830f04e2 0x1e7c38b871519b2)))) (q (q (q (w 0x17f45da8e5b07c2 0x337c03dc6130422 0x1b8437d42718342 0x14f456944cd959e) (w 0x13be0d08ab889d7 0x141627f81cb025d 0x12e60cc83930971 0x6720fbc1f707cd)) (q (w 0x5a409c43e7958a 0x2d43ab8333055a 0x17aa0b4c7290c12 0x1c6c2e284730896) (w 0x38dc656859d0cf6 0x27140f78a0117da 0xb7c08084b915c6 0xab60d08537019e))) (q (q (w 0xe742e585391f3d 0x1b9a199c2f50176 0x6d40b3439d807a 0x142e0678e2882cf) (w 0x1b7c15245198dde 0x15260fe85d0854b 0x282c1a5886113c1 0x1bfc19589b68acf)) (q (w 0xa6c25e432b8ac6 0x22d4072832a8ac7 0x159c5a088b481cb 0x34542f6432b902e) (w 0x15ae31b864719ca 0x11a430283930d7d 0x15ac52c868f012a 0x19ac1f087a50f42))))) (q (q (q (q (w 0x39627b80e48ad7 0x39436586b1136d 0x238c18c88b481cb 0x39640b891501ca) (w 0x3922b9c34b13c1 0x15cc45a40e58ace 0x133e35b84ce8acf 0x176a0eac2af03a9)) (q (w 0x13741de45738506 0x17161428ce2877b 0x12ac24984910e51 0x214477788828bab) (w 0x17be44788851062 0x289a2ffc5290955 0x166a300c26104be 0x15d468a461b8a22))) (q (q (w 0x145428985968c43 0x186e30d859c8a2b 0x187a311c6110f81 0x1cfa312c63b0c9a) (w 0x12741de46378f42 0x191e22286ca877b 0x16bc1e483cf0cc9 0xc5c0e583aa8cbb)) (q (w 0xc3c1828e6a8ccb 0xc162bb80f70422 0x1a1e0498e231665 0x2c320ecc1d90405) (w 0xb4450546918abe 0x1b1e31f856e8d4f 0x1b5e05e853f1f3d 0x1c0e06680bd1f3d)))) (q (q (q (w 0x1c4e71180930be1 0xf94201808d0d8d 0x11b430f86530f3e 0x1b1e29c8c80811b) (w 0x1c5e2958e311371 0x34c4386816d0e75 0x22e43428e35056a 0x11b402084050b8e)) (q (w 0x5b632086330c32 0x15ba2bcc5791ecd 0x146c42e456f8c2e 0x2782342c00f0c33) (w 0x141a38cc9e906aa 0x87a1a1c6c10686 0x28622e80a100f2 0x198c283c69f1c56))) (q (q (w 0x251c2bb8a688d3f 0x1b3c42784f701ee 0x1b52391c3231486 0x399406580bb1c06) (w 0xc6445a80f70226 0x185630a8041122e 0x1e5236acd750145 0xc14240472783ea)) (q (w 0x57c410896300a2 0x41c44780f704aa 0x14649484f712a2 0x2bf44a886150da9) (w 0x1b140d188f507de 0x137c22b4305820e 0x12c40b5817a8c2b 0x5ee2bd83930b7a)))))) (q (q (q (q (q (w 0x6b4318827302b1 0x16020d6c04b1086 0x19f42da8ba919ca 0x11cc23485770af6) (w 0x9ce301866b08da 0x178430f857919dd 0x1a8c35286db0e3e 0x334c3868707041e)) (q (w 0x11cc234862104e6 0x9ce301866b08da 0x9f6349827d0d19 0x12c62788acf1ba1) (w 0x1ad40cf83eb129d 0x28dc50545798d62 0xf3c59286448b03 0x1e403f81ce8b6b))) (q (q (w 0x17863218b2880ff 0x11fa301c0d71935 0x11fe71f8709040a 0x197c1688ab5146d) (w 0x18de31b83e485a3 0x1a3434784730571 0x1e943d087870e7e 0x25b431083e10ad6)) (q (w 0x15ae2d7866b1a6e 0x324a32fc6050f71 0xde41d7467d80e6 0x7e4009827a8d47) (w 0x1b565b08a0a84f7 0x1cee0e5870d862e 0x124457c874f0c11 0x20bc07b88648e87)))) (q (q (q (w 0xedc1dd85e48eb3 0x1e0636d87ac8eeb 0x2ac38d88fd0269 0x17ac3a8801b028e) (w 0x2fb42ff80930b32 0x19bc60d80750e26 0x12442ba86dd0e0e 0x2ae1368a0a8037)) (q (w 0x2a24108827b15c5 0x5e40bb413585be 0x5de0fb83ca828f 0x282a0fbc4e30781) (w 0x464099426d874a 0x30dc00e81688267 0x33c35286db095e 0x2bbc00a8cac82d3))) (q (q (w 0x9ee06787a90a6a 0x1ca21d2c0c91581 0x1f44095459987a6 0xddc3d3478786ee) (w 0x1cce01d87328f2b 0x293219dc6e50675 0x2932245c5350916 0xb3c50547a7971e)) (q (w 0xb361668a0a859f 0x282a32ac6551415 0x9bc505427584ea 0x1860308a0a84df) (w 0x282a16dc25905b5 0x96433042cb8596 0x195e32b8a0a8cc3 0x282a133c2671415))))) (q (q (q (q (w 0x17c505426b84d6 0x8ce1198a0a80bf 0x282a3d4ca331415 0xd1c505415982b2) (w 0x1eb65408a0a868f 0x282a3d9cae51415 0xaec50547b99612 0x3e612c80f88577)) (q (w 0x282a074c0e91415 0x134c50540218042 0x10c62188a0a89a7 0x1da1ffc3ff1415) (w 0x25c505407784b2 0x1eee4768a0a812f 0x282a3c2c7851415 0x2f7c50543df87be))) (q (q (w 0x39612c80e48f83 0x282a12cc2590655 0x20450541ad835a 0xb461688a0a8103) (w 0x238a195c6c50345 0x1b143e3c1a30632 0x1f4619588e312de 0x24a2005c00b11c5)) (q (w 0x288a3edc9511aea 0xadc41747dd809a 0x1f6c42742b790be 0x1f8e32b8ec28fb7) (w 0x202e1e980cd1555 0x190405385b30ba9 0x2fc42e88aab0b9a 0x203e0d5865a8bab)))) (q (q (q (w 0x2172410c32b11c5 0x37e05b80df1a0a 0x208e47183171471 0x30624980c10959) (w 0x20a630983c90365 0x1ce20f9c1f3075d 0xc9435140af815e 0x87e10f823a8d47)) (q (w 0x2f2211dc32310f5 0x126c2f6473983f2 0x20b63e888b48937 0x6ee1d581bb0391) (w 0xf641ff836310bd 0x21ec39c8cb513c2 0x28c3e888b505be 0x246c4108817064a))) (q (q (w 0xb6409547399042 0x20b20ddc1bb0392 0x298403241c9869e 0x94216cc6c50e72) (w 0x298419382950a0e 0xb646be850105ae 0x86c531850684a3 0xc9c12883af0242)) (q (w 0x35f428082d714c2 0xdbc715412185b2 0x7cc024845d084e 0x1a8c1bc82d7043e) (w 0xb5c09084110a02 0x68c4718a611afa 0x48636282d9064e 0x28a128c8d3102d)))))))) (q (q (q (q (q (q (w 0x2782022cb9d008a 0xb6605189e9196e 0x205a022c04511f1 0x11436784f716ea) (w 0x288a022c2d9116a 0x11451142d98242 0xc9e43d80458242 0xc9c6be83430d91)) (q (w 0xcac47181210146 0x1a7c6e543278942 0xb5c39189290bf6 0x271c022888f12a2) (w 0xc9c40b80a30b5e 0xa221a1c32b11c6 0x1a4405081f300fe 0xb5c2c484f7136e))) (q (q (w 0x238c05181211afa 0xd0c40b887b0656 0x3872022c045064e 0x1fe437888f038e) (w 0x111440b8b530d91 0x238c022807f008a 0x20b203fc0a30656 0x2860908a2305a6)) (q (w 0x114222881700fe 0x1114050881680ff 0x229c4a840a1808a 0xbe445a41f3909e) (w 0x297435a8bc903fa 0xcac47185890d92 0x2a9c44242898146 0x7cc51180c90512)))) (q (q (q (w 0x139c40b807f0142 0x1b3c0228121088a 0x2862a786fa80ff 0x1142d3807f11f1) (w 0x1fe0e489e0808b 0xcac471804507b2 0x4ac0e683d083e7 0x72409889e10513)) (q (w 0x726022832b11c6 0x2212193ccb91109 0x25c1d443439356 0x210c35386310762) (w 0x238c41686d306ca 0xdbe02281c90656 0x1fe02289e900fd 0x73c04e8079043d))) (q (q (w 0x4840f983a902fe 0x22d41b286a70762 0x28c02281c900fe 0xd0a1bcc32b11c6) (w 0x271c1bc88510a7a 0x63c0f9836f102e 0x22d41b286a70762 0x238c02281c900fe)) (q (w 0xea41bb8b650656 0x1fc45a83650d4e 0xcac47180a3008a 0x48427e809e808b) (w 0x27e3ed888e80ff 0x1920e4c3651169 0x7ce02286c50646 0x1b141b287c71169))))) (q (q (q (q (w 0x574494432b808a 0xdbe34289348687 0xd0c1a5836313c2 0x8d416c81f30636) (w 0xc6445a859f102e 0x89427380450656 0x2dd407282b68687 0xe6c16c86c506c6)) (q (w 0x130404f8319116a 0x1140f983430656 0xd8c42843798242 0xde443e8d6701ca) (w 0x48436284c1013e 0x22d41cd832b05b2 0xd0c0f980450632 0x2bf45e488168657))) (q (q (w 0x7f4090887d110a 0x7cc0228319116a 0xb621bcc32b0686 0xc6445a81fd112e) (w 0xebe1bc8343008a 0x247c5ba8d6d102d 0x3cc1958379075e 0xc6445a82d90242)) (q (w 0x57a195c343008a 0xd0c195807f1552 0xcae362806503e6 0xd9c15b879516c9) (w 0x27c35387d1116a 0x167c195843115fa 0x21ec090882103e6 0xb4c47c409f83e6)))) (q (q (q (w 0x1f4445a809f102e 0x57443e42d385b2 0x205c0f9831b05a6 0xb643e888b5013e) (w 0xb642468ea282bb 0x34bc40b87d1116a 0x27c090822501e6 0x21f40ae84e70d82)) (q (w 0x1fa04fc1f305a6 0x27c27e81f308be 0x1fc11a809e80ff 0x27e11d804480ff) (w 0xddc4f080810759 0xd9c42740818d4e 0x22d45ba809e81e7 0x205c16c80450632))) (q (q (w 0x27c705825482bb 0x11418c88b502ba 0x67c020816483e7 0x7cc15b885f07d2) (w 0xc6445a882f0eb2 0x4840228a25013e 0x3dc549416582ba 0x8960638ae283e7)) (q (w 0x27c0228319116a 0x59609081651446 0x1fc427830500a1 0x114512809f0646) (w 0x12841cd80e50242 0xd940b286c502ba 0x1160228319116a 0x1fc34b8cb90101)))))) (q (q (q (q (q (w 0x1f2a022c165008a 0x146090815d144a 0x48402880451445 0x9844dc40459042) (w 0x1ec108810e80a3 0xa45da407b8c26 0x1fe55f887a8053 0x16b47488a230056)) (q (w 0x1be435886b913c2 0x1fc2d640819e0a 0x27e78286f90d72 0x1be4358802b13c1) (w 0x1b5204fc09f1e0a 0x288c18b89530ad2 0x1be4371858105a2 0x16b404f80811e0a))) (q (q (w 0x27e0fc83088103 0x172c75b860d10f9 0x486022891481cb 0x48401081bf1445) (w 0x404482415d86ca 0x1d430f87130ebe 0x19da0b2c5ed1232 0x1c543f08175042a)) (q (w 0xa14389809300e6 0x59452585750c42 0x9e433e407380ea 0x59623781bd1172) (w 0x1bca0bac2cb07bd 0x6fe17b8d8d1da6 0x190435f855b0ca5 0x296415a82270c66)))) (q (q (q (w 0x9cc310820f0a42 0x83e2fc866b148e 0x89e328841f0fb1 0xcea04bc0970761) (w 0x9a42b9423586ee 0x5a462587090a66 0x75c3c081331496 0x4ce3f480f50fce)) (q (w 0x9a6662864b1a65 0x9ce13d818f02b1 0x9e63058b8f1c4d 0x11f213dc2cb14ed) (w 0xa240984285893a 0xade1c983ec8513 0x21ca169c6670119 0xb661cd832113ae))) (q (q (w 0x213c4a88b4511bd 0xc26537885c860b 0x2172040c7bb0101 0x192c03e431b838e) (w 0x12ac0fd844880fb 0x2fb2195c5350916 0x147c42e433b81aa 0xd8c12c885c8687)) (q (w 0xde6276839e84b3 0x82450f8c7d15f5 0x360c08b41e783ce 0x360c577439f8356) (w 0x175c08943af8356 0x112c1d785db07a3 0x271428c86ef03de 0xebe0ab82df05ee))))) (q (q (q (q (w 0x6741eccd830bad 0x5d21f4c9770896 0x39cc25f41758646 0xf0c208c5270a7a) (w 0x10c602289fc884f 0x5e62e2817907d9 0x4aa224c2cb0761 0x1f0c094445f8106)) (q (w 0x2172245c12f08fb 0x5ac69844c19212 0x35043cf4147828e 0x34dc32e83e10d5e) (w 0x8040f785f70b5e 0x2adc6dd89570b92 0x19ac66485f70b5e 0x4341c589e082d7))) (q (q (w 0x436335870902d6 0x4344018d4f1031 0x1b140d1866b1992 0xc941ff410d905a) (w 0x128452088e282d7 0x13de71187a289cf 0x3252185c46f0615 0x1d4430f81370c4e)) (q (w 0x13f617385830f9a 0x240a280c1a311e5 0x3a1dbc3b71a4a 0x208c45a436f86de) (w 0x147e59588b48a0f 0x1f2a159c0370565 0x149c34288170a3e 0x2ecc12c451f8dd6)))) (q (q (w 0x2b3c27a88668a9f 0x120427f840a8ab7 0x18c40fe8b3f11f2 0x205c19b83bf1e0a) (w 0x5ba205c6590ab6 0x278443d821d196e 0x6ec34a828705ae 0x22d433283170762)) (q (w 0x102e0e583bf0816 0x1ae40e3831d01cd 0xb5c17c8b03005a 0x7f443d88b5062a) (w 0x3c143188a730836 0x1c78816 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(5,12885598233),(6,2072641),(7,2064508),(8,9887819639268466335753),(9,468396903785209861),(13,34155733486844773040406534),(15,8120967255),(16,596745435509870818425693446188),(20,6912548871),(21,135243889975321),(22,869294245697364128),(23,8892235975917911220369),(24,1967626492089252924174547663650822),(26,12080619549),(33,653663775507530689626870317060),(34,2040049),(35,9740205152083120300036),(37,8154023897059201384501),(38,532505),(40,563003285842567213),(41,109961364504713),(43,594277716898301747718663798812),(44,477902588271954427321328541749),(45,66498742336049359281422377),(47,86321394720812),(48,112710479093804),(50,1572984),(52,999917329072070758),(54,66498742336049359281397801),(57,91301469967770376571254323891862405272625983734726660),(58,67076719607839),(59,1080961228623568941),(61,299612622520081379364685684742),(62,4612231000716443230249),(63,106115020242984),(64,139104395632684),(67,2515281261344770776888861727752220),(68,8892321552557503938656),(69,1947269792179342745701316231856134),(70,93546427826572506203282342564600376572585952835518470),(72,990909026278735968),(73,53332622934033),(75,8707732502534700793900),(79,2535581004224887819897385794084870),(80,1139548159242149984),(81,16711614566),(83,2109610787258056502537636164976644),(85,96768432898092),(86,549493036112060435),(87,14757800630218742456341),(90,46730989215763),(96,50583239368723),(108,1825629815405912092242252031639556),(109,13958232696298328957006146992294903812),(111,6678410487345971912789),(112,60755311598650549368701024),(114,7379454296350874419236),(116,74960522115102356704264236),(119,382823562593116179),(121,1134990672538083352),(124,138551351525421),(125,833265441161150488),(126,68725584338964),(127,1736896),(128,414377898519330841),(129,106114684485783),(130,7416487432919978786868),(132,117110941851801),(133,2292152471272368943376446905327622),(134,626472921155926617604064288853),(135,468396903785242629),(140,4538331434430450860052),(141,20771297047400030170501874722306834436),(142,109961968525449),(143,136902151151674),(144,1974392),(146,55616491349508645068455989),(147,11678236816),(149,106115691405456),(150,136901546942560),(152,1085473625820561504),(153,1382800024063133146729856641759912020033011718),(154,3837386677679181602840),(157,10404391531424638001170),(159,219),(160,131407344418919),(163,508960089106194463),(164,8892235975916099149920),(168,815186720818790424),(171,53328394526740),(172,435803255473469442647319289900),(173,1085497264380551230),(174,72844901782127726341562392),(175,14362927207),(176,135255903748198),(178,1349347547130015785323133463859855702976831494),(179,130856312946727),(180,20438706062527166106294000611661914118),(181,1121502422637944876),(182,2454451369437538198887748704870406),(183,130855172620390),(186,9187347846251118592044),(187,106115422822553),(188,1260141845905112989161106305695922293555134470),(189,6510313503),(190,9335115397541893799956),(193,205),(195,20106683019793384624309872410663002128),(201,990879889287708700),(202,1967552202690279148712435183230982),(203,57181517660167),(205,46732801359877),(206,163421989087104979668874362884),(207,16712130662),(209,983105),(210,72845898158551074480111712),(211,99517144965148),(212,972894630923624596),(214,262729061152013795862089972263727279808556),(215,544996584988418116),(217,20771297015210869065987854659286515716),(218,16577650790),(220,1067482316853887130),(221,1085473625619234969),(222,4464440851153048338457),(223,35893476348960192418011529729626415140),(224,132507191599206),(226,1080966173539827765),(227,42041724014266753358522453070711677024),(228,12080619565),(229,106113677860960),(230,106113677795424),(231,5940563246247708852321),(232,828761843413196868),(233,4464598511778985164805),(234,4169450606599229251601),(236,88253503491433621335875588),(238,102816082649132),(240,105009199333401),(242,468400752545832995),(243,468403501056417817),(245,14757683521233120231452),(248,118210990497894),(249,391853302507315220),(251,120960709206169),(259,14647120164676905934871),(263,299615645461932304434431467526),(268,10847144907794660253730),(269,8892159402078049992806),(270,11678318759),(271,6789194548328386330727),(273,34156213174255427399245861),(274,29139809837081),(275,307042983687591156904182169644),(281,7121258456904314716204),(282,1139513522008703039),(284,7969961829224621981798),(285,136902151184424),(288,184663529318678545),(291,499956736397221924),(294,61027257827375),(296,116556622037089),(297,118210990227558),(298,136903493492838),(299,128655344099495),(300,139093858492461),(301,130856313757798),(305,136901345747046),(307,97318255829036),(308,563007134200340521),(309,130304007315500),(310,477895938183556624260329283628),(311,129754184630316),(312,20106662764622390882837642942825570310),(313,239579557954223707518969252503280784048153),(314,129754184384556),(316,55617265968625309461422153),(317,905329639316201516),(318,508966138500743215),(320,8191322758109136601190),(322,968391031363125350),(324,1085473625619234912),(325,3959808041),(326,9076870060287720210528),(327,891768807151353881),(329,131957436268711),(333,211),(334,508967238012100653),(337,65289853518014216452341897),(338,16509616187),(341,55617266180278545673420828),(342,29319587369414002521350150),(345,255037713424245772007684309001),(347,18777576772944821306932022163922026502),(349,132507056963628),(350,136902150922336),(351,16107118697),(352,235),(353,7084094716488792408100),(355,2150158272886884602024854072377348),(357,106114751733804),(358,132503030800428),(359,106114751537196),(360,1139543210634780716),(361,93546427882324369199608900418439672254206856600469510),(364,869296443176157224),(365,8855234388183416438829),(374,549493036313698323),(375,2271904730338006004671604628725799),(382,116010826244244),(385,98961751089177),(386,9298122885734654246974),(387,468430990793400343),(388,106115020038172),(389,166077901781029824092379837921320824414214),(392,4612194978517299404825),(397,106113677393948),(398,139104999874656),(403,963862685744062504),(404,20272998828069695527951564486786695198),(405,309516445471706242739127787526),(407,34636696854548),(409,20771378191897352837665161349798346756),(411,197),(412,104466155389082),(413,436899197338689565),(414,240188176272905172371164561414),(415,62125427204134),(416,50583642480660),(417,121510329843740),(418,4464621033075656900646),(419,106114751643692),(420,120960776315090),(427,468430990457823273),(428,106114751733918),(430,53332018831380),(438,120960574890080),(439,102812659482652),(441,14361501719),(444,118210990252185),(445,468428243558047812),(446,61030076661810),(447,562997787881611289),(449,508966138500931657),(450,815249391236620296),(451,139104731226293),(452,3959676953),(455,117111478624409),(458,869297544232173712),(459,14765695124),(462,12130503657084019167540846190651318278),(463,34156139369260884686962705),(465,563012082002993172),(466,414379000178384921),(471,164715443044785463092482039876918622453766),(473,67),(475,117654053101635),(478,968391031295574075),(479,199),(480,120960776331477),(482,68726054076475),(485,869297544232247449),(488,1460447394036899638902293786656772),(490,11953868503918762827780),(491,76473819347059323438211168),(492,2292179711695852248359965428883460),(493,72845713686606737757225056),(495,7121285486749086908460),(496,179226167279687),(497,179227241021511),(498,179227241136199),(499,29246444045507208352208888172732645380),(500,1260139122980914495032458456927813286632783876),(501,1126018118638256230),(502,18777576772944821306855459870476582918),(505,6166129849513340434471460557422600),(506,544992184659943460),(507,1472735358306844738),(508,490949539156008968),(509,4464621025377800003625),(511,869297544768987180),(512,153825576535775970380410001822637191462918),(515,68727664943196),(516,3837359656632313913361),(517,5132046388460297040835262532231264),(518,245139331745735427075713703942),(520,65289853454955023696666717),(521,12913270351230808047702),(523,136902687793254),(524,1338762840237682928254857150251012),(525,59380540481577),(526,67793143081153682580200889057141964828),(527,1824016129241743426),(528,14647012061240331747334),(529,7584145467),(530,1108016363505238055),(531,65289853261284844677865541),(532,1112510068535361684),(533,67076786659347),(534,9224241334399142150288),(535,1139548160517644384),(536,2039920),(538,1108004270019068056),(540,14499519186090680950788),(541,302090014420104030892635496468),(542,2550308883),(544,1139531116542730261),(545,972894081235075208),(546,136903762026592),(547,2068969205491009173372146391498756),(548,869295894494969900),(549,508966138500522031),(550,13423386765),(551,139102516633696),(552,7969961829224420671590),(553,7969961829224621998182),(554,11275280489),(555,7969961830873889439846),(556,116558434312221),(557,2535581006945487485925754734264326),(558,941364485729419361),(559,106115691405329),(560,122610177523809),(561,131957436268718),(565,2292187140848167779548963253985286),(570,12396644407632368042000),(571,12396716465226405969936),(572,18611139252880031170941630281695674372),(573,468411747930578980),(574,65289115531152729956319369),(575,9076689864068373659707),(576,132505178546272),(577,74960522070064161944240280),(578,29017319088586640263872516),(579,132505178087520),(580,7),(581,7969862735736417230996),(583,1328587180855132166),(586,180759194708942752430703058948),(589,262470492332660276116620591122),(591,15053106181176799477826),(594,97926090784102505085403161),(595,468421096061042709),(600,76472564936935468287819872),(603,118761551708308),(604,6509813785),(608,88520954478620),(609,76473450380646057805398112),(611,8892402629993032056876),(614,139103993241696),(615,138003474981012),(617,869299193835233324),(618,970576426671518795110937862179),(620,277332120402588647808542720046),(622,119311441764448),(624,136903963369685),(626,119311441666144),(627,1572949),(628,119311441272928),(629,563003285104205849),(631,4169401060404647665689),(632,119311307448416),(633,1573016),(634,119311307055200),(635,119688157651866461701718110),(637,14765719765),(638,1360496558433943909497995717185742695150354450),(639,119310501748832),(640,16644571256),(641,14497259613),(642,60755643707594021924831328),(643,689132111143583796),(644,1085473625820438688),(645,4464598501331611066393),(646,1085473625619112089),(650,53332421533776),(652,2454451362183097805952091984961542),(653,139103053258848),(654,1825580282690812405835944039596036),(655,9335047914476654723168),(656,544997684701429808),(658,122609976205408),(662,53332421115933),(674,262472305979671137239836409884),(675,66528037330980),(676,486445938924494893),(677,121510733455456),(678,139103053766752),(679,9334291219568094642201),(680,122610245099616),(682,990910679237263456),(683,999920078052130912),(684,8191345279406278180960),(686,999917878492004448),(689,120960574849172),(691,12483723309),(693,18777455066105684195568632766692392966),(694,8389533788),(695,4464621031975742414896),(700,1112506214002770006),(702,468403501526229000),(703,64383048193591433140961316),(704,139104395952172),(705,12913153249393756520478),(706,29319587400946348349267974),(707,36573585094538936245846022),(709,122610177982622),(710,8892235973166782791776),(711,139102516748384),(713,92919000629276),(716,2150158272886626316082624747159558),(720,1085497266058690656),(721,120960776315028),(722,1121514517668733024),(723,136902688047200),(724,118210989776998),(725,110512261242976),(726,2072768),(730,68725651447885),(732,68725584339012),(734,53332488216599),(745,32439150084116),(746,18777455051246776282575400833308999684),(747,21762362033678585266511876),(749,19948973277232295430979588),(750,163421989345381918547571277828),(752,508963937866588201),(755,31435650392684366317953041),(756,65288783381669163500552242),(757,1783450743219552262),(758,1783483732595408962),(759,50779459603700455433273368),(760,1765436344710070278),(761,99516071190556),(762,1805968741356404742),(766,7382818857),(767,436899197338927172),(768,66527366094893),(769,468421094047817733),(770,1841997538375368710),(772,1837526928123854914),(778,968391031363141734),(780,139103052759068),(781,53332421509152),(783,1769972933713297474),(784,7382769755),(785,544989435880906757),(786,1769974582980657197),(790,1806001730732261442),(791,1751958535203815490),(794,118781131209721819748122660),(795,34156176253737988654686274),(798,20272877093991946993734425472776847364),(802,68727664713805),(803,1121531561441165408),(807,864783491727204389),(809,262470491963644309505084358662),(810,132507057872940),(811,139104127639596),(813,215508507033606),(815,1517738365204692998),(816,1080994218401955885),(818,869299193835102304),(820,4169450608248966471721),(822,207996898847158481117142654980),(828,18777536198219979028368010200595283974),(829,18777556445963633917014614937903874052),(830,277317913421027124641863434246),(831,18777455066105985688982614147023896580),(834,121504357154844),(835,166076406399534565760197194603792569712646),(836,8389484636),(837,1067482317055287474),(843,53332152926233),(851,132504104607788),(861,9076770979995400429720),(862,19948788832312304915841028),(865,14462796846272228753414),(867,563017031214702669),(874,1085473625417711660),(875,2535546340695083411080946099732484),(876,66469431866112291410772423994799177746),(883,158471136067117589551607054342),(884,8052339464828810258825950129078276),(886,3355828265),(887,279807395243324200018656829446),(896,4169432585602844958740),(897,29924234832243091239510022),(902,8892199937772627370028),(904,10219793473103403728900),(905,118479231764688491327504390),(906,14499438098204019703812),(907,68727060832347),(908,101167217483805),(909,14647012050793696116740),(910,14794586003383372529668),(911,37177273155511917161349126),(912,144295842330118956928087767470562292736006),(914,17946687566262115707295771330328510504),(915,508946893087514649),(916,262470491963644302907209203716),(917,3252489),(918,3350793),(920,3219725),(921,3837125451857222901777),(922,307041169819187842248815951900),(923,277330608654923735874344075280),(925,8892199937772157141036),(926,15052948535398095282194),(927,1783487582161289282),(928,153824911637814440555646373703251495354374),(929,262468981064669255241939746839),(930,17614380554937997392819078959513059334),(931,13422764137),(933,3252503),(934,170159794904020160678759371092746716782598),(935,3350807),(936,3219739),(937,14610226646838981910546),(939,3350811),(941,1523779),(942,14499438113597450928132),(944,3318049),(945,1463728159052103746),(947,3252517),(948,3285285),(949,1338767792904755849467804898082820),(950,3350821),(952,3252519),(953,262470492258837264976979705860),(954,57181517406246),(955,3186987),(956,3219755),(957,3285291),(959,3350827),(960,7584178238),(962,1085497266528395308),(963,477902588271589575270385000452),(965,3219773),(969,3350845),(971,207996898847158477818741964804),(972,4464621018778112958470),(973,3252549),(974,3285317),(976,3252551),(979,6789217039383656046660),(980,1139543210835910700),(981,307041169708493863709141647388),(982,7121298989300558536748),(983,563012082002632740),(984,106114550341728),(985,1085473625820364844),(988,869299194036559916),(989,139104395681836),(990,8154447287659701805158),(991,869299193835233376),(992,1139548159443836972),(994,168796006615221842187011064880922290601988),(996,436900845800628241),(997,1753174),(1000,2039989),(1001,18611342116594985533689393480256978960),(1003,468414498118631429),(1006,1245249),(1007,36573990922908558728339462),(1009,626473226818993890659621290028),(1010,8892303531561588949088),(1011,4161183782),(1012,4161183766),(1014,4612231016110411513876),(1015,307042983687591156904517713964),(1016,534838459649439140401545289766),(1018,3837337145229300703237),(1019,29139809804293),(1020,4169432557562143907857),(1022,14124386208149332750489883382655270916),(1024,486445940065509412),(1026,66498742218951368842371113),(1027,990909029164671124),(1028,3837386673830085402632),(1029,468421092906835973),(1031,14462684237588974477318),(1032,6789217063026914132008),(1033,117110136283160),(1035,1736788),(1037,959372835650084888),(1038,64382716314351885700243604),(1039,8389492828),(1043,117110136520728),(1044,20771641816174131328852502499653894148),(1046,2039860),(1057,563017030879158357),(1060,47833453936665),(1062,117110136283164),(1070,1277980),(1078,544986138151559204),(1085,1376296),(1092,7583686697),(1097,3800358068347996520473),(1099,463910896545333273),(1102,990910679572979860),(1103,468418894219214865),(1106,215427259165951390382534369286),(1114,1474612),(1120,436896996167753753),(1122,3837386691975651516454),(1125,436889297707253777),(1126,901179),(1129,68726725288021),(1132,4161151023),(1133,8117540287063126081677),(1137,1572928),(1148,1638472),(1149,9224425999028509573298),(1150,67075712704547),(1154,20272877111327036847822922295124475908),(1160,71939019177761330239701044),(1161,10256777042040805589010),(1162,2031736),(1164,14647012061241271173124),(1165,136903493427353),(1168,4464602998332289523737),(1169,57180846399524),(1175,11274723348),(1177,468428243020881925),(1178,16980345019),(1179,99515802222620),(1183,563012082405548100),(1195,7248609347),(1197,68727060733981),(1198,18777455033912895575613404329927639046),(1203,4464620998986635198472),(1204,508960089374457885),(1205,153825244086829875345467957825136062767110),(1206,508963939410526255),(1211,17044376592404),(1217,770107),(1218,12148162581),(1219,163421989087109479419942584324),(1222,139102985781292),(1224,101166882299943),(1225,18777536198219676280431294076728623120),(1227,563003286043754525),(1228,57179973951495),(1229,117110136447129),(1237,53332488675360),(1239,116558433640501),(1244,68726725288027),(1245,972894631594459205),(1248,51682885672985),(1250,29140413784069),(1251,136903627808952),(1253,136903694753973),(1255,88859811156718598131875874),(1256,1085498366040219817),(1258,66527836299334),(1259,833265447134036008),(1261,8117540287062857916569),(1263,139102986371253),(1264,1523770),(1268,12550865077),(1269,106115422920873),(1270,7121258456903374553112),(1271,833258850064269364),(1272,4169450606599229218833),(1276,797230050293841964),(1278,1966192),(1279,27204003916433218269806615),(1286,7121271967702794297488),(1293,483350),(1294,66527366250532),(1295,3557064724),(1297,1245208),(1299,66527702081572),(1301,959366238378991769),(1302,237708971094869580593655521284),(1308,101167217672250),(1310,10470006837),(1313,136902687924377),(1315,7584145446),(1317,6510305342),(1318,563003285440069652),(1319,1736769),(1325,7047484995257253568648),(1328,136902688120985),(1331,106113677860892),(1334,61030076842052),(1336,46733808017427),(1338,1121506819946389657),(1340,1085478024068276377),(1343,1139531116543770772),(1347,56628070391844),(1348,409607),(1350,4169401049959085973529),(1352,67627213717540),(1353,328785314464317460),(1354,3837138964855463813125),(1355,1085497266528592041),(1357,382851052867067929),(1359,328785314934104084),(1360,117653918883860),(1361,3578997135614385790996),(1362,50583239729172),(1363,47834460659732),(1365,468421095054409748),(1366,436895897998303252),(1367,436895897998499869),(1368,508966137225617444),(1369,3579096243393221804052),(1371,59380540809289),(1372,508960090381426720),(1373,3579051196402905620505),(1375,106115020243113),(1376,50583374045204),(1377,16846364856),(1381,544758000333760900841534439432),(1383,139103053717600),(1384,72845935074565467380719792),(1388,47832916967449),(1391,414377898519330836),(1392,4169432588350818648072),(1393,3557105684),(1395,67626139820052),(1397,563003285440184340),(1398,1697253593662491852804),(1400,14161453204),(1403,1112510068736827588),(1405,3557081110),(1408,12550840468),(1409,106115020169364),(1415,5838954521),(1418,8389378110),(1419,120409073868828),(1421,16980345011),(1423,3763523139640452431888),(1424,14361993223),(1425,109407246131222),(1432,2292135137391735948499672895717382),(1438,9076793500193768792262),(1439,544994934244581412),(1442,47832917041177),(1444,50583374045252),(1445,972891882211819529),(1446,414377900465627161),(1447,414379000178581529),(1448,869291496448458905),(1451,16980344890),(1454,1338767792904755858476653420265476),(1460,9999654953),(1461,96768365756455),(1463,2251510887994791519974630409420804),(1467,999920077515260000),(1473,2292174757820739162940200003551238),(1474,1237051),(1476,508953492036362276),(1477,540388671385284996306840201641253796888580),(1479,12349513749),(1482,16845807764),(1490,4169292949822187536409),(1491,436871705521192977),(1492,262472608284849956899566780422),(1493,16980345051),(1495,468421095389954068),(1496,382846103252664340),(1497,382835108740366361),(1498,6912786473),(1501,67077793439806),(1505,262472608284872478747336753158),(1508,56630553681956),(1509,508953492036362281),(1514,62129319690299),(1521,59380540547113),(1523,1677885447),(1525,62129588469808),(1526,53332421550100),(1528,62129588469796),(1530,67077793439838),(1531,869295894964731967),(1536,468400752277266437),(1537,277332120402588647808542720049),(1540,7583785007),(1541,5704802324),(1542,36876074803851928086536213),(1543,6510043167),(1544,119989023854029137942831110),(1546,1926992330709070757955680631570436),(1548,8187551775),(1551,427859558866821140),(1557,105784551419031454325391380),(1560,436899746557763616),(1569,11695532999000167858180),(1573,2474733778134237263694490285244422),(1575,2147688455),(1577,53332421550112),(1578,8187830331),(1581,14610379787920023584796),(1582,468400752277372933),(1585,508960090381066257),(1588,59380607557667),(1591,8052374124126931631161220175904774),(1597,6174711875),(1601,563017031214604365),(1604,58830851776553),(1608,279802861439459256778939826182),(1611,105565196886075),(1612,67074169061402),(1613,468421093242339333),(1619,9076798001593969721415),(1620,2150158272886626212480041504374800),(1624,59380809400388),(1627,6912696361),(1628,6510272571),(1629,563017031214702677),(1632,486445940535369796),(1638,563012082338537545),(1639,9261373532570816012486),(1640,117110539198617),(1644,1769950940862922756),(1647,184665178854596613),(1648,34156250072247176593457220),(1650,3911146645022183063623),(1654,29140413743109),(1659,1744450649112204177523799582883844),(1664,3800470659438259503139),(1668,869295894494970001),(1672,136905707823257),(1675,18777536198217863039293849016153014278),(1676,2109623164542644889250220908724240),(1683,837768490630062117),(1685,139104999874588),(1686,2271870063785038429046003443376148),(1688,508960090515644448),(1692,563003286043729945),(1693,508966138433773641),(1694,279807999890746491212096733190),(1697,49516217569339215357416406451875053602),(1700,563009334029287492),(1701,563012082740928553),(1703,136903627645081),(1704,869295894963937313),(1707,982944339723124794798035222532),(1712,12147122197),(1713,81915763957768),(1717,9187446939739324203160),(1724,1844859075298320367636),(1729,508966138500227081),(1730,46857153055948558150017808277369405452),(1731,16980517099),(1732,1085473625216458918),(1734,486445938924494889),(1737,53331682893845),(1738,16980475997),(1741,59380607639588),(1744,486445940065468436),(1745,8052280036755010774952832925745156),(1746,29139474259987),(1747,29139809804307),(1750,62129319551012),(1751,138551350435869),(1754,62129789788198),(1755,3959734294),(1763,68727060881470),(1767,8389509214),(1768,8117526774615245389972),(1775,12148170810),(1776,12349513786),(1777,62129319616557),(1779,1523835),(1780,1067415241476603984),(1781,7248306212),(1782,46734747705364),(1785,468428242215673861),(1792,46732801245209),(1793,436871705521209361),(1798,56631157571625),(1799,12550840341),(1800,12064494896574430781444),(1809,8188051503),(1810,990909029164687508),(1812,544994934244581396),(1816,508966687786893403),(1819,50583239335955),(1820,468421093242380293),(1821,486445937917722644),(1822,102816686710932),(1823,483366),(1824,3837359656632314044433),(1825,16980590797),(1828,563012082808160292),(1830,47832916992025),(1837,2550341651),(1838,990879888884989980),(1842,468403501056442376),(1849,117108257234972),(1850,225203073663139875),(1851,101167217713180),(1853,102816686710805),(1856,139104060407995),(1859,119857371897885),(1860,486445937917763604),(1862,53332622417941),(1864,959372835650158745),(1874,507911),(1875,49515893021059882311932294552961187875),(1876,139103053717532),(1883,508966138097770532),(1885,12483272757),(1886,12482682909),(1892,16911966261),(1893,12885925941),(1902,2535581008456349590017015153819654),(1906,121510330073116),(1907,995357646566006816),(1916,302091223419751159163781742658),(1918,16980476091),(1922,139104396091436),(1926,119988322751637602145714180),(1932,53332153114694),(1960,553999935684206630),(1966,114905475416096),(1999,3652860692343604428804)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2294978 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23e43e580b703e5 0xd2427884dd0962 0x1f2a0f9c29b159e 0x2cfc45288f907b6) (w 0x7d46cd81f3102e 0x12241d98f050c62 0x102c5118659038e 0x734029821a83e7)) (q (w 0xc54016858d0f62 0xb7c2a7405385ae 0x14c45a821b83fa 0x288c0e381f310f6) (w 0x2d420e3cf050816 0x32455241f38396 0x1a1456788170693 0x23e437586ff0a4e))) (q (q (w 0x7cc51182d70b42 0x102e43d82d7038e 0x2b7c1a682891a4d 0x39c06482fb116a) (w 0x146c293840b1446 0x2b3c40b86eb0d0a 0x147c274848a8963 0x72c567851b01d6)) (q (w 0x1be2075c4b105f2 0x1bfc0e380eb0d72 0x2b3c40b40eb838e 0x5f6067817c8917) (w 0x1bac1b186850dfd 0x35457144b1838e 0x1604342848b0a3f 0x102e20586eb0962)))) (q (q (q (w 0x2e52245c0811169 0x22d418b86f901ce 0x102c37f851b159e 0x172a073c1c701d6) (w 0x2452075c5b10c76 0x1682073c04501ce 0xf4c31e41c785ae 0x361c073440b879e)) (q (w 0x1d1a258c5f901cf 0x380228dc0e7038e 0x14c45a454f83fa 0x23e40a48a230a9e) (w 0x205c1df8f050c22 0x14e07384b10a36 0x14c07384c30e8d 0x39a029c0e70bf2))) (q (q (w 0x11448a805308aa 0x1ca2029c13f0b5a 0x21f2073c243048a 0x24f209fc41b156e) (w 0x1ec4074414981ee 0x1b7c23f424383ba 0x95c05542458d66 0x2172119c2330596)) (q (w 0x14c49442578aa6 0x41600f810488ff 0x576083815d1479 0x12c627285510ab9) (w 0xea40e0829102dd 0xc5c0dd416f8592 0xa4635e822a8377 0x6a0d6c1ad10b9))))) (q (q (q (q (w 0xd9c0d6401b8a52 0x7ca0d6c39b0da6 0xda418442c985ae 0x4542328b4a8987) (w 0x8e42b880ed0b36 0x137c24e806903e2 0x10cc21b85d08a37 0x8a611483848a53)) (q (w 0x8620b8c17113fd 0x30442f64385891e 0x15465f682f71556 0x154e012802715f5) (w 0x1b7c123838d0e11 0xe360068ec8848f 0x2dba2adc55f0f81 0xfc404455d84fe))) (q (q (w 0x15a602989fc8abf 0x23aa2b9c4f513b5 0x1f4448a458986f2 0x4604280108b1b) (w 0x1c22042c54d1755 0x1a9c02b454d8da6 0x167e35a86ba80af 0x17fa2e2c0170cd9)) (q (w 0xee43a145fb8922 0x178630785e08bff 0x2b82306c3b50ee5 0x14fc2da46178c2e) (w 0x18f6752875c8b6b 0x74a328c39111b1 0x18740c341d38b5e 0x22e5f3808a830f)))) (q (q (q (w 0x1c4a04fc311013d 0x7e40df431180ea 0x5560aa885c837f 0x217209ec13d10b9) (w 0x158442e45658aca 0x186030885c8ac3 0x21720e1c1c310b9 0x6dc42e405f80be)) (q (w 0x58e0b1885c836f 0x73a031c14500c5 0x255c3924145828a 0xfa606383e8839f) (w 0x1876067872115bd 0x135c0c5c18b08c1 0xda44268a3888c3 0xda41a144d786a6))) (q (q (w 0x1de46a1861e8cbb 0x36d415c82150f06 0x17dc34785af0896 0x17dc1b2868d08e6) (w 0x18fc36389b9069e 0x39cc1a184be8573 0x17de0c28e86897f 0x99e0b182670671)) (q (w 0xa062b880ed0501 0x1edc60c80ef0e35 0x31a429484751326 0xaa419f85e11522) (w 0x1ccc71c86431712 0x57a19fc1f50c26 0x3054385415f89da 0x136219ac6df066a)))))) (q (q (q (q (q (w 0x1bfa336c28314da 0xb4432c83630aca 0x9d404d845c85a3 0x161c0fe8f050f52) (w 0xecc2c2887b05ae 0x11416889150912 0x23e445a881700a6 0x2a9405b8b948137)) (q (w 0x21ea13ac6f91b2a 0x11760fa82d19606 0x18c46d085d1016e 0x23e41e4861104ea) (w 0x26c0408817122a 0x5fc1cc409b808a 0xc8453383b084eb 0x3af232cc2d70acb))) (q (q (w 0x128412c46778dca 0x3af477246918136 0x1bac34887bb0b02 0x3d7454b46918136) (w 0x288c0d0802b10f6 0x27842938ea91d22 0x3bf437f86b90d62 0x1a4445a80530df2)) (q (w 0xd446ef46958136 0x1bd400f87cb07d6 0x9d41d443eb9d52 0xb5c18a816f005a) (w 0x204c0d08a9f10f6 0x24d41cb80b7109a 0x1a5447c83bf07d6 0x22d404080530242)))) (q (q (q (w 0x1a204dc09b0d22 0x1f2a0b7c2850316 0x9d6029818b803e 0x136c0c681810759) (w 0xb5c1bc81270206 0x94c0e0821d005e 0x245413a81b504b6 0x11414d83bf066e)) (q (w 0x38fc457402f8136 0x40e30982688137 0xec20c0c48113a1 0x1ec436a418d8636) (w 0x876029800e8383 0x38a2134c4dd08a1 0x213c4b289290192 0xfae2c688b484eb))) (q (q (w 0x18c4228c527103d 0x1a46029800f09b7 0x1a4435046958d32 0x1a7e567800e8d33) (w 0x2272350c44d1cb9 0x5ba351c84d0686 0xf0626f83c10f7a 0x115a006c00d001d)) (q (w 0x3a22bc4df071e 0x195c21746bb8b5a 0x97c23d442f8dc2 0x2c7c2ec837a88f7) (w 0x18245e187450b3a 0x168a1bdca6d0c0a 0x10cc30645d99ce6 0x12fe35084be8c13))))) (q (q (q (q (w 0x237a32bc8db1cb9 0x1afe1a6836307fe 0x2544276812f14ce 0xc840278505003e) (w 0x1afa360ca1f016e 0x131467046bf8642 0x25444b183c91562 0x13d427482c9128e)) (q (w 0x251c2718950898b 0x23342628587003e 0x4ac09488df1306 0x494186804901da) (w 0xb7c190882b06ee 0x1b044948a1f016e 0xc8435f8a670756 0x4961f089d48093))) (q (q (w 0x4a66ef8353001d 0x2134581802b10f5 0x377c00788e306aa 0x8b2015c04d0d6a) (w 0x3c438e820903d2 0xee2fa8e030076 0x8b40c387d70d79 0x10407880f501ee)) (q (w 0x13a603a8686898b 0x1e9466c874f1225 0x16dc67b46878f3e 0x1a1c1f085e50d56) (w 0x181c108843d0026 0x1ae405086ca8027 0xc641d582f90d6a 0x7360e68d088143)))) (q (q (q (w 0x10b6216813d024d 0x104a21ec55d0669 0x1b4c3028edd0faa 0x22c60c81108827) (w 0x157610487288117 0x1862b080611cb9 0xd0c71284f10d41 0x194a2b0c84d0d46)) (q (w 0x380a028c2a700a2 0x16de329872901e2 0x1b4c295857509d1 0x2a540f285b68c0f) (w 0x396c637405180a2 0x17b40288299041a 0xa663508e2480a3 0x8bc33ec6510cf9))) (q (q (w 0x136c34e422f8d7a 0x11f428244db96ee 0x1bfa23ec1cb09fe 0x18ac12d45058c32) (w 0x17661a185d88d0f 0xd0c27a8e73097d 0x1a8609e8266897f 0x77419c81550155)) (q (w 0x6dc0958347024e 0xc8c32340ab8386 0x13c19b87e4824f 0x6de2a58ad082ab) (w 0x238a0eec3230b4d 0xc7c0964339871a 0x124c499811a825b 0xe3445a411b8d52))))))) (q (q (q (q (q (q (w 0x1d94101431f91c6 0x642d9840d0c5e 0x38a42e885c91962 0x23221c6c3c90c22) (w 0x53c5a4440d86aa 0x3a2a5c3c9154e 0x60c33045a78ad2 0x17cc4eb83008c8f)) (q (w 0x1fb438185c88d7f 0x1b5a364c60b0c7e 0x38a466085c903fe 0x184432585b9167e) (w 0xaec2d046cb8792 0x1b5e21889148d9f 0x1ca237ac35f11c5 0x16ac47c46fb842a))) (q (q (w 0x55627a81548b57 0x19742e883c30ae5 0x22ba2b9c64b03ea 0xc6c1d6465d9d7a) (w 0x150c06483a28e07 0x1c4e16587028747 0x1982390c35113c1 0x1982391cefd1c86)) (q (w 0x18ae37c8e430c56 0x39da330c2c10cc1 0x13e42268e5d0246 0x38c578889d097a) (w 0x3f412087368247 0x32455d83a30b6a 0x14f40d0859d0d12 0x1c963b184a48747)))) (q (q (q (w 0x167434486091a91 0x131408a46099372 0x3a2239cc6130082 0x11063098d8d0882) (w 0x9045f680eb0fa5 0xf3c29b8abb0342 0x184c0fa80c91556 0x16262c488e48e87)) (q (w 0x38ea200c4010d25 0xf3c66047458666 0xf4c1008a1c8e8f 0x33c30583ae8e9f) (w 0x1e8439f827c875f 0xff401e83e5163e 0xf2423685fb0c2e 0x14cc1c6427d8c16))) (q (q (w 0x1d661e485fb1982 0x29fc40388fb0979 0x17162e285c88ebb 0x5f227cc4f90b45) (w 0xf420beca270c62 0x175c3fe415782ae 0x1d7e52d821e87a3 0x57e20a815f081d)) (q (w 0x2452207ce731039 0xa8c11e441594c2 0x1d962c382588ec7 0x19823b9c39b0d7d) (w 0x198672186f90242 0x2c0a3bcc9eb13c1 0x1e8e4228795909a 0xc9619083251119))))) (q (q (q (q (w 0x3b407b82851179 0x3dc14289508f4b 0x154c1d7428581da 0x9f410289108f53) (w 0x1596165856484fb 0x1ede170891918b5 0x36e3f380db0fd1 0xe7c239861b0e7d)) (q (w 0x44407885db0e36 0x6ac2ed81568f7b 0x2a247cf41578f7a 0x7823e0cd9b0b96) (w 0x35e45f841e185ba 0xd745f68ca90bb6 0xfd409a45db974e 0x1d1209ac1f90c26))) (q (q (w 0x26e43058e3b0196 0x165420040cb8c7e 0x32c2200c1990356 0x10e632985f10872) (w 0x16563b987a31061 0x21ea195c3c90655 0x148c0c947a3862a 0x2c409d425784ae)) (q (w 0x1cc43a8805d02a6 0x182432484770f6a 0x2a8c5d381110b7a 0x265c29e835519be) (w 0x17630984eb0342 0x17b2058c3910bad 0x13dc310413b840e 0x16cc7cf89050e36)))) (q (q (q (w 0x1bec7a841538b62 0x12a43578597067a 0xb7c50f80c3094e 0x11942fc874f0b5e) (w 0xf0c472804f02be 0x193431d82c31792 0x200c08381fd144e 0x57e029887711c2)) (q (w 0x289c31884cf0ded 0x57c40b8ea91ce6 0x57e00681fd11ea 0x97419e8d010e51) (w 0xb7c50f80c30952 0x65c513863b0c9a 0x28741da874f0b5e 0x122161c1fd0bf2))) (q (q (w 0x7c16185ef04b2 0x17e4083800d03fa 0x14c32c888e8093 0x1264fe815f0092) (w 0x23ac1bc876511c9 0x21dc40181fd003e 0x24a20afc00d11ea 0xb0e41585870d82)) (q (w 0x39cc24e84e30ec5 0xc844a882c3128e 0xbc447801f05ae 0x1244fe81fd02be) (w 0x1264fe821d0dae 0x15420afc17d1445 0x26bc0af884f019e 0x289c326863b032e)))))) (q (q (q (q (q (w 0x17e42d781fd0942 0x1bfc754881682bf 0x57c5138631001e 0x5f636b804903fa) (w 0x237c1e687870a11 0x224494834b143a 0xb7c5d989470686 0xc6c029891703fa)) (q (w 0x14c51188f5111e 0x27f400686d702fa 0x86c511417d8092 0x54a10dc00d11ea) (w 0x2a442e58549078e 0x1c7a161c61103fa 0x78c1f282130812 0x1ca47cf879f1716))) (q (q (w 0xb7c0fe86250bda 0x119428a41e38c9a 0x54c33186af0d36 0x9740f186dd0c42) (w 0x3ac16186310c9a 0x2ec30a89290c22 0x153c50f89c5128e 0x213c4a882d70972)) (q (w 0xbc4158917111e 0x7f416f801f0436 0x5f402486d713fa 0x4d2024c9fd043a) (w 0x82c3cb4153820e 0x7f4300822b1802 0x193430985af032e 0x213c4908da717c6)))) (q (q (q (w 0x28745f1815f04b2 0x1fc20a9c15303fa 0x12ac27683cf0aba 0x29c494815f867a) (w 0x161c30180c3094e 0x245c0838613001a 0x5f600f8951016e 0x78e0b7825700d1)) (q (w 0x138c24e89bb1b19 0x32242a9817d128e 0xbdc05b801f12a2 0x299c0fe861305be) (w 0x84e35d8153005e 0x1c7c302841d0e0d 0x2ea406d83930062 0x9842be803f0072))) (q (q (w 0x78c49482130c9a 0x251c27187f1041a 0x7c05b895102fa 0xb7c2a9891705ee) (w 0x322400681fd005e 0x299c08381530c26 0x57c49240318d76 0x180c06184a7014e)) (q (w 0x9644a680b70b0e 0x32240fe801f143e 0x243c41281070c26 0x1aec533803112c6) (w 0x1fdc20c4031801a 0x1ccc01cc2df03ce 0x20ac48b884f1b4e 0x54c30981fd005e))))) (q (q (q (q (w 0x169c4fe80310d76 0xc61b286d70092 0x1ca43cf86710249 0x1d1a01fc42b0e2a) (w 0x22d2024c5330c9a 0x19c431440318062 0x864465848e814f 0xc206dce5b01e2)) (q (w 0x5c708403186c6 0x54e11683e1054e 0x512018c0311169 0x27a40bf839900f2) (w 0x4aa016c02d0752 0x57e1d883a90386 0x4c1f08bed07ed 0x1362009cbc9176a))) (q (q (w 0xe2c14588cd1496 0xc418486ba82fb 0x39c19a41c39446 0xb9c1c582ed1436) (w 0x4e405a41e38dbe 0x18b439487550273 0x38fc52586fa83cf 0x7f636f838b05da)) (q (w 0x260c50d82450501 0x39c68042138716 0x12b44f087290d5a 0x18c46ca8efd1c6e) (w 0x16bc513880b01d6 0x2dc5f68c0b0bf2 0x8fc11a887481cf 0x19c405383150e12)))) (q (q (q (w 0x79c17c863b0db6 0x7fc25c81e31bbe 0x2fb407381f503da 0x12435d80b71816) (w 0x17e42d781c3032e 0x2782073c0310dae 0x18c41da8efd03fa 0x289c40580eb143a)) (q (w 0x17e42d781970092 0x70c36b80e708ba 0x39e00780310d76 0x1aec073802f001d) (w 0x21345ca8d2a81cf 0x225c3d140eb902e 0x4a426f82fb1252 0x127450e83c30976))) (q (q (w 0x2b2a094c01f12a2 0x24a47728041030e 0xb4430987330c2a 0x127422e81290972) (w 0x251c426801f12a2 0x41c35d80e701d6 0x39e36b80310386 0x39c369864b1085)) (q (w 0x3e658080f881d7 0x2112094c6f501cd 0x2c0c0c3c5f3109a 0x4a418488448387) (w 0x15fa0f1c03101d6 0x7c3098847093a 0x78c184845d1062 0x192c36b81870386)))))))) (q (q (q (q (q (q (q (w 0xc409480eb01ce 0xc40758936830f 0x70e01881291606 0x1420f1c9370061) (w 0x184c6448d9b1512 0x1e8c15540518c96 0x12e46f5805103fb 0xd4c40f852b0a72)) (q (w 0x61c0e181e308ba 0x39c32580eb0252 0x34b2028c6d70062 0x39e06481a10a6e) (w 0x2542075c1770e41 0x4a094c92906f2 0xd4443a81f51912 0x17e42d781970092))) (q (q (w 0x6ec180875b01be 0x237a06fc317005e 0x7c009817d0376 0x12464489171056) (w 0x37c44781f50c26 0x14436b803101d6 0x1441b48a2309ce 0x31ec3a180e68027)) (q (w 0x4c02885370dae 0x205c40d86ba8027 0x12da06fc0310026 0x2042075c49d09c6) (w 0x54c5434177862e 0x84450e83f5176a 0x20c20a9c5f903ea 0x54e00f815302ee)))) (q (q (q (w 0x251c4a880e301d5 0x288c00f8153005e 0x4c36b80df0d76 0xc5401640df8062) (w 0x14435d810705ae 0x2392016c0df0062 0x1ce447582710a36 0x200c47081a1003e)) (q (w 0x2a8c1058d5681d7 0x19342f6860d037a 0x184c644841b143a 0x184c39980ea82a7) (w 0x4c40b864f10ee 0x14406f86d7001a 0x1dd403d40eb805a 0x17e42d781970422))) (q (q (w 0x28741da815282ef 0x17e40cb852d19be 0x54e0fa81a10b5e 0x1ce44a8851b1251) (w 0xbc3998917003e 0x21ec0fa81530c26 0x68401680eb102e 0x4c02886d701be)) (q (w 0x4e4fe805106d2 0xb64a686151249 0xa8a028c0130439 0x27f206fc0e305fa) (w 0xda435f405180a2 0x14401884a1149e 0x3ac4cd881681d7 0x1762075c0310442))))) (q (q (q (q (w 0x139c40b836909fe 0x205a0a9c0510026 0x54c47288010ae6 0x11541af864f10ee) (w 0xc42808a2301d6 0x114028864b0026 0x288c02880310986 0x3e2005c00b01d7)) (q (w 0xc440b86eb109a 0x144005836900a2 0xc5416b818c8017 0xc6c1a1808881f3) (w 0x106c64483288113 0x2c5444283930c26 0x13942b883b71382 0x149c297855516ee))) (q (q (w 0x22440b881f0b6a 0x192c018831b01f2 0x120400580eb0da6 0xda402881210026) (w 0x1fcc365415380a2 0x5cc0f3418790fa 0x1f044068ef9016a 0x31a471c8deb1912)) (q (w 0x61c0fa861300fa 0x1b4c09f852f0a7e 0x3e4325881f06a6 0x14400980310016) (w 0x1f607581530242 0x1f440b884d0531 0xc418d881f0a4e 0x144009800b0c96)))) (q (q (q (w 0x27f4028836902a6 0x4e20a88e28017 0xf8c78c40318346 0x30c0f287150f3e) (w 0xaa416f819b15c6 0xc451140518016 0x176c0cc85dc8063 0x22d42a7803080fb)) (q (w 0x2b0c3304031902e 0x3c0d188e30632 0xc601880b5922a 0x952075ca67081d) (w 0x245445a800b1bc6 0x94a018c0b50062 0x2d612d86870526 0x68c1a9811f11c5))) (q (q (w 0xc648a80310392 0x2a08fc4e508a5 0x1adc37c412197aa 0xe6205ac0b5023e) (w 0x19941d88077050e 0x118a08fc1cb062e 0x1a0431582950dc2 0x16a4384413f8016)) (q (w 0xabc24241538da6 0x4820b9c5c903fe 0x27a408f41218716 0x196c58a411f862e) (w 0x6ee32386fe830f 0x1a0437282c10e45 0x70e00785670016 0x4843bc41c98392)))))) (q (q (q (q (q (w 0x24540d188e304c6 0x247a090c1c910f6 0x153c41f8d4f00a2 0x238c40688f7123a) (w 0x183c48a80310346 0x146090800b1bc6 0x1445e58259128d 0x24a2028c1210016)) (q (w 0x144250803104b2 0x2e9412c884e83c7 0x144250891b03c6 0x7d448a81a311c6) (w 0x14600581210552 0x7542348ba91305 0x1bb438486670bc2 0x190c36f82e70716))) (q (q (w 0x23dc6f0800b0c1e 0xc440b8bcb101a 0x22d418c800b0242 0x68c471891500a2) (w 0x78e01888f880a3 0x288c0f2c7270015 0x238c028891b03c6 0x14609089150346)) (q (w 0xbe20f1c46d0bc1 0x24a448f80a103c2 0x288c22288171562 0xc642d2812d1396) (w 0x7d401886430386 0x2454028800b0242 0x2472028c1a311c6 0x1b4c01886431086)))) (q (q (q (w 0x2112018c00b00a2 0xc466681e50986 0xd9445a81a311c6 0x135c090800b00a2) (w 0x238c1b288b50632 0xc602889150346 0x162a050c36500a1 0x27840b18b77162e)) (q (w 0x2942b683530a4e 0x1dc14382db0132 0xda418d818d0756 0x28445a83190b4a) (w 0x48411080510062 0x1a040d188e3122a 0x1c436140318016 0x2a445f886351896))) (q (q (w 0x255c00d81d50092 0x2c3218681057e 0x36b400540518062 0xc4028879880e3) (w 0x2eca03bc1f50016 0x5c51640999b36 0xe4c31e40179b06 0x11d433f83d10f6a)) (q (w 0x17240f682af0866 0x74c4b6868f0d1a 0x190c33585af144e 0xc40058681057e) (w 0x1a3c0b9868c8143 0x190c33585af144e 0xc40058681057e 0x17442948016814b))))) (q (q (q (q (w 0x1e6419f85e10462 0xc434082bf0c86 0x5e00582a903ea 0x166a090c1e307f5) (w 0x4b65d48c911aa2 0x41c184835102a1 0x58e0e186bb001a 0x2dc25c895d02ad)) (q (w 0x7b40ff83011446 0x58c0e180510036 0xafc0ea89570092 0x2c32186810062) (w 0x1ffc73d8be682e7 0x9401387eb1b6e 0x1aec18a816302e6 0x30241c241738386))) (q (q (w 0x115c46a418d9c7e 0x16cc4f4818d119e 0x288c25c85cb03aa 0xc434082bf0c86) (w 0x1c603883150016 0x55c0c6c66f0539 0xc0405b8a230eb6 0x1c40f681ff13d2)) (q (w 0x2c0188681057e 0x5cc3e58489062a 0x1aec0e18031003e 0xa741e8407182c6) (w 0x1240f681ff1a7a 0x185444180510036 0x20c42b584b903aa 0x21f443c87f3110a)))) (q (q (q (w 0xafc321816300e2 0x7c006800b0d02 0x9c4b340498062 0xaa401880770046) (w 0x12602480518016 0x72c50680e111f1 0xa3a038c315039a 0x1f2c03bc84907ba)) (q (w 0x1a043df8377016a 0x59c48f40b58016 0x2d44678b451c7e 0x288c3ad8ea50142) (w 0x4ac1bb813f00e2 0x70c18a81cd0f7e 0x1862038c6bb0092 0x3bf40dc868b0bee))) (q (q (w 0x21d43728723126a 0x13940f8859f0426 0x2c340811f010a 0x149c1d28618810b) (w 0x22145878875126a 0x47c51180a1010a 0x1c443e88790fe6 0x1240e1800b0d02)) (q (w 0x163c47c40718d76 0x3c0248071102e 0x2c340811e80e3 0x1c411080490386) (w 0x9c19f40858d76 0xfec11589570143 0x7d415480851446 0xafc321804900e2))))))) (q (q (q (q (q (q (w 0x12600580310d02 0x1a0415f86430705 0x396a038c00b0062 0x17ac38a87710432) (w 0xafc0c640858be2 0x2d600580310d02 0x4b208fc7df0ee5 0x1c400f84b91a32)) (q (w 0x199c05a81d512ae 0xafc34982970d1a 0x190c23686810062 0x9e440b412d8016) (w 0x1240e18315027f 0x55e018800b0c86 0xc540ab812d1035 0x392096c0490386))) (q (q (w 0x39632185b303da 0x2c7c04280370805 0x20c44cc801f0972 0x2d44cc812d01ca) (w 0x11b4038895703aa 0xc434082bf0c86 0x1aec02483ef0016 0x2b3c0dd40e582c6)) (q (w 0xc5413c8817099a 0xc400586430d02 0x39443d81c30092 0xc12072c00f0d76) (w 0x4b646f838b077a 0x3940fa8b890241 0x12600580310092 0xd9445d40e58dea)))) (q (q (q (w 0x22f20abc8430243 0xde407684431646 0x22dc27f804f01c2 0x55c0e5832106ca) (w 0x2c32180490da6 0x486024812101ca 0x23e2075c32101d5 0xd944394157871e)) (q (w 0x486024812102c7 0x486090815710f5 0x190c02482510b55 0x3aa0abc87b0016) (w 0xd4c46740eb86d2 0x21ec02480eb13d6 0x3ae072812102ae 0x10b2090cbeb03cd))) (q (q (w 0xd641628525199e 0xd4c4f6415785aa 0x7b409041678092 0x3c420987c1055e) (w 0x22c5f380f701ea 0x2d43f683d302ce 0x14bc29f8957171e 0x190c1b48353103e)) (q (w 0x2c0188681057e 0xc541cd80490da6 0x2c321804904a2 0x12412880a48243) (w 0x296090800b0c86 0x7c40a9815717ed 0x54e18d84e5036a 0x54c0a48b8f0115))))) (q (q (q (q (w 0xd4c46a82f1016a 0x247442280a506d2 0xe6c36983150242 0x2c321804904a2) (w 0x39407581c910f6 0x12418a84d6814b 0x21ec0e480a501ca 0x196c10c8312814b)) (q (w 0x187c05484710ede 0x32c439486930d56 0x7b40ff825f127e 0x320c05a83c90a5e) (w 0x22cc45d8ab11c52 0x207c03883650ff6 0xc434082bf0c86 0x29402486d30016))) (q (q (w 0x15bc14b83ca8153 0x2c3218a67097e 0x2941f780e50062 0x11b425c8d1681d7) (w 0x486295853903aa 0x3ac24e81b50869 0x1c41a988af0152 0x1241b480a506ca)) (q (w 0x22c05b865680e3 0xe6c03888bd01ee 0xc6c05a852707de 0x2a407588350242) (w 0x1fec4598353115e 0xafc052881f06ca 0xda407286430d02 0x12436980310016)))) (q (q (q (w 0xba4175845a80e3 0x1c2c56c85110d56 0x124369800b0f02 0x1a341f8847a8293) (w 0x132c26487050d1e 0x2c34082bf0c86 0x7b438841538062 0x125c31185cb01ba)) (q (w 0x22c0a481530d52 0xd94072839b01ee 0x48405a86d306d2 0xafc02480a5103e) (w 0x2c32186810062 0x22f426e807081bb 0x3ac41a812101ba 0xda43fd88b3115e))) (q (q (w 0x12841a9881f06ca 0x1a0415f86430152 0x294024800b0062 0x4fa038c04902c6) (w 0x29400580310c86 0x2a603880e5062a 0x37651580e30351 0x149c1b4884d072d)) (q (w 0x2c32180a9103e 0x20c2054c0710092 0x47c297853f0d92 0x7f43f988790792) (w 0x2a41a9881f06d2 0x190c07280a500e2 0x1c6024800b0062 0x22ec65d8801002d)))))) (q (q (q (q (q (w 0x255c1b286d30ff6 0xc415f81f50c86 0x1c4024800b0d02 0x107c2978816814b) (w 0x154132824f0efa 0xaa42f984c11cba 0x255c1a983690a4e 0x7d44918c8918d2)) (q (w 0x94403880b50206 0xc415f8049014a 0x15600586810c86 0x1c44ab87eb002d) (w 0xc415f804904a2 0x15400586810c86 0xfec050822a802f 0x1c44ab82a903ea))) (q (q (w 0x190c0188681057e 0x200400b40a18016 0x94402a80a1108a 0xc434082bf0c86) (w 0x1c40fa80490016 0xfec0288070802f 0xc403880170942 0x29d448a400b8016)) (q (w 0x293c471800b0596 0x4340b58de6802f 0x1b5c00b89271252 0x5e0058a4f11c6) (w 0xc64a28a431239 0x249a009ca4f0025 0xc400b80130146 0x4e52788e3064a)))) (q (q (q (w 0x4c4468a6110f9 0x1be2009ca4f11c6 0x18c4007810d0da2 0x4c48a8431156e) (w 0x67c6884013902e 0x2782009c013122a 0x22340b58d4f064e 0x2c52788e30026)) (q (w 0x205c31f88d28027 0x4e00989150862 0xb2c0af8bd513c1 0xc8c00587b906ee) (w 0x1e4165821e802f 0xc8c0058449013a 0x11240bf8017028a 0x238c191800b0f72))) (q (q (w 0x24542188013149e 0x293c47183230146 0x178a009c87b122a 0x13c263866316d6) (w 0x2c47a88e51e0a 0x5e2fc85af149e 0xea2018c50d119d 0x27e4018804f0ebe)) (q (w 0x10f2018c3210016 0xbb450d8c0f042a 0x38fc466838b18aa 0x5c01886df069a) (w 0x2c52789f90b5e 0x5e16f819b0aa6 0x5c2c4802f0251 0xfa00bc01f149e))))) (q (q (q (q (w 0xd745f681ef02d2 0x288c06782ad1766 0x66c2a9801f0b5e 0x10ac210403185be) (w 0x79c0b4878d0b62 0x2fb410981ef06e2 0x12e40f88a1f06ba 0x254449480cf055a)) (q (w 0xc4471802f1446 0x2c5278017135e 0xb7c0cd8553003e 0x2c2b288e2802f) (w 0x255c3ac4031955e 0x326201fc6110016 0x12e40b483710a3a 0x1c6c11f878d1446))) (q (q (w 0x18c401889af04de 0x17ec53881ef007e 0x5c1e48aaf0b0e 0x27f416f85530336) (w 0x2c52789f90026 0x1b6c36f8086802f 0x5c43d40318016 0xfe005848a802f)) (q (w 0x5e00b89fd001e 0x12659e846109a1 0xdaa00bc017102d 0x23141f2404f8f26) (w 0xc440eb80430626 0x187c3b5872d0f3e 0x6435685ff093e 0x2a9425585fb0856)))) (q (q (q (w 0x1fec45980751692 0x1e9c2df86390c92 0x18441e4886d1086 0xc840ae8a7911f2) (w 0x1b4c4fe800b020e 0x3fc00b85350026 0xd3c0d688368087 0x1a9c13980518016)) (q (w 0x326202ac9fd0016 0xdac33a82150496 0x1e4c4ea85e5026e 0x127c67287570efe) (w 0x17e40cb860709d2 0x16d4369800b0b5e 0xdaa038c53518f6 0x1e4c45e81050426))) (q (q (w 0x17ec05b849f1606 0x7c369800b149a 0x127a03cc53518f6 0x4143038213009e) (w 0x1b4c00587fb117a 0x207c31c85b5003e 0x39d2027c53518f6 0x81411f87290d5a)) (q (w 0x9bc5f38bed15d6 0x13c58180b71b12 0x1c403c83d30b8e 0x18c431c8c7b1c6e) (w 0x207c07384b90b6a 0x2c35385351446 0x10c47c805513fa 0x293c009801701fe))))))))) (q (q (q (q (q (q (q (q (w 0x1c658188b4809f 0x1540278aa5016e 0x14d40098a4f0086 0x1e9a021c0ff002e) (w 0x10c43d404f8792 0x2754382830c8087 0x13a42f68ce5040e 0x207c34486490c0e)) (q (w 0xb7c36985af0d5e 0x3c45598dce80ab 0x7bc30687970ce2 0x1bc451383330b92) (w 0x17e402a852b0a72 0x15616f89c50b5e 0x235a03cc2bb038d 0x2ddc26e84870256))) (q (q (w 0x2c5472685710aae 0x1c4c18d834f06ee 0x288c00583670686 0x8ca04ec5a713fa) (w 0x60c08e82c100c6 0xa2407c86d5039a 0x2c45a8b03062a 0xd2031c9fd013a)) (q (w 0x6940a0829509a6 0x71c0c086910caa 0x2c2d380630112 0x18e4fe82c913fa) (w 0x198c092408989e6 0x28626084be813b 0x8f2051c8b106ce 0x169c05189d701be)))) (q (q (q (w 0x18c00589fd059a 0x282031c08909ea 0x2242d3806306c2 0x21ec4fe808902aa) (w 0x371c0bc8bf480c7 0x1b4c00585af0cd6 0x22a044c60b0c7e 0xa6c225826906e6)) (q (w 0x18fc05b8a23077e 0xe5c36983670c16 0x207c29385530112 0x22e45a80630c7e) (w 0x2c0c18a87191099 0x22e04588e30143 0xd3c4f081751229 0x238c2c6800b116a))) (q (q (w 0x7bc223408b8116 0x154c05b82f70147 0xf5c72e40a5938a 0x108c05240a98686) (w 0xc7405489e11812 0xc6c16f875b025a 0x2960318a231d7a 0x37cc10b821507cd)) (q (w 0x8142d780c71252 0x2d648b860b148e 0x45c08882770929 0x21206fc18f0f62) (w 0x38e4bb819d007a 0x25442b884dd0ab1 0x19047268c9108ca 0x194422583910a42))))) (q (q (q (q (w 0x37c071806b0cde 0x25dc4e281ef016a 0x245c49482df143e 0x2c2a982cb126a) (w 0x1a7c06380630c16 0xd0c49a800e80d7 0x1ae51180a500d6 0x3c18a8acf13bd)) (q (w 0x1d72035c06b116a 0x397403080a9089a 0x296005842f159e 0x1ae045806b11c5) (w 0x2a60ba844f12c9 0xc8c1c589c70609 0x2c05489e112ca 0x1ac409389148153))) (q (q (w 0x1ac47180a9063a 0x7ca035c7dd0116 0x22e035800b0596 0x13d404580dd063d) (w 0x163c007406b80d6 0x248a054c06b0117 0x160c2a287cf0842 0x393407880f50a22)) (q (w 0x207c1868b150f02 0x18fc305895706ce 0x2bdc0b040b585be 0x2d206ec337077e) (w 0x182c005844b056e 0x288c06e86630c7e 0x207c29385530112 0xe6c03584f10942)))) (q (q (q (w 0x2d603180a90c7e 0x2d405480a11169 0x1aec03581dd122a 0x13c4281881e8153) (w 0xd8420640b58c7e 0x1a8c64b88ae81bb 0x2d405440dd81ba 0x9ea031c06b00c6)) (q (w 0x2d635d80a98016 0x22d206fc0a91d96 0x2d406f80dd19a2 0x1ac27880630152) (w 0x1ae112806390f6 0xc6c5b480a5001d 0x22c511806300d6 0x29623f892480d7))) (q (q (w 0xa32054cae300c5 0x1c1c05b86630852 0x1aac28882f7037e 0x248c75b83c30a8a) (w 0x352c2a38bf10a4e 0x1ebc31f83671c92 0x184c36981f90942 0x1b1424140b580c6)) (q (w 0x2d402b831b05e6 0xd9c1a1834f0016 0x2d6031806b0442 0x3c42f581fb1e19) (w 0x9045498977098a 0x22244c2861317ce 0xbc422789171252 0x32dc15240dd80c6)))))) (q (q (q (q (q (w 0x4b418e89e10d62 0x288c05a88b501ba 0xc6c2b040dd80c6 0x37c04580dc81bf) (w 0x3a045c0b5116a 0x38e09680dd889e 0x1a62072cacf1319 0x38c353836d0902)) (q (w 0x2c04580e512c6 0x337c44485dc8117 0x20d4178882681c7 0x255c07180e7906e) (w 0xd540a6814f18d2 0x18fc0318613103e 0x22d2071c08b016a 0x2d407180df81be))) (q (q (w 0x289c1118a4681c7 0x1972075c6130cd6 0xcb435383df06aa 0x1b14110800b1186) (w 0x18c04580e3016a 0x2a4c078822e81eb 0x2c33e8c010082 0x25dc1d988f90c26)) (q (w 0xbfc05b824117ce 0x38c375839b0056 0x288c07a80630116 0xdb424081b68057) (w 0x2c27889fd0d4e 0x2d407180df0056 0x22e07289628057 0xac48a806b1059)))) (q (q (q (w 0xe9a05ac36700d7 0x4f4196812b068e 0x39740c9844500be 0x17e18d83430b46) (w 0x2c02f80b70151 0x278405a82f30442 0xfac0358063069e 0x37475e402b8056)) (q (w 0x2b3c58d405f86ce 0x18e45a800f1d22 0x114401584f509f5 0xac02f80630c7e) (w 0x18e08488b480bf 0x874045406b8056 0x1aa02fc05f0016 0x245202fc05f06ce))) (q (q (w 0x4ac3d9406b9236 0x13d402f85d88117 0x17e35d802b8056 0xd84015c02b11c5) (w 0x1f74015405f80be 0xac73980908057 0x3fc015c05f0686 0x3bc3c0872880bf)) (q (w 0x2460648191065e 0x16bc335896d07d9 0x14c439440a98016 0x18cc377810105c6) (w 0x3a240fc8da70c82 0x2d630580c91c72 0x2d3454d85310b31 0x1bbc35682e305ca))))) (q (q (q (q (w 0x135206ec6410c66 0x2b0407e87290c3e 0x2fac15a865a81bf 0x38e39487150f02) (w 0x196a072c0d31935 0x1e045f5868d012a 0x1c54394873f0cce 0x112204ac1ef0842)) (q (w 0x3be0e5887313de 0xc8416580590f59 0x72c1a689e110f6 0x2c077800b00be) (w 0x16602f802b149e 0x162077c0211169 0x231a02cc8b50a3e 0x112443d40f58ad2))) (q (q (w 0x17c00583170396 0x7a416340f780b2 0x245c5c78bb11bda 0x14c42a086ff1056) (w 0x18c431981d10a4e 0x3fe1e4827901ca 0xc5c29389df001d 0x2a82081c05900be)) (q (w 0x2dc65b81890472 0x11f414d89e1068e 0x72c33283ff0762 0x23e408184ff062e) (w 0x27f407b831701fe 0x2c02c873b057e 0x1cec4fe895b00be 0x16602f800b00b2)))) (q (q (q (w 0x22dc494834d16ad 0x18c437f88c681ef 0x3fc5f3851881ff 0x3dc7148ded0d5a) (w 0x16451180c91816 0xddc615870e81ef 0x90c4bb81af0f9e 0x1a9424987290e36)) (q (w 0x8040f7826f13c2 0xd342a584af0c62 0x20ac48b8275175e 0x14c35386110792) (w 0x3dc4fe80f5014a 0x2c29385310a82 0x288c064805f0d8a 0x25456f40f780b2))) (q (q (w 0xf4c1e488b7101a 0x302c25983410e02 0x288c064860b1c6e 0x292081c0f700b2) (w 0x32407b8103154a 0x278207bc0591446 0x30ac4c18c9108be 0xddc3c0861f0f9a)) (q (w 0x302c2a0853100be 0x9dc1ec41038192 0x4160c787b1022e 0x3a41bb80770205) (w 0x2c4bb80a9020a 0x164362802b149e 0x36841e98be707de 0x17c29386ff0c62))))))) (q (q (q (q (q (q (w 0xfa203bc60b0192 0x2646d0801d03de 0x3dc1f788c701ba 0x3245f38c0b0c16) (w 0x288c03b80591446 0x1e1203bc0f700b2 0x14c240888f0576 0x3dc03b80dd93fa)) (q (w 0x25408040778016 0x2f9c45a8e370c16 0x182c38083411816 0x288c06484b307a6) (w 0x3dc06e807700b2 0x2d445a40778016 0x32403b8c0b17ce 0x197a06ec0591446))) (q (q (w 0x1a3434784750542 0x24663480911a7a 0x2f9c71c80b501fe 0x1dc3098c0b0482) (w 0x14c402c8a230192 0x149c07b83ef0a82 0x2d457180f4816b 0x16451180770192)) (q (w 0x312c3198c68816b 0x2f9c30980e312ee 0x7e456f40e98482 0x1dc05a80dd01ea) (w 0xd402c8a230192 0xc5404b84d2806b 0xac22c40778596 0xd402f8b0300b2)))) (q (q (q (w 0x2c6c03f4097911e 0x70414a818080ff 0x25a05ac9fd0262 0x17c01a852700fe) (w 0xc542cf82f8812f 0x1f2c43d83bf09ca 0x25c55288f91582 0x288c064805f006a)) (q (w 0xd2443e409780b2 0x207c31880771062 0x150c01a805f0016 0x27203bc059012e) (w 0x187c34e83db0f3e 0x1a9c24081c7110a 0x27f463d837f01fa 0x18c431f86390c92))) (q (q (w 0xac00580c9103e 0xfbc04b854300be 0x256c05a409d80ee 0x293c04e883101f6) (w 0x2c01a80590056 0xd603b809700be 0x2ec43ef81e90cf5 0x2f9c71c853111f2)) (q (w 0x32401a86131816 0x11e203bc0591446 0xfe40f480770926 0x2a947148ded080a) (w 0x23e41e480411762 0x302c1208be71c72 0x288c06480350c26 0x25dc329407780b2))))) (q (q (q (q (w 0x25e1208be71112 0x9045f38e390121 0x32401a86131816 0x1dc1f780591446) (w 0x25a048c5410a62 0x14c42a080910c66 0x288c06480351816 0x1c04074409180b2)) (q (w 0x24457380c10682 0xd43098c0b1c72 0x24602c8a230192 0x2444fe86a70d9d) (w 0x1de02f800b00ee 0xca477c8191183d 0xd045528f9f01be 0x2f9c1bf8e3718f6))) (q (q (w 0x192431c86d30192 0x184c04887f5103e 0x25e03b8543006a 0x168441f80c11051) (w 0x1fd404b883b0fd6 0x1a9c40f86310c92 0x1dc2a1809113fa 0x2c02c80350c26)) (q (w 0xd6015881700be 0xd4007861900fd 0x302447e844680b3 0x18fc30589570da6) (w 0x2241e984a313c2 0x1de5c78be70fda 0x20dc16589911c7d 0x1de00580771062)))) (q (q (q (w 0x199c314801d03b1 0x18b42d88bf11962 0x2c3c6878f0ece 0xcc403b407f92ae) (w 0x14bc29f807f06d6 0x1b4c005860b0c7e 0x3c427e407785e6 0xe2450d8983119a)) (q (w 0x1dc07d8091961e 0x14fc03f836b12ae 0x182c31f881f0a5e 0x164369800b006a) (w 0x1afc0158a4f05e6 0x1de01a802b149e 0xff471f85df0cd9 0x18441e488750b72))) (q (q (w 0x1204243887d0116 0x198c2b884db08ca 0xddc2da854d162a 0x1a9c07c83ad10f2) (w 0xc6c02c807713fa 0x16602f80350016 0x260c04885171931 0x287c67680a280ef)) (q (w 0x231c06782df0846 0x25e604875b1056 0x2f42d987fb0ed5 0x36842e480cf019a) (w 0x144439a83cf1246 0x27602c80350016 0x3a9422381df00ed 0xf3c1e986df1c7e)))))) (q (q (q (q (q (w 0x1e04385809d1982 0x1c4c31883771776 0x1b7c60480970a0a 0xd4005875b13c2) (w 0x1bba03bc60b00b2 0x25e07f855305be 0x26416f81190875 0x25c04cc035019e)) (q (w 0xac29388b5135e 0x40204bca230c16 0xddc2a980cf0266 0xe5438988b50106) (w 0x2c16580350636 0x288c03b809718f6 0xc84224407780b2 0xd418d800b00ee))) (q (q (w 0x124c3e2407790f6 0x12bc0f782010922 0x24a430883c9175e 0x20ac318843f038e) (w 0x292041c053122e 0x33c041850b00f2 0xd435381f31446 0x12c456840798016)) (q (w 0x29427284810aaa 0x14c5a78aa512a2 0x7cc5118079019e 0x3d402986a7111e) (w 0x2c02c807713fa 0xdaa029c0350636 0x293c005807f0122 0x255c36980350056)))) (q (q (q (w 0x14bc04c863f0c16 0x182c4ab881f0a7e 0x38203bc0530c7e 0xc841b588b7170a) (w 0x1fec41a807f071a 0xac527800b04da 0x1b4c01a831b00b2 0x255c40f853f0a5e)) (q (w 0x1dc029863f0c16 0x4f4095826680ef 0xd3c167834710ea 0x149c03b887302b2) (w 0xac527863f103e 0xd418d800b00b2 0x3bc4fe407780a6 0xc6c005805900ee))) (q (q (w 0x293c4718053006a 0x1a1402d40538056 0x14c01a831b0056 0x277a02cc03506de) (w 0x3c30c88b5062e 0x1eda02cc059006a 0x38e40678bb317ce 0x16e0fc86130016)) (q (w 0x9ac0a181850e05 0x1ca472e81930a1e 0xbdc1e780b70186 0xb7c6348d8d0336) (w 0x186437f86310aa6 0x2fc418d800b001e 0x1640fc85470c26 0x3a9a03bc03500a6))))) (q (q (q (q (w 0x1c6c3bd85b30412 0x35c1b8878d0f1e 0x2b8c44482df0186 0xcc42a981f90016) (w 0x7e42a38bf100ee 0x184c0158a4f00b2 0x1662d3803500a6 0x199c31486690491)) (q (w 0x2c3bd862d0b62 0x36342548e8880ef 0x1dc0f540798c26 0xd418440778016) (w 0x18fc40f8079116a 0x1dc402805300b2 0x31a4293852f00f2 0x293c31f881f12ae))) (q (q (w 0x191401a831b0056 0x16436980530c26 0x1534331869480f3 0x27f4353870306ee) (w 0xc6c005802b00da 0x1e402c8053006a 0x22bc38688dc80db 0xc5c36a89fc8107)) (q (w 0xf242dc866c8123 0x15c426d8481116e 0x32dc46689830cc6 0x22cc46186a71c7e) (w 0x14c30986450106 0x1b404880590da6 0x2c01a831b00f2 0x14c01081c480a7)))) (q (q (q (w 0x16401a831b0016 0x15c426d402180f2 0x121c2a68b150cc6 0x1a9c1d6808b06ee) (w 0x27f401a831b0016 0x17c010807900b2 0x23341778c988043 0x12ba01ac00b1c7e)) (q (w 0x171c08d81b3015a 0x14e30981fb0b7e 0x860158021102d 0x2784010834d07d5) (w 0x17e010891480b3 0x2c48a817510f5 0xac527802111c6 0x1b40648ae280db))) (q (q (w 0x288c01083eb00b2 0xb2c19183b080b3 0x16418d805f125e 0x293c47183eb019e) (w 0x288c00580210056 0x16635083468043 0x17a036c56d13f9 0x293c4718021057a)) (q (w 0x8601588170056 0x22d40ae840712c1 0x8429a86d30b1a 0x314c04981b08057) (w 0x1e4431687610aea 0x14d42508a4f0f1e 0x32dc0be405f8042 0x293c005805f06d6)))))))) (q (q (q (q (q (w 0x192431c8cbb0942 0x14d403a8c7b103e 0x1cda02fc0210da6 0x3a346c98575113e) (w 0x157418740798042 0x12b435685ff1512 0x562041cc7b17da 0x17c025834f00ae)) (q (w 0x1284527800b14ce 0x843698cbb020e 0x15e03c80828097 0x32ec3fd832b00a6) (w 0x31ec40f86490c72 0x1fd41b386d300ea 0x8429a80c10c26 0x1e9c2e380568107))) (q (q (w 0x3040418317009e 0x31ec03a804b0fea 0x184c40f86390c92 0x14d4369802b1976) (w 0x10a015c1070042 0x1b4c25080211976 0x293c01588e28087 0xa42015c0430942)) (q (w 0x15d4188404b8cfa 0x84028805e809f 0x91c1b540518086 0x179c24f8ba90f26) (w 0xcac029860709d2 0x1284527800b0c3a 0x192431c86d31976 0x14d463d8613103e)))) (q (q (q (w 0x187a029c0430042 0xfcc2e387830bf6 0x9c033806f045a 0x293c02880530046) (w 0x18e43698cbb0942 0x31ec309881f0c92 0x14601085350086 0x31ec02883a31445)) (q (w 0x10c0108535122a 0x128452788e30056 0x8429a806c8057 0x288a015c02b008a) (w 0x1612021c9e102d6 0x288c20b88f91512 0xb840108013196e 0x128452788e30086))) (q (q (w 0x2c48a87d1116a 0x238c02183310eb6 0x12840058915149e 0x24543e883028087) (w 0x10c01084a10026 0x10e015800e8027 0x2c2ea83cf010d 0x2fc401584a1149e)) (q (w 0x4c30585470036 0x30c17b40458042 0x3034394405185ca 0x1141e786df0aa2) (w 0x2fc400d80510baa 0x7e430185530a8e 0x14600980210c16 0xbd406b80c30089))))) (q (q (q (q (w 0x2fc404340458aa6 0xac2508a4f0016 0x182c5f6835d1816 0x10aa029c0210026) (w 0x2540188a710b82 0x302c01584a1149e 0x4c3058bed06ba 0x14c018c2010042)) (q (w 0x1752022c553008a 0xbd45f884a70816 0x6c36f80c301ae 0x14e01080130c16) (w 0x11436f8c550ba6 0x315402980310aa6 0xc62a980450dbe 0x22d418b85f31c79))) (q (q (w 0xba4489404593c2 0x18d43a440538412 0x15e305805303d2 0x17e01880451445) (w 0x1b62508a4f11c6 0x92c1ba87770f11 0x199c2ba81711932 0x23344c18a1b0412)) (q (w 0x293c005801f1c7e 0x302436f802b0942 0xc403680210026 0x22f41bc88b680db) (w 0x4c010801f10e6 0x1d6431b83fc8107 0x84305800b0792 0x69c43d40878026)))) (q (q (q (w 0x20c5c180868117 0x8400f808b0ff6 0x199c2ba8a230026 0x23344c1838b1776) (w 0x1b7c6048c0f18aa 0x1b4010803100be 0xc62508a4f11c6 0x34f43a083910e11)) (q (w 0x318c63d80c10aa6 0x2b9c03a835d0676 0xc4010853701aa 0x261a02fc0130c16) (w 0x7c02b817b1112 0x6c0728c630182 0x182c018853718f6 0x1ffa02bc0210026))) (q (w 0xa46db81b5070e 0x9c4158b210ff6 0x17c0158057004a 0x19ac5ae834480af) (w 0x21c43680d30b5e 0x304005846d155a 0x14dc63d801b00be 0x1b601080130062)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(5,45),(6,1015873),(7,2064508),(8,1207009233309114377),(9,983125),(11,954831298240454696),(13,4169401059855697461254),(15,8120967255),(16,96),(20,6912548871),(21,1024085),(22,72543408174461873608638536),(23,139104395731046),(24,62128111452184),(26,302091223419751139919375179802),(28,257511477402922271703438589958),(29,66629662899498004497699952982851895300),(31,16980516916),(33,2064469),(34,869278844614770716),(35,9740205152083120300036),(36,74357092340076004972740705),(37,1248983299549783154718106920533746064056958980),(38,532505),(39,14462796846275316375558),(40,508953490694152220),(41,10256777037092801937426),(42,170161290305790399160895352570993512226822),(43,62128111558680),(44,544751954966968745270758965276),(45,2515318398034423119884100332388377),(46,20771641883029240716545304577920147476),(47,62128111656984),(48,7859236301294742634524),(49,117110941622324),(50,1572984),(52,999917329072070758),(53,117110941622392),(54,34155327626940055413784582),(56,106114214690868),(57,91301469967770376571254323891862405272625983734726660),(58,67076719607839),(59,11145210123771116030906264904328826636831014797340),(60,18611342133921309716278419117884809237),(61,299612622520081379364685684742),(62,1260133677300232935029182652886520373667069956),(63,6429825935883304526435393863057448),(64,139104395632684),(65,6641516964012502712360),(66,16948995699194092516736370865665523716),(68,37783396483986386458050566),(70,93546427826572506203282342564600376572585952835518470),(74,18777455033912895575640421528839962628),(77,102266661404710),(79,309519165554759835010109480966),(80,959372835650084989),(81,16948995731384462989836905920837238788),(83,4501492001575671709738),(84,279807093713012210395181727750),(85,869297543224590364),(87,14757800630218742456341),(88,21762989222977091391266820),(96,50583239368723),(101,309521583996789450219003781126),(108,1825629815405912092242252031639556),(109,16949624520742381450038416051177414662),(113,18777455033912895575586376684044075012),(115,959350287406366744),(116,1360510172553128791363095203211052351418941444),(117,544997684567400489),(121,1134990672538083352),(133,2292152471272368943376446905327622),(135,468396903785242629),(145,990909028157825052),(154,544992183317766168),(156,698225386124103522003101884435),(157,262470492258868792373192892439),(163,508960089106194463),(168,815186720818790424),(173,1085497264380551230),(178,1349347547130015785323133463859855702976831494),(182,2454451369437538198887748704870406),(183,8043748807168727236705),(184,3320801258230648078359),(187,4464575983883162820633),(189,6510313503),(190,277330609097717651237008531497),(195,1765479779714334726),(197,14362288225),(202,1967552202690279148712435183230982),(203,57181517660167),(207,16712130662),(218,16577650790),(222,4464440851153048338457),(231,2190757759553480921300753067655208),(233,544994935519895557),(251,120960709206169),(259,14647120164676905934871),(263,299615645461932304434431467526),(275,307042983687591156904182169644),(276,54710460599151134968643609),(279,1248983299549783154718106699118772883965394948),(285,136902151184424),(294,61027257827375),(318,178112384454077923319351884372817764423383353630375961),(322,76170185853988739943178263),(325,3959808041),(333,211),(337,65289853518014216452341897),(338,16509616187),(345,255037713424245772007684309001),(348,20771662167918654156915215947245461544),(351,16107118697),(357,106114751733804),(358,132503030800428),(360,106115019997224),(361,93546427882324369199608900418439672254206856600469510),(364,869296443176157224),(387,468430990793400343),(389,166077901781029824092379837921320824414214),(409,20771378191897352837665161349798346756),(412,1572917),(427,468430990457823273),(445,83069561895147989900044739910960394587641956530257926),(446,61030076661810),(459,14765695124),(462,12130503657084019167540846190651318278),(463,34156139369260884686962705),(471,2454451365810317986653747867230214),(473,67),(479,199),(480,968391031362732129),(482,68726054076475),(490,11953868503918762827780),(496,179226167279687),(498,179227241136199),(501,983092),(502,18777576772944821306855459870476582918),(507,1472735358306844738),(512,153825576535818069107011299280256766255110),(516,3837359656632313913361),(520,65289853454955023696666717),(528,14647012061240331747334),(529,7584145467),(530,1108016363505238055),(531,65289853261284844677865541),(536,2039920),(540,1204381813140811623219388932351409050240466948),(544,76472638723862828415361065),(547,2068969205491009173372146391498756),(549,508966138500522031),(550,13423386765),(555,968391031363280998),(565,2292187140848167779548963253985286),(589,262470492332660276116620591122),(591,15053106181176799477826),(594,97926090784102505085403161),(604,6509813785),(620,277332120402588647808542720046),(624,136903963369685),(628,20272998828068184296899071606908272646),(631,4169401060404647665689),(633,1573016),(636,990909029500002452),(643,689132111143583796),(655,46732801286173),(656,544997684701429808),(662,53332421115933),(678,8389509182),(681,434183),(685,1139548158974074924),(687,3837386678229742723089),(689,120960574849172),(693,18777455066105684195568632766692392966),(694,8389533788),(700,1112506214002770006),(704,139104395952172),(710,1482872),(713,92919000629276),(714,7121258410166613934104),(721,120960776315028),(726,2072768),(731,1182071540035844929757387300300013553194156036),(734,53332488216599),(738,2190757758344333740759436924944393),(755,31435650392684366317953041),(756,65288783381669163500552242),(757,1783450743219552262),(758,1783483732595408962),(760,1765436344710070278),(762,1805968741356404742),(766,7382818857),(769,468421094047817733),(771,2535578531065372026182308962254854),(778,968391031363141734),(779,4464621025926817808392),(781,53332421509152),(783,1769972933713297474),(784,7382769755),(790,1806001730732261442),(791,1751958535203815490),(809,262470491963644309505084358662),(813,215508507033606),(827,139105065672733),(828,18777536198219979028368010200595283974),(836,8389484636),(843,53332152926233),(862,19948788832312304915841028),(867,563017031214702669),(875,983152),(876,66469431866112291410772423994799177746),(883,158471136067117589551607054342),(884,8052339464828810258825950129078276),(906,14499438098204019703812),(907,68727060832347),(909,14647012050793696116740),(910,14794586003383372529668),(914,2150158272584394874691417750634521),(916,262470491963644302907209203716),(917,3252489),(923,277330608654923735874344075280),(926,15052948535398095282194),(927,1783487582161289282),(930,20771378191897352837665167397380734980),(933,3252503),(934,170159794904020160678759371092746716782598),(937,14610226646838981910546),(941,1523779),(947,3252517),(948,3285285),(950,3350821),(960,7584178238),(965,3219773),(969,3350845),(970,959372835650084892),(971,207996898847158477818741964804),(973,3252549),(974,3285317),(976,3252551),(978,64382716296300646302425111),(980,299615645240517332355193831449),(981,307041169708493863709141647388),(982,7121298989300558536748),(989,139104395681836),(990,153824911779766542935092221664294007259140),(992,32644834457728069625069572),(996,436900845800628241),(997,1753174),(1009,626473226818993890659621290028),(1011,4161183782),(1012,4161183766),(1015,307042983687591156904517713964),(1019,29139809804293),(1020,4169432557562143907857),(1027,990909029164671124),(1031,14462684237588974477318),(1035,1736788),(1037,959372835650084888),(1039,8389492828),(1062,117110136283164),(1085,1376296),(1092,7583686697),(1097,3800358068347996520473),(1102,990910679572979860),(1114,1474612),(1120,436896996167753753),(1125,436889297707253777),(1126,901179),(1137,1572928),(1148,1638472),(1154,20272877111327036847822922295124475908),(1162,2031736),(1165,136903493427353),(1169,57180846399524),(1204,508960089374457885),(1205,153825244086829875345467957825136062767110),(1206,508963939410526255),(1217,770107),(1227,563003286043754525),(1237,53332488675360),(1239,116558433640501),(1244,68726725288027),(1250,29140413784069),(1255,88859811156718598131875874),(1264,1523770),(1268,12550865077),(1269,106115422920873),(1272,4169450606599229218833),(1278,1966192),(1293,483350),(1294,66527366250532),(1295,3557064724),(1297,1245208),(1299,66527702081572),(1317,6510305342),(1319,1736769),(1331,106113677860892),(1348,409607),(1350,4169401049959085973529),(1361,3578997135614385790996),(1372,508960090381426720),(1375,106115020243113),(1393,3557105684),(1395,67626139820052),(1398,1697253593662491852804),(1400,14161453204),(1408,12550840468),(1409,106115020169364),(1418,8389378110),(1423,3763523139640452431888),(1432,2292135137391735948499672895717382),(1451,16980344890),(1460,9999654953),(1477,540388671385284996306840201641253796888580),(1492,262472608284849956899566780422),(1498,6912786473),(1523,1677885447),(1525,62129588469808),(1537,277332120402588647808542720049),(1540,7583785007),(1541,5704802324),(1543,6510043167),(1560,436899746557763616),(1569,11695532999000167858180),(1573,2474733778134237263694490285244422),(1575,2147688455),(1582,468400752277372933),(1585,508960090381066257),(1588,59380607557667),(1597,6174711875),(1612,67074169061402),(1619,9076798001593969721415),(1624,59380809400388),(1627,6912696361),(1628,6510272571),(1647,184665178854596613),(1650,3911146645022183063623),(1688,508960090515644448),(1692,563003286043729945),(1693,508966138433773641),(1694,279807999890746491212096733190),(1712,12147122197),(1713,81915763957768),(1717,9187446939739324203160),(1729,508966138500227081),(1730,46857153055948558150017808277369405452),(1734,486445938924494889),(1737,53331682893845),(1741,59380607639588),(1745,8052280036755010774952832925745156),(1746,29139474259987),(1747,29139809804307),(1751,138551350435869),(1755,3959734294),(1763,68727060881470),(1768,8117526774615245389972),(1776,12349513786),(1780,1067415241476603984),(1798,56631157571625),(1799,12550840341),(1809,8188051503),(1816,508966687786893403),(1820,468421093242380293),(1821,486445937917722644),(1823,483366),(1824,3837359656632314044433),(1837,2550341651),(1838,990879888884989980),(1842,468403501056442376),(1849,117108257234972),(1856,139104060407995),(1874,507911),(1876,139103053717532),(1885,12483272757),(1886,12482682909),(1907,995357646566006816),(1916,302091223419751159163781742658),(1999,3652860692343604428804)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2294978 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x7c0368de10105 0x15c16c80130042 0x190430f406d80be 0x1b9c2f88beb0cf2) (w 0x6c0368c09181e 0x31ec2508a4f0016 0x182c018853718c6 0xc602b80130042)) (q (w 0x9c3fd8db702a1 0x12845278031004a 0x293c471805700be 0x142018ca230942) (w 0x1cfc4f840518a3e 0x82401086bd0e36 0x2f4175807c80af 0x2224085820900ae))) (q (q (w 0x38e4459801b0972 0x4c010860b0062 0x4e402b405f80a2 0x222401d810b0eaa) (w 0x6c0188e390972 0xee01080130c16 0x38fc50d80f100ad 0x303c00d80311c72)) (q (w 0x15e00980210c16 0x3244b48ae701d1 0xec29b80c10342 0xc471c801b00ae) (w 0x6e00980210c16 0x6c3ad8e0f1815 0x3584544401b80be 0xc400d8be70ff6)))) (q (q (q (w 0xebc009401b80a2 0xee00d80310042 0x27ac43d4051916a 0x6c02889e100af) (w 0x198c335827c80a3 0x7c4668e3f117a 0x4c0108c0f0062 0x1b600d887a80bf)) (q (w 0xefc331866b0849 0xbe44668e3f0d6a 0x14402f806d062a 0x15c459403b8076) (w 0x41c250875b135e 0x1fea028c01b0062 0x36dc3d487ff00ae 0x14401d8025004e))) (q (q (w 0x6c01880130042 0x6e2508a4f11c6 0x1e343a580530e35 0x2c30180c306e2) (w 0x6c00b8613149e 0x8400f84a10056 0x20d2018c8b50026 0x5c0188ae3008a)) (q (w 0x84250802b0036 0x2c04089fc8063 0x189c64c403b8036 0x32dc5258171006a) (w 0xa2c466838b1436 0x5c00f80310dbe 0x84250802b0036 0x27f2018c03b0026))))) (q (q (q (q (w 0x10c018805b007e 0xac00d8017149e 0x4e00980210942 0x20ac4128029005d) (w 0xac00d80170026 0x26a009c0210942 0xec01782110f76 0x27f4010802b002e)) (q (w 0x10c00584a10036 0x6c00b80130a3e 0x4e01084a10056 0x243c63d85270b01) (w 0x6c0058013122e 0x128452788e30056 0x4c03588168027 0xae00988168037))) (q (q (w 0x82018c01b1445 0xf0447c4035803e 0x12201dc0210f96 0x1f2c271849d036a) (w 0x1f2a021c021077e 0x39cc02185a309c6 0xe2c59840438056 0x26e44f88077181e)) (q (w 0x18fc44486c718d2 0x11601086d30c26 0x1e3c3c5804f0c59 0x207c344836b0c92) (w 0x13e36980210016 0x1a24027864902f9 0x1160228021103e 0x288c01880350085)))) (q (q (q (w 0x51c169868c8063 0x11b438b844b0d8e 0xd636980210c7e 0x185c1f283c707ed) (w 0x10e010846d0806 0x1467398ea909f1 0x3974028844d0ac5 0xac7548a671ce6)) (q (w 0x4d465b850680a3 0xac0188e730736 0x2cc24d40538036 0x1eb41bb830d1496) (w 0x207c344864910f6 0x7c53380130a4e 0x13e202dc00b0042 0x123402d8dd11ce6))) (q (q (w 0x1842d782df0d5e 0x1b4c0058a671ce6 0x1274151812e80b7 0x21cc16c88bd09c6) (w 0x17a202fce7314ce 0xc843d684e306ee 0x16c16f888f12a2 0x14c2ca801f00be)) (q (w 0x845338e730036 0xc4015800b0026 0x6e51180511446 0x842b68539013d) (w 0x8c0138e648063 0x10c400d860f0062 0x8e00783eb122a 0x1b4c1cb85270de5)))))) (q (q (q (q (q (w 0x8ec36640278c7e 0xe9a018c19f096a 0x1a5c1bb80590476 0x1f2a028c00b0042) (w 0x9c018805109c2 0x3aec00580ab0036 0x8c2c688b5122a 0xae2013c6d70056)) (q (w 0x1b5c33580210da6 0x163445a839b004e 0x1722011c00f0046 0x9e0098f9f0f2e) (w 0x1fa408981ab0161 0x9c018c0f10222 0x1c7436c40278042 0x14e437887c080a3))) (q (q (w 0x1fdc01c85e70a56 0x184c0fc8da70aa6 0x2bb201cc01b0042 0x14003806700de) (w 0xe5c29380450002 0x6c01c80210972 0x213445a40018736 0x601c8001000b)) (q (w 0x7a429585390e51 0x396c0de8671009e 0x17f40bb8029021e 0x7c0008cb70422) (w 0x6c01086130736 0x7bc01340018072 0xd406582f5000f 0x182c31f87170d8e)))) (q (q (q (w 0x271425c801f0da6 0x1fa2013c02105be 0x3c430f8111101e 0x192403986070176) (w 0x1b4c005881f0d12 0x8416f89c5069e 0xccc00387448053 0xa429585390de2)) (q (w 0xb7c01089c50972 0x36c1c887e8800f 0xa6010800901e2 0x207c344864900e5) (w 0x841a786d30016 0x7bc2108050806b 0x14e437887451f3e 0x1c01480350a56))) (q (q (w 0x271425c801f0026 0x1e013802105be 0x207c01a85c31b49 0xf52014c2df138a) (w 0x2e2c2e786d90f3a 0x4c50f80bb1f3e 0x8416f89c5003e 0x1abc01880d88073)) (q (w 0xe40f782f50b76 0x12e400f86d30026 0x184401082df138a 0xa429585390de2) (w 0x1e0108027000e 0x126446582170ca5 0xd432480f11cb6 0x271425c881f0d12))))) (q (q (q (q (w 0x16bc357801300aa 0x9e16f86d30042 0x164432986710e0d 0x396c08888cb042e) (w 0xccc0f780d901e2 0x14ac29c86f1144e 0x22402a86af004e 0x271400385af0bf2)) (q (w 0x4c00f84b905be 0x1e2a980210da6 0x1c92013c01b0736 0x3a940e78591011a) (w 0x30244c18dc70f02 0x1b1c03f836b0716 0x182c31f856d0e2e 0x7c36980130016))) (q (q (w 0x1d32014c0210972 0x233471f89830506 0x1a2402780318042 0x172c00e83d4806b) (w 0x1e6c31685b11962 0x76009878d0f1e 0x3c464c82070ea5 0x286c018862706fa)) (q (w 0x1b4c00982e7119a 0x1532018c0210972 0x10242fa865b0ce6 0x743d0862d07ca) (w 0xdac3c6878f0f16 0x8425c801f0016 0x6600c8116803b 0x1bc400e4039802a)))) (q (q (q (w 0xd429580310a72 0x1aba00ec0290042 0x80c00481db0e7a 0x4c00583d50b9e) (w 0x6ac2c881868013 0xe42e740458042 0x16c40048045094a 0x1e4c3cd87670c5a)) (q (w 0xdac3c6878f0f16 0x7c36980130016 0xd429580310a72 0x7430880290042) (w 0x81c05781108013 0xe6038887a8063 0x213408887a5116d 0x3be42c88039016e))) (q (q (w 0x7430880090c72 0x1b4c01a852b0a72 0x401380290042 0x452004c39b0036) (w 0x12941838a1d002a 0x8400f801307c2 0x6450e40158bf2 0x1c6c00a83cd006e)) (q (w 0xc435782e905d6 0x187c3cd87a1008a 0x1b4c009862d0bda 0x14e429585af003e) (w 0x1da43c740158042 0x23340ef820306d6 0x29c51381d30bc6 0x1b4c00586390ce2))))))) (q (q (q (q (q (q (w 0x4ea00cc5f90b5e 0xe2c50d83c51496 0x5440f804f0c92 0x4c00485af0032) (w 0x6c00080270736 0x1e543fd40098042 0x9c00480158fe6 0x8c015800f0002)) (q (w 0x15dc03488848003 0x13a443e80210ae2 0x1a445b40098042 0x3aa42c04019917a) (w 0x2c00b801d93fa 0x22ba00bc6eb0042 0x8e1c58875157e 0x1abc2d985bf1b45))) (q (q (w 0x154c16f85eb138a 0x186c0d581990046 0x18845258e230d06 0x1ae436885750a26) (w 0x18cc74086fd0f56 0x1bac0098631087e 0x3aa400d8021002e 0x15c45a40238002)) (q (w 0x21d43ca88ae804f 0xe740214027804e 0x15c42ba80190cf2 0x199c335801f1306) (w 0x2c6078c0907da 0xb42014c60b0042 0x540138029109a 0x400d80170736)))) (q (q (q (w 0x2ec2d98c428053 0x38ec2e589c506e2 0x273a018c00b1b36 0x1c542cd876f0e0a) (w 0x2141f680bb08e6 0x2c25c844b0f7a 0x8040f780210c16 0xc425c80a9006b)) (q (w 0x182c2a986eb0736 0x6c0108001002e 0x16cc6988796806f 0x172c2e880bb120a) (w 0x27140098e3b1246 0x199c01a80210c16 0x302460783ed0cd6 0x100401b86df05c2))) (q (q (w 0x2c01180290aa6 0x400b860b0736 0x194a011c01b0042 0x18cc718803992d6) (w 0xa46048c0f0c82 0x400b8015004e 0x56011801b0042 0x1d41b88c090071)) (q (w 0x1bf431686d10f1e 0x18c432086331c62 0x3aa4375800b0736 0x6c01085530002) (w 0x112c0548084804f 0x7bc10081ab0332 0x1bac1cd8031006e 0x6c010860b0aa6))))) (q (q (q (q (w 0x5c0118015004e 0x16cc22340298002 0xb844e285530b96 0x27141f6866b0146) (w 0xa41708c09181e 0x8c00a8553004e 0x5c305800b0736 0xac00d80210002)) (q (w 0x233c0b788d6802b 0x23740b6820f003e 0x11aa011c0210ffe 0x260c46685750f56) (w 0x190401086eb0026 0x9450d40278c66 0x8c4fe8027004b 0x18c474086fd0dc6))) (q (q (w 0x3aa42c0801b002a 0x22d2011c0010016 0x233a013c0051602 0x235c58f84df151a) (w 0x222425c884d113a 0x3ac01388af003e 0x3aa42c089fd13e2 0x54309800b0002)) (q (w 0x9e01180210036 0x9c2a981f90061 0x184c00086eb0736 0x6e011801b002a) (w 0x76000800b0039 0x27c42f8878b06e9 0x2c1cd801d1812 0x184c01180010dd6)))) (q (q (q (w 0x8400d8025181e 0x1f8c37e401b802a 0x201c35986b70ab6 0x2da46c683c3097a) (w 0x3aa4011801b0882 0x5430980010016 0x3aa45ab40158056 0x762bc82a48037)) (q (w 0xac00d80211972 0x5c2118001002a 0x5e000802b0036 0x8465c8cb70039) (w 0x5400b802b0036 0x360c02140018002 0x22cc0028b00802b 0xee4357875b05be))) (q (q (w 0x1600988ff0776 0x13cc000c3b30001 0x1340034017820e 0x6e00688f4800f) (w 0xce400ec59310f5 0x8e00080171446 0x9fc1758c5d0dd1 0x13642f6824d041a)) (q (w 0x3a942a68a4b1806 0x18fc01086130702 0x238c00d86490c72 0xdea012c0010046) (w 0x104414f82b10786 0x164427180190742 0x2c5445e85710af6 0x1fec1c0801f0a9a)))))) (q (q (q (q (q (w 0x149c0268a230246 0x9440f835b1372 0x205c011861311c6 0x400d80210026) (w 0x9600088e28047 0x94166838102b5 0x27f4318800b10f6 0x96000801b0c7e)) (q (w 0x38345d4855f19c9 0xd5c0108381176a 0x944718197004f 0x400d86390c92) (w 0x9601185f90b5e 0x5e00b801d1445 0x23ac2e484e3084d 0xd6c40f8a23003e))) (q (q (w 0x4c40b8017000e 0x16bc000801b0042 0x1e01280230bf2 0x65c2fe8671004d) (w 0x1c471881f0a72 0x8c2d785f9004a 0x16b401080010036 0x1b4c00240078002)) (q (w 0x19400388e1001a 0x28400c40018002 0x34e44d580090ae2 0x207c21b8639189e) (w 0x15b436981a10b3a 0x1600080210a7a 0x1e418881b1069 0x18e4627830b1a71)))) (q (q (q (w 0x142ce881f08ce 0x14f436980070342 0x1e2002c0010042 0x2e439481e902ca) (w 0x1674627852d00ea 0x2c0d0805d19be 0x14f42b686d30026 0x1e01080010c26)) (q (w 0x288a004c3c10041 0x207c31c8649000e 0x4010853d000a 0x45c0628202800b) (w 0x179404785cd03ae 0x2c6728737094a 0x40d085af0026 0x1db42f6879b0042))) (q (q (w 0x265c296830b093e 0x15b436981a10b3a 0x840cb80010a7a 0x20d200bc5f90b5e) (w 0x6600b88310142 0x192400c800701cd 0x141aa881f0c72 0x1600080210a7a)) (q (w 0x220c0478d631605 0x14b4003830b0e6e 0x167431c86491a72 0x211445d81a1103e) (w 0x4c2b68005102a 0x4010853d0da6 0x2418588e4800b 0x18e400380171a72))))) (q (q (q (q (w 0x167440f88eb086e 0x200c51181a1003e 0x1b4c29e8005102e 0x3c01080010026) (w 0x1b4401e8c4a800b 0x18c431986fd0086 0x842778527003e 0x199c00a40078002)) (q (w 0x1e003868d1a7a 0x7c01f856b13f9 0x1f2a004c5f90042 0x221200ac8f908ae) (w 0x5600a887d0c2a 0x25a400a846d000d 0x14b401782bf13fa 0x8400f80010342))) (q (q (w 0xe2c01e82b2800f 0x2dc16e89e1022e 0xc5458182f913d2 0x21ec01080010342) (w 0x22d425c80070012 0x8400081a1189e 0x1fe2003ca23000a 0x2632985b70412)) (q (w 0x2431989f10871 0x12e4016888912d2 0x337c3098013003e 0x40d0852d189e) (w 0x15c465340098042 0x8bc0da87c91c82 0x337c309800b129a 0x3b455180b9189e)))) (q (q (q (w 0x40d08041022a 0x5601084b9003e 0x25a40b68c6901c5 0x313c66f8613002a) (w 0x2a8c05c81a10a5a 0x2dc57880010042 0x401780091546 0x7c03d40098042)) (q (w 0xbc411440158042 0x5446e8893037a 0x83c0408cb70422 0x68462788b50012) (w 0x1c00580050002 0x1672003ca230042 0x2c11387ef087e 0x8400081a10a5a))) (q (q (w 0x1c2d680048013 0x1722002c013102e 0x1e004853b1862 0x81401e865b0fcd) (w 0x20ac14282371252 0x1b6c00340098066 0x16bc2fc86af0db2 0x45c571888f0012)) (q (w 0x14b446080d90e36 0x7bc38e87150026 0x27141b3882b05ee 0x68408880f105be) (w 0x1e00080c70042 0x1c30589690129 0x14b44e282cb01e2 0xb7c44782f70222)))))))) (q (q (q (q (w 0xd9c063882b15c6 0x84000800b0342 0x3612003c00101e6 0x16f402380110006) (w 0x1d543978c630b3a 0x18b4317872b0a4e 0x18c4319873f0dfa 0x44b4852d0016)) (q (w 0xd471d40038042 0x4441a685530006 0x27f415f80c7022e 0x6840058ebd0f76) (w 0x3a02004c0210002 0x15ec2938d3d1bd2 0x11b46988ab9007a 0x40d089690a5a))) (q (q (w 0x16bc2e240118042 0x440018009073e 0x154c00989fd12d2 0x31c08b8111069a) (w 0x3af43dd82bf0342 0xe00580010042 0x4063867715c6 0x1e5118005000e)) (q (w 0x2b8c46486e50005 0x288c0638daf069a 0x205c0028001000e 0x238c03180038026) (w 0x41b3800e800b 0xefc02481f6800f 0x8424e84e3036a 0x2600180210316)))) (q (q (q (w 0x3a02007c34d0001 0x148431881951dce 0x25b42b5846d1a76 0x27843dd89fd0cd6) (w 0x16bc2fc8553001e 0x4005801f0012 0x1e00280070042 0x364c0bd846f0095)) (q (w 0x84309800b1572 0xec000814f0296 0x4d450f80d1017e 0x7e40018107003e) (w 0x1400380210aa6 0xe00988170002 0x1600083610019 0xe00283b30005))) (q (q (w 0xc48a40058b1a 0x844608000800f 0xa6c6b587ca8003 0x246c51183bf0002) (w 0x22d4003800300ca 0x98817000a 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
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
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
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
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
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
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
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
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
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
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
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
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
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
  intro h27 h28 h30 h44 h50 h58 h63 h64 h66 h73 h81 h82 h113 h116 h122 h128 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u91 := (R u27 Z1341 27)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u63 (R u57 (R u27 Z3012 27) 57) 63)
  have u127 := (R u63 Z3211 63)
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
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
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
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2294978 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3908,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u50 Z884 50),(R (R Z1842 u44 44) u164 164),Z2653⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3989,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u7 Z1146 7),Z2054,Z2859⟩,⟨⟨Z526,Z4086,Z526,Z526⟩,(R (R (R Z1340 u82 82) u94 94) u122 122),Z2268,(R u63 Z3225 63)⟩,⟨(R u71 Z740 71),(R u63 (R u27 Z1560 27) 63),(R u63 Z2401 63),Z3545⟩⟩,⟨⟨⟨Z88,Z3929,Z88,Z88⟩,Z970,(R u101 Z1889 101),(R u37 Z2703 37)⟩,⟨⟨(R u71 Z367 71),Z4008,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1189,Z2117,(R (R Z2911 u116 116) u128 128)⟩,⟨⟨Z590,Z4107,Z590,Z590⟩,Z1437,(R u101 Z2311 101),Z3325⟩,⟨Z771,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2474,Z3645⟩⟩,⟨⟨⟨Z161,Z3949,Z161,Z161⟩,Z1025,(R Z1931 u166 166),(R u50 Z2765 50)⟩,⟨⟨Z447,Z4029,Z447,Z447⟩,Z1210,Z2170,(R u121 Z3028 121)⟩,⟨⟨(R (R Z647 u69 69) u73 73),Z4135,(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,(R Z1498 u94 94),Z2347,Z3412⟩,⟨Z797,(R u101 (R u65 Z1703 65) 101),(R u50 Z2551 50),Z3742⟩⟩,⟨⟨⟨Z293,Z3969,Z293,Z293⟩,(R u30 Z1091 30),(R u101 (R u71 Z1999 71) 101),(R Z2802 u114 114)⟩,⟨⟨Z479,Z4065,Z479,Z479⟩,(R u57 Z1242 57),Z2252,(R u121 Z3136 121)⟩,⟨⟨(R Z701 u94 94),Z4162,(R Z701 u94 94),(R Z701 u94 94)⟩,(R u30 Z1516 30),Z2373,Z3473⟩,⟨(R u1 Z827 1),Z1787,(R (R Z2615 u59 59) u179 179),Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3913,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u27 Z919 27),Z1862,Z2657⟩,⟨⟨(R u7 Z338 7),Z3994,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u71 Z1165 71),Z2059,Z2869⟩,⟨⟨Z547,Z4090,Z547,Z547⟩,(R u27 Z1358 27),Z2273,(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191)⟩,⟨(R u71 Z748 71),(R u27 Z1565 27),(R Z2432 u127 127),Z3598⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3934,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z982,(R u101 Z1895 101),(R Z2722 u181 181)⟩,⟨⟨(R u1 Z389 1),Z4013,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1195,Z2135,(R u57 Z2926 57)⟩,⟨⟨Z595,Z4112,Z595,Z595⟩,(R Z1441 u91 91),Z2330,Z3352⟩,⟨Z775,(R (R Z1654 u94 94) u128 128),(R Z2485 u128 128),Z3663⟩⟩,⟨⟨⟨Z184,Z3955,Z184,Z184⟩,(R Z1044 u5 5),(R u101 Z1936 101),(R u50 Z2770 50)⟩,⟨⟨Z453,Z4050,Z453,Z453⟩,Z1217,(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R (R Z3100 u116 116) u122 122) u128 128)⟩,⟨⟨(R u30 Z655 30),Z4140,(R u30 Z655 30),(R u30 Z655 30)⟩,(R u30 Z1504 30),Z2354,Z3424⟩,⟨Z801,(R u50 Z1726 50),(R (R (R u50 Z2562 50) u58 58) u178 178),Z3749⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3975,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1112,Z2025,Z2810⟩,⟨⟨(R (R Z490 u66 66) u73 73),Z4070,(R (R Z490 u66 66) u73 73),(R (R Z490 u66 66) u73 73)⟩,(R u57 (R u27 Z1250 27) 57),Z2256,(R u121 Z3150 121)⟩,⟨(R u7 Z707 7),(R u30 Z1520 30),Z2377,Z3493⟩,⟨(R u50 Z868 50),Z1813,Z2639,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3919,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u27 Z926 27),(R Z1868 u116 116),(R u50 Z2661 50)⟩,⟨⟨(R u7 Z342 7),Z3999,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u71 Z1172 71),(R u57 Z2070 57),(R (R Z2884 u64 64) u184 184)⟩,⟨⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z4096,(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R u37 Z2278 37),Z3317⟩,⟨Z759,(R u63 (R u27 Z1571 27) 63),Z2439,Z3603⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3940,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R Z996 u28 28) u148 148),(R u101 (R Z1904 u69 69) 101),Z2753⟩,⟨⟨(R u1 Z398 1),Z4019,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1199,(R (R Z2142 u58 58) u170 170),(R u121 Z2935 121)⟩,⟨⟨Z599,Z4117,Z599,Z599⟩,Z1447,Z2336,Z3373⟩,⟨Z779,(R (R Z1658 u94 94) u128 128),(R u57 (R u50 Z2493 50) 57),Z3670⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3960,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1051,(R u101 Z1940 101),Z2777⟩,⟨⟨Z457,Z4054,Z457,Z457⟩,Z1223,Z2217,Z3105⟩,⟨⟨(R u30 Z672 30),Z4145,(R u30 Z672 30),(R u30 Z672 30)⟩,(R u30 Z1508 30),Z2361,Z3443⟩,⟨Z807,Z1730,(R (R (R u50 Z2567 50) u58 58) u178 178),Z3754⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3980,(R u7 Z314 7),(R u7 Z314 7)⟩,(R Z1125 u82 82),Z2030,(R u63 Z2817 63)⟩,⟨⟨(R u27 Z496 27),Z4075,(R u27 Z496 27),(R u27 Z496 27)⟩,(R u121 Z1268 121),Z2260,(R u30 Z3178 30)⟩,⟨(R u7 Z716 7),(R u30 Z1524 30),Z2382,Z3501⟩,⟨Z875,Z1819,(R (R Z2644 u113 113) u116 116),Z3898⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3923,(R u1 Z43 1),(R u1 Z43 1)⟩,Z940,(R u37 Z1876 37),Z2665⟩,⟨⟨(R u71 Z363 71),Z4004,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1183,(R u57 Z2083 57),(R (R Z2907 u116 116) u128 128)⟩,⟨⟨Z576,Z4100,Z576,Z576⟩,Z1433,(R Z2299 u173 173),Z3321⟩,⟨Z765,(R (R Z1605 u91 91) u127 127),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3633⟩⟩,⟨⟨⟨Z157,Z3945,Z157,Z157⟩,(R (R Z1020 u82 82) u116 116),(R u37 Z1909 37),(R u50 Z2758 50)⟩,⟨⟨Z441,Z4023,Z441,Z441⟩,Z1203,(R Z2166 u122 122),(R u121 Z2941 121)⟩,⟨⟨(R Z623 u5 5),Z4124,(R Z623 u5 5),(R Z623 u5 5)⟩,(R Z1494 u94 94),Z2343,Z3385⟩,⟨Z788,(R u37 (R u1 Z1677 1) 37),(R u57 Z2506 57),Z3696⟩⟩,⟨⟨⟨Z264,Z3965,Z264,Z264⟩,Z1076,(R u37 (R u7 Z1973 7) 37),Z2793⟩,⟨⟨Z461,Z4058,Z461,Z461⟩,Z1228,Z2221,(R u57 Z3112 57)⟩,⟨⟨Z683,Z4151,Z683,Z683⟩,(R u30 Z1512 30),Z2368,Z3469⟩,⟨(R u1 Z817 1),(R (R Z1761 u66 66) u114 114),Z2606,Z3816⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3985,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u7 Z1135 7),Z2035,Z2833⟩,⟨⟨(R u27 Z505 27),Z4080,(R u27 Z505 27),(R u27 Z505 27)⟩,(R (R (R Z1336 u82 82) u94 94) u122 122),Z2264,(R (R (R Z3206 u94 94) u122 122) u128 128)⟩,⟨(R u7 Z725 7),(R u27 Z1554 27),Z2389,Z3519⟩,⟨(R u50 Z879 50),Z1825,(R u50 Z2649 50),Z3902⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3909,(R u1 Z5 1),(R u1 Z5 1)⟩,Z885,(R (R Z1843 u44 44) u164 164),Z2654⟩,⟨⟨Z334,Z3990,Z334,Z334⟩,(R u7 Z1148 7),Z2055,Z2862⟩,⟨⟨(R (R Z540 u73 73) u91 91),Z4087,(R (R Z540 u73 73) u91 91),(R (R Z540 u73 73) u91 91)⟩,(R u27 Z1352 27),Z2269,(R u63 Z3226 63)⟩,⟨(R u71 Z742 71),(R u63 Z1562 63),Z2404,Z3546⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3930,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z971,(R u101 Z1890 101),(R u37 Z2712 37)⟩,⟨⟨(R u71 Z369 71),Z4009,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1191,Z2122,(R u57 Z2923 57)⟩,⟨⟨Z591,Z4109,Z591,Z591⟩,Z1438,(R u101 Z2317 101),Z3327⟩,⟨Z772,Z1637,(R Z2482 u128 128),Z3647⟩⟩,⟨⟨⟨Z162,Z3950,Z162,Z162⟩,Z1028,(R u101 Z1932 101),(R u50 Z2766 50)⟩,⟨⟨Z450,Z4030,Z450,Z450⟩,Z1212,Z2185,(R u121 Z3039 121)⟩,⟨⟨(R (R Z651 u69 69) u73 73),Z4136,(R (R Z651 u69 69) u73 73),(R (R Z651 u69 69) u73 73)⟩,(R u30 Z1501 30),Z2348,Z3413⟩,⟨Z798,Z1712,(R u50 Z2554 50),Z3743⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3971,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,(R u30 Z1094 30),(R u101 (R u71 Z2000 71) 101),Z2806⟩,⟨⟨Z482,Z4066,Z482,Z482⟩,(R u57 Z1244 57),Z2253,(R u121 Z3137 121)⟩,⟨⟨(R Z702 u94 94),Z4163,(R Z702 u94 94),(R Z702 u94 94)⟩,(R u30 Z1517 30),Z2374,Z3475⟩,⟨(R Z833 u145 145),Z1788,(R (R Z2616 u59 59) u179 179),Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3914,(R u1 Z16 1),(R u1 Z16 1)⟩,Z921,(R Z1865 u116 116),(R u50 Z2658 50)⟩,⟨⟨(R u7 Z339 7),Z3995,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u71 Z1167 71),Z2061,Z2875⟩,⟨⟨Z548,Z4093,Z548,Z548⟩,(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z2274,(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191)⟩,⟨(R u71 Z749 71),(R u63 (R u27 Z1566 27) 63),(R Z2434 u127 127),Z3599⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3935,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R (R Z992 u28 28) u148 148),(R u101 Z1898 101),(R u101 Z2729 101)⟩,⟨⟨(R u1 Z392 1),Z4014,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1196,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u57 Z2927 57)⟩,⟨⟨Z596,Z4114,Z596,Z596⟩,(R Z1442 u91 91),Z2332,Z3353⟩,⟨Z776,(R (R Z1655 u94 94) u128 128),(R Z2486 u128 128),Z3665⟩⟩,⟨⟨⟨Z185,Z3956,Z185,Z185⟩,(R Z1046 u5 5),(R u101 Z1937 101),(R u50 Z2771 50)⟩,⟨⟨Z454,Z4051,Z454,Z454⟩,Z1219,(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R Z3101 u122 122) u128 128)⟩,⟨⟨(R u30 Z664 30),Z4142,(R u30 Z664 30),(R u30 Z664 30)⟩,(R u30 Z1505 30),Z2356,Z3425⟩,⟨Z803,Z1727,(R (R (R u50 Z2563 50) u58 58) u178 178),Z3750⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3976,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1118,Z2026,(R u63 Z2811 63)⟩,⟨⟨(R (R Z491 u66 66) u73 73),Z4071,(R (R Z491 u66 66) u73 73),(R (R Z491 u66 66) u73 73)⟩,(R u57 (R u27 Z1251 27) 57),Z2257,Z3158⟩,⟨(R u7 Z710 7),(R u30 Z1521 30),Z2378,Z3495⟩,⟨Z869,Z1814,(R (R Z2641 u113 113) u116 116),Z3895⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3920,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u27 Z928 27),(R Z1869 u116 116),(R u50 Z2662 50)⟩,⟨⟨(R u7 Z343 7),Z4001,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u71 Z1174 71),(R u57 Z2074 57),(R (R Z2885 u64 64) u184 184)⟩,⟨⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z4097,(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R Z570 u28 28) u44 44) u140 140)⟩,(R (R (R u27 Z1367 27) u59 59) u155 155),(R u37 Z2281 37),Z3318⟩,⟨Z761,(R u63 (R u27 Z1572 27) 63),Z2444,Z3604⟩⟩,⟨⟨⟨Z141,Z3941,Z141,Z141⟩,(R Z1017 u82 82),(R u37 Z1906 37),(R u50 Z2754 50)⟩,⟨⟨(R u1 Z402 1),Z4020,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1200,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z2937 121)⟩,⟨⟨Z609,Z4118,Z609,Z609⟩,(R u30 Z1457 30),Z2340,Z3380⟩,⟨Z780,Z1659,(R u57 (R u50 Z2497 50) 57),Z3689⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3961,(R Z189 u66 66),(R Z189 u66 66)⟩,Z1058,(R u101 Z1941 101),Z2781⟩,⟨⟨Z458,Z4055,Z458,Z458⟩,Z1224,Z2218,(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨(R Z674 u142 142),Z4148,(R Z674 u142 142),(R Z674 u142 142)⟩,(R u30 Z1509 30),Z2362,Z3445⟩,⟨Z808,(R u50 Z1732 50),Z2594,Z3756⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3981,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1126 u94 94),Z2031,(R u63 Z2821 63)⟩,⟨⟨Z497,Z4076,Z497,Z497⟩,Z1288,Z2261,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u7 Z720 7),(R u30 Z1525 30),Z2383,Z3505⟩,⟨Z876,Z1821,(R Z2645 u116 116),Z3899⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3924,(R u1 Z44 1),(R u1 Z44 1)⟩,Z950,(R u37 Z1883 37),Z2666⟩,⟨⟨(R u71 Z364 71),Z4005,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1184,Z2086,(R Z2908 u116 116)⟩,⟨⟨Z582,Z4103,Z582,Z582⟩,Z1434,(R u101 Z2304 101),Z3322⟩,⟨Z768,Z1606,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3635⟩⟩,⟨⟨⟨Z158,Z3946,Z158,Z158⟩,(R Z1021 u116 116),(R u37 Z1910 37),(R u50 Z2760 50)⟩,⟨⟨Z443,Z4025,Z443,Z443⟩,Z1205,(R Z2167 u122 122),(R u121 Z2944 121)⟩,⟨⟨(R Z625 u5 5),Z4128,(R Z625 u5 5),(R Z625 u5 5)⟩,(R Z1495 u94 94),Z2344,Z3386⟩,⟨Z790,(R u37 (R u1 Z1678 1) 37),(R u50 Z2545 50),Z3701⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3966,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u30 Z1078 30),(R u37 (R u7 Z1974 7) 37),Z2794⟩,⟨⟨Z462,Z4060,Z462,Z462⟩,Z1231,Z2222,(R u63 (R u57 Z3116 57) 63)⟩,⟨⟨Z685,Z4158,Z685,Z685⟩,(R u30 Z1513 30),Z2370,Z3470⟩,⟨(R u1 Z819 1),(R (R Z1763 u66 66) u114 114),Z2607,Z3820⟩⟩,⟨⟨⟨(R u71 Z327 71),Z3986,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u7 Z1137 7),Z2048,Z2839⟩,⟨⟨(R u27 Z509 27),Z4083,(R u27 Z509 27),(R u27 Z509 27)⟩,(R (R Z1337 u94 94) u122 122),Z2265,(R (R (R Z3207 u94 94) u122 122) u128 128)⟩,⟨(R Z728 u143 143),(R u63 Z1557 63),(R u63 Z2392 63),Z3522⟩,⟨(R u50 Z880 50),Z1831,(R u50 Z2650 50),Z3903⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3910,(R u1 Z9 1),(R u1 Z9 1)⟩,Z917,(R (R Z1844 u44 44) u164 164),Z2655⟩,⟨⟨(R u7 Z335 7),Z3991,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u7 Z1149 7),Z2056,Z2863⟩,⟨⟨(R (R Z545 u73 73) u91 91),Z4088,(R (R Z545 u73 73) u91 91),(R (R Z545 u73 73) u91 91)⟩,(R u27 Z1353 27),Z2270,(R u63 Z3231 63)⟩,⟨(R u71 Z745 71),(R u63 Z1563 63),Z2409,Z3550⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3931,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z973,(R u101 Z1891 101),(R u37 Z2714 37)⟩,⟨⟨(R u71 Z370 71),Z4010,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1193,Z2124,(R u57 Z2924 57)⟩,⟨⟨Z593,Z4110,Z593,Z593⟩,Z1439,Z2325,Z3328⟩,⟨Z773,Z1638,Z2483,Z3651⟩⟩,⟨⟨⟨Z163,Z3951,Z163,Z163⟩,Z1032,(R u101 Z1933 101),Z2767⟩,⟨⟨Z451,Z4031,Z451,Z451⟩,Z1213,Z2188,Z3052⟩,⟨⟨Z652,Z4137,Z652,Z652⟩,(R u30 Z1502 30),Z2351,Z3415⟩,⟨Z799,Z1723,(R u50 Z2557 50),Z3745⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3972,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R Z1099 u150 150),Z2011,Z2807⟩,⟨⟨Z485,Z4067,Z485,Z485⟩,(R u57 Z1245 57),Z2254,(R u121 Z3138 121)⟩,⟨⟨(R Z703 u94 94),Z4165,(R Z703 u94 94),(R Z703 u94 94)⟩,(R u30 Z1518 30),Z2375,Z3488⟩,⟨Z865,Z1791,(R (R Z2618 u59 59) u179 179),Z3854⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3915,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u27 Z922 27),Z1866,(R u50 Z2659 50)⟩,⟨⟨(R u7 Z340 7),Z3996,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u71 Z1169 71),Z2064,(R (R Z2880 u64 64) u184 184)⟩,⟨⟨Z551,Z4094,Z551,Z551⟩,(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z2275,(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩,⟨(R u71 Z751 71),(R u63 Z1568 63),Z2435,Z3601⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3936,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R Z994 u28 28) u148 148),(R u101 Z1899 101),(R u101 Z2736 101)⟩,⟨⟨(R u1 Z395 1),Z4015,(R u1 Z395 1),(R u1 Z395 1)⟩,Z1197,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u57 Z2928 57)⟩,⟨⟨Z597,Z4115,Z597,Z597⟩,(R Z1444 u91 91),Z2333,Z3359⟩,⟨Z777,(R (R Z1656 u94 94) u128 128),(R Z2487 u128 128),Z3666⟩⟩,⟨⟨⟨Z186,Z3957,Z186,Z186⟩,(R Z1047 u5 5),(R u101 Z1938 101),(R u50 Z2772 50)⟩,⟨⟨Z455,Z4052,Z455,Z455⟩,Z1221,(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R Z3102 u116 116) u122 122)⟩,⟨⟨(R u30 Z668 30),Z4143,(R u30 Z668 30),(R u30 Z668 30)⟩,(R u30 Z1506 30),Z2358,Z3427⟩,⟨Z804,(R u50 Z1728 50),(R (R (R u50 Z2565 50) u58 58) u178 178),Z3752⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3977,(R u7 Z306 7),(R u7 Z306 7)⟩,(R (R Z1123 u82 82) u94 94),Z2028,Z2813⟩,⟨⟨Z493,Z4072,Z493,Z493⟩,(R u57 Z1253 57),Z2258,(R u30 Z3167 30)⟩,⟨(R u7 Z713 7),(R u30 Z1522 30),Z2380,Z3496⟩,⟨(R u50 Z871 50),Z1817,(R (R Z2642 u113 113) u116 116),Z3896⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3921,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u27 Z932 27),(R Z1870 u116 116),(R u50 Z2663 50)⟩,⟨⟨(R u7 Z344 7),Z4002,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u71 Z1175 71),(R u57 Z2076 57),Z2889⟩,⟨⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z4098,(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,Z1431,(R u37 Z2287 37),Z3319⟩,⟨Z762,Z1581,Z2450,Z3613⟩⟩,⟨⟨⟨Z155,Z3942,Z155,Z155⟩,(R (R Z1018 u82 82) u116 116),(R u37 Z1907 37),Z2755⟩,⟨⟨(R Z410 u137 137),Z4021,(R Z410 u137 137),(R Z410 u137 137)⟩,Z1201,Z2156,(R u121 Z2938 121)⟩,⟨⟨(R Z620 u5 5),Z4122,(R Z620 u5 5),(R Z620 u5 5)⟩,(R Z1473 u157 157),Z2341,Z3382⟩,⟨Z782,(R u37 (R u1 Z1666 1) 37),(R u57 Z2499 57),Z3690⟩⟩,⟨⟨⟨Z247,Z3962,Z247,Z247⟩,(R (R Z1072 u69 69) u81 81),(R u37 (R u7 Z1962 7) 37),Z2783⟩,⟨⟨Z459,Z4056,Z459,Z459⟩,Z1225,Z2219,(R u57 Z3110 57)⟩,⟨⟨Z680,Z4149,Z680,Z680⟩,(R u30 Z1510 30),Z2365,Z3446⟩,⟨Z810,Z1734,Z2600,Z3757⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3983,(R u71 Z319 71),(R u71 Z319 71)⟩,(R (R Z1128 u82 82) u94 94),Z2033,(R u63 Z2824 63)⟩,⟨⟨(R u27 Z499 27),Z4077,(R u27 Z499 27),(R u27 Z499 27)⟩,(R u30 Z1305 30),Z2262,Z3192⟩,⟨(R u7 Z722 7),(R u30 Z1526 30),(R u63 Z2385 63),Z3506⟩,⟨(R u50 Z877 50),Z1822,(R Z2646 u113 113),Z3900⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3925,(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R Z964 u81 81) u91 91),(R u37 Z1885 37),Z2667⟩,⟨⟨(R u71 Z365 71),Z4006,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1186,(R u121 Z2093 121),(R Z2909 u128 128)⟩,⟨⟨Z583,Z4105,Z583,Z583⟩,Z1435,(R u101 Z2307 101),Z3323⟩,⟨Z769,(R u30 Z1609 30),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3637⟩⟩,⟨⟨⟨Z159,Z3947,Z159,Z159⟩,(R (R Z1022 u82 82) u116 116),(R u37 Z1911 37),Z2762⟩,⟨⟨Z444,Z4026,Z444,Z444⟩,Z1206,(R Z2168 u122 122),(R (R u121 (R Z2945 u113 113) 121) u122 122)⟩,⟨⟨Z628,Z4132,Z628,Z628⟩,(R Z1496 u94 94),Z2345,Z3388⟩,⟨Z794,(R u101 (R u65 Z1692 65) 101),(R u50 Z2547 50),Z3703⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3967,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u30 Z1085 30),(R u101 (R u71 Z1988 71) 101),Z2795⟩,⟨⟨Z465,Z4061,Z465,Z465⟩,Z1235,Z2250,(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z696,Z4159,Z696,Z696⟩,(R u30 Z1514 30),Z2371,Z3471⟩,⟨(R u1 Z821 1),Z1765,Z2610,Z3821⟩⟩,⟨⟨⟨(R u71 Z328 71),Z3987,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u7 Z1139 7),Z2049,(R Z2856 u127 127)⟩,⟨⟨(R u27 Z512 27),Z4084,(R u27 Z512 27),(R u27 Z512 27)⟩,(R (R Z1338 u82 82) u122 122),Z2266,(R (R Z3209 u94 94) u122 122)⟩,⟨(R u71 Z736 71),(R u27 Z1558 27),(R u63 Z2394 63),Z3524⟩,⟨(R u50 Z882 50),(R (R Z1839 u44 44) u164 164),(R u50 Z2651 50),Z3904⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3912,(R u1 Z10 1),(R u1 Z10 1)⟩,Z918,Z1851,Z2656⟩,⟨⟨(R u7 Z336 7),Z3992,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u71 Z1163 71),Z2057,Z2865⟩,⟨⟨Z546,Z4089,Z546,Z546⟩,(R u27 Z1355 27),Z2271,(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191)⟩,⟨(R u71 Z746 71),(R u27 Z1564 27),Z2415,Z3551⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3932,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z976,(R u101 Z1892 101),(R u37 Z2716 37)⟩,⟨⟨Z386,Z4012,Z386,Z386⟩,Z1194,Z2126,(R u57 Z2925 57)⟩,⟨⟨Z594,Z4111,Z594,Z594⟩,Z1440,Z2329,Z3351⟩,⟨Z774,(R Z1653 u94 94),(R Z2484 u128 128),Z3661⟩⟩,⟨⟨⟨Z164,Z3952,Z164,Z164⟩,Z1034,(R u101 Z1934 101),Z2769⟩,⟨⟨Z452,Z4032,Z452,Z452⟩,Z1215,(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R Z3099 u116 116) u122 122) u128 128)⟩,⟨⟨Z653,Z4138,Z653,Z653⟩,(R u30 Z1503 30),Z2353,Z3417⟩,⟨Z800,(R u50 Z1724 50),(R u50 Z2560 50),Z3746⟩⟩,⟨⟨⟨(R u7 Z303 7),Z3973,(R u7 Z303 7),(R u7 Z303 7)⟩,Z1105,Z2022,(R u63 Z2808 63)⟩,⟨⟨(R (R Z488 u66 66) u73 73),Z4068,(R (R Z488 u66 66) u73 73),(R (R Z488 u66 66) u73 73)⟩,(R u57 (R u27 Z1248 27) 57),Z2255,(R u121 Z3149 121)⟩,⟨(R Z704 u94 94),(R u30 Z1519 30),Z2376,Z3491⟩,⟨Z866,Z1799,(R (R Z2619 u59 59) u179 179),Z3866⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81),Z3916,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81)⟩,Z924,(R Z1867 u116 116),(R u50 Z2660 50)⟩,⟨⟨(R u7 Z341 7),Z3997,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u71 Z1171 71),(R u57 Z2067 57),(R (R Z2881 u64 64) u184 184)⟩,⟨⟨Z557,Z4095,Z557,Z557⟩,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2276,(R (R u63 (R Z3237 u59 59) 63) u191 191)⟩,⟨Z758,(R u63 Z1569 63),Z2437,Z3602⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3939,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R Z995 u28 28) u148 148),(R u101 Z1901 101),(R u101 Z2742 101)⟩,⟨⟨(R u1 Z396 1),Z4018,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1198,(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨Z598,Z4116,Z598,Z598⟩,(R Z1445 u91 91),Z2335,Z3372⟩,⟨Z778,(R Z1657 u128 128),(R u57 (R u50 Z2490 50) 57),Z3668⟩⟩,⟨⟨⟨Z187,Z3958,Z187,Z187⟩,(R Z1049 u5 5),(R u101 Z1939 101),Z2773⟩,⟨⟨Z456,Z4053,Z456,Z456⟩,Z1222,Z2202,(R (R (R Z3104 u116 116) u122 122) u128 128)⟩,⟨⟨(R u30 Z671 30),Z4144,(R u30 Z671 30),(R u30 Z671 30)⟩,(R u30 Z1507 30),Z2359,Z3430⟩,⟨Z806,(R u50 Z1729 50),(R (R (R u50 Z2566 50) u58 58) u178 178),Z3753⟩⟩,⟨⟨⟨(R u7 Z312 7),Z3978,(R u7 Z312 7),(R u7 Z312 7)⟩,(R (R Z1124 u82 82) u94 94),Z2029,(R u63 Z2815 63)⟩,⟨⟨Z494,Z4074,Z494,Z494⟩,(R u57 Z1254 57),Z2259,(R u30 Z3168 30)⟩,⟨(R u7 Z714 7),(R u30 Z1523 30),Z2381,Z3500⟩,⟨(R u50 Z873 50),Z1818,(R (R Z2643 u113 113) u116 116),Z3897⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3922,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u27 Z935 27),(R u37 Z1874 37),Z2664⟩,⟨⟨(R u71 Z362 71),Z4003,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1182,(R u57 Z2080 57),(R (R Z2906 u116 116) u128 128)⟩,⟨⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z4099,(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,Z1432,(R u37 Z2291 37),Z3320⟩,⟨Z764,Z1582,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3632⟩⟩,⟨⟨⟨Z156,Z3944,Z156,Z156⟩,(R (R Z1019 u82 82) u116 116),(R u37 Z1908 37),Z2757⟩,⟨⟨Z440,Z4022,Z440,Z440⟩,Z1202,(R Z2164 u122 122),(R u121 Z2940 121)⟩,⟨⟨(R Z621 u5 5),Z4123,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1487,Z2342,Z3384⟩,⟨Z787,(R u37 (R u1 Z1672 1) 37),(R u57 Z2503 57),Z3691⟩⟩,⟨⟨⟨Z259,Z3964,Z259,Z259⟩,(R (R Z1075 u69 69) u81 81),(R u37 (R u7 Z1971 7) 37),Z2788⟩,⟨⟨Z460,Z4057,Z460,Z460⟩,Z1226,Z2220,(R u57 Z3111 57)⟩,⟨⟨Z682,Z4150,Z682,Z682⟩,(R u30 Z1511 30),Z2367,Z3449⟩,⟨(R u1 Z814 1),Z1749,Z2601,Z3810⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3984,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1129,Z2034,Z2829⟩,⟨⟨(R u27 Z503 27),Z4079,(R u27 Z503 27),(R u27 Z503 27)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2263,(R (R Z3205 u122 122) u128 128)⟩,⟨(R u7 Z723 7),Z1553,(R u63 Z2388 63),Z3517⟩,⟨Z878,Z1824,(R u50 Z2648 50),Z3901⟩⟩⟩,⟨⟨⟨⟨(R Z61 u130 130),Z3926,(R Z61 u130 130),(R Z61 u130 130)⟩,(R (R Z969 u81 81) u91 91),(R u37 (R Z1888 u5 5) 37),Z2700⟩,⟨⟨(R u71 Z366 71),Z4007,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1187,(R u121 Z2096 121),(R (R Z2910 u116 116) u128 128)⟩,⟨⟨Z588,Z4106,Z588,Z588⟩,Z1436,(R u101 Z2310 101),Z3324⟩,⟨Z770,(R u30 Z1620 30),Z2472,Z3644⟩⟩,⟨⟨⟨Z160,Z3948,Z160,Z160⟩,Z1023,(R u37 Z1913 37),(R u50 Z2764 50)⟩,⟨⟨Z446,Z4027,Z446,Z446⟩,Z1207,(R Z2169 u122 122),(R u121 Z3027 121)⟩,⟨⟨Z635,Z4133,Z635,Z635⟩,(R Z1497 u94 94),Z2346,Z3390⟩,⟨Z796,(R u101 (R u65 Z1698 65) 101),(R u50 Z2548 50),Z3706⟩⟩,⟨⟨⟨Z287,Z3968,Z287,Z287⟩,(R u30 Z1087 30),(R u101 (R u71 Z1997 71) 101),Z2799⟩,⟨⟨Z478,Z4063,Z478,Z478⟩,(R u57 (R u27 Z1239 27) 57),Z2251,(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨(R Z699 u94 94),Z4160,(R Z699 u94 94),(R Z699 u94 94)⟩,(R u30 Z1515 30),Z2372,Z3472⟩,⟨(R u1 Z823 1),Z1773,Z2613,Z3823⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3988,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u7 Z1145 7),Z2051,(R Z2858 u127 127)⟩,⟨⟨Z515,Z4085,Z515,Z515⟩,(R (R (R Z1339 u82 82) u94 94) u122 122),Z2267,(R (R (R Z3210 u94 94) u122 122) u128 128)⟩,⟨(R u71 Z739 71),(R u27 Z1559 27),(R u63 Z2398 63),Z3525⟩,⟨(R u50 Z883 50),(R (R Z1840 u44 44) u164 164),Z2652,Z3907⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
