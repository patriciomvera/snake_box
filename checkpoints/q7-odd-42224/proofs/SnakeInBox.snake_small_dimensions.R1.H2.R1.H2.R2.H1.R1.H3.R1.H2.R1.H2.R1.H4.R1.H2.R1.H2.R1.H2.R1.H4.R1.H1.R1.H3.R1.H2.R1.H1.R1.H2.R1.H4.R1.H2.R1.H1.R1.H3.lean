import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1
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
private def s2305422 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 3691405331) (lf 794717) (lf 98966515908636)) (node (lf 46732801155093) (lf 12685058221) (lf 139104127590605) (lf 12482895930)) (node (lf 8117414157133615890572) (lf 4899512329) (lf 3514795) (lf 8117414157133615890572)) (node (lf 100616656707747) (lf 5839151127) (lf 3457383) (lf 100616656707747))) (node (node (lf 22541666164741) (lf 1499191) (lf 1925283) (lf 11274838056)) (node (lf 118208171548823) (lf 11732696719070832476190) (lf 9372022478413690945710) (lf 13893173320)) (node (lf 18143888220177) (lf 12175328519692063703106) (lf 3522845) (lf 18143888220177)) (node (lf 828755251310133384) (lf 794649) (lf 3473789) (lf 828755251310133384))) (node (node (lf 112711552966797) (lf 12416622761) (lf 1071984270166769830) (lf 13892943916)) (node (lf 88520954912905) (lf 12819341497) (lf 8389501021) (lf 15436734566)) (node (lf 11208532131) (lf 14832738445) (lf 3424567) (lf 11208532131)) (node (lf 129205167055019) (lf 123709890977949) (lf 1105999) (lf 129205167055019))) (node (node (lf 927837191354318982) (lf 33539064438813) (lf 59930565189677) (lf 125356405981236)) (node (lf 119859250970779) (lf 55531042021381) (lf 140203706269886) (lf 125359358771296)) (node (lf 55528894275589) (lf 15101206673) (lf 3244363) (lf 55528894275589)) (node (lf 7449485359) (lf 9298167940976811344028) (lf 94568200896536) (lf 7449485359)))) (node (node (node (lf 4630585349) (lf 1387141674136125460) (lf 123710025113761) (lf 10469629980)) (node (lf 117108525703317) (lf 16980091053) (lf 1957999) (lf 123157785346106)) (node (lf 10805829783) (lf 128107132035271) (lf 3211535) (lf 10805829783)) (node (lf 6715398561535624495238) (lf 14899929238) (lf 3342703) (lf 6715398561535624495238))) (node (node (lf 110511187435657) (lf 1396149973036613654) (lf 195720318328868) (lf 116559507521576)) (node (lf 963857191877664902) (lf 17114325179) (lf 130857723298000) (lf 125357748158536)) (node (lf 123705863954585) (lf 1794255) (lf 3522857) (lf 123705863954585)) (node (lf 1044936279962452104) (lf 6107586587) (lf 3441023) (lf 1044936279962452104))) (node (node (lf 647185) (lf 833265998702641304) (lf 15638241481) (lf 125355869110316)) (node (lf 828746454143238280) (lf 104466222612640) (lf 16980476124) (lf 17047347326)) (node (lf 1368227) (lf 909391) (lf 3391803) (lf 1368227)) (node (lf 1417261) (lf 123709890928845) (lf 14362001415) (lf 1417261))) (node (node (lf 10805715085) (lf 68723570810925) (lf 68726792233005) (lf 102266795671606)) (node (lf 85837127663781805736230924) (lf 125908377247941) (lf 1040481) (lf 126459138850916)) (node (lf 99517413499043) (lf 1744981) (lf 3342675) (lf 99517413499043)) (node (lf 12819226791) (lf 1826911) (lf 109961363914776) (lf 12819226791)))) (node (node (node (lf 188423) (lf 103916265447573) (lf 1013431976714698912) (lf 123155772080156)) (node (lf 116558702772373) (lf 139100905906333) (lf 17114718443) (lf 139650460008506)) (node (lf 12819095707) (lf 1044949476249747652) (lf 3326223) (lf 12819095707)) (node (lf 1333091880732508196) (lf 712789) (lf 3424627) (lf 1333091880732508196))) (node (node (lf 900803498022609030) (lf 104465954168982) (lf 128108474179749) (lf 126455112319016)) (node (lf 2214797335) (lf 17114325167) (lf 15839592656) (lf 14227767375)) (node (lf 10805813393) (lf 7315497029) (lf 3375413) (lf 10805813393)) (node (lf 58827831877675) (lf 122060556427418) (lf 11275395112) (lf 58827831877675))) (node (node (lf 1187975) (lf 104466222637210) (lf 1925227) (lf 100067638165556)) (node (lf 32437673631771) (lf 12752191648) (lf 139104060407996) (lf 126458065109076)) (node (lf 55528088969251) (lf 1958095) (lf 3350935) (lf 55528088969251)) (node (lf 130304812884109) (lf 123709890863261) (lf 15301927012) (lf 130304812884109))) (node (node (lf 14027071633) (lf 12685107373) (lf 139104127639781) (lf 116560447045686)) (node (lf 88521223348365) (lf 98530627489893313900199942) (lf 3252619) (lf 139653412798566)) (node (lf 1026915284316102818) (lf 14765695172) (lf 3375461) (lf 1026915284316102818)) (node (lf 26941055115281) (lf 123710025162911) (lf 117657945423896) (lf 26941055115281)))) (node (node (node (lf 1237127) (lf 103366442524836) (lf 1925349) (lf 94569274638376)) (node (lf 30238650343447) (lf 34638576148511) (lf 17114718383) (lf 15033172035)) (node (lf 14966841503) (lf 1044949476249731208) (lf 3408153) (lf 14966841503)) (node (lf 128104447402149) (lf 794709) (lf 3375485) (lf 128104447402149))) (node (node (lf 24740957888517) (lf 101717107974297) (lf 196819964190790) (lf 100067101294636)) (node (lf 84122774184073) (lf 140200551866543) (lf 8523833435) (lf 15033172047)) (node (lf 123705863905425) (lf 14832738501) (lf 3506485) (lf 123705863905425)) (node (lf 102815948431523) (lf 68725718556701) (lf 12214919222) (lf 102815948431523))) (node (node (lf 1302663) (lf 1548349) (lf 15906726059) (lf 13893009460)) (node (lf 102815008792731) (lf 680003) (lf 140203773386943) (lf 125358687682646)) (node (lf 29139809902597) (lf 14027432081) (lf 3227975) (lf 29139809902597)) (node (lf 1062952877763674252) (lf 139103053717661) (lf 17046683655) (lf 1062952877763674252))) (node (node (lf 5570224147) (lf 139100906021045) (lf 15906676909) (lf 126456051843126)) (node (lf 6936696433977169445004) (lf 1646665) (lf 3416479) (lf 6936696433977169445004)) (node (lf 30239724216359) (lf 120960574849172) (lf 3539301) (lf 30239724216359)) (node (lf 3557187619) (lf 140202699579551) (lf 138548666662936) (lf 3557187619))))) (node (node (node (node (lf 1335431) (lf 3959840803) (lf 794657) (lf 100066027552796)) (node (lf 29139004465157) (lf 12685058205) (lf 139104127590573) (lf 13893058618)) (node (lf 2080595991) (lf 114912455614661) (lf 3547567) (lf 2080595991)) (node (lf 100617059377319) (lf 5839052823) (lf 3539303) (lf 100617059377319))) (node (node (lf 22541666230281) (lf 1396149973036711974) (lf 128658297356450) (lf 109962437656616)) (node (lf 118209782161559) (lf 12819325111) (lf 16040960233) (lf 116561655005256)) (node (lf 10805829789) (lf 1695949) (lf 3375401) (lf 10805829789)) (node (lf 1044936279962468516) (lf 598041) (lf 3539325) (lf 1044936279962468516))) (node (node (lf 112160656195725) (lf 12416622745) (lf 15638257893) (lf 116559775957036)) (node (lf 6789122479188201341064) (lf 12819341473) (lf 8389500989) (lf 16912449615)) (node (lf 11476967587) (lf 15906480269) (lf 3473719) (lf 11476967587)) (node (lf 129205167022243) (lf 139103053766869) (lf 1695879) (lf 129205167022243))) (node (node (lf 1187857) (lf 68723570860077) (lf 68726792478765) (lf 126455917625396)) (node (lf 1286173) (lf 97926090784102505085681668) (lf 140203706269886) (lf 126458870415456)) (node (lf 95119098552483) (lf 8265082710607389065360) (lf 3293515) (lf 95119098552483)) (node (lf 11745452199) (lf 9298167940976811278492) (lf 98966247473176) (lf 11745452199)))) (node (node (node (lf 2483200005) (lf 1387137825643986964) (lf 123709890896033) (lf 13892812828)) (node (lf 117110136316053) (lf 16980091037) (lf 13503516619794991923246) (lf 125356808634426)) (node (lf 12819112095) (lf 128106595147913) (lf 3244303) (lf 12819112095)) (node (lf 8486285992611741450374) (lf 14430027926) (lf 3482023) (lf 8486285992611741450374))) (node (node (lf 110512261177481) (lf 105015642742935) (lf 1603340847750348836) (lf 117659019165736)) (node (lf 963870386419851398) (lf 12819292335) (lf 15973843176) (lf 126457259802696)) (node (lf 15100813471) (lf 1925327) (lf 3309867) (lf 15100813471)) (node (lf 1400875) (lf 14967087323) (lf 10201653272) (lf 1400875))) (node (node (lf 647199) (lf 94905178124558541550665770) (lf 15638241449) (lf 126455380754476)) (node (lf 828750302635278472) (lf 12752224440) (lf 16980476092) (lf 117661971955796)) (node (lf 1400995) (lf 1712335) (lf 3440955) (lf 1400995)) (node (lf 59926672416811) (lf 139103322218709) (lf 14362402902) (lf 59926672416811))) (node (node (lf 14026940557) (lf 68723570810909) (lf 15906726117) (lf 109963377180726)) (node (lf 88521223397517) (lf 125358017413317) (lf 1024097) (lf 138553766936676)) (node (lf 125906229436579) (lf 5704933445) (lf 3277145) (lf 125906229436579)) (node (lf 16040452263) (lf 123710025195735) (lf 10201194520) (lf 16040452263)))) (node (node (node (lf 319495) (lf 101716973625493) (lf 123709957996704) (lf 126454307012636)) (node (lf 116560313417877) (lf 9298010295745849426076) (lf 16040943791) (lf 13422362691)) (node (lf 14966579355) (lf 936859236700815496) (lf 3211543) (lf 14966579355)) (node (lf 1333088032240467976) (lf 794711) (lf 3252619) (lf 1333088032240467976))) (node (node (lf 900812294115631238) (lf 101167352037526) (lf 130307497435301) (lf 138549740404776)) (node (lf 1677910025) (lf 17114325151) (lf 1007667) (lf 14228774996)) (node (lf 123705863938193) (lf 14027432133) (lf 3391797) (lf 123705863938193)) (node (lf 10994736874783114616866) (lf 1810525) (lf 11543830572) (lf 10994736874783114616866))) (node (node (lf 1302673) (lf 855787295844155546) (lf 7315742763) (lf 102266661453876)) (node (lf 32437539397651) (lf 12617973920) (lf 2089087) (lf 138552693194836)) (node (lf 55528894275619) (lf 123709085556937) (lf 3547567) (lf 55528894275619)) (node (lf 846771849111306380) (lf 139103322218653) (lf 15436144742) (lf 846771849111306380))) (node (node (lf 936836693155217544) (lf 12685107357) (lf 139104127639725) (lf 117659958689846)) (node (lf 121506572181645) (lf 127008023060679) (lf 3260675) (lf 139654889193596)) (node (lf 1026919682631049378) (lf 120960574849172) (lf 3391845) (lf 1026919682631049378)) (node (lf 1369121227842879504) (lf 140202833862815) (lf 123155503644696) (lf 1369121227842879504)))) (node (node (node (lf 1368199) (lf 103366442524820) (lf 1876131) (lf 98967321215016)) (node (lf 47832447000599) (lf 69823216705591) (lf 140203773485287) (lf 16912449603)) (node (lf 8191210140627843104918) (lf 647245) (lf 3490073) (lf 8191210140627843104918)) (node (lf 128105521160359) (lf 696393) (lf 3391869) (lf 128105521160359))) (node (node (lf 95118293082253) (lf 12416639145) (lf 196819964190758) (lf 102266124582956)) (node (lf 101715094462613) (lf 140200551833775) (lf 8523833403) (lf 15034081376)) (node (lf 15100813465) (lf 15906480325) (lf 3522869) (lf 15100813465)) (node (lf 129204227498147) (lf 68725718491165) (lf 12483354682) (lf 129204227498147))) (node (node (lf 1433735) (lf 33539064504365) (lf 16040943787) (lf 116560312827956)) (node (lf 120409073885339) (lf 1613893) (lf 17114710238) (lf 126458199326806)) (node (lf 55528894308389) (lf 15101206729) (lf 3260743) (lf 55528894308389)) (node (lf 1062952877763625100) (lf 139103053652125) (lf 17046757502) (lf 1062952877763625100))) (node (node (lf 1220629) (lf 103916399599773) (lf 16980484301) (lf 138550679928886)) (node (lf 8117288054694580748428) (lf 4899528773) (lf 3449251) (lf 8117288054694580748428)) (node (lf 56628003282983) (lf 120960574849172) (lf 3359079) (lf 56628003282983)) (node (lf 3557187603) (lf 8265145767599913156766) (lf 139648178307096) (lf 3557187603))))) (node (node (node (node (lf 1327238) (lf 1482805) (lf 123710025212113) (lf 102265050841116)) (node (lf 46732801187861) (lf 16980091061) (lf 139104127393965) (lf 116560715481146)) (node (lf 4228112407) (lf 128106595147973) (lf 3211529) (lf 4228112407)) (node (lf 127005875314855) (lf 14899929286) (lf 3285391) (lf 127005875314855))) (node (node (lf 79791760533807327459983364) (lf 1396149973036711958) (lf 1876069) (lf 11274936360)) (node (lf 118209782210711) (lf 12819325103) (lf 16040960209) (lf 117661166649416)) (node (lf 123705863954589) (lf 1794253) (lf 3408169) (lf 123705863954589)) (node (lf 1044928033423917192) (lf 12691792315561036808216) (lf 3359103) (lf 1044928033423917192))) (node (node (lf 112161729937549) (lf 101716973658265) (lf 15638257865) (lf 117659287601196)) (node (lf 720660063086346376) (lf 12819308705) (lf 14020088513050138345532) (lf 16913129596)) (node (lf 1351843) (lf 8707854109071898083468) (lf 3522871) (lf 1351843)) (node (lf 1053937981860438178) (lf 121510733455517) (lf 14227767303) (lf 1053937981860438178))) (node (node (lf 3288473613) (lf 68723570860061) (lf 68726792429613) (lf 138550545711156)) (node (lf 85837127663781805736280084) (lf 117111747322053) (lf 1040509) (lf 138553498501216)) (node (lf 99517145063587) (lf 5839167571) (lf 3342667) (lf 99517145063587)) (node (lf 12819226795) (lf 9298154428528259072156) (lf 100065759117336) (lf 12819226795)))) (node (node (node (lf 78582687194285503361908741) (lf 11363464594523139899412) (lf 123709958095056) (lf 116558702215196)) (node (lf 117110136348821) (lf 103915996946589) (lf 13503584176538449985582) (lf 126456320278586)) (node (lf 14966595743) (lf 114912455598217) (lf 3260687) (lf 14966595743)) (node (lf 8486322024707295297670) (lf 122060220711062) (lf 3359091) (lf 8486322024707295297670))) (node (node (lf 110512261243017) (lf 855785096552431766) (lf 195719848296484) (lf 123156577386536)) (node (lf 1253401) (lf 12819292319) (lf 15973843152) (lf 138551887888456)) (node (lf 10805813401) (lf 1925339) (lf 3309873) (lf 10805813401)) (node (lf 32438747504683) (lf 14832853147) (lf 10470088732) (lf 32438747504683))) (node (node (lf 647215) (lf 94905178124558541550665754) (lf 15638012073) (lf 138550008840236)) (node (lf 828750302635262088) (lf 104466222612640) (lf 16980345020) (lf 123159530176596)) (node (lf 1351717) (lf 1695943) (lf 3211583) (lf 1351717)) (node (lf 59926403964965) (lf 123709890928797) (lf 15033171975) (lf 59926403964965))) (node (node (lf 10805715081) (lf 68723570745373) (lf 16980484331) (lf 12214460470)) (node (lf 121506572230805) (lf 125358554316997) (lf 3195139) (lf 139653278580836)) (node (lf 99517413531813) (lf 5704818709) (lf 3318163) (lf 99517413531813)) (node (lf 16040583343) (lf 140202833862875) (lf 13892780056) (lf 16040583343)))) (node (node (node (lf 581639) (lf 103915996881045) (lf 123709823778976) (lf 138548935098396)) (node (lf 1237015) (lf 1564735) (lf 17114718439) (lf 14227767363)) (node (lf 12819095703) (lf 1044945627757707400) (lf 3277079) (lf 12819095703)) (node (lf 1333091880732508168) (lf 712777) (lf 3449251) (lf 1333091880732508168))) (node (node (lf 1155085) (lf 104465886920854) (lf 1062977070777794724) (lf 139649252048936)) (node (lf 10330320810210796666888) (lf 105015911309487) (lf 203417839091762) (lf 14362001487)) (node (lf 15100813469) (lf 14832771277) (lf 3424565) (lf 15100813469)) (node (lf 96218878664867) (lf 68725718605853) (lf 12080701492) (lf 96218878664867))) (node (node (lf 1433745) (lf 103366643761306) (lf 16040960235) (lf 109963242962996)) (node (lf 50031738724379) (lf 565315) (lf 8523735103) (lf 139652204838996)) (node (lf 29140078370853) (lf 14027432137) (lf 3195205) (lf 29140078370853)) (node (lf 1062952877763674276) (lf 139103053717709) (lf 16912449543) (lf 1062952877763674276))) (node (node (lf 1543675923) (lf 16980091067) (lf 16980484325) (lf 123157516910646)) (node (lf 121508719730837) (lf 1035941177416278150) (lf 3326211) (lf 121508719730837)) (node (lf 1368103) (lf 14765695124) (lf 3424613) (lf 1368103)) (node (lf 3691421747) (lf 140202699612375) (lf 125354526933016) (lf 3691421747)))) (node (node (node (lf 1630343) (lf 101167217803412) (lf 1925351) (lf 100066832859176)) (node (lf 84023517438318590189256710) (lf 69823216705567) (lf 140203773485231) (lf 17046683715)) (node (lf 1318945) (lf 745551) (lf 3326235) (lf 1318945)) (node (lf 128105521160357) (lf 696345) (lf 3416479) (lf 128105521160357))) (node (node (lf 112710479126669) (lf 12416639129) (lf 196819494158374) (lf 109962706092076)) (node (lf 88520954929289) (lf 140200551833759) (lf 2072701) (lf 15301640271)) (node (lf 15100813457) (lf 13758931085) (lf 3359031) (lf 15100813457)) (node (lf 129205167038635) (lf 123709890978005) (lf 13422362631) (lf 129205167038635))) (node (node (lf 1433759) (lf 33539064504349) (lf 1941613) (lf 117659824472116)) (node (lf 102265185861787) (lf 55531042054213) (lf 17114710206) (lf 138552827412566)) (node (lf 55528088969221) (lf 123709085524113) (lf 3342663) (lf 55528088969221)) (node (lf 1433647) (lf 9298167940976811344076) (lf 85772107743256) (lf 1433647))) (node (node (lf 29139004465171) (lf 139100906021037) (lf 16980484269) (lf 139650191573046)) (node (lf 8117414157133615939732) (lf 40136939708425) (lf 3457285) (lf 8117414157133615939732)) (node (lf 56628540153895) (lf 1761367) (lf 3408231) (lf 56628540153895)) (node (lf 3959873587) (lf 9371950412022486253726) (lf 92369446043676) (lf 3959873587))))) (node (node (node (node (lf 1409359877) (lf 1387141674136125476) (lf 123710025212065) (lf 109961632350236)) (node (lf 99516339658901) (lf 12684992669) (lf 9298226494919463764140) (lf 117660227125306)) (node (lf 10805829787) (lf 110514274869385) (lf 3227913) (lf 10805829787)) (node (lf 127005875298467) (lf 122060220711062) (lf 3309935) (lf 127005875298467))) (node (node (lf 92919001391241) (lf 1396146124410372118) (lf 195720318328900) (lf 13892911144)) (node (lf 819742003801809030) (lf 12819325087) (lf 15906709713) (lf 123158724870216)) (node (lf 10805829785) (lf 1925325) (lf 3457321) (lf 10805829785)) (node (lf 1044936279962468488) (lf 1794139) (lf 3383707) (lf 1044936279962468488))) (node (node (lf 112161730035853) (lf 12416524441) (lf 15638257833) (lf 123156845821996)) (node (lf 828750302635278484) (lf 12685090977) (lf 139104127525053) (lf 17046683727)) (node (lf 11476983971) (lf 647239) (lf 3359035) (lf 11476983971)) (node (lf 1053944579064422562) (lf 139103053766813) (lf 14228185172) (lf 1053944579064422562))) (node (node (lf 3288473609) (lf 33538661785629) (lf 59930162339885) (lf 139650057355316)) (node (lf 85837127663781805736280076) (lf 125908377215173) (lf 8523849825) (lf 139653010145376)) (node (lf 125905424130211) (lf 102157552558725185994768402) (lf 3195219) (lf 125905424130211)) (node (lf 16040452267) (lf 9298167940976408625308) (lf 102264782405656) (lf 16040452267)))) (node (node (node (lf 73735) (lf 1387141674136010772) (lf 123709958095008) (lf 117658213859356)) (node (lf 98966516727957) (lf 139100905971885) (lf 16040943847) (lf 138550948364346)) (node (lf 10671579287) (lf 128106595131529) (lf 3293455) (lf 10671579287)) (node (lf 1384489) (lf 5839167561) (lf 3391859) (lf 1384489))) (node (node (lf 756688309946753158) (lf 104465954168998) (lf 15906709733) (lf 125355600674856)) (node (lf 1677910037) (lf 17114325175) (lf 15973810384) (lf 139651399532616)) (node (lf 123705863938201) (lf 128657491869900) (lf 3326257) (lf 123705863938201)) (node (lf 32438613270563) (lf 14967070875) (lf 11274616839) (lf 32438613270563))) (node (node (lf 9961593105864873607174) (lf 104466222637226) (lf 1049465172316979368) (lf 139649520484396)) (node (lf 1269787) (lf 12752224416) (lf 139104060407996) (lf 125358553464916)) (node (lf 29139809902627) (lf 1827023) (lf 3277119) (lf 29139809902627)) (node (lf 59927477755949) (lf 139103322218701) (lf 15033491552) (lf 59927477755949))) (node (node (lf 14026940553) (lf 12685107381) (lf 15906726061) (lf 13893025846)) (node (lf 121508719730843) (lf 1630279) (lf 3227907) (lf 138553901154406)) (node (lf 810742502202319010) (lf 121510330671253) (lf 3514795) (lf 810742502202319010)) (node (lf 26941189365801) (lf 140202833862871) (lf 116558433779736) (lf 26941189365801)))) (node (node (node (lf 1122439) (lf 846777897163456660) (lf 1892581) (lf 139648446742556)) (node (lf 30238247673875) (lf 34638576148527) (lf 16040911023) (lf 14362001475)) (node (lf 14966579351) (lf 1044949476249747592) (lf 3326231) (lf 14966579351)) (node (lf 1333091880732491784) (lf 712729) (lf 3219847) (lf 1333091880732491784))) (node (node (lf 24740957921293) (lf 12416639157) (lf 1892455) (lf 98967589650476)) (node (lf 88520954929301) (lf 140200551866551) (lf 8389615675) (lf 14362992726)) (node (lf 10805780625) (lf 15906513101) (lf 3473717) (lf 10805780625)) (node (lf 102816082665643) (lf 68725987057693) (lf 12214255623) (lf 102816082665643))) (node (node (lf 1695889) (lf 104466155389082) (lf 1941739) (lf 12080242740)) (node (lf 10404368998033204142098) (lf 581699) (lf 14093884496544365527102) (lf 123159664394326)) (node (lf 55528357437477) (lf 15101206733) (lf 3211591) (lf 55528357437477)) (node (lf 1062944631225090188) (lf 121510330736797) (lf 16912539772) (lf 1062944631225090188))) (node (node (lf 1812127763) (lf 103916399665325) (lf 15906676941) (lf 125356540198966)) (node (lf 121508719730829) (lf 1035945575865442438) (lf 3350935) (lf 121508719730829)) (node (lf 30239321546787) (lf 14295793812) (lf 3457381) (lf 30239321546787)) (node (lf 3959857203) (lf 140202699612319) (lf 126454038577176) (lf 3959857203)))) (node (node (node (lf 1122313) (lf 103366241058964) (lf 1892515) (lf 102265856147496)) (node (lf 100615985504407) (lf 69823216672815) (lf 140203773452463) (lf 13422420040)) (node (lf 18144022470681) (lf 876623) (lf 3490077) (lf 18144022470681)) (node (lf 128105521160329) (lf 794697) (lf 3441021) (lf 128105521160329))) (node (node (lf 112711552868493) (lf 101717107875993) (lf 1612349146650951718) (lf 11543371820)) (node (lf 101715094462601) (lf 9371806279240076607646) (lf 8389615725) (lf 15302516836)) (node (lf 2886000675) (lf 15906611405) (lf 3408183) (lf 2886000675)) (node (lf 102816082649251) (lf 139103322218715) (lf 13422878792) (lf 102816082649251))) (node (node (lf 1695919) (lf 68723570860085) (lf 68726792478821) (lf 123157382692916)) (node (lf 119857371906203) (lf 55530236715013) (lf 17114579134) (lf 139652339056726)) (node (lf 55528894341157) (lf 14027399313) (lf 3195211) (lf 55528894341157)) (node (lf 4228259887) (lf 8265136760400524181660) (lf 92369177608216) (lf 4228259887))) (node (node (lf 29139004497941) (lf 139100906021021) (lf 15906480301) (lf 109963645616186)) (node (lf 8117414157133615939724) (lf 4899528713) (lf 3482023) (lf 8117414157133615939724)) (node (lf 96218610196643) (lf 5839151175) (lf 3424615) (lf 96218610196643)) (node (lf 3691405347) (lf 1843297) (lf 94568469331996) (lf 3691405347))))))
set_option maxRecDepth 524288 in
private def p2305422 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2136117818300c2027c118484b882e1b82424c39b0d4d211e04a8388908b16ec030484388b60712420c1f704be083241fc02d034d141e2c98506907b11ec26447b584761ed2060c45d096100c603680c10061085e12082169077159419045198412146405a483983ea089a41bc25d041120d61e183b0821708cc11881e9021520ce1418216906312cc2628577085120be0fa8804905b026404b871a8e77056c3de452784be1cea290c5210a4d168624484ac8aef16842bb482b8116086a414c08d043515ce08980e089ff13fc29344f989f215ca2b0c5610641209e1a081da904b028c1c54823814608c2410c28b025a133c1a18100903f02f40d0481d889a12c20c0c181045d206e02081da903305e414b82228adf078c0a381c68a3715bc28d481789d61b9a40ac25b102707dc3a84811814608ca407c17d044520360088013044d15ce2b98428901705f40c8480982fa064a403c23d05a12016134820690070eb406f4801826e091c168454f84de0862286c50d0b0a153a174c2e906e11ffe24a84ae8ffb12443fd47138e2611b424784a88ff711b425447f7883e0012385c3ef092a136a088c60b0222185c27484e50c2218543fb87fb0bba0e741cb870a8ff71fec303835b0fee182c2d6813b082a0f2c38983cf0c1a11b41c8860f07e212b42498061005201cc3cd80468ff71fdc305839b072a1c2e306860f07d61c2a3fbc7f70c1a0f2c207840d02760d6c2ee83a30c0d1fde1ce839b0bba1fec30341118222183c1c98397072a18442ee86070fee1fee1ad813b08251fde088860f072618441c8860d072a181c1cb85dd07e6182c1ad813b082a0f2439b8491095a182c2d6846f0fee01843fcc2b109b91fde014804700e51c2e1e584c908da1fd2088c60b0b5a1c2c308839909d60e7c30686150c0e04441fc83f50fee11b424884dd056212b41af80608fef1c5c19787c906e1044630584db09be124415481110e2e0ec426487f588f60cba385c3ef0c1616b426d84df09320acc38580608fe70d8420947f181460e223f7c0a30f81044608880dc8fdb12ec12547238e46081a3f5c499095d1fa614d82248fcf04ec16947e58372093a15ac1b705690246048821a856b0ad4127451f88ba1322280c5010a3d1f8e1f784de8fc306e412a47d181121f423efc44d034d0a9e15282a687b30f6413f84cc8fbb0f4c26647db87b21f6614584cc8faf0ac415980608fab069c0a081a88fa70a8c11847d187b20dd23e7c421065d1f3614484cc8f970ce417647c986760ce426447c7893201823e2c47509911f0e24a84dc8ab716142ad47c185e60e2a3dfc2af046116862c585a08f7b07d410547bb855e13723dcc72308591ede0e981d50686010a153c2a700c11ed60c187b48217042c03047b5855608b23d9c09301851ec60c181a68a4313fc29b45038a0614823d7c59d0ae505ce0d481a7028205ca3d6c16504311eae15482508f5309b4130868e8f4f0a1410c47a58552137a3d1c2890f3d120e241879a8f4304ec062479d88f21e723cfc47d09951e761ad84b08f370a24265479985da1e5e19d84b08f2b05b43c9c24103411e462da80048f1f120c265478d8b6600123c5c35b082915d62ca85748f1304ec370437b81160dea3c3c13b01951e1622486608f0704ec3164781811603223bfc6e10dda1b643bec3ef09b51d9623887648ef7044c06f477986720baa3bbc005028a08622afc41b0d51142602783210a12165c2af4775865a0f8a3b9c2db06ed1dc61ec84cc8edf11d4265457f8b2a15fa3b6c08b050a086a2a2c5030a8916962d385a48ed715ec21d47698b521d9e2ca85408ecb1204197476388ba132a3b0c3d107820cba3afc3970d491d76281853a8a3314cc2ce85188eb70abc38447598682011a2c6c58d09691d5e09382d081b303641284755811a087a3a9c17508751c1e2ae84f7809e13dc28844f189e21ab426d849909be1a842df82b30e0e01823a8c155040d1d3e01d80728e9b057c103474b828e06323a4c12b027a0182383c70709d604f4353470789d61c1c20986a68e13091c1598061004e1c223a3c4ff0b0210ea3a2c2af09bd1d0e0ad82068e831194214473f83ee1314104873d89f6167a39dc1f704111ce60ed81d90286071a39bc3bd07920cba2cdc59d0b351cd61b084108e6705a4002472f84820b2a278c4db09be13c43978731850a1332397c6a1092a1aac24c84890b7e1c3422e847d094611d4263863d0d520acc15780610cd61cb4311824105a601b4384472d82ae05f4214843b0ae21cae2d3857a8e53169c29e471f8836001238dc001009e13b42cb850889e3137c38d865489df000427884ee8e37136c24882af0cd607d438f84c9099a117423a871b04b21aa4393c2070e4b10a4391c5370e43162c2bb471f8d421c4c38b86a707321a8a38ec25909951c6e23e84750c7a057c354471983ea082238bc3c307aa0cba38ac33509611c4e1df83cf065d1c46000832109de164c2b0470f87961322386c28509951c2e1b0813d08251c260d381a90282063227dc4fb0a6913d600084f709e91c1e2df86a109d61a9c159836100c11c162ce85328e070a1c09a82ce8e03126426e4185888e06140d346ff8286001237ec17d08751bee37d8393073e1a9237dc6d7072a1a9a37cc393074217c237bc6cb07261b3237ac2e706e1) (ReplayFast.packedGroup 6 0x3dc29d83dc8b47006400d822c8b331a0c422453b8e06181412f84b7026a0a1c45382af052a0ecc169823d0a761314272845d0d920abc2ed82870ec222a4205453b84be12dc0fb85990b46169c2a985470a76092c2938207035602040a6881708f20752302c2a3050e038c34185bb0c0a102c23788a980760d84256845b03b1229e11d82d2914b00b406648a18922137240bc5df02b617d21eec8a101ee0a1c27584e507ba0abc37343dd897a0da41ee82cf0262048c40b870100c1228e19a833f0959228627585ce913f0e6c31e489d88aa1372447c361095913c6272864e81ef223c07b84e509e1226e1cd866a89e30e6c35783910d4a0fbc27848998552138244bc24905a52256154824e91271174256489185de0e2a447c0f71115223624a84aa91170e6c1cc86a691131224255488780aa014c15f419f833e0c4a442c49b09b9220e1a7834b082503d62dd80f50d0d2206191832907c90d062a0835d00520d041d584128a1b0a84286804e90ff0e6443ec39d0be521ee0ad864890f307d440748778732214a43ac3ad04a10f76191832907b921c623f84ac868301cc1a0803b07c91ffe138874f85520b3a302c7610c0903de27584e501ee19f42dc866f0cea21b407a88548e8f11143ff40f789ca13ac07780f70c9e16cc320864710da03d4305c3910c89046e0ad84f881ef13942758369097a03dc1f085cf0d761b9c143811b066a0d7c1ee87d707560b3c27081230f8d046e25e836907c20a1c27584e50dce1aec2e7886f07220e7436b85f30a82046c16783dd05520ac423f83410e71046e14382d30756137c1c487d7017e1d3a07bc11b09ca0da425e835b0c1603dc376874709ca0eac209813b0ed70e742fd474786b607d425e8699089a111431a86f102b605f43a3861707ca09ac23f8207095a14c424485a70ed51d1e0be87030ec20a54237880f095a150c244874681ef12f41b4860b06b60e4407b88708c170c8c194860b10e7038c1f240f7873a0da4028805b0b56150407b487186b621bc3b081f510da03d4209860f075609ac0428699065e0824226844508fe14c431586db095a169c0be84890ed5182e1ad834f0c1604d4209486f892211bc256486d880e04f43a487d709321382435c24705a5046e27284eb06d212f408d48698fae0b3a3cec095044d046e23c8449096214443ce835f07c2173c37387d702360a1c09182ce90c7082c290c521032103be1ce80ef10c5219e2e9800490c7218c428c4e507361aba3acc75910a1218e1d984eb09ca1b9c36485fb02760d6c20983ab0d3209a422684490dda217c433485985460a4a34cc4af09620cfc22a832e8a8304b409d83e08a7b0eac1c2433986720cd4188440b855a0aac03040f587de102c20940ef81de1a6407a839d10b20d6c2a0853d03ea179409d841307de21561c88672909f09cc301454186b60ffc0aa885f0c4e177c3c18449082612bc25883ab0a8114f625e81c901de0e7407a869910b2213c1ad826907fe081410385310b4e14f442a844910c217d43c4841307de0e4436c485590d20d6c257849910aa177c2d582490bca17dc3a4886305a121a61a8834f0cde189c36084e110c70a54407484f888a105c427485984d20ecc42c841710be218c33b886788ca2196418872690c720bc1cd86a910c31194392485f82be0554317484f892a217c427832306960cac24384a890bf006c00e8440909f125442787fe90bb101425643a785520e9a427c361080a213a42dc1f50ea121661cd86a10b7e0bd41c886a510af0fbc1c2485589220d4409d835b082612c41d5833f065d213e3eb84e08d3303bc34c82af047a04ec168469981de0e74157869909bd14d615782d0857b0aec15e80608a67028c065440b86ba14d207bc39108260d3c1f783f30b96018207ac0ef073a072425e82050816213c09d824705a20b4c154829307a203dc42880f506a20cac2568533090d21460138072909f072420585ab0bda1a64425c4df05621c263a484128d330fbc2b2c3910be1150619f8491065d102e25e820506960d84205840501ea16ac29ac7d709bd03d612382d105a60aa415882b30526018407a853481df13ac0774533848e0b4c07a85330a6b006400b80c28a67112c288824705a20abc15884170e1114461a8834b095d0f9e139825081df0e742f985410c5a05541f3823d0cea20bc29a85950b3e0ecc42584bd06d20f8409682690a22119407786e08a23131425b8689074f09cc16740ef8a8218b41f3823d0cea07d40aa882f0a62169c29e8851109e089c08285330b3a14941d9884b097a0da41f0812d0d76173c35c86990b9a1174234846301de0b3c13980f70d120a5c08d8063009e14442a8856506420e9c1ee833500e6007c0c9411b80c2126425584ad08920cd41b140ef83ea213c113809506d20f840968855023603bc167485587f2214e1c886d6909f05f442743e787661504316884b07cd2146407884f882e1b8a425c269052a0aa415786890cea07f425b88150a6214d42d385950a7a167c40784c50dc611944254541897a0da41f0812d0d76173c13483b3048e213c33a81f510a20a5415482b105661a2403084b7004e0b4c07a80c3012a08942a0853d0b2a169c2a5859f0a62092c26281cd105d214612383e7897a0da41f0812d05a10f861f3832507c1213e12382af1002)) (q (ReplayFast.packedGroup 6 0x1a1238dc749093212b420484e08e13117434185bb05621f5c3a48361095a1364209417989ca1a4427586890d0616ec0bc868d092a1f0c3eb83610e8e19fc26d83ef072a1a1a0bcc5bb0d0613ac34484e50d2210dc38d868702f20e5433f41798b761a0c275868909ca1a4421b871b0d0e05e43d883970bcd05e6275868906b605e434285bb0d06139434883b307920ef4436832f0826124442e846b0e121a64345863b089a187c0ab851d106215c439484dd0f760a5440786688e370fbc1c282f506b6212a0bcc4e50d2213ac34486830b760e6c33f835b02f20ac43a4841309ca1a44275871b0d1105e6275868909ca1a441cd867f02f21c6e1f783910d0d1c26341886f126905e61ad86830b76138424c870882ef05e40bb871a926f1ca43958227087a0254448493588fe0cba499c15f0c7524c60be880905fa10f23a9c4890ea524be3ae82068f93022c10e42578796103c1b883eb09921f2412b82ea890b1214268492d87860dd2495c47d12530a3c265453b8a7615c23a1c1f50e85249e1e184cc924b0cfc266492382620b4a40bc17d102d24860af820e923f0b6c1b8491d8996133423987168ef305ac10c47178d061c5a3b2c77906e914563e482ea84af1a0c3b240df84ae093c13980de8003089c1118001020a145404e491b8fca1652383c43b087205ec38382f0923302241ba491782fa203c21f850f0a852456175837092270f24488c357082914960c985230a4a1ca43828223040e1e1e14a8259059d141611e80a30a0a1e1a487c3bd106f0fb4207455380fe20da282c23d027600a420582d083ff07fc10084ec804b0c0400483a10732003c01285530a0921c61ac8870893b127426e490d891210e2485c287059d147623288ac88a705a42cb40d7849a01dc125824d08a6035c28e883a92130a0416949078c8e0a1c30849058c020a1c31b490381a2047c072429785320a5c27949018dce1e2c35748ff8d4e0bcc36b48fd882e23ee20d8866903307f440c48f98922136a47bc43b02fa19a247ac2e102ba10b2479c1fd101d14b629681f291e323b437048ef88361602476c41b0b2d23ae1d186a291d30a0c14085fe91cf040c126480d901a16da472c23705a522be11188af0449238e210859491c31b1419748df8d660cba3fac4750fe923760f8819691b70d5c20847f58d7e1fd246cc637090a11cc46248d7852a137246ac15b0851024611b809085b30b6407b43158c4e0cba017c315062201bc01748d382c210b2106c7b90419234614482d2919f19340b48594919b0a54465c48909b921ee0aa887a919315540fc82f1041610e4463c50f0a6d231632c832e918719bc19748c18f5e10b228fc51f085122fe0be843c917b0b7421640218042064a45dc6410fe922e612c84cc916f025424648b581c203fa457c179115d22ce14a84de916306b438d48af82ee2082456c157085122ae22e8428821f043c05548a986c21052453c361096122062c983970b1521de2cb83a10b25216637c86d7072e17ca428c1f50b860824421c7050a7d20b62fd83a30d5d1d7e416875f0bd120b61ca83a30be11d2e3a585f30eb70e8c353474b87420e7c2f445c7856e095a1f3c02906be01ca1a2c2e506a60f241a2437981b60f9a0fcc1f903f613ba19dc33f06760de22e1c1f5044917060fa82228b5b06e42c7459d85621d6a07ac68301e9165e2e780048b2b175c00245938b5600122c8c5b90009163e2e380048b17172c00245858b5a00122c0c5db000915b62df80048ad3170c19745678b8200122b1c01d0009156600d874a85ef0d3417b42f5869a0bd22a8c5c300090bc61a382d705e114be2a8852e8a3b154428e45178aa2145a190c56d0641013e2b6804e8003161400045558b26156227ec59709f913b62cb84ec8aa7165c2aa45298aa614a225ac5950969142e2ce850a8a9316742a4400d8b160032287c58b0b0112d62c884b48a17163c25a43678ad20d9a27ec56706cd0c862b18320809f143c02744f38a16013a006c4fd0019000627980008d33144434c4821802220b23f4c3db10411d5e123875687cf0a8c1f347b182761e2a246c1fd0fd1122e11d87b086cf0b641b342e38692123216ac3490915009616a82e2801f003c01242f1802a0bc204ec011013900ce00b8032805f005c017436386960d8a054c019015102ae00c80aa814f0064053474b83c61d2a0c5c01b0315062600d8188831b006c0c646f790ee1bda1fec34f07f90fee1a783fa89430d44250480383ce210a018c017006103b60768802909b0fbc20745898a2e15442c444e3855e138a40bc09b044d13b627680008b4f02541c541bb837607522c6c4890875151e2d385468a830fbc1eec35b08190d06293853101ef169c2c640ef81de03dc1a083dd06d212f410285410ec30e742f045418a8208f4168885905a50f761ee864109ca13ac327864711421d821eec2af09e10d0607b83dd06811ece1c8839d0be10296052823087c308f41184341897a0da41f08341102e213420384df0f65213625e83690682205c1f087b3108a0f9419a8391073a104c1f785f0908b0eac26f42358032006c11a4817855e1ece272876a868312f41b48541047a0b441028369097a150411e87b311020f84157840b068221423d9c019002e1eca302c23f109915ee24c84ac8a77169c2bd843887bb) (ReplayFast.packedGroup 6 0x52c364834b069e13a435d840d00be0f2c3ca416d8d7e055c33782570d9222640b686a1088a1b040be84290e5a15c42bc84d50e5214a402f8229032602cc2f6416d87361acc1e5816c83330d3436284e509d61b2435d805f0bda0e5c42b86b682db0d2c1a7840c82970d3c1a884e280bf04ec441405782b6064a018c14b08f21afc194847d12aa189c02f845d0332071c337819b00ae00c40a6816d085219642bc81f5125d015e1a5834f06a2139427586c90d76138416184128063189c018865900ae1edc27586bb06960d3c09a841101de0f34359419b8c4e052c194847d12aa066412c84e50d922574341825f0cb205b40184199829611e435f832908fa2554313805f08ba066432c819b038f0d3c1a884e509c61b220cdc351069612bc22686a1088e1b040cd817506520cac1a783230cde07d40e385c1052a138436487f905ee09c416541c78a7e150c3d7850f084e0bec21e419986a20d2c25781990336015c14082171212074c07887b680eb01d4113414b8296189a0cdc19b0a21052e320814b06560c8c243841b0aa1052e194832b0fea052c341845d038e0964142865903ee1c9e0af8726838f1a0c4b481c70cb125a60fb815f04b61c9a44cc4e90d75071e4928550829709d41a5834f06a212bc44c844d0d921a8427486bb099a0f2c1cd86b280bf017c19581c7029607123cac6b3073a17b20e3c795038d25761a783511131025e1008097044d1e560dc8550838f017c195814b038d00c64258241042e1e54226803112111c8e0ad872311a9249612087ac8fc3106c37647cf8f9e06e413d814503a51f3e3f080410f9d22d617283d706e121a649284ca8ff30a6c1114775864e1dd20fcc3c307aa230a041c08303f11f8613d80db0fc113be14380ff007621a2129c2a504a5139e1998372807b00f409a866f0b72048c2778675099a139c33d4735836a074a19bc4af066e12aa01ec95d0cf61fe402984ef09ca19f41d382cf09d619d439a836107da136445a84ad007a115c461496788d6124425647f989de1fe4266867a8ff319bc2dc82cf0fae1fe24aec4ef12ba133a4b2c46d099d258e121821a9083013c2c341c1854a07023fcc4e50cf907060e0824e89cf139c380867c89df13bc2c887f90cf6258c4b283d11081259621088c292c713bc3fc867b07822106275867482df10d40a2816e89df19442778671108210842c844ef89de03bc33d484187ae0f14461473d896e210439e84c492c313ac33d495f88b2093a4aec47b08da230c4adc3c709991fe639884ef8996229c1e3846d118511060ac814f09dd0626220841f0f761fe40c4493182b607d40be82270a7e150c3d784ff0a1e24c421640c18e42030446a4959893212aa4abc17d0e76231c21e495588fe11bc4704923878613220bbc01302ed0b2611d82c8920b08ec491410b9282042a40dc47f1035154e0fb8552917711f445d48e991d224124a9c641065d0bde341832e85eb007417b418b803a0bd20a3c14703152546142876e929f0eac1fe41bd837a0952469c473099515de2bb84c48157014c01380ab01950b7e16f88d2929b1b24197494b8f5a1602148c29108e6133a491c2cb1246102a052c40b014a01824a4c2a3045d134613f84d0928f0a2c1ed84ce830306042c94363895612bc19b807106c5251616982cb0562048a49ec3271279250e26e84db02320fea3b2c76506ed250600c801b046524fe0a6821c85930a8c1178183059124f619683de927705942c042c984e6048c164493985460b2a380c2b10e0124ce22a84a0923b0bb418848f7805a06a23f3c02b03511c5e0c382328e2700cc06545bb810a01fc2f74505879624521c6c26104990cc6002858b0ac600641c6425786a20d3c26d41bb88de06ea07ac281043d009634185bb004a03d434484e90d220e7c1d0867f0bce11343e3859d10021d5c26e84990b3103d612b80250d0616ec19885e7048e04ec07a87e705a218ec12c829502be24e4342808507360e4433f8687005a14140658669012a2142198c257073a1a141e587130f9a24cc49c425786621a3a07ac24705121f9a012c61f02b600942f383a10d120cc4347839d01ea1a12012c61f004a19fc1cd868506621a3c1ca839f0d0e1a2409d8256866309ac0bc40f58e2624e2012c6830b7603d434484e909d61a4434787c70d1a0094198452589221eea198c15b07321a1438987b909ba124438b402582b61a0c2dd82950fae0abc03181370cd207d40be880f0a4a14fc3d78429085a0cc401247c78f8e1f0a389c25904ce247431d40f582761c4c12c826704d618ec347878b123a1a1409d86830b760f3c1df8391065e1a1c07a847306b60b3c2098119095a141424982be8e271a0c0bc868f11ee1a34222835b0e261ec23fcc49f0ff123de0bc868f02b623dc49c868491ef056c042820f0a6214dc3958721085211741c886870d0616ec1ad84ad0a0a122447b4185847e061249cc3cb0f730dd41b8807b05b61ee4107493582f21a3a104c07d0411229e1ed847b09a1048e0988122909709040d14123824601823e3c74706be1f5a3a4c46d09951c26096886a868b0abc165417989d61a24272869102f21c2422e86830b76137c1f983ed07de1a1c1a288a70f8e12aa1a2c5bb0d0611741ca867f06b61124256868b09221264232832f00c218ec01f83450722))) (q (q (ReplayFast.packedGroup 6 0x90c2a085f68433277437885d304320a0c14086a10bee27cc37189f5027627c4168851509b20d844548759095e23ec22749f582761ec44f882d10a2a13641f388a3008d27764ee821893e7086414281fa8d43086414286ef09d61a8437149f188260d8428a82d08d43086414286ef0a83174c4f784e50de227c4288c6a10a2215024f8c3a30d5527be1cb86da86770cec24349dd850a2772433c4e90de10866433821887bb0f741f5873708da1c3a4eec4e50ddd18164ee860493db111424784aa8ae70ebc2b949eb867a0bb22bbc5770a3922c616982cb026e0a9a3f6c4bb049a1fb406880d3116127a609b82d28aef11942bb49e7861e0dda4f2c8430e31067e0cf831093c7019c42049e1938e081a4d9c1b71129026e04d89b293bf0dc4172c2e5137527761f788f88a7714ec46a42fd8e7614dc39084ff02b6255c40482fd0859276e1d5832e93b30d7c25749d7811e0dd2402c08f06e514860aa81f502fa148440249d583ee057c12d820692830a9c4af425384f6048c0db8252916b070c1274325864a0cb424342bd928214d409e82bc832f056c0cb43c5916a10641e286f490830d2442082e2882f105c17a89728d6f0fbc42b88f90c0a150435b49d38922231241ac3f510690f161e2832e93a3057c21447398e7200ec03040d981b2018245dc46d1175273e1fa8388939b0cdc19749cb89121bf240ec35f1039272639586fc938f07d40fb8668935721a44d547f588da1fd24e2c457065d0fde1fb84de8d430d6c1f78412857b0af435049c3856e08ba4e0c46511e1236e1e888da9237246c26649bf89ba1334422886909961154197491b8fc621a442283de8b8f246c32643fb8b8e044c1d783fa868312dc1a049bd8d6a26f2350c4df09ba0fcc350425184a2137c3bdc3af0ef526f634b85c90a11080e36c86ed0fc61b820d7c203035e1fb21a0c1f7068126ee210832e93730e441cd86a486970d2c47049b785b60bbc18949b58f8e1332433c14510cd25e639b8370805f0b9c017483b88ea25e4264446990d2132c266846d07862312231c46908c620ea3bcc7790b2d26ce03f885093630f2c3e249af8e86210c43c49ad899a0f541e189ab8e920cba4c5c54904990f661ec898a89cf0f24273473d84be1cf23e9c23d0fa51e460438790933b0ffc4ce432b86d20caa492c2851249095e121825692ab11f44aa49a9867a0baa13ec47d04f9108e22b8422934f0f3c24249a5877e0cba4d1c4af096211b425047e7889a1f9c0304733804e03320a0c22f0282165a146c28d0e660862467c8cf0431262e13f898a933f1334434899e8bdb17b430849a18e92254a4cfc87507bd26761d0887f0bdd266e04980c693331d24434866e932f00b40b949958832254a4c9c2450f5b1eb42c7499188da0cba4c7c45304311dde21f82ef070909e613c8776931b12cc4074847908e06624c5c4cd10d2132c1e3898988da237a341c4370d05229e45384cd09960f1c23688c4930f05f40b649858a2602724c1c8790a7e1c143d7873b06da10b23e3c3c30f8d2606042871892ff0044009822892fb13ac319497b86860112185c30b031525e61e183d512dd25de045876484130d7c18b41fb89d61bba041c08303f608224bac7af0ee610b24b9c2e708920c42036c0a30192031c036810a92e31b6420d858a92df1064197471b8faa165a116c5a30e3608b20f1c41b0dc105ae0b58596828f078c0a3496d897607dc07b47e18fc216021edc3db129920ce00b883292d711ec4624441804a1a2a041c441010525a634485ed8bda165a041c083040d25762f6858e91cf02242c740d791ce035a4a4c86f065d141e15788010a0d251640083f987f2137a497c15f0c8d241632682870c2923ae20e832e8e8f0d7c3a343f987f2018244cc2af01460f82093c137024e01823e9c0a30fa5220e1fa84da90f7031c06680a1004e0182436c47112a509f613e84ca8a0f08fc4a082bd0a0d20ce01480609057145427047f9873a23aa3eec6dd04be1a1a3ebc6d304be1a121a6c34d0dc50b2611d82c9003625223e7c8fb0dd10f5e1e283d68f8f0f5419747b781b60cba3cac3110e6f0b94197471b83060182385c3d50d930f0c4a644e789ce1052362c2af0566029a360c10101f609cc07046bf85161f721ebc3d7065d06261798495088a062235dc35f0d311ade385818a8d670af426f84dd07f21a8624c80608d07062c1c2466f878e0cba32cc3c3069d190642f887b0c31189e20c894c806300c44a244ef806213ba302c0310e6d17b601887ce859300c416440a5806202922cec03112091556018871a824700c4091455180621f1a197c031065d102e018840a857b00c415e451580621f5a288c03110d9141e0188604821700c408542a780620a9a271c0310b390186018806089a3193c13486f2875b03e408083ad01c110be018812309dd0d4601886170f9e16021a7c51506e10d3620f859686570cb41e1832a86971074377432b8da618541eb83c511c10ca62aa82f0864709d412842fb805a1d9217bc3cb0e610b0e121882a8107020c1074171828a05c212bc0871065085e13e878e838f0554107419b87a61342007c00f0a0e13ca0ccc17d045105b60fe87f88297050c0ec409184ea132a02fc285012100c61a5803106a212b2018c511085e1444018845d06520cac0cc88bb02da) (ReplayFast.packedGroup 6 0x14613787aa80830a54165401d8032175c27585cf000613942c0801b0f6204ec2df884d0389006e00c85d709d6173c00184e50b0200740cd4017800601042c280190bae09b422e84eb0b9e13942c081b1065a1074248846b08b200d43be85d101b616d400b8219000600642eb84e50b0206c402d805900a207f42cc82a901bd005e0d880030082161400c85d704da036c2da801b002e10a4456814d0f2616c210cc5cb000615c439482d50465036e0fa87268033006406d409388da132200cc21908da1c3400180190b9e0f2c2c78041012608d413d401984320cb400e800300320ffc274858109220e2c4a142198006036c10c858f052215a41df827e8523000c06d82190b1e0f3c13fc3990b2d08661e1821881b706c439885b503ea1f142e887cd0b66000c020858504ce1d3429b872102be147a020c0030082165c27585d70fb60e642c74041800601041e983cd0bae163c07780db04f70e742c9404184f609fc02080030522175c272858110de12441ad877d0b7e07161ca85ca8083010409a805900a2071413d80e104fe03fc193804484f709ec2eb800309ca160409a883684ff09ec2eb800309ca16040e28041026a01642b480e106ae236c07f834304fe1364256427f826a0104167427b808213320e2c041038a13342eb41c5808204d400184e50e9e1602020c01d00060a2c2eb84e50b0201040cdc8571101010609a80410006239c3c5839b0b7d010602c805100820c9c196819b0bae0a44022810101f609fc070419b80820cb4193805900a2000c272858103360114360419b80b20a1c16780fd05520382020c19b00820a1c07e8573081d066e0cd805900a207142eb828b099e25ec1d641c5800613942c08911106e15a20cdc05b000607140288273020201141a1827b0336176c27285d684f709cc44a404184f6010216ac1b10006090c1208593102e16c2163c017003204ec12180ca846b005c00c87a081b704b400b8003003216d43c882430185010608080fd0082036c2b4423385aa220210cc3d50ad106c62dc801b003208640d88003073a163a0d8c5b9000606c42cb84e90b020abc2d1823d10ed06c62dc801b003208cc11a85b9000608f42c983cb099a0b1c3c581b0846b16e400185d709ca1604157823485ab005c00c8393019604ec2e742198b5608f411941b1874616fa01ac1b10c9600d43a086ee806b06c432580350dc6086433185d309ca1bc416a80ef0da20ef41e4832f092211bc42e888f10550b5627286f1006a1b8c1ee813b0ba61fcc454870100c106c610c866303620b5436880850c2600d437183330d7e1bba199c33305aa20d4368433385aa1b441c886da85ab0ccc37787cf05a90cce0d8807b006a1b8c1ee813b09ce1394378890f065e12443be82f50db60b543508830836323ec0d886db05aa0e4436842d58dd20b541ee80350dc60864331815f02761bbc23284e50de2243c489832f09221eec33c8725105d06c647d80350dc60f7409d81b10da2181416ac3dd006a1b8c09d83cb082a0dc4199878b0a0906c61ee80350dc6086433188fb0dd2057c09d81b10fc620d43778541006a1b8c1ee813b0432198c1f482d1059e08f412c8275041e19e43468531053612ec2d2839b09ae1aac244878b06b6131c25641b1906a1bbc47d854109a60f7401a86e306fa072409d886707d20fc40d8805506c210544d183cf07a60b543ac844e85ab011c1f341b1852a086433188fb0dd2057c1ee80ad0ba6102c15380610cf2271c34681dd0f7a096c25d853110a2151c2d2824d0496135c03b810303620b542c4809c90cf00d437183dd02761f8e209835b07361aaa2a0c3dd006a1b8c2e986f107de1f8c2a08514906b00d437183dd0276086433184e501de213437846058dde13943788605109920c61ca86aa8fe70fcc20746b7848e09d445845f788ca1c9441887508a8304e43f943dd8bee15041ee86b70ddd0f762fb80350dc60f2c1d186ab072e1b6c1ee83708f9f00d44d886e28d6f17dc01a86e30f9e139437886b713dd1f3e3e786d08e8300d437182890806269c3a047cf873a17da3a0c9a5099918c6154889c88070a24469440182be1d021bcc12d048e22921b1c02d048e06a20fdc2750999039e151824e81b307dc12f8206806b086433187cf06c618c40ad85d301b21a340fb81fb0c26097427586ef040e14e428083a107260e7c1cc8403080217dc27486db0d561b44378870107f2049c1af83e7006a039c07480cf00f620d41ba837707aa1cdc437804683f707ec3ed83990da10366499827301b207042e983631266219c4cb82a704e60b2c4998363043209241bc832f03f611ec4a340d98ba60d8c4998867132e0a9c13980d8932f09cc10c813105a60b3c151824890cf24cc09683a710cd24ce499827503f524ce433893309d626b4377493383f60aa41ff899e903b0f0c45d436386c60e842fb43f98a2a0fe21b1c4e90de2174c123836305960b4c09b851486c713ac377828906c611341cf86aa86c7091c27486f104321f3c21283ff0ba6138c16881270932265c1b147b785161c220ecc47f08de1eda0dbc35f00aa11342578933103903ae0918253036e03ac0ec49dd8516132a17bc2950449086610c82430bee0bdc1d086e285ef086412185f705ee15061ce86d085ef150417b86ee8d430d6c4b945418432)) (q (ReplayFast.packedGroup 6 0x51c245416f89ca02f20a3c34d02de16cc33a88990b6619d40b780bd0c8e09a411e82af0a0e18b40a3868903ee066c39188f08337270405e41479386137c0a383fa82df17cc2d986750c8e081443f88590e961b340cd862d02aa0b2422482e70dea0ddc03d82b708ba05ba164c0bd0c5a0554370846509ca1b9c39285b883371d2c43f86cd059213ec2cf85370e4202f413483c50dc21bd41d984e50dce066c22e846b08ee131419784b7108a0aa4344419b90fe1b343a582e7089a10d40a2819a856f02f41d984e50dce1cf434484a1056e211435d43c5880202f2164c5f3017a09a41e286e102be2754107868900fe0b2430843c5840a0b9c1bb83c5011d16e60aa80bd04d22054107868900fe1c043088123074d16d605e84e511421b9a2d9c48f0c8e1b842c280bc8b4b127424c89cc8b431c04030458584d2119406d45558aaa1bea2b4c247107d122e27286e68667027c389422d8502263a05ec6e5017a197c142858513321b942b480bd0cbe0a144958647045a19d411b85b100bd08b6245822d0b0a15a4366888b05f2214c1be83330d4d08b6116862d0ad21b3443f85a10dc202f432f82430dca0a143b185b286670ccc0e2853d0b4916ce456817d0ae21ca428a816d0d11122e116862d0dca15a405e865f050a1b9c2c284cb0ede21a422e86e11322122c39686f70912220a2d0c6e5017a197c14282430ef1161605e865f0e621b922b4c6e5017a197c14289ac89170f7c1d5838f8316136a116c0bd0cbe1b944928596817b1b9405e838f045a122c32343f7892a0fdc030448b8786133426487c504ea1174370868902be275429b87210857247c2154309895a0c24255422f8f8e25e20a4c149045d08b637280bd091608b43e3448b907a2644264438f817a156437242f583ee097410342dd92d21842116c4210b2d06160b1859681831c842f9835f005203040e28429085a117416d831305de04262d08438817b1b341ce80bc817f029c08a8109059d02f637285f3017e18b412386cd05ea15a433a818510021d5c168822d00c2028c05e86d7091611341c786a6830b091c2d880030d1207dc3db8611010a102c0138185036e1a9c2d9844b0dc20b742c245b38816009c123871a8b6316cc2d5c2cb0556049a2ccc40b05a115a612387b70c2215a417a86e70d9a260429887290b5609d4344816d02ea16622d5c2470d9a0b4c165812703d21666445802d0fbd15a612c825d06db145434442f58d9a1edc3088085048e141c33a86f70e02049c27183f905a60a54013825910a20254065420984ce248205fc5f30dca02fc37b86cd0e02049c105867505ea082437087c508ea1dbc14582c1127a2114197859d0e290826380812707f2082c33a85990d9a1094445834307ce0d7c01489eb06260bbc10442f583ea166416982d104b20a5410385310a6e1ca43908879068623f435388bd0dc1082e11e8534841322fc4ab857d06da230205fc5990be61b342e686b90dce15a4370888b05f20e4437b85ab051604b42d986750b6a0b3c14a898300b60ccc05f86890b6216e4105864700f61f343f4866e817f071417a82a7017e08222dfc45d012116e62d888148b6b17cc09682d28b6708f416945ab8be615a437b86cd0b321b843738611010a082c29885370e4216ac344842d06d625b22d8c5310e520be424685a3012a0bd22d5c5f30b3215a437b86cd0c22021410585370e421b8445580908b4b0ce41ef45a38a6e1c8427f85310e5210b4170800e84171ef4105867503ee1f4c344456991fa1b342cc847501221a242b481f7040e16743b7828b0a621ca4373839b0d4e1bdc26484b106aa0f7c1d587f1130e19d22cec449109116660ad81550dc2120c3234589892a137a2c2c259051224bc106456984b2096c3c786468ab30a2420189b48aab006c1c5400f82fa07d41138879020a202c02b81df00ce003a2a8c7e500091506121876c8007000c35b43f980060fe2075c00301d5144600185108a3f000c4a042538006094a28ac00311611416001873889df000c3f3428d80060a3213cc00304f111160018444824f000c09344e7800621ea271c0031289128600186b2885f000c2174031800600c224fc00309dd029600180a48937000c2ce449780061552091c00302450d0e00183428817000c205449580061452153c003054d123e001871e846b000c11a40618006018222cc0030dfd113e13087ec838f099c0e3403d807a180a0cdc563033621da002c003000910de24c82b109c106de21b81b6806b27b401a444791d600d20c2c1850069108e21b8422861710dc18544458fee00d2221c7ef0069107e38b8034883b1d1c01a43dd910a00d20c4c1890069051e21b8146875b1f0c01a43438aa200d2199c8ff00690cc6446803485eb1f0401a4187830e00d2179c2f300690b5624b8034858f127c01a4291893600d213fc48f006909ee20f8034846b10dc2714233888e00d210cc437089d07162228034836310dc2ac418d886e06320c5c4950069016e20e803480b310dc17a401d886e128200dc437031500662218034802f0aa426e4003800600642eb84eb0b9e007402c80170ad20f242c780ef0b6a0b1c00d4017803a00642eb84eb0b9e000c27285810922005c256840511f1005e23780170b65016600e80190bae13ac2e78003077a0eac2c783910661) (ReplayFast.packedGroup 6 0x1b22053c421000901a6138851480630d3447680c100d200c43b2406980620304034865f01161d2a034c07b00621a9c37080690c5a0bf433a86a7072a0e8c2aa86d7014617ca018c0310dc2030405380bd016e19d4067865f0502022c2cb885902d206ec05f84e50dce078c4e78371065e11fc41340cf80d218b40be807b017a17340ad81f501ca1cec3918863135e14c429b84e508be077c394872b09fe089c37e8193020a278a05bc03101d6033c0cd820b055e02dc1f040eb814e08dc11640cf8be600c437080690c5a02f432f80e5019e1a240fb872309ca117437382af01d6023e071808e81d7029c0e48611120e165c485816b01e2052a072c0a7030a02f2018c6e1014e02f401880f50cbe0394135825f0c221a2407582a3121503d611b814681cb03d42f980cf0d120be4034862d017a030435c85cd02b607dc06c87230a6214e429b839710b21cac2808721085a139416d84c10dce0dcc15787bb094216d4244806307ae1c1c308807f1205033e05380690c5a02f4151827105960b3c11b811d01d6197c308815b00fe083c29c85370a021c8446a84e509821b9c07280cf0f5503d60cd82b7041500c63708675006205bc05e84e50dce029c034862d02b602f438081270ffe1a2406c88430e02049c0fa80690c5a05f41648227012a137424480c50dfa007c2c1852900ad00c637080f50062197a07ac0a708a603d2018c5f30cea01a431680bd018208140ad81f5049200c4135807f0ee60832018c0a7039202f430889070062122a0c2c25f0d1209ac2f6417184e20b4c09182a5059503060c281710182184436680a7017a04b40c4865f033603bc0c583a7093e15cc26d41898c22029c121828c830b05c40c2816f82de197a0c2c17101821b340cd8611030a19d40fa80690c5a029c0e480bd120e04b416780ef074e0a5415882c9085e1a2429f80cf096e097c4c54185825a082a0b8c87d0d99030636680c10cbe0e742f9816f817a139437380a70502090c19d40c18d9a21f405e826b018219d44c0839109ca1b5c37385310e5602b4034862d0d7217340b786e102b6222c1cd85a3031105be05380690c5a11e42ce8331139612aa060c0c10b3a029c060847902de12ac3738499024e082a060c0bd04d6021405680690c5a1b840ad8391041e1b5c29885370e561394373888b018212820a3c281043505060938183103e1ed2034c0a7030a066c0b88689028e18440a080690482091c32f85f30aa60e8c29886a70e561134015835f083a12bc3a981a480d30504029805500d2066c05384ef0d4e06a41d185f283530cec09b802703a206a425380728283066c053806908de11fc19784950356091c06187570d4e018421b83f5028106ae42c819d8e020fe2034c0a70356067432f82810482076c0348908833b06ac0ce844d0d4e08cc053819b074617cc12385071002009c33a8295034205d40d885c103ae150c035850f0b1a12b20d5c19b092a067422686a7074617cc3ab85a0833b066c0b880a712b212ac2588491033a125403083f70eae0cbc2f983550eb50676035806f03ae15bc0d24171814e09c42cb81b9112a066a0a3c0a701c6051c16e40eb814e0a1c07581d904a5051e0b786e7014e0a1c0b882cb059e048c0a385f3086e12641d186a7089a12ac2378859014e0fd419785a5033a206a0b8c0a7030a02f40b880a7050e074c01d8495091505c614a80a7050e126c33a81fd017a12dc0a385f30356079409182d30482197c12f824b0a9613ec3b38527015e08920b5c287024603c439a4147814e0a1c3844141872a1b5a064c1eb0319030e22688f6814f029c36680c310f9029e0a3865f014e18441418755028e197c0a080a70c2203240b84141828e197c0b581470cbe029c30882830ea9029e002841b03361b840a3865f000a02f407180c3097a21643a5814103c60dc41d9823907c60d5419f80a709be191c05e826d01c6051c32f877b00a21a2425884b7089a15dc31640a7855e0acc05384ad09b20e2211cc8450d8a273a0f1c36f0e020fe44ef805307ea273c3a280a682830dd41bb87750e6e0514422821d0582087a064c241050620a2061c59703c6032405e864708ca051c32f80c301161b342cb819b028219d411c862d02ae0e4427c86d70a7e062439682c9119508e6122802d089a1f52064c1470cbe030c045888b0d99030e32380bd04ae1b8423281470cbe08e4061836d01920ecc0cd8245017a0cec141861107720dd436643c5826e1cca1b6c59f0aea051c32f80c3048a24fc214433b85a60b2c09b849485cf09bc28a40c9848a02f426280c9096e0db2064c0bd098a12dc1378688818702f4323862d04ae1b842328157018613e429f40c3817a095c0a3865f0486050433a819b097a03240c582e7052a0aa424a8689026e10740fe86a7044a0e6c04a86cd018601bc02d833b09590b9e0cd83ad0193191c31682570dc2055c05e81470cbe090c0a08675033605f428e82c90af214a4165819304de007c34480c903fa1e72164c2950552203c0fe8688856f1c040934257828e197c121816b043908e60cd81470cbe191c05e825904c609b4344861104ae116444a419b891602f20a0c1470cbe08e40cd821d047202f427286e7055e05020cdc0bd0336051c32f8239016e139429a86e6833702f40a3865f04721efc2454147817a)))) (q (q (q (ReplayFast.packedGroup 6 0x103627286d2881309cc07a82ce880f1b4c3eb826b01e21832202c4b70e7d100624a840100c2069426f4401893210dc0cd83ff095a061424e88de87ff11fc23788de87f704ac0308499086e066c0ec886f095a11fc46f43f981c612f409e803f83b600c4116818903361b2c1f28397072a00fc2f783e70d450fce25284da86af11341ab43f18312137a1f7c27105a60b2c09e82a687db106c2c74333872e1b2a160c20b11bd045e477811680a7014c199411781da13ac05a85fb022e0b0436a8391074b1b7c16ac0a3047a04ec06580290816208a160c6ed022e03b427580b50bf608f409d81bb058208b40f182d105560ab4419853307f9045e07680b50bf61abc1ca86df0146209400d823d083e1602076c4eb016a17ec33e82d5091e1bb407686af00360e6c1ca86d50dbe25dc33385a7126103b62fd813b037608b401883ab07da1b5409a861701da0df41fe81170702199c0458243018d0e060be81f502b609ac3918207097e14c439480f70702089a076c5fb027606ec11686d5026a185c17c83a501da15ac333855b03ea056c13582f1040e231c45f43ed827608b41d980ef0cce090c173890905a61a4432783eb84b20bb625b857685ab13ac05a85fb05aa23f4357813b07361b5417682f3845a061448a42ed82de078c02d894c85ab13ac05a85fb0376071409d822d043f00c41d58698817f06ec0e282f3042602fc116833905d9084e09e812b05a902d61ce80b507c506f60f186f4816b02d41d080ad09ca20b408fc6f5083205bc0f1894c816b0e5c1d1839d074202b41f1844509ca176441686df0dda06ec1608225035203b4333815b037a04d40b78617129a01fc135820f0a6214e429b87250e56146c390845d085a12b416d8489092610e403082ef00c60c4c1c583c5003e025408f80b4837b199c056890101ea185c03f826b041e14dc390842d05b62012076c6df058206a411281bb01da277c00240ed876604d40b781b10c2e253407681bd0c9e09b42bb41bd8502242423788e5095a19f4244845b0dfa07542be814d042625d2076c4b3096e12fc348826f11ca0b3c33e8295101e14fc3d784f90a3a0534327821f01da06f2160c1bb063a08e41b08031076604d40f1812b0c2e25340308493095a11bc327826d0aee0b0425b86670d2209bc28f43e389ca1b52060c2f3070a071406043e18e921c2c26643df899208e42368225045d0f5e09a837487a704f416743d182de078c461404983360cba007c049001d0f3e024844e879b012423143cb80921c420bbc04902ed035e02480d68793012428643c580921c1a14bc049052d0f0602488ae877f0124284432180920c821dec04909ed013e024804e874f01242b0436d809213ca1adc04910410c7e0c2822c81cb04f420540bd82560182024c0490d6202f407286c6863b074406cc13d006102fe17983108093012405f84eb0d85012602480d8818306ec11282f300b61e52024c049017e1b0c060818906d9030635a80c1072a1a7a060c0bf01821b1c1cb85eb0116090c09d831b819a0b44122c029092908460dd813b045a078c34c4107848a1f2205ec0bf018101262478048809b078c129800506ea01c41d8808d0422041c06e8061037e2252025c1e3065d01261ad831f063a0c6c026804b009202f434f839500360e144de40bd817e0d6c35e80bd01821b1c2be87af06c21b0c0dd823903c60cbc248886f095e18fc226851d0c490d6e1b083a703760d6c11c43a786c224541b080bf0d86078c19788f906db13943634361830a05bc11c435d83b612521adc1e3088d01c6129807104710d4e0c488f88127024c11742dd82960d3205fc2dd088a02fc32b82850e920d4a16ec445017e0b7432b4357837612c21aac11d0e61036606c865686a71334434834d84160cba1a4c18909b50d1e08e84cc85bb0e841cc85eb0a821ac216ac06105aa12ba164c13b04590b060aa85f6857b056c4c14141848e050215bc23d0b610a36226856884ff091c1e2405580aa049a13dc3ff07bd00c6209803084af10440184253881e00c211cc40d006108b620a8030827304e4018413d827a00c2092c125006104a60948030825704ac018422587d600c210dc3c10061082e1df803083c70ef4018413b827600c20edc36100610766204803083a30d7401841bb86b600c20d8c407006106ae202803083530fc401841a587e600c20cdc3ed006106261f78030830b0d5c018416f879200c20b5c3d10061052e1e78030828f0d4c0184135879a00c2097c12f006104ce099803082470f4c018411d879600c207ac135006103c61d38701024503ae13f87fa81b302fc13d8566819f1d0c46386fc817f02fc06080f5091e1af405e857d0f5e160c3ae815f13aa033c21440bf891e1af405e857d0f5e160c3ae86c701ca1ac407586c309d600c405f84010c7d02fe1a48347023a1824078866d055e02fc312815b0a76036422e8681092e1ffa08ec135079a1c0c454849481e309ac38c874300f601fc31285eb048e04ec1e2849505a103ae24786bd017a1b1c07286b10afa1ebc2c1875d0fb618240758031074217ac3808127041619b40fa80f101eb1e8c31f40f184ce1d32075c70f0f4611744e8863e81cb0e641cd839100621a7c28886b4819f16fc34040c189ca1b0a05fc23b057902f61a38349087102de43484cd08e6) (ReplayFast.packedGroup 6 0x193429ac4f10736190c1ca8645074617841cf82f903120e1400d818906920b1c148846304a608060b7800b83c6254a003c0070016064a03ac20100e914ce0dd84ae8a0b06ec01844d1855e103a25fc4e90c9d11de23b839d073212fa20dc41b0c9111de32184d10c9e141420582ab0a1a13a408e843d08ed146e21e84468a1b139432645058c86141432684d10c9e143428d85e109d2047428fc13b088d146e32184d10c9e1414326850d09d204740dd84c9047222ec28ac2250a230e5c322450d8c7a144411e850c8a2318f416883a30bc213a409d450d87461782284c0f5026a111a282c4d109e1140613a89be89a3190c268864d0a0214944a984eb0a09141e21b843d04ad1416157870107e210f40b784470c8a0e5431e45018c860abc26f819b09a213e6275864c89a31d143dd849109a213dc1fa83930c8913de45d895309e70f5426444d189a20fb2277c7c507aa0f0c4ca44d1833622ea260c1bb047105160a2878c882f06ec20b44bf87220e6c2f0864505aa18f2250c17d1071127e266881d09950f1e14584cd10d2132c1e3886c879f1094320800e86630f0c1b840558146209400d83891046204402a81e9023220ca188c12f026a094a01cc499087a02f424a84d907f100de01c803703fa0f3a05ec311017a0b42188c13d05a108fe22681bb06ae12bc188832508aa1cda0b9c44d02e503ce08b86f280e710b416d8330804f04e40138073019a08fc079822c8937139433243bf81aa03441df4497804e04e4065448b87fa0eac241c40b08ef076c1164141800a05140a044738276103c1fc840a847f1d64116422b827603320c1c4e50d590506115823f0282060c06543cf835e0f3a115c141047e11ca0d0c02d0195060e0d08183013e08ac4008060834308fc0d0814108e7009c2cc446b826a2462231c1390252018222cc1d100c1114e3948878889f048c2664447837608b221ac5e304be17e2217c285048604ec169442b867e0cba20fc275099a024443a87f48827090c12085de81931f54064440f82760b420b3c16703450d4625e825f04d613441a8869087b7049c06640b7816e132a010c15d004105fe0bf846d13b908560dd812f045905fe3ec83c707b5041e083840f0daa05fc10a441183761a6210ac5fb105a0e841ba81bb03c602920bfc5810482252c10a81070bf620b41d083970dbe11340dd884b035205fc27743d7811a0f5a207c76b020f041c36a88ef081e1abc0168399089a042c0dd8798821711340dd831880ab14cc05180550215103e083839b0da9041e49d8106880f0e6c36a811d069d059e0b385808803133412c87b887f70fec37943ff8dda0fee3e2814b0416189a1f6c11d09910f8e08e838789921174215435988ba0d64369871d066d0d6601f865b0daa12f42038337807e196c33886d5019e23344d7433183760c4a099c13300c1085e11b826f127100fe1f6821707c600fc10b805f031617bc27583330312220c47c84e111be0e1c1ac88a3027a095a13bc33103160cdc257848703b612541ee403f807e085c25e805f09ca1b540c5840f09d6104c1c3841d03b61a8c256827703120f2e1ca86ca84ef23e412b833f090d085e13b82170da6017c14284cd071e132c1d5842e842f13a436a405f842e17bc02f86a3072e267436583eb0daa13941e541a9825606a401843eb8376062418e8437017a00c21e5c217133a09da10bc3cb0daa13a410b43cb842e13ac369834584860a1419d42cd889a1faa10bc2770d9e017c35181bb027608b401883ab014a18a41d98243007e190c17382d307d61a12052c44d0d31017e17c83950d96017c33882170c520904208841f014a04ec16882cd0062076c1c342cd83120f8a13bc6d3050a0b02052c4eb00be19c417c83950d96085c31482410da60a143d6405f846e0e5436580a500be1b52052c3450a6a0a1436984eb031204f421b80a484ab11ec0a584c880bf095405684e909ca1b4c14288e501ca017a12ac5ef056e0a1420640d981a603541e5405f846e0b3407a805e807f09dc36980d904aa0a0427584e50daa0fec1588495056604f40ed886f0a0a00fa1fdc2cf07a60fea13ec295092a203c0ed818b095909de49480d981b211f436940d989ca1b5427583ff03360fcc06c840084ab095436a84e504fa1b4a12ac7a5086a09dc2d68254887b04ac09e8060886b25743bd442f88f62622160c4cb099a21a423682c0883f1b4c1428992882b057c4174387892a0f8a10bc18f0036085c10c84150d460e7c3fc85ef02760e1c0d48225083e08b4258814b1311107e0c281db083d0e1e09d83870062094c050818503b6082c20fc06111be124c23684aa882b006c20a42178036085c4a884158da6139436a86a3073e0f660c48384842f085c29886a30cb60e7c1d185ef02760f643218479082a1b54272879b0da510560c4840107f3076c01842178e561ca40be8217044e10ec0cc81fd09121a1400b84d50da9085e39486a3042e196c04a83f88827090c16882cb081e0a1436943f980361a8c1d1839f0bde0e1c12181890daa261c1738684842f1cac394817d042e190c0aa83d90a6e13fc40482ff08790f660aa81f5040e205441782670d0a1b4c1ec860c842f21e414a82170daa120c36983f908230e8c2f743f9881e242c30684eb07f21002207c4eb0275085e4c38685042e)) (q (ReplayFast.packedGroup 6 0x9d42f185e703ee1c8a22cc4cd089f1f1c16e84e90a4a17ea0c0c1810bf6110627482dc83030abc11d8180883f24ac005441b88160b2a1f9c22504a504ae11283b104a604ac06e42dd87e617ec16e87310bc6106c13a85e70f9a002c3e285f502be107c2ef88150a6214dc3908441037608b421e842d085225b416d845d06d612b42f78493066208ba109c1bb038a084a220c2dd0e62178c20f841b04ea179c3e6800b0bbe205429b87210f8a17d40af85e9073617bc1b882db0859107e16e87310bc61f3400587c50bea057c20d82750bce09644ea85370e4210742f4839b0f7217ba20ec8ab06ad106e26682dd85ba11b420d870d0bc5106e09185dd023a16ec1f985fb0bde107416e846d083e177c26580910806106c12c85e70016204c25d81f702aa14c425884490bea08341b580f6883f0b742368357083510760dd841b8bd204741cd85ee87e7106c1f982dd0ffa06ac47c43f3899211ec236832f0336141c23d846d065e066c1f9441b8836132423d846d09460cbc0cd84da883704742f782dd06a61592204c2dd09910f7e3e2820b029625ba1edc255065d0f56438800a878f12c423c800a8447088c1c0c0a70bc5088e24a835f0552194c157865103fa0acc15882951066088c29f85430f5e143c1c084d9095a12bc22e8785089a186c21389b7117d0e0624a831d052a125415482af0ca6194420e81fd0446150c28783930cba0e1426d82ef1219088e111880f02ea0a3430d437989d619921b1c41f0dd509c613882ce8403066c100418d8faa0632181c1a50061029e1d083970cba0e7432d83a30caa0d8c18180a686db06ec1ef4303823a19741b8830307bd029e1c28225014e08ba1b1c3a30caa0e5c32e83a109360fac333434f84ea0d1a19dc8d100150b063b484d6857b23cc329427988da25aa128c6010516229a127c3d5107908fe138800a84230ca41b64201863a16220e1c72d00150516123833a82670a2400540d98aa6110205dc07f0411024e13882890d1d021e31985df0bfa1f44314408184c212ec1c681af01b10146092813280530a2c3b880290d46002c0288081024603d4223408185161dbc367803f0cb6021c04086290f6e2672043c15f085215e4274875d0daa2754078868481030a2c3b786cf09d2267415b835880a31a8c1a186d509d20a2c16040298fb60a2c1cf82c0801700a4321800b113d00a61a7800b8052193427580290c9a13c4014864d010218ec00582a900a218dc13584090bfd0146014864d010218ec154800b04b208140438250805300a43228051012618dc0058259068e13a432784cb0fb6133443485ff078609744a986310c75024e014864501260e5c2f040518722190a014c0290c9a014427840818016099412f80870bfd01460288210805301443218761005217fc00580810c760974049863681030204028800b04b21dbc00186490c320af431b824304f10206040802900a20a54005825908ee18e426588691236254c327829b12be18ea040c2950052014400582590102082c48d84be810322e40054029801609644ad80290bc2002c12c83a1089d00a60968081017600a412381a0805304b4005825908361fa40628029008a040409184e90c9e125416740bb825a1e1c00540818016096404080bb0fd22682040c12d0016096416940518a7617fc00580510c76099412e864d070218da028c5ff028a18dc04080510a2a193a0a2c00b04b209ac32684cd06c6132a040c3db0f1a002c12c877b063a0a9c12781c3037e080428d400b847e143423b8639028a18dc0fa800b0c860e6c31e837913021c6410385ff01020f1c32043798016190c1cc839d0bc204ec1cd863d08ee18e40a286370a621ca41bc8619037608b40a5820b12a622ec34c84ad006a112424480cf0c910de6005864307320e742f0813b073618f411f84770c72091c0018555034108fe00586430c16193c0058643113e002c108c64307320faa040c1450c6e002c321807b010a02042ff83790bc10516005864307360e6431e83910c8a05141f5864e828b14340058145073a190a0a2c5e10127051412187a680170d3c11f863708b2002c2f08243011608ac4f382108017144422c81bb0016193c2778239044a024c28644ef88b206ec005864f023a143222cc23f0c6e0f6e1c084f887af090c045802907b50e0614287310e1a0d8e43483c307ad09de21e8253045a069422c423f8a2a193c11f834f09de192423b8639068609dc49184f709220d8430c88d7135d0d8622684aa84ef1454327834f09de192411f849f08ee18e40fa845d098e1c8c30c837105b6109c2bc875d040e05341b1423f8a2a193c1a784ef0c9a13ac11f81c504ed08fe1a7864d09d614242ff85150c9e0d8432284ef0c9211dc31c8059070208fc30c44ef89de19342758361082d0d8e22683630bc20e841cb83610c891456272864d0a720d3c272864d09d2111c0dd83ed027608e445d85150bc114e6274811c869f0d3c31e43618376002e0c4835306c2002c11c43d788ae254a043c637010e0f5c32140878c6e0e742f080870a71155645b863a8a771f6c32684eb0a1114e6071863711d2258a20dc0870c6e1e34044861908360af623b86390c8610941cc839107360af432280bf0c790c8619085868a6b22ec267434f85f214e429a864d0f8a0d3a29cc39f023a) (ReplayFast.packedGroup 6 0x12540ed8031045a12b44b383ab0855000604884bd00b2017c01080ad02fa088404186970b92028400589c90a621394076813b0ffe1f744f0814f045e07d4103871902b20002057c1bb089212c2050c1f502fa09a429081550ea207bc0f885310a6e1ca439584ff107221e421f819309ca04141e4829705fe0ca2041c1f502fa020c00582690165020e010805f01420e540fa8221015e04ec4e4853109ca03b43ff867f096e097c293807b010621e448b853f06fe142a041c02100be04ec3ff867f0b7a1a4c0be818f052a242c3038083052e018c01980c5012a08bc41c40af80be008411084e501da06ec28f81e302de2522050c17d072a008405683910b8a001c05080af0a4502ce3a88531015f1ca43958839070610fa050c0b302fa0e5402f83910d4606ec2248317003e064c0aa83c68123016402f8021015a02442ea86dd014219941ca86ad0376001c375897307221b4a003c17d0dfa056c2c1875d0a8a14a4003873a81431b7402f802102fa04ec12189090016028437586fd02ae160c1c88529007e064c045801f0455028602f86dd072200fc20b83950d59024602f802102fa02bc05080cf045e21e40b6829501220e5433f813b04ea0b3a067c05f0376008426980cf0276147c018811d0246082c1fe86cb0c1e0464089808506461a1c4c3825d13c9033e02f81bb0042134c09d851f0062047410583e907fa0464089839106461a144c3829b09760b02050c0af09a6017c0be86fd0b0615140b680a10cba194c1c8834f01310286050805f0042033c04c83910121028601080e901e2024605080910d0d03c61c88541013103a632e83950ca9033e0dd811d0116111c11c892d02520ff2057c0af0dbe017c06783ed01620ffa067c45d08ea11f40e186ec815f02bc067847d001611d422e805f072a1cb435487f50416037e0cd84c0819f017c1f680b1019e017c1ef40cf80be0fb4059c3910d9d02c611086fd0afa0e443d7809906b22352057c0a10996017c05080af07be1b62057c259019e1c3432e40a188ba11d423e81c30db1017e0108399072613ac274805f0d961b7436f83450cba028412c80cf12e10286265876f093e117439686d8813300fc32d405f891e13a41cc822101321b3c02f865b0dfa0d6408d857c813313a42758393073e008404c8095014202bc00a82d705e2155c11784eb02fa089c114843b03fa07fc14a85830afa02c429487af02ba064c004842c815f05f421f85830a8a14a41138229107202bc0fe829509be0fd426e80b301be14040f386ad0cca0f5c0ce40b38d1e150432940b186c61a2a04cc4e909d60e7c010817d112210fc2c185450a5202bc1c483f50716006c04c86eb0fea1f440ce84f3099604dc1f38289008d026600d80ad01620264332822304f2137427989d2813308840fa880d013102c600d808b06ee0c1c1218780815f02b437685d90de602642a08666813305f44ab815b000f001c0074021891e0082017c02f00360fac02c402f87b200bc3af4075809e14b2020c16f11c1008603a817d00820e844e48523073a0e8c1cb80970dfa160c2a28021007e1a5432d827d107202bc4ab40219392010403a83a1073a0e8c1cb80970ae214c429180210dba0fb422e847d0385008637e857f0b52160c2a2817d00420e5c1d180990d361ab413e81bb016204d40f1816f0c2a23841a986f302da1a3c0d480b3014e09bc0e0843d00c20b3c0188063052a0fa41e084b309ad02ce03f895681630e8c35681bb088e08e4112843d06e20b6c39b84270926224a04cc11d06e20dd416d807b085a109c39d815708ba029c005828f099d025e37586cf0d521b64032c11d06d9010603a804100ca025c05a83a101e1025e12c80750dfa15f41cb83a1073a029c3d7851d016a002c261803f084e0b6c1bb808d0222099422788810d0e06e444a406589d61bf41d18397014e160c2be85450a0614a405a80f100ca1a4c1f5869680cb1ebc28e800b050202d4275817d00ca08a4113829503fa0b3c0bc89b3087901963d7851d00160a040be8021016a0e741cb84eb09ca02bc05880b3032a064c0a8806503fa05e4154855080cb00440be809709da153427a8099101e0a540ef82a1059e0d6c25b80f500ca142c08880e9076a0d9a13ec021012e0054178855703fe13b4113815102e302cc0c9404180ea063c11082050492010406784e509d61bb4078c3a3072e1aa41f586d8808307d412c825f04d6130c020857111aa02d408880f10d1501063948041101d01d613e85e300ea123c2fa80cf0bf2178c110818f049210d4134826b0bce002c0b885dc80eb01d4117c5430a1e1bf2017c449005d01d613e85e302fa07d41138095101e0a5416e839f09d21be44ce85e90bf6273c26e8491045d000603a800084fb11042fc84eb04fa17d422085f908b2113c27285fa88b31ecc3af84170bdd113e1f5801b07b109f622085f90dfa160c2be85450f5e1474272800b09d617ec13e85ef0f660e6c1f585e884fb0a0422c8477059e1ffc227827c88ef1c0421e445988ba11fc2378427065e0b6c0f18370889f07f42f3444188b21cc41d58951089e11041c785fa88b30a144d5444f8bea06042f282850996117439883ab08fa002c22085fb09b6122439685df124a164a0c0c2dd133a060441d85f48303113c26481810bbe117422c8259050a))) (q (q (ReplayFast.packedGroup 6 0x4ec032806d089a0282036c033020e199c12382d1052a01f4376844b00da14c439485c102ea059a036c247020e199c03686f306a200cc0fa8221040e1c640a6807b0346031c13f81e9022a0a9c15f407d848e0b4414a82d30d5e041c333806d0de60d4401981f50d3a176406c8415040e1c64067806902c2054c03d81110d22031c4c0807d096e025427a85c30a7e15241ca824d0a1603541b340d98d5e0a5412381070cce01b4379835100ca02b401981f50a621ca42a385c3012a0e6c1ca8497018e1b54153807b01121a4408884b7049a03540688077013a0d0428b836680db019401981070cce07d447786ed0276091c16982d104b204cc14a874d0a621ca42e180950342101c35740658fc201941cc86d480cb13ac37983e10266041c1238425073e1abc02ac02d02e500a613380290221011609a8110806700cc31a867d0282083a019c67d008a00cc079813302fe0d1c06c85fa808b00cc27580650de605fc2fd403380aa044401984eb03e100ce1078055022203d40c7823d043e1b54044813500660c44022806d013e0ff41d780fa80ab038c03285fb00aa04ac10f86d4825704ec15b823d020e04ac08d82a305a104ae08e812b049e147c48a405580ca17ec11e8393073e1b7c3578055088504ae08e83ed03f61204238832f037a04ac35783950dbd087e1cd8391074a1aba0cac46b0221041e0838635032a03ca10ec213088d0656142820f032a0b0c36a4195843a0654379421d820e045e08b8634832b0a1426684cb10d211b40ca894c842303d408841c182960702107c0650bf507fe012815b05e907e60dd82cd014a09da0dbc3f707c905b621e816c833f051c11641958732082a0bfc23d026616ac19d411f81e20cba05ac015117d01961d08065016a1bca032c0650cce0d5406c40b580ca199c08380b50c6903661ce86d480cb019412c83510de605fc30b82670329019605683a1073a20b436a811f074202b441683970dbe0e7436a80650de607e4056882d07420e7436a83970dbe030437681bb0352142430b80d90a6214dc3958721022e18d42268357036e12bc22e8061091207ac21484270872053416d82ef033e068a06cc6ed0e32083c06c82090cfa056c0dc823b0c6907e6056882d07420e7436a807f0a12185a0f8c17f0de507be0fa89c7109e00f20efc3bd0799075e078831483ab04ec029840f091611ca0e9c113065d014609a80510459069e16e85f8831b06340d341cd86de1f2a0e4c16f065d01360cd804c808b0724022400b8ab2002a0e5c271001505ce0e481728053072401440278392009a0e1c1c9079d024e049800a8383121400541b987de002a05bc0b7001506d6201800a833b072419241998f46002a0cac79f001505e64aa800a82db1ffc00541698392200a0b1c86f0015057615a800a807700ec0054159836a002a023c1c9008d05460e48486829f075c005412983aa002a08dc1c90525044e237800a81e311fc00540ed82c6002a074c1690015033e143800a81730a04005406b89120002011c02311b901a6034800a808b0dcc116833d00d60112059c0b30c3a11141c98673073e19ac1d085e509d219f422682350e02138a059c3990ce213ac33d848f0cee056c20083930ce60e64338839f0cd602cc275867b078613a433e86bb033902ce2c8839f0cd602cc05c8305073219c4067833112c1033e1cf866b073219c421089df03f2258205cc39f0cd60e6433883930ce60e1405c84e90cfa0fd417240b9873e19ac18983930ce602e429e8335137502e61cc83710ce102ce1cf866b061e111418583990ce20e4c33983a10bca0e2c05c83768123074c005406f83fa24da019c135011208b41b980c5061a01bc019405f83e22102000c05f000202440c483f1052a08bc42340b184c612dc0fe817d101e14fc2a185490b3613fc12584c5039a072c0c84091845e00e4000805f0042024405882430276063c110840f05ce0a544438199012a1c4a058c243027606ec28f8031044a103c34c82e7052a1124479868a8123017c37e857d0f5e008401c8243027610bc484800b081e0b9c28e829511e61a3a01cc0390042017c37e85830afe15142d480910cce13944c386650ca604ec13a834701320e6c32a81bb00620fa41678295131a135a048c6fd0b06151401c805f00020fc414a82a9057900e601c81f5004202b40be82210dfa056c2c1857d0a8a14a43d7880d00ae10b418080068073024401c822f09ca008402f813b03ea05f4110880d044e203c4c38105052a0a7c167800106fa05f412c80930016055442d85310a6e1cac27f843f0322064c03382ff0421024602f81f5000205f40c480911166203a048c1890a86143c3bb40398dda017c11080ed07f50006000805f004204ec0488425007203a43c280a18376028201cc0910042090c02f8039031e02c41c8803f01160874115803306ee076c2188433096102c609d81bb0892028610f851e8123008402f813b0072000404880a101d219840dd851f0dfa00c41d5857d09ca1ebc33380b10a3a05bc005886f1189028604880390dfa017c010813b048624240058395044215f43d7851d09ca03b43548391007e0b440458245045500e6000809100be008432e80390db21bf42be87af0a3a020e09d824300b3242400540398042017c11084e501da04ec12182d10072) (ReplayFast.packedGroup 6 0x1fe400b811d091e245200bc0170066060c1d08254804305bc17440178742005c0c480210ff20f6400d802f012e01c41298495087a0b1c270402f85220d22010c3a107d6005e1d08397002e012436e4017805e02b43af83a101be0e84056875f00420e0401782770562005c24e84bd009a0cbc0a3822d01ea046c078857a805f02b40108381002e1d7c03e83a103c604d40b7811d009a0cbc08d81bb02c50086056875f00fa0e841cb80210562014413b811d0db900861cb80170d0e02b43af807d074200841d981e302de047404f832f0dba096405c83dd096e00bc0fc86d90aee18aa010c07d015a1d7c00b83a104ee0174010819b06ea0ec404680dc8043011c056875f00fa008439b404786e201f2010c397002e1a1c39886dd096e0e84056875f04ee077434b807d09a611441ee80470ce600bc28481bb03f21b64088862b02c60994010857705c60ed41dd8320813f0e5c1d080ad0ebe01f41a386dd00a21cbc31580170d0e12dc1d981e3026a05bc088832f04ca0f7401783d303761b64073857b0aee044a028c397002e1a1c056875f00fa0e8414a849505620abc0e8831d04ee19cc0cd83b302de0cbc1a181f902c602c4315404d872e02b43af807d07420d1c36e80170d0e1a5c2e487dd03ee013414a84950562018c0e8827700a20ecc0b78111065e154c27d80b702c50136056875f074201343808276809b02b43af807d07420d1c1cb80170fba1b7434383b3026a044403f840508ba0f4c0dd857b01cd005e1d080ad05520fc403e875f009a225400b88b5037e09dc04bc1e30391013605683a1072e0aa41f8807d009a0e0411f8273022201fc15483f10ebe0d3c36e804d0702080404b86d911fa00be3af81f9005d025e104815f10c1005e00b889480cb10f41674017802e079c0b4816c809b1d7c2c5826f112a0aa445a8143037e153c13b804d0391011e15d849c801b003402380650ff20b72006c00d041606ec04b82250471025e023806500fa0b72040c1bb038a12c203ec39d06650196006820b008e04ec28f806513720f2c3514047801a082c3e280470a3e1962023c00d04161cc43ed89d68073082c264402388c6139a006c3db08da0fb400682dd00460d5c3fc402385ba00e43a4813304ea0964079811108da0fb438684510ff2029c0dd82f9009200cc16e84bd0b76011c0aa81c7073a14c429b85c50d2a1a142a3872b09fe12ec0fb8023072e02bc256809709121c8c1e28467053a033a023c39d0c5100e623683ed01d61fe2006c3db00b604ec1ed80f30e9204cc13a825908da0fb41938049006600e400681bb035212b42498061008e0f9a006c11108da1c3403e8081113611b4386839b0caa19fc042829b0e3214c43948879001a1064354408188da1c34228865b0b8a1a5434286a303ee19c414d84190d9e036c4ea84670a6214dc2a3872105be020203ec23d0146266a01cc3db0072050411e807d0092075203ec23d027603cc236870d07da01240dd807d013e266a01cc049006611b41f6870d01e604443a4825904ea04cc01c811707360e4431583570d49045e23683ed0c521b2c1ab83950d4500e608380390cb61a1442d8843130d00e601c811702470e4432e4117810a071c29884d508a5041e42a867081f704ec43540f382460a2c4b240eb8376071407540cf84960e340d683be8093033c079847b009203ec283835d09bd03ee079847b019e0d32079c0cf0811039e030843d0605033e24884db08da124406784ac81b30cdc31440cf88da06ac26440cb811a044204ec2850c66027431484e509d600cc065862b019e188c1cb85df0826022c3c1831a819f0a1431984eb09ca00cc06583950c55032e0c4844f071d031e1418110813b0e74142863309d6104c2ef82850c661e0c04e82850c6609bc30f8283022202e41b484d10c3a0294168862b06ca07f425b83b904b216bc3108295092a018c25a80b7896e152c2cf824b049a13140d680d501a2077a052c1890062094c21b81db030a06da04ec4e5006501de0f18314806f0eb4019400d82be02b41cc8391073604ec05286930b7a188c0a082470cd6103c16981f50f7a0a5412c85310a6e21442a38095092e032c153801f0cfe12ec272824d035e1ab403b81030f6e02740888513006e13b4170800c814b0e6409d839b0722057c21283690a3e06ec07780310756029431986210b5e18ac05b814b017e0b5408883150c3a099c228846d03ea1ef425680db041a14c4244846705c20dac07b88c909720e9a05bc12304290286088827301cd0226097811080fb08b44a7803080db02240884057819e0442019c20f006601b437981b500ae1b54019806d0de60e641c886df026604ec03281c11299019610583f28067041c333803304ce044403681f08067019401986ec80cb015c36a806d0de60e641ef403380ae1b54083866700ca18d40aa803303ea081c1cd83990276240402b86d5020e199c0328635073614dc39084ff0a621ca40aa806d0de602b401985d90416052c47a894d001e016a02bc06d0de6019431a80ad0066041c33385d906d2123c376815b00fa00a43a185310a6e1ca427f872101420e7c1c3870b00b6070c0be842d0012015a050c1070cce00cc0328635091e1bb403686f306d201f401487430a6e1c840ad83e280fb01b43798133016d01b608b806580ca)) (q (ReplayFast.packedGroup 6 0x18bc01c800d09d20e4c3fa80a90db204040194039807202841f6839f0d5213a4071c0e70369031e07384aa814300e41968327099613240b180e3001900e601c832f014213cc36740b189d20032050c039065e13241cc814a807300e449183990d9d007600e86eb050a111404f84cb014218bc4928422814300743758731050a132c3fa83c30d9e0eac058867701520e740a285f5035e090c4f44059814208b200ec4e50039009e12180c701f1007600e85f50486079c33b81c50c5e074c0d7813700b213ac0ed802683a700742fa824303a5079e00e85f5048603cc0e9c4eb081d071600e85f5048602a4275813b081e06bc0e1c1db095a0614116401d89ca0072025c257030a12b200ec4eb003a070c16282410c5e08dc33b81af072e1b6405380a903b6095c02584ac80d712c4256806b0389070e00e82370cee090431784e50235059616781d90959046e0a380a989120004072401d89d602a400e8017023600042728489072e1dfa08dc1bb042607142728447030a046a00ec62f09d6007411984e50057039425781db006d00762758017035a11341ab800508aa1f540b2802b034607ac05e801d035d02a633b84e501e608c427580ad0336029c0a180a8816303cc058413185a604c420d41bd82620182018c13b006106d60a381af06be12b201bc1af006d061e05381528083078c020417581ce051a0aac0f3028d033e067803b054e171a040c0810249032e0658174810326a404b4019822a00640404115830a0d5c040813b048e0b440aa8119022905560a0813b048e0b440c2835702aa06ac0ed806103da12ac341823280330614207805d02aa076c03081ed09560034153868f035e06ac09d82d304b219ec3898095091a14fc38281870dd61a0c00c4187801a18cc02d8743010619920aac40f027600340c28031096212b4053848903da01840b081b9004e06dc02d80190dd502860c28031095a0eac0aa80de810300340ee86ac80bb061c207405b80b610940c28081014208640c4823d00ba103a0c4c425043200340c28889036d028617c80a080b7003402d81c881430034356805b80b61b4c0b781e301422382084c6330cf606dc26a89ae81430034471407381ce12b202dc00d06d2016c193832d10e606ec0408425030a01cc0da82ef06ae0282039c1bb089a01cc17780a1814214c4395810880e70034226863302ae06ec050853709fe1c84039839d003e0e442fc81930dba05f416a867a814312b400686330912116c0db81890cca2054050868e836b0ce448e405b83760204006818506ae0e741c885f90dba04ec02d82d511c206dc24488a2810300340c281b50da60e6c04086ac836b00340b781e30695062e11e840e830b062c0c283ab036a04ec282404b89ca012a0dac04b09ca078c00681d2835300340ea418583c6012c006840d030a012e02581b5075606ec0d48030836b06d42518411009506d60da818a81b3036436741a9887a045c0d441b1887a00c2025c04b03ce0cfc351839103861a940d88455094a03ac0de41e78096005c1ca839b0bde1b2c09d80a7006212940ed81af0289074e0e986ac83c3057c43241df814e0e120d8c0a7006506a60d881a90879074e1cd86d2838311742fc86eb02f219ec0ab88ad02fa15c42bc87290a5205c411440218042078c19f81c103a507761ca86dc839300340e441d587361ab20e6c1bb038a12ba0e4c5f9038f0e8c35641c38ff20e6c2f441c1801a115c0a841bf8486103a025c457009506f623181bc80970cfc0254051817201420dec9db006106de31980010cf506d61d58032834308440d041af8256045c03041ad889a14ca085c02d114a073408541a981d605120d2c09d05a5061e09d840b03b600c41d5813b01e6102c15681db0062055416a88251022006c0c385628343031c169419b81e6054a0c5c33f138906260638050830b0034272839d0bf1060e12380f9825a0b4a070c0e101f105fe0e289d881ff00ec07f4175808a0dd2092c06d008a0dca08ac115071101c61298071024a0182009c44d037601840158013063105ce08984ac82db03ac0a3411b81ca12a2071c0e304f50446071811a8087038c02140f981f2044207fc0ff022103f607e8110824b0494088416b82d604420b4c21b022100ee01d8110826304c4088412d825a04420b3c2730221058e145811082c3134c15f401d89a600720aac4d307f900ce26d803282a7137c019414789ba00ca0a2c4e10065050e0d28032826b0a44019412f857200ca095c2b30065045e158803282030fd401940f5855200ca079c2af006503ae24c803281cf124401940e5831600ca06fc4d90065003e0ad800e80bf078402f40c1818202fa06ec0b90585033e0998904802f0e8c00b40b7833600ca058c2370595004e0c287968023004400988390b6d01ee04a807b10a100860de841900420cba057c4b703ee0b62053c189006502960a28032814713ac077839b0d52147c1ce85f4813f13a4272800d0dd5025e0808110811b090c173405d8816076c258405b844a00c2028c23711ca0394165404d801a1ab2023c0e306d20034023800d030501261cc800c808f0e4401986a5031210dc21e80a4805f09a442d401787421fe4023801703c60cbc056875f005e00cc1ec801b00b500be0178182808f15b42af80170ff2109448a402f8742) (q (ReplayFast.packedGroup 6 0xc52032c06700bf08f4079812705a1001e0af81f50e86001c4d785310a6e1c8c39484ff08c21284405810500bd018e027812d015a01cc004801300c60de40af81ef072602cc2c286330dba05f449b85230a6215c44058743039e22b2031c00902c600a42348399013100a60b184bd0012004c0f783990052021c3b18722809f00b41238141089a06343ea80eb084612aa023c163030500ae0a0866a801300340044023804601ec24b40118cf61b7404d8011034d00260278009005602f42078046805700240278247005610f4023c0eb008e01d40a2402b848e00ac03b818506ae006c0ef875e809f013c0314059804a194a008c13d0021013e05381af027a04ac0ed8058808f03ac0d64011848e02aa004c009008e013c0a98011035d013e053804b872e1b72023c009008e012c032861d01e60e8c31181bb009e051407581b080cb004c0278063028a03ac21e85850c360274167404f814e0e5c315404b8012012c0cd8009015a011c009804b014e013c1cb868704c612dc0408576809f004c232821700660e0421e826903c20ecc03b404b8096054c053804f072e19ca027c11b009706bc00880a7035e04f4095804e808f002405680470096018c0a280eb087a066c0324063835e04f41fc404b814e18ac02580710722018c3144071816e10f40ec80eb095a05cc0eb404b816e06bc06f81db07aa05cc18a40478012012c0cd8009009601c405b80a7002e01f402384468097012c0a980ad016e019421e81d9023603ac256817301e2230a032c2d1059e02e4124404b835e012c00881db016e037c1ea81731185012e0d7813d0256019405481db00950196053804f802e06ec02c404982ba0192008c31d002d0026004804900220024009804f0bca03cc04985e3046e01c416840938bbe055c232826910ca02061d9807100ef08b412981bb00eb029c3af404f801204ec027861d00e703cc403404f80220024009804f00e601d40c581bf0ca101d613681570276119406288650766094c053807480e7013c008813b001201dc403807280ef004c0ab813b08ca09a443283b304a6029c0c580758ce6147c1ca866a80e701cc328401180120044024c1a7018a19ea008c009002217940248071887a019e07581548093066c05380b70ebe1ecc0dd85ef045a011e02a8081065d01061088057059d0046041804f0022062c328401182760044020814504a6066c07383d0808304ec05380b705a208f43398055072a230c3358081088d004609d80110082062c338404181de094a008c13b014e0b4411e81068013002400881a70c66004c027805b0152147c0a286ad014e0772008c009002600442ef813b0082090c0d240418b0a186a008c11b035e04f405481c28013004c0048633034e04ec0418665008e012436982cf02b6096404987430a6214dc39484ff10320104033817d00210106038804104a501c605380b70dba0e5435688e102de067a033c135028d01261c881870db9011e02781a68013002405c80830bbe02a4023843d022e05140b280b7013d011e1678049035d002602380090bbe04ec027805500c6051412980e700ed018e02a80b702ea0c5202ac16f063d013e09d812b014a06ba004c01300aa002408d4011844200442e0819103260a640334009852a03d40d78063027a032c13581f503fe00942988537096e02bc394854709fe1c84126824b12fe17042e1881901a6040c09f804f02ee01d42958197036600240514047808e18a430d85df01de0e6c28f8622808f01540098071008e04ec21e85ef01d60e440a280a70be1011e11082cf04b2011c19b80a9005e051435180a70795011e02380a9028a029c091404781de0e6c223804680e3004c14a812b035e04f4065826b135e01c42f780a583b60294053805880e30e441cd80710be203042f440cb8152076c1ea8173009602dc462407181de0e6c02381d10591015602a80cb08260682024c1db07aa05cc024804a80ab088402a80570422032c314861b01de0b3c02b821101ea06bc08b80708197015c10882cf00ae084407a81af022e01c40b4816b0152076c0b9832e80e303fc2b98070818b03cc0c5406780ce01d2007c8f5001d01ce12181a080ab084402b80cb112e0114108806d00aa049411680fd061a01ca058c23d0261029609c83f88147117c21340a1801a199204fc113023d020607381ab02e501ce12980c5014e043a01cc2f7028d00de03680a506e500ce097816c80270204009402f82fe00da00ec10b0a3d004e04f801d007200cc0178357035a06ec0c2845501d6054421e80130286095a019c01d005e0d5c0d68185022603c4075832f087a02dc129402f803a00ac354801b072a02c200ec01d01e6062c2fa83970405007631780390dd60074330867701461b3c01980a90376028442f802f0a6214dc39484ff00e617d40e6817d02e21282039c1bb0a3e078c0c2816f00e60cba050c4ad030a044c0788049047100ce00b85f50cee18bc3c480a9006608b40ed80a08067061425681ab006503e622380168163077c36c402b846600aa052c31f05d502860d78146810300e427586ea80ab01140368080809302dc1974039816203e400e80a10072091c0528133098e0124367847b00aa2452080c0f5028d03e62fa83a10019028601c80a10cee003427483930fea066c08086d88143) (ReplayFast.packedGroup 6 0x48f002a000c002800309ca001c10880010016003400480cf002e0f9c0ea40098016001c0008041006600240c28021006206ec0ea40098022002a003c003000e0016002800d0819001e004800b0002020c00184e5000e02841cd804d0722003c006867b05aa1b72007c0ad000a004c007800d017e1b72003c00309ca0034319801b0351001600381950009005e15381ca800f000c27280050276005c0c7800d00aa001c28f81bb03c6061447084ad006a12240db823d00b9001e002813b002e063c003823d00a6062c00c8482800f0134000800d002e00140038013000602b41b4867b003e00940ff84bb04ba0a6c29883950039007e0008005027601540068017031e004c0e582a703b608b40f181890695001e06e8022800b000c2728007002e000401180b900a2007c33d81c9000a06ec0c2806a803f04744938534800f000c27281c9000e0724000802703760be40d38013002e056c03f8029005607fc01285310a6e07dc12e872b09fe1c841cb86dd018210a4216845d05b612b4244843b087205ec17782f107160c4c2ae8095003e14bc28c8197024207ca015c23f05460122014c1a7000207240138013002e063c102824903720e5c012825d0006004c36e81090181009e099834680471994099811d124e236426740058172001c2238005087a04f40748159012204a407880428043000c08c81ab02c207b4256401d83fa1ca42a380f70b86093403c80d501a213f44c2401b848e04ec00e40178006139400680010c66005c09d8247022a00bc02a825305a208b408c81db00c207a40f280430b2a03b40d184a7029d005e00685f9038e003400081bb06ae06140bc8239044a012a000c0090001001e1088045088d000600980150036008402d8001043a005a000c01b002e001c00a801b00420034319801300b606ec2238239087a000433d8237055605240024001815a0034001822100020e5c24486dd095a089426a81c08043001c011803f0042005c00d4021802a00340d683570042067422a897880470e7400dc015000e004c0d3813b0486006c01f808b00aa0334011805b0a3e0bac1bd402381160bea00dc015001a069c009801b00b6004200dc00d022a004628f81d480131394001400780060054003800d0935001e00184e50012001c00a81a7002602ec1d185370e42057c00686ad0022016c1ce86d3085a0b6c04783728023107400940098006139400a80070012004c02d813b001a147c356839b05e61b4a004c267028203ec123800d0cf604442078295054e0a940118010800f000c272800704a21992003c00309ca004c00380150012069c108818f001a016c22381c680170e740d34009800e0054044818f0026003402d851f0d5a0e6c01b86d2800f001c00a81a7042200341ce86d3008a03e2003c0030026002c0f78009002a003434d86330306001c12381670e9a036c207868f0a62119c14a84bb12da1ca42a385c3049a0ea406b401589d2000a005c12d028208f4319816305a5002633d81630079000e00484eb00120e84001800b002a17e412180b9119d0056001841e8017000c0048013002a002c013801b074217e433280290cf608f403481ff0a6e1c841c9839f11aa1b74356805f08ba0c2441240298cca00a4110818f036e12240be81f507261b7408089370a6207fa00dc0090742005400580090bf200ac31985f9048e0534061801a805700540058665004e004c00180090c66050412380690d1e0bd429b8721005210a41cf845d0d5a00b41468361089a0322013c015001600ac013800880570054001806d025a015c0158057025a0b3a015c1af0076025c195802a8017000c0054015801200e40018198801f021439d82fd12ae14c429b80150e5213fc390800e80730e64369403380ae02c2017c057030500ae001805701ea04ac0d7803b01c100a61cf80e5005e1ab2003c25904d2060c3194003888a001c00180290011001e003800300120e84220400780060024003802989d6009e1d085f8800f000c0138381000600241d08181000e063c00181810051009e00480030026009c01583a10bc500ae1d082670bbe06042f280db073e267422e85e9049e248c22680c7065d009e12883a102c6060401e802b04b6009c2f3402b8ec6036a013c0f502ce00cc1678153021a06f2001c003004e00ac004400380c6009c0048003005713ac00dc39f0d59000e01380090006006c1cf8654803702b400d8065000f00241cf80068037058c0c780ad056e00a2001c0090026009c023839f0036188c32a802b0282000c0af826703ea278406d8399072614c422e86a30d4a1ca4491824f07160cbc04a80e70071011e023839f0c45009e02c80090026009c0278063011a01bc032867b00ce19a2037c7a9015201c40be88ad0ae20e4c275893500de1b72031c243050a018c165404f809e00244be804f00b2027400487310e1a21a4236831507860e64314406784c20edc176406393d206ba02cc063015a019c032805880bf03ac02f405980260be400480070ca20de40be80a902ae0164038c45d03690166214857107320e4c32d865d08d209d449b81fd00b1001e00482670166004c3a180070a621cac05a4067809e018c032861b04ce004c004861d0b0a036c319839908ba0364491824f01c6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2305422 : (runProg 6 (evenMask 217) (s2305422,get4 s2305422 0) p2305422).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1.H3 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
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
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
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
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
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
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h52 h58 h60 h64 h66 h73 h88 h96 h113 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u49 := (R u113 Z2488 113)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u124 := (R u60 Z3052 60)
  have u59 := (R u64 (R u60 (R u44 Z3058 44) 60) 64)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s2305422 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u57 Z1251 57),(R u64 (R u44 Z2447 44) 64),Z3962⟩,⟨Z456,(R u96 Z1537 96),Z2796,Z4054⟩,⟨Z704,(R u44 Z1833 44),Z3337,Z704⟩,⟨Z945,(R u44 Z2174 44),Z3789,Z945⟩⟩,⟨⟨Z155,Z1341,(R u121 (R u113 Z2532 113) 121),Z3985⟩,⟨Z526,(R Z1577 u32 32),Z2858,Z4104⟩,⟨Z769,(R u37 (R Z1888 u5 5) 37),Z3458,Z769⟩,⟨(R Z1017 u88 88),(R u60 (R u44 Z2242 44) 60),Z3877,(R Z1017 u88 88)⟩⟩,⟨⟨Z293,(R u96 Z1431 96),(R Z2645 u123 123),Z4007⟩,⟨Z583,(R u96 Z1633 96),(R u64 Z3172 64),Z4123⟩,⟨(R u65 Z840 65),(R u101 Z1940 101),Z3575,(R u65 Z840 65)⟩,⟨Z1064,Z2359,Z3919,Z1064⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1508,Z2760,Z4028⟩,⟨(R (R Z651 u69 69) u73 73),Z1732,(R (R Z3262 u123 123) u128 128),Z4147⟩,⟨Z884,(R u120 Z2057 120),Z3665,Z884⟩,⟨(R u7 Z1139 7),Z2378,Z3941,(R u7 Z1139 7)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z1311 u28 28) u58 58),Z2470,Z3969⟩,⟨Z479,(R u96 Z1541 96),Z2806,Z4058⟩,⟨(R u71 Z736 71),Z1850,Z3384,(R u71 Z736 71)⟩,⟨Z964,(R (R (R Z2219 u105 105) u108 108) u123 123),Z3825,Z964⟩⟩,⟨⟨Z185,(R (R Z1366 u28 28) u59 59),(R (R (R Z2563 u49 49) u52 52) u58 58),Z3990⟩,⟨(R Z541 u73 73),(R u96 Z1583 96),(R (R u120 Z2906 120) u128 128),Z4108⟩,⟨Z791,(R u101 Z1895 101),Z3515,Z791⟩,⟨(R Z1022 u88 88),(R u37 Z2294 37),Z3883,(R Z1022 u88 88)⟩⟩,⟨⟨(R u7 Z306 7),(R Z1444 u124 124),(R u120 Z2685 120),Z4011⟩,⟨(R Z596 u108 108),(R u96 (R Z1653 u88 88) 96),(R (R (R Z3205 u122 122) u125 125) u128 128),Z4131⟩,⟨(R u113 (R u65 Z853 65) 113),(R u37 (R u7 Z1974 7) 37),Z3591,(R u113 (R u65 Z853 65) 113)⟩,⟨Z1076,Z2366,Z3923,Z1076⟩⟩,⟨⟨(R u71 Z362 71),Z1518,Z2773,Z4034⟩,⟨Z678,Z1755,(R u64 (R u60 Z3270 60) 64),Z4153⟩,⟨Z895,Z2117,Z3706,Z895⟩,⟨(R u71 Z1172 71),Z2382,Z3948,(R u71 Z1172 71)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1326,(R Z2485 u128 128),Z3973⟩,⟨(R (R Z488 u66 66) u73 73),Z1546,(R u120 Z2834 120),Z4064⟩,⟨(R u71 Z745 71),(R Z1865 u108 108),Z3390,(R u71 Z745 71)⟩,⟨(R (R Z992 u28 28) u52 52),(R u60 (R u44 Z2226 44) 60),Z3837,(R (R Z992 u28 28) u52 52)⟩⟩,⟨⟨(R Z189 u66 66),(R (R Z1390 u89 89) u123 123),Z2583,Z3994⟩,⟨(R u44 Z553 44),(R u96 Z1588 96),(R (R u120 (R Z2911 u88 88) 120) u128 128),Z4114⟩,⟨(R u96 Z798 96),(R u37 Z1911 37),Z3563,(R u96 Z798 96)⟩,⟨Z1032,(R (R Z2325 u105 105) u125 125),Z3900,Z1032⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z1496 u89 89) u125 125),Z2700,Z4017⟩,⟨Z602,(R (R u96 (R Z1657 u88 88) 96) u128 128),(R (R Z3209 u122 122) u125 125),Z4135⟩,⟨Z868,(R u101 (R u71 Z2000 71) 101),Z3613,Z868⟩,⟨Z1122,Z2370,Z3928,Z1122⟩⟩,⟨⟨(R u71 Z369 71),(R u96 Z1528 96),Z2784,Z4041⟩,⟨Z689,Z1787,Z3322,Z4161⟩,⟨(R Z913 u66 66),(R (R (R Z2164 u105 105) u108 108) u122 122),Z3775,(R Z913 u66 66)⟩,⟨Z1194,Z2415,Z3952,Z1194⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z1336 u89 89) u122 122),(R u121 (R u113 Z2519 113) 121),Z3980⟩,⟨Z499,Z1565,(R u120 Z2841 120),Z4089⟩,⟨(R u71 Z751 71),(R Z1870 u108 108),Z3433,(R u71 Z751 71)⟩,⟨Z1000,(R u60 (R u44 Z2235 44) 60),Z3873,Z1000⟩⟩,⟨⟨Z264,Z1423,(R (R (R Z2615 u49 49) u52 52) u59 59),Z4000⟩,⟨Z574,Z1594,(R u57 Z3117 57),Z4118⟩,⟨Z802,(R u101 Z1936 101),Z3569,Z802⟩,⟨Z1054,Z2348,Z3906,Z1054⟩⟩,⟨⟨(R u71 Z327 71),Z1500,(R u101 Z2736 101),Z4024⟩,⟨Z628,(R u37 (R u1 Z1677 1) 37),Z3257,Z4141⟩,⟨Z878,(R u120 Z2053 120),Z3645,Z878⟩,⟨(R Z1126 u88 88),Z2374,Z3937,(R Z1126 u88 88)⟩⟩,⟨⟨(R u1 Z402 1),Z1533,(R u120 Z2792 120),Z4045⟩,⟨Z699,Z1818,Z3331,Z699⟩,⟨Z922,(R (R Z2168 u105 105) u122 122),Z3783,Z922⟩,⟨(R u57 Z1244 57),Z2427,Z3958,(R u57 Z1244 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u57 Z1253 57),(R u64 (R u44 Z2454 44) 64),Z3963⟩,⟨Z457,(R u96 Z1538 96),Z2797,Z4055⟩,⟨(R u7 Z716 7),Z1845,Z3339,(R u7 Z716 7)⟩,⟨Z948,(R u44 Z2179 44),Z3792,Z948⟩⟩,⟨⟨Z158,(R (R Z1363 u28 28) u59 59),(R u113 (R Z2537 u97 97) 113),Z3987⟩,⟨Z529,(R u96 Z1580 96),(R u120 Z2886 120),Z4105⟩,⟨(R u96 Z787 96),(R u101 Z1889 101),Z3508,(R u96 Z787 96)⟩,⟨(R Z1018 u88 88),(R u60 (R u44 Z2243 44) 60),Z3879,(R Z1018 u88 88)⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),(R u96 Z1432 96),(R u120 Z2674 120),Z4008⟩,⟨Z593,(R u96 Z1635 96),(R u64 Z3173 64),Z4128⟩,⟨(R u65 Z843 65),(R u101 Z1941 101),Z3577,(R u65 Z843 65)⟩,⟨Z1067,Z2361,Z3920,Z1067⟩⟩,⟨⟨Z334,Z1509,Z2762,Z4029⟩,⟨Z652,Z1734,(R (R Z3263 u123 123) u125 125),Z4148⟩,⟨Z891,Z2059,Z3668,Z891⟩,⟨(R u71 Z1167 71),Z2379,Z3942,(R u71 Z1167 71)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z1312 u28 28) u58 58),Z2476,Z3970⟩,⟨Z482,(R u96 Z1542 96),(R Z2829 u56 56),Z4059⟩,⟨(R u71 Z739 71),Z1854,Z3385,(R u71 Z739 71)⟩,⟨Z966,(R (R (R Z2220 u105 105) u108 108) u123 123),Z3830,Z966⟩⟩,⟨⟨Z186,Z1384,(R (R Z2564 u49 49) u52 52),Z3991⟩,⟨(R Z545 u73 73),(R u96 Z1584 96),(R (R u120 (R Z2907 u88 88) 120) u128 128),Z4109⟩,⟨(R u96 Z794 96),(R u101 Z1896 101),Z3524,(R u96 Z794 96)⟩,⟨Z1023,(R u101 Z2304 101),Z3896,Z1023⟩⟩,⟨⟨(R u7 Z315 7),Z1469,(R u120 Z2686 120),Z4012⟩,⟨(R Z597 u108 108),(R (R u96 (R Z1654 u88 88) 96) u128 128),(R (R (R Z3206 u122 122) u125 125) u128 128),Z4132⟩,⟨(R u113 (R u65 Z856 65) 113),(R u101 (R u71 Z1988 71) 101),Z3593,(R u113 (R u65 Z856 65) 113)⟩,⟨Z1080,Z2367,Z3924,Z1080⟩⟩,⟨⟨(R u71 Z364 71),Z1519,(R u120 Z2780 120),Z4038⟩,⟨Z680,(R (R Z1761 u66 66) u97 97),(R u64 (R u60 Z3276 60) 64),Z4156⟩,⟨Z899,(R u44 Z2119 44),Z3729,Z899⟩,⟨(R u71 Z1174 71),Z2409,Z3949,(R u71 Z1174 71)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z1328,(R (R Z2486 u108 108) u128 128),Z3975⟩,⟨(R (R Z491 u66 66) u73 73),Z1551,(R u120 Z2836 120),Z4079⟩,⟨(R u71 Z746 71),(R Z1866 u108 108),Z3424,(R u71 Z746 71)⟩,⟨(R (R Z994 u28 28) u52 52),(R u60 (R u44 Z2229 44) 60),Z3854,(R (R Z994 u28 28) u52 52)⟩⟩,⟨⟨(R Z190 u66 66),(R (R Z1391 u89 89) u123 123),Z2586,Z3997⟩,⟨(R u44 Z555 44),(R u96 Z1589 96),(R u57 Z2925 57),Z4115⟩,⟨Z799,(R u101 Z1932 101),Z3564,Z799⟩,⟨(R Z1046 u5 5),Z2329,Z3902,(R Z1046 u5 5)⟩⟩,⟨⟨(R u71 Z320 71),(R Z1497 u125 125),(R u37 Z2710 37),Z4018⟩,⟨Z605,(R (R u96 (R Z1658 u88 88) 96) u128 128),Z3211,Z4138⟩,⟨Z873,Z2048,Z3620,Z873⟩,⟨(R Z1123 u88 88),Z2371,Z3930,(R Z1123 u88 88)⟩⟩,⟨⟨(R Z386 u88 88),(R u96 Z1529 96),Z2788,Z4042⟩,⟨Z696,Z1799,Z3323,Z4167⟩,⟨(R Z915 u66 66),(R (R Z2165 u105 105) u108 108),Z3776,(R Z915 u66 66)⟩,⟨(R (R Z1206 u32 32) u56 56),Z2418,Z3953,(R (R Z1206 u32 32) u56 56)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z1337 u89 89) u122 122),(R u121 (R u113 Z2523 113) 121),Z3981⟩,⟨Z503,Z1566,Z2843,Z4099⟩,⟨Z754,(R u37 Z1873 37),Z3437,Z754⟩,⟨Z1005,(R u60 (R u44 Z2237 44) 60),Z3874,Z1005⟩⟩,⟨⟨Z287,(R u96 Z1425 96),(R (R (R Z2616 u49 49) u52 52) u59 59),Z4001⟩,⟨Z575,Z1597,(R u57 Z3118 57),Z4119⟩,⟨(R u96 Z803 96),(R u101 Z1937 101),Z3570,(R u96 Z803 96)⟩,⟨Z1056,Z2349,Z3908,Z1056⟩⟩,⟨⟨(R u71 Z328 71),Z1505,(R u101 Z2742 101),Z4025⟩,⟨Z635,Z1712,(R (R (R Z3258 u123 123) u125 125) u128 128),Z4142⟩,⟨Z879,(R u120 Z2054 120),Z3647,Z879⟩,⟨(R Z1128 u88 88),Z2375,Z3938,(R Z1128 u88 88)⟩⟩,⟨⟨Z440,Z1534,(R u120 Z2793 120),Z4048⟩,⟨Z700,(R u44 Z1820 44),Z3333,Z700⟩,⟨Z924,(R (R Z2169 u108 108) u122 122),Z3784,Z924⟩,⟨(R u57 Z1245 57),Z2430,Z3959,(R u57 Z1245 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z1288,Z2463,Z3964⟩,⟨Z459,(R u96 Z1539 96),Z2799,Z4056⟩,⟨(R u7 Z722 7),Z1847,Z3352,(R u7 Z722 7)⟩,⟨Z952,(R (R (R Z2217 u105 105) u108 108) u123 123),Z3823,Z952⟩⟩,⟨⟨Z163,(R (R Z1364 u28 28) u59 59),Z2541,Z3988⟩,⟨Z538,(R u96 Z1581 96),(R u120 Z2888 120),Z4106⟩,⟨Z788,(R u101 Z1891 101),Z3509,Z788⟩,⟨(R Z1019 u88 88),(R u44 Z2245 44),Z3880,(R Z1019 u88 88)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),Z1434,(R u120 Z2679 120),Z4009⟩,⟨(R Z594 u108 108),(R u96 Z1638 96),(R Z3183 u58 58),Z4129⟩,⟨(R u113 (R u65 Z847 65) 113),Z1957,Z3579,(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1072 u69 69),Z2362,Z3921,(R Z1072 u69 69)⟩⟩,⟨⟨(R u7 Z337 7),Z1510,Z2771,Z4032⟩,⟨Z675,Z1749,(R u64 (R u60 Z3265 60) 64),Z4151⟩,⟨Z892,(R u57 Z2067 57),Z3670,Z892⟩,⟨(R u71 Z1169 71),Z2380,Z3943,(R u71 Z1169 71)⟩⟩⟩,⟨⟨⟨Z61,(R Z1313 u58 58),(R (R Z2482 u108 108) u128 128),Z3971⟩,⟨Z485,Z1543,(R Z2830 u56 56),Z4060⟩,⟨(R u71 Z740 71),Z1857,Z3386,(R u71 Z740 71)⟩,⟨Z969,(R (R Z2222 u105 105) u123 123),Z3833,Z969⟩⟩,⟨⟨Z187,(R Z1388 u89 89),(R (R (R Z2565 u49 49) u52 52) u58 58),Z3992⟩,⟨Z546,(R u96 Z1585 96),(R (R u120 (R Z2909 u88 88) 120) u128 128),Z4112⟩,⟨(R u96 Z796 96),(R u101 Z1901 101),Z3550,(R u96 Z796 96)⟩,⟨Z1025,(R u101 Z2311 101),Z3898,Z1025⟩⟩,⟨⟨(R u7 Z316 7),Z1470,(R u120 Z2692 120),Z4015⟩,⟨(R Z598 u108 108),(R (R u96 Z1655 96) u128 128),(R (R (R Z3207 u122 122) u125 125) u128 128),Z4133⟩,⟨Z864,(R u101 (R u71 Z1997 71) 101),Z3608,Z864⟩,⟨Z1083,Z2368,Z3925,Z1083⟩⟩,⟨⟨(R u71 Z365 71),Z1520,(R u120 Z2781 120),Z4039⟩,⟨Z685,(R (R Z1763 u66 66) u97 97),Z3319,Z4157⟩,⟨Z901,(R u44 Z2132 44),Z3756,Z901⟩,⟨(R u71 Z1175 71),Z2411,Z3950,(R u71 Z1175 71)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z1331,(R (R Z2487 u108 108) u128 128),Z3978⟩,⟨Z493,Z1553,(R u120 Z2837 120),Z4085⟩,⟨(R u71 Z748 71),(R Z1868 u108 108),Z3427,(R u71 Z748 71)⟩,⟨(R (R Z995 u28 28) u52 52),(R u60 (R u44 Z2231 44) 60),Z3861,(R (R Z995 u28 28) u52 52)⟩⟩,⟨⟨Z247,(R (R Z1393 u89 89) u123 123),(R Z2593 u122 122),Z3998⟩,⟨(R Z567 u28 28),Z1590,(R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59),Z4116⟩,⟨(R u96 Z800 96),(R u101 Z1933 101),Z3566,(R u96 Z800 96)⟩,⟨Z1050,Z2339,Z3904,Z1050⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z1498 u89 89) u125 125),(R u101 Z2729 101),Z4022⟩,⟨Z609,(R u37 (R u1 Z1666 1) 37),(R u64 Z3220 64),Z4139⟩,⟨Z875,(R u120 Z2049 120),Z3633,Z875⟩,⟨(R Z1124 u88 88),Z2372,Z3935,(R Z1124 u88 88)⟩⟩,⟨⟨(R u1 Z389 1),(R u96 Z1530 96),(R u120 Z2790 120),Z4043⟩,⟨Z697,(R Z1814 u97 97),Z3327,Z697⟩,⟨Z917,(R (R (R Z2166 u105 105) u108 108) u122 122),Z3778,Z917⟩,⟨(R u57 Z1239 57),Z2420,Z3954,(R u57 Z1239 57)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z1338 u89 89) u122 122),(R u121 (R u113 Z2525 113) 121),Z3982⟩,⟨Z515,Z1569,Z2847,Z4101⟩,⟨Z758,(R u37 Z1879 37),Z3449,Z758⟩,⟨Z1011,(R u60 (R u44 Z2239 44) 60),Z3875,Z1011⟩⟩,⟨⟨Z288,(R u96 Z1426 96),(R (R (R Z2618 u49 49) u52 52) u59 59),Z4005⟩,⟨Z577,Z1598,Z3158,Z4120⟩,⟨(R u96 Z804 96),(R u101 Z1938 101),Z3572,(R u96 Z804 96)⟩,⟨Z1058,Z2356,Z3915,Z1058⟩⟩,⟨⟨(R u71 Z330 71),Z1506,Z2753,Z4026⟩,⟨(R (R Z646 u69 69) u73 73),Z1726,(R (R (R Z3259 u123 123) u125 125) u128 128),Z4145⟩,⟨Z880,Z2055,Z3651,Z880⟩,⟨Z1129,Z2376,Z3939,Z1129⟩⟩,⟨⟨Z446,Z1535,(R u120 Z2794 120),Z4049⟩,⟨Z701,Z1822,Z3334,Z701⟩,⟨Z926,Z2170,Z3786,Z926⟩,⟨(R u57 Z1248 57),Z2434,Z3960,(R u57 Z1248 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z1310 u28 28) u58 58),Z2465,Z3968⟩,⟨Z478,(R u96 Z1540 96),Z2804,Z4057⟩,⟨(R u71 Z733 71),Z1848,Z3353,(R u71 Z733 71)⟩,⟨Z958,(R (R Z2218 u105 105) u108 108),Z3824,Z958⟩⟩,⟨⟨Z184,(R (R Z1365 u28 28) u59 59),(R (R (R Z2562 u49 49) u52 52) u58 58),Z3989⟩,⟨(R Z540 u73 73),(R u96 Z1582 96),(R u120 Z2897 120),Z4107⟩,⟨(R u96 Z790 96),(R u101 Z1892 101),Z3512,(R u96 Z790 96)⟩,⟨(R Z1021 u88 88),Z2276,Z3881,(R Z1021 u88 88)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R u96 Z1437 96),(R u120 Z2680 120),Z4010⟩,⟨(R Z595 u108 108),(R u96 Z1644 96),Z3204,Z4130⟩,⟨(R u65 Z849 65),(R u37 (R u7 Z1971 7) 37),Z3589,(R u65 Z849 65)⟩,⟨(R Z1075 u69 69),Z2365,Z3922,(R Z1075 u69 69)⟩⟩,⟨⟨(R u7 Z340 7),Z1517,Z2772,Z4033⟩,⟨Z676,Z1752,(R u64 Z3267 64),Z4152⟩,⟨Z894,Z2086,Z3699,Z894⟩,⟨(R u71 Z1171 71),Z2381,Z3944,(R u71 Z1171 71)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z1314 u28 28) u58 58),(R (R Z2484 u108 108) u128 128),Z3972⟩,⟨(R (R Z487 u66 66) u73 73),Z1544,(R u120 Z2833 120),Z4063⟩,⟨(R u71 Z742 71),Z1860,Z3388,(R u71 Z742 71)⟩,⟨Z970,(R u44 Z2225 44),Z3835,Z970⟩⟩,⟨⟨(R Z188 u66 66),(R (R Z1389 u89 89) u123 123),(R u113 Z2568 113),Z3993⟩,⟨(R u44 Z550 44),(R u96 Z1586 96),(R (R u120 (R Z2910 u88 88) 120) u128 128),Z4113⟩,⟨Z797,(R u101 (R (R Z1904 u69 69) u97 97) 101),Z3551,Z797⟩,⟨Z1028,(R u101 Z2317 101),Z3899,Z1028⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R (R Z1495 u89 89) u125 125),(R Z2697 u124 124),Z4016⟩,⟨Z599,(R (R u96 (R Z1656 u88 88) 96) u128 128),(R (R Z3208 u125 125) u128 128),Z4134⟩,⟨Z866,(R u101 (R u71 Z1999 71) 101),Z3610,Z866⟩,⟨Z1091,Z2369,Z3926,Z1091⟩⟩,⟨⟨(R u71 Z367 71),(R u96 Z1527 96),(R u120 Z2783 120),Z4040⟩,⟨Z688,Z1765,Z3321,Z4160⟩,⟨(R Z911 u66 66),Z2161,Z3763,(R Z911 u66 66)⟩,⟨Z1183,Z2414,Z3951,Z1183⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z1335 u89 89),(R u121 (R u113 Z2516 113) 121),Z3979⟩,⟨Z496,Z1564,(R u120 Z2839 120),Z4087⟩,⟨(R u71 Z749 71),(R Z1869 u108 108),Z3430,(R u71 Z749 71)⟩,⟨(R (R Z996 u28 28) u52 52),(R u60 (R u44 Z2233 44) 60),Z3868,(R (R Z996 u28 28) u52 52)⟩⟩,⟨⟨Z261,(R u96 Z1421 96),Z2594,Z3999⟩,⟨Z573,Z1592,(R u57 Z3112 57),Z4117⟩,⟨(R u96 Z801 96),(R u101 Z1934 101),Z3568,(R u96 Z801 96)⟩,⟨Z1051,Z2345,Z3905,Z1051⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z1499 u89 89) u125 125),(R u113 (R u101 Z2732 101) 113),Z4023⟩,⟨(R Z621 u5 5),(R u37 (R u1 Z1672 1) 37),(R Z3237 u59 59),Z4140⟩,⟨Z877,(R u120 Z2051 120),Z3644,Z877⟩,⟨(R Z1125 u88 88),Z2373,Z3936,(R Z1125 u88 88)⟩⟩,⟨⟨(R u1 Z398 1),Z1531,(R u120 Z2791 120),Z4044⟩,⟨Z698,(R Z1817 u97 97),Z3328,Z698⟩,⟨Z919,(R (R (R Z2167 u105 105) u108 108) u122 122),Z3780,Z919⟩,⟨(R u57 Z1242 57),Z2424,Z3955,(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨Z141,(R (R Z1339 u89 89) u122 122),(R u121 (R u113 Z2529 113) 121),Z3983⟩,⟨Z525,Z1571,Z2850,Z4103⟩,⟨Z759,(R u37 Z1880 37),Z3456,Z759⟩,⟨Z1016,(R u60 (R u44 Z2240 44) 60),Z3876,Z1016⟩⟩,⟨⟨Z289,Z1428,(R (R Z2619 u52 52) u59 59),Z4006⟩,⟨Z580,Z1605,(R u64 Z3160 64),Z4121⟩,⟨(R u1 Z823 1),(R u101 Z1939 101),Z3574,(R u1 Z823 1)⟩,⟨Z1060,Z2358,Z3916,Z1060⟩⟩,⟨⟨(R u71 Z332 71),Z1507,Z2758,Z4027⟩,⟨(R (R Z647 u69 69) u73 73),Z1728,(R (R (R Z3260 u123 123) u125 125) u128 128),Z4146⟩,⟨Z882,(R u120 Z2056 120),Z3663,Z882⟩,⟨(R u7 Z1137 7),Z2377,Z3940,(R u7 Z1137 7)⟩⟩,⟨⟨Z452,Z1536,(R u120 Z2795 120),Z4053⟩,⟨Z702,(R u44 Z1827 44),Z3335,Z702⟩,⟨Z944,(R u44 Z2172 44),Z3787,Z944⟩,⟨(R u57 Z1250 57),Z2435,Z3961,(R u57 Z1250 57)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2305422 ok2305422)
