import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s1984709 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 12148056213) (lf 70925010329693) (lf 3547567)) (node (lf 954862087049461892) (lf 11953940565911115702276) (lf 7047274597) (lf 3211591)) (node (lf 53328528777233) (lf 14295916691) (lf 13503584177088541573166) (lf 3424627)) (node (lf 129204227498147) (lf 14967087323) (lf 16577781975) (lf 129204227498147))) (node (node (lf 42334217805837) (lf 11584834533905444192282) (lf 6913040483) (lf 3424537)) (node (lf 1261056276323024916) (lf 1477237858288320580) (lf 16040960235) (lf 3375445)) (node (lf 12013854883) (lf 117112149942421) (lf 70926084186193) (lf 3408255)) (node (lf 7449485359) (lf 68725987057693) (lf 17114833147) (lf 7449485359))) (node (node (lf 1543675923) (lf 16980074669) (lf 13134550210374361710628) (lf 3359011)) (node (lf 18143888236565) (lf 14027432133) (lf 68727060930605) (lf 3408225)) (node (lf 125905692565667) (lf 103367511405016791359471638) (lf 974947) (lf 1753174)) (node (lf 7583703085) (lf 123709890863261) (lf 16980599005) (lf 7583703085))) (node (node (lf 3557007381) (lf 11732696719070564040734) (lf 108203214782563847118798886) (lf 3424565)) (node (lf 6375596059) (lf 62128917192721) (lf 139104127590605) (lf 3506535)) (node (lf 10847144912193109418018) (lf 729175) (lf 1728691) (lf 10847144912193109418018)) (node (lf 12148170915) (lf 52232909938719) (lf 70927023841393) (lf 12148170915)))) (node (node (node (lf 10872832132) (lf 11437512784544503578662) (lf 106390194929471084095537232) (lf 3211535)) (node (lf 5838659603) (lf 116561924366468) (lf 7584161893) (lf 3424585)) (node (lf 123705863938193) (lf 46734814781461) (lf 132507192058031) (lf 3449251)) (node (lf 1053937981860438178) (lf 9224371956933029675162) (lf 2023641) (lf 1053937981860438178))) (node (node (lf 1302673) (lf 11585104749883086422042) (lf 6913024035) (lf 3195163)) (node (lf 32437673631771) (lf 181426532859980) (lf 16040943787) (lf 3490133)) (node (lf 3020202019) (lf 121510330671253) (lf 111225898279995991999184944) (lf 125354795368476)) (node (lf 11879702695) (lf 68725718491165) (lf 17114816747) (lf 11879702695))) (node (node (lf 12013707411) (lf 16980025501) (lf 130307497681093) (lf 3408169)) (node (lf 10478164982626875817996) (lf 15906480325) (lf 68726792233005) (lf 3514795)) (node (lf 125906229436549) (lf 122610110881991) (lf 1007699) (lf 1966192)) (node (lf 97318457409680) (lf 139103053652125) (lf 115457138711704186634747998) (lf 97318457409680))) (node (node (lf 5704687637) (lf 140200551833775) (lf 128108608413863) (lf 3359031)) (node (lf 86441664369572614550798358) (lf 132505178579089) (lf 9298240007368016167084) (lf 3244399)) (node (lf 126455515504802) (lf 794713) (lf 8523800663) (lf 126455515504802)) (node (lf 12282388627) (lf 123710025195735) (lf 3162371) (lf 12282388627)))) (node (node (node (lf 9592613182896179609605) (lf 93696104730988573316399126) (lf 106390194929471083827036192) (lf 3326223)) (node (lf 10256777044239291965458) (lf 6912925767) (lf 132506789404901) (lf 3195211)) (node (lf 2617548835) (lf 12544182333624451366932) (lf 1080995317913796782) (lf 3391869)) (node (lf 11068532859376786243596) (lf 53332555816989) (lf 8523849851) (lf 11068532859376786243596))) (node (node (lf 1187857) (lf 12550824107) (lf 15772475619) (lf 3375389)) (node (lf 10404369013426501148690) (lf 15705260236) (lf 62129722712165) (lf 3424599)) (node (lf 3020201989) (lf 990909030104334484) (lf 132507192107241) (lf 126455917625396)) (node (lf 16040452267) (lf 123709890977949) (lf 16846119099) (lf 16040452267))) (node (node (lf 7748434236364146507923) (lf 1564735) (lf 1062977070778040484) (lf 3522857)) (node (lf 14832345243) (lf 8707854109071898083468) (lf 139104127639781) (lf 3424613)) (node (lf 1026919682631049348) (lf 9076770979996205891734) (lf 679987) (lf 139652339056726)) (node (lf 3557187619) (lf 9298167940976408625308) (lf 115457138711701987074490430) (lf 3557187619))) (node (node (lf 117108525670547) (lf 1613893) (lf 9076870068535266394278) (lf 3506487)) (node (lf 12819095703) (lf 1728595) (lf 62129856929895) (lf 3408241)) (node (lf 162734700544036) (lf 15101272277) (lf 7986667575) (lf 162734700544036)) (node (lf 169328347856916) (lf 140202833862815) (lf 3285391) (lf 169328347856916)))) (node (node (node (lf 13221666949) (lf 12819292311) (lf 1013431976714698912) (lf 3227927)) (node (lf 100066162565266) (lf 15436792007) (lf 131957033582820) (lf 3342667)) (node (lf 11476967587) (lf 119311307530437) (lf 70926084202605) (lf 3506557)) (node (lf 15906218149) (lf 53332555767885) (lf 8523833435) (lf 15906218149))) (node (node (lf 11879587985) (lf 12550840493) (lf 1876069) (lf 3522845)) (node (lf 120409073885339) (lf 5167947789) (lf 68727060930661) (lf 3277149)) (node (lf 6778298373) (lf 65427317907527) (lf 1085498367919587504) (lf 138550679928886)) (node (lf 1450033) (lf 123709890928845) (lf 1711438235534573660) (lf 1450033))) (node (node (lf 5704425491) (lf 69823216705583) (lf 1892455) (lf 3506477)) (node (lf 2214846491) (lf 62128917192781) (lf 132507057823949) (lf 3359079)) (node (lf 3691372583) (lf 5973401685) (lf 2023635) (lf 139653412798566)) (node (lf 3691405331) (lf 69825498701911) (lf 1148555360443547838) (lf 3691405331))) (node (node (lf 117110136348821) (lf 5704818693) (lf 9076870067985174806694) (lf 3350935)) (node (lf 2214846493) (lf 6107619411) (lf 69826572574767) (lf 3506545)) (node (lf 32438747504683) (lf 6241869907) (lf 2023607) (lf 32438747504683)) (node (lf 1482931) (lf 1144037465621479582) (lf 3449251) (lf 1482931))))) (node (node (node (node (lf 1204357) (lf 1499191) (lf 53332690051105) (lf 3383707)) (node (lf 954862087519248516) (lf 125908377247941) (lf 7584161895) (lf 3342663)) (node (lf 6509830161) (lf 14698602707) (lf 132507192090855) (lf 3506547)) (node (lf 129205167038635) (lf 14832853203) (lf 16577781943) (lf 129205167038635))) (node (node (lf 9887797121270329483268) (lf 11585104751532957909034) (lf 7181475939) (lf 3473689)) (node (lf 153937533648916) (lf 1477237858288402502) (lf 16846266603) (lf 3391829)) (node (lf 15235113123) (lf 121510599237829) (lf 70926084186161) (lf 3441023)) (node (lf 7449468971) (lf 68725718556749) (lf 16980599019) (lf 7449468971))) (node (node (lf 1812127763) (lf 16980074653) (lf 13134568226422339960868) (lf 3391779)) (node (lf 18143888187405) (lf 15906513101) (lf 62129722466349) (lf 3440993)) (node (lf 125906229436579) (lf 103367511432038939215052822) (lf 974931) (lf 1835104)) (node (lf 7583703057) (lf 139103053717709) (lf 16980484317) (lf 7583703057))) (node (node (lf 5704491029) (lf 105015911309471) (lf 108203214755541699262988326) (lf 3473717)) (node (lf 4228112407) (lf 12396716473473078755344) (lf 139104127590573) (lf 3539303)) (node (lf 127005875298467) (lf 6510288981) (lf 1126035161941164210) (lf 127005875298467)) (node (lf 12148170899) (lf 69825364418591) (lf 70927023841377) (lf 12148170899)))) (node (node (node (lf 1089541) (lf 11437512784544503578646) (lf 106389051217826615441096736) (lf 3244303)) (node (lf 3691241495) (lf 125358017388676) (lf 7584161893) (lf 3457353)) (node (lf 88521290514576) (lf 51132995510293) (lf 140203907735727) (lf 3187075)) (node (lf 1417261) (lf 1810525) (lf 1908953) (lf 1417261))) (node (node (lf 1433745) (lf 94905178124557991190806554) (lf 15504023779) (lf 3244315)) (node (lf 32437539397651) (lf 1794253) (lf 16846250155) (lf 3539285)) (node (lf 3557072931) (lf 990910679573217476) (lf 111225344864161882050265136) (lf 1409068)) (node (lf 16040468655) (lf 105180088500219139439820828) (lf 17114816731) (lf 16040468655))) (node (node (lf 10403111059) (lf 16979959965) (lf 130307766132933) (lf 3424553)) (node (lf 10478164980977407000588) (lf 13758931085) (lf 110016382146554406048989228) (lf 3539297)) (node (lf 810742502000967812) (lf 9076798002144061571270) (lf 1007667) (lf 2064508)) (node (lf 1466419) (lf 8265136760400524181660) (lf 115457138711704186634747966) (lf 1466419))) (node (node (lf 29139004465157) (lf 140200551833759) (lf 131407143526599) (lf 3408183)) (node (lf 10805829783) (lf 132506252353681) (lf 9298240007368015970476) (lf 3285391)) (node (lf 3288653861) (lf 123709622509781) (lf 8523800631) (lf 3288653861)) (node (lf 12550824099) (lf 140202833862875) (lf 3195139) (lf 12550824099)))) (node (node (node (lf 10000375941) (lf 12282388647) (lf 106390194929469984315408416) (lf 3457297)) (node (lf 100615985488019) (lf 179227241136199) (lf 15638257893) (lf 3244363)) (node (lf 2885984291) (lf 12544200348022960848916) (lf 1144046262788374702) (lf 3416479)) (node (lf 11611234469) (lf 68725718605909) (lf 8389615723) (lf 11611234469))) (node (node (lf 3288604689) (lf 16845856939) (lf 15504007331) (lf 3391773)) (node (lf 87421711769747) (lf 1679437) (lf 68727060930667) (lf 3473751)) (node (lf 6778363941) (lf 990910679573102740) (lf 132507192107217) (lf 139650057355316)) (node (lf 12819226791) (lf 139103053766869) (lf 2072701) (lf 12819226791))) (node (node (lf 1220629) (lf 34638576148527) (lf 1044961022799544484) (lf 3309867)) (node (lf 10805813397) (lf 1712209) (lf 130307900350637) (lf 3457381)) (node (lf 1368103) (lf 9076798002144061472918) (lf 13651140118577370775602) (lf 126459138850916)) (node (lf 3557187603) (lf 1826911) (lf 115457101795695841518534718) (lf 3557187603))) (node (node (lf 117110136283283) (lf 6778626117) (lf 8781695141208057757862) (lf 3522871)) (node (lf 14966579351) (lf 5839167571) (lf 69826572574827) (lf 3441009)) (node (lf 162734700625958) (lf 123159866687700) (lf 2089207) (lf 162734700625958)) (node (lf 1387137825643986964) (lf 140202699612375) (lf 3293443) (lf 1387137825643986964)))) (node (node (node (lf 13221798021) (lf 9076653868811560468630) (lf 1013431976446263456) (lf 3277079)) (node (lf 117658348609682) (lf 7047094341) (lf 1925227) (lf 3457357)) (node (lf 12013838499) (lf 119311307530389) (lf 62129856946225) (lf 3539325)) (node (lf 8707655931444491223180) (lf 68725987057749) (lf 8523833403) (lf 8707655931444491223180))) (node (node (lf 14027071633) (lf 12550840477) (lf 55531981545509) (lf 3440927)) (node (lf 981871590655615122) (lf 7315628109) (lf 62129722662989) (lf 3211615)) (node (lf 55528894341157) (lf 65426780905495) (lf 1085498367650955440) (lf 139650191573046)) (node (lf 3288719405) (lf 139103322218709) (lf 1711436586065690716) (lf 3288719405))) (node (node (lf 29139004465171) (lf 69823216705567) (lf 61029808136231) (lf 3309873)) (node (lf 2214846487) (lf 7584096337) (lf 132507057823917) (lf 3408231)) (node (lf 6912598055) (lf 5973401685) (lf 2056419) (lf 6912598055)) (node (lf 3959840803) (lf 53332690001951) (lf 1148555359906676926) (lf 3959840803))) (node (node (lf 117110136283269) (lf 6778560517) (lf 1908841) (lf 3547567)) (node (lf 6509830175) (lf 5839151123) (lf 61030076833839) (lf 3539313)) (node (lf 32438613270563) (lf 6376087635) (lf 17114783975) (lf 32438613270563)) (node (lf 12148170917) (lf 1144037465621446814) (lf 3482023) (lf 12148170917))))) (node (node (node (node (lf 1335429) (lf 34638307581975) (lf 70925010313297) (lf 3244301)) (node (lf 1237015) (lf 117111747289221) (lf 7584161895) (lf 3375433)) (node (lf 10625756950164884652048) (lf 14430134419) (lf 140203907735787) (lf 3539315)) (node (lf 129205167022243) (lf 14967070931) (lf 16577650871) (lf 129205167022243))) (node (node (lf 112710479126669) (lf 11585104751532957909018) (lf 6778806307) (lf 3490073)) (node (lf 153937533730838) (lf 1477237858288402500) (lf 16040943843) (lf 3424597)) (node (lf 8338730055520019054755) (lf 121510599237781) (lf 62129722499121) (lf 3539327)) (node (lf 7449468967) (lf 51132995575837) (lf 16980599003) (lf 7449468967))) (node (node (lf 10134659219) (lf 12148121757) (lf 130307766132963) (lf 3227943)) (node (lf 51129505521685) (lf 14027432077) (lf 68726792429645) (lf 3473761)) (node (lf 125906229502117) (lf 119311441748167) (lf 974899) (lf 1867876)) (node (lf 11216124826914795126800) (lf 121510330736797) (lf 139105000063196) (lf 11216124826914795126800))) (node (node (lf 3556941829) (lf 140200551866551) (lf 108203214782563847118569510) (lf 3506485)) (node (lf 6375596055) (lf 132506252353741) (lf 130307497500845) (lf 3309933)) (node (lf 127005875364007) (lf 6510288981) (lf 2023543) (lf 127005875364007)) (node (lf 12550856883) (lf 12913288357932669026334) (lf 70927023743073) (lf 12550856883)))) (node (node (node (lf 4630683653) (lf 11437512780695877238806) (lf 106390194929471084095537184) (lf 3260687)) (node (lf 5838725143) (lf 125358554259588) (lf 860261) (lf 3490121)) (node (lf 123156108132496) (lf 12544200349672429731908) (lf 140203773485287) (lf 3219847)) (node (lf 59926672416805) (lf 53332555817045) (lf 16510681304) (lf 59926672416805))) (node (node (lf 1433759) (lf 12819325099) (lf 15772459235) (lf 3277083)) (node (lf 50031738724379) (lf 1925325) (lf 9224444023324234498218) (lf 3359063)) (node (lf 6778298403) (lf 990910679573217428) (lf 111225898279995991730552880) (lf 125355869110316)) (node (lf 11745452199) (lf 123709890978005) (lf 17114816699) (lf 11745452199))) (node (node (lf 12013723795) (lf 102266662387868) (lf 128108474179749) (lf 3457321)) (node (lf 10478164982626875768844) (lf 15906611405) (lf 132507057873125) (lf 3375461)) (node (lf 1026919682631049378) (lf 8191327264458147414166) (lf 811091) (lf 2080894)) (node (lf 3691421747) (lf 9298167940976811344028) (lf 115457138711704186634616894) (lf 3691421747))) (node (node (lf 46732801187861) (lf 860289795624386718) (lf 131407143526567) (lf 3424567)) (node (lf 14966595743) (lf 123159329734800) (lf 9298240007367613317292) (lf 3309935)) (node (lf 162730942447652) (lf 14564384981) (lf 7986798679) (lf 162730942447652)) (node (lf 1482805) (lf 140202833862871) (lf 3227907) (lf 1482805)))) (node (node (node (lf 13221601413) (lf 12282388631) (lf 1013431976714764496) (lf 3490065)) (node (lf 118209782145171) (lf 1753287) (lf 16175145191) (lf 3260747)) (node (lf 87650737709102135901454371) (lf 12544200349672429617172) (lf 1144045712696983726) (lf 3441021)) (node (lf 11879686309) (lf 51133398294557) (lf 8389615707) (lf 11879686309))) (node (node (lf 5436088337) (lf 16845856923) (lf 15772442787) (lf 3440925)) (node (lf 102815008792731) (lf 5436448837) (lf 68726792478821) (lf 3490135)) (node (lf 3557072901) (lf 1761367) (lf 132507057856721) (lf 1490998)) (node (lf 16040452263) (lf 121510733455517) (lf 14020102025499227553884) (lf 16040452263))) (node (node (lf 1946329107) (lf 34638576148511) (lf 1062975421309026468) (lf 3326251)) (node (lf 14832345237) (lf 6510223437) (lf 139104127639725) (lf 3506533)) (node (lf 3691307043) (lf 9076798001593970114710) (lf 2056439) (lf 131956697071716)) (node (lf 3959873587) (lf 53332690034775) (lf 1148555360443678942) (lf 3959873587))) (node (node (lf 99516339626117) (lf 5167947781) (lf 9076843046387410583718) (lf 3359035)) (node (lf 14966841503) (lf 6107603027) (lf 69826572574823) (lf 3457393)) (node (lf 162734700625956) (lf 1794139) (lf 2023655) (lf 162734700625956)) (node (lf 1387137825643986964) (lf 140202699579551) (lf 3326211) (lf 1387137825643986964)))) (node (node (node (lf 24740957921293) (lf 1499317) (lf 1013430876934635680) (lf 3375385)) (node (lf 2214780949) (lf 12101532535098593296452) (lf 7449976939) (lf 3490125)) (node (lf 15235063971) (lf 121510330785989) (lf 70926084202577) (lf 3359103)) (node (lf 3288719399) (lf 53332555767837) (lf 8255266875) (lf 3288719399))) (node (node (lf 14027202705) (lf 16980074677) (lf 13134568226422340206660) (lf 3178785)) (node (lf 981886983952621714) (lf 6241755149) (lf 62129722662957) (lf 3244383)) (node (lf 55528357404677) (lf 103367511432038939215151174) (lf 1085497268139327664) (lf 1523770)) (node (lf 7583703087) (lf 123709890928797) (lf 1711438235534458972) (lf 7583703087))) (node (node (lf 46732801122323) (lf 69823216672815) (lf 65427854647335) (lf 3375413)) (node (lf 4228128799) (lf 6510223377) (lf 139104396091597) (lf 3424615)) (node (lf 6912663591) (lf 6510288983) (lf 2056403) (lf 6912663591)) (node (lf 12282405043) (lf 69825498701855) (lf 1148553160883421374) (lf 12282405043))) (node (node (lf 810733704834072708) (lf 46734412128261) (lf 62129454243941) (lf 3178821)) (node (lf 2214830097) (lf 14430150867) (lf 69826438291503) (lf 3359091)) (node (lf 58827831877675) (lf 6376087579) (lf 17114783959) (lf 58827831877675)) (node (lf 1482917) (lf 1144036915530088606) (lf 3514795) (lf 1482917))))) (node (node (node (node (lf 1335443) (lf 11437260579116744491030) (lf 70925010313249) (lf 3162383)) (node (lf 3691175955) (lf 125908377182341) (lf 860263) (lf 3408201)) (node (lf 123705863954589) (lf 1744981) (lf 140203907735783) (lf 3252619)) (node (lf 837765199746654370) (lf 16846151899) (lf 2023657) (lf 837765199746654370))) (node (node (lf 148437157003280) (lf 11585104751532957843482) (lf 7181492323) (lf 3522841)) (node (lf 153937533730836) (lf 745549) (lf 16846282987) (lf 3473749)) (node (lf 1351717) (lf 119311307415701) (lf 111225898279995991999184976) (lf 1277980)) (node (lf 7449600047) (lf 68725718556701) (lf 16980598971) (lf 7449600047))) (node (node (lf 10403094675) (lf 16980025517) (lf 128108474425541) (lf 3375401)) (node (lf 10478164982626875818004) (lf 14832738501) (lf 68726792429613) (lf 3490145)) (node (lf 125905692565637) (lf 119311441748119) (lf 1007715) (lf 1884262)) (node (lf 132503030833297) (lf 139103053717661) (lf 2089087) (lf 132503030833297))) (node (node (lf 5704425477) (lf 140200551866543) (lf 128108608643271) (lf 3522869)) (node (lf 6375858207) (lf 123709085556881) (lf 139104127393965) (lf 3211631)) (node (lf 100067236438178) (lf 729173) (lf 8523800679) (lf 100067236438178)) (node (lf 12282388643) (lf 12913288357382577635358) (lf 70926889525345) (lf 12282388643)))) (node (node (node (lf 4630814725) (lf 11437512784544503480342) (lf 106390194929471084095471648) (lf 3293455)) (node (lf 5838921751) (lf 1630279) (lf 925801) (lf 3539273)) (node (lf 1335331) (lf 12544200349672429731860) (lf 140203773452463) (lf 3375485)) (node (lf 59926403915789) (lf 68725987057755) (lf 2056315) (lf 59926403915789))) (node (node (lf 11678236816) (lf 16845889723) (lf 15369789603) (lf 3326235)) (node (lf 10404368998033204142098) (lf 1925339) (lf 1941613) (lf 3408215)) (node (lf 3557138469) (lf 972894631594852500) (lf 111225898279994892218925104) (lf 1474612)) (node (lf 12819226795) (lf 139103322218715) (lf 16846250171) (lf 12819226795))) (node (node (lf 14161207443) (lf 138550948823196) (lf 1062977070778040516) (lf 3506473)) (node (lf 10805813403) (lf 15906480269) (lf 139104396091627) (lf 3391845)) (node (lf 1026919682161262724) (lf 9076798002144061571222) (lf 811059) (lf 138552827412566)) (node (lf 3959857203) (lf 9298167940976811278492) (lf 115457138711704186097745982) (lf 3959857203))) (node (node (lf 46732801122309) (lf 1144019321196232862) (lf 9076870068535266394310) (lf 3473719)) (node (lf 10671579287) (lf 131955422757008) (lf 1957999) (lf 3375473)) (node (lf 1333122667527847972) (lf 15101272279) (lf 7986798647) (lf 1333122667527847972)) (node (lf 169328347856932) (lf 123710025162911) (lf 3252619) (lf 169328347856932)))) (node (node (node (lf 11074183301) (lf 12819292327) (lf 1013431976714764448) (lf 3211543)) (node (lf 118209782210711) (lf 1884359) (lf 16175145189) (lf 3293515)) (node (lf 11208532131) (lf 121510599237843) (lf 1974385) (lf 3473789)) (node (lf 11611185293) (lf 68725718605853) (lf 8389615675) (lf 11611185293))) (node (node (lf 10035389090458612408332) (lf 9224227823600260169882) (lf 1053968771944571042) (lf 3490077)) (node (lf 120407194837147) (lf 6241755205) (lf 68726792478765) (lf 3539287)) (node (lf 6778429477) (lf 47834326425623) (lf 1085498367919587536) (lf 125356540198966)) (node (lf 16040583343) (lf 139103053766813) (lf 1711438235534573676) (lf 16040583343))) (node (node (lf 3556941843) (lf 69823216705591) (lf 1062977070777794724) (lf 3440941)) (node (lf 8117288054694580748428) (lf 7583965261) (lf 139104396091621) (lf 3539301)) (node (lf 6912532515) (lf 1777753) (lf 2023651) (lf 138553766936676)) (node (lf 3691405347) (lf 69825498701915) (lf 1148555360443678910) (lf 3691405347))) (node (node (lf 117108525670533) (lf 6778691653) (lf 9076870068535266164902) (lf 3326271)) (node (lf 1318945) (lf 5704933395) (lf 62129856897071) (lf 3482023)) (node (lf 25841543503907) (lf 6376104027) (lf 2023639) (lf 25841543503907)) (node (lf 169328347742228) (lf 1008928926708973726) (lf 3350935) (lf 169328347742228)))) (node (node (node (lf 24740957888517) (lf 1491124) (lf 1859683) (lf 3408153)) (node (lf 153933775552532) (lf 1477237857751449668) (lf 7449960491) (lf 3178833)) (node (lf 11476983971) (lf 121510330785941) (lf 70926084202545) (lf 3383707)) (node (lf 4228259887) (lf 68725987057741) (lf 8255135803) (lf 4228259887))) (node (node (lf 1204243) (lf 12550774941) (lf 13134568226422340206628) (lf 3244321)) (node (lf 1286173) (lf 100344827939109294114897932) (lf 68727060930637) (lf 3318163)) (node (lf 55528894275589) (lf 103367511432038939215151126) (lf 1007735) (lf 1736788)) (node (lf 3288702993) (lf 139103322218701) (lf 16980599021) (lf 3288702993))) (node (node (lf 1946329093) (lf 69823216672799) (lf 108203214782563847118798918) (lf 3391797)) (node (lf 2080595991) (lf 7583965201) (lf 139104396091565) (lf 3457383)) (node (lf 56628540137507) (lf 6510288983) (lf 1859795) (lf 56628540137507)) (node (lf 12550840499) (lf 69825364451415) (lf 9408965512754617893054) (lf 12550840499))) (node (node (lf 954862087519248530) (lf 55531042021381) (lf 7047274597) (lf 3227973)) (node (lf 6509830173) (lf 14698586323) (lf 13503521126143666995246) (lf 3391859)) (node (lf 10994736874783114616866) (lf 8255135771) (lf 17114783927) (lf 10994736874783114616866)) (node (lf 1482901) (lf 1843297) (lf 3522821) (lf 1482901))))))
set_option maxRecDepth 524288 in
private def p1984709 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x194230ac7090c291a2638486888c271c4c309460b8e26182a307c6c90c1d181e36486068d2f1b2435a468d8d921a3215fc6f7057d00de37b80368d171bdc37a46438dee1b7a320c6f70d15045638f81148aa71c0c2a9463b8e0a154a30ac7010aa5184e37f8552857f1a6c15f460f8d3a0afa154c6970551045632081148c17190c08a40e98c7603a201bc613006d181e30a8036804f183c01345ff8c0e009a2f9c60b004d00462ff8010800317cc00045f58bea0002441c56d110521061b18840915f0d6c457484587722112400c1d5100122460d8889091671084230485f90be16e2458c3ed082d22be179808f067d1836306802686a70e9c1a948ad83a6074409a85ee8bd717ac00048ab84ee0a8233ac71f0ce922a62a781f28f331c7c3cc4691830204922f6c0af000217b431544ff855213fc348870d0dcd1f463e881f090ab21542dc48a789b6115a1f1c3e3114b0f7c3e0430986120c32451c3d3081118f601386070e1618f244ac50d0bad0d4e0368894869b0d342ac83528dd716442dc460d8dd61832407c507101e2212396c1370e5922860e68822913f16442e646d98e3e1b62184c54d0612110244ec2f3061d19862c8866091370e0c1c0834a8bbb07343cb426b84d209ac01745db8bba15542ed489985e60d021e8c2db0a5d0f361e882ab0799225e2a2854310f5225633081f0901310ac44246618cc220242dc4893810a0f4c1a7489189520622447c1cf03e9223617c83d50679222e2c885e30b9917a638585e9000119fe383867e9113023c0514887810e028a442c57b0a0e11ba441c48305220a7419e888182a21a1243fc55509ba171243ec77d0c8d21ee0f888798f360c3a43bc59710eb0e842dc46998d320aa2439c1f10cbe027a438c5750eb121be053865f03e121b60e6820c90d70b7415148698d86104a433c54b0a9e16ec432c6d3087d218e21384290ec921861cd830e90bf1524187485d8116021c302485b839a07ca41dc277107521660f987d18aa20c3a326c7d10c99215e2dd885590060c3a429c7af0a5d214604785710415213e1488462909b03fc20947db8b6a1b4e3ed86d28d270da4349483186d220c2313c4b90b6d188638486208c03180431346098c12009a425c75f0d0d212632f80a6908f1dd40fa48458aba1074160832a8bf717ec326464b8e12192a421c49108a1210603188308d270b6c209426f8d260aa2015c02b04dd20fe2d0874c8f3b193437b86228d471e74351483d8d9e192241dc421087920e613b8489088520de220854d062120ce1b28832906b09dc3e6483384ee0c52418c0ff014d20be1b380a6905b01a418846b98506115234ac6b90be30aa42f886949057056412982088c4b1b2431243af8ab610b41d785c48bf3198433185f90bf61c5436988298b76151c21f4827839e1e5a412c48f05b60a8a411c56f02ba0822410c1370885207e21f85470b6d02ee2b1823705fe03bc05d481d82ba121c0b8481b8766205240cc3bb06e20cca356c06903ed054638f86ac829b05340028150902f0a0c195481585fe0cc2281c503086211ba1f4c3e906060d2a409c2ff06551c7638e871f0cb92046216844e901f156c2eb480d8b2216da405c1cf03ea1e142db48098e121c522e8c06906ce07c42a883108b9f174429f85ce900f166c11148058eea07ba401c7150d4b1c2435248018ad6095c10547ff8a9616e23fec4f50a4d18de34882a88bfb17f431b47fb8e8a135c3a447f987da15f42ec47f784ae1d323fac3d90b991fce2d187f18b4a0ac23f7c7ab0e1d1fb63cd83108fd715cc2c647e98856113a319c7130c651f9e20a841d01da042a3f2c2c9058e17123f1c5a10b891f862d682368fbf164426385b68fbb165c2dc42998aea15dc14c47db8dee1c5a3ecc66703e51f5e0f987d58eea11023e9c6d30dee1a9a3e8c5fb0cc518e630086388d9f1c4c36747cf85fe0cb23e6c2f306211f2e2be834e8c2f185c314c70d0c511f2633087090cad1b4638486d08f8f15d4249858c8f8b1dec32347c3885e114a334c6690e3e18723e0c0270552182438686908f7f0bf4138832e8f7b157c18c84528f770ef419647b9892e16323dbc3710f6b0eec19646c78d921b1a3d9c40d0e231c4438986c08f630bf41a847af8f021bc23d6c7ab0ddd1b7638486dc8ce7180433947ab8e3e1c723d4c5a70ac51b6636c84608f4f03bc02580988c07180c356833e8cdb1c8c384866c8d631c8c38486b08f4b0bfc2b147a382ba1182333c6010ccd1e8617e834a8f3f028c32fc65f0f3b1c4c30f46fd8aa616e437e871f0e1d1e6e35486648f331bf42a946838ade11842a7820c8c231a0c2fbc0270bee18423cbc12f03dd1e5609d81ee8f1f125c3c7479384e20c423c8c4db028a11423c7c4db08a11e3609b81ee8f17073c3c4c5bb0f0f07c43c2c7610e291aa62fe86a88f07073c0f847818e261c42175c2eb08311dfe366877d8e3e1b623bdc71f0cd11de606680c7003e02ac05486058002009c2f5870d0c11008e06680c7004602ac30285ef800217b62f785ec8eef10fc3bac6630ee71bdc3694771839a07c23b7c3b30edb0f0c158476b84ca09323b4c7130d450ebe1d783bf05611d9e014802b04d91d9600082a90bda1c1c3494763877617123b0c5f90cc11d7e389865e8ebb0424083802e8eb715c4047835f0681) (ReplayFast.packedGroup 6 0x23743368850925f0e6c16d85b5054a1a2438a492d82d61182495c36510c124a60ea8257104619b446c479188561e42493c2f70621249606d80e50819248e0ce81c4924306940d0816e923f036c0514837884610f2415c1d5105509560ea808b04a91b962a684628cb709bc21285ee84ff1b3c3b4827f027220da0e2c0270cb60712265c4cb05521b92486c2f506191a5607d808b01490eae34a83aa84a7109448642098412094c105491d885e115248dc13902e9095612a820a9233135c2e24917856213743a4491581fa029a489c1cf0fc1244612885d6921f097c12e8608921b04b421f41018202104a484c00f02e9241e18782b70621181e08186068c7b18f4082460783860b8430347ad8b360f743d649058b36096427c85ca815302a43a5490389ea159c2e448ed8962108c21f47f185ea0e3418747ad84b6173205ec7ad0a5102a639f80a911da241448187f1017923fe22086d70daa199c35481f30aa220b23f8c0690e7a1cac3a48827025e125c3328663120e1d1205ec90303da1cac05e812f0d5a198c3b986650d5201a447f8744817b1d2426b85c5049a156c2d185a508a2113c3f8801b05960b040a585370a7a001c0d581c9010200a405e80d6920701a44818909092e1d22482c9050e56242e09781c111821ab2482c06912062414484c73d0e8a073c09b87e10cca198c483c6a90ee623fa482c47b00d2124c27185c5049615742aa883f0e7a1c9c3a38297039e0d9c07087e10e861994333862511ce028c3a0808506de0d42481c06912061cd439e87450af2073c09b858d0fc20d5c33286630d521dcc462490380d2138c2e2824b0ab6155439e8727089e16340e7827106ae1f8433286a9062a20b41ce82f30e8624061b7874091ff0d9c46248fd8d5a197c417473b8ae615e439d472d825e1cb247dc2e50a7923e63268174812f025c1a848f78842120421f48ef80c60e74477884091eb0a8422088f38d9e1a1a478c6d7088123be30f8769106523b605488e90e5d23ae3b9843e91d3087439a48e789ea0a442b682f30d1e1adc37182a305420cf41a0845f05ae09e41ef808910c52396099843e91c70cfc0a8861c812f025c1fc834a91c30d94031839d061d237e0e0872a91bb166c3fa48db8856124c22848d98b36233a46bc46f08ea06d428948d584e21102358c5c90d620cf2469c38d07321a62468c271051e0a723fac5690fe9233e2b384f50b9502a6054874a919b19c431280a29193120446448cb8d121bca464c42108c5231e0a98170918b123413b8836918704742b148c18cc617ec45c422b804e1834329862d02fe02bc11548bf87ae0f743e048bd8206029a054c8b7015104560bd8429022922ee09788b9891e05d245bc1ed0406087a45ac2f7061d21a60f9820590960a92054c8690e7e1cac3978249040a0d9c05448af84ee123422148ab84921c9a438c6510d1d21a6123872e901715ac0ac84f9041219b42e547e180d207c201bc2dd006d1f162ad85d48ef31904311470b810a200235ec48d1155038607f839d06ca0384420466990461f140b7463384ae15ac0ea880104a60822308c3691049094e0ac8610840b1cf4393874b00c60d5c10282528537214433c825107a61762129c3570e820dbc3a180ff073a018c418861d0c3e188c310877b0cea18cc3b485fb0d86033418a8413003a0a6c074877904a61c2a308c15510b917d60518669100114d613c831481531cf4393874b00c602a4102c08f040a18740514205811e15c40ea877b02a22144400820d0cf2094441f815d07a605e42b9887082f317643a640e185b6188443440a980c616742c6847b015203fc07c80fd0e86107416980e101461874311877b0d16200441f85c5095e14d43a481c10a5d0386169847b02f2038412b8205107e171425785350e9207040b983e78a5e0bbe32586f282f3191c34280e9054a09e442e8159037605ca070c1d500c61dec33a870b10460e94151868f0d0e19443b480e902f2007c13c8131002102a62ce858d08f6018c053861d0c3e188c310877b0cea18cc3b485fb0d8602a43a1839d0826103418a80c705ba038413c80ab015a03a4177880107ce17bc35e42ef90ba094c0bc40e982aa04a40b840a980c6029c31186410c3a19d43bd862108f6075420e841705a60f4c15182a504f21844400883f0b8a14d416182ef006202a412a8253074a15bc0ae820c815317d405480e88c2317ec04585f504a608140b98171037e04a442e45f583aa1c2c411864105460e940df801d006d16762bb8740874b1844149437f892610ac164c45308a20b241444179810e018c0ea85f510ba05e4110822306fe15242ce830f074a1a62394c5750e3f12542c64713826605d2386c56b04111c2e0ea815902f2082429f82228e1315ec286846e8e0f157419647058a1a10c425646b5839a1ad40f8875f0cd51c0e2d883888b030d341a78581052d1c0621685628dff079413287e08def07440e985ee8deb0b2c19846df859a0b2419846c98aba0cba35fc1370e511ad60e6820a8d3b0734104447388e6155c23b469b83060ac233dc597101519e62b888ae8beb19e42fa46778cf219da32ac6790ca918be33c862e85531afc15440278d7e009a000c6bf0001191638386448c331c1c30c46378e1a18da2f5c70d0bd517fe38585fe802319ec00846518cf6)) (q (ReplayFast.packedGroup 6 0x22ac4f742dd86d20b7247ec57111f9262e2b789c892f315ac4bc494b8bc2252a49ac56d131516162af89fa8423166c10844778af611da248c4911269025e2c28096935f06f44d7480f8af6203a08ac1db022920ee23f883a908710ac42149cb89ae272a382c5a90e091c26218870893fb047c0b4499390a219ce339863a8c9b19340f748e38ca205ba3bcc14911c6113a16ec2dd02060a8c3bc80a4931b179c2de4975811e0d7c4ba429d85b6120c14e475982ba26323a8c3ad07720ac209fc27b027e110239dc5730aea1d6439d815d0aee1d444c6c4870c85262e0a8877d13160d0227cc48905b60da42f28591097216d44d287150e2e1c641ee86890d161b1c293841309e613e4081898c91a30db417e899311a20caa4c9c57906da0bf435d809713260caa3c9c41f0a9a1e4c2294995885611bc46b82ad094226524fdc32b065a006402280088feb04ec25e89e28d63120c27a85e50d611fbe2c887350e56095c3ef87ef0fe9213e23f8421109d27e6139827b0ec927de2c885e30b9127d636686d102a21c541a185bb080216da3bfc77f08bd27ce2d682650bad1a5e2f387428aa70d0434b855293e30bcc1d3806310ad27be397872703ea04ec4f6c24b0e550f2e15683ca908f12f409d884713c51b961b482db0bce1b92499c5bb0e2a1a94368893293d70d242ea49e9878a0ed415849e7865e0cb4163828a8dcb03fc1d084130e2216f2077c6e50681012e02580ee87970abc1e549e587ba17324f1c42108fa10fa336c4b90b22278a108c569011e095c108866d0fe9278e2da856709ea1c3c3be89e28423075412b821093c7108423e846081df03bc04d49e180ca029a3dac36b0f69277e1d3889c93bb000c003814e90eb164443a46dd8ebe1e040f7854b0b751ac6148856906ba0f6436e85470a9a1ac24edc2fd06d60eec4ae49d986d2029a4ebc13703a6015c0f949d58b2612d42db49d385b6102232dc4230cb5274627a846093770e5c4dd48a986560cb41388053115211023eac32d0656014c13887d503ed273e32285f2939b06840ce846080b7016c0f849cb89221fa23c8c4910f21202624888089393208c0ae854f08c1238e14482ad03551aee17e836d065918162c984b70b6d0f6e07d83db11c602921f2c6bb07c905660ac81550c0926d6079809892bf07c44da85b891e7179c47946b3824e114a321c56f011e0d841488643068215442a6820d12be118a321c56f0d6e1acc3398643041a153c23149c78ae6125423b49c587da0d2c1a6855d060a026407885d8910b07840f180088eb70bcc3ad44778a0e203c44284770866270e0d9816687f30bf41b6857712ce1ec44cc80f3065a0e041fc49c180f21eea4dfc05900ce17aa465c52f11960a9205ec8cf09ea02f24dec559065d26ee2ca85b8937316e42db82bb071e09ba440c88106850f561ed83d50f8126de0e08852936b014c1c5832c936718242f985eb0dee015c0f8485390a616f243cc06910f21c6c38a86670d4a1f4243cc0690ffe16e43f0854910f126c62f0880c935f121427b852c935b12cc2c985b6935713e427987c0915b07dc45681f08f671ecc2dc408385b6120c04149a987160caa4d3c48305220a8a4d2c5b50e2210224d1c0530659268624e85008f87125c3e1499f84e210f24cec1e70b06058c10d499b85b610424ccc351069603cc0228098932f0a44232499591b6260e4c1844e93270064155828a93230bcc19e498f85fa0caa3ecc68f00a61f624c6c3d9117e0e94139829c9317153422f49898862158a47ec08f06be21442a8833e8a2b01a447e41ab892e113c160853d0a6e06ac28a498780c220c24c2c13711ed260e00d828893030a4422f47fd85b6123c296478d897a14a2391c1cd0f191b7622f86e10dba1a5c391833d0a922512041c5e50ff901fe03f800301052336466820c92ff124c35147ed891a09dc3f647d38fa60c324bec65111711fb61b380690fd925ee3cc865c92f312140ae84f5041a257c23049778ae616842b1497581fe02824b9c48d0f3b05d43ce80a48d8b190436249718282051c004496f810a0f4c2c0496d8ac20cb24b5c83f1231185630a871492d31e6c0f849678aee0db43d0496584ee123441987d30885258e0d6896292632144498867892c7047c0c448ff8b1a125414b489381e202622e8c75f0ed217423f6c1371126153c2a687ed03e5224e09b88fe881b07cc33286250d8e0284449840c92c303ac04c495f8c8619ba4aec32b12b70cb44acc0190515255e1dc895585ca10724a9c3ad07d6105a4a8c6c9058e1c1a1f0c34106860bec2f783e0929f079c0f4800887c309bc1f085f283b30234044860483af075c0ec85ea929b0fb43d0492f8abe0cba479c2db06ce12e449782770a8e10f447982a4929720343d7c7af0a51188631086c29293121c148856d05420a8c13882d3089e14dc20f84ef08bd251e39984c70ee61c5c2db49359012141c49a49458ad20f642e449438b6e1ebc2934941897204dc2db878503dd24fe243856f02ba2074074820d02e604c449ec1bf10b91cce26388e48e6315a42b6873310121cc249dc57508ea11bc49cc1b502cd1a8e2bb836f0b190c4618886a3014524de0a288a6926b0d242ed4933887a153418649318d2e19c23e6c35b0f9922761ad889c925f0d9425c848b04ee24ba46ec25703aa) (ReplayFast.packedGroup 6 0x20b4138844f08a6049c33185fb08721d2c27187fb11be22e2206c0f30e7d0cee2838470842707b410f80f30e7e20f42a280f30e7e1f8433286a90c4a01a438f85650f8e0a5c4758213105e185c3a180f7080e03fc1c5839b01521c9c10cc2430e95084e1f6834b069a157410c87f881e71c7c2a0854501e6162c1b6829511d6084c3a2848d026e07bc33185fb0ee605c421f815308e6141c19d84b90e910cee38f80f306da23ac2c5829504261d1424681370a8a07bc33185fb02e2054c23985070ee6193422c86bf0e921d5c19d80ff0e59084e1b688eb052a0dc42c583570aca10ac404846f09de084c29f87430e92179c16d848f128612bc425421386da23ac2b2858b052a10ac23a88090e120dc41ab82130d6624ec2d08121022e1ef42b142138aca084c3a187490e960b6c24785a110961e9419cc4e1056103ce19c88eb05fa000c4ca847b0e3e15042a285650b0a03cc3a48497052e0d2c1f687430e8a0da409b840d03de014c331832f0ee62352079c8eb05fa000c4ca847b0e3e15042a2856501e614c439b813703de198c3b9844104e20cbc14b89988a631594475874b0e92168429840f3852e03ca39bc7530ade1cda2c2c003132a145c19c849911d60bf400189950e3e159414b87b1069602141e983ed01e60bf43a1869705b60da44af861f0d82028c3ed840881e70bf41a583f30f6203cc2c2899901320cbc02684470506158c2d482b08b0b08543a58977085a10bc3b6858491d71d042b687468673000c4ca84950e920ce40018995092611ec3a287578a82151409b81ef0c9a198c29188ea8673000c4ca849308b211ec38f853f0a8a1d144a08137067215140f786630ee61afe2a087430e8a1d2c21f85a1095e1d8a19dc74b0e4e092c46f433986d20b6c2a2872d020603ec07f86bf03de193433281bd0c4a1a343638825054a0e94138833b0672028c204805307160cca396c3690a8a21bc03086bf03de193433281c3037a189434686c7014a20944cd833b01ca0e9235fc1370e5a1afc12587568fb7014c3ed495f8a7e15143af878112bd14c614b85310f6208642eb480f901e141c10b84728a6326542d085050a62171447f876c93470bf44f7835092b3157c18e845492470ccc468c44b0b891f6e1c586ba895726d41a54125895604923bbc77703dd1f6639a856f0e8d1d3e39a85710e811ce61db82b08e3f000c3a646b38e7215c43a7466186560064196465f86560cb43f289588c2f150c1b38a04838b028c05380db00660712206c48d0a8215140f986650cc618942fd8773117a028c053817502e21ccc06d892285c3018432f883080070b8400185690ace15943a387410e920db438f402b8cc207ba001c56905c2268c00185e10a8214fc3a08745026e122c30b84b900a610fc3ed86ba80070b842b485670e8e000c3a086b30e91000e17089a3081a15940f685c70ad615a42b387470e6a1d043a5874305fa0db41dd832b000600aa206c5650b8e15ac2b482e105b60da42f283ff13461d542a287350e821d143a582fd06da04dc3ec838b078e1c9c03080ff08191f662a288d10fb21aea425c545089e11441388127054a212c0f749db8c4a20c24d1c5670e8e0b842b48741112f0db43e34845895e236a30bc5410a8a04dc24584b90eee07ca170c6170ad2159c2e387470e821cfc170883d8fda1d12170c49305c21e6e351874285c3124c215873f00d2145c2a1854506ca23cc14788250d1e1a1c333876905c1185e2b485670a8615143a387410e7e1d2441e835706de1d0c3f687450c2e1d2c4e58271105a1e6c3f0461780d2185a41ec7290e911f9e3e387448c2f0e6c44b4581891610fa276c043015e185c0484469806a0a8a233c9a303e10fbe24b86a2851b20f4220402b89da276c00c87e5108a034c03e4003860a02541a8858103d2000c1f786a30f8e11a4233828d0516086c2b184ed0582169c038802b0fcd19362a2864d02e91ace1b687288cbf197c0f942e1905a07cc13886b2853b0a4414e410185c20402518c39b10f128be148833c945b12fc2de4a2b897e0ea42de4a2982b20832513c4c10b6d01ae03581f6939f273c0b0480384ee12e418688030b69047e08f8166944b04bc0fb4a2382ba081a386c1d50e1927162be89c4900b04dc402898494430dc44ca4a1f86de0a5250ec0e30141286e5088748841f1d643a04207841e1514103481f8cc61d843b98715103d2866003809b1339285e32f80a0942b1cbc509c7ed0e7d1f6e1c587da942317843a646b98282139435c47558a2e1d52506c4d31419283e39a81cd10a1283627282b08eab123c2468754941712e4221470d84ae1c32504c75f0f021ffc0f8406b80d61bda503c0611062197c0fb4a0580d20c3a13fc06704fd22d602c88b48a770b0419942c38a760b0c29c4a038b9a069c2e44a01898e09dc49948598ed221624ffc4cd08a1186e2cb888f0f0a16ea306c60d0c3602424fdc3a705e60d6442a412b826a04ac2f744918ae6141c1bf8491085600144e1847090731c4c25e883d107127a64f4832c8e27123438949ef85fa1e844cc80f313ce000c04c470381721c0a4cac73b0b1923fe41f83b30b89239e24188e691e715d44ca41ab89b206aa3dac48911e519b62f0866c85330a6447f44ed85fa1ed2274c4e9055a13b2473c35911cd1fbe2f187ee9393))) (q (q (ReplayFast.packedGroup 6 0x234641a876287c307641f0485586da1a8c1dd898f106a2342424c4970aea1ca44e58503064616142d2891890230c8c40848358aba168c2d288348f4f1dec400444586e21d8c2c684e109a211143d282b08d3f21240fb435586aa1e9c1c446618b5e1c022ffc39305ea2152171c5ff0d3e0b8a1c3c4d9089d025e2bc82fd0f62259c04b809507020e1c3308009129e1512493c58511e316c43d248d38aea124c215846f127224ec22884530f7a07ac25085630b62161245fc42708bd22ce0018090912b03dc4ab46c58f561dec2cd896f1001104620886c5054521fe1b8872890eb0db42bb89a290b30db417e8967012e0aac1c0895a909f0ddc17c833c909710b44ff48358b0a0caa339c4210ce6208a405c4c10b7909f613e831486270bcc189449189221f1a008c05f00211ebe2f187ae8fa711fc3e943db86be0f6a3f0c56f0fc115c62b88992802309ec00843db811a0f6a404c25d1015159e2b389ee84d715fc13546b580061ad23f8c1d3124d1f8624088b28ef3178c43a453b877214ea398c0030e6101460f480508ba715b42e947398ada213a22ec57f08b91ae621786b88d3b000c34e472d8afa212a314c5731011185e2bf86168b0715ec44a44338af61cb2165c583086506b650f8298802b0b2c00a411f835a047a02ec05d0417074c0f841d783ae082a30cc1cd0fc10ebe1ac8834835718640d5416188420582144c68d054106ae24b84d707de0ebc14a8451089e006c14482ad077e0b940d5887f0a7a28f40ca84330295186624b84d707de08741d78a3d0ef2114209ec97f147902ce2e889fc81271974332877d0d1a252200fc2ad0355004600f813d002223c2028c093016601422e9c2f306b228ba276c3930b71101e26084f51295100603380a68613123418440918e861cfc1b280910e96178c51840918e861cfc0348401012102a627382b08143090c3934091814216cc3a1873f06ca01a4276872704861cf40e7825704b2096c0f986650c4a1aa445e85f30c3202441c580a9080e2762054c0a901ee2762048c06914760242276c36500d20e7442c861f1061024644e80910145127e0f2821e81431d0c39f80690142100624f839d0e4e090c39e89130cca1894200449f86ca01a43e8861f080304bc395824b07bb20c439340df87921ce2050c73f0e860d9403483dd0d5a197433286750f56189435487f109da101c1ce840101421c9c121873d0b36073c40382250ba6127c06f804311a513b63a186ad0cca1aa41b28069062a227413c830f0a9215443f886250cba19d43bd88bd1082145439380fb0146082412184ed044a1cf21eec7430e7e1ab432e86650cea1eac312836500d222f41ee839d07321c9c121873d0b36073c40385cd0b96068c45f43dd80d20d9431288bd0d521fc418788b50aa215242e685cb07ba276c39382430e7a089440380af034618a4304484383da087a209c9191086272a16cc39905b2104a4b4c7d10d8121663af88588c571bdc0f740b18c5602c2493c05d12d2249a38fc42d0e3d256e4ad898e91a702bc31788d29477017451d492780ba249a521c4b9091616d4369c6d3104123ce1ec835d11e525be4b785cc913f1dec3d5820b12de227a520c493085615d449c8a3f91ae134446d48e388ca1cac46f88e30dc527be27a89ee91c704bc47145998b9e17342cc89aa947b0a545024a3b85ee21ea459c15d116528e60ae870c946f09c420f844e946b28143a24015802a0a2a519c2770e8928162ba8493140924e623a846f022e24e23d4c1df0f512816215893b08ea001408b837e917f127c45f4a0390d60f524fec687054127be3be87ab08c2151c48149238e0e248a3bbc54b0a8e1dda4a3c74b128e1caa035c25108f213bc2e7405b80d6074c02d49d38842120439949b58f061cf23e9c42104ee1f4c2204353874e0d4a3e8c75f0ed21f424afc1ad13f92506215874480d704ac03581ee90870b1c421483394061f02184c2770d9e1da418488329087272c26b82890036210a479c5e513a51ece24988f28f5f16441d087b286a701b42c883530aa22152219c4330f5d245e2d485ab056122562d488948987130c010819090cb21942db48d5850e051c22a486185a60a92425c5ab07e61752416c497132920262d085d6807b14dc01e85388fb716ac2c247af82c611d23b6c7af0b6d1d5e3a6856b0e691d4e3a085690e991cde1a285628e5b143421884788e3f134422a470993320cba35fc5850d6716a4380464d81fe1c9a30bc26503ca086a29dc53b0839161614182b08acb0f0c27087e28a8b10bc2b145438506139422b4541903e07ba298c2d3054511762d681e50ac510363a484cf122d09ae13585d90bae0fd4285802e8427038c052400383da000c10f40f3822e059a001c003107a1032001c5310426162c1ab80f30006150c2a2845d0e7e23ac3a480690fc221ec351866507161d0c354896b10c21d2a22ec5310426162c1ab80f30a86151422e873f11d601a443d86a307361d0a22ec58b06ae03cc38f85430a8a1cfc3a588eb0e8e01a43f0887b0d461214332866307161d0c34685fb0fc61844271845d11be05ca298c42b0426162c1ab871f0a8615142b2840d00d21f8433286630d5217ec416827108a6049c29888610e86287c40784750e92054c24781708a6310ac2c5854306ae15143f086650d52) (ReplayFast.packedGroup 6 0x1fec3b141998dc61a3c21c87490ff6125c4a488490e8d007e333819303ee1d2402981190d76246440382950ab61fcc424801e832719443008667030a138c0c9873f04961c9c03088310e860eec1b888d08327244c39e4187860e01a4001874d01221a8c2c68741143e06ac3d987490e8e239c3338651030a09044da41858e56237c45d414f80c625d20a6c6c5023b1a14308411980d2018439f80d3878e1c9a05dc74d024e23fc3f183c707861c9c15880d311be04643a384850e7607f4397814d017605bc324875f00c207da08cc7050b06046411681af030d02ee21685a102a6057439a811d0ac20c040a4824d0ed602ec2eb8185112104762b1845d03f6093208dc36d041d034e3a687e30b42091c39782410e7a073c1e387270ec61d0c09382e080870804397801700a6049c021874501a6046c3a681f70cca198c31285fb1172143c46f872700fa064c0cc8831008e1d0c510844d043e15a437f824e8237034c08d874b0bc21644100872f00861d140018053024e07dc32e86630ec21eac2fd87151172143c40686eb135a070c0de8727097e146c1cb87c10b96039c2e4411b81a6010c3a282010e5e005c029812703ee197433286630b9e18942fd850f0e4e01f441880490e8611141b883bb1069034e3a480430e8a125c18d874b0346034c2d185a50b0a272a069c4970346156c2d085a30b4a007c15840438402005c0938439029a053c4ee8043091a080421c814d0332005c0a7811d02361d3412c80d30e5e014c09381f70d960712069c201002e10e40a7811b023a045c0a6819913ba1cbc029812708f6010c3a682590e9601f40fb81c501a6198c25c877313c61d1c2c582e684b320fc4bb831f0b89010e2e3872f00a601f40fb824b0ec21d2c02187151436164431387488177185c2bf82650175068e26b85c506520c9422785570f71010e3a5810f0316014c05f823f0e7a223c32e87610cea1eac38a81a30bc61bac4ea867b0576010a0d1c0030e860ef41b8887f0e8e123421087d505e225ba021c0030b22073c0d187ad071e17c415486990c5a194c0bf85f70452040c057804310e5068e12c82230346172a0e2c2010e5e049c02981f70cc617ec33286250e9a062c3a4873b091a03c40b8819d038a0d5c1b483610e521d0c3a0829707310cee2bd833a8637080418d874306e2255c3dc431b80a60804397812703ee19943128003002e0da44ec8831117a03ec3938071001210bc0a0811b0e5618143a6873b105a0c9c18d844f09b211aa302c7610e2a19743d585910bc62034375860505760e3c20188328b3301c4393450f802e049c03880091172050446f441790621d0a173c6630ee612e42fc8a0b103e0e2c1388a110d2e10742cc850f0a1a105c4a983f105620b9c01746cb8e9612e440f86b78d2e178451046838d621d022e7c73b0aea15e42bb87470e6a1d0404783788b3315d423c829506da263a2b4c37107761d8c2ae832a86f31df43bd84f5090a0574341406b86be0f642f283ff0ad20cd436586b70d1e0a5447982db0d62266c1c5874701fe03ec08185750e4e0de419f808f0b321cd43ed821d091e1cbc152809104e201aa1bcc5750e4a1a3c2a483790b9213bc4d582b7054a11ec244894108dd16661ec86cb06be17944cd80ff0e4e1ac43a38575020603ec479838b05b60cd414a83ff0ad21c943478085011e1cd43fc82510b32173c15b842b0eaa0a923fcc21d133a1cbc2478091054a09c419880770fbb01c400447db8d621d1c2ba83d90d9623cc1c585690e4a145c2e3855f0aba162c23788d709de12844fb85c50e95173e392868f0b9e166427782b708de11ec152406b8ad21c9435b832b0666157c178830100ee0cfc0048085011e1cd40b1806b13391f2e24b842b0fd2133426c88f105611cce2468732894b1d14099872a82930524252476786621acc3ed8562894b050c004446b922e230a109c5a9131103c609b817481bb0374109403b86d60fb417e87cb0afa0e644e0846b00761d442d487f90baa1d9c07881b7005d00ee1b583ed05fa1f2c3ee841501d600ea235c3ed0afa16b40ef87f90baa158c13384a508d614424c1c57f0b5a260c37f48b192aa1f1c14b482d8b8e20b23eec36b11611e1625c86e4870f16141c3410b8fba1e143c1403b8076042a275c2cd09d5264e1378595137125361b8832a900f168448c439986d625321c6c9930ee10c2e1cc838d0616201a492c9250c191f1650684548e5b203c39487c50a0e0d2410b85da879306b440743898c3e1da4181c06313bd02de2be82430fc60f2426782b10e5a0c0c1f983890a16176405b826c86ab0c0c1f983548a6714cc3ae8418813b197433281510d1a1aa404e496f8b2e25ba298c29101ee1abc34385d307a614c420c480f892a203a3e2c729092a141c239847106921f1230cc1ad138d027607b82f30ada0a442e9834105460f4c04e82d3113a0e2c20c44dd8e52125428389eb08ed0a6e30c865d02a21dec0e6873b05350f2626e83c90fc506c625481b10a21045609481570229276e06e8a1c9327023c50b495586de2712175c75d07820baa172c2e512aa10641b783fc930722442eb427d80ce09f24bfc3a3145913b62ca84ec900f196c220417b83b605ec40348fb91f625ee4c1845092df073c4bd8782921b0e4c48649578af2087a49cc5910c4d)) (q (ReplayFast.packedGroup 6 0x14c0098746802f1cbc0d6849707de1d0439882f3060e04bc395824b0e96049c24b82c9083e08fc4b7873c8027121c1ac81f7013a1452005c0530e92005c00c80910e86002c3a284971096115c229832507de13642ab842b0e561d0415887b90e8e0d5c1b8873f090e1d6439a821d0e5e01fc097869f076207dc3af85308017004c397807b0e7e1d24048874306ce09dc02981230e9601d439383a7062a1aac30086a10efa06b4005821d0e6a02dc3a0857706de25544cc89150e521d3417880a30e8e1f4c3f0812d09fa2172009c1ed02461d2c21c874901221d0c00980170016001402987ed0e7e0dc403b887f0e4e1d1c210847f02be161c10f813703ee199433186250bf61dcc0b88175130a274c0a981b9095e1cac0cd824f046208b41198183043610dc04287a5013e225434d415f8e9221fc3a38371000628842c686a30b2215e43a08735011e0d841c682910c86073435a80fd02be154c48782fb0bd5048e04887430032005c029838903fe1cbc3a481370fda07dc39f86630ad221fc3b984af130a1d1a05bc73506ce09dc179808f0621024600c801702461d2c1c4809100f601d439f88ef0e4d0246091874b0e5e000c00b8019071210e41ff80530e920f0c05f807707321cfc0488329081a137c1b28573076e1cac121813b03ee19740a880b703f6203c283872d051e17543a083d3132102de2e3874b0e5e1d2439a80b705361d021e1c7270e5e014c07f82ba873301dc04880d50b890e263a487450ff6125c22b41238032005c02981230e7e01ec03b872f0e4e03fc0a78745057704dc1b4869e829f1d2424b8453064a155c395858d06ae04bc34f41238b660ffc00c801700a61d2418382bb0712048c10e80750e6a1c9c1e688ef029e06343a287410bc6212c22b84530aee1d3426c855b08560a5c1aa82b082470ffc183872f06521d2402982bb07121cac1cd8019002e04bc1be87451096115c22984af09b2157c30d82b100fe087c39e80b902450e26395839b092e1d1425284c712c90aee3a4801700320c943a282bb06fb1fb4397432991661d32192c497114d0aee00c874900ea1c9c15d88ef0e89053e1c4814e8577125c49b427d84761c9a111c0ff0f5d05f624b857903ca1f2c2158503124d05ee3ef813b0e361c5433386d103de153c3994099843a1cba03cc18d02f500ee39e826d0e821cd412b81d50eae02641b682fd0e8a00ec44f805300f218741ee417b84ae07542c8839b06ca1bac38787150ef619d43d586a504aa20ac4118225044605ec2e5888b116a0df40be85ed04fa13fa136c8dd0e69026639a82570e561f7c3f7870f0e821dec3d5857706da0bf444583d30e160d3a039c04300f601cc19387c3001100ee01d821d0f8e0a5c39a87470eb21d042bb83f905fa1e843d8832f07e60fd42c2809903c61aca01dc03b023e1d2c10e87350f8e1d1c14b87590e8215dc45883ef0d760bf41f4874d14361d241dc832f12520ac4143873d110a198208fc7b707761564491858c8077087439a8745091a00ec2ac855d05fe0bf43a0808f023e1d2c40c8763047a091c13887e5095e1cf425282b103aa110c25086cd0ef6200442889110e99047e10e873500760bf43a0831f0e921d3c17f82f10e8a12342d9826d04e20ccc1c583b90562126c08f87450972087439a808f0b2217842da870f0e361c543bd81510ca21b44400873d05ce10fc2a788511012097c1b088b904e60cfc0e188a484db087439a803b05fa1d0418f8745091a0aec136431f8e520b863ac87468577171c10e8735011e1d143a48a1b09720aec3bd88010e7a0b9c22186d10e2a24e215dc70f127109b62d9811f843a1cd401d82fd0e821d643a3887f06c20a54047874f05fe15742ac82f10e9a047c15887510a760ccc07b82c1014a105430e83d30c05047e28684330b0617540d9811f01ea09b4382823909d100ee3a2848d043a0cb419787b707160eb41dc82710e960ac415d887f0e920b844f3887500160a3c18f803b0e990c7e3a284b9043a1cd42c885e10b6a1c3c38a877b0d121b4414f8a0b05be129431982390e790b863db874b0e8a0874196838b065e09c41d683b905620aec43f8749091a087439a8741011e1d1425c832f04e20cb41c589e7052a0014170874d142216442da870f0e2a1dec368880114160c6e39e82e784721292170c4331386160a15dc7450e6a1d1c15d8749035a21d410742bb8e6a1d1c0ae84210fb2123428b84b90cda10f43a6873b0d9a16a401d877b0efa1d04230808f09de244451142a98eb21cd212cc1c3037a1f020c6c06306ca0e9c0c680ff0c3e018c1b280a6831b1da43c0885e82d316b4132845d0bb2175c21783d30a160d0c0b480850c2d020e16d808309ea0634296424d89e222fa100c1cf0f2907ee39e87470e8a1cbc0e789c90cc61dcc3f184af1309048e37f826508ba048c11f8982838b1bfc4af8616835f0d9451840918006024441f4193835e1d0c1b481930b8a04643b783c70e3e1c9c09380ff0d3d064e21c81ed0b861fec26884e109c60ac412682ff10360cac021807100ee0024217845305b60da41b684930e821d1c0c9868f134d06be1dd876309a2138415882ff129906ae2ad855d0b461fcc3b784e10662010c22a41a38872169c12182410e4e1cac030812f03ee199433186250bf6018441881850e86) (ReplayFast.packedGroup 6 0x46c39a81610e9a1d5c42180930e5e1d04420872702d2156c2c7823b0e7a1c3412b815308e222ac277874b0bc6172a0b4c7270e6a004c3a3808102d213bc455874b0b22178c2e5825702eb08ec39e41698e6a0c1c2ba8169140a11cc3a28153091a1c3418d817082d30d5c14783450d7a1d14215856308e2077c0a9870d0e79058600987470d5e046c39a8649060e15d404087490a0e271c147875b0e820d242ea80f380261d1c3a485070ab616a42d5833b0562054c16181b9035203cc2488745091a05ca08dc3ff0e920c1c10e872f065202041b985750e59024e39a808f113219e414783d908ee1d32009c08100261cbc10e873502361d6439f874106de1d0c049855103aa1cf40b0861f108209f20b0c76911c209f2049c08100261cbc10e87350eb21d041b787430236024c39a873f02ba19ac30f864910462104059819f0e4e24fc02340938102004c397821d0e6a1d643a0836f0e8615dc08d873f0126116414b83570ed20584455839d00c623bc18a827103fa0e220b0c7810ed21d0c39a87590e821cfc22c87d90e960e6c45a81610b7216ec2f184af0e9a060c0b4890d02ea28ca0c1c74b05661324158872b0b560d5412283cc82d31da41cd8177090e05744318169093a12dc230872b0dc6091430088410e4d05a624381690eca132c096830882ef019c29a41758ed20bd44868a370c2505a60ae863710c61d9437380e90252191c305877d02ee140423041618a92165c470815f84fa1cf2049c0130e5e087439a815d0e92024c2d485af0946129c3a6873d0a721c340dc866f0bf602ce24381728127004c397821d0e6a02043a48093099e1714124811b0eb224041e5409380261cbc10e87350e96083c04083570e920dbc1b687430e7e07f41cd848710961d144778727048a08ec395873d0b2e2802048c727008f091439540138e92004c09b8745013a156c093812f0e560c9413884db01020d5c023874106de0db439f83291086121c13585d1038e1a1c430853c808f02043a48013024e04dc3a2812f0e560c941388047013a107c26d800306ae121c14880910e7e150c15086850efa117c27785390a6e071c176409181021d240098127026e1d14097872b064a09c40238335060e0dca023c35706e21cfc24382910165004e040848701f6011c1b8873f00d2004a023c7430102121c07d8291066a000c1ab8373008e1d1409f89d703de07dc0a5854b03a201943a58093073e0e3c3b284b5130a024436a89f509f61a3443581d8827f1084148848700061974332866302a21df434687731192117c43582a311ee04fc0ab815b093a0b541f0414b83de07dc0e7806101421cf2049c743090e0d5c04981ef03ee073c43380610e7a131c091c727047e1caa049c4210522121c001865d0cca198c2fc81510efa1a343b984b5098a2324435813f02ae056c1f0404788b2020424380fb0eb21cd42bc83070522000c14b835700161d2421c801f0e96048c39e804702be19743b080930296054438a84af062e16ec0b485910e99057e148848703de07dc2a7855103a2074c03286f70bd21ba433e814f05460a8416a8280829f000c342868702a21df436e833d08c6117c1ec815b1341011e091873d08720c1c148848700060e2c1cf814b03de07dc2a881d103a601942f4867d05020a84342877b02a20cf41e983d9008e1d320a5c291090e1994049868d099a136415082b104e22052091c291090e073c2cb81ef0cca1d84049868d0e2a12bc15185bb080a16da00fc1a3003e066207dc3570e921d041b7836d0e861cfc19480690fda145435685c70e8a03ec08186650cc6210c31286a90bf6080c051817502e2067430682f7116a24ac1c5896b0e950276093812f0f1e1caa040c7490e520202048c003084212043bf898480e31e9c39e40478b5a17641288265141d005e4e387468017005c3a1874901221d1424b804700e21d341b4800b0f8e02062c6874700ff15dc2bc807385521d02005c0430e8a002c3a4836d064e1d043e1838907b200243a582230b3101c602187490016014c416832700e61f0c397800900e219340a7404780fe005c3a1873f06c61d240488745092e002c02982030af208742c6872f00060ca41b980810e5a0cd401f8045008e1d1c0e28487136a197433286630efa189435485fb13b222f405180fb0c1a056c0b88173024e1e4c4e64091812201fc04ac21d1429024603f8579002e1d0c029874906d202441b682fd0e52087414b872f06a204dc042879f03ed024603f848d002e1d0c1b482030016014c3a080910e5e04dc15d81f701f603fc08186650cc61c9c31285fb0ee601c405180f102e200240ce810f0be607643228161027d024610e807f908607fc397407b90ea0db414c40758fba1c9a00bc1ff002e01d439f837d0e8901d600b874507fe002c029874906e221fc0d68747084211fc03a8579043a1cbc09b80350e820bf43d887d5012a0ef403e403585220d8409b800308fe108434f81f70cba1994331877d0c4a1a342fd845f01460a84151808d04e600d449082e280eb005c3a48371035a1cd443a831f0e81005e3a483ef0e82005c39f83710f7215e418f8734802f0c1c3a483ef0e8206b400b821d0e6a281417040178e5e0c1c3a484970016014c040807f000e005c03a837f0856052c26d819511f501d63a483ef0e82)))) (q (q (q (ReplayFast.packedGroup 6 0x1d342f2820306d2023c035826d0c021cf405280ff04f900063a480010e5e087439a800b00261cfc03d87410e9e005c1b087590e9a1d1c43f8743003a1cf411c82e70e6a0d8400e873d0e8a1cac13e83d9011e0d8424680ff12e602940df861d0c461dec0a885fb11fa0cfc0b8825f0a9a0bec0088158803b023c46e88010bc619c43a58625115603fc052401380161d14000872f043a1cd43a480130e8601e400e84a5092a00943a3401380161d14000872f043a0d9c39a8749035a007c3a387d9002605743ac85870b161d044e2874d004a0b9c25282450e7a1c9c0ea825700c623342cd8673010a0bc41a84025884209dc246828d1039007e000872f0e920874005874504ee0d9c39a84950c321a8c3a68741016e018c03380590e4e22ac3a581750b22023c17981d504ae20042b889310cd6108c21283df0ed21d941d1830c80170004397821d0e92125c04080130e8e002c39f813d003a1d0a005c79106e20db43a18295002e2124469874d0e96178c01d40018e9207b401c80010e7a073c0058745092e020400983570b121d1c21580250e7e0dc41b6821f0e861d0414a801f101e11bc3a5874d09de165c2f181ef0e3a2512012c00b0e8a1d2424b80130e8e10ac040858906ae000439e81cf0072210c0f786650cc61d7c31286a90bf6024c0348743035a0fbc1e484750e82061c28a8153113a1f343a580a301b605b41d3827100661fa431e84db03761caa005ca130072000439e81cf03de198c3b985fb0cba1eac42185790006002c3a4848d02e2054c0128743006a162c07d836d00260a543a3880f0a0611cc23a874d09de107c2af83d9088227dc138874b0ede0cc201ac749000600e4000873d039e07bc32e86630ee61234012874306d2002c3948747084204fc025402580161d241b8887f0e8e1084220827110320cbc3a582f10b2e1e62000c03900161d240008727004a1d2c421857900c207dc33286630c4a1aa43b988310e8600f43a2848d0fda1cfc1b8887f0e8e108401a804b88821efc3a0403d87de1ee43a0837106061cfa01cc749026e1d1424b809d002600b62158746804b1d242d3802d004a24642e28745095e1034421857903ca052c3318773091a22bc21f873f083e1e92016c12f0053090439540258b4e00043938749004a1d1424b808100261d1c4e58323082500963f6811902961cfc33283bb0c4a105a000c21900161d24421857903ca0094000858b00261d1c01c804b052a140c15885b1005210ac0be856308de0ca44bd8383070a142429940298172012c3a287ed0e7e0dc417f83b506621c0c00a83fb01da035a000c8430af2002c3a4808108f6125c24a87450e8e0a5c3f6873f00021d0417e89e90f76216428289f280031fb439f8421026e000c1b082910236056c0ab88f504e209ec197833305e20e2c1de8743027e0f6c4eb89b3000221ac376814e804b002c3a48025010211ec24b84950e8a1d1c09b87ed08421cfc1e286bb06661d041388361052223d2012c8430af2002c3a4858b00261d1c01c823f00960a54012846f08e60b0c2af842b02ca07243a2803d0dbe0252012c7490b16004c3a38509108615e401c804b005a08fc395874d0556002c014802f004a085c14a83fd08ea0bac21587430e8a178c0bd404b86da0dbc19440258e92162c00987470a12002c4218579005a00a40178025047e1cac097803902860ab40f28051016a158c215846d0e8a086c246804b066a03ea05ac00b10860ab4016858b00261d1c3a485790072050c11f8029005e0094028872b0e9a0aac2af80cf05ca1d0c19485e3070e05ec3a2405183ca08dc06b81890eba28641b68328805308fc01c82ad03ca098c05a82370052258c0c4821b05960d1c14a40398a0e27ca016c1ed043e002c3a4802d0102254424b883d0e7d00b63a4800b0b5a050c11f855d0556162c0098747045e08d4014803905ca042406b4029828600b401481c900a2035c16782c50a7901460288143020e03ac194899d06620a1400441098dea0ca201cc58b00261d1c2ae800b0e92043401c82e9021214f436f8328821b15542ad802f021a142450f846e82870f041e283288237121c39c887d02e1005e39a8741052a1d6400b40a989aa02a2079c57f0b42068c0c98287129e03cc3f584470896158c18e87e281e70c9c19183190ece11243f1407987fe01e404c8579060e1d2419487ed0e8a125c416801306e61cb43a3407980f20074421872e80f31d2424b87450fda23bc39782450e4d00de0ea825514510076049808106ae00743a288ef0e4e00dc12284a4806f123413f86cf0ed2050a00ec30707fe02041b9821d01261e040098747006e007434786010ca22104079811a806f1d243c8872b060e0ffc1b985750e6a00dc26e84130e7a1d343ab874b0bc601e201bc30707fe0dcc367876906ae077c01b874505ce123413f81438612231402c830a806f15d4502842b0e6d007639a830707fe02041b980930f021da4009874706ae156c10f81430e9a00742d3823b0e961de4393401d8e9a1d2439e811b073a210407f88ef02ee187431187450ef61e44319872b037e007401b4143860e02041ab87490a0e271c19d828f06921af42ed8745036612440a1816682371d342c788ab0e960e6c2f185b88127004c3a3857501020d5c3a4866b0d5e187c32486870e42) (ReplayFast.packedGroup 6 0x1b41b387cd122a1fc40ca408786ce01b42f282db073a25a4043409981321cbc2d3873d107e16942d1855b05621cd400084e108a2047c23d815d147219bc2fd8173048e237a03ec0bf00f908be2e78000845b0e041c2832a84570bfc0ef81ff065908a617e895a844715b4517401d890a007210dc48f002508662f0893884270ffc1e7420b87fe0dca104c3ff07ed081e20d874283fb10643a141fb882a1d0a0f2c41d0e85077e1d6874283af0dac3a141d387e21d0a0e8c3eb0e8507261f68742838f0ee43a141c5877e1d0a0d9c3bd0e8506c61dd8742835b0dbc3a141ab86e21d0a0d4c1cb039e158c2d8873c834716942d18585035506664ed89e4832b029c05180db0c19007e25c848b026e007a0c9c361134d01be456812b00de18aa0c3c867030d063e35385470ee601aa0c4c02d0ac5061e2fc81f482930c040a487bc8307085c075417d825e07044608a2481df05443be80ee82f707bc3ba844282ef00b407e845282eb0db40b6c4ab06a105a62a5855110ad059622c81b082c7084c3a3416191a61d1a0aaca3d0e8d053e3d98746829b28143a3414388b223aa09fc4590fb104f6165874682731fa43a3412d933a1d1a094c93b0e8d047e46d874682371f1c3a3410d82c61d1a084c50d0e8d041e22c849881fb124c3a340fb8aea1d1a079c4590a2103c623c874681db11cc3a340eb88ea1d1a070c46f0e8d035e2188746819f116414b40bb8b2e289a05cc3a70fa102de2ca85fe816b13044db40a9874221dc3888692813b073c0f74097839e08a204ac595071e16d2049c0fd0149021e1ce884c80f30bfc1908078810712e449940818da201aa03dca0d123901e62af87c480d712e4244843c80af12f4245812f031601ac47286d70cce015c2a5814b0e96179c4a34057897a122c03588e50dae04bc333814b00ad01ae25e848b025e153c02880578e96179c2a04051838204bc460812f0295012e3678781105100f61d2815d0c1900ee02b820a8073122400040358006073c2cd8798806704bc0e081f50f920642012c0a90e55007e2a087770a9e219200ec4f702b61192009c1c302e5002e0058013077620d42e284e1003d004e00580010026171c2b98565003a007c05d88ff0fc60ac44ac86b303f2087a00fc4d10896170c40982b0803b03cc04c40138016124c009801e8017000428b87eb004a007c2bc80130856002c00e8295024e28fa012c001091e1fac3a6811f0776215441a87410ea616343e381ff0ec615e43a3872f09c61cd427a815d0522238a00fc01f0002145c520800b0529007e3a6874300021d1c14b86b107f21d0200ec7430002123c3a68579002610ac0058741052a01ac23a8651118d004e3a1874d00021d1c14b86b1012e1d02008c2570d89002e3a183690002004410183f9051e20943468897001500461b687e70e6a1d0c1b4836d05fa1d3422c8001066a10e442c828f104a1a3c34386890cce180432886cf0d86026424783690bca04dc4eb80f1115206f40e1838b124a13e405181190e95002e36a86f90e3219c41ff80010406087c0058011048e1d2c34b857305b6123c3a287b509721cfc2978527038613bc009838b0b6a152c29f858f0a8e175c2c0825102720822009c203043e004c00bc1ff0d75004e3a2800109721b5438c86710ae61d0404780130bae094442882070a9e05ac2c040138b1e189a008c203043e002c2b9800105b60ffc24788df00221a5c3a58013024e129400b86f90c9e05cc0a9815d0e8e10ac46d8493095e11c4277852a802f0da400082db091e189434682a504e21c7c124872701fe210441880a50e7e014c047876f0d761d02009c203043e002c1ff800100221a5c3a585a111be1cac2b982db091e22e4323864f0c961dec0a886250d8e1bcc009852b09de18a42ea825107a623f43a0801703fe22ac35d88410e7d005e1b482db071622ac07f840a80270da416d848f0d1a0a941388625095e12f43f1874503fa22ac38f88410ede1cfa008c00111be1cac005857306d20b6c24780111172193c32586c70de61ff429784ef095e13043a587e30b420e2c45185d48023237c395836905b6123c1018127094a04c409480110e8e1f640ae80b30c8e193c325877b0c4a1bcc34a87fd0a5e26bc27784c1031e1d2c303862910ba182412881d6802310ac46d8493095e114c13888ca8017000416d848f0e9a17940098127002e184434486f300161cac46f84a5010614bc422874680170da400080170c221a3c30086950d121b0c34287ab0cea1dec00587410e9a17941018757031608e439e81d504ae166c008880110561c342e585cd0e7e021c0aa84f307ae0384115810308020b643b240178026000400587410e9a0da41ff8203051e0fe439f80170e8e0a4c50286810e8a129409c812d047217ac4df873d010e17d200bc5e5091e0574494873d04721cac46f808305de02ca009c00100161d043a685e505b60ffc247820300261cac46f88b90c9e192c34686f30c221ff4297828f09ea12f41fc8a350e8d004e000800b0e821d342f282030eae0da416d848f031608e439e89290e8e004439f80e100261844152828f04ee28d2009c59b0bca075440482570d0a1a3c3bd86750f56194440082550e1a172c2e688b9010e055427983d7038608aa008c2570bca0ffc10183f906da0bf4147814c8017)) (q (ReplayFast.packedGroup 6 0x2b60b182c50659024e17e825702c60b12041c0010972165c39a81ab0146187430f877b02a21b3c3c085bb07160e5c1d48333065a1aec13882f10e821d3c41b833f04aa089a033c085011e075a031c1310e7a011c12380110b8e1cfc000874b0e4e165c1d3806300ce265410e847b0e6a075404981130e8a0d9c13b808281271cd409f815d019e0d9c3ac88cd0e8202140fa40678e7e011c393806302621cf4123874b0b2e00041ab81ad00ce1d0425784b9060627ec3a286a70a4202b408f86410325024616f81d8810307542cb86130b760bc44d44037843a1cd430086390ca2029404980a3018a0304061805f00aa032417380370e79019e3a089f10e4d0046123874b043a1cd400080110e7e063c0408357035a1d040478155091e1d1403382770d5e187c3438679014a0a941e980f703f90206123874b0022020439f83a701210206040873e831f004439f82470e9608741c580810e9a00042f08735035a1d040c781550e8902063a680010bc2087439a808105761d12040c00106ce0202008c011048e1d2a008c1ab043a1cd43ab80010e9a1784161874504321c3c3bd81310e7a00440ea87f710a21d02162c1c705610b0e10e873500020aee08d892902621cf2149c2930e550aae46a872a80f301e4395418b831613aa154ca0d0e5506160c58184834f069c395429b8316129211cc6b90e5507964b8872a837f062c46f418183021caa0ddc4d30e55066e0cd872a836f1394395414789ce1caa098c2390e5503a60a3872a81bb057440e81e5016603a40988a23037e06ec2f780dd0be5016602c888681e706dc07941a7886a1a420d2c1a5034e1a720ebc73f0e820bf40eb857d03920d3a03dc07b0e550a660318915061e241c1ca87c080b71e0402d4247848e1caa0a2c1c10f19044e10e823a815b0514395409786ee0eaa013c0270f82194c1c880ad0b3e031c31886350cea1d8404b81f7022605fa0d0c52f0342149a0a0c1410e550a5e247800084c704cc24681c10bca0b6c131416d8382101a0a7c7350ae6033c3ac874106da05b435f814e85270bfc5068958851b10a40ab89d085031284070414f8aee0db417e8708810309dc2c885e10972200c2da854d01021c52035c4b3029d019e13b82f30ed21b3c1d7830d121a01ac03380590746196a13fc20302a907f616981fc84fb1a34308426d8ada0a4412689cd07aa09b20c7c35905e609dc186818f100508de25e802882cb059411b427b89ea12140ae84c1038214a437d865102e5004617e8010829f053c140426d8522088c1a182f9011a1f02135c7f3046100460eb8010827700e425e813a84c712f41f388b8827704ec221425f8742213212bc2fd03ae0cb20f5c42f03d6158a06fc4af0896112406f8526841303d41044189807a06220f3c1e70a89016e51589bb00b626b413740958972123c2f3875f0d9e1e044eb8253104223b404a89f8827303f409c4155866a1d6408d81ab02a9093e2c984f10ed9092e1b08291109e0d041118637011a0f92124c3b30b4a0bfc32f42458362197a121c1d70f61049621a81250ac5089e31b83e4844308842a582268483073c423423f8602002211ac12b0be505660168450826b179c1e840f9826a019442d40c98196032402f80f902b205c2119c5f90e45078e001886c82db15840f1816c801f0944450400d801e00340fb42318362171210ac1ad069507d60e4834c815702ac056876483cb057440e80b301d204c40dd893c83bb165c3c541c5835a0a520bec06102f9068e45c88710c21065e39d8562832b07742bc8562829f19fc13740998356163201fc72f000200fc25784e301321cfc00583570b1206ac1b6858b0e820a5416d88df091e0614327864b0d1a1bcc4d3852b005a037e27780e081331cbc01f84e30e5601a4043c17d000100fe01e85c502320004043811b090a00fc393824b04861cac46f873d025e23e4413403f807e021c08d803d0b8a0e2c39f80010132199431286a901be161c067889d0e82226c42081c5056210b40a78367061d053e17885510a9a0d441a58563010a072410a874d12f21cd206fc03d0b8a0e2c2c685570aee113c3a082710625021e01e803f0b8a0e2c39f83570b16021c06f872700da1f4430f80990cca1aa418782f30e8221040d64099944a00a44da4087855a10b44bd403f807a002c2c585c510221dba01ec099007a05140fa8127034616842ad803f0002145c46f848f06ce021c07e814f089e0a3c13882a112fa1a3a043c83f013200f4000848f028a237c2d3873d024e08cc474403f83461cfa01ec1a30e7e169c39e81f50132049c2ad823500021cbc28b81cf007a113c138821f0296080c11881e50ba219940de861f032900f604c8147107e0504004803f0002123c2d3873d039e168c2d282b103ea049c07e844d010e065c12582d10e4e0b4c03689b50cca198c1b381e50a2a189434685fb014605c40ce81c301b6064c01e82a2810f168c2d282b10002037c0e280870e4d08d611a872e8477046c0d68154846b169c39e81cf0132049c00088df03c908ce0ea825702ba19a20fac5a30b4a0ce20f2c069118207d204cc1a30e7e02642ad85bf08a2125c22a82710b82169c39e85a50b460794118c7490e4e17441258649030907962c5806d039e07c4332862500da0ac41608987105e03dc0f241958d52) (ReplayFast.packedGroup 6 0x3d4450873503a2075439e80a9005e01840e782410cca00c440285fd095e12ec28d82310b8a05bc48d80ff0716055c01140278c9204dc00088b90db60004210800308fa118402e84bb096212bc0ad86f1028a1c8429281c3004e08dc00184210e7a02a40e7859b11b219743cc890304b60dec12c402780c21b0430f801d0e7e20fc11885c5005203fc1c5873d013e103c072802680bb00043788145130a1b5c33380290151013e0e8816503d900760488745009e00fc3a580a7019e0004242804f0e5e03dc034890b06ce00742f0805d0db61abc30f868701de028c042806d035a0d32036c74b0bc2000c3a082f30522064c126852105ae06ec098405d86ce013c39780690ebe01b43c181230e790076027872f0e96000406180f706ce013c39780690e96029c067800300021b6c357861f0d0e20bc0518081010a04141d18393003a1d040d6834d00ba05a200ec4850522174c126801d08d20f8c113410586ce013c39788790e9503de3a5804f0e5e01540d740b78522121436d8687049a0074501408186ce247c417405d86ce0d4c034859109ea000c02e80c3016e21e43d5861f0c921bc41d185c90b9620bc07380df0386020206fc485016606cc296815b05be1f02053c0910e8a03f4027872f01f6058c3a5802d060e000407b8127025e056415480a70bce17843cd823b0392069414a818302f1029e048874501ee049c0bb827101fa0564027872f01f6058c3a5800100c6030c30f86f10226046c3cd8155052a0d5c3a080df0fe221e403480a3014e0b7c09583a7011a18fc082411381221d14027872f02c606bc3a540f781ee198c2fd80910e8a03f4027872f01f6058c3a5802d0002018c0a685e70225053607b86630bf602443a280fd009e1cbc07d81630e9600b403181af0227046c0aa81c5118e03aa07bc04f0d5a1cba079c0d702120784078816905290246027837c80b315e40b481d1037e05e2027c0010022013c455874b0122130407b87170d16018c056404f8122013c02c830701e601540c640f381f61d2c08d821d03f2082c0a683450311024602c804f060e044a02cc01100c604440008745053620e2027c04f0002120c0088063043a0162045c1e101e605e202cc1110e6a05740b9864f0c9618943798841115602b2027c0590116033c048803d009d024600880010e961304048805881731cec0b48214809f013c3a0827f11d1013e39d8169035a0d340bc821d0696013c4494059800200443a284bd10761b5c32886010d9a1dec241805911d1022e10e801100c6044400084f509060d9c39a815d0166191c324864f0ef61df41bc87690c4a28e44c580b9011609742a684270532057a048c091060e018c08880011216084c3974115852205443be824d0375024618380630222000432386490c9e192c0a8877d0f021a3437989b10e7605541b3890b0e5e044c067820f040e13bc07781e10b1e06fc2db873d0a3a04541528279012103be1e981690ba61d02048c0010c921e044d8864b0de6191c3be872f060e018c0898155019e083c1b3820709de13dc0488741035a05a41a5855d03c10246327868d0c8e064c04880ee840f000429582d3040e1d040a18996840f1cbc0d68169043a081c1a6834b060a2582109c06302aa05cc089820f82ba23a2106c28f034502fe05f821283ff27b4393407780ee1c9a06ac0d50e4d07f61e2872681a3034439341f58b8e144a0f6c5df0e9907862ea874c83b3175c3a641d383a61d32084c1090e99075e133874c83ab09a43a641d184ca1d320e4c5ab0e9907062d4874c837f16b43a6405986ce01620ddc56d049506ce259824e81df15b4077416d890a05b20bac57702e9017e2b6805e81bb037439d41458916051205cc56f0f4501b603680b8829f10b40a740c38ebe030a0d2c1d10e99067e2af832108a9063e2018096830318542db416983921d320b1c1ed007d05562478748829f06ec155413f876a1c9a041c1c7102d01963c089ad007616e450485bd0ffe151c2ca8065097e07bc0418462825b014c03080c504ad026e003809b025904d603187490982263438d86670bb904c6034835b05e605a443d4111837e1d2207cc68b015b1d2c056874881df0a4407740f78736263202ec65d0e1e017206ec6b10b39032625f839f131901ae3728785097e01aa062c1b30e4d030e3c0805c815b070426080ac81830d7414e405b8ebe016a05ec1c1025e130a056c48f026902a639e8137013902960d28529033a067c34e409383c21512041c1110ec901be155823e80bb0174276897f135a01bc137405980b20372040c1bd0c79004e27a856b0b2212140ae8529017a09ec37786fb04ba00443be83790cce1944397828d01f2004c42e407b83860f52025c133098e012a033c14100f5018e28b800080bf121c4c040558bce0002023c435030212b2008c0110262091c023873d0e96000439385e701fe02a201bc6930c422762008c0110262091c023873d00c607e40ff85c70356265423d822b043a0c1c000874b0e4e1cd40ea8067006e04fc0ae820d0cd601543a2814f05fa083a02ac7810d9e108425c899f010100de1838573043a1cd403381d50b2e00042e381ab132a11ec115811b0e8a12e404987410e9e0d84041805f00aa02b417880370b760e5c1d480c50cb60294300863a806f1c3c38d877b006d))) (q (q (ReplayFast.packedGroup 6 0x18e401d800d03e2032c06686f701b202c201ac01100161d2c00084bf0566007439f898d1362077c39d82b1093e198200bc2b704e2002c3a58001097e001c00e873f002e1d8438a80350656263406240358cca1a3415a8031803a1cfc17e87410326000200bc2b5056e09c4005874b000212fc009874500221cbc003801d0e7e018c01780c500aa035406885bd0d920cbc4de87190ac20bc417e86c7002e1d04091835f026a102439a83d307b2013a017c0110e5e001c00e873f06660cac0298043144a01e2016c1e50525005e005874b00221cbc001873d0b2e073c0c040138002002c3a5843900221cbc00e873f00c6041c35b801e8023005c005874b003a1cfc00080cf0022179c2f0821d0e6a1d640144011802e0004242801100c60444005821d0e6a0574009817305de02b2009c0cf0022018c088800b0e960004260801d0e7e1d6400980298e820bf405c401780c6055400880630222002c3a580010982001c00e873f043a046c39a874505361c4c324864f0d9e18942218271002e263c199874100a60d8444440178716012a003c00b000e1d1400e873f0356000403180170e5e00440568111026625f437d4017803a1cfc000800b0e96001c3a284b9052e005c0d582db00aa0db414a8137012a192437881710a4e054c277858b01d9001e00b801d0e7e00b40148009000e0c9c0174029802e007439f8287005200be0218176805b007439f836d052a005c07e80fb005a03ac070800b0e9606ac02a8741027a048408b873502c205dc22887bd0e7a0a0c250856311ba07241584029802e007439f81ab00160004031828702ee00a4074872f004b02b41778184800f005c07e80fb003a1cfc1b68295005a038407581b50016018c0038301025207a42b184a703ea07242c282b1027206dc0318025027100a600880fb06da0a5403180fd005a052409c80e1004b0cc4250818a804701dc03a4017803a1cfc1b68741052200040d580230c22007439f836d0e82023414880010906050c0d582db00161d2c02a83570d0a1a240a8877d0de62234126801709de149c29684bf04b1005e000801d0e7e06ac16d800b0e9601541ab86890d86097c241836d02861d0414886850efa09340a8888d0d0e1e0433a80250112023400b82030d62037401787c10d32040c31786550cee1044057826107a600a439e8597044208940ed80bb02fd00be3438781019100a60df81d103d9009600e873f06da1d0414880010906050c0d582db00161d2c02a8025004f13dc34286890efa1bcc232819d0a59009600e873f06da1d0414880010c2206aa011c01d0e7e0db43a082910002120c0d58357004613dc49a811c8047007439f81ab0002120c1b6874105220b7413e801d0e7e06ac1b6874100020a44241814305b6002c3a583570dc21c6412680c905460f544404017803a1cfc1b680728017007439f8001004e0094014800b06da1a0a005c025003a1cfc005801700461cba014c01d0e7e005c39780250356002c011c0230e89009600e873f01f6009404c8001002e1cbc0178745026e01440184025805e1d1400b872f003a1cfc000813700a200a4012814707660bfc4ae81ab0063281c0ff4029803a1cfc00b872f005e1d1409b847b0006009c0008029035606c4118826b0aba163c0a5832b0cba198c13882c10f5617ec3b981fb117220841e985230a361722014c01d0e7e00c410180170e5e00bc3a2813708f6009c00085e505b60da401e80290e7a073c01f8741006a01840ff40358b36073c1b485e5026e000c0f9865d0cca198c3d586250d1a17ec0cc8905014622f43088171066e273c2128034807f0db435d898f00a609c4434403d8716034c08c803781fe00da018c017043d00be01f8017804e007439f8001002e002c01e836d03561d0414a85e50d6203ec07e802d029203ac3d4819502a61cf41088734802f1d140088027003a1cfc000802f0e82098c0d88016805f00440318111004e087438987350c8e08f40478070804f009c39a821d0e5e00fc00e873f107e00043a2813700a207fc5038231035609240124027800222dc3978011004e1d1425e848b0536018c0888203107e1cec00e873f1172192432786cf0c4a110c138802f00621d0417e89a3041a0912018c08f06c21e740518053066606c407f80d2805f009c3a288b70e5e004414d8001091612f4031811111721924367844304e2192c379864f0c4a20fc39d801d0e7e0d5c1b681ab0e820b6c047852b014613bc02981e103b2206c1044027916e1cbc101883f0e76007439f800b06da1d0414a875901fa00b40a480930251008e00e873f026e1084000847d004e008c1ab836d0e820b6c148819311ea068c3428273038605443be826c804f04dc210800108fa009c3fa86d70cce052a013c01d0e7e06c40d5802f004a17142ae87d48047008c09b8421000211f402b85e5107e00bc01285c50232009a017c01d0e7e0ecc17f87d4804f008c00085e5107e007439f81370006108423e85c500520e2c069876f0e7a02a407f849b039e197433286630fae20143be85fd0bf612ec291851908c2031c48481570155008e09b84210002009c011875f0d9e02a411b8580804f009c4c286d70cce07fc05082010e79009e00084bd03fd008e324866b026e000423e801d0e7e009c27784f50e7620fc0f081d904a2) (ReplayFast.packedGroup 6 0x1cfc000812703de072c3808301030a0792011c7150d121c6c32880110e5e1c3c1178001090a004c3a2842d055e007439f81850552053c22a82710046253c38082fd00531d04012c29106c20a82011c7170d161c6c32886670e1e1dec000848500420044397873502ba029410d80288043004c3a2801d0e7e0004005874b0d6e002401086bb0e820a440038333050e0cb411f82f10bce005c2c2844d04e225b438385e10e7611ec008872f043e0d8415086850d1e05443288223030a0f4c0d3821702f1008600e873f000e0024005874b0002179c00b85e100261d14008872f038e0314158842d0382087c0be814f005a253c0cb401783be1f3a004c00b0e9600040318009055e005c01085e10e760092010c001002e120c0048375055e014c006800b0e960044397806300fe008432e86630ec21eac2fd868b0e2a26b401180258392069404540238b2213d448188cf01ce096406f4021800607dc0f888ad0a9e09bc4d681b309e21c3c0b586d8802f014c00e873f002e00c401140178002037406782db00161d2c02a801d0e7e002417f8043001a004c3a280110e5e000c003842f002e0084138822d08aa0cac4b384af07161d042db835d0f0202dc4d240218012007439f82ff00020374008872f00261d1421781a9090a014c00082db00221cbc1b4820503e1002600e873f00a60034009874500221cbc005874b0002008424d802f0b3201dc004803300aa0094138848305b60da4152868f0d0e199c3c088ad13250096008872f00160004031802500cd00ce00e873f005e01dc2cc800900261d14010842d00860034005874b00221cbc001800700020314241803308aa019c195898f095e0614178874102da04bc3238649022a1b72019c00100261d14241801d0e7e00bc03b85990012008424d804300a60034008872f00161d2c138832100661cd42bc894f03ce049433081c102a61cf42f087830cba159c04b810a8067000424180cf00221cbc00e873f040607340ba81f10e8219941488361051100be0098745004210b400e873f008600bc13882870642004c3a280010906033c02980110e5e01f40188049008a00cc148875906c21cd415085790d1e198433389b48067007439f87410b3a090a017c00100261d14008872f08aa05f41544021803a1cfc021805300261d1400382b10b0a008401782a9033e020c018c00b0e960e8402a8037000100be0108001002205f43974021803a1cfc009874500221cbc000859900ee07f40048239006a00ba007c13f0f9d0036007800b0e96000425f8021057a263438a86890002121401e800d06d20a92014c0110e5e1cd40e6815d03c61a743b881ef01c6010411a400f8002121401e804b001e1a34014871b0cce0044397801d0e7e00040f88193025a1d02014c00f0d1a008415e803d00161d2c00084bf136216ec2cb873d005201640c987408053004410f400f800212140258021057a00f4005874b097e004439780030ce21b8438c86f90cca003a010c03d001a002c3a58001004212fc1cf8033131900860008485007a0034005874b097e004439780030096008415f860f0cde1c5c33186e10df2003e4d885bd0b761cec2c785470b2e1cf40f780510a5613bc01f81d9001e1cd2010c001090a008401e80290566004c3a280110e5e000c003801d0e7e0e2c19986bb065a1c1c3e7896d050e1d0411f82b105520a440a08047034e13bc0a984650dc21a34018402180161d2c00084bf00221cbc031812f0222008415e81910cae192c0c24021809e1a34006803d004200a4005874b000e007439f8001090a02d42f380c500620cb2027c00b0e96000425f80110e5e1c6433285bb0a961e5a010c00b0e96000425f80110e5e0ea4010860f0cb202f201ec2d7000100a601480110e5e014c04340358cc617ec0c24029807a014c005874b00221cbc00e873f0002033c02780350bce17840f8865d0cc61df42fd805700ba147c02f802880bb22e4000405780221cbc029804f00161d2c01e800105ae00d40f886630d1617ec332868d0cba1df4242800d097e000c028852b0166116c14f4051890a147c496403580a6013c008872f0f0e013c0098745019e007439f804300161d2c00084bf0b7a01e401a404f80020b5c242800b0e9612fc008872f0a96073c0e6873d0e6a15e40258055007e250a025c0110e5e073439a8579039e1cf42a8854b00020b5c006800b0e9612fc01f89430bc206fc0e8805902f21d041e98361110500fe27784f5037e07440ec403d8002151c2a7805300161d2c25f80110e5e00f415e8788807b151c2a7801d0e7e010c006800b0e96000425f80130e8a00fc154819f007900fe2a3854f003a1cfc006800b0e96000425f82ff007b033c16b8035006616ea01ac00105ae014c005874b097e0044397839f03e219943b0868d0e2a064c4d880b90e8100ce3078718801b002c3a58001097e0a9c009874500221cbc003801d0e7e09c415b82b9001a107c2a78547006a014c021845504ea00cc15482ff065604fc03581de806b002c3a58001097e00443978007003a1cfc199832f005a16ec38d86670f2d00b6180802c802f002c3a5858f0b2e07ac39e400d85720ad415b827100161d2c00084bf054e004c3a280110e5e001c00e873f002e01840ee873d001a1a3c38d8031006a0caa006c0610cce)) (q (ReplayFast.packedGroup 5 0xa0409c401380221cbc0e7800b0e96165c00e873f001a001c19782f106660e2c0018001097200e42dd870f0e36004c3cc86670876027200ac015003a1cfc00680070666002c3a580c500aa0e2c0008063098216f407c8716802b003400e873f000e0ccc19782ff03fa0ac4062800100161d2c02a80110e5e053c00f8744801b0034138800b0e96007439f8001002a1d1425c803900320e2c16382b103be004c4c64019801a001c00e873f0036006414287cf0561006e00a827105160b043a2803900421cf4000800b0e9612e400480110e5e001c00e873f026e007c00d85e70bc2153c0e681fb03a61f5439a8169047e074404d402180221cbc0e7874500720004005874b0972006e09b817a801b003400ac009000e046a006c00901ae0ab4138800b0e9600443978007003a1cfc0008745097200341c5828b0452005401c801b004213bc08484a90942252c10c81b90e2a066c368813a80430a5400480fb004203c436b81530ca200443978137007205c2006c00100161d2c3a284b904e2003439e85970b761c5436880218002002c3a584b900221cbc01c8820801b1d14138800d055a0024005874b00020a2c01c8005002612e407d8219131a005e08480f303b2075c0e8816680270004005874b09720044369872e801f04dc119400d80161d2c008872f000e007439f80010aba163c2d784a303821cf42f081cf001a1d14313871b0cce119c1c58a42801b002c3a580010bc20024008872f000e007439f811f024e010c015838b0e0d0026005874b000e007439f80010012008400680230b1e1c1c36481c1071609c437580cf0e1e1c5424187ab0d12240c1e9896700510036010800900261d14003800b0e96007439f8001001a0ccc197892f07160bfc15881c7059a113c23d82db016a08e4037400d8042002400680130e8a00443978003000e007439f800104e2161406787cf001e005c241838b07020b6c4b38741052203041ae86850d12009c3be86c3049a009608083d50811008e010800d00261d14008872f00161d2c00e873f0002008c01680cf005e1d043ac87350af20092016c0210012004c3a2800700161d2c00e873f00020ccc197838b101600b2012c3610522121424d800304e20a1c4a780250e021a14347868705e208fc0a8877d0cce180402d833d021e019401d818f109e27843b2402f8012004c3a28007003a1cfc2bb82fd06a20cbc380804d050e00c2011c001090a004c3a2842d000e002c3a5801d0e7e1c3c38a822f0d1200bc01180cf095e130422a814f04e200943a082fd06a21c040268031929e05d2017c71b0ca2199c008872f0e1e08bc0098745003a) (q (ReplayFast.packedGroup 4 0x17ec33286250716263c3a0821f11720d84101817110de028c0de81c301b6273a002c00d0012007439f8003008605dc3a280390002002c3a584b900a600443978137030d000e006800b0e96001c00e873f0002018c199832f07160bf417f8741000608fc0aa800500aa0b6c1ae8013016a07f4033812305621d1439e849b0972165c0108853134a09cc0de807a800b018c004801d0e7e0034003832f05fa0a54001823f02aa0bfc199838b125e1b2407d80110e5e002c3a58001038e0ac400287450972007c00785e10e6a0434079400581f60062001c01d0e7e0034003832f05fa0a5417f892f0666002407d80150026071c158801b0002007439f800b0e96001c004800d0d92001400a80030e7a004c19782ff0666071c15880170022007c397401781f6178400b4013803a1cfc0068007065e0bf43a082ff06660e2c004800b0e960044397800100aa02fc16d835d05660b3409c8745097200e44c687150e2e1c64368868b0d8e06840808409026e23b41ea4003803a1cfc0068007065e0bf43a082ff05e20ccc1c5800900161d2c008872f000600042cb81cf00260ac415981c7059a015416d887706ba04e437e87170e321d14211868b0d8e12e401c81a10049004e00e873f001a001c19782fd052a24bc00480fb0026006e3a2801981fa) (ReplayFast.packedGroup 1 0x20034004801d0e7e000c02181770e8a0044397813700161d2c25c8053000e00140fb86630ee616042a7803904a6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1984709 : (runProg 6 (evenMask 217) (s1984709,get4 s1984709 0) p1984709).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2187 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h12 h20 h32 h36 h58 h60 h92 h94 h96 h100 h122 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u36 (R u20 (R u12 Z161 12) 20) 36)
  have u7 := Z300
  have u71 := Z301
  have u76 := (R u12 Z546 12)
  have u84 := (R u20 Z970 20)
  have u28 := (R u92 Z1394 92)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3909 u32 32) u96 96)
  have u67 := (R (R Z3910 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u39 := (R (R Z4068 u32 32) u96 96)
  have u103 := (R (R Z4069 u32 32) u96 96)
  have u124 := (R (R (R Z4076 u32 32) u60 60) u96 96)
  have good : Claims4 f s1984709 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u92 Z1328 92),Z2438,Z3339⟩,⟨(R Z490 u76 76),(R Z1737 u33 33),(R u20 Z2651 20),Z3644⟩,⟨Z773,(R u121 Z2100 121),(R Z2830 u39 39),Z3837⟩,⟨Z1056,(R u101 Z2304 101),(R u121 Z3039 121),Z1056⟩⟩,⟨⟨Z267,(R Z1468 u30 30),(R u57 Z2490 57),Z3434⟩,⟨(R (R u12 Z569 12) u28 28),(R u36 (R Z1842 u4 4) 36),(R u101 Z2729 101),Z3707⟩,⟨(R u65 Z851 65),Z2152,Z2873,Z3882⟩,⟨(R u7 Z1139 7),Z2345,(R u121 Z3132 121),(R u7 Z1139 7)⟩⟩,⟨⟨(R u1 Z389 1),(R u94 Z1535 94),(R Z2565 u58 58),Z3477⟩,⟨Z653,(R u101 Z1932 101),Z2768,Z3759⟩,⟨Z897,Z2194,(R u57 Z2920 57),(R (R Z4071 u32 32) u96 96)⟩,⟨(R u20 Z1195 20),Z2370,(R u94 Z3194 94),(R u20 Z1195 20)⟩⟩,⟨⟨(R u12 Z452 12),(R Z1578 u32 32),Z2616,Z3566⟩,⟨(R u7 Z720 7),Z2031,Z2796,Z3791⟩,⟨(R Z943 u3 3),(R u36 (R u12 Z2232 12) 36),(R u121 Z2944 121),(R Z943 u3 3)⟩,⟨(R u121 Z1270 121),Z2395,Z3266,(R u121 Z1270 121)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R Z1363 u28 28),Z2456,Z3384⟩,⟨(R u12 Z497 12),(R (R Z1760 u97 97) u100 100),(R u36 Z2659 36),Z3654⟩,⟨Z799,Z2126,Z2839,Z3861⟩,⟨(R Z1072 u69 69),Z2325,(R u124 (R u92 Z3088 92) 124),(R Z1072 u69 69)⟩⟩,⟨⟨(R u71 Z320 71),(R Z1472 u30 30),(R u57 Z2503 57),Z3443⟩,⟨Z602,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u101 Z2742 101),Z3713⟩,⟨(R u20 Z865 20),Z2161,Z2881,Z3974⟩,⟨(R u71 Z1161 71),Z2349,(R u121 Z3142 121),(R u71 Z1161 71)⟩⟩,⟨⟨(R u65 Z421 65),(R u94 Z1545 94),Z2573,Z3509⟩,⟨(R Z676 u30 30),(R u101 Z1937 101),Z2773,Z3763⟩,⟨Z910,Z2201,(R u57 Z2924 57),(R (R Z4075 u32 32) u96 96)⟩,⟨(R (R Z1229 u84 84) u96 96),Z2375,Z3232,(R (R Z1229 u84 84) u96 96)⟩⟩,⟨⟨(R u12 Z456 12),Z1597,Z2630,Z3572⟩,⟨Z728,Z2053,Z2801,Z3821⟩,⟨(R (R Z966 u67 67) u84 84),(R u36 (R u12 Z2241 12) 36),(R u57 Z3011 57),(R (R Z966 u67 67) u84 84)⟩,⟨(R u121 Z1277 121),Z2409,Z3317,(R u121 Z1277 121)⟩⟩⟩,⟨⟨⟨(R Z61 u4 4),Z1367,Z2460,Z3390⟩,⟨(R Z519 u3 3),(R u36 Z1773 36),Z2674,Z3663⟩,⟨(R u1 Z814 1),(R Z2141 u58 58),(R Z2855 u103 103),Z3874⟩,⟨(R Z1102 u30 30),Z2333,(R u57 Z3106 57),(R Z1102 u30 30)⟩⟩,⟨⟨Z334,(R u94 Z1478 94),(R u121 Z2525 121),Z3451⟩,⟨(R Z625 u5 5),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2754,Z3719⟩,⟨(R u20 Z876 20),(R Z2168 u122 122),Z2886,Z4029⟩,⟨(R u71 Z1171 71),Z2359,(R u121 Z3150 121),(R u71 Z1171 71)⟩⟩,⟨⟨Z436,Z1553,(R Z2589 u122 122),Z3515⟩,⟨(R u94 Z688 94),Z1957,Z2784,Z3778⟩,⟨(R Z916 u84 84),Z2220,(R u57 Z2928 57),Z4146⟩,⟨(R u57 Z1244 57),Z2381,Z3236,(R u57 Z1244 57)⟩⟩,⟨⟨Z473,Z1712,Z2642,Z3578⟩,⟨(R u71 Z748 71),Z2064,Z2807,Z3827⟩,⟨(R (R u20 (R Z994 u4 4) 20) u28 28),(R u124 Z2261 124),(R u57 Z3015 57),(R (R u20 (R Z994 u4 4) 20) u28 28)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z2418,Z3324,(R (R (R Z1311 u28 28) u30 30) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u92 Z1373 92),(R Z2485 u128 128),Z3425⟩,⟨(R (R Z540 u67 67) u76 76),(R (R (R Z1817 u67 67) u97 97) u103 103),(R (R Z2696 u84 84) u100 100),Z3670⟩,⟨(R u65 Z843 65),Z2145,Z2861,Z3878⟩,⟨(R u94 Z1120 94),Z2340,(R u57 Z3117 57),(R u94 Z1120 94)⟩⟩,⟨⟨(R u71 Z368 71),(R u94 Z1531 94),Z2541,Z3458⟩,⟨Z635,(R u37 Z1912 37),Z2764,Z3746⟩,⟨(R u20 Z880 20),Z2187,(R Z2907 u128 128),Z4048⟩,⟨Z1182,Z2366,(R (R Z3181 u30 30) u58 58),Z1182⟩⟩,⟨⟨(R u12 Z444 12),Z1568,Z2594,Z3533⟩,⟨(R u7 Z707 7),Z2025,Z2791,Z3784⟩,⟨(R u20 Z922 20),(R u36 Z2225 36),(R u121 Z2937 121),Z4161⟩,⟨(R u57 Z1251 57),Z2388,(R Z3260 u128 128),(R u57 Z1251 57)⟩⟩,⟨⟨Z485,(R u36 Z1727 36),Z2646,Z3613⟩,⟨(R u12 Z759 12),(R u57 Z2076 57),Z2815,Z3831⟩,⟨Z1025,(R u37 Z2281 37),(R u124 (R u121 Z3029 121) 124),Z1025⟩,⟨(R u94 (R u92 Z1315 92) 94),(R Z2432 u103 103),Z3333,(R u94 (R u92 Z1315 92) 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1341,Z2439,Z3341⟩,⟨(R Z492 u76 76),Z1755,(R u36 Z2653 36),Z3651⟩,⟨(R u12 Z776 12),(R u121 Z2102 121),Z2833,Z3840⟩,⟨Z1058,(R u101 Z2307 101),(R u121 Z3040 121),Z1058⟩⟩,⟨⟨(R Z270 u5 5),(R Z1469 u30 30),(R u57 Z2493 57),Z3436⟩,⟨(R (R u12 (R Z570 u4 4) 12) u28 28),(R u36 (R Z1843 u4 4) 36),(R u101 Z2734 101),Z3708⟩,⟨(R u65 Z856 65),Z2154,Z2874,Z3883⟩,⟨(R u7 Z1145 7),Z2346,(R u121 Z3136 121),(R u7 Z1145 7)⟩⟩,⟨⟨(R u1 Z398 1),(R u94 Z1536 94),(R Z2567 u58 58),Z3479⟩,⟨Z663,(R u101 Z1934 101),Z2769,Z3760⟩,⟨Z899,Z2195,(R u57 Z2921 57),(R (R Z4072 u32 32) u96 96)⟩,⟨(R u20 Z1201 20),Z2372,(R u94 Z3204 94),(R u20 Z1201 20)⟩⟩,⟨⟨(R u12 Z453 12),Z1591,Z2618,Z3568⟩,⟨(R u7 Z722 7),(R Z2035 u39 39),Z2797,Z3792⟩,⟨Z958,(R u36 Z2234 36),(R (R u121 Z2945 121) u122 122),Z958⟩,⟨(R u121 Z1271 121),Z2401,Z3267,(R u121 Z1271 121)⟩⟩⟩,⟨⟨⟨Z35,(R Z1364 u28 28),Z2457,Z3385⟩,⟨(R u12 Z499 12),(R (R Z1761 u97 97) u100 100),(R u20 Z2660 20),Z3656⟩,⟨(R (R Z805 u76 76) u96 96),Z2135,Z2841,Z3866⟩,⟨Z1076,Z2329,(R u124 (R u92 Z3098 92) 124),Z1076⟩⟩,⟨⟨(R u71 Z321 71),Z1473,(R u121 Z2516 121),Z3445⟩,⟨Z605,(R u101 Z1891 101),(R u101 Z2746 101),Z3715⟩,⟨(R u20 Z866 20),(R Z2164 u122 122),Z2882,(R (R Z4002 u32 32) u96 96)⟩,⟨(R u71 Z1165 71),Z2351,(R u121 Z3143 121),(R u71 Z1165 71)⟩⟩,⟨⟨(R u65 Z424 65),(R u94 Z1546 94),Z2579,Z3510⟩,⟨(R Z677 u30 30),(R u101 Z1938 101),Z2776,Z3764⟩,⟨(R Z911 u84 84),Z2217,(R u57 Z2925 57),(R (R Z4077 u32 32) u96 96)⟩,⟨Z1235,Z2377,Z3233,Z1235⟩⟩,⟨⟨Z457,Z1598,Z2632,Z3574⟩,⟨(R u71 Z736 71),Z2057,Z2803,Z3823⟩,⟨(R u20 Z971 20),Z2250,(R u57 Z3012 57),(R u20 Z971 20)⟩,⟨(R u121 Z1279 121),Z2411,Z3319,(R u121 Z1279 121)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u92 Z1369 92),Z2461,Z3395⟩,⟨Z531,(R (R (R Z1791 u3 3) u33 33) u39 39),(R u124 Z2675 124),Z3665⟩,⟨(R u1 Z817 1),(R Z2142 u58 58),(R Z2856 u103 103),Z3875⟩,⟨(R u94 Z1107 94),Z2335,(R u57 Z3110 57),(R u94 Z1107 94)⟩⟩,⟨⟨(R u7 Z342 7),(R u94 Z1482 94),(R u121 Z2529 121),Z3452⟩,⟨Z626,Z1905,Z2755,Z3721⟩,⟨(R u20 Z877 20),(R Z2169 u122 122),Z2888,Z4033⟩,⟨(R u71 Z1172 71),Z2361,Z3158,(R u71 Z1172 71)⟩⟩,⟨⟨Z440,Z1564,(R Z2591 u122 122),Z3524⟩,⟨(R u94 Z690 94),Z2011,Z2786,Z3780⟩,⟨Z917,Z2221,(R (R u57 Z2929 57) u58 58),Z4153⟩,⟨(R u57 Z1245 57),Z2382,Z3237,(R u57 Z1245 57)⟩⟩,⟨⟨Z476,(R u36 Z1724 36),Z2643,Z3579⟩,⟨(R u71 Z749 71),(R u57 Z2067 57),Z2808,Z3828⟩,⟨(R (R u20 (R Z995 u4 4) 20) u28 28),(R (R Z2271 u76 76) u100 100),(R u124 (R u121 Z3026 121) 124),(R (R u20 (R Z995 u4 4) 20) u28 28)⟩,⟨(R (R Z1312 u28 28) u58 58),Z2420,Z3325,(R (R Z1312 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1393,(R Z2486 u128 128),Z3427⟩,⟨(R (R Z541 u67 67) u76 76),(R u36 Z1830 36),Z2700,Z3675⟩,⟨(R u65 Z845 65),Z2147,Z2863,Z3879⟩,⟨Z1125,Z2341,(R u57 Z3118 57),Z1125⟩⟩,⟨⟨(R u71 Z369 71),(R u94 Z1532 94),Z2551,Z3463⟩,⟨(R Z647 u69 69),(R u37 Z1913 37),Z2765,Z3752⟩,⟨Z882,Z2190,(R Z2910 u128 128),Z4049⟩,⟨(R u20 Z1183 20),Z2367,(R (R Z3183 u30 30) u58 58),(R u20 Z1183 20)⟩⟩,⟨⟨Z446,Z1569,Z2613,Z3550⟩,⟨(R u7 Z710 7),(R u36 Z2028 36),Z2792,Z3786⟩,⟨(R u20 Z924 20),(R u12 Z2227 12),(R u121 Z2939 121),(R u20 Z924 20)⟩,⟨(R u57 Z1253 57),Z2389,(R Z3261 u128 128),(R u57 Z1253 57)⟩⟩,⟨⟨Z486,(R u36 Z1728 36),Z2647,Z3620⟩,⟨(R u12 Z765 12),(R u57 Z2080 57),Z2819,Z3832⟩,⟨Z1028,(R u37 Z2287 37),(R u121 Z3036 121),Z1028⟩,⟨(R u94 Z1319 94),(R Z2433 u103 103),Z3335,(R u94 Z1319 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1358,Z2449,Z3375⟩,⟨Z493,Z1756,(R u20 Z2654 20),Z3652⟩,⟨(R Z782 u32 32),(R u121 Z2106 121),Z2834,Z3841⟩,⟨Z1067,(R u101 Z2313 101),(R u121 Z3041 121),Z1067⟩⟩,⟨⟨Z288,(R Z1470 u30 30),(R u57 Z2497 57),Z3437⟩,⟨(R (R u12 (R Z571 u4 4) 12) u28 28),(R u36 (R Z1844 u4 4) 36),(R u101 Z2738 101),Z3710⟩,⟨Z859,Z2156,Z2875,Z3886⟩,⟨(R u7 Z1148 7),Z2347,(R u121 Z3137 121),(R u7 Z1148 7)⟩⟩,⟨⟨(R u65 Z415 65),(R u94 Z1543 94),Z2568,Z3501⟩,⟨Z665,(R u101 Z1935 101),Z2770,Z3761⟩,⟨Z908,Z2198,(R u57 Z2922 57),(R (R Z4073 u32 32) u96 96)⟩,⟨(R Z1206 u32 32),Z2373,(R (R Z3205 u122 122) u128 128),(R Z1206 u32 32)⟩⟩,⟨⟨(R u12 Z454 12),Z1592,Z2619,Z3569⟩,⟨(R u7 Z723 7),Z2051,Z2798,Z3816⟩,⟨Z961,(R u12 Z2236 12),Z2999,Z961⟩,⟨(R u121 Z1274 121),(R Z2406 u39 39),Z3272,(R u121 Z1274 121)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z1365 u28 28),Z2458,Z3386⟩,⟨(R u12 Z500 12),(R (R Z1762 u97 97) u100 100),(R u36 (R u20 Z2663 20) 36),Z3658⟩,⟨(R (R Z809 u76 76) u96 96),(R Z2138 u58 58),Z2843,Z3868⟩,⟨Z1089,Z2330,(R (R u124 (R Z3099 u122 122) 124) u128 128),Z1089⟩⟩,⟨⟨(R u71 Z330 71),(R u94 Z1475 94),(R u121 Z2519 121),Z3446⟩,⟨Z609,(R u101 Z1892 101),Z2748,Z3716⟩,⟨(R u20 Z868 20),(R Z2166 u122 122),Z2884,Z4011⟩,⟨(R u71 Z1167 71),Z2356,(R u121 Z3144 121),(R u71 Z1167 71)⟩⟩,⟨⟨(R u65 Z427 65),(R (R u94 Z1547 94) u96 96),Z2583,Z3512⟩,⟨(R Z678 u30 30),(R u101 Z1939 101),Z2780,Z3775⟩,⟨(R Z912 u84 84),Z2218,(R u57 Z2926 57),(R (R Z4078 u32 32) u96 96)⟩,⟨(R u57 Z1239 57),Z2378,Z3234,(R u57 Z1239 57)⟩⟩,⟨⟨Z459,(R Z1600 u96 96),Z2633,Z3575⟩,⟨(R u71 Z740 71),(R (R Z2059 u100 100) u103 103),Z2805,Z3824⟩,⟨(R (R u20 (R Z991 u4 4) 20) u28 28),(R u124 Z2252 124),(R u57 Z3013 57),(R (R u20 (R Z991 u4 4) 20) u28 28)⟩,⟨Z1288,Z2414,Z3321,Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u92 Z1370 92),(R Z2482 u128 128),Z3397⟩,⟨Z535,(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103),(R u124 Z2678 124),Z3666⟩,⟨Z833,(R Z2143 u58 58),(R Z2858 u103 103),Z3876⟩,⟨(R u94 Z1113 94),Z2336,(R u57 Z3111 57),(R u94 Z1113 94)⟩⟩,⟨⟨(R u7 Z343 7),(R u94 Z1483 94),(R u121 Z2532 121),Z3454⟩,⟨Z628,(R u37 Z1906 37),Z2758,Z3722⟩,⟨(R u20 Z878 20),Z2170,Z2897,(R (R Z4035 u32 32) u96 96)⟩,⟨(R u71 Z1174 71),Z2362,(R Z3179 u58 58),(R u71 Z1174 71)⟩⟩,⟨⟨(R u12 Z441 12),Z1565,(R Z2592 u122 122),Z3525⟩,⟨(R u94 Z697 94),(R u36 Z2022 36),Z2788,Z3782⟩,⟨(R u20 Z919 20),Z2222,(R u121 Z2935 121),Z4154⟩,⟨(R u57 Z1248 57),Z2383,(R Z3258 u128 128),(R u57 Z1248 57)⟩⟩,⟨⟨Z483,(R u36 Z1725 36),Z2644,Z3589⟩,⟨(R u71 Z751 71),(R u57 Z2070 57),Z2811,Z3829⟩,⟨(R (R u20 (R Z996 u4 4) 20) u28 28),Z2276,(R u124 (R u121 Z3027 121) 124),(R (R u20 (R Z996 u4 4) 20) u28 28)⟩,⟨(R (R Z1313 u30 30) u58 58),Z2427,Z3327,(R (R Z1313 u30 30) u58 58)⟩⟩⟩,⟨⟨⟨Z261,(R u124 (R u92 Z1424 92) 124),(R Z2487 u128 128),Z3432⟩,⟨(R u12 Z547 12),(R u36 Z1839 36),(R u37 Z2703 37),Z3677⟩,⟨(R u65 Z847 65),Z2148,Z2867,Z3880⟩,⟨(R u7 Z1135 7),Z2342,(R u57 Z3123 57),(R u7 Z1135 7)⟩⟩,⟨⟨(R u71 Z370 71),(R u94 Z1533 94),(R Z2562 u58 58),Z3469⟩,⟨(R Z651 u69 69),(R u37 Z1914 37),Z2766,Z3753⟩,⟨Z883,Z2191,(R Z2911 u128 128),(R (R Z4050 u32 32) u96 96)⟩,⟨(R u20 Z1189 20),Z2368,(R (R Z3184 u30 30) u58 58),(R u20 Z1189 20)⟩⟩,⟨⟨Z450,Z1571,Z2614,Z3563⟩,⟨(R u7 Z713 7),(R u36 Z2029 36),Z2793,Z3787⟩,⟨(R u20 Z926 20),(R u36 Z2228 36),(R u121 Z2940 121),(R u20 Z926 20)⟩,⟨(R u121 Z1265 121),Z2392,(R Z3262 u128 128),(R u121 Z1265 121)⟩⟩,⟨⟨(R Z487 u76 76),Z1730,Z2648,Z3632⟩,⟨(R u12 Z769 12),(R u121 Z2093 121),Z2824,Z3833⟩,⟨Z1032,(R u37 Z2291 37),(R u121 Z3037 121),Z1032⟩,⟨(R u94 (R u92 Z1325 92) 94),(R Z2434 u103 103),Z3337,(R u94 (R u92 Z1325 92) 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z1362 u28 28),Z2451,Z3382⟩,⟨(R u12 Z496 12),Z1758,(R u36 (R u20 Z2657 20) 36),Z3653⟩,⟨Z788,Z2117,Z2837,Z3854⟩,⟨(R Z1070 u69 69),(R u101 Z2316 101),(R u124 (R u92 Z3087 92) 124),(R Z1070 u69 69)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R Z1471 u30 30),(R u57 Z2499 57),Z3439⟩,⟨(R (R u12 (R Z572 u4 4) 12) u28 28),(R u37 Z1875 37),(R u101 Z2740 101),Z3712⟩,⟨Z864,Z2158,Z2880,(R (R Z3965 u32 32) u96 96)⟩,⟨(R u7 Z1149 7),Z2348,(R u121 Z3138 121),(R u7 Z1149 7)⟩⟩,⟨⟨(R u65 Z418 65),(R u94 Z1544 94),Z2570,Z3508⟩,⟨(R Z675 u30 30),(R u101 Z1936 101),Z2771,Z3762⟩,⟨Z909,Z2200,(R u57 Z2923 57),(R (R Z4074 u32 32) u96 96)⟩,⟨Z1224,Z2374,Z3211,Z1224⟩⟩,⟨⟨(R u12 Z455 12),Z1594,Z2623,Z3570⟩,⟨(R u7 Z725 7),Z2052,Z2799,Z3820⟩,⟨(R (R Z964 u67 67) u84 84),(R u36 (R u12 Z2238 12) 36),(R u57 Z3010 57),(R (R Z964 u67 67) u84 84)⟩,⟨(R u121 Z1276 121),(R Z2408 u39 39),Z3278,(R u121 Z1276 121)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z1366 u28 28),Z2459,Z3388⟩,⟨(R u12 Z503 12),Z1765,(R u36 (R u20 Z2666 20) 36),Z3660⟩,⟨Z811,(R Z2140 u58 58),Z2850,Z3873⟩,⟨Z1095,Z2332,Z3105,Z1095⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u94 Z1477 94),(R u121 Z2523 121),Z3449⟩,⟨(R Z621 u5 5),(R u101 Z1901 101),Z2753,Z3718⟩,⟨(R u20 Z875 20),(R Z2167 u122 122),Z2885,(R (R Z4019 u32 32) u96 96)⟩,⟨(R u71 Z1169 71),Z2358,(R u121 Z3149 121),(R u71 Z1169 71)⟩⟩,⟨⟨(R u65 Z428 65),(R (R u94 Z1549 94) u96 96),(R Z2588 u122 122),Z3514⟩,⟨(R u94 Z681 94),(R u101 Z1941 101),Z2781,Z3776⟩,⟨(R Z914 u84 84),Z2219,(R u57 Z2927 57),Z4145⟩,⟨(R u57 Z1242 57),Z2379,Z3235,(R u57 Z1242 57)⟩⟩,⟨⟨Z460,(R Z1603 u96 96),Z2641,Z3577⟩,⟨(R u71 Z742 71),(R (R Z2060 u100 100) u103 103),Z2806,Z3826⟩,⟨(R (R u20 Z992 20) u28 28),(R u124 Z2255 124),(R u57 Z3014 57),(R (R u20 Z992 20) u28 28)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z2415,Z3322,(R (R (R Z1310 u28 28) u30 30) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u92 Z1372 92),(R Z2484 u128 128),Z3424⟩,⟨Z538,(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),(R u124 Z2684 124),Z3668⟩,⟨(R u65 Z840 65),Z2144,Z2859,Z3877⟩,⟨(R u94 Z1119 94),Z2339,(R u57 Z3112 57),(R u94 Z1119 94)⟩⟩,⟨⟨(R Z360 u4 4),Z1499,(R Z2537 u97 97),Z3456⟩,⟨Z629,(R u37 Z1910 37),Z2762,Z3724⟩,⟨(R u20 Z879 20),Z2185,(R Z2906 u128 128),Z4044⟩,⟨(R u71 Z1175 71),Z2365,(R (R Z3180 u30 30) u58 58),(R u71 Z1175 71)⟩⟩,⟨⟨(R u12 Z443 12),Z1566,(R Z2593 u122 122),Z3530⟩,⟨Z700,(R u36 Z2023 36),Z2790,Z3783⟩,⟨(R u20 Z921 20),Z2223,(R u121 Z2936 121),Z4156⟩,⟨(R u57 Z1250 57),Z2385,(R Z3259 u128 128),(R u57 Z1250 57)⟩⟩,⟨⟨Z484,(R u36 Z1726 36),Z2645,Z3612⟩,⟨Z758,(R u57 Z2074 57),Z2813,Z3830⟩,⟨Z1024,(R u37 Z2278 37),(R u124 (R u121 Z3028 121) 124),Z1024⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z2430 u103 103),Z3328,(R (R (R Z1314 u28 28) u30 30) u58 58)⟩⟩⟩,⟨⟨⟨Z264,(R (R u92 (R (R Z1441 u76 76) u84 84) 92) u96 96),Z2488,Z3433⟩,⟨(R (R u12 (R Z567 u4 4) 12) u28 28),(R u36 (R Z1841 u4 4) 36),(R u37 Z2716 37),Z3689⟩,⟨(R u65 Z849 65),Z2150,Z2868,Z3881⟩,⟨(R u7 Z1137 7),Z2343,(R u57 Z3124 57),(R u7 Z1137 7)⟩⟩,⟨⟨Z387,(R u94 Z1534 94),(R Z2563 u58 58),Z3471⟩,⟨Z652,Z1931,Z2767,Z3756⟩,⟨Z884,Z2193,(R u57 Z2919 57),(R (R Z4070 u32 32) u96 96)⟩,⟨(R u20 Z1194 20),Z2369,(R u94 Z3193 94),(R u20 Z1194 20)⟩⟩,⟨⟨(R u12 Z451 12),Z1572,Z2615,Z3564⟩,⟨(R u7 Z716 7),(R u36 Z2030 36),Z2794,Z3789⟩,⟨Z932,(R u12 Z2230 12),(R u121 Z2942 121),Z932⟩,⟨(R u121 Z1268 121),Z2394,Z3263,(R u121 Z1268 121)⟩⟩,⟨⟨(R Z489 u76 76),Z1732,(R u36 Z2650 36),Z3635⟩,⟨(R u12 Z771 12),(R u121 Z2096 121),(R Z2829 u39 39),Z3835⟩,⟨(R Z1046 u5 5),(R u37 Z2296 37),(R u121 Z3038 121),(R Z1046 u5 5)⟩,⟨(R u94 (R u92 Z1326 92) 94),Z2435,Z3338,(R u94 (R u92 Z1326 92) 94)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1984709 ok1984709)
