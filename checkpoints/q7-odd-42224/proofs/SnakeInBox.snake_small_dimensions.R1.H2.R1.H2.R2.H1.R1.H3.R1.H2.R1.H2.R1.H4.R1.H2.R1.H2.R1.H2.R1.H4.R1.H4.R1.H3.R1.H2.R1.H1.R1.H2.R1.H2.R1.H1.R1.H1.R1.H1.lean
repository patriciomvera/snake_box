import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s2368220 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 16174686353) (lf 123709890978005) (lf 140204578693311)) (node (lf 12013707411) (lf 69823350956087) (lf 1859747) (lf 3178821)) (node (lf 981886983952621714) (lf 12101532530700077023240) (lf 68726792429613) (lf 3391869)) (node (lf 1499303) (lf 14430134419) (lf 2007219) (lf 1499303))) (node (node (lf 7231862348606289805445) (lf 11437260579116744491030) (lf 8265136760400524181660) (lf 141304224686273)) (node (lf 117108525703317) (lf 105015911309471) (lf 16040927399) (lf 3195219)) (node (lf 990895282651824268) (lf 15705260236) (lf 139104127590573) (lf 105563585773596)) (node (lf 102816082649251) (lf 1540282755446358086) (lf 2089207) (lf 102816082649251))) (node (node (lf 42334217805837) (lf 105016045559979) (lf 123710025162911) (lf 3383707)) (node (lf 118209782210711) (lf 1153027620231151792) (lf 15638241481) (lf 3490145)) (node (lf 53328528793629) (lf 15906480269) (lf 17114718443) (lf 2080894)) (node (lf 3288719403) (lf 123709622493337) (lf 8255135803) (lf 3288719403))) (node (node (lf 5436088337) (lf 68723839311901) (lf 123710025179345) (lf 3326245)) (node (lf 118757524668552) (lf 125907571875973) (lf 15906726059) (lf 3457393)) (node (lf 1351717) (lf 132505178546321) (lf 9445818464107210014896) (lf 1351717)) (node (lf 62126769446957) (lf 9224371956933029675162) (lf 141304224768189) (lf 62126769446957)))) (node (node (node (lf 10872832132) (lf 3959840803) (lf 121510733455517) (lf 9445881521099734106302)) (node (lf 14161207443) (lf 69823216672815) (lf 13134568226422340206660) (lf 3227975)) (node (lf 18143888187405) (lf 114912455614601) (lf 139104396091627) (lf 3506557)) (node (lf 96768164659336) (lf 1531274456545771588) (lf 2023603) (lf 96768164659336))) (node (node (lf 84122371432581) (lf 1107989974220161190) (lf 53332690034775) (lf 1157564758318907584)) (node (lf 954848892909928580) (lf 140200551833775) (lf 1108016365787955398) (lf 3473749)) (node (lf 6375612447) (lf 6241755205) (lf 9298240007368015970476) (lf 109962706092076)) (node (lf 33538393350181) (lf 119311441748167) (lf 2023607) (lf 33538393350181))) (node (node (lf 95118293049477) (lf 9224227824150619963546) (lf 140202699612319) (lf 3211535)) (node (lf 1253401) (lf 46734412161093) (lf 1908937) (lf 3391845)) (node (lf 53330676293661) (lf 62128917192781) (lf 62129856913489) (lf 131953878499386)) (node (lf 7449600047) (lf 1008925627905638552) (lf 16980598971) (lf 7449600047))) (node (node (lf 11879456905) (lf 106115557187741) (lf 1153045214564942040) (lf 3522861)) (node (lf 50031738724379) (lf 1026932878649892996) (lf 62129722712165) (lf 3506547)) (node (lf 11611185315) (lf 1080978823225868432) (lf 9445818463007429755056) (lf 11611185315)) (node (lf 132503030849709) (lf 53332555816989) (lf 9445872513900345131228) (lf 132503030849709)))) (node (node (node (lf 11074084997) (lf 12282388627) (lf 123709890928797) (lf 9408965512754617893054)) (node (lf 46730922074131) (lf 106115691405471) (lf 130307497681093) (lf 3490121)) (node (lf 121506572230805) (lf 8560262138234951729288) (lf 139104127639725) (lf 3408255)) (node (lf 127555161325704) (lf 121510330671253) (lf 1859795) (lf 127555161325704))) (node (node (lf 13490004101) (lf 4362526745) (lf 69825498701855) (lf 3227907)) (node (lf 87421443301523) (lf 9371806279240076607646) (lf 1108016365787725990) (lf 3424599)) (node (lf 6375596055) (lf 14832771277) (lf 69826572574767) (lf 1572928)) (node (lf 97318390292621) (lf 9076770979996205891734) (lf 8523849851) (lf 97318390292621))) (node (node (lf 148437157003280) (lf 35738222026797) (lf 1843297) (lf 3195163)) (node (lf 1677893641) (lf 55530236715013) (lf 1925227) (lf 3539301)) (node (lf 3422855203) (lf 62128917192721) (lf 13577312605488510795824) (lf 139652204838996)) (node (lf 11745452199) (lf 1794139) (lf 16846250171) (lf 11745452199))) (node (node (lf 1543675923) (lf 106115557073053) (lf 1859683) (lf 3440955)) (node (lf 102815008792731) (lf 21878194247) (lf 68726792478765) (lf 3424633)) (node (lf 15369281669) (lf 5704933395) (lf 811091) (lf 15369281669)) (node (lf 12953460909) (lf 68725987057749) (lf 9335178535360133824700) (lf 12953460909)))) (node (node (node (lf 13221601413) (lf 1499191) (lf 139103053717709) (lf 141304358904033)) (node (lf 86321931657363) (lf 140200686117047) (lf 9003074085041039229092) (lf 3342667)) (node (lf 846763051944411276) (lf 181426532859980) (lf 139104396091597) (lf 1245208)) (node (lf 58827831877675) (lf 9002984002601856041108) (lf 16980549861) (lf 58827831877675))) (node (node (lf 13490135177) (lf 94905178124558541550665770) (lf 123710025195735) (lf 3350935)) (node (lf 118208171548823) (lf 106115691421873) (lf 62129454227529) (lf 3342687)) (node (lf 12819095703) (lf 15906480325) (lf 140203907735787) (lf 1835104)) (node (lf 8707709976289488486564) (lf 119311441764505) (lf 8523833451) (lf 8707709976289488486564))) (node (node (lf 11678236816) (lf 68723570860077) (lf 1585320401457250336) (lf 3424547)) (node (lf 119307280507017) (lf 117111747322053) (lf 7449960491) (lf 3309935)) (node (lf 11476967587) (lf 123709085556881) (lf 132507192107185) (lf 139653278580836)) (node (lf 16040452263) (lf 14967087323) (lf 1711436586065690716) (lf 16040452263))) (node (node (lf 1812127763) (lf 864795044787617948) (lf 1876195) (lf 3440961)) (node (lf 102815008776339) (lf 44535120453701) (lf 68727060930637) (lf 3539321)) (node (lf 12282290339) (lf 14430150867) (lf 2023669) (lf 12282290339)) (node (lf 132504104607917) (lf 68725987057693) (lf 1720444884832075838) (lf 132504104607917))))) (node (node (node (node (lf 1204357) (lf 132504104607889) (lf 139103322218715) (lf 140204310257855)) (node (lf 14161191059) (lf 69823216705591) (lf 1876069) (lf 3195205)) (node (lf 1286173) (lf 12101532530700077006856) (lf 59930162339885) (lf 3416479)) (node (lf 12282290339) (lf 14698569875) (lf 2056439) (lf 12282290339))) (node (node (lf 1122313) (lf 105015642841239) (lf 9298167940976811344028) (lf 141304224555201)) (node (lf 117108257235077) (lf 140200551866551) (lf 16040878279) (lf 3375445)) (node (lf 1302559) (lf 1679437) (lf 130307497500845) (lf 125354795368476)) (node (lf 1053937981860438178) (lf 1540282755446358038) (lf 17114783959) (lf 1053937981860438178))) (node (node (lf 95118293082253) (lf 7010609527555859234970) (lf 140202833862815) (lf 3227913)) (node (lf 819742003801809042) (lf 140750441922736) (lf 1908965) (lf 3514795)) (node (lf 53328528793625) (lf 1712209) (lf 17114718383) (lf 105565599039546)) (node (lf 4228259887) (lf 119311307448473) (lf 17114833147) (lf 4228259887))) (node (node (lf 5436219409) (lf 68723570745373) (lf 123709890961617) (lf 3211559)) (node (lf 1269787) (lf 125908377247941) (lf 16040943787) (lf 3482023)) (node (lf 55528357404707) (lf 132506252353681) (lf 8892402629997261095088) (lf 55528357404707)) (node (lf 62125695672337) (lf 1810525) (lf 139105067180221) (lf 62125695672337)))) (node (node (node (lf 2483200005) (lf 3959840787) (lf 139103053766813) (lf 9445881521099733975230)) (node (lf 12013756563) (lf 69823216672799) (lf 13134568226422340206628) (lf 3293511)) (node (lf 33537319477269) (lf 8560262142083443769540) (lf 132507057873069) (lf 3539325)) (node (lf 127555161342116) (lf 1531274456545771540) (lf 2056419) (lf 127555161342116))) (node (node (lf 9731907717) (lf 1107989974220161174) (lf 69825498701915) (lf 1157563658807279808)) (node (lf 1237015) (lf 140200551833759) (lf 1108016365787955366) (lf 3490133)) (node (lf 2080595991) (lf 7315628109) (lf 9298226494919463764140) (lf 125355869110316)) (node (lf 90673421238057828838834188) (lf 122610110881943) (lf 16577650871) (lf 90673421238057828838834188))) (node (node (lf 112711552966797) (lf 9224218816401005428890) (lf 1008928926708973726) (lf 3244303)) (node (lf 1677910037) (lf 55530505183301) (lf 16175145189) (lf 3424613)) (node (lf 53328528744465) (lf 62128917192777) (lf 62129722695761) (lf 125357748158536)) (node (lf 11879702699) (lf 977398781112287384) (lf 17114816747) (lf 11879702699))) (node (node (lf 14026940553) (lf 139101174472891) (lf 1153045214564942032) (lf 3359031)) (node (lf 10404224882845128286226) (lf 1026937276964839556) (lf 62129722712109) (lf 3252619)) (node (lf 15369281699) (lf 1728595) (lf 1007715) (lf 15369281699)) (node (lf 12953460911) (lf 68725718605909) (lf 9445872513900345131196) (lf 12953460911)))) (node (node (node (lf 13221568645) (lf 12550824099) (lf 139103322218701) (lf 141304359002353)) (node (lf 46731190509587) (lf 140200686117051) (lf 130307766132933) (lf 3162443)) (node (lf 103914386137229) (lf 8560262142083443769480) (lf 139104396091621) (lf 3441023)) (node (lf 1400875) (lf 9003002018649834406084) (lf 1859763) (lf 1400875))) (node (node (lf 10268844169) (lf 532535) (lf 69825364451415) (lf 3252619)) (node (lf 100615582834835) (lf 1581121) (lf 1108016365385072806) (lf 3490135)) (node (lf 10671579287) (lf 15906513101) (lf 1648379043718709294) (lf 1638472)) (node (lf 130303739125901) (lf 9076798001593970114710) (lf 8389615723) (lf 130303739125901))) (node (node (lf 1302673) (lf 35738222026781) (lf 53332689952801) (lf 3326235)) (node (lf 2214797321) (lf 55531042086981) (lf 7449976939) (lf 3457387)) (node (lf 2886000675) (lf 12396644407632368042000) (lf 13577312605488242360368) (lf 131956428636256)) (node (lf 12819226795) (lf 6376104027) (lf 16846119099) (lf 12819226795))) (node (node (lf 1812111379) (lf 139101174472877) (lf 7181475939) (lf 3522875)) (node (lf 120407194837147) (lf 14430052551) (lf 68727060930661) (lf 3449251)) (node (lf 1026915284114751620) (lf 6107619411) (lf 811059) (lf 1026915284114751620)) (node (lf 11879686289) (lf 53332555767837) (lf 9445872510601273245884) (lf 11879686289)))) (node (node (node (lf 11074183301) (lf 4228309043) (lf 121510330736797) (lf 141304358904001)) (node (lf 117108257235091) (lf 140200686117039) (lf 8707908163813707907236) (lf 3440973)) (node (lf 990878240020267148) (lf 1794253) (lf 139104396091565) (lf 94568469331996)) (node (lf 96218878664867) (lf 9003002017000365523092) (lf 16980549845) (lf 96218878664867))) (node (node (lf 900803498022609028) (lf 94905178124558541550665754) (lf 140202833862875) (lf 3416479)) (node (lf 118209782161559) (lf 141300197744829) (lf 7047258185) (lf 3375457)) (node (lf 14966579351) (lf 13758931085) (lf 17114734831) (lf 1867876)) (node (lf 8707655931444491223180) (lf 123709622509721) (lf 8523833435) (lf 8707655931444491223180))) (node (node (lf 1187857) (lf 68723570860061) (lf 1585320401323032608) (lf 3522851)) (node (lf 84122707067016) (lf 125907840344261) (lf 109412288176133265261609002) (lf 3342703)) (node (lf 11476983971) (lf 132505178579089) (lf 132507191877809) (lf 139654889193596)) (node (lf 16040583343) (lf 14832853203) (lf 1711436586065690684) (lf 16040583343))) (node (node (lf 5570256915) (lf 1135011022429847708) (lf 15772459235) (lf 3506497)) (node (lf 120409073901723) (lf 57729796874311) (lf 68727060930605) (lf 3187075)) (node (lf 1368227) (lf 14698586323) (lf 2056437) (lf 1368227)) (node (lf 132503030833297) (lf 68725718556749) (lf 1720444884831944766) (lf 132503030833297))))) (node (node (node (node (lf 1335429) (lf 1466419) (lf 123709890977949) (lf 140203773386943)) (node (lf 10403111059) (lf 69823216705583) (lf 57731139264581) (lf 3162439)) (node (lf 18143888236565) (lf 119310502125765) (lf 68726792233005) (lf 3441021)) (node (lf 11208532105) (lf 1744981) (lf 2023651) (lf 11208532105))) (node (node (lf 40133852274697) (lf 105015642742935) (lf 9298167940976408625308) (lf 141303419248833)) (node (lf 117108525670533) (lf 140200551866543) (lf 16577847495) (lf 3391829)) (node (lf 2214846487) (lf 5436448837) (lf 139104127393965) (lf 1409068)) (node (lf 1053944579064422562) (lf 1540278906820018198) (lf 17114783927) (lf 1053944579064422562))) (node (node (lf 112710479126669) (lf 9224227824150620029098) (lf 140202699612375) (lf 3326217)) (node (lf 963857191877664914) (lf 140750441906352) (lf 16175145161) (lf 3195235)) (node (lf 53328528777241) (lf 53331750395977) (lf 1144046262788374702) (lf 109963645616186)) (node (lf 7449485359) (lf 123709622395033) (lf 16980599019) (lf 7449485359))) (node (node (lf 9731940489) (lf 11658630518499585654812) (lf 141302345441489) (lf 3309863)) (node (lf 32437673631771) (lf 125908377182341) (lf 9224444023324234498218) (lf 3359091)) (node (lf 55528357404677) (lf 1080987069898653896) (lf 9445818464107209818288) (lf 55528357404677)) (node (lf 11879702701) (lf 53332555817045) (lf 141304224522429) (lf 11879702701)))) (node (node (node (lf 4630683653) (lf 12550856883) (lf 123709890928845) (lf 9445881521099197104318)) (node (lf 7748434236364146507923) (lf 106115691405495) (lf 13134550210374361710628) (lf 3342663)) (node (lf 51129237020685) (lf 7969930299079227113608) (lf 139104127639781) (lf 3359103)) (node (lf 127554490237064) (lf 1531270608053633044) (lf 2056403) (lf 127554490237064))) (node (node (lf 10268778629) (lf 1107986125593821334) (lf 69825498701911) (lf 3187075)) (node (lf 47832446984211) (lf 7084410014100092207262) (lf 1071984269831225510) (lf 3359063)) (node (lf 6375596059) (lf 100344827939109294114897932) (lf 1957999) (lf 1490998)) (node (lf 90673421238059478307602444) (lf 9076798002144061571270) (lf 3080296) (lf 90673421238059478307602444))) (node (node (lf 918828891648401540) (lf 9224227823600260169882) (lf 1144037465621479582) (lf 3293455)) (node (lf 2214797335) (lf 55531042054213) (lf 15638241481) (lf 3457381)) (node (lf 87045020344130017658339344) (lf 53331750363153) (lf 13577312605488510992464) (lf 131954818023496)) (node (lf 12819243183) (lf 1008925627905540248) (lf 17114816731) (lf 12819243183))) (node (node (lf 14027202705) (lf 103916399599773) (lf 1153045214564909264) (lf 3522871)) (node (lf 10404368998033204142098) (lf 1630279) (lf 68726792478821) (lf 3375481)) (node (lf 11611185285) (lf 5839167571) (lf 1007699) (lf 11611185285)) (node (lf 16174686383) (lf 51133398294557) (lf 9445872513900345000124) (lf 16174686383)))) (node (node (node (lf 10000375941) (lf 12550824083) (lf 123709890863261) (lf 141304359002337)) (node (lf 46731190542357) (lf 106115691372719) (lf 130307497435301) (lf 3195211)) (node (lf 121506572181645) (lf 8560262142083443753096) (lf 132507057823949) (lf 3506559)) (node (lf 32438747504683) (lf 8117540287063797563540) (lf 1728691) (lf 32438747504683))) (node (node (lf 110511187435657) (lf 450585) (lf 69825364418591) (lf 3293443)) (node (lf 118207768879251) (lf 4362592317) (lf 1908841) (lf 3359067)) (node (lf 12819095707) (lf 14027432077) (lf 1648386740300103726) (lf 1736788)) (node (lf 103915460010125) (lf 123709622509781) (lf 8389615707) (lf 103915460010125))) (node (node (lf 1433745) (lf 68723839311931) (lf 1585320401457348688) (lf 3178785)) (node (lf 84122774184073) (lf 55531042021381) (lf 7315742763) (lf 3211631)) (node (lf 87650737709102135901454371) (lf 132505178579145) (lf 13577312604388730732592) (lf 131956697071716)) (node (lf 16040452267) (lf 6376087579) (lf 2072701) (lf 16040452267))) (node (node (lf 3422724115) (lf 139101174472861) (lf 6778806307) (lf 3326269)) (node (lf 102814874558611) (lf 14362935495) (lf 62129722662989) (lf 3473785)) (node (lf 1368103) (lf 5839151123) (lf 679987) (lf 1368103)) (node (lf 16174686381) (lf 68725987057741) (lf 2089087) (lf 16174686381)))) (node (node (node (lf 13221666949) (lf 3691405335) (lf 139103053717661) (lf 141304358772929)) (node (lf 117108525670547) (lf 140200686117023) (lf 9003056068993060733092) (lf 3457357)) (node (lf 990895282651873428) (lf 1925325) (lf 132507057627309) (lf 1277980)) (node (lf 102815948431523) (lf 9003002018649834291348) (lf 16443547861) (lf 102815948431523))) (node (node (lf 24740957921293) (lf 94905178124558541550600218) (lf 123710025195679) (lf 3514795)) (node (lf 100615985488019) (lf 106115624304816) (lf 7584161865) (lf 3408225)) (node (lf 14966841503) (lf 15906611405) (lf 16175194287) (lf 1966192)) (node (lf 8707709976289488486540) (lf 119311441666201) (lf 8523833403) (lf 8707709976289488486540))) (node (node (lf 5435957257) (lf 35738221912093) (lf 123710025212121) (lf 3178789)) (node (lf 118757524684948) (lf 125908377215173) (lf 16040960235) (lf 3408241)) (node (lf 12013887651) (lf 132506252353737) (lf 132507057660081) (lf 12013887651)) (node (lf 1450033) (lf 14832853147) (lf 1711436586065559612) (lf 1450033))) (node (node (lf 10134659219) (lf 1564735) (lf 15369789603) (lf 3522881)) (node (lf 120409073868947) (lf 12101532530700077023300) (lf 62129722466349) (lf 3219847)) (node (lf 12282355879) (lf 14295916691) (lf 2007267) (lf 12282355879)) (node (lf 12953460881) (lf 51132995575837) (lf 1720444884026638398) (lf 12953460881))))) (node (node (node (node (lf 1335443) (lf 3959873587) (lf 139103053766869) (lf 9445881521099734106334)) (node (lf 12013723795) (lf 69823216705567) (lf 55531981545509) (lf 3211591)) (node (lf 51129505521691) (lf 119311039013063) (lf 132507057873125) (lf 3473789)) (node (lf 15637717129) (lf 46734814781461) (lf 2023635) (lf 15637717129))) (node (node (lf 1188963496839159812) (lf 855784546461073558) (lf 1826911) (lf 1157564759124345056)) (node (lf 702645114753925252) (lf 140200551866527) (lf 16040648871) (lf 3424597)) (node (lf 4228128799) (lf 6241787981) (lf 8855504637150434525356) (lf 102266124582956)) (node (lf 1417261) (lf 1540282755446259734) (lf 2023639) (lf 1417261))) (node (node (lf 112711552868493) (lf 9224227824150620029082) (lf 122610245099679) (lf 3162383)) (node (lf 963870386419851410) (lf 1613893) (lf 1974505) (lf 3228003)) (node (lf 53328528777233) (lf 62127843418185) (lf 1974385) (lf 125356808634426)) (node (lf 7449468971) (lf 1008925627905638600) (lf 16980599003) (lf 7449468971))) (node (node (lf 14026940557) (lf 106115557187757) (lf 1013431976714764496) (lf 3326247)) (node (lf 32437539397651) (lf 954875284611965060) (lf 1941613) (lf 3391859)) (node (lf 1315075282931302404) (lf 1008921229187940496) (lf 9445818464106941382832) (lf 1315075282931302404)) (node (lf 106114751783085) (lf 68725987057755) (lf 139104664527037) (lf 106114751783085)))) (node (node (node (lf 10000343173) (lf 12282388643) (lf 139103322218709) (lf 9445881518900173848766)) (node (lf 1220629) (lf 106115691405487) (lf 13134568226422339960868) (lf 3457353)) (node (lf 51131384569877) (lf 8560226109437932765320) (lf 130307900350637) (lf 3383707)) (node (lf 127555161342088) (lf 1531274456545656852) (lf 2056371) (lf 127555161342088))) (node (node (lf 110511187370117) (lf 1107989974220062870) (lf 53332690001951) (lf 3195139)) (node (lf 47832447049751) (lf 9371810785588751483038) (lf 1108013066850189478) (lf 3408215)) (node (lf 4228112407) (lf 14027432133) (lf 69826572574827) (lf 1523770)) (node (lf 103915728511147) (lf 9076798002144061571222) (lf 2056315) (lf 103915728511147))) (node (node (lf 918828892453707908) (lf 1548349) (lf 1144036915530088606) (lf 3326223)) (node (lf 2214797333) (lf 46734143692805) (lf 16175145161) (lf 3506533)) (node (lf 1335331) (lf 62127843385361) (lf 13577312605488510992432) (lf 138551887888456)) (node (lf 16040468655) (lf 1008925627771322520) (lf 17114816699) (lf 16040468655))) (node (node (lf 936845489248239752) (lf 139100906021021) (lf 1153045214430691536) (lf 3359035)) (node (lf 87421711769747) (lf 21878079559) (lf 59930565189677) (lf 3408249)) (node (lf 15369347237) (lf 6107603027) (lf 1007667) (lf 15369347237)) (node (lf 132504104607919) (lf 53332555767885) (lf 9445872513899808129212) (lf 132504104607919)))) (node (node (node (lf 11074117765) (lf 837769598262853778) (lf 139103322218653) (lf 141304359002305)) (node (lf 46731190509573) (lf 106115691372703) (lf 9003074085041039229124) (lf 3244363)) (node (lf 121508719730837) (lf 745549) (lf 132507057823917) (lf 3539327)) (node (lf 32438613270563) (lf 9003002018649834406036) (lf 9224480056518695862450) (lf 32438613270563))) (node (node (lf 13490069641) (lf 532505) (lf 12913153249393756520478) (lf 3326211)) (node (lf 100615985504407) (lf 11806208975238779502624) (lf 7584161893) (lf 3318163)) (node (lf 14966579355) (lf 14832738501) (lf 16175194347) (lf 1753174)) (node (lf 130304812884133) (lf 119311441764553) (lf 8389615675) (lf 130304812884133))) (node (node (lf 1433759) (lf 33539064438813) (lf 1585320401457348640) (lf 3326241)) (node (lf 119307280507029) (lf 11953940561512800755716) (lf 7449960547) (lf 3244399)) (node (lf 11208532131) (lf 132506252353741) (lf 132507192107217) (lf 138553766936676)) (node (lf 12819226791) (lf 104576584825608357357961242) (lf 68726792364093) (lf 12819226791))) (node (node (lf 5570207763) (lf 139100905906333) (lf 1594332548917125154) (lf 3350935)) (node (lf 120409073885339) (lf 1646665) (lf 62129722662957) (lf 3506553)) (node (lf 161631296610338) (lf 12470404365078758055954) (lf 1666398938913718322) (lf 161631296610338)) (node (lf 106114751766673) (lf 53332555702301) (lf 1720444884832075870) (lf 106114751766673)))) (node (node (node (lf 13221798021) (lf 4228309015) (lf 139103053652125) (lf 141304224686305)) (node (lf 86321931657349) (lf 105015911309487) (lf 9003074085041038983332) (lf 3211601)) (node (lf 990895282651873420) (lf 1925339) (lf 139104127590605) (lf 102265050841116)) (node (lf 129205167038635) (lf 1761367) (lf 138554908639444) (lf 129205167038635))) (node (node (lf 24740957888517) (lf 94905178124557991190806554) (lf 140202833862871) (lf 3547567)) (node (lf 118209782145171) (lf 140750441922748) (lf 16175145189) (lf 3440993)) (node (lf 999903581552459926) (lf 14832738445) (lf 140203907735727) (lf 2064508)) (node (lf 8707709976289488437388) (lf 123709622493385) (lf 8255266875) (lf 8707709976289488437388))) (node (node (lf 3288604689) (lf 68723839311917) (lf 123710025212113) (lf 3309861)) (node (lf 118757524684936) (lf 117111478853765) (lf 15906726115) (lf 3441009)) (node (lf 8338730055520019054755) (lf 123709085524113) (lf 9445818464107210014928) (lf 8338730055520019054755)) (node (lf 62125695688749) (lf 14967070875) (lf 1711436585126035516) (lf 62125695688749))) (node (node (lf 10403094675) (lf 69823350956091) (lf 1925347) (lf 3547567)) (node (lf 837756402579759250) (lf 12101532526851584983048) (lf 68726792429645) (lf 3375485)) (node (lf 1433767) (lf 14698602707) (lf 2007251) (lf 1433767)) (node (lf 16174817457) (lf 68725718556701) (lf 14093884496544365527102) (lf 16174817457))))))
set_option maxRecDepth 524288 in
private def p2368220 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1614258468b81fa002233bc5c7107119d633b86748ccf19dc33346618cee198232bc6770cad194e33b86528c8b19dc32240518d6e0142000c6b700011a2635b868a88ef1bac23b46858dd61a2232cc6fd0cb10dde37e8376854f1bf415346838dfa1a0a33fc6fb0d09055633f81548cd319fc334464b8de6192a32dc7030cb51a7636186b28d231b0c34844db8dc6136a326c6e30c991a6e37186e08d1f1b8c34743d78e1e0f5a2bbc6e90aed196e373857689b71b4c26d44778d8e11da32cc6c508ed0f5e35a83d686ef1a841bb432d8d360cb2326c69d0659055632d81548c9719640aa40518c9a014231ac64b00a1000631a8000909b133c4264853898621c241cc37b10711f8e1e187e2909f131c42747f38b3a1fca3fac59b0fe907560ea88529123169c17984a8906b0bcc41a488f80560622372c4270c2119ce33f86728cdf1c3c337449f893e16b234ac70f0dc907a60fd81e900b10c6618c85330d2a1bf436a488d8f021bb2445c02d01bd22260fe885c910f00cc30780e1067e005402748858b5603041154883897a18ea440c53f0ac920b641685dc8ecb1d942ec487f813e00b406d4435897a16b2219c43508661e2a32ac38707110be622a82f90741191e028814d0c8e1bec32a42498b621772121c2490b1e090a43ec2c706860bb4187451d8a3a159243dc16d032121e6175831490ef09f41604875816203721c3c571070e1232439c0b5075d21c60b7849a90df0db41c5486d81561f6a3ddc22b045202dc3dd486b90ba08a2434c17d0451219e2b38569067a1374190486584fa14b42fc43db87b60f641d6486381560e8a430c33706620c2a42fc03901c11e9615f82c502721e9242ec297052a016242dc1fd0f491bc62d2860b0b1e060411442ab85520aac02c460f806601ba306c60f0b061832352c5790c0d127e37886ef0de61c0c38286a50bba15b41c4449b893e15f424d485985da215e1b683a48e03177c31dc63b0e0110961a585548847109418d84228ff300c43fc4855858e0c52429c4e3034521460ce815e909f15e42be817f0a7a12aa426c201109700dc0c747e78af215f43f3484986e610a41d048478b6217ea422c4b70b59210e01c818e90831bc437986de8c871bac321483f8b0615e428c85e8907b0fe42ee46998d320c6241dc41d072d20e620383e0873b17443ff4395872a15fc1ce483786da0b341c686cd091120d601c831090670fc41c548318ada0e2a417c34b060520b63e6838a8cdb176c3368554905705e43c4482983ee079c02c482789e6176a324c64900a1209619785688d9318ec3644101826e040233ec67d056d208e25f849890430d2c22d481f817e08b234bc6970631207616684b9091d202e042880a90370fcc40b4819859a1e5240bc2cd071d20562e187409027130c24c481183ba0af2407c4cf0ad120360bc8228834b07440ad81a4901704cc080480985c212723f4c47909861fa2403c7f102e2063424c849d0672004c1734805817608b2401c4790b4e0bcc26084ae9003130c0c547f5880e1fd2356c70f0d591ffe106828d048d1ff60fe82c28ff712dc27985ad0eca176a3fcc17103191fde17183928feb0dec1cd47f388f20b74260849c8fe316740b882e509391fbe05c83ae8fdb02dc02c47eb86f60e4a3f4c16b093107b60f680588fcf060425747e581460e623f1c02f05be0c42349c20303de0162316c62d0d260c623f0c3510aa91f7e26482f48fbb16c42ed424589ba15140ed81d504891f6e1b683a280bb0bfc02e82fc8fb316f411c456f8ade17ea3ebc1d9039e063a3e6c7050d4f1bcc35345f383e21f322f7c5ef0af617ca3eac1eb057a075c0c747d385ba125a3e8c2f307650a9e34a8318854b0a9415380588f9f17242e786268f9b05a40c44291851e0a423e5c42d0bf51c360f280588c83190438685fa8f9316441cb47c78b8a1f162e383208f871e0437f47c185360a7402c47bf831e055c0c847bd87e2116a3ddc17d00b11ee60f6818e8a43148424c47b786720cdc2f447b5830206323d9c5c30bd118ee31d87b18dde16b23d7c2f30b4e0ec23d6c5b10a02176a3d5c5b70bb91ea62ce82dd09391aae0bc820f045918f635585ad0c7a1bda148c29100b11b3636686e30d5116262c4822e8f4f07ac0be818e8f4b07ac02c47a38e061b223d0c191031e055c0b9479f86f60e5a3cec31306220cbc17547978b3a164423e879707311e6e17984ae8ca31bf432847858f0a1a923ccc3f3071d1e5e04d80088f2b0db41c646cb8de61b2a3c9c1ff0ac11e460ff85668f1f1e0435d478d850617ea3c5c0510632192437e86948f1308a41168139018919ee33d86c18d861b023c3c4570e021e1638186bc8cdb19e436e463f8c7e19b23c1c3f30292115a3c0c70f0e191dfe37986f08efb11e426184aa8ef704cc04280c28ef30e8c3bbc7130d631bcc3584775826a0f823b9c09b06fa0e5a3b8c3ff0bb91b9637285768c9f1a3431cc0510c72193a3b7c51709311db631e86aa837b06fc0de8159034919e638187008cd71c3c33546338de21bcc33c462f8002014431786fd0c9118c600086330c6119f631f867c8ed71c0c352476980020c6431886eb0d2d1d9e2db85da8c6f000431c86368ecb1c0438186ee8ec7131c0c0818e8ec30fa421484568ebf0b741c9475d84661cb2118c2310e31) (q (ReplayFast.packedGroup 6 0x2172023c5a9030212f41a582f708a2151c2cd832909ce0e7439d84f70b5a1c9437b81f10d82116c1f185f10bde163c3e785c50f8e08a442e8295008d0e762d48181098611e444287e9100e0bd440f8008865312f406882ed0b5a00961a586f70dea1a44360869b06020bf422d84590a9a0094194842b08622402068c5a9030212f41a588850e7616b437b86f50d221b0434d84590a9a10c4296852f0a6212cc475859300b621aa067c4bd12ba16b437786f70ed61e8c34886c101a2033c39b40d1897a16b437b86c10dda1ab421687db019a23d2067c5a903020d2c1cf88f9073a0bb41788687110a1cec16680cf06060fbc1f280d1054e13a44934885898623521cec30105fa008c166873b09860e723d3c50d0bd5033e067845a80ab164c442403b8f4e05f40f5803b0022062a01dc05500761e9a442c85d110a01624b1c069007606324b0c20d02fa0a7c114495f84e61c92015c1fd005606424aec2350e59256e00e84790939256604a881a92af1b3440e4955890205ec255482b800e20aa1a6c34d08b10b4616582d10ed11a3e11681390451033e16680d3019e1a3a4a9c5b10bed1a3e347881692a30e641cb833705d10aa60be82a90451253e0c58011031d20ae107882a929b083c406494b86fa01f41cd49498e7e250e12c87248d4308a40c7803710b90e76496818c826708341468269045608a40be8179128607c40fe80590d4204cc1ce81a2806300c44a3c1710321032e21680ca928b0a0c44c48d98a5a1542065c36d0196033c06688d91065032e1f884570d761af4356876b0fb6032c43742eb86720baa4a1c2690579236646c87da92830f8c3c7493f83a6068a29fc29b0a7e182249ec42d0d5a1e043ed821f0f9524de108885d126d08c61188730926f24dc02c493b840e0a0c1104939849e1f7249bc0bd045508c6118872c926b00e40c84933806e0642009c01305d524c61ff886e925f083c0044069831601a40c6478787f21e1a41ec5b11079207e108881e925b05c42c4c16b0011089e2c482269257095c11d483190621762494c5b309da176a493c38d0ae21222492c34b08a9230e23988c2845f07f40f5885d00b202dc117492383fe0604426892190ba0b0a48fc4f30e010fa61f4842b08a923462d488d0923b13dc393491b816e037a48cc1810b5208a248bc0390625245625f891388f224462cc8496921f14dc23f84aa921b11e428b816f10a612640df80190b3a0cec17347d38b3a1f4a485c5b309e2176a3c7c5fb0f1e115a484c0a10729241e05080dc920b04ec0634903891215ac2ec49018a6214bc3c547878f0e1772007c00f0036063247fc013003e0632347c68f060523f616482fc91f71b0417c83888ecb1d942d648f98b5602fc1088181045923de23e849d0932147c17348f586961162061c3b1075a04ec03e80c291e70cdc1754779845208b413e80ab0ef217f2471c8e3092d23c6070807d018d1e161f782c906921e141c448ed8b7223b2477c36d074113d627484f491db16ec3c548eb885a1d7c32782cb05f923a6203839691cf0b7c3f2470386a21c0a472c2ed074d238e00f82e691c313dc2a748df8b8e101c2f648dd8ada228246dc1fd058923663b586ae91af1e043e548d588f212ba12ac3c30731074612a872e82b707440ad81a283db08040f648d387260e5c00e82e8810f021c06348d190ba1eea467c37306ea1da2466c20f0a3b084400441fb83f60d6c28e48cb8b3a0b7424e88c98afa16441cc48a1885a17da354c6ad0f020e8445085f689ab12242b8838880f308ec03c82390476135407686530d3109c638e82710e491a3e34786a8826315fc24b4125824a04c422b48c7841211d432d47718b6e096c3b848c588e61222461c69708ea18c2460c5a90902060c255423f840e08fa45fc2830bf108fe141823e917b0dbc1c448bb8a5e17e2095c12b047513e61fd84f90bb11f462d387d09173166428985e8916f1cf4289873a916b144439248b385160a2432448b1828e116a449c55511260d44324475387ca115a1ebc6150c261d4a1a4c34907de11521e9c36f01d20fb41e983d6915f16642f843d386de0f4c1c5412986de0f9421583d6824f049c09485fa914f16f421888a6912715542a78349112522b62de82850a6217e227ac4f50d2d22ae13e82bc91530dbc1f2838a914f0a1c2fd41bd85b6130424b4047808e06f2452c0e3084e0f82451c5c50a1a17c2450c2ed113f14b4254489d8a3e1434190489b8b7a09fc3e540898112165a44cc5bd0f95225e25484af03b2151244ac3e507de1a62449c52f054d21c623c868f0d3615542a984e70a5a125c25482c710730bb417e47c98c6a1a1417747c5826a04f41f0451b84e6146c2f7475f885610c43c5445388a61552292c5ef0bda142428c87c48a23149428883208e1f13dc40e470386921e2a37ec4e70aa918be0ca862e8c9f193c17846fb83c21552379c4dd0a891bae24e849906720b9a374c133010a031a373c57b0b1a0e5a371c57d0f910676106819d02d205e40af8585045a08a405b829f00b200cc0f981888dc307c415e46d38af6091a363c5a7075d11ee2ce847b0b2d1b1610a821300111b0e2ce875e8d17174c34582468d6f00ac03741e784ce079c0fb86a08d6b11cc34a46b381f20232350c29100b203c412144b18b0216541cd44ad895a) (ReplayFast.packedGroup 6 0xcc137898d01c209142a2897709c6044412546e3830216a43bc80a1083a20ec371859513061a3c11481db00b2246e01980e08ef306042d487370e6a267c216836d0dda16b43bc873b108a12ec39e87330072246c4c64779830216a4069877d0a5a1de24dcc181136f16a405d84e90d56222c00449b58066037a188c03905ba1334188483b814220ea4d9c4cf06c20c4a4d8c5c90b36165a031c06308b126be2b1834308b51d4e2158752935b18ec2ee49ab82d21c340c4425384a61c724d4c17d0311269e2de85f893471b0437b42618b62098215ac847056a04ba4cec3c30e65218e28c83208f1f102c08e478783b6260a130c14904c21e1a06cc0d90e6118f625d863c81b31ce40c085a910c61d0438e814901b21cbc2de827f133a1cdc216878f07e61cd41e182f50d7e24fc39e499d829206042d480bb07720ef4274822d130e1cd439980d300120fcc39d84bb130a16b426386f70e7a1b0441040d9830216a410689750d1e02ec06c898d0e6e1cf421686bf0786132439a87b5031e267c4d186ed0b591afe39982f511ea221435f873b0efe21123e7c1810b52097412987250e5e1f3c106897512ca02cc44cc0550011218e0c085a90e82267439b842d10c6267439b81810b520f1c39a80390992267c3da818f0dda16b44d1872f04fe2264055822d130e036c10889a5813e00224d1c1810b5208344ba868f016607b449689a193421cf2431c3c30e660bd4442873b097616b437686ad0f02226c4cc872f0ada218c4ba49a1896e1cea4cfc42d0d5a1e043ed889b015625d4397499d830202ec2748987133721fc0044999885a06042d487cb0bee09f429686898452164c4c1434d828e0d32332c6890cc9265e21688ee8aa30cdc2a849878b521aaa12fc73f04be1c92128c72f04a21c9232ac2cd0f461dac32a881683a3074439f4551873a144c173801f0aa1226621688990eee1f6a49fc1810b52131c2578593045a1a3c06c898c91f712bc256847f127d04ae1b687110e2a1dac34e88fa80f304ac03c44098812106c19042ff8902261a008c011003e0c3a02ec2ff00ba009a4cac4c70959034e2c085930302034c46642e58b3a0b924c9c181130a233411647e58302089a172c2e50fc908be0c0822e93230604117818e8a4316640b78520931f037407080b9006601624c6c1ed0ec5262e2a189829313157c036c06d0ac1261e0c184ae8f770aac3dd402980520382340c03500b119fe177867f0d0126160168181001e036a069c4c301a5260e25987df09552606263853b0959033e0c080ce860b0e5c182839a8eab130c23c87f1119a165a3a6c9810eaa12ec3a64981897a12dc3a5497f85c60c824bec47902de1272045c08b07c125ee29d84aa8edf05bc23c876e92f324b440048978986225a4b1c393003a0e5a44bc479125a034c4b1438d88f20e3444b49778c5217ba193c457064e11624bac20d0459136e29784da91630d4445849738c6e1a324b8c63b0491197e27984b711450006000865f02cd25be163848e828b13ec2ed410f828a091a085c10f0216115a4b6c37d001125ae059822c92d309bc2f749678d92122a4b2c68f12c20162406c5a9101924fe0e78544926f05ec3e7470d83e61c3248ac5b10f952436279848e91f317ac19e85ec91ef0e342f888eb8a3e0c8246ac88d0f9522ae2b383330ac1228e1f88764911f12ec444c2cd124d21ce07b811e90d718ec3d6485183fe0af20e4c5fb039217da418c76b0cf220c2411c621103f07fc16248078a120c823fcc38110e51f3e109848102d22142098c59102611bce01980da8d4307d437942f98b321a82097c3f10b62177437f878111421ab41b6842d07421c1435383890e121b0417c87cb03921f6c097845708aa01843e443d38b820f4a379c4bf12191a8600288f681a7034c403468b84b21cba0a1c5d3028501560f980548a7f186c29f42a98b4a0aa22a8c479104504a62dd81288a3711e40de44e98b56207a1cec51312290e362cc88a286e7188428d432987b2113a147c5790b0a1baa0acc0530066031c06f414b865e0da20a2c28f049605640d1414381fa08540038003063e1a2c49f824a8267018402f855081a306042d48884819b07f444740a5859a0e3202ac16d111d00c626485a903020bcc06684af03fa07ac02a402592ba08dc39880250e66029406880310e7612dc27484f70b5a1c9437681f10f0204cc21687370b5603360c084c9019a1e6a099c8ab0bf900c62a385f5019200c2068c7330a8e17d406480d100621cea069c4cd0ff100c626681810b5211e440184ab105600c40fe81eb10ba151449b822909ba24b42c0849880631334018851d0d41034639980a5096e16b437a869b0a9e07740c085a909921a84067c94f119903362c985850302132435040a5819a16142c9818109920292066c52d030216a426484aa814b08a444486a0813b13dc0ef854e808f029401dc09d0011009611b873112ba03240678735004a050c0a280d30296033438e82f70a8e17d40c085a902661cbc023873b0b3a130c23c839d00761bcc25540478b7a12f41a585ad0dda1bdc35687810d2222b418183010596193c21688a107460dcc4804025897a011c194873b0b5a13a406882ed004913a627984f712be1cfa194c2f70b3a0e742738328808f11442a385f5008e189c14ac2bf11b6))) (q (q (ReplayFast.packedGroup 6 0xa962a383d70b86168415242ad87861fca152c53b098e18243038561131204f415281cd05560ab24e9c291048d1d8e0ff885d00661d8a3d3c5990f4d230615e824701e2216a432c1811395060e0c188c110ca08a24e8c1fd0c1d273e42d82bc91d30a34474462f84ae18ba4e6c0bb111510c60bd84ac824f10c4093845693230edc1d64973899e0d844c84335866a0da2332c2ef0cca05da080c07f02011eae13582c5057e07f414845538b6e05121a6c3f10f55070e1a583e90ef210b41fb8459069a050448081c30aa50c461e1831083ef0b1415f81f7052125962da896484070afc16282030521255e13a82c4836b06d400b817290d712ec4354947805a251a498c37907720e5a309c6130f651e362de878c828b09640a2470f811e24c21d0c3a10e1d15be4ab895881b3036449d435380b60d4a143c2870add09b6136811e8bbb17744b985da897313cc25c848885af003416b49cb807213240c646e388f2204a26dc4cd0dc50f7e2de819909b504061ef8100939305c401549c7898e033c48c49c5870202d41d847cf87f226f2317c5bd04761f6407280e70c5d16263e784cd0fe216224e1c73f04b61c720abc157130527064ae8718937f1cc411b8718917f16f445f49bd89f626ee13185de8b6716cc27685d8936f0d842b347f388f21fcc36187f102d625b24d8c42d074d244e2d28912825b0a1c11d812d0bf5190613e8640850b12dc48641c7850a08e40e385f892f7131c2d0897a8d9b17242f643a18d9a206215ac36d0fb60e8405682b4934b0e8c1d080af0f91070e2fb85fd038623b24d1c3f91359262e0bc89aa802b000c00a80c70de524a60bf898a921724a4485872a933f0d1c1a78632933314542b449818b1e18424adc97f12b5231e0c0898084bb1c9412e871c90e7231c16b47df90e61cfa186c3150fbe0c32407c361101d264e2d280590556150c3044991806e0c3a489c2a304511ede3db851f122514161fd85050bbd241e2da8906841308240cb87d880330cec00c48e391c61262000c0010e6925f625d85ac917b0fac45e42d985b20c823bdc5b1104d15be2de80e5086215bc49543b387661dec1f0497387ce13c628284f10d3111ee2e8847a92cb0fac1b7882c92b7145424b403b872e258c01d48cb87320ba419c81ba8f9f0b7426687a90f9e232a4a8c4cf03da1efa49fc01f0011201e28c88068053028c01445118a2217c2499c039005a2542290c5210e491236261848c8a4312d425b8520900b06042d4858b0b1e20144c148f78b5226423aac59d0ea923862d488e08f7716943dd48e78b5220aa410c4c910411d562d4875491c3130c4c9483582e2256a117c5a9045d20861de8834811b0844046426f84de2082406c3c311cd1dbe25f876e8ebb130c4be4523841e203217fc5a905fd0e6619d83988a431cec246c4790a4109fe2cc88f68183030402c419d8156215a0a9c5ab10090546291850f064103660a98176817b08dc000408d817a03bc0464075899e07b44998058800300043ae400f868e10ca000c27f01b217d41c287190302000439983c5099200e406f80b3016e138c00780bb1331003e01c818f03da0f140074001830201d44db807505ee06042d4873705ea0db4068873b059a12ec2d686ed0dde1dac3d18819011e00042de872f041a246c4b240018f0217e4000852d132a1cf203ac2f7030216a406c83bb0e6e0bd41b680d1127e1cec3a6873d059a16b437686ef0ed61e8c40c80010ad616f4244872f09ee08344ba89650e4a02cc02a819d001100063c085f90a5a260c23886950912123403a84f702a2002c000487983c22382007c7d70a8a25cc02c831d001e0d7c43c499980720604264818f0b52260c4608593001208a400781cd12e525de04c89a48cfb19f437c4973878a037407080b70d0125061fe82d30711241e1f585dc84ff0a04396827f0e5e23f613e88e9841a2462439c5990e75006600c82e681b317d4159823701b21c622a8c8b90aa20e7241dc36f06e203b2410c40b10e51f9e2dd842b0bf51f3e05187968f1f166c1bd88e88f07101c44e46fb8eba1cc233dc4b909ee0d2c37d40d98e6208cc06c42b783c2208433d82b680c709bc03140d981b21cb2157c09b055d1de621689248427120410989b08eef101c4bf46e385c2126a35fc64f11f918ce48088ed0bf114762fe85fb0b7624021ccc01905d10ad64b982ee84c316c427c890080c703dc3c7405f80be018a088c951003e0e6206cc7410e721cc408880d91372098415a80a1120e02ac0c085a90e6e10b431986ed0b5a12d439f85b113321c5434e83a3074e0dac17687e7095e0e5c23f8408856b1cdc216851d01561cd439f87db0eee0ad228ec1810b52261c116888b0a39098639b842d0e3a098439f411182221cc2157c0a3001109164d185ac82230444157859b04890abe08882ae8c6710b43568781074615b44cc44e3898624b43da42af81b226e41228737085a1c740a487cf055e1654108820f041a002439789630b7a09fc4a042af830216a4116868f045202cc157802d0066002402c84810f0d0abe2d48181045209f411680b30d1e263439e86bf09921ed40c7892d03ba1cec15b86331089091606c85a91372060439b842d0e6a1c744cf86bb0f05044606c89b90dc616a44dc81810afa16042bd89830d1e08a40ed8059055e) (ReplayFast.packedGroup 6 0x1a742d687db132e02ac10e82ed05de196c343824507c60f941f783f3054e1c74268847304ea1cec3ef87d501b606f44fc8545086225da095c36d085a16c442383f1127a1c5409586a30d761a74399838908aa265c01c84c910f909161b6812b0cfe01e61c5838908aa121419282d6807700ec11a8233085a1cd438c87310b36167439f873b108e1c4c3bf897d0e6601e404d80ee807708cc11a87350e321cc401d80790e6606342d6897d096a12f439d873d08f21fc40ff800902f605ac400418d84661cc411a842d0dda1bdc37a86ad0f021b0434d8945122a1f2c2fe872f0e7e16bc2b6826b13c60e8c39e80af01b212f41a581c311ea14c41f186470be2017c37e4079899200e41e180e1014600240bd84810be6063431585890e4a058439e873b108a13dc25b86ed13ba235a01dc2330e6208d438c809b00761cfc03c826b0e5e2514389877f048a03bc39942458b5a09144be84bd0e7627ec39e407980761cfc11a871901360df4119873101de1ccc122839b00f20ce417185f10e7616bc46a897c848b0f8c20c840701b20c843f9873c81df00e41e180e081b312f4122877880f31f1c04d837d00060e5c1cd85ed0786188439982e90e7a12f4246827f0b5a050c37689ed0e5d00ee11a8719013608cc398842d073e17d410c85d50b62211c38b87110e2a1c4c31f86730cf21b043bf85ad00f200ec06c871d13860fe4131872f0bb21c9427386e113c20a4439d891b12fa267206cc09b06fa03642ec83e3072e0e6c08e8121078603d41cc87330e5e12f44a186a10e79036625a84e70bae11541a1854b0e7a07fc15e856303b614dc204811d01ea03bc158403b81360df40038003107a1f74124871d09ce0f8c01d839b023a04841e186e907320cec37989e1009901e62d8824f107a1f7412482710e3a0cac1f385dd04d2199c39782070fb201e40ca80d893fb1cec39a8719055a06f439989f9097a1cf24fdc6210d8527e628985f080c3018422a49f78c460b0a02fc42d00bd0a5628f82949213188c14a4751858e0b343a883c1082224224fac6230f2501960338065061d27ce10a89d301f201624f8c4790955210e1ae884293cf12ec4d647a9899a1ea22f0c6230bc1275642d81fd01e2274a4ddc3f31375264e267835d06291ee60bf87b88c6f12ec16684891112123c462857108ea002c04983890c6e0fb41fe8698871f131c0c0890e870f1dac3d18389071e0dbc1b88097070e058c3b444d58ed61e8c26a49918912025c04988c2811b02cc04c86f3011a0162470c59b081e17a2434c5a1132601642c7886889c7238405984e2865f125c197855e924310ec26548eb8d260ae44f34867899e07fc43348b984b21d9a412c469066211b2073c0e701d21da20f4c1e90ac9204e44685f68d8706f445c46a586c611b22f0c3631241162e1b18564871b16a41c6441388260c822c1c37b08021b0a265c5a113a90f562d3837913210cde35285ea84e710342008320837b09cc0de873084e7205447589ee837b1f1c19b89f10b1616640de88150bc2132c409817102d60024139824f064617242d785830b321cbc392873d0e6612f42d686ed0dea19bc3c089c50e5a130c39e88ad040e0a0c3c688bf025a08ec1ea8901133e078c43844cb93e2162c26581ff104a24424e2c0d1030213a417a438d83021df219bc4c313e227142e185830b162444163833705b617bc39986210e7a12f41a585ad0dee1a4417e82ed0719271628f89c493e3171c44e48138b8e16642c5889d102527be05e873492ff009438c48eb8b8a171c4bf858b098623ac48840a78206029a4f6c781128927ae15f82c5052e20a24f4c25b1359279e221860c93cb130423c87d293230bcc4c849c5882617ba4adc40f0bd9210e1e2846e838f16f40e3412d8b7a04b239cc31b12b518ae26788428c4f0ef44e2445188a2189a1e3c451078d0f3e22883ce879311441e4442188a210821e6c451079918a622886288c4b1144315436788a20d9a1b2c45106c91136228844c88971144225442388a2108a236c46d0e71119e233873888d711ac39c446988d21ce2237c46f0e7110e621c8738880b101439c440388061ce2200c4010e710ed61da873887770eec39c43c5878a1ce2230c4610e71118e231873886b30d6439c436386c61ce2232c4650e710d7e1af873886bb0d7439c445f88be1ce2220c4410e71110e2218738887b10f439c443b88761ce221fc43f0e710d5e1ab8738881b103439c4415882a1ce2209c4130e71186630c87388823104439c4417882e1ce222ec45d0e71188e312873887830f0439c440f881e1ce230fc61f0e71185630a87388c3b187439c451f8c461ce21dfc3bf0e71146e2cc851f0a350ab626482ac93c709ac411479b8b4e1e6a4f0c59d02de1b8a421c1ff1085116e1a283f508b507de13381f68f2f0b741e187968187169c17980c293bf133c49a496b842225aa4bdc48102f625ea4eec56b12cd276e0bd89ca828b16dc44181449013133440449d9899200e447b49d78b6e1fea463c8c7131a00e417a453f830207fc426885d138d09b629f805883cf11e42cb41b183ce20a40d880f104d9271617989c493ab14ec303467d83c219f42d64989876e1eba364c6c9091d1d8e3b189c68fe7131c31081ff0a1214dc2b045e5857a17941614589878616221ebc1810311)) (q (ReplayFast.packedGroup 6 0x1f940c080ba82db03a4072878a82a715cc2b5823a817702ec0a989870011054e2d4896a817700b405d82b702a605b40f2887f00b2094c150872e856f01540a9c87f04b902ee04681530b4a0aac11685930b02001416b814900aa1c94445827d073e02ec1e3884d04de1cf439d84b70cf902ee01680ba82a700b419880bb8146036a046c0c90e6e0bec19383b900021d0439b80bb0b560c9c1de81810d5613a40048985098e023417d832504fa054c1dc873d0e661cd4155805510fe1c74392814907e60ada198c735065702f43a0432793721cda0a9c737064e23340c08152864f1cdc1dd89cc864b1cdc05d87e4811b023417dc0170e6102362d580bb0d560bec129808d13350bee39785ab017606044ba42d78e3a25dc3794173834e05ca0d0c179041e25840d085850af2161c0af816b126502361088153070205f404641e583ca26a2117c02d10f5088e443846e836b0f040704189841218ba0c3c039078a037a0abc7ed01b9035e1ec844a802f06041178017031200b401988cd11a1005e11780170066061c06788d0802f05840c085a901ae24640a9827d0532005c0b4848102ae14b447b84b509c623a417d873b0e8216b437687810bf227742de891c802f060406b815312320a642d4822d016609f416b88f7096a138c0b0822f0ec623a449f80090036005c0b686b7068606d4296873d0b5a1bb437a87810d3615341118759134e1d1a111c74109ee17e42de8726836b0384271822f0ec606042d489d9100a260c238857d08fe06d4293836508ca118c2f488f7096a138c47489d905f6088c3ab87470e96051439542238e7e13cc4b341b58b2215f4198835907360f1a06bc211041e035c05d81b481af083c10880d7044606d619280da81af0844107893f05ae138c117876313b21f943fe82bd036a183c06b832501c1035e06b8465078e0d9419884b085af23dc25a84e3045e1d8c47485a913b2234442e85930422083c3f280b70176016449482d705f60af4127893f02c216b437787a30cf20c94070800902da0c9c228827b0e760cac39487450aa61d3a195c32b0ea224343ad432b8ef61cfa193c51f0bca12c41e343258036002217dc22f0ec61cf216bc22f05850ab601c84e285030eec234427f834e09e210fc59b12b5086e240817b0f35070e0ba84b50a5a169c4f841b188d611a41ae83ca831b0d8c148412f877e0d74237410b86360d5c235813d089d03661e0840f0ee5032e1e2885e815b0dd405683a2815f07bc263817f0315018e37686ad1361017e34286968077018c01d828905160a0c140827d0bea1cfc39787310b6202bc39980cb08a21cf425e80d90b5a0f8c1fc83e707ea1bb437b86f50e3a1e04360869b04d22284480805f0582224c0d884fb0e49032e057873300c61cfc01d82810e620a0c397827d043e07fc15e85b1085a093c134871d07f220f44d186ff0e121ab436083a705f61152057c0630e7e16c401d82810e620a0c397827d0bea032c39a80af0e7608d438c803902161cf40ff84cf126a0af4077826700361e82085c5470ff6114412782be819716c401d828905160a04216836d019604bc49e83f10d461aec419806108ae042c32340af89060bdc031873f0b6200ec216838508f213040c687d307c6139c2ec821f046a1bfc05786ad11c906361568079846a1c62031c03b05021cc401d828300f2018c397407980f216b437a869b0dee1b0411a803b05120a2c141828104fa10b42fa85470386017c030835107c611642aa814709ce06343a1862912d21c820c6c4e7031a172413585f1057a1b842c0859913aa1c6c27b8722831b139c38f82750dc21c9c27b8747037a22ba095c17b001101e6216803b04fa0a041418235043e09fc35d818d0d46086c144828b0e621cbc09588b30c7209ac25e84b70d061f2439989b10d621a7438982d706da0d2447685771142135c44a807885af1cec23c85d50fbe12d439a89fd0f061f4a13fc42d0d5a1f6c1d3872f05da04ac25e84b7015d063613f818d097a12dc16b8731062309d438e42d78baa1f7c398872f0e661cec38e82bd0b9211e413786c513a909fe0a3872f08b20d44095418d82560632137c171101101860308456848b11e424c41c3885a1bb435686f70d821e040e187c9134a212446e852f12021c0c193845507ee191a0e1c42d0dda1bd434d86f70d821e040e1864711e908762698532831b1d0c3a4871f03fe18844ab412b80c61cc2057c7350e321ccc188873a80c7278c39e403b846a08cc01d83850e321cc4095873f00c61ccc05786ed0b5a25f425e873b0fbe1cf40de86210aa102be0318733046608d401d871902561cfc398836d085a1ab43c0893d0fb625142d780af0e5e09ac4f1873d0f0a036425e851d07e616b402d871d031a0a442c088c080c708cc11a803b0e3204ac39f8731085a0bdc01c821d0b7a16ec2dc872f13c61cf403186ad0fb6265c05582ef0d0e0a9c1f7834901b61af4047876b10dd018e119823500761c64095873f0e6208742de872f13c61cf413585b90b7616bc264803905ee10b435d86ed069216b442282a70a421cec3ef8687034e146c17788ef0d621c4c2fe854908aa0f8c1f9827f0e3a018c137883512ee01340fe87be843b132411a871900720bdc119803b02561cfc398836d085a17d43e5893d0e221c5435186bb0dda) (ReplayFast.packedGroup 6 0x18d43418651001a0414039863110e603aa195c5b9117501f606f807d01c10c9e2ce8591101a1e5a12ec25d05e10c9625d85ad059a1bbc1c387a3044a231218cc1ff0c420b0a18ac06301a50c3621c846883a3078c0e842ff8686236205dc59b017507b602c81ed0b150bee0f6856485d3145419741fb83f61c9208ac37906fa25b417a892d022908de28b8724838b15540e2854c84671cc4000c2370e3208cc000872c82df204c2d6412d899a05bc49a407b80760a0c10382590b6e09244d686ff0e1212f433787810d82082411c823b025a1f9c2fc81c703320c64299845b0dae1b5436d84770ca218e434a8147107601ec1bb42d986ba0f1442183d908d90b5e1ce85990d861ddc14b42b7921e14dc2d382f509590ad60b78724855b13ec2a742ab897a10d44208424855308cc39842a38e7612ec39942a1840e0a0c3ec41f783ee1c9214fc1c900c2192214bc1bd0aa109e64e28181112d099e1f885d883f307e4392425f84ce1c92023c0470e39097634284f484a707f415e42518f8e2382114c3e50711089628184ef09760b341c3422384ae16f4495820901cd087e1b783ed071101b603683668437078c3f0420d8b3616342e285c705b20e6a0f9c03b0e59079e2e287a683cb1cb40f0c03b0e6d07461a78554839b10a415a41a1840e0a0c2de823b114a1e320cdc379076a0e5a0c7c3bf0b0506262d985d909fe1a620bec4e70926124444f854c82d312ec2d686550ddd057e2fb85f9051610da06bc1bd01ad018e0c084c900c5034e2d4818101a608a20abc51f043d052630d846a8237132410d411588fa1ea206cc42b0b761d4c0e48061024e191a06bc59903cd02ee20387ea807f0db421686a8807b00fc01e8207031102ce28f82c2814b08b44a5878880c70a5c42e885b1095015621d840308d500a617a84b2800302cc000802900aa26d2014c0b3000200a401982d700c6023439a836d0e760f14399805501b6023c31e80a480ab060402a40018166014c064806300021d04046839f01760c9a06ac03300de0384111811508dd02ee392808d073e00a416b873b00c61cd405980bb019200043a085a5096e13dc1cf88450dde1bd43d1869b091221e4238852d0302260a059c0b30192018c00087410b4a00a43dd82ab0b1e182c221886881670b5c064806300021d0439a873b0052186430a873d0e7e12dc27985ad0dde1e8c33c80b301aa1eec106872f03a21d9a06ac08d073e00cc0f980bb121a05841eb40bb80660b1c1668733078a0d7c18640b385ae018c06480010e8200a439d86190e7a12dc39a85ad0dea1a6c37786790f46185439f84f30e4a097c48581e10aa6176c48385050aaa1cbc2b582a7041a122434f87bb059a0d4a031c0d50166018c051809b001202ec05b898b0e4a05e401483c105ae1cec046839f0b52263424089830e7a14b425b84f710f21b7436f87a30efe25f4399835f0992272c18a816112dd035605d80b700c6028c04d800902f202341cf80590b5212043c38522817702cc01483c101bd02ce03180a30136002406a898680c700a41e080630066055c031802d007200a41e082d702fa02cc05d80d700120df44b585791265035e02b870d02fa083c0b4819b02be232c46440b3805a00e41e0841101ba0e54059839900120ba408d81a10636202a05dc72500c600b406b874100721ccc16b873b0052097405d886b0e7d035e0be85a5055225ac49740bb805a00e41e080170b36103c06c86e700120e540d082e904f20ce42f84063836a00a6046839f00520ab415b4029811a02ec05b80ab0e7600a43a080d700b200cc0a485a9030226340c7873d11f621141768062829302340148741085a02ec05584b50b5a1bb435687810746226c2b6872f11fa17ea06bc08d00521d0405d80b301ae12d42d686ed0f02226c397820d053e246206bc08d073e035c01c802d05ea0bfc00440d782fa02341cf87d7031e07342d486888053089405d80b7016602341cf85a50052052402c82ab0f7605f44a685810b2a002401680a311fe1f5c1cd80d704a5052601485a50e76023405d80b7073e00cc0c088c70f6a015439e81610e4a211425b84f70dde1bd43d1869b091621e4238852d095500a62d28225017602dc05984b503ca00e41e184cf0e7a0a8407780290142002438e820f02f225344c58149122609f439282510cf90a862d282ab0f7625342c08595101a00220f2c08d017602dc1cf81e5064d094e2d282ab13021eea0f2c733011a12d42d686f50d36169439d80bb016e0e7c33d87250302015402c81e50f75015605b80b3006601544c58008844b1cd405d80b30192000412982a1044a0a8c19288988543094c06480bb0e6a023416b80010e821cec05582a10166005c4a6800905f61cf442284b70dda1bd4356869b0fb6109c37886250b86184429688790e4a060402a42fb819202ec04680010e8202dc1cf88c680eb25cc00f807485471c943a080bb011a0b5c39d80b701560e7c13e82a304a20bec193c8c70e790c961298033019202ec39a808d05ae00043a0873b01560a8405b820f129a262c489827d0e4a094417d897b0e790bee42284b709ee078437686f50cfa1ab434d84530fb5094e05d80b704a6016216bc08d055a0e7c15bc2f501a10a8639a85a50655094e046839f019200043a085a5055207962c989288177)))) (q (q (q (ReplayFast.packedGroup 6 0x11143a0440b8a861d02149c2930e810a6614c874087cb180c3a043df8c021d021c9c5390e810e3e29d874086fb18143a0436f8c361d021abc6170e810cde2d08740866b17343a043278b961d0217dc5a30e810aee2d28740853f173c3a0416d84ae05b2100c127053d060e107818280eb080403a403d84ae00f208dc2bb02350b6631182d8802b005c00a40b3837a02ca16fc4bd105d08a61b7822885a316c42fc42978b321eda140c4eb07bd09fe2cc829684eb166c16f4255898e1ee2128c5a9071d08f62d38626847705c426d408980ce0cd2043c0c7010e022204dc327013508c629686e50e8108ae21d8740841718543a041ed8b3a0c7439c41db83ea131c0d341d38276037a0d8c6190e81065e21f874082af07fc31182c4801b0f94006406d80da157a0a9c37b078210041cb412182421c720a4c53d03ae12b208dc85d05720d8c2b4403580a60d7c01a831301be01f417980c6821b102c38e410b8b6e0ffc4f440b3913a238204bc59d081a1fda02ac439050100b6059810d023600b404b83cb00aa187c029836304a902ce04b810b005a1c6411980b3026b21744ae410b805a0434119810b0806187c349843d036102ce30f82c30465025e016871912ba04d411980970aba178204bc10b06fe100c2e3861f0bd208cc09a836303fe213c02c8097016504d630f811b0216100c086802d072504be39d88890e65046e016871912ba187c4918232805b08cc016827502a500b638e8233005a07fc08585c70c3e100c2f4857f0af215f40a480550e8208cc097872f0b7a046c1dd8737021a1cd44fb827d012e04d42b4856508d614b40ed84270bfe0ac42508715045a1a744364135846627dc085861f0806046c1dd884305ea0d8c02c81db03ae12ca04bc43d0ee900b6085840304660d4c2e3861f025e1cbc12b86c30e76210c39984bb02360eec39b810d0e6a0f4402a84e7012605840ff8017015e131c4fb818b03220ac40bd802d087a04d404b800882a707b4119412f846609ac101411b8c3e042c20182331086046c234843d0d2611bc1b1805905ea27dc0ed81d71329043630f810b080604bc30f810b08061b0c2e3823300aa1d040ab826b049e114c2738353021a1bb4377866f0f021e8c39d872f0e6612ec071827d05d608ca086c73b12fa1cca071c5bd07a208242fd84270cee038c11d8153047a082c244819905a1025e1c183e081270db4166848f0da21b3c334876d0f2a25041c48097012604340d5819703321da2085c05503a6201c30f827f081e094441f8357029211bc23583c1076a113c085813b045608c213fc1d304fd08963b587a304490a964aa84310b4e0bd213fc055017a1d02136c3bb131d074e3f981d284830ff419641ef877615fc2bc84410fdd07b630f881e82db08e4495819502d9074e431861f06420d5c0d7c1ff098e15a20a4c5810b1e17a202ac05503a610ec4034055835e07b40d7861f00aa104c30f824103de0524221869300b2159430287fc83db0d5c0f68403064107b612083630f82170c30f861303da15e4221826c83df07bc4404241835e074c21d8863054907b62e1860b0c1a15e42ab87b283a7170c30f84ca835f170c30f85390a12074c30385790f6607b423181ae83db14e430f81d30c1a07b435287c083db187c29c85c303a6181c2d286fa83a7187c29c81d2835f170c30f85090aca181c30683370b0a15e447584e50f6609040d7841704fd074e2e184430a120bec309857d0af2139430481d303d90bee284861f0886117c17d41cb8396068a0f5c1eb05790d3601680e101b60eac48240bd8e6a02f4398432984b20d32112c2250c6d0c36490874082b300cc03e815884971ba412582430272021a16ec1f104f3257c162425588de0ca423640a181421c7208dc4030619026e2ce82dd0b12026c1be825481a3169c08d408d81a20bd41cf808d04f1045606884c308f21d543f881148823104438e4457899e26da0bec2c70dea1a6c37b8691107205f2229c51f11c1080e3118202889718ec45c443786f22622096c1f10259046e08d8627001110b62d8852d0bf209f44fb41cd839a1da2215c5bf0d6910a613286750d311096311884288131604369439388de11ac21c83ca872314f40bf877c87170d5c4cc42eb83fe27da03ac053101e25cc03a82ea86e30e4400e88f285bf0b7c1df840f072508be1b88093071504b60968724834f08bc392415182a21c9206ac1a701a90fd60d3894883d307a439243ed93d61c921f3c9e10e490f5e3ae8724874f214c39243a3926e1c921cec5110e490e1e246872486ef26ac39243758ede1c92087c1a7021d050e0d3814282b7069c0ad43738dc21c921b3c8290e490d4e1b9872483ab069c0ea43518be61c921a4c1a70f41010e0218724836706cc39241af835e1c92027c1a7009d067e0cf87248677069c29443398a1e1c92198c1a70a550cbe0d3852680930124392427784ee1c920f8c1f10e4901360d3804c8347069c0d141bb83761c92025c04b0e4906e60dc8724837f06fc392427b834e09ea18bc50b0e4906de0db872483eb07d4392412989760b3424f410585220af202bc057131d03ae1dc83790ee6258c00440738b4e189c17984c902361f8c004400d86de10ac2dd831702de16b429886ed0dde1bdc3c081290ed61b04093829f115208a4492806108ae) (ReplayFast.packedGroup 6 0xdbc262845711560c1a1a2c28d061b097c1b9407580ea1092184c1ff098e10e4184427381320c32121c4110782028413941b388820b0421d8366823f137c26e889081ef03dc23b811f052206cc121433d852610fa192c40300a90c6634982c484a30944237431788d601b42b24313853e098619b84408097106c025812082bf16c431c82610d72057a186c0f502310c2e4e980f100b10c261c7856711560d8c183421d83fa030a0e4c0c305320d8c396846f078201e209ac27d108e109c234846b07820d8c09a871880c327d40ab84e71271014637687810dee1b040938379075e109c2fb81c900c2014436c821c860f0cdc0618013057501061a2804081cf1da407385c112550c1621d885a848b11e419b8245067610c419382d78952085c17a42bb871e0dbc21f4279853210e4161427384e60e5213bc59b014209dc3c7839c84e70e640904255805a1cfa128c06d08da15941ec844906f903564fb827b05220d8c06a4217832e0bec22141af866e10fa036c06d0ab214b41f1802d0466055c4fb824f04fa0e3c39f82d10f860922081c03301870a7414d8058815f133c1ae86230f2101d61e2807480db06bc03640758072032c1b8899280db040c18b8217098e01b401680c30aba0d8c231835d054a08cc16282c3052201d400489c102e609ec057809910ea016203ac94f02fe016409c80748187131c061856682070cf40818217005a0cf419881f5098e01b4128818b02fe08cc31181f713ee159c15882c508c60d7409c824f1382037404784e70e7e09cc1f182490e0a04be36586a7054604bc39a4251836e055c1194217898e0cf401682370a0e08cc31181ff058a0b0c2b38363052209ec2028320835f188c11941038362004c1868320818707fc119406d867a00b40368251012607d42ac838d066103062d887648127131c0c0818a80db08cc48481b703fe0cf4016825106620c540c089c512f1014e00b8232807f0aec14c844080270cd41938320800b208c2638005066e188440a838f087e0c444af824f053a1a4c14d805908ae01b414984430ac222ac2b384e70a1201ac19083d1081a0d240c88161003e006c3fa87350e661cbc39d82a301261cda002c621007e13140028013100e1e4a009c005007e131431080130d26115c2b38059098a05fc256830904a9004e00981390631004e0298005020627ec411895f007e131431080130b22161c2548319057221742b3830706120d2403ac95d11161c62009c5c702061f1418c4005820614f401f800506c201641aa85370642171c2ab86210bd215fc3e2855b0585004602c87c5058500160088823035e179c2f1851902060c44135803f098a001400983c3122d004e01f853f005a09e41db80c2800b14fc29b8321094a129c251837b0c560c142cb8081014e001410b4011807e14fc00884a70c562702008c03f035e156441185e30a3214f429b810313f6257c262802d0c42004c03a80c1126a00e4008834881830c8402c83c90b4e0dfc22380c1076506be31081ae8207040c20384190fe60c82081c03f04f200b426288230622169c1798103077a0b5c38c410387b6218408142d7807e09fe29f895c84f31cdc016803f0076075629f872c82b7056c0ea84aa80270c2c0098312818303043e840e38b36237a01fc621007e038c112c59b0a4a106420387c7100e17aa071c03f0c4201b4135872f054616b437680e30f02201c11240418a060fdc02082cb0c9908962de84c703fe158429688bf0bf21214396406d805a06f416b8513097e0a5c29b806c83431884188881e807f00fc01687330c421cd40d0827f05461cec2d682250dde0c943b587a309ce223a112c63d103500fe31087350e66068413f82a3005a0f443108547044a0c4408683250a4a139c45b857d0af20b3426385ad0dda1bbc37b876b0f461a4424788c50912002c2b58571007e0e241f7889511861a5c32280910d0a0176178805c844b00b431083f30b5a1bbc39d81ff044a09e2192c311021a17ba0d0c7f30c4209fc016873506421ccc39d8807064606844af831107e60c920d0c3230c4217bc1f1833f083e05a4192816103f206fa071c6ed0f02101c2e3859b0c4217b4135872f06f6093c33781a10e5a0d4c2f484e713f61cec37787a30e660a8c071848584fa12060ff89c688fb166c36644778086047a232c04302410e5e1e080a108220e5a21bc0a112610f56200879e872b0284208839481870de421b83d5018604ec226c78f0899117e296842708850ec61d8813b0899116e1b68388805f00bc04f80e086bf0d7c037445986da1f241d24421880a11aa0f4c31703d1040e081842084f7040c13d40a9820602a2211c1030845013e081804e81ff040c07f411982321c7208fc11f0e39047608e871c84ef09dc38e4417882e1c7220ac4150e391016202871c8087010c38e404980921c7204fc09f0e39044e089871c822f045c38e441d883a1c72134c2690e39026604c871c808b011438e404b80961c7220dc41b0e39107e20f871c81ef03dc38e40f381e61c72078c0f10e3903d607a871c88a317d422842b18bea0ac2226c5f50899113e2fa8544889317d422744458c221d02221c6070e8111063058740887f18243a0443d8c1a1d0221dc4430e8110e630e8740886315043a0441388921d0214ec29d0e810a6e14d8740881b)) (q (ReplayFast.packedGroup 6 0x42613d842d13ee06342b3401f819a005439d873d021216c413183f90466279c399801f04fe1c6200fc73b002a098c2d883f913ce1ccc1198015002e07fc26780390e5a277c1a4803b003e208439b41098e7a000439f80050e61041e26c8222819b005439d873d0212140406680010e62041c382877f022627040a0c1110b59044e00a873b0a0200043988107016f1c143bf80b70b59041e3ee88b9049e080c39740b785460d7405b86fb0c46109416c8866819b0054084873b0a021cf411981070e32257408885ad0dde19e43ee88b9049e033439741118a7e0a8a083c10904661cec280873d002a16c40ff80170e5a00ec39b81071146030439a83e301420ee421b884f131d041e15180d1020e007c410410980021cc439e81a10e7d01be1f7850300dd03361468850816f16a426388650072044c0b9898d016e2612025c2fb066a1034220401b86de05e200ac0cd002a04441fc804b003608cc39d81410e7a25740cb81090e5d065e14c830c828308cc00d81f10096257414c89c6822308cc00d804b04e2257414c8372818b0aac06188108097012c00d8233018a1cbc149830c818b033439d80150466006c062873d07f2042612d81ba818b0fe41b7817903ee093c39785b713ce0312025c01b04660054084807306de1c64138873506e6028407780c300960d9402189d082131cec066801b04660acc00a83f1021201cc1b7873d09e60d543d84109803608cc39d84bb134203160628732820f132449a40e1866e11fc21884aa819b1cfc00d8233018f0d5c16e40c5871e07e4183407384e207c4162406d853a0a6c34080c701b500fe1dc80e08037005400d873f0e76065c11981c11342049200dc197066e08cc00a873b06ae2054002873d134213dc036871913820a640c08919129a00fc0d782270b02165410880090276016406280cd075600c40b0801b02221ccc2b7873480db001439e84f7102a0d5c19b80170f561cb439785ad040e1bb437c86ef0dee1bd433786690d821a6c039821b069601b42a681c5028214b431c843f08861b6c13e84270a6a11542df8107125501ce1ab87ab0e5e005c39680050e7a13dc39981090e6a0f0c03941098e6600e43d1876b0d5a095c10383f3045e135416382d505a6208439b836d10de10ac08481630399065e0d6873f0e76140419b8233032e1cf44d081c9138206ac39783f513ad072600b85ad0dde1bd433c869b0aa61cbc14f829304d207ac15e81dd03fa153c4f9830b0a5a1b14222809f0699065e0d6873f0e761404119838f03fe065c183872f0546112a0e0c33706de0e3c0e0827b02f1070614f833c835b04bc1194073902a0d5c19b803900e6051c06181af0882074c02c41ab84d20a4c14f87ff01e2273a0cbc1ff06de0a4c1604179857e0a7418c4147802e0562097c35706220afc10e82c48213023c1f980ad091604243b088c2824b140413183f90e0104260a3810901b606b40d580ab03821162089c179041e1a3c4a840ff8ed60b3411487a309aa0fbc1b040f381e60472073c3cd11a502b6092842f0fb501be16984d480db0d2c47a804588be1532014c59106f200a200ac233008a2054036895d002901b621c803f060a09e200ac045005a205411984390e32005c00a83c108a6103c237833308d210ec0cb837b02b20da200ac233008a10e440a801502260b0a00ac04504661c6440a8439002a0c940cb83bb042e20942188320802b08cc21c8045005a26840e482b901860a7413e8719002e1eac188872f0e7a0b7440a837b0e6e0cdc0f4801500da110c1ac8431065e0c842f4857f07c203fc374807f0de5005639d873509ee1ccc10f86af002e056439682070066109c23080ad0fb601bc05580150de6013c0478323025e0e8441b867102c6059423980e683d3005c0ac846308ba01b20e4c43911b6030c0e441af881606ba0e4c439057d045e21c8313060a0b02036c9d108d6005419f804e808b1cfc022823300da0bac39e406d808a08cc036873a8227216c21d826080db13cc25b8439058607740f8885b087610f4189852d055a1b7433c88b90e5d01161198309022e011411980c3053a0a6414984390e761cf425b84f300da236c127811307762702089c2fb08d2209423683e30686177c383869b0a9a14b4009844280db044c03681c91381045e022823301860a7442d829b05320a4c21c81170e7a0d8c18b846b08420e4c20a8320822f0e5446d89c1015f0eec136811708d1011611980c3052610e446d804504f60114119837d0456065c14c895d0466030c14e8299052602bc089806d0e3207261e0815882270dec4e040af853a030c21c836303f607a4190406d8e9a1cbc0858734808b08cc061843911b60a7442d83df06fa0f940cb829905260e5439e8363015e1594128806d039209c442d859f0796183c022811306621bcc26f8086872b236c13889c106f61cbc1c6c1450e650406021847702020482189c43906250b0613482c0864f0cdc1938431087d087e166836d0ed61e8c40c821f128226421bdc039078a23c40c341bb896e247a070c93301c103be05080ee834b06940dd4371859a12ec3b587a309aa22f41fd836086cf04a439943558cf20d542ef4361859a12ec447848f0912231400584750c5a19740b340f581ea00221aac6790f46240c2ec85b305a616d42db8428860f) (ReplayFast.packedGroup 6 0x1cca024c06b0082003c13889c106e6055c39e805d00921cca02ec73b09e6003c21a83710ddd01260078039030e032c1e2807d0272027c004817b06ed010602080350e69010602e80490082003c037873d0c4627040fb872f0ee21c143bf814080df0ffc00a873b096e01c202ec0490082003c38c895d0e7e257c14a404980821cec024805d00de01dc39e815700ea093c1b34077802a1cec038c4f3018101be4d080750545017603580408093010400783ff00b9010600a80bd006b00d40248233019600e40078027055d00d6119801500920f0402080350e7601ac2d8806f0e5e096c3fd406f801e097c1b9829112360e8c157406b801e017639f851f05b9012600080490e62003c39f895f0a3e103c07188b50bdd012601a89c10e7612dc00a84f30b62003c398834501821fec39783e3049e096c1b9885d008604040c0804902420ed4023846700d60d42024c719049e003c12d82350e5a16a41b9882b10ba011c2324041801e09c4121403584661cf401a804100ea055c1278015001e188c0fa82c30546188c2d885ad135a1bb41f187810269010639e800f138224240fa84c70902024c0db811a806b095439e40318e6a002e39e800f006207e400f83f1002a16c439d89ef006a010417b84bb059a25f40b48129079e228c37686ef0dee058412784e709da13fc33787810ed619e436081bf0372049c40b83890452116c0c9807700160dac0c482a70ca6198433a87190e6e059c1008959029e109c076826500921b1c11f8009017e1cb2020c031006a1cf403c81d50e6500d6018801f07e200542d8873d0e76032401a873309760b344be816911461bbc37b84ed09fe1dac33c869108b6205c114800b03120a9c322868700b900d600b800f03f2005426780390e5a069c3df803b001208f439b4031817a0052014c3b10759007e00a89ef001e1cf4398801f0e7d009e0bd8350803f188416e400f805208cc00a800f0b62007c39d8027028a1fec12782630e5e23a44e0802905ee08cc00785d5002a1cec00f84f70a8e090c22882ab03ba0b12013c0290466005400785b1003e151c4d0873b09ee051406085ad0ff61bb437786f50cd61dac3d186790d361cd4397881d111e13e401382cd07d623a40b18165035212e4462872d0ed215542b982a700e20d3c33188b302ee0882014c015001e16c400f873b0ff6003c014823304b21cbc47489c080531ccc01480310782005400785b1003e151c4d0873b09ee00e407780cb00fa098c05188270e0a13243658009069205ec0ee89cb0cda05841a18855050900c6007801f0a8e268439d812501de1cca014c7350e76007c27b80150a8e268400785b1005203042d683ff0dda1ab439983c50072061c01784c9003a02ac3ce88590e6d00a64518734804f007c00a854713421cec298809c801f005400080310e621cfc013851f003e151c4d0873b09ee00a439a840f0b36010439785bd006a1cb400b8295062216b437686ef0dea1e043d1869b023e22b40378737030216a4044816302ca02442448471130614b42a7854d02de078c0074091858e0b2c24388cf0d2a08140524089802a007c39d8547134216b437a869b0dde1e8c27b848f09160b2c23889830a5a153c0b781e3086501be1da8379033606044b184e9014d00d6018873f00021cc410c803513810106135847c806b009c0148735081e147c00a873b07821eac234872f084e1e34446897c8053147c17b801f002a151c4d0873b09ee16b416686ed0dde13543c0876b0f460f8c49386370912023c188856b02420474044846b084e04dc2fd885b10ed009e17b801f002a151c4d0873b09ee25f41a586ed0dee1bd43c086910d821a6c10d81c50aaa15340ee852d0a5e009c39a859b006a1cb400b81810b5223a4014872f114e01bc19180410596107417e80e7073e193a037c75f0f1614741f4827d06220af201ac015043200ec39b89c1004e1cd41bc873b003e13dc00a897d0dea1a6c2d3859b0696151c4d0854d04361bdc36086ed0f0219bc01f80a1055e0fa4020821312020a1c3974027803e00542a389a106961cec27b897d0dea1a6c2a6852f04361bdc34886ef0f461dac066800d00de0b34447816302ca1a5c3b483030c860244013403180021cc4399873f01a200d439a80950e5a005c03180311232239c2ca821104ea002204ac7310e7e103c1df851f00f2086401c80df08d204ec00e837a806b000439887330e7e034400f854713421cec27b80350e5a23a400b82950e5e1c641888845012a1bb437786f50d5a1dac3d1811f00c60f4c49382d30d2e1a14018818105de1cdc0ce8226806b000439f80d10432270410c87310a3e1ccc00f80150a8e268401c83c50f56037c39780ab0506132400e80350e6e1e941b6824f0b5a044c37640d181a208cc00f80150e5a005c4bf411f803e005439d84730501034639980150076086439b89c1003b20841de80d1003a217a074c3fd068e0cb2072c5bd0ce2095c11c8199032a24ac07280e90e261b7c4cf855503c609040b641138cd619bc356893b054208241d281950cc9041e448811f0f36076422740cd859a1b2205bc257040e0a0c1508107117d007e00a873b019a007c39e802d0e7e098c3d687050efe02dc00085ad1382044439840b78e760054016873f04c602dc3d640d58c4600b40ab81ff01a9))) (q (q (ReplayFast.packedGroup 6 0x41bf80550e7e011c0058001042a02cc2118094808f07fc04240118056270401a845103ca00041bf80e1026207c4039818b01da0644211817f008e00cc2bd80108057270402b81e5063e00041bf805500561cfc005c7350e5a1cbc39983f1001500ae18f837f00aa0c6c00080d50ba61cfc07080a10b02025421183dd04d2025c08789d300560b9a04ac5b101c2174c1bf85a7063e035404a885b010a001c07e80b302b60f84131883d049a109c32086fe812f174c18f831b00020354050803f0b02043a04ac5d306fe1f1405c844701f604fa042c0e101da01d6095809480af270418d804b82520004025405581aa0ef4264889105e602fc3d781d90172113c34089b300b1012e07081f1024203b41734047806a000406a80e10262041c04e4015803206fa007c13101b9000607f86fb001e045400a8357008e0f0409c8000808f0054023800f06ae0cdc00281410222045406a809b01c201d409782f5019e12bc02784a906ca07644e884310186016419084130881011e00a811507720de404b800f06ae00140a081110136038409780cf06ca013c4e880c300960c9c1904015801e001408a8015081e0f04071851f000211bc02a80bb02b2052a00ac00f01c20454002801503ca0ee42d3805700d6021420380bb01d6011c4aa817b089e073c0c540578b4e04541dc80e1002a035406e80d1014e24fc15787f900ae11320a0c125001d037e0bf80de827308ac2008468823710e414f829304be06ca08ac9c101ff003c088811480c7038406a806281c7046c07f80e300d60c8209bc40d0885018e06e813700c502ce1348142800302cc000413782fa000208ac115000104d61c880008137026c000407b87160002005c00b00f504c615a8000825b0c540004129825a0002092c387000104861d3800081a7034c000411f82a2000206bc0d70001046e4f28000822f079c000411383860002088c1bd00010406174800081ff063c00040ef84de0002076c9470001039e4e2800081c7146c00040e18986000206fc77d00010376371800081ab11e400040d18fd20002067c297000103364428000817f200c00040b190020002053c9110001029611d80008147272400040a191c6000204ec6eb0001025e1728000812b25e40004093851e0002048c13100010236496800081130be40004085913a000203cc00b0cb101de438800080eb1fc400040718a0e0002037c339000101ae286800080c71274000405f82d6000202ec171000101461708000809314540004047892a0002021c497000100fe24d8000806b08dc00040238b32000200fc2db000100562ce8000801f08cc000800f0b3a000418a808c801f1cfc4ae87190e5a0aa400a800f0046000421c83c108f2167426187f101360c2400f816b055e25b41ea81b5012e0c840c280e08047000404d87330046098c1fc81c1004f1cf427d84bd0e01008e000809b0e66130c19b8479004e0bd4254838f0e7a13ec25e81c8801f0054396800101361ccc00783c1006a035439e8883004500d6000809b08f2130c3f8859d072e009c2c3896d05ea05ec442400f8016000404d8733098616c423c803b0e6e0de42d3802704c60fe44d1807b097a1cbc39e81ed001d009e00083b90142015c06e898f10b602d40bf8978802b009c00a84390063000426182b503e2064408182c2802b0cdc000859d025a0dd4399873d002a10d2013c72d000211e42ce84c30fe20ad41f381f102a220040c8817f02f600cc02c82af001202c406e81530772078200fc00108f2167400f402588620cea011c4fb04c61f7200fc49d05c6091200bc72f0526045a00ac0010b3a1ccc1f383d7097a0d2c0be400f800216743f886c508f6165c2e983208017120c000c00100ba1cc400780170015003e398800b0e5a0094007800b002a00d401d80430e7e257c018873d0b361cdc1bc801f0e7601042d3803f12fa0d2c15786ed0dee084c01387810d221b04397802307d20a0c19580488087007c01a83f9002a16c400587370e7601044be89e70182096c279872f0e7a0ee401a8015001e076c1d185a7001202d402840258e7612ec01a801503e60102005c00b0e6a1cc401a800f002a1c64021895f004a00c439e4043806a003c4e08719003e005439f83f9004a1cf40888971049e096c023872e80631884112401f846600c400a8035008600942ea800f003e1cf420e835280871cfc005873500be003c00a85b1006a09c41f68451022216b437687810085011e14683728087003c13881f1002a16a40c089c7098e060c4a7885d019e011c004804302320214116405f8e5a08d4018c031002e1c62018c03100ba1c642cd841d001e09c4050812100be0e643fa839b0b1a0e7202fc0a1083a0f0c106827680bb002c39a4049806a0d2c39d830105be0bc4165805e806327043968035002a00ec01880a1006a003c00a873700e60ee41bc8451131e213c01f4031806a003c00a803100e6151c228400b870a002c00f8049002a009401a40498e3200541c289ef0e62005c38c8015006a1cb401d8049006a005439d84b7001a0d2c39d8035096e16b437b86910dde003c16680ff04ba0bf2024c015006a00ec020c737003a1cca005c0150b620e1401a873b0cbe002a01ac0350e6a005401a89ef0e620104007827100d601241f686230e7a003c1b9805d00c6) (ReplayFast.packedGroup 6 0x26f408d82a8801b002c39f872d000a0aa4000873507fe000c184873d138204a400687cd1379002e002873f000227bc398873507fe1cb400180e10016098c12486ff0e0a1e04353877f046a1c640068733086a1cf4311815703fe0422006c0010e6a0bdc065870f0081002e070800113de1cc400180d503e204c400589c1032202c40d3803302fe0274049805903de0bd4254800d089e0c74037804a801b188c01a81f70031002e09489c0800f131c0034005800a1bea003c0070af603541c781b10202004a003c33701aa0e3c0d882d6800b000c002800708720c2439e80730e7e0e3400b40058016001c00180051382038400080d50e6a1cb439f87330e5e16c4006868b028a1cf4311815703fe0b0c03d80ed05ce003c17a873702920db415880110dfe22e4124806109ce0f8c29b80a101220c842bd87c480230a0c103866f0f021a5411c81c7041222fc0cc853300f21b52007c5a7026a0ac409e80ae801b09c400c81f102620dcc08f80b103ae0ac420280f301320212002c003000e270413481570e7a001407080010e6a1cb439f873309f612f421a80c10dea0f8c1f583fb0d36074400682f5001e026404f800900be05ec04980cc801f09a408e80f10dd2216c3798104801b000439a8733086a1bbc33c86ed0f0216c4070839f0776169c00681230516216c2fd82d101da109c29687f9054a0022006c90102be0a24168400584d20054002811e8017000405e4007800627041e2803900fa00bc004805f13b50016134840501ed000e37d800700060d5c00281110046000419b80d50e6a1cf400583f313820384067800f0e66028421a84bd0696139c37b86f50d821a6c006400f80460cdc00080d501de007401c800f01b602a4040808301ad003e1ab81110046021c14e813b0881002e0888023062223e4005400d808a1152005c11100460c4408b85ed021a0c82001c0e10002001c19b80d50e7e25744e0873507e2002c39b8003049e003400782f50e6612a41c78026801f0034000873507e2038419b80d505ee00e400881c10e7a26f427d86ff0e0a1c1c38486ad0d4e1a6c360845b10de02b4458800e802300e417b824f00021cd41b683f101c20acc19b80d504d21cbc2db8329105a1bfc38287070e12023c35686a70d361b0406d845b015a02ac163885705da0bbc254830f0d1a14b41c783430cae1cf43de814d09f604ca006c24f04e2097c09480310e5e1ccc1b785b70e7a12f44d140038016001c4e0873f01c2000400d873d005613ec00183c70e66051c062400380361cf4070802b09f61cdc000873507e20cdc06a82f70072003435786bd0dba02b400189bb11621c14353845b10de003e163808f01b602ac42b82ed0f9212a418781df05fd000e06a80e10022000439a800d0d5e00e4015801b066e003c001809f00ba03bc0528051069a0084036857b088a0d04012400f8072006c39e802b09f61cdc1f8800f0d4e1c142ef82670d1616bc14986c504a60c2a007c45b10de0b1c04780db01561ba442b811d02320bb419f80650099003601c801b0e7a00ac27d873707e21dac33c883108b6177c13387cf011e0b1c34585af01b60a4c374824b057a007c014824680171cfc000873507e22704003839f003a0104006824f001e009c0708337071e0dbc0ff88ab0ac2004c09b800a801f097c018872f00320dbc2db84e7001d00361cf8041003a000439a80e100361cf421a86ef0dee1bd433c86c10d360034015c1f102620dcc0818190805313840ae81ca803f029401f804300be03d42044011866e102c06f400d866e1cfc39983f106521cbc14f829305761cf427d84bd069615341188454800f1bec00389c10e5a001439e80e1024a008c000803b0e6e010439a85a7097a10d41a5800d0dda1bdc37a80630f021a4403b805f00ba077c0f180090702035c362872f0506229c35f8632800f08cc0f28011073e001c27389c10e7e16c4005800f8e7a000439a8041097a228a005c04900e20c82003c00f0002270400e873f00161cfc2d880e10022270400e85a7001e000406a87350e660fc400f8263107a268c37f870b0e0a12f43c086a70e7a08bc0ff813501da1b14014802b011e02a403f882d0f32259400385750ae20b1c16782c9008600fc2bd8161049a064c0d184d1056e1da40ba864a805707fc07080ed0d8a00ac01986f30f7e02d4004402b8b4e04d44c780e101da098c41e86ff0f02007402c80b9005614b44a98427027e03e403a402b81c2169c06a84a9054a00241d486b2805307fc07685b113460fc413e829105a21f9c019852d02261efc0c88563001205841ad80b506421bcc26885d109ca023c0c9882d0f3215d42b882cf059205543b4401f80021cd40708269003e1c4c3bf84350e7a07fc42880ed052200cc3df8009016a0264379401f84d2038400f84350e7a07fc42880ed04fa0a4416880330a5a1efc2b1800900ce09ca00fc26907e216c406482b30dde1bdc33c86c104ce036427d84f10e7a195c2d8812701920acc42881ff04fa0a44168805b0a5a05344d7400f8022047c0f289c10022007c00780198002038409881f10242012c0c58019063a0692007c5a7077a0bcc007857f0051007e008825f003e0056000813103e20054090401f84be04c40f881210372007c0cf832080230c6c18f89c10056004419d81e5063e)) (q (ReplayFast.packedGroup 3 0x14003800b018e082c19b81110046000406a80e1019e003c14e80c310b6004400680a100d60c84201822b014600241c1808b01ad0046077804f006e0d7a007c20b066e0444220832704560c82003c001000e02f2006c05f0111001e00180050016147c0928001005a044401180d501c21cf406789c10f560034050872d09ce002c00087350e661cbc25e85ad040e0a0c376877f0cde1e0401e8007059e0392006c00101aa03bc1e28039019601f4054400b8a3e04440118417062217b2003c283016e00f416484fd01d100160058337000a000439a873f07fe1cb4001800d0e66001c39e84bd086a042c377872f0cf2) (ReplayFast.packedGroup 1 0x100a626fc001800101a6039c0c080e110ba02340344003937e04b4000c6fb0006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2368220 : (runProg 6 (evenMask 217) (s2368220,get4 s2368220 0) p2368220).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h28 h44 h51 h58 h59 h60 h64 h80 h84 h90
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3903 u26 26) u90 90)
  have u67 := (R (R Z3904 u26 26) u90 90)
  have u33 := (R (R Z4020 u26 26) u90 90)
  have u97 := (R (R Z4021 u26 26) u90 90)
  have u39 := (R (R Z4023 u26 26) u90 90)
  have u103 := (R (R Z4024 u26 26) u90 90)
  have u115 := (R (R (R Z4029 u26 26) u51 51) u90 90)
  have good : Claims4 f s2368220 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u84 Z1227 84),Z2356,Z3253⟩,⟨(R u65 Z421 65),Z1560,(R u121 (R u115 Z2529 115) 121),Z3632⟩,⟨(R Z651 u69 69),(R Z1843 u44 44),Z2771,Z3874⟩,⟨(R u115 (R u84 Z952 84) 115),(R u121 Z2106 121),(R u121 Z2934 121),(R u115 (R u84 Z952 84) 115)⟩⟩,⟨⟨Z87,(R Z1367 u59 59),Z2377,Z3305⟩,⟨Z479,Z1591,(R u115 Z2627 115),Z3699⟩,⟨(R Z704 u80 80),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2797,Z3965⟩,⟨Z1060,(R (R Z2191 u44 44) u59 59),(R u121 (R u115 Z3036 115) 121),Z1060⟩⟩,⟨⟨Z267,Z1475,Z2415,Z3341⟩,⟨Z538,(R Z1656 u80 80),(R u115 Z2676 115),Z3762⟩,⟨Z762,(R u101 Z1941 101),(R u115 Z2843 115),(R (R Z4033 u26 26) u90 90)⟩,⟨(R u7 Z1132 7),Z2262,(R u57 Z3124 57),(R u7 Z1132 7)⟩⟩,⟨⟨(R u7 Z343 7),Z1516,Z2466,Z3496⟩,⟨(R (R Z598 u80 80) u92 92),Z1754,(R u101 Z2736 101),Z3829⟩,⟨Z864,Z2056,Z2907,Z864⟩,⟨Z1197,Z2325,Z3188,Z1197⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R u57 Z1253 57),Z2362,Z3259⟩,⟨(R u65 Z428 65),Z1571,(R Z2562 u58 58),Z3645⟩,⟨Z663,Z1851,Z2781,Z3878⟩,⟨(R (R u84 Z1017 84) u92 92),(R (R Z2138 u44 44) u58 58),(R u121 Z2938 121),(R (R u84 Z1017 84) u92 92)⟩⟩,⟨⟨Z178,(R Z1389 u92 92),Z2383,(R Z3315 u124 124)⟩,⟨(R Z491 u90 90),Z1597,(R u115 Z2641 115),Z3712⟩,⟨(R u7 Z714 7),(R u37 Z1910 37),Z2803,Z4005⟩,⟨Z1087,Z2198,(R u121 (R u115 Z3040 115) 121),Z1087⟩⟩,⟨⟨Z290,Z1497,Z2424,Z3384⟩,⟨Z546,Z1723,(R u115 (R u84 Z2683 84) 115),Z3776⟩,⟨Z774,Z2025,Z2865,Z4061⟩,⟨(R u7 Z1149 7),(R Z2272 u124 124),(R u121 Z3138 121),(R u7 Z1149 7)⟩⟩,⟨⟨(R u71 Z366 71),Z1529,(R Z2484 u80 80),Z3534⟩,⟨Z609,(R Z1761 u97 97),Z2754,Z3840⟩,⟨(R u84 Z891 84),(R Z2060 u103 103),Z2911,(R u84 Z891 84)⟩,⟨Z1212,Z2333,Z3205,Z1212⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u121 Z1277 121),Z2368,Z3263⟩,⟨Z444,Z1582,Z2573,Z3658⟩,⟨Z685,Z1868,Z2788,Z3882⟩,⟨(R (R u84 Z1022 84) u92 92),Z2161,(R u121 Z2942 121),(R (R u84 Z1022 84) u92 92)⟩⟩,⟨⟨(R u84 Z183 84),(R u28 Z1400 28),Z2392,Z3321⟩,⟨Z520,Z1605,(R u115 Z2645 115),Z3719⟩,⟨(R u7 Z723 7),(R u101 Z1933 101),Z2815,(R (R Z4019 u26 26) u90 90)⟩,⟨Z1105,Z2220,(R u57 Z3106 57),Z1105⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1502,Z2435,Z3443⟩,⟨(R u28 Z560 28),Z1728,Z2700,Z3783⟩,⟨(R u1 Z819 1),Z2031,(R Z2883 u64 64),Z4139⟩,⟨(R u71 Z1167 71),Z2276,(R u121 Z3149 121),(R u71 Z1167 71)⟩⟩,⟨⟨(R u1 Z389 1),Z1540,Z2488,Z3593⟩,⟨Z628,(R (R (R (R Z1791 u3 3) u33 33) u39 39) u51 51),Z2762,Z3860⟩,⟨(R u84 Z906 84),(R u57 Z2074 57),(R u57 Z2926 57),(R u84 Z906 84)⟩,⟨(R u84 Z1219 84),Z2341,Z3209,(R u84 Z1219 84)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1341,Z2372,Z3298⟩,⟨Z467,Z1586,Z2589,Z3670⟩,⟨(R Z699 u80 80),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2793,(R (R Z3942 u26 26) u90 90)⟩,⟨Z1032,Z2167,(R u121 Z2977 121),Z1032⟩⟩,⟨⟨(R u84 Z187 84),Z1469,Z2409,Z3328⟩,⟨Z526,Z1634,Z2659,Z3757⟩,⟨(R u71 Z748 71),(R u101 Z1937 101),Z2834,(R (R Z4027 u26 26) u90 90)⟩,⟨Z1124,Z2253,(R u57 Z3116 57),Z1124⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1509,(R (R Z2460 u44 44) u64 64),Z3481⟩,⟨Z581,Z1749,(R u37 Z2716 37),Z3824⟩,⟨(R u65 Z843 65),Z2052,Z2889,Z4157⟩,⟨(R u71 Z1174 71),(R u101 Z2304 101),(R (R Z3179 u58 58) u64 64),(R u71 Z1174 71)⟩⟩,⟨⟨(R u1 Z398 1),(R Z1547 u90 90),(R u121 (R u115 Z2516 115) 121),Z3616⟩,⟨Z637,Z1819,Z2767,Z3864⟩,⟨(R u84 Z945 84),(R u121 Z2093 121),(R u121 Z2930 121),(R u84 Z945 84)⟩,⟨Z1223,Z2345,(R (R Z3233 u59 59) u64 64),Z1223⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1228,Z2358,Z3256⟩,⟨(R u65 Z422 65),Z1566,Z2541,Z3633⟩,⟨Z652,(R Z1844 u44 44),Z2772,Z3875⟩,⟨(R u115 Z958 115),(R u121 Z2109 121),(R u121 Z2935 121),(R u115 Z958 115)⟩⟩,⟨⟨Z141,Z1379,Z2378,Z3306⟩,⟨Z481,Z1592,(R u115 Z2632 115),Z3707⟩,⟨Z705,Z1905,Z2798,Z3974⟩,⟨(R Z1072 u69 69),(R (R Z2193 u44 44) u59 59),(R u121 Z3037 121),(R Z1072 u69 69)⟩⟩,⟨⟨Z287,Z1494,Z2418,Z3353⟩,⟨(R Z540 u67 67),(R (R Z1657 u80 80) u92 92),(R u115 (R u84 Z2677 84) 115),Z3763⟩,⟨Z765,Z2011,(R u115 Z2850 115),Z4050⟩,⟨(R u7 Z1137 7),Z2264,(R u121 Z3132 121),(R u7 Z1137 7)⟩⟩,⟨⟨(R u7 Z344 7),Z1520,Z2472,Z3500⟩,⟨Z599,Z1755,(R u101 Z2742 101),Z3830⟩,⟨Z871,Z2057,Z2908,Z871⟩,⟨Z1198,Z2329,Z3193,Z1198⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u57 Z1254 57),Z2365,Z3260⟩,⟨(R u65 Z430 65),Z1572,(R Z2563 u58 58),Z3649⟩,⟨Z664,Z1865,Z2783,Z3879⟩,⟨(R (R u84 Z1018 84) u92 92),(R (R Z2140 u44 44) u58 58),(R u121 Z2939 121),(R (R u84 Z1018 84) u92 92)⟩⟩,⟨⟨(R u84 Z179 84),(R Z1390 u92 92),Z2385,(R Z3316 u124 124)⟩,⟨Z493,Z1598,(R u115 Z2642 115),Z3713⟩,⟨(R u7 Z716 7),(R u37 Z1913 37),Z2804,Z4011⟩,⟨Z1101,Z2203,(R u121 Z3041 121),Z1101⟩⟩,⟨⟨Z293,Z1498,(R Z2430 u103 103),Z3385⟩,⟨(R u28 Z549 28),Z1724,(R u84 Z2686 84),Z3778⟩,⟨Z776,Z2028,Z2871,Z4108⟩,⟨(R u71 Z1158 71),(R Z2273 u124 124),(R u121 Z3142 121),(R u71 Z1158 71)⟩⟩,⟨⟨(R u71 Z367 71),Z1530,(R Z2485 u80 80),Z3572⟩,⟨(R Z620 u5 5),(R Z1763 u97 97),Z2757,Z3854⟩,⟨(R u84 Z894 84),Z2064,(R u57 Z2923 57),(R u84 Z894 84)⟩,⟨(R u84 Z1213 84),Z2335,Z3206,(R u84 Z1213 84)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u121 Z1279 121),Z2369,Z3292⟩,⟨Z447,Z1583,Z2579,Z3661⟩,⟨Z695,Z1869,Z2790,Z3883⟩,⟨Z1023,Z2164,(R u121 Z2943 121),Z1023⟩⟩,⟨⟨(R u84 Z184 84),(R u60 (R u28 Z1401 28) 60),Z2394,Z3322⟩,⟨Z522,Z1606,(R u115 Z2646 115),Z3722⟩,⟨(R u71 Z742 71),(R u101 Z1934 101),(R (R Z2829 u39 39) u51 51),(R (R Z4022 u26 26) u90 90)⟩,⟨Z1112,Z2222,(R u57 Z3110 57),Z1112⟩⟩,⟨⟨(R u71 Z320 71),Z1503,Z2444,Z3449⟩,⟨(R u28 Z563 28),Z1729,(R u37 Z2703 37),Z3806⟩,⟨(R u1 Z823 1),(R Z2033 u39 39),(R Z2884 u64 64),Z4149⟩,⟨(R u71 Z1169 71),(R u37 Z2278 37),(R u121 Z3150 121),(R u71 Z1169 71)⟩⟩,⟨⟨(R u1 Z392 1),Z1541,(R u57 Z2493 57),Z3596⟩,⟨Z629,(R u115 Z1799 115),Z2764,Z3861⟩,⟨(R Z915 u90 90),(R u57 Z2076 57),(R u57 Z2927 57),(R Z915 u90 90)⟩,⟨(R u84 Z1220 84),Z2342,Z3210,(R u84 Z1220 84)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u28 Z1342 28),Z2373,Z3299⟩,⟨Z470,Z1588,Z2590,Z3674⟩,⟨(R Z700 u80 80),(R u101 Z1891 101),Z2794,Z3961⟩,⟨Z1050,Z2168,(R u121 Z2978 121),Z1050⟩⟩,⟨⟨(R Z189 u67 67),Z1470,Z2411,Z3331⟩,⟨Z529,Z1636,(R u60 Z2661 60),Z3758⟩,⟨(R u71 Z749 71),(R u101 Z1938 101),(R u115 Z2837 115),(R (R Z4028 u26 26) u90 90)⟩,⟨Z1125,Z2256,(R u57 Z3117 57),Z1125⟩⟩,⟨⟨Z334,Z1510,(R (R Z2461 u44 44) u64 64),Z3486⟩,⟨(R (R Z593 u80 80) u92 92),Z1750,Z2722,Z3825⟩,⟨(R u65 Z849 65),Z2053,Z2895,Z4167⟩,⟨(R u71 Z1175 71),(R u101 Z2307 101),(R (R Z3180 u58 58) u64 64),(R u71 Z1175 71)⟩⟩,⟨⟨(R u1 Z405 1),(R Z1551 u90 90),(R u121 Z2519 121),Z3618⟩,⟨Z641,Z1824,Z2768,Z3866⟩,⟨(R u115 (R u84 Z947 84) 115),(R u121 Z2096 121),(R u121 Z2931 121),(R u115 (R u84 Z947 84) 115)⟩,⟨Z1224,Z2346,(R (R Z3234 u59 59) u64 64),Z1224⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1235,Z2359,Z3257⟩,⟨(R u65 Z424 65),Z1568,Z2544,Z3642⟩,⟨Z653,Z1846,Z2773,Z3876⟩,⟨(R u84 Z999 84),Z2117,(R u121 Z2936 121),(R u84 Z999 84)⟩⟩,⟨⟨Z159,Z1384,Z2381,Z3310⟩,⟨Z484,Z1594,(R u115 Z2637 115),Z3708⟩,⟨(R u7 Z710 7),(R u37 Z1906 37),Z2799,(R (R Z3999 u26 26) u90 90)⟩,⟨(R Z1075 u69 69),(R (R Z2194 u44 44) u59 59),(R u121 Z3038 121),(R Z1075 u69 69)⟩⟩,⟨⟨Z288,Z1495,Z2420,Z3359⟩,⟨(R Z541 u67 67),(R (R Z1658 u80 80) u92 92),(R u115 Z2679 115),Z3767⟩,⟨Z771,Z2022,(R Z2856 u103 103),Z4053⟩,⟨(R u7 Z1139 7),Z2267,(R u121 Z3136 121),(R u7 Z1139 7)⟩⟩,⟨⟨(R u71 Z361 71),(R Z1521 u26 26),Z2478,Z3505⟩,⟨Z602,Z1758,Z2748,Z3833⟩,⟨Z883,(R Z2058 u103 103),Z2909,Z883⟩,⟨(R u84 Z1209 84),Z2330,Z3200,(R u84 Z1209 84)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u121 Z1274 121),Z2366,Z3261⟩,⟨Z436,Z1580,(R Z2565 u58 58),Z3651⟩,⟨Z670,Z1866,Z2784,Z3880⟩,⟨(R (R u84 Z1020 84) u92 92),(R (R Z2141 u44 44) u58 58),(R u121 Z2940 121),(R (R u84 Z1020 84) u92 92)⟩⟩,⟨⟨(R u84 Z181 84),(R Z1391 u92 92),Z2388,Z3318⟩,⟨Z509,Z1600,(R u115 Z2643 115),Z3716⟩,⟨(R u7 Z720 7),Z1931,Z2806,(R (R Z4017 u26 26) u90 90)⟩,⟨Z1102,Z2217,(R (R u60 (R (R (R Z3073 u44 44) u58 58) u59 59) 60) u64 64),Z1102⟩⟩,⟨⟨(R Z296 u69 69),Z1499,(R Z2432 u103 103),Z3388⟩,⟨(R u28 Z552 28),Z1726,(R u84 Z2689 84),Z3780⟩,⟨Z779,Z2029,(R Z2880 u64 64),Z4110⟩,⟨(R u71 Z1163 71),(R Z2274 u124 124),(R u121 Z3143 121),(R u71 Z1163 71)⟩⟩,⟨⟨(R u71 Z370 71),Z1534,(R Z2486 u80 80),Z3579⟩,⟨(R Z621 u5 5),Z1765,Z2758,Z3858⟩,⟨(R u84 Z902 84),(R u57 Z2067 57),(R u57 Z2924 57),(R u84 Z902 84)⟩,⟨(R u84 Z1215 84),Z2336,Z3207,(R u84 Z1215 84)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u121 Z1280 121),Z2370,Z3293⟩,⟨Z453,Z1584,Z2586,Z3663⟩,⟨Z696,Z1870,Z2791,Z3885⟩,⟨Z1025,Z2165,(R u121 Z2944 121),Z1025⟩⟩,⟨⟨Z185,(R u60 (R u28 Z1404 28) 60),Z2401,Z3325⟩,⟨Z523,(R u28 Z1607 28),Z2647,Z3733⟩,⟨(R u71 Z745 71),(R u101 Z1935 101),(R (R Z2832 u39 39) u51 51),(R (R Z4025 u26 26) u90 90)⟩,⟨Z1119,Z2250,(R u57 Z3111 57),Z1119⟩⟩,⟨⟨(R u71 Z321 71),Z1504,(R (R Z2456 u44 44) u64 64),Z3469⟩,⟨Z574,Z1732,(R u37 Z2710 37),Z3820⟩,⟨Z833,Z2049,(R Z2885 u64 64),Z4154⟩,⟨(R u71 Z1171 71),(R u37 Z2291 37),Z3158,(R u71 Z1171 71)⟩⟩,⟨⟨(R u1 Z395 1),Z1542,(R u57 Z2497 57),Z3604⟩,⟨Z631,(R (R (R Z1813 u67 67) u97 97) u103 103),Z2765,Z3862⟩,⟨Z917,(R u57 Z2080 57),(R u57 Z2928 57),Z917⟩,⟨(R u84 Z1221 84),Z2343,Z3211,(R u84 Z1221 84)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u28 Z1344 28),Z2374,Z3300⟩,⟨Z473,Z1589,Z2591,Z3675⟩,⟨(R Z701 u80 80),(R u101 Z1892 101),Z2795,(R (R Z3962 u26 26) u90 90)⟩,⟨Z1054,Z2169,(R u121 Z2980 121),Z1054⟩⟩,⟨⟨Z261,Z1471,Z2412,Z3337⟩,⟨Z531,(R (R Z1653 u80 80) u92 92),(R u60 Z2664 60),Z3759⟩,⟨(R u71 Z751 71),(R u101 Z1939 101),(R u115 Z2839 115),(R (R Z4030 u26 26) u90 90)⟩,⟨Z1126,Z2258,(R u57 Z3118 57),Z1126⟩⟩,⟨⟨(R u7 Z341 7),Z1514,Z2462,Z3488⟩,⟨(R (R Z595 u80 80) u92 92),Z1752,(R u101 Z2729 101),Z3827⟩,⟨(R u65 Z854 65),Z2054,Z2901,(R u65 Z854 65)⟩,⟨Z1182,(R u101 Z2311 101),(R (R Z3181 u58 58) u64 64),Z1182⟩⟩,⟨⟨(R u65 Z415 65),Z1553,(R u121 Z2523 121),Z3619⟩,⟨Z644,(R Z1839 u44 44),Z2769,Z3868⟩,⟨(R u84 Z948 84),(R u121 Z2100 121),(R u121 Z2932 121),(R u84 Z948 84)⟩,⟨(R u84 Z1225 84),Z2347,(R (R Z3236 u59 59) u64 64),(R u84 Z1225 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u57 Z1248 57),Z2361,Z3258⟩,⟨(R u65 Z427 65),Z1569,Z2551,Z3644⟩,⟨Z656,Z1849,Z2780,Z3877⟩,⟨(R u84 Z1012 84),Z2126,(R u121 Z2937 121),(R u84 Z1012 84)⟩⟩,⟨⟨(R (R Z162 u3 3) u20 20),(R Z1388 u92 92),Z2382,(R Z3311 u124 124)⟩,⟨(R Z487 u90 90),Z1595,(R u115 Z2639 115),Z3710⟩,⟨(R u7 Z713 7),(R u37 Z1907 37),Z2802,Z4001⟩,⟨Z1076,(R (R Z2195 u44 44) u59 59),(R u121 (R u115 Z3039 115) 121),Z1076⟩⟩,⟨⟨Z289,Z1496,Z2421,Z3382⟩,⟨(R Z545 u67 67),Z1712,(R u115 (R u84 Z2680 84) 115),Z3769⟩,⟨Z773,Z2023,Z2859,Z4059⟩,⟨(R u7 Z1145 7),(R Z2270 u124 124),(R u121 Z3137 121),(R u7 Z1145 7)⟩⟩,⟨⟨(R u71 Z364 71),Z1528,(R Z2483 u80 80),Z3506⟩,⟨Z605,(R Z1760 u97 97),Z2753,Z3835⟩,⟨(R (R Z885 u20 20) u26 26),(R Z2059 u103 103),Z2910,(R (R Z885 u20 20) u26 26)⟩,⟨Z1210,Z2332,Z3202,Z1210⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u121 Z1276 121),Z2367,Z3262⟩,⟨Z440,Z1581,(R Z2567 u58 58),Z3656⟩,⟨Z671,Z1867,Z2786,Z3881⟩,⟨(R (R u84 Z1021 84) u92 92),(R (R Z2143 u44 44) u58 58),(R u121 Z2941 121),(R (R u84 Z1021 84) u92 92)⟩⟩,⟨⟨Z182,(R Z1392 u92 92),Z2389,Z3319⟩,⟨Z512,Z1603,(R u115 Z2644 115),Z3718⟩,⟨(R u7 Z722 7),(R u101 Z1932 101),Z2808,(R (R Z4018 u26 26) u90 90)⟩,⟨Z1104,Z2219,Z3105,Z1104⟩⟩,⟨⟨(R Z298 u69 69),Z1500,(R Z2434 u103 103),Z3390⟩,⟨(R u28 Z558 28),Z1727,(R u84 Z2692 84),Z3782⟩,⟨Z811,Z2030,(R Z2881 u64 64),Z4112⟩,⟨(R u71 Z1165 71),(R Z2275 u124 124),(R u121 Z3144 121),(R u71 Z1165 71)⟩⟩,⟨⟨(R Z386 u80 80),Z1536,(R Z2487 u80 80),Z3589⟩,⟨Z626,(R (R (R (R Z1788 u3 3) u33 33) u39 39) u51 51),Z2760,Z3859⟩,⟨(R u84 Z903 84),(R u57 Z2070 57),(R u57 Z2925 57),(R u84 Z903 84)⟩,⟨Z1217,Z2340,Z3208,Z1217⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z1282 u90 90),Z2371,Z3294⟩,⟨Z458,Z1585,Z2588,Z3665⟩,⟨Z697,(R u37 Z1875 37),Z2792,Z3886⟩,⟨Z1028,Z2166,(R u121 Z2945 121),Z1028⟩⟩,⟨⟨(R u84 Z186 84),(R u60 (R u28 Z1413 28) 60),(R Z2404 u39 39),Z3327⟩,⟨Z525,(R Z1630 u64 64),(R u60 Z2658 60),Z3756⟩,⟨(R u71 Z746 71),(R u101 Z1936 101),(R u115 Z2833 115),(R (R Z4026 u26 26) u90 90)⟩,⟨Z1120,Z2251,(R u57 Z3112 57),Z1120⟩⟩,⟨⟨(R u71 Z330 71),Z1508,(R (R Z2458 u44 44) u64 64),Z3475⟩,⟨Z576,(R Z1735 u33 33),(R u37 Z2712 37),Z3821⟩,⟨(R u65 Z840 65),Z2051,Z2888,Z4156⟩,⟨(R u71 Z1172 71),Z2299,Z3178,(R u71 Z1172 71)⟩⟩,⟨⟨(R u1 Z396 1),Z1546,(R (R Z2511 u33 33) u51 51),Z3613⟩,⟨Z635,Z1818,Z2766,Z3863⟩,⟨(R (R (R Z940 u3 3) u20 20) u51 51),(R Z2086 u33 33),(R (R (R u57 Z2929 57) u58 58) u59 59),(R (R (R Z940 u3 3) u20 20) u51 51)⟩,⟨Z1222,Z2344,(R (R Z3232 u59 59) u64 64),Z1222⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u28 Z1347 28),Z2375,Z3304⟩,⟨Z477,Z1590,Z2593,Z3690⟩,⟨(R Z702 u80 80),(R u101 Z1901 101),Z2796,Z3964⟩,⟨Z1058,Z2170,(R (R Z2998 u90 90) u124 124),Z1058⟩⟩,⟨⟨Z264,Z1473,Z2414,Z3339⟩,⟨Z535,(R (R Z1655 u80 80) u92 92),(R u115 Z2674 115),Z3760⟩,⟨(R Z754 u80 80),(R u101 Z1940 101),Z2841,(R (R Z4032 u26 26) u90 90)⟩,⟨Z1128,Z2260,(R u57 Z3123 57),Z1128⟩⟩,⟨⟨(R u7 Z342 7),Z1515,Z2463,Z3495⟩,⟨(R (R Z597 u80 80) u92 92),Z1753,(R u101 Z2732 101),Z3828⟩,⟨Z859,Z2055,Z2906,Z859⟩,⟨Z1186,(R u101 Z2317 101),(R (R Z3184 u58 58) u64 64),Z1186⟩⟩,⟨⟨(R u65 Z418 65),Z1557,(R u121 (R u115 Z2525 115) 121),Z3620⟩,⟨(R Z646 u69 69),(R Z1842 u44 44),Z2770,Z3873⟩,⟨(R u115 (R u84 Z950 84) 115),(R u121 Z2102 121),(R u121 Z2933 121),(R u115 (R u84 Z950 84) 115)⟩,⟨(R u84 Z1226 84),Z2348,(R Z3237 u59 59),(R u84 Z1226 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2368220 ok2368220)
