import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s2247888 : Store4 := (node (node (node (node (node (lf 286739) (lf 106115691372703) (lf 69826572574827) (lf 1015875)) (node (lf 46730922074131) (lf 1925327) (lf 8389607516) (lf 46730922074131)) (node (lf 6509830169) (lf 48933972287513) (lf 3342667) (lf 6509830169)) (node (lf 16040468655) (lf 7181492323) (lf 126455112319016) (lf 16040468655))) (node (node (lf 4630814725) (lf 35738289045536) (lf 62129856946225) (lf 15034081376)) (node (lf 100615985504407) (lf 1712335) (lf 140203706269886) (lf 100615985504407)) (node (lf 2886000675) (lf 1810525) (lf 10201653272) (lf 2886000675)) (node (lf 132503030833321) (lf 4353927054535982366758) (lf 16107536496) (lf 132503030833321))) (node (node (lf 79791760533807327459983364) (lf 55531042086981) (lf 974947) (lf 131955757547606)) (node (lf 972865490711134344) (lf 132506252353681) (lf 3326211) (lf 972865490711134344)) (node (lf 100616656707747) (lf 14832845004) (lf 14362001415) (lf 100616656707747)) (node (lf 105015642742935) (lf 62129454227497) (lf 13087752250) (lf 105015642742935))) (node (node (lf 1433759) (lf 44535120453641) (lf 8523800631) (lf 1433759)) (node (lf 6375596055) (lf 122060287959238) (lf 3227943) (lf 6375596055)) (node (lf 127555161366694) (lf 1843297) (lf 109961363914776) (lf 127555161366694)) (node (lf 1581229) (lf 16040960235) (lf 12885590080) (lf 1581229)))) (node (node (node (lf 1335429) (lf 140200551866551) (lf 69826438324327) (lf 13422420040)) (node (lf 46730922074117) (lf 6241755205) (lf 69827243663455) (lf 46730922074117)) (node (lf 53328528744465) (lf 123709622509769) (lf 3277151) (lf 53328528744465)) (node (lf 1450033) (lf 59930162520101) (lf 12483657786) (lf 1450033))) (node (node (lf 73735) (lf 141300197744817) (lf 132507192107241) (lf 1015887)) (node (lf 118209782210711) (lf 1712209) (lf 141303419248833) (lf 118209782210711)) (node (lf 55528088969251) (lf 68725718605909) (lf 12214255623) (lf 55528088969251)) (node (lf 132503030800529) (lf 127558852591782) (lf 105565330604086) (lf 132503030800529))) (node (node (lf 110512261243017) (lf 97926681115943859833552900) (lf 1007699) (lf 131956428636256)) (node (lf 10404369013426501148690) (lf 46734814781461) (lf 3195149) (lf 10404369013426501148690)) (node (lf 127005875298467) (lf 69825498701911) (lf 16107233392) (lf 127005875298467)) (node (lf 12282282134) (lf 7584161833) (lf 117660227125306) (lf 12282282134))) (node (node (lf 3288473609) (lf 8560262142083443769540) (lf 8523849851) (lf 3288473609)) (node (lf 12819112095) (lf 1777753) (lf 3178801) (lf 12819112095)) (node (lf 1342130966160039970) (lf 436900846807679008) (lf 10201366552) (lf 1342130966160039970)) (node (lf 35738356244527) (lf 68727060930667) (lf 131954281152576) (lf 35738356244527)))) (node (node (node (lf 1597587) (lf 140200551833759) (lf 132507192090855) (lf 13422592072)) (node (lf 47830433718291) (lf 15906480325) (lf 572024230805094462) (lf 47830433718291)) (node (lf 123705863954585) (lf 123159866687688) (lf 3342701) (lf 123705863954585)) (node (lf 62126769446953) (lf 486445941139456068) (lf 13423181896) (lf 62126769446953))) (node (node (lf 1122439) (lf 581699) (lf 141303419363505) (lf 14362001492)) (node (lf 396334361072549896) (lf 53331750363153) (lf 1157564758318907584) (lf 396334361072549896)) (node (lf 1368103) (lf 6510321749) (lf 12886007872) (lf 1368103)) (node (lf 3959840803) (lf 7047274597) (lf 12214460470) (lf 3959840803))) (node (node (lf 647185) (lf 56630687899719) (lf 679987) (lf 17046683748)) (node (lf 17593931038732) (lf 414377900465750036) (lf 3260687) (lf 17593931038732)) (node (lf 26940786663433) (lf 105785658228184424664121374) (lf 17046757502) (lf 26940786663433)) (node (lf 279255615845777434) (lf 128108608430249) (lf 131953878499386) (lf 279255615845777434))) (node (node (lf 10805715081) (lf 8560262142083443753096) (lf 8523833451) (lf 10805715081)) (node (lf 14966841503) (lf 48934106603545) (lf 3227973) (lf 14966841503)) (node (lf 3288719403) (lf 8302034753247350751392) (lf 100066832859176) (lf 3288719403)) (node (lf 35738356211743) (lf 68727060930637) (lf 1695811) (lf 35738356211743)))) (node (node (node (lf 2483101701) (lf 1581121) (lf 140203773485287) (lf 139651399532616)) (node (lf 84022336846697872777953286) (lf 663631) (lf 140754603065566) (lf 84022336846697872777953286)) (node (lf 1008911880453079192) (lf 6107586587) (lf 3252619) (lf 1008911880453079192)) (node (lf 132503030849709) (lf 1892455) (lf 14362706006) (lf 132503030849709))) (node (node (lf 1122313) (lf 1630403) (lf 9445818464107209818288) (lf 16107044948)) (node (lf 119307280507017) (lf 132506252353741) (lf 3195139) (lf 119307280507017)) (node (lf 56628540153895) (lf 6241820749) (lf 1695751) (lf 56628540153895)) (node (lf 531458844581576742) (lf 62129454243913) (lf 12214632502) (lf 531458844581576742))) (node (node (lf 1187975) (lf 7896134315035445444742) (lf 974935) (lf 17046683772)) (node (lf 4228128799) (lf 4353854988144777773126) (lf 3227927) (lf 4228128799)) (node (lf 468400752277372936) (lf 140202833862871) (lf 102264782405656) (lf 468400752277372936)) (node (lf 549471593488007194) (lf 7315742819) (lf 13087801408) (lf 549471593488007194))) (node (node (lf 1543675923) (lf 12175328519692063703106) (lf 8255135803) (lf 1543675923)) (node (lf 4362346527) (lf 53332287332425) (lf 3195211) (lf 4362346527)) (node (lf 4228243499) (lf 9445746396616225063072) (lf 109962437656616) (lf 4228243499)) (node (lf 69823216705591) (lf 132507057873069) (lf 14362001475) (lf 69823216705591))))) (node (node (node (node (lf 9518817198302440767492) (lf 140200686117047) (lf 69826572574823) (lf 1597564)) (node (lf 5704425491) (lf 1053962173398220994) (lf 68727664902236) (lf 5704425491)) (node (lf 4362346513) (lf 5973385241) (lf 3178833) (lf 4362346513)) (node (lf 12819226791) (lf 6913024035) (lf 11275305000) (lf 12819226791))) (node (node (lf 13221568645) (lf 4362469408) (lf 508967238281003088) (lf 819279)) (node (lf 118208171548823) (lf 1695943) (lf 141304358904033) (lf 118208171548823)) (node (lf 6644097059) (lf 53332555817045) (lf 11274616839) (lf 6644097059)) (node (lf 132504104607917) (lf 130857454854342) (lf 1409148) (lf 132504104607917))) (node (node (lf 92919001391241) (lf 55531042021381) (lf 974931) (lf 14362312790)) (node (lf 118757994471560) (lf 5839167571) (lf 3350935) (lf 118757994471560)) (node (lf 100617059377319) (lf 15034196172) (lf 14362402902) (lf 100617059377319)) (node (lf 104465886920854) (lf 7047258185) (lf 109963645616186) (lf 104465886920854))) (node (node (lf 927837191354318982) (lf 3837319128084159971396) (lf 7986798679) (lf 927837191354318982)) (node (lf 6375858207) (lf 999917878962077846) (lf 3326247) (lf 6375858207)) (node (lf 127554691580040) (lf 53332690051105) (lf 10201194520) (lf 127554691580040)) (node (lf 12886425772) (lf 16040943787) (lf 117660629778496) (lf 12886425772)))) (node (node (node (lf 1597573) (lf 140200551866543) (lf 69826438291503) (lf 13422461000)) (node (lf 5704425477) (lf 7315497029) (lf 69827243532351) (lf 5704425477)) (node (lf 53330676293657) (lf 123709622509721) (lf 3318163) (lf 53330676293657)) (node (lf 35737416622121) (lf 55531981545509) (lf 12886310976) (lf 35737416622121))) (node (node (lf 188423) (lf 17248559281) (lf 141303419363565) (lf 1695868)) (node (lf 1253401) (lf 53331750395977) (lf 141304291786976) (lf 1253401)) (node (lf 55528088969221) (lf 6241869909) (lf 12214919222) (lf 55528088969221)) (node (lf 3959873587) (lf 130857387475110) (lf 12214362166) (lf 3959873587))) (node (node (lf 7379454313395251101828) (lf 112163609419970) (lf 1007667) (lf 15033401440)) (node (lf 6241394715) (lf 414379549934633028) (lf 3162383) (lf 6241394715)) (node (lf 8486285992611741450374) (lf 53332690001951) (lf 1015815) (lf 8486285992611741450374)) (node (lf 104465886920854) (lf 7047028777) (lf 123157785346106) (lf 104465886920854))) (node (node (lf 5435957257) (lf 7969930299079227113608) (lf 8389615723) (lf 5435957257)) (node (lf 14966595743) (lf 53332287348821) (lf 3277119) (lf 14966595743)) (node (lf 1342130966965370923) (lf 436899747296051232) (lf 131951596797976) (lf 1342130966965370923)) (node (lf 35738356244511) (lf 68726792478821) (lf 12885917760) (lf 35738356244511)))) (node (node (node (lf 1597603) (lf 9371810785588751548590) (lf 140203907735783) (lf 126457259802696)) (node (lf 30238650343447) (lf 13758931085) (lf 572024230804963390) (lf 30238650343447)) (node (lf 106113677861009) (lf 119311374549144) (lf 3211631) (lf 106113677861009)) (node (lf 62126769446929) (lf 486445941139456036) (lf 1409103) (lf 62126769446929))) (node (node (lf 1237127) (lf 680003) (lf 141303419314385) (lf 15033172052)) (node (lf 396334361072533512) (lf 62128917192721) (lf 141303352131776) (lf 396334361072533512)) (node (lf 30239321546787) (lf 6510321741) (lf 1105987) (lf 30239321546787)) (node (lf 3959840787) (lf 57731273498697) (lf 13893025846) (lf 3959840787))) (node (node (lf 647199) (lf 98531217785703672605851654) (lf 549504032302579762) (lf 15436054630)) (node (lf 50579682574356) (lf 414379549934518292) (lf 3293455) (lf 50579682574356)) (node (lf 26940786647049) (lf 105785658223678075989245982) (lf 92369177608216) (lf 26940786647049)) (node (lf 549473243359494186) (lf 132506789159081) (lf 12483264570) (lf 549473243359494186))) (node (node (lf 11879587985) (lf 647245) (lf 8523833435) (lf 11879587985)) (node (lf 8191210140627843104918) (lf 6510288983) (lf 3227975) (lf 8191210140627843104918)) (node (lf 3288719399) (lf 9445746397716005191840) (lf 102265856147496) (lf 3288719399)) (node (lf 69823350956087) (lf 68726792429645) (lf 1597519) (lf 69823350956087)))) (node (node (node (lf 4630585349) (lf 35738289045536) (lf 8855513644349823500462) (lf 688207)) (node (lf 84023517438318590189256710) (lf 647239) (lf 140754603065534) (lf 84023517438318590189256710)) (node (lf 1008911880453030032) (lf 4501428942933745877018) (lf 3187075) (lf 1008911880453030032)) (node (lf 106114751783081) (lf 4353927054535982596166) (lf 15033794656) (lf 106114751783081))) (node (node (lf 22541666164741) (lf 1613893) (lf 9445818464106941382832) (lf 1015892)) (node (lf 87971199107208) (lf 132506252353737) (lf 3227907) (lf 87971199107208)) (node (lf 56628540203047) (lf 8389369941) (lf 1105999) (lf 56628540203047)) (node (lf 531458844581576726) (lf 7047274569) (lf 12214829110) (lf 531458844581576726))) (node (node (lf 1302673) (lf 8486430125394151096454) (lf 974903) (lf 1302673)) (node (lf 6375612447) (lf 4353854988144777773078) (lf 3277079) (lf 6375612447)) (node (lf 468400752277356552) (lf 123710025162911) (lf 105563317338136) (lf 468400752277356552)) (node (lf 4501284809600976371738) (lf 7315742763) (lf 109964048269376) (lf 4501284809600976371738))) (node (node (lf 1812127763) (lf 1695949) (lf 68727732019293) (lf 1812127763)) (node (lf 35736342749209) (lf 6510288981) (lf 3244363) (lf 35736342749209)) (node (lf 7449468971) (lf 6913040483) (lf 11274977320) (lf 7449468971)) (node (lf 69823216705567) (lf 132507057627309) (lf 14362894422) (lf 69823216705567))))) (node (node (node (node (lf 1106053) (lf 105015911309487) (lf 62129856897071) (lf 17046683715)) (node (lf 1677893637) (lf 6241787981) (lf 8389492828) (lf 1677893637)) (node (lf 6510092321) (lf 6510288969) (lf 3244369) (lf 6510092321)) (node (lf 16040452263) (lf 7181459491) (lf 139649252048936) (lf 16040452263))) (node (node (lf 13221601413) (lf 12953575601) (lf 508967238281003056) (lf 16107044943)) (node (lf 118209782161559) (lf 1827023) (lf 141304358904001) (lf 118209782161559)) (node (lf 3422904355) (lf 68725987057755) (lf 1409031) (lf 3422904355)) (node (lf 132503030833297) (lf 130857454854310) (lf 17047060606) (lf 132503030833297))) (node (node (lf 110511187435657) (lf 97926090784102505085681668) (lf 974899) (lf 139652339056726)) (node (lf 3959644179) (lf 6107603027) (lf 3227913) (lf 3959644179)) (node (lf 127005338443943) (lf 1826911) (lf 15033491552) (lf 127005338443943)) (node (lf 12752183462) (lf 7047258153) (lf 13893058618) (lf 12752183462))) (node (node (lf 1187857) (lf 3837319124235667931144) (lf 7986798647) (lf 1187857)) (node (lf 10805829787) (lf 999917878962077846) (lf 3195179) (lf 10805829787)) (node (lf 1044931881915957384) (lf 436900847076180048) (lf 10201235480) (lf 1044931881915957384)) (node (lf 1564735) (lf 1941613) (lf 123158187999296) (lf 1564735)))) (node (node (node (lf 1204359) (lf 140200551866527) (lf 110620845065368920025317422) (lf 117661166649416)) (node (lf 1237015) (lf 7315628109) (lf 69826438225983) (lf 1237015)) (node (lf 53330676293649) (lf 119311441666201) (lf 3178861) (lf 53330676293649)) (node (lf 62126769446959) (lf 59930430971973) (lf 1409091) (lf 62126769446959))) (node (node (lf 319495) (lf 1153027620231053472) (lf 132507192107217) (lf 17046683727)) (node (lf 396334361072549908) (lf 62128917192781) (lf 141304291786944) (lf 396334361072549908)) (node (lf 1315073083908046852) (lf 8389369947) (lf 12483354682) (lf 1315073083908046852)) (node (lf 3691405347) (lf 1908841) (lf 13087719478) (lf 3691405347))) (node (node (lf 1207006482650996740) (lf 112163408068740) (lf 811091) (lf 139653010145376)) (node (lf 6241345557) (lf 414379549934632980) (lf 3211535) (lf 6241345557)) (node (lf 8486322024707362447494) (lf 69825364451415) (lf 1106044) (lf 8486322024707362447494)) (node (lf 104465886920854) (lf 132506789404873) (lf 12483067962) (lf 104465886920854))) (node (node (lf 3288604689) (lf 8560226109437932765320) (lf 8389615707) (lf 3288604689)) (node (lf 12819095703) (lf 48934106603593) (lf 3350935) (lf 12819095703)) (node (lf 1062946280693907596) (lf 123710025212121) (lf 10201563160) (lf 1062946280693907596)) (node (lf 69823350956091) (lf 68727060930661) (lf 139650862661696) (lf 69823350956091)))) (node (node (node (lf 873787397950718084) (lf 9371810785588751548574) (lf 132507192058031) (lf 131954818023496)) (node (lf 47832447000599) (lf 15906611405) (lf 572024230268092478) (lf 47832447000599)) (node (lf 123705863905425) (lf 6376104027) (lf 3285391) (lf 123705863905425)) (node (lf 11216124826914795094032) (lf 468429893160960036) (lf 1695916) (lf 11216124826914795094032))) (node (node (lf 1368199) (lf 811075) (lf 9445818464107210014928) (lf 819284)) (node (lf 88520954929289) (lf 101553901283135817486237712) (lf 3162371) (lf 88520954929289)) (node (lf 56627600613411) (lf 8389402717) (lf 13422362631) (lf 56627600613411)) (node (lf 1499191) (lf 57731273498665) (lf 12214501430) (lf 1499191))) (node (node (lf 647215) (lf 98531217821735768159698950) (lf 1040503) (lf 16107143280)) (node (lf 50579682525196) (lf 1761367) (lf 3326223) (lf 50579682525196)) (node (lf 468400752277372964) (lf 123710025195735) (lf 11543969816) (lf 468400752277372964)) (node (lf 549473243359494170) (lf 131957033582792) (lf 139650460008506) (lf 549473243359494170))) (node (node (lf 14027071633) (lf 745551) (lf 8523833403) (lf 14027071633)) (node (lf 1318945) (lf 53332287348761) (lf 3342663) (lf 1318945)) (node (lf 4228259887) (lf 9445746397716005126304) (lf 105564391079976) (lf 4228259887)) (node (lf 69823350956079) (lf 13429734148749317144652) (lf 688195) (lf 69823350956079)))) (node (node (node (lf 2483200005) (lf 4362584112) (lf 1974385) (lf 1695828)) (node (lf 84023517546408279781031942) (lf 778319) (lf 140754602934462) (lf 84023517546408279781031942)) (node (lf 2617548835) (lf 14967087323) (lf 3219847) (lf 2617548835)) (node (lf 132503030849705) (lf 4353927054535982596134) (lf 1409124) (lf 132503030849705))) (node (node (lf 22541666230281) (lf 46734412161093) (lf 9445818463007429755056) (lf 17046683732)) (node (lf 118757994471574) (lf 123709085524113) (lf 3252619) (lf 118757994471574)) (node (lf 88858040197222780681601030) (lf 8389369933) (lf 688135) (lf 88858040197222780681601030)) (node (lf 531454995955236886) (lf 7047274537) (lf 139650191573046) (lf 531454995955236886))) (node (node (lf 1302663) (lf 8486466157489704943750) (lf 8523800679) (lf 1302663)) (node (lf 4228112411) (lf 4353827965996922093590) (lf 3277083) (lf 4228112411)) (node (lf 128104447402121) (lf 140202833862815) (lf 10201096216) (lf 128104447402121)) (node (lf 1581243) (lf 7449960547) (lf 12885549120) (lf 1581243))) (node (node (lf 10335994003) (lf 1794253) (lf 68727664902236) (lf 10335994003)) (node (lf 53330676293663) (lf 53332287332377) (lf 3260747) (lf 53330676293663)) (node (lf 7449468967) (lf 7181475939) (lf 117659019165736) (lf 7449468967)) (node (lf 96114251522628260181950494) (lf 1957999) (lf 15033983072) (lf 96114251522628260181950494))))) (node (node (node (node (lf 1204357) (lf 105015911309471) (lf 69826572574767) (lf 17047249022)) (node (lf 5704458261) (lf 7315529805) (lf 2089087) (lf 5704458261)) (node (lf 35736342700049) (lf 6510288921) (lf 3211615) (lf 35736342700049)) (node (lf 16040583343) (lf 59930162520133) (lf 12215222326) (lf 16040583343))) (node (node (lf 1105927) (lf 17248559295) (lf 508967238012370992) (lf 16107823216)) (node (lf 118209782145171) (lf 1958095) (lf 141304358772929) (lf 118209782145171)) (node (lf 3615787041520735256611) (lf 6510321755) (lf 1409159) (lf 3615787041520735256611)) (node (lf 106114751733905) (lf 1071984270166769830) (lf 102266795671606) (lf 106114751733905))) (node (node (lf 110512261177481) (lf 97926681079912863791333380) (lf 1007715) (lf 15033204832)) (node (lf 6107389979) (lf 5704933395) (lf 3178765) (lf 6107389979)) (node (lf 127005875314855) (lf 53332690034775) (lf 819207) (lf 127005875314855)) (node (lf 12752183446) (lf 57731139051561) (lf 12482936890) (lf 12752183446))) (node (node (lf 2214731785) (lf 3837319128084159954952) (lf 7986667575) (lf 2214731785)) (node (lf 10805829783) (lf 122060220711062) (lf 3309867) (lf 10805829783)) (node (lf 127555161366664) (lf 436900847076180000) (lf 117657945423896) (lf 127555161366664)) (node (lf 35738356244535) (lf 62129722712165) (lf 12885721152) (lf 35738356244535)))) (node (node (node (lf 1335431) (lf 140200551833775) (lf 110621361578709332567638062) (lf 123158724870216)) (node (lf 30238247673875) (lf 14832738501) (lf 572024230805094494) (lf 30238247673875)) (node (lf 106113677910169) (lf 123709622395033) (lf 3309933) (lf 106113677910169)) (node (lf 35737416572945) (lf 59930162274341) (lf 1597612) (lf 35737416572945))) (node (node (lf 581639) (lf 565315) (lf 132507192107185) (lf 17047347326)) (node (lf 396330512580509704) (lf 62128917192777) (lf 141304291655872) (lf 396330512580509704)) (node (lf 10773348921001831055364) (lf 68725987057749) (lf 12885426183) (lf 10773348921001831055364)) (node (lf 3691405331) (lf 62129454243941) (lf 109963377180726) (lf 3691405331))) (node (node (lf 95117487743109) (lf 1630279) (lf 811059) (lf 1015908)) (node (lf 6241394709) (lf 396363501956268052) (lf 3244303) (lf 6241394709)) (node (lf 1384489) (lf 105784551419033653416149022) (lf 17046683655) (lf 1384489)) (node (lf 1531963) (lf 132506789404841) (lf 126456320278586) (lf 1531963))) (node (node (lf 5436219409) (lf 8560262142083443769480) (lf 8389615675) (lf 5436219409)) (node (lf 14966579351) (lf 5973401685) (lf 3178821) (lf 14966579351)) (node (lf 1433647) (lf 9445746397716005191888) (lf 11544100904) (lf 1433647)) (node (lf 35738356211759) (lf 62129722662989) (lf 13423370312) (lf 35738356211759)))) (node (node (node (lf 1089541) (lf 9371810785588751483038) (lf 140203907735727) (lf 13422788680)) (node (lf 47832446984211) (lf 1695823) (lf 572022031244836926) (lf 47832446984211)) (node (lf 123708011454617) (lf 6241869851) (lf 3309935) (lf 123708011454617)) (node (lf 97318524526761) (lf 486445941139210276) (lf 1409108) (lf 97318524526761))) (node (node (lf 1630343) (lf 1614019) (lf 9445818464107210014896) (lf 15435874388)) (node (lf 119307817394327) (lf 101553901350691461298487312) (lf 3187075) (lf 119307817394327)) (node (lf 30239724216359) (lf 68725718556749) (lf 13422878792) (lf 30239724216359)) (node (lf 279253416822489110) (lf 7584161895) (lf 117659958689846) (lf 279253416822489110))) (node (node (lf 9961593105864873607174) (lf 127008023060679) (lf 974951) (lf 139654083887216)) (node (lf 2214846491) (lf 52232641372183) (lf 3211543) (lf 2214846491)) (node (lf 468396903785332744) (lf 140202833862875) (lf 100065759117336) (lf 468396903785332744)) (node (lf 549473243359428634) (lf 7449976939) (lf 12885450816) (lf 549473243359428634))) (node (node (lf 7674638256168252833928) (lf 876623) (lf 8255266875) (lf 7674638256168252833928)) (node (lf 2214846489) (lf 5973401673) (lf 3162443) (lf 2214846489)) (node (lf 7449485359) (lf 9445746397715736690848) (lf 11274838056) (lf 7449485359)) (node (lf 69823350956063) (lf 13429788193594314408012) (lf 1597524) (lf 69823350956063)))) (node (node (node (lf 4630683653) (lf 4362584096) (lf 62129856946257) (lf 14362001487)) (node (lf 100615582834835) (lf 909391) (lf 1153061708313116862) (lf 100615582834835)) (node (lf 2885984291) (lf 14832853147) (lf 10200743943) (lf 2885984291)) (node (lf 97318390276241) (lf 4353900032388126785574) (lf 15436447846) (lf 97318390276241))) (node (node (lf 40134926082057) (lf 55531042054213) (lf 1007735) (lf 14362116182)) (node (lf 118757524684936) (lf 132505178546321) (lf 3285391) (lf 118757524684936)) (node (lf 88859811084653856798556166) (lf 15034196186) (lf 1106004) (lf 88859811084653856798556166)) (node (lf 531458844581478422) (lf 7584161893) (lf 105565599039546) (lf 531458844581478422))) (node (node (lf 1433735) (lf 1646665) (lf 8523800663) (lf 1433735)) (node (lf 4228112407) (lf 4353854988144777674774) (lf 3178789) (lf 4228112407)) (node (lf 96768366002312) (lf 140202699579551) (lf 13087473688) (lf 96768366002312)) (node (lf 1532077) (lf 7449960491) (lf 13893107776) (lf 1532077))) (node (node (lf 1677893651) (lf 1794255) (lf 8389607532) (lf 1677893651)) (node (lf 4362346521) (lf 5973385289) (lf 3293515) (lf 4362346521)) (node (lf 12819243183) (lf 6778806307) (lf 11275108392) (lf 12819243183)) (node (lf 106115691372719) (lf 62129856929895) (lf 819267) (lf 106115691372719))))))
set_option maxRecDepth 524288 in
private def p2247888 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xa2412340d981b2036c2494715853e0a74247438b825204ac25c82c708a60e2c16745fd83da17f2389c1e10b451c16201845d091d0c8e1628323059907ee0fd8492896b002c25a46bd83da14321e3c131039b02340e641db8bbe076a180c301078d02be0158029015d1a6e0fa81f709811a5e15a84b70a05181e23a81ed0bf5180e11f82668a3716cc009800b0022146a2fec4750bed17ee22f86968bef117438245f38982134c12943c7878e08fc35e45ad801616b2084c03d021202ca0edc0130022002c28c417b88ea12440ed817b07be015c28b840c855b0ab433c45ef832208822ecc1f908c206ac34f808f811e06e22d6c0130022170225ac0130969023e09b8133011d163e23081b8857f06341f4867880ef011415f807682bb05740e2455f86fe114a29fc48508fe0cb419e846b09f512d6008850a825f12d425d84df09f60fcc09740158a8a0052293c54d0b1d1476290855e8a3714ac28e45198a62146a285c53f0bed13fe2a1851889e7154428544ed8a4e13fa151c53709e508e61518238850714ec276425d8546097212cc2a304b1096e151825a84ab0a6c12a42538536094a12ac23104a9094e11882528027004c141400b80160a0a008c011050500562fe80148b1f180c00a455f8abe005228ec5ad0029146e2ec80148a3317ec00a450b8c0e005227fc58f002913ce2f7801489db17cc00a400389da000a271c4ed09c509e6285827880af142c02b44e18a32138226cc51909b1134e28c84f2899f147434d44b98a3a12e2264c51d0991132e28d84ca84f313fc13c405789a6015a265c4cb00ad1306267805680071304001408f8056023a27cc29f09f11b4611a86d08d4b0bbc361449787621a9211cc239092d1a7e0d5869e827b00b409e40998056026209fc02d027d103e14f840e856b0a6415a4247845e091a206c29f08190d4e14e8352869f0a741a74351853a0d42124c22f049109161178244808300a40204255805e0952129c02f04a50ade14c82b6813b00ac04e409b8056026a0a2c3cf0289106e10484a083030a9c0c040eb854a03aa025c0310095053601a814c829700d40a5424b854e106a11bc2370495097611c825c84b308e412c425b8472096a388c203094a08b2387c37b07391c3636784808e170cec37143a384ae0e8a268c4d100ad1c261fe84a08e0f0b1c22944b98972000a382c40309211c0e1a284a08e030cbc23e46ff847e098a0bfc23f072d01ce039817e8dfb113c1c941a586761a2a0ccc1a50332018a289c32f0d1508561a2849284270854030821289f309e420684f90a3a144a37dc68b0b111be617783030acd1bde05481c68deb0294171452d8b8a14b2379c46908f9145609981268833106424d42e584ae0b92268c51509a11bc616b839e8b7b11542de46ef88b2116c2db424d846e0932376c2c305de0b2a375c3ed09091a4e224847c8593113416483948c2708ec3724201838e0714050869283ff08040ff80628b03184c1e583bb0b01184e30985788d07069c34146e9841e084403146e7808601da372c48106871124165433f85860b7213ec34304fa0cfa371c469090114b62968062828b051420a83a482cb07040b246e188d2124a25ac51b096a000a278c51909e11b7e1f686dc898b146426246dd865e121236dc41307451b6623786d7866a1202280c50104f11a1e0e481c703061a1a36ac1df0b491b4e16182ed047e0b3a368c38107061982367c4490599023e049808f09791afe11f86be8d9b09441cf44cd899a015a365c37b07351b260d581e703711b1e0a381c48d8b041411146c385860b32157c2af06d516f622d85bc89f713ec13c450d81fe087a27bc2790a1a13da360c2c305951afe1bd839085fb0bf408580ac8d7b0e5422682ce8d7702940e346b9860200fc05940b5816a057a35bc3d3087913f60a081c4897f09e425f84fc8d6b111c1c94673822219ca359c0a5039119ae232866a8d6300ac01681bc8d5f117c234869689d7044c0d3822c83fb015c0fe84d10a2a13aa356c3ed08fd03ae075807300c51aae07a821e8d5307cc10e419d833a018a0c0c0730302018a25bc4b709ee09e2353c403069210fa352c37b0725125e12e83d104b1046e234847e8233046402d811a87bb0f5c1ee8390892b0b0c16d406b84ca01ac131443f892e10fc24a46a388ea074a350c4450896124a34fc46103f206ea34ec44b09011a6e27c82788417082c10680628d330d6424e46978692124a34ac209038d1a4e0a180628d2306840b3468f8422071a346c14702c51a2e23784808d130dec1d883948d0b050c342417f82fe1a1e07480628d0b07fc0e146838336018a340c2ef05860b3a272c51d09c917de2fb80148cff0aec137467d8a7e187403145c18b8214b400a467b861e045c060467980ae09e4266851d09f119de198810506cd19d619d84808197075424080cb043d19ce08a80628c270ef4309467187ca19be190848489ab170c0ef85908987015c26184d48cdb0cd41b3466b827206e232dc4650cb519a6085821e8ccf0b041ba450d896e14341fb466583ce198e082821e897b000c02b84b90a3a133225dc003097a12ea330c00304f212ec28c84fa89d311bc23f419580ae0654265851b09d1197e19a83648cbb08fc165465b82720e7422781b885eb119c04a82f505b90c9e193834706cd) (ReplayFast.packedGroup 6 0xa8415282a7094610e424f81890b1d106e13f841b0cc618bc15282a703ca12822cac1df0b2912be19784a5847e1b9220dc36104fe08640fc862705420a9c24384af083610e2222c139036d106e0c486c484ff177c0fc862705420a9c20d84a904fd106e0fc862705420a9c13f8621094a18bc397862a84ff09fc21c428188aa1ccc317427f8346165213dc27f05020a9413d82a708de11a42d6841b0c5d07e6313859504fe1afc1f281df09d217120dfc1ab03f106de0df8445036d1d0e22784410371163e0f2821c83f307e42c7474187860b3e11f82ff059d1cfe02b85168d431a8433546bf87f60fe439342bf83260afa2ecc29d0bb1100614f8400855b0a641564347853a0d1a09bc02d026d117e22f848e8d0f1cf434340e78422039a24ac46d09290ece1d986be8e4b0bbc39245ad8b8a16b211cc0370471097601b825c84b700dc12d442787ca12121dcc3b904a2109c16e4259806e0962218c143040a07121d3c147074e10c40b042b1856204341b546cd87660dec36640ed839203b40e2473d806600d40e4473b8286083c0e2448388de120a39cc14703910486090813c8e6f11740fa840b09211cd619883668e670a9c1528498875f0dec1d7839c8e6301240b34047808e059a0a4c1490391008e011824c88f70cec23d472f88d21b5a0f1c20903c51cb623583eb08fd0b3e167844d07211cae1ce87298262057a1c2c37d0709069e0d3819b03fe018c0e5c0a103951c4e17f823f0e1b0cec3724667865a199a383c0a10181101e203847e8d87094416c44bd8d260b2a191c3230b7d10de0d08436826f04dc09984bc8d730fac09486608103020404484b88d630c94333c46d0901180e240847f051a0c9427d45ff831e0434111434786960d1c33c4407888e0e42073c0e7038d0926124826687d30fa420342bf831a0afc33c840788d611fa200c407080219e2080c1010cd9026609883a080f301e404c45d986920d2c0fe455f8bee111c1cd44c988e213222a3c2c305b1143e0fa818d044113262398678884f11341cd42ad85660ab2130c2870cf106a60f880fd043d06760d4819c81bb098421340d5847609aa042c0d301aa037402684c9099900ee01d8085016513d6225849089cb06b40d784b8892b0ca4240447b85e21b0a1c5c08705530cec38640f781ee15642e3830300020aa4224838b08f6021c166438b86761212154c0f70b8e19d400040f7800203dc15440d783d6035c10f40f7871603dc1c580010bc21c64084871708de11fc24086350a7a186c14685f507d60cb433c44798362157a23bc1b30e0d035e06b81d4888705dc27c43f586fa0e421c5c00108de0e2c24043a384c618221c5c33b00010e1627d837f09750c8e0f085888603062c0fa821c856b139426642a9834a1592123c32f0dc508ce1fa82790a1d07ee16282ca8213063c083822281ef07842cb40db85320a741b240c7846608bc165409d8d6214a2047c37f0bb100f631185ff0a8e19e2000c58301ee0c8c31d8001010e15b2000c56d0ba61c642b685d30d7a18ec2b685d3000207ec15a809d0e2e18ec2b68303007a00ec07f80b2807b180431483030a9600f4261810909a2136c26680ff018e1ae405680db011e06c41c2409d8a9618a42e98303083a0ad404e864b0cb200f4154837506b2190c34082430e2e091a154c2a90576185c01f8602848f18a4300854b0986130426684f502120e2c180861705760dd41a283590c860b0c16c84950122094c25d837b0362114a04ec03d02160bf435c80b3007602740c58246856b1534315845508b2116c22b86590c8616ec3298413056a1ae4085864b06b2199c374849e856b196420986430c2e0f341d141fb8ada12c432a4109889211dc23c80af0a0103de1e2864e800315b431d85d3000203dc38c85ea81ef0c0c04380f703f602b4395865880030c8c22186550e26021c32a83030c52152c01e8109056a0002389c223043a042c0f6864b09461962221c4b106471c4c2f541fb88aa07ea084c64b0952128c2f586bd0cb10006084810b05fa062c00086b9064602ca123c10b048d0e2e094872907150c8e01d809c856b0c0c19186550c52152c221845508b202bc32c82b5094a17aa395c08d012616ec101c203038d1ca60d984ba8e4f18ac009800b0022149a25ac61d09691c9622c84948e47042c11145d982520e4a01ec03d0bb105560c8821c8033055400c81588e4300fc0ab471d805600a405845d9820e02ca258c0ff0e350c6e01d80b2856b042c18186b90512132c26885030a120ad41a983688513062c123c1e9044105ee14c829d06d1027608583230e3a132c26684d1098213bc281850909b6023c057817b08ee133a047c45105860b1c04e81e7011d05ee191871d059e02bc26782b5048e0da41be835308a602440d884ba815f0b3414482ce800307b4258871d03f602bc23a871502160004059803b0bb1031e16280c7065605ec18d43858e3a0b342298339070a133a38fc17b069d1c76119822f059d1c6e0c882228e3303ec0f5821e8e2f062c0f4821c83f711d406c81fb015912c60c78107044105ee1628315059900060f6821908ea1c5424383610216181c17e84b10d7202cc110841d0076062c26884db013a00040d982c700f6036c229837b02f507ee23a80e103f5036e26584cd09de12e416382cd059e)) (q (ReplayFast.packedGroup 6 0xa7c14e845e8753108410e431987a60674023814302c1011e1e9819d008e018a12ec30b04b20ea205fc30f00920c6405f80a504b9111602180c280eb111c2228074892f0c2c038445388a6091a244c33904820b2a229c39904ba185c1878049063217dc32a42e785fe190c161825105ba0234173444589120e6a173c1c905ce193a1d0c25d0c820c661e9867e85db0b0c17686c285fb06d41dd8251091a0e8215ac319058e0322123c2b505fa19a41238487043201cc2b642fd848e121c10c807303e6079417e856c863702340e3408981120c6a17ec5bb038e023404382fc881707b4200c5a303be174a1d5c55503be15621bec3eb08f90da61f9847c86cb0a1c1b5436381da06740af42218326088219ec4f1048901ce039864d0cb20cd40398659090211bc36a85d485e7100c2af41238246114a172c3b10d9506be14f829d087d04de0f983bd035e04da0fcc40303f10b6e21f849308e61002158c2c3058e026a0bbc2f9055d028e05182e2827304e4387417382e605dc27a81b8825704ac1584019803201020dbc25705ca02340db81bb0262112c24883fd07550b6624b8689048213da039c07306f909b60c78103044101ce2ef80730cc607cc136402b805600b40db426184821bb41468396835f04e41de86a1088a1d0c378413783e604e433586a1088a196c0d681af01c2102c04d84d709b6098425c4097837206ec04b81368563090c1ca427f8b3a08fc2c8426d8b6a091c2dd426189a2063c00c421583da169c0ef858680e701cc32685a503be196436c85d483f30e74223870483b309fc16d41b58776094403ac1f903b101ce1be85df00ea01cc038868280f3077c2d1407580e601c40ef807505e6166203ac3650692041433685a280e3029405f80bd00e20a9a039c07900e609842f681b50c9a0c4431e80490aa201d405086590ca20cbc10a8167033a1bac32b407580f201cc13085ed036a0c4402480bb00e6193403c82610bda06d4188863d00920cc412e82e9054e01d432c82150c2609b210ac3d30cae1bac32841b58c9a0ba4052830d0c7a096c16c867680e701e40da854500e6029405080b90c96191c18884690d5a19241e9819d02cd01ce0da8079042a012405d8545038e192c323807308d21ab40b383d30c910aae0ef859a842b183c319864b0e26191a0dac2ab036a023405285e3069208542f041b5855601e40da85e306221784024834905d202ec07a8734836b0984174830d038e178412d85db03ca0cc40da82cb047e179a155c2ab011a02941b2867305610aae155833d06920d9219ec2e90cee0ac2173c1310d990aae130830d038e096c15582d9868a0b9a155c1e505b218dc30585f50a7a186c17482ab066a18ea16cc2d9092611a432942d985d210fc14f86e10c02152c30b83310555085639285e283b30b64224844d09260cf41cf41b588920854173407980f216142f6864d05d2153c0da81d90c8a196408286d90cda087c1118175031e17620ecc0790bda0764326407980f2178403c85e5048e17aa03cc37d00f217c42c1407980f20d2416a82e9020a19b42d181df0c0d01e603c836306cb1cbc3214363814a071c31d81e50dc61b841b1821e80f309841b2834905aa0ba40da80ab0c4e188439280790662187203cc6af00f2194a1b2c24703b2190a158c72f0c750aae158836706ca124c21f80fd0556102c2644285860218ba03cc29b04620b0c1a486a70bf610fc2388473081601e414d8221050a0da40c5825109f101e607e810d0992134405784db00f10da6110828506d2063c34b44438062110a30ec0db03ee0d24352872506ce01e408684d90d3509861308147039202e4052861c84c309842f285ed0bbf1cbc2f5426184c20df432642618bbe19742c28645020a18b4302854f05d20c9c32c83350cda088c240848506d60d2c0c7818b08d6098232ec5df0cba1a0e39786068ce70d24392465d83be1cbc2d145df814a071c0f285df0cc619322efc1d906fb18cc15ac70b0c95076605281d58bbe071a0b4c45303aa07641be81e9056a05a2317c62b0446087c0c7869a8c5703e408184c08c4f0d242a345f3853617ca310c02b005e0cfc2a046078c86181c2e9461d8d1a0f4418843a9828e0f3c1d445f1848e15ea2efc1e50cc51716050868e834f051c0d3410f8226043c0314437879e10da2d9c0bd0186028c0218062831b07bc0c6821c8b2b018c16f86f68b1f1cf416f82008887011403143a587ae110a11cc3ab04720e9229cc4a30ca9106e20983cd08690d7e16f849d09360d7c20b8062867b04c418bc1e503850bd617a835281b3036434141a781b2069a0cec0d90339002e06c800a80230364008401381b2004a0ffc0d903fd01ce06c807285bf0364374420b81b2082a100c0d90401066606c8198854f036434342a581b219ca031c0d900c50a5e197865c850b0d9c142836884f7079c10e40d98c56187406c85df034a07742e240d984f616cc06c85f10a720a5c2ca85c508de06ac0f3847f07e2075410e80d709020c5c15f42a187e21212140c3f1067a121213fc4490e09049e1bf812683f3023416f40d98c5609fc313841b0c420a0413d85b30be214e414b81f90c5e11a40f986a90926124408d86e3043e0f5c0bb828d062a036403686788503115414084a30c5d09ee13d8481067618720fcc1f90c4e) (q (ReplayFast.packedGroup 6 0x37e02483d102c5009601282930499026e0de81b901be026a0b2c18d050202040f8812081030fa433382810cf20afc040414588d60df209ec1ed023711a422a86e10922087408d8421054904de23f8481051a06cc11941218cce087410f80f9057d04060858307066a1b8c39181750e3a1b643338485090204041b5817b050e112423580e300de19e426881fd0462142417a407f80fe02ca06bc46f03a6035c10e81710329046622c825107760e7a081c29f0e7e103a07fc335055d03de1f6863481a713ec236860281a3021c23d40a98766185a000c0ff000102160708350809b1aac07b4001843e000402680850cb1029e159836a812b0ff4381409183ce16ea000c00105e2079404a831b0121025604285bb012a0bc40484001810a190c06881e703ca086406983610216000420e84b3014e126a000c1cf03d207ac0f380d302160d8404285bb0c86079410c80ab0152046413e8000815318a42a5814f038e1cec0548065032a088a069c0850c860794325869906b214e425184a101fe029e2dd854d0e36160c0e386c709fa1cec2ca80a70496149c1f183e10446168c0c4804f02d9034604285d3010a01e2044c61f0111032614d85470c3d02be22c8546811317e42a08678810b0c0c1c5407b892a1cb433c833707e61212039c33705410136286804d03da1c2c2e940698e2a11a4314405783f20e52026c1cf0606019c07f80870e16087c111871d016618a40fb81f500d2065418180ff010e087c0fb871d0e1618a40fa8223016601a426884dd00ae0244044804c80af0ce405782b501a5013626584c709a21374042804d0656034403d80c8805f025c0fc83950d720e42015c02f0aca085403980570c6a18ec2cb81210c7215ec091802b0b6a125c081412387a60ac2081c1210c7211a42fa861b08fe1b8c1f283f307d60cb40818500824311541d4410389c6115424883fd0c6215ec2da860b04b2048431b810303be171a090c1bb086d040e39b812102b206c409e4057805e18d42fa853d0c36085431d826d08d211fc396821f0602199c1f980f90cf100be017870b0c9d00be0918215005e015c033802b835e00ac22a821d043e040c07c81730329048e017870b0b75015e039805705a1025e19481fa80af1154385854b035e18042dd81370ca609b4091806706c20c0410f814501ea03e430b8057099a0c3c15d8517012e0d14249843f08e2103204bc54b0c0206bc0db83710c860c84352808b09ca025a0a2c455043a06bc38586010a9616ec09b818b047e0bfc13683c500ce087c14280f909a601d412a826304ca08140a9828702fd01d611f86d3019e1bb2017c2d100e6059422a8123090e086403a802f0e16194c2c187390d8e02840a2821682cb11540918075005e1c2c2a685830ca60f3c11a81650d8d01ce22a8487043201cc123856480eb00bc03a42b180921a4210ac1f3042a07b415885c703be165a158c1ed03ca00bc03a82b10b9e1b1c2b942b18e1601e2152c11b0dc60a3418a83a4840b132c28182b683670f5c1c0839a833b063c0404165840e08140ce82a500c6010c0b280c08243074c0ac8737024101d638586290a96180422a80670c9e0f1403c85d303da11d438b826d043e0a1407c80570a2e0ac422781b1036604ac25d402f88aa048c123806705a20b5c03a802e817f0eec1d8861080eb0e6422a84690b06125c16d8643017e185c1dd825100e900be16c86750b06174c0f6802e85b70ba417782ff092e15f4306804907410b6633a8078805f1154123849705ce114a016c02f005a0e7a16bc2d708ea11a420042d788aa0ef403387150cea18042a5864f050a0dec09580790ba607b423b84910976102423c8129058a0b62168c70b0ad90ac6248840d07be1a8a12ec643014a15b2033c455083a019a0bfc3c302fd04e62328138812f119c04b41b788c206da11cc73d06c508d6187825c8443117417941f9846a0e120ecc2f9095d06fe23183b883770f3c1d340f7829e03da09cc3b50271064e23182ec82b3118c366413f889a0b42014c029005a148c0c880ad87920562054c0330152018a049c1930103040c11140678e16048c32a8067015a16ec2a586010c520c0c0408221048e0d8407f80870122143c04a809309a2142438f849305b60ce436740ad80ce1c2c091830309b6194c0a381c9011a024607f80870159020618186290a96091c1b081e503da07cc0fa81f70ba616ec363865308060edc04081d9091e0d34161830301fe021c34080ad016602bc04882d700361b441cd40818d8e194c201854d0c5218042a586430dee10c40e28063026201941ce81f909a213341c1850901021c7a091c0670e16195411c85bb081618a42a5824706c2087410f818d032603e431584d109b21384284812308060edc2fb843f05e6112c23981bb05ae0d3a091c14f00f2174c23a869f037e06ac1588123027d08e62b6840b048e125c11c849108ea100211cc3fd0806194c0a3823883b3100c0f2844709160e741e381d88443041c110448d811a0cfa1d4c46909220ea423f40dd83be167a033c70b0b061954258870b0b0619540c884db0ada08741e481910a9607940f981f503ee16ec0e381c50446023405281310c8605641778725067e019c24680dd0be502c61e380b086d30cdc1b444db8e1619542fe840089930f9421a445f8c3e) (ReplayFast.packedGroup 6 0x9a405586bd0a1a18f40f2873b03a6071c031831301ce03bc14b42698aca09b42c7802b0c7907a61dd81a10aca115c21c863500560ff41bd863d0b1e010c395412183be171c11b853d0bea02061f881eb010207a4090425983be171c2da81e10196178211bc63b03be13a42e34233833210e206bc26d03fd01b613d821f00da035a114c3d305790886126849c81a71164322828300e216f2011c02301a50086011802082cb008c0b24137804604da10bc0230d2d035e01180d68103008c040412180460482017c023005d0856011866080f7008c03d42058046081202bc02300ad0656011819483f3008c0fc4169804605a2105c0230c55068e01186788303008c119414d804609e20a5c023096d04be01184be81d7008c26740db8046140206ac0230985032601184d0815f008c26640898046132a034c02309f5017601184c080ab008c097405384ca09aa028c5550002162a01ec1dd03c20cbc37d402384ee09d4139805500a6014401e820b0c460afc034861b04ee09d4139805500a6014402e82e905de0bec17f80890c12035401a825b042a09bc011828f05220a4c1438435087a09640c0405d8c46186c14d829900ba0884304405d80ba186c06d862880bb017405780eb01921822075c6230566186a057c0af0c4601a430d844108aa052c3168609004e0f0c11f84c9072102be311861b05360a641d680350dfe182202ec29b053208ec10b805d075a00d41d1405d80d2186c0758237004601740a6843b015e09f42b180010bba068c2c940af8c360a7414d826f01aa02ba0a6c629004e0f84114405d80d218a421a814d00ba08a6316822908d2117c14280d505020b82075c62300d2186c314828f052210d421e802700be18b4234845f056a1824140828701d60a4a06dc0db04b5052e01a827704ea09cc02a805300a2115422c862d011203540a54215806a186c13b827504e60154029805105de0bec10a80888193085c12d80350c360a7406480d5050209a210ac0d50502096c134406984ee09d4139805500a6014401e861b053e0bec0348247057d01a603485dd042a18b2034c61b053e0bec17f8609057208c4034429f8576085c160862504ee014402a827304ea014c14f803c85770b4430486290c36036c15cc45704ee014402a805304e609d422c808901aa116c2d884550c5a186c14082bb04621bd415c42d18c3609dc13a827300aa014c02882b500790b061238068857f0a7c3124217842e18a214fc629053e0a6415f42bb84ee09d4139805500a6014422a8459057618b2105c3b106f6115c10542bf87da0efc211406980d218b215ec25b08790aee1268088857317740008562856b0bfc159c29b05320882158c45d05f900861f68020836b11740da409988ba0262157c36109550aae1b08310854b0d8425941ff86ee07fa150c37503fd0a5e1b981fe85270dbc0ff428786f207fa08ac11503fd044608881fe850b0d540ff4117822e07fa141c30b03fd0a0618481fe84fb0c3c0ff426d858207fa132c2bd03fd096e15d81fe84b30d6c0ff425786ba07fa12ac35703fd09361ac81fe84970ae40ff4247894607fa11ec36d03fd08d625481fe8463129c0ff4229802600440058282815f02bc30f422187861bfa06dc32f01b5085e14e82990cbd08560b6861a84170a6c14f839a833f0dac1b3806f068d065e0cf819700c502d60878143016a1a120ffc2ab03fd08061e9873083ff172c32581a50c6500861df847f088e0e441c98485050214fc010833b0679044e089844483fb009c24c41eb83d603e410f41fb834e010c0de41f7837a08b206fc2290396036204cc403076e094404c80de81bb016406e40b78142018a002c005016d07ce0028318808f0014023417f800a05fa0e9c0050b29043e002810e839f00142d941bf800a0d7a06cc00501b106f600281fe8377001416f41b7800a082a0d9c005040106660028198830300140c040eb800a03aa031c00500c503de07b8638835f000428540df84a20eec20181bf011a0c5c110400d865e0fb4349800c81bb037c06e41a78d8e03720a4c14901b905fe0d380dc82f710dc06e4175883203720a6c41b01b9052e36d80dc828f0e642c040d584ae037202fc41501b9017620880dc80b3051c06e4037879e037201ac3cd01b900ce1cc814c80630e640a540278826037200ac39907a9003e1cc825a801b0be414b400580b2017c02e867d002a00dc01980270a860014000852106160b8c1ac81750aa100160078005001a00c2013c00f000a003401380318a6207742e081a50a99009e0bd8015006a15340188537092a14cc29d802702ca19d419d846b0dda121411f823d046500c60008521006a00dc01885330a76009c18781650676152437282bb01a900560d7800f000a003400a8519020a00d402f805d00b2003c002800d02fd06be0078005001a00540078005001a07742e086d90a9905fe10f84ed03ce077c296417b8a9a0ba401a845b006e00c400780050066003428582ef05f60bfc18185430a8a14dc29082e3068a0d642a886e103e619ec2984035806a14ac01981c882eb003c002800d02da142a0b9c3ed066a121207fc305020a03fa05bc10f016e1a120b8c46d064a11f20b1c32107ca1bca06ec0dd0ca6058c31b416d800200aa080c1010cc5058e0d285ce819711bc0f381ab0195)))) (q (q (ReplayFast.packedGroup 6 0x142ba40b3816601c409c85e7019602642e640b58332005a059c1390c9d02b63928031039901b60d581e700d9027e128809e814f0fec00b40a584820d0c1b440a188d21cdc0fa811a813f115c172407d84b601f204dc233002d02660ef8016812b00042b440858ace0004318407d822207fa039c2eb059501c60f08016805b0dec016816d00d501a607e810d015d016e162832b0595012e26b809a802f165c00b858b0096168a029c3ed077e101a028c06f042d005e03e8525002e161c2d1858d02ca168403485890432165c02d805300a201cc0b6859105d21694123824d00e101f62d185990b2e0bbc029407385f6014a038c221025606da00fc10d014d006600c80ac8037091400f801b016501a62d180170196161a02dc2ff00a50166235846d00d1014e19d80530b1601642b780170b0e116c154858d0a4a05940458083067619d40d28667090a1b94235828b03020f140704059802e161c2c685250096162c0288165067619d42d08667090a1b94235828b047609fc024805904fa03da02cc12f0a1205b433186770d8a06a408281ef033e0d4a029c1dd0df5012e0ee81a50b1101161e58720807309f402280c2802f005c2d181dd0b1206942cb403182621c3c02c40178b2e005c01c400984fa002200bc58b02da16940f180510d76166416184590b1605b42d281c7011a0714098803104be16342d18017065e167437282410e4a0b7424a872d090a0d14034838d070e128426983fd073a094a00bc58b0b46014435d859902da16940e3808d038a1714018833b04fa1164372823b0e4a005c1a28185094100c617d80308073164417f85a304fe1c32018c0510b160ba417782ff0b3200142c886bb0d66001c004402f820a05da00bc0630886045402980c1049e1232004c1c10306018c2218070800f02ac01585c50c7a02840e385c5040e175400385130cb1001e05081c90b8a034c10385d501d21614302854f000e02840988009029213cc00b80bd01760ba413e80390c320f2c3288659047e11bc23f8369005e055c1c48476801303a4050805b00c200c40048073009602ea039c27d0179001e050805b000e01cc05d80bd0096075413e407381ca01f2033c3b10e1d013e0e8844b03ad0016027806703ca198c002404f80ce013c05282830d66050c02c8085054e018c03980f1001e1bd2042c04300e3045406040678d76013a002c04f000a01c42f08283061a176c2f381d90bd5013e2cc81df0c8618c40d285c8807b00f4027861900ce00540b385910b8a065a033c0430b1d013e00285db007a1854033860a807b00f4308837b000a176c05f8457015608e4305802b0c2e04c406d858f009e023405281c10c1a1c9404a839c809f02ec34a81150db2170a01ec0050bb602ac021858f00561862002c04f000a00f405d4073809209f40604005810a050c0028072810b001409980d9044a072a039c0a1038213ac031404f822e02d2002c005009e050c0878113016e02f2027c0df02be00f602181bd0365001609b822b044e1aec002804904fa08040af8131055e080c046804f007a190431f86df0c8500f622b804f0e4a0d1401e864f0caa1c241d7404f8c7218d40b9863a800b089c35d822b05d2001415582310206013c30c870b0c2d013e35d813708ae026438584950c8a195c302819304a201cc1f480eb067e141c0424005844e1aec1158137000a0ba4055813f013e028405c815f02ce04c40a18141027a0054031871108661b9c0a6804f023205442c88159019219420a8c72f0c8904fe11386bb045604dc1558103027d053627f82a3019213ca08cc08d08ae097430b82510232113416e413f8d760ba410181c3026218f431d860b0c7218c423482b10bed026632a86590c2e0264321413d820609f400a413780b205fc0fd815e8267057c05a804303ed044608a811100c504ae08a826503fd049612d8434822f066c0874103846a045c11640e1828a03841f9814d00d208542738103024a04cc0b58179037104860458243027e04aa081c4bb03f204a40d6851481c30514047847d088e0e440958241042901ae128837b047e064c19f815907360ecc035826301c205f41ee841f020503de1e9825b04e1036e31e85a503be03dc2ea400385fe0f0c11f8391059e0e5c1fa844d06fe007404182cb00060cac19c80da81ef069432c40818b8e14f431c85f5010213a2073c25503f9032617b8349036902262cb863b03c2178411b80f7011209640ef85c708de08dc1f280c9004e126436b825504ae08cc136824b096a06ec0ba40c98bea04f431e403780b200dc0d081608113077c2e381210c72022406486d904b5032604481210c72077c2e3846f046e0f9429e85f5019215ec0f58717033a199c24080d5051a036c39686348193068435b4089824218e422b8259046e0f940ef85c70c160eec36c80e7011215ec0d081e9087a10e431a850d07fa0dec0f2839d02ba04c411c408988de120414683210cce07ac29e85f50e2e06740648089040a068c28484ef0e5a0f5c1ec8137073a0944318834f091e18f412682a1052603d41748283044615940a8803b0491039e11b81df0b8e11bc22b860b0776120414683210cce07ac36c81210c72096429e85f504da039c2bd8717033a03240d185090e5a0f5c09b82510c620d3c24781bf0c79039e13681df0b8e) (ReplayFast.packedGroup 6 0x43401e803880971bbc02586430b76020402ac0bb00aa002e064827d04b6002c11440818c02152c030c06100fb185c024809900eb174c13d815f0d9101860c6809305de0b0c244823f000601d402d83e7021e087a02ac61707860bbc04f802d01ca039c06f404b829e0cec06080bf0176038429a85af00da1352021c13d0ded01060978011017a056200ec01d0bd500ce0a180a2803b028400e8133008202ea00ec0a10676001c01580430bd200742ed825b021a038401980d3014e156c0ed808701021a9414982810bc5007619d814f047e0bfc00e81190ab500761e1833b05fe08fc36085d70a5e02ac05b845b003a0b2c169805b01e20fac1f9845101160b2402a80eb023a012a021c0a10083175c0158125004100e601380e4803b08fc04b801d066e12f2003c007022d00d607c81f1043d001e059802b01420004003856d004a15ac0998035016602840008007005600942b5856d06760304009825b026604bc14081ff01ea01dc10f4035878a0cec06080010a3e157404286f908b21a943768481090a020c0458241071e11b4237846b00b208542ac84c50186067402080d102ae059c09a8026804b0004004c0bf0ad9001e05080b3004a04cc0158007017602fc0c880350012044c2dd4035805602fc300854b0c2e08fc17f805b00060f9c1f7871b02aa024c07c81e503461aec0f785ba800f02ec05f854b0322190c10e871b012601d430b805f032208740f28001000e07140b781310416131400c4007800e00e2012c0a10166009401a80bb00c20044141812f07fa04dc01380430dea01f400740618056190c046861704fa096c03080b50016026a05ac1370071002e00580df01020a4a046c3c505de0b0c24486010a9608fc369809f0d82016c041808b019e015c09484bb0a0a023410d818f02a60adc133408d83ca054201ac035025e055403bc1e502b100d601a81910c8608740f2805f000e071c0e28039011a06143928345029900d601586170e3601d432140258056028419d83c5017e02ec065827d04b6018401a845706f612141f280b501360ff409b81110736110c031824f04d6009403b4035804e109c01a40cb86760304240846f09a902fe19d86ea816702fc2f5406180c202ca05fc0a1034a025200ec23f07861d041cb839107ea00741bf814b09be04b205ec1870282018a05cc033052502ce0a4807c805700ac03885e681530ff40598026814704fc0e2402b8c9e00ac04c833b0d161732048c45908b600142dd408985060524051405f8132017a033c6650b75017e04885d2806f1994200401b80360e5c1ca83d907ed00ce0b1800b801604cc019831d01b500ce33880de802304bc06d400b80e200cc008800b08560f9404480fb026e009c337864f01be0c7403e80a880670f9419084850bd5002e1f0842b052a0f94190800b063a00cc2f586f302b204ac24185be8067121407e4011885e10ac21483e506421074019805f029e05840988071011200dc008845b00ce03f4000851f00da0eaa033c3fd0bd61bcc033802680bf00cc21583fd07ca0c840388089006e004402f85750bd602cc379802680bf0ff400080fb0aa604e40134033885e10a41fe83e5064200cc0c2805f026e05843798042806710bc214811100660584038842d07c210ac14a83e5064202e40ff831d0a361c9c0ed80cb013216b205cc3fd05d20a0c13e80890dde02e401381470c4202f405985af076616e205ec57f0afa01ac2bc40438b0602cc2dd403380e20f9419080430066009c05cc0fb0de617aa021c131022201c421480d901c2010c031811b01321bbc05c823d01de02f205cc42d08560ff414a81ff017203cc0f2815b004e02fc1ce837b0e8616e2005c00b03b503ce079831f068104962f3823f00a500d601a812482cf04ac0a8415f83121ca2039c2c300e5057609e8158813f0ff404f802682b7121c10940db8932036a0acc49d01b5054624d80da829b127c06d414984ae036a0a0c20d01b504fe10780da827b084406d4137882e036a013c02701b504ae10480da8073044401c401987920062016c463005901ae231806a814b0cdc052400985aa002203ec27d00f900be198802e820f09f409540fb82da00aa050c02b0bc1020612a80da809b0ffc20282ac805700ac04c85c70db218ea015c0990056036c0448247010218ea015c63b0132171c0f6847509020c8401580ab009a00ac10c8089090e12b420e85c703da17d429e821f0142041c07d8195043904ce12380da825f093406d412381fa17aa068c5b50b6e03442ab411b82220a0c0e74119810e0b4a08bc57b0132160c0d2857281cf039c06d410384fa0124081411384f61002011c3c500020bec011410f83e2068a086c0c90451040e38380398072018a004c005000e1aec00486b281fb15b4000863a80271584000860a8017004c00540f787620efc00b80ba81e30b1c04182cc812b026419140378b5216d40008556802300dc31a400b8022002c0d7851c806f02542f34017806e005a074c197002d03960bd801681c3048c00b40df8d7e005a06cc691002d034e1fc80168193068400b40c382420aa4041849501c1008e1978145014a076424286e50bfe12540118217071e090c07584c506d601a4020818b02b5030617f84a48177026431c85d1034a195200ac15f02c2012400a40b78b52)) (q (ReplayFast.packedGroup 5 0xfc0588044801b0f1438b81eb015e1ad437e808f0726003425c400f802217aa005c00900160404001400d8882113406281688017003c00140098142000c00485830132144c2b940098016004c05080030056002409186010a960f1417d8331020a048407880990ba6198c0f5828903ca088c2ff80af0d76071425c8643026204a404781b1024e09841ed819e801300240064013800617ac007c6d90129002e00580b30056028400182a5083a003c2bb8583065e0bec0528145020a0dac358822301820142007c02b0142000c0078003002300dc2dd400f883a003c29485ab0045003e19782fb078a116c28980c701861a7404e400b8056000c05980a10016003c2bb85230b0615c419782fb014a0414331814506d61ac411181a903de01bc0d1400f8176003c05082fb0b7602a433b834501b5003e050800d865e0bec05280c7028a04141b580c10d6217fc10b400b8056000c08b80b30142002402f8154801306441e0832f001a0fb417d80a50052031c0a2870102e2007c212805901d6131400c817d034601a41b380e30bdd000e0388002800f014c1178020800700740508001000e00ac00480030ada002c00780bb008600cc02387130025003e001801d01420094015400b814200042b6851f0aba04bc0a7855708b600e405d806d02661564020801102b201941fe802703ca0ec41bd839d0276087c07c807a800700ac003801d00120b540508005002e02442dd800b026602ec03e854b05aa00142dd8601047e0bfc001805b07ce0fbc0758093031a00d4057400b850604bc01680bb0016004401e8137004e018c0078088805b0b5400285bb012204bc03b802d0c2e0124083804100e900b62a582d5000a16ec300823f05fe000c02d83e707de03ac049818d043e03e405740178012028400b8133017e02ea00bc2d5000a0a0c09780a1029e005c05d80c9005a00f4020833b018216bc29a806d0b8500f608a80d6805b096c05c8228802f02fc05040098142000400b8133017600b400440398002147c2ae856d02ca155a016c039000a0b0c1778459077e188405f8601005900e637780bf0a96180432180610b75005e0508001007215b428f8085007a1164177804b0176032407b801700d6004c0f983d304b603b421d83fd0061012e22c8001077e0fb427485590256059c0ac83fd068a02b201ec0a10002147c2ae856d0aae0cec0b280c1090a02ec00983e5021900e6050804b000a00e402a86010a96001417782c3077e00b62448033007a185c11f8003005a1b4c02d82cb07ce01e40d380830116033410a85d303ca015c08f804e807b044408140398676030437580bb084e) (q (ReplayFast.packedGroup 3 0x603880130006000405040038012001c2b68013000600ac0508331001602ec0708617047e01cc200800500cd002e0508003000e15b400480130662041417d8091005618042a5841d077e0a94017867706d6185c1a284010cca16ec00280dd064e0d2c026815d006203a400a40078026000c01580070142002c1f583f303b20bec19780c7020a1b141b586b100a1001e0098003005603fc003400b8dba0282004c117001600242f58003021618042a5802b060e00ec00784010e36088c10f81090e321c5c0f2805d01aa02bc2788511001a04a40a9807f097100361e28307021600ec000800d0022006c19983648023) (ReplayFast.packedGroup 0 0x1c400080fb0165)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2247888 : (runProg 5 (evenMask 217) (s2247888,get4 s2247888 0) p2247888).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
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
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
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
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h22 h26 h28 h58 h60 h64 h90 h94 h122 h188
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u92 := (R u122 (R u94 (R u90 Z1327 90) 94) 122)
  have u82 := (R u122 (R u94 (R u90 Z1332 90) 94) 122)
  have u74 := (R u122 (R u94 (R u90 Z1333 90) 94) 122)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u122 (R u121 (R u90 Z2976 90) 121) 122)
  have u126 := (R u122 (R u121 (R u90 Z2979 90) 121) 122)
  have u114 := (R u122 (R u121 (R u90 Z2981 90) 121) 122)
  have u106 := (R u122 (R u121 (R u90 Z2982 90) 121) 122)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2247888 := ⟨⟨⟨⟨⟨(R u1 Z15 1),Z1585,Z2808,(R Z4099 u126 126)⟩,⟨Z444,(R u101 Z1896 101),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),Z444⟩,⟨(R u14 Z771 14),Z2238,Z3670,(R u14 Z771 14)⟩,⟨(R u71 Z1165 71),(R u57 Z2499 57),Z3994,(R u71 Z1165 71)⟩⟩,⟨⟨(R u1 Z45 1),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2863,Z4119⟩,⟨Z525,(R u101 (R u71 Z1988 71) 101),(R (R Z3263 u123 123) u125 125),Z525⟩,⟨(R u1 Z823 1),Z2329,Z3896,(R u1 Z823 1)⟩,⟨Z1221,(R Z2619 u179 179),(R Z4013 u22 22),Z1221⟩⟩,⟨⟨Z163,Z1729,(R u57 Z2920 57),Z4143⟩,⟨(R Z597 u92 92),Z2057,Z3327,(R Z597 u92 92)⟩,⟨Z945,(R (R (R Z2380 u78 78) u106 106) u126 126),Z3923,Z945⟩,⟨Z1384,Z2660,Z4052,Z1384⟩⟩,⟨⟨(R u71 Z330 71),Z1825,(R u57 Z3012 57),(R u71 Z330 71)⟩,⟨(R u7 Z723 7),(R (R Z2217 u105 105) u123 123),Z3501,(R u7 Z723 7)⟩,⟨(R (R Z1018 u82 82) u92 92),Z2435,Z3948,(R (R Z1018 u82 82) u92 92)⟩,⟨(R u94 (R u90 Z1537 90) 94),(R u101 Z2729 101),(R Z4070 u106 106),(R u94 (R u90 Z1537 90) 94)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1592,Z2817,Z4103⟩,⟨Z455,(R u37 Z1910 37),Z3225,Z455⟩,⟨Z776,Z2254,Z3754,Z776⟩,⟨Z1182,Z2548,(R Z4001 u22 22),Z1182⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1641,Z2886,(R Z4128 u126 126)⟩,⟨Z538,Z2011,Z3310,Z538⟩,⟨Z868,Z2335,Z3905,Z868⟩,⟨Z1227,(R (R Z2644 u113 113) u123 123),Z4035,Z1227⟩⟩,⟨⟨Z187,Z1737,(R u57 Z2924 57),Z4149⟩,⟨(R Z625 u5 5),Z2126,Z3373,(R Z625 u5 5)⟩,⟨Z958,Z2388,Z3932,Z958⟩,⟨(R (R (R Z1391 u89 89) u92 92) u123 123),(R u60 Z2665 60),Z4057,(R (R (R Z1391 u89 89) u92 92) u123 123)⟩⟩,⟨⟨(R u7 Z340 7),Z1865,(R u57 Z3106 57),(R u7 Z340 7)⟩,⟨(R u71 Z739 71),Z2223,Z3545,(R u71 Z739 71)⟩,⟨(R (R Z1046 u5 5) u22 22),(R (R Z2460 u64 64) u176 176),(R Z3954 u114 114),(R (R Z1046 u5 5) u22 22)⟩,⟨Z1555,Z2755,Z4075,Z1555⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1598,Z2833,(R Z4108 u114 114)⟩,⟨Z497,(R u101 Z1937 101),(R (R Z3233 u64 64) u191 191),Z497⟩,⟨Z791,(R (R Z2270 u106 106) u124 124),Z3817,Z791⟩,⟨Z1200,(R (R Z2562 u58 58) u178 178),(R Z4005 u22 22),Z1200⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u37 (R u1 Z1672 1) 37),Z2894,(R Z4132 u106 106)⟩,⟨(R (R Z571 u28 28) u140 140),Z2029,(R Z3315 u124 124),(R (R Z571 u28 28) u140 140)⟩,⟨Z917,(R u14 Z2342 14),Z3910,Z917⟩,⟨(R u57 Z1253 57),(R u60 Z2649 60),Z4039,(R u57 Z1253 57)⟩⟩,⟨⟨(R u7 Z306 7),Z1773,(R u57 Z2928 57),(R Z4157 u114 114)⟩,⟨(R (R (R u14 Z673 14) u30 30) u142 142),(R (R Z2142 u58 58) u170 170),Z3386,(R (R (R u14 Z673 14) u30 30) u142 142)⟩,⟨Z976,Z2406,Z3938,Z976⟩,⟨(R (R Z1468 u30 30) u157 157),Z2683,Z4061,(R (R Z1468 u30 30) u157 157)⟩⟩,⟨⟨(R u71 Z365 71),Z1870,(R u57 Z3116 57),(R u71 Z365 71)⟩,⟨(R u71 Z751 71),Z2227,Z3635,(R u71 Z751 71)⟩,⟨(R u7 Z1132 7),Z2483,Z3982,(R u7 Z1132 7)⟩,⟨Z1559,Z2767,Z4082,Z1559⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1606,Z2843,Z4113⟩,⟨Z514,(R u37 (R u7 Z1962 7) 37),(R (R Z3258 u123 123) u125 125),Z514⟩,⟨(R Z807 u78 78),(R u37 Z2294 37),Z3854,(R Z807 u78 78)⟩,⟨Z1212,Z2594,(R Z4009 u22 22),Z1212⟩⟩,⟨⟨Z141,(R u101 (R u65 Z1698 65) 101),Z2909,(R Z4136 u106 106)⟩,⟨Z581,Z2051,Z3319,Z581⟩,⟨Z926,(R u14 Z2347 14),Z3918,Z926⟩,⟨(R (R Z1363 u28 28) u155 155),Z2653,(R Z4044 u114 114),(R (R Z1363 u28 28) u155 155)⟩⟩,⟨⟨(R u71 Z319 71),Z1813,(R u60 (R u57 Z3002 57) 60),(R Z4167 u126 126)⟩,⟨(R u7 Z713 7),(R Z2191 u171 171),Z3425,(R u7 Z713 7)⟩,⟨(R (R Z995 u28 28) u148 148),Z2414,Z3944,(R (R Z995 u28 28) u148 148)⟩,⟨(R (R Z1472 u30 30) u157 157),(R u37 Z2706 37),Z4066,(R (R Z1472 u30 30) u157 157)⟩⟩,⟨⟨(R u1 Z389 1),(R u37 (R Z1888 u5 5) 37),(R u57 Z3124 57),(R u1 Z389 1)⟩,⟨(R u14 Z761 14),Z2234,Z3663,(R u14 Z761 14)⟩,⟨(R u7 Z1143 7),Z2487,Z3987,(R u7 Z1143 7)⟩,⟨Z1566,Z2783,Z4087,Z1566⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1586,Z2811,(R Z4100 u126 126)⟩,⟨(R u14 Z447 14),(R u101 (R Z1904 u69 69) 101),(R (R (R Z3183 u30 30) u58 58) u190 190),(R u14 Z447 14)⟩,⟨(R u14 Z772 14),(R u60 Z2239 60),Z3689,(R u14 Z772 14)⟩,⟨(R u71 Z1172 71),(R u57 Z2503 57),(R Z3997 u126 126),(R u71 Z1172 71)⟩⟩,⟨⟨(R u65 Z65 65),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R Z2880 u64 64) u184 184),(R Z4120 u114 114)⟩,⟨Z526,(R u101 (R u71 Z1997 71) 101),Z3298,Z526⟩,⟨(R u1 Z827 1),Z2330,Z3899,(R u1 Z827 1)⟩,⟨Z1223,(R (R Z2641 u113 113) u123 123),(R (R Z4015 u22 22) u126 126),Z1223⟩⟩,⟨⟨Z184,Z1732,(R u57 Z2921 57),(R Z4145 u126 126)⟩,⟨(R (R Z598 u74 74) u92 92),(R u57 Z2067 57),Z3328,(R (R Z598 u74 74) u92 92)⟩,⟨Z948,(R (R (R Z2381 u78 78) u106 106) u126 126),Z3924,Z948⟩,⟨(R (R Z1388 u89 89) u92 92),(R u60 Z2661 60),Z4053,(R (R Z1388 u89 89) u92 92)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z1839 u164 164),(R u57 Z3013 57),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u7 Z725 7),(R Z2218 u105 105),Z3506,(R u7 Z725 7)⟩,⟨(R (R Z1020 u82 82) u92 92),Z2439,Z3949,(R (R Z1020 u82 82) u92 92)⟩,⟨(R (R u94 (R Z1550 u78 78) 94) u126 126),(R u101 Z2742 101),Z4071,(R (R u94 (R Z1550 u78 78) 94) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1594,Z2824,(R Z4105 u106 106)⟩,⟨(R u14 Z458 14),(R u37 Z1911 37),Z3227,(R u14 Z458 14)⟩,⟨Z777,Z2256,Z3756,Z777⟩,⟨Z1187,Z2551,(R Z4002 u22 22),Z1187⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u94 Z1647 94),Z2887,(R Z4129 u126 126)⟩,⟨Z546,Z2022,(R (R Z3311 u124 124) u126 126),Z546⟩,⟨Z880,(R u14 Z2336 14),Z3906,Z880⟩,⟨(R u57 Z1248 57),(R (R Z2646 u113 113) u123 123),Z4036,(R u57 Z1248 57)⟩⟩,⟨⟨Z190,(R (R Z1759 u106 106) u114 114),(R u57 Z2925 57),(R Z4151 u126 126)⟩,⟨(R u14 Z656 14),(R (R Z2138 u58 58) u170 170),Z3382,(R u14 Z656 14)⟩,⟨Z966,Z2389,(R Z3935 u126 126),Z966⟩,⟨(R (R Z1392 u92 92) u123 123),(R u60 Z2667 60),Z4058,(R (R Z1392 u92 92) u123 123)⟩⟩,⟨⟨(R u7 Z341 7),Z1866,(R u57 Z3110 57),(R u7 Z341 7)⟩,⟨(R u71 Z740 71),Z2224,Z3610,(R u71 Z740 71)⟩,⟨(R (R Z1047 u5 5) u22 22),(R (R Z2461 u64 64) u176 176),Z3956,(R (R Z1047 u5 5) u22 22)⟩,⟨Z1556,Z2758,(R Z4077 u126 126),Z1556⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1601,Z2837,Z4109⟩,⟨Z499,(R u101 Z1938 101),(R (R Z3234 u64 64) u191 191),Z499⟩,⟨Z801,(R (R Z2273 u106 106) u124 124),Z3820,Z801⟩,⟨Z1202,(R (R Z2563 u58 58) u178 178),(R Z4006 u22 22),Z1202⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u37 (R u1 Z1677 1) 37),Z2902,(R Z4133 u106 106)⟩,⟨(R (R Z572 u28 28) u140 140),Z2031,(R (R Z3316 u124 124) u126 126),(R (R Z572 u28 28) u140 140)⟩,⟨Z919,(R u14 Z2344 14),Z3913,Z919⟩,⟨(R u57 Z1254 57),Z2650,Z4040,(R u57 Z1254 57)⟩⟩,⟨⟨(R u7 Z315 7),Z1788,(R (R (R u57 Z2929 57) u58 58) u185 185),(R Z4160 u126 126)⟩,⟨(R (R (R u14 Z675 14) u30 30) u142 142),(R (R Z2143 u58 58) u170 170),Z3388,(R (R (R u14 Z675 14) u30 30) u142 142)⟩,⟨Z982,Z2408,Z3940,Z982⟩,⟨(R (R Z1469 u30 30) u157 157),Z2692,(R Z4063 u126 126),(R (R Z1469 u30 30) u157 157)⟩⟩,⟨⟨(R u71 Z368 71),(R u37 Z1873 37),(R u57 Z3117 57),(R u71 Z368 71)⟩,⟨Z754,(R u60 Z2229 60),Z3645,Z754⟩,⟨(R u7 Z1135 7),Z2484,Z3983,(R u7 Z1135 7)⟩,⟨Z1560,Z2770,Z4083,Z1560⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z1627 u28 28) u30 30) u160 160),Z2855,(R Z4114 u106 106)⟩,⟨Z515,(R u37 (R u7 Z1971 7) 37),(R (R Z3259 u123 123) u125 125),Z515⟩,⟨(R Z810 u78 78),(R Z2299 u173 173),Z3866,(R Z810 u78 78)⟩,⟨Z1213,(R Z2615 u179 179),(R Z4010 u22 22),Z1213⟩⟩,⟨⟨Z155,Z1712,Z2910,(R (R Z4138 u106 106) u126 126)⟩,⟨(R (R Z593 u74 74) u92 92),Z2054,Z3321,(R (R Z593 u74 74) u92 92)⟩,⟨Z935,(R u14 Z2348 14),Z3919,Z935⟩,⟨(R (R Z1364 u28 28) u155 155),(R u60 Z2655 60),(R Z4048 u126 126),(R (R Z1364 u28 28) u155 155)⟩⟩,⟨⟨(R u71 Z320 71),Z1814,(R u60 (R u57 Z3003 57) 60),(R u71 Z320 71)⟩,⟨(R u7 Z714 7),(R Z2193 u171 171),Z3427,(R u7 Z714 7)⟩,⟨(R (R Z996 u28 28) u148 148),Z2415,Z3945,(R (R Z996 u28 28) u148 148)⟩,⟨(R Z1473 u157 157),(R u37 Z2710 37),Z4067,(R Z1473 u157 157)⟩⟩,⟨⟨(R u1 Z398 1),(R u101 Z1889 101),Z3166,(R u1 Z398 1)⟩,⟨Z764,(R u60 Z2235 60),Z3665,Z764⟩,⟨(R u7 Z1145 7),(R u57 Z2490 57),(R Z3990 u106 106),(R u7 Z1145 7)⟩,⟨Z1569,Z2795,Z4088,Z1569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1590,Z2813,Z4101⟩,⟨(R u14 Z451 14),(R u37 Z1907 37),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),(R u14 Z451 14)⟩,⟨(R u14 Z774 14),(R u60 Z2240 60),Z3691,(R u14 Z774 14)⟩,⟨(R u71 Z1174 71),(R u57 Z2506 57),Z3998,(R u71 Z1174 71)⟩⟩,⟨⟨(R u65 Z68 65),(R u94 Z1634 94),(R (R Z2881 u64 64) u184 184),Z4124⟩,⟨Z529,(R u101 (R u71 Z1999 71) 101),Z3299,Z529⟩,⟨(R u1 Z828 1),Z2332,(R Z3901 u22 22),(R u1 Z828 1)⟩,⟨Z1224,(R (R Z2642 u113 113) u123 123),(R Z4016 u22 22),Z1224⟩⟩,⟨⟨Z185,Z1734,(R u57 Z2922 57),Z4146⟩,⟨(R u14 Z605 14),(R u57 Z2070 57),Z3353,(R u14 Z605 14)⟩,⟨Z950,Z2382,Z3926,Z950⟩,⟨(R (R (R Z1389 u89 89) u92 92) u123 123),(R u60 Z2662 60),Z4055,(R (R (R Z1389 u89 89) u92 92) u123 123)⟩⟩,⟨⟨Z334,(R Z1842 u164 164),(R u57 Z3014 57),Z334⟩,⟨(R u71 Z733 71),(R Z2221 u123 123),Z3519,(R u71 Z733 71)⟩,⟨(R Z1021 u92 92),(R (R Z2456 u64 64) u176 176),(R Z3951 u106 106),(R Z1021 u92 92)⟩,⟨Z1553,Z2753,Z4072,Z1553⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1595,Z2829,Z4106⟩,⟨Z493,(R u37 Z1913 37),Z3231,Z493⟩,⟨Z778,Z2258,Z3810,Z778⟩,⟨Z1191,Z2553,(R Z4003 u22 22),Z1191⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R Z1657 u92 92),Z2888,Z4130⟩,⟨(R (R Z569 u28 28) u140 140),Z2025,(R (R Z3312 u124 124) u126 126),(R (R Z569 u28 28) u140 140)⟩,⟨(R (R Z885 u22 22) u26 26),(R u14 Z2339 14),Z3908,(R (R Z885 u22 22) u26 26)⟩,⟨(R u57 Z1250 57),Z2647,Z4037,(R u57 Z1250 57)⟩⟩,⟨⟨(R (R Z270 u5 5) u22 22),(R (R Z1763 u106 106) u114 114),(R u57 Z2926 57),Z4152⟩,⟨(R u14 Z659 14),(R (R Z2140 u58 58) u170 170),Z3384,(R u14 Z659 14)⟩,⟨Z968,Z2394,(R Z3936 u126 126),Z968⟩,⟨(R (R Z1393 u89 89) u123 123),Z2679,(R Z4059 u114 114),(R (R Z1393 u89 89) u123 123)⟩⟩,⟨⟨(R u7 Z342 7),Z1867,(R u57 Z3111 57),(R u7 Z342 7)⟩,⟨(R u71 Z748 71),Z2225,Z3613,(R u71 Z748 71)⟩,⟨(R Z1125 u82 82),Z2462,(R Z3958 u126 126),(R Z1125 u82 82)⟩,⟨Z1557,Z2764,Z4078,Z1557⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1602,Z2839,Z4110⟩,⟨Z503,(R u101 Z1939 101),(R (R Z3235 u64 64) u191 191),Z503⟩,⟨Z802,(R u37 Z2278 37),Z3823,Z802⟩,⟨(R Z1205 u22 22),(R (R Z2565 u58 58) u178 178),(R Z4007 u22 22),(R Z1205 u22 22)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u37 (R u1 Z1678 1) 37),Z2906,(R (R Z4134 u106 106) u114 114)⟩,⟨Z577,Z2034,Z3317,Z577⟩,⟨Z921,(R u14 Z2345 14),Z3915,Z921⟩,⟨Z1341,Z2651,(R Z4041 u106 106),Z1341⟩⟩,⟨⟨(R u7 Z316 7),Z1791,(R u60 (R u57 Z3000 57) 60),(R Z4163 u126 126)⟩,⟨(R (R (R u14 Z678 14) u30 30) u142 142),Z2170,Z3390,(R (R (R u14 Z678 14) u30 30) u142 142)⟩,⟨(R (R Z992 u28 28) u148 148),Z2409,(R Z3941 u22 22),(R (R Z992 u28 28) u148 148)⟩,⟨(R (R Z1470 u30 30) u157 157),(R (R Z2694 u114 114) u124 124),Z4064,(R (R Z1470 u30 30) u157 157)⟩⟩,⟨⟨(R u71 Z369 71),(R u37 Z1879 37),(R u57 Z3118 57),(R u71 Z369 71)⟩,⟨Z758,Z2230,Z3651,Z758⟩,⟨(R u7 Z1137 7),Z2485,Z3984,(R u7 Z1137 7)⟩,⟨Z1562,(R Z2776 u22 22),(R Z4085 u106 106),Z1562⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2859,(R Z4115 u106 106)⟩,⟨Z519,(R u37 (R u7 Z1973 7) 37),(R (R Z3260 u123 123) u125 125),Z519⟩,⟨(R u1 Z814 1),(R u101 Z2304 101),Z3868,(R u1 Z814 1)⟩,⟨Z1215,(R Z2616 u179 179),(R (R Z4011 u22 22) u114 114),Z1215⟩⟩,⟨⟨Z158,Z1723,Z2911,(R Z4139 u106 106)⟩,⟨(R (R Z595 u74 74) u92 92),Z2055,Z3322,(R (R Z595 u74 74) u92 92)⟩,⟨Z938,(R u14 Z2349 14),(R Z3921 u106 106),Z938⟩,⟨(R (R Z1365 u28 28) u155 155),(R u60 Z2656 60),Z4049,(R (R Z1365 u28 28) u155 155)⟩⟩,⟨⟨(R u71 Z327 71),Z1817,(R u57 Z3010 57),(R u71 Z327 71)⟩,⟨(R u7 Z719 7),(R Z2194 u171 171),Z3446,(R u7 Z719 7)⟩,⟨Z1006,Z2418,Z3946,Z1006⟩,⟨(R u94 (R u90 Z1527 90) 94),(R u37 Z2712 37),Z4068,(R u94 (R u90 Z1527 90) 94)⟩⟩,⟨⟨(R (R (R Z436 u74 74) u89 89) u105 105),(R u101 Z1891 101),(R (R (R Z3179 u58 58) u64 64) u190 190),(R (R (R Z436 u74 74) u89 89) u105 105)⟩,⟨Z768,Z2236,Z3666,Z768⟩,⟨(R u7 Z1148 7),(R u57 Z2493 57),Z3991,(R u7 Z1148 7)⟩,⟨Z1579,Z2806,Z4090,Z1579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1591,Z2815,Z4102⟩,⟨(R u14 Z453 14),(R u37 Z1908 37),Z3211,(R u14 Z453 14)⟩,⟨Z775,(R u60 Z2242 60),Z3752,Z775⟩,⟨(R u71 Z1175 71),Z2547,(R Z4000 u22 22),(R u71 Z1175 71)⟩⟩,⟨⟨Z88,(R u94 Z1636 94),(R (R Z2884 u64 64) u184 184),Z4125⟩,⟨Z535,(R u101 (R u71 Z2000 71) 101),Z3300,Z535⟩,⟨(R Z833 u145 145),(R u14 Z2333 14),(R Z3902 u22 22),(R Z833 u145 145)⟩,⟨Z1225,(R Z2643 u113 113),Z4034,Z1225⟩⟩,⟨⟨Z186,Z1735,(R u57 Z2923 57),(R Z4147 u114 114)⟩,⟨(R u14 Z609 14),(R u57 Z2074 57),Z3372,(R u14 Z609 14)⟩,⟨Z952,Z2383,(R Z3927 u114 114),Z952⟩,⟨(R (R (R Z1390 u89 89) u92 92) u123 123),Z2663,(R Z4056 u106 106),(R (R (R Z1390 u89 89) u92 92) u123 123)⟩⟩,⟨⟨(R u7 Z339 7),(R Z1844 u164 164),(R u57 Z3015 57),(R u7 Z339 7)⟩,⟨(R u71 Z736 71),(R (R Z2222 u105 105) u123 123),Z3524,(R u71 Z736 71)⟩,⟨(R (R Z1022 u82 82) u92 92),(R (R Z2458 u64 64) u176 176),Z3952,(R (R Z1022 u82 82) u92 92)⟩,⟨Z1554,Z2754,(R Z4073 u114 114),Z1554⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1597,Z2830,Z4107⟩,⟨Z496,(R u101 Z1936 101),(R (R Z3232 u64 64) u191 191),Z496⟩,⟨Z790,Z2267,Z3816,Z790⟩,⟨Z1199,Z2560,(R Z4004 u22 22),Z1199⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u37 (R u1 Z1666 1) 37),Z2889,Z4131⟩,⟨(R (R Z570 u28 28) u140 140),Z2028,(R (R Z3313 u124 124) u126 126),(R (R Z570 u28 28) u140 140)⟩,⟨(R Z887 u22 22),Z2341,Z3909,(R Z887 u22 22)⟩,⟨(R u57 Z1251 57),Z2648,Z4038,(R u57 Z1251 57)⟩⟩,⟨⟨Z285,Z1765,(R u57 Z2927 57),(R (R Z4156 u114 114) u126 126)⟩,⟨(R u14 Z665 14),(R (R Z2141 u58 58) u170 170),Z3385,(R u14 Z665 14)⟩,⟨Z970,Z2404,Z3937,Z970⟩,⟨Z1447,Z2680,Z4060,Z1447⟩⟩,⟨⟨(R u7 Z344 7),Z1869,(R u57 Z3112 57),(R u7 Z344 7)⟩,⟨(R u71 Z749 71),(R u60 Z2226 60),Z3632,(R u71 Z749 71)⟩,⟨Z1129,Z2482,(R Z3980 u22 22),Z1129⟩,⟨Z1558,Z2765,Z4080,Z1558⟩⟩⟩,⟨⟨⟨Z35,Z1603,Z2841,(R Z4112 u126 126)⟩,⟨Z509,Z1958,(R (R Z3236 u64 64) u191 191),Z509⟩,⟨Z803,(R u37 Z2285 37),Z3824,Z803⟩,⟨Z1209,(R (R Z2567 u58 58) u178 178),(R (R Z4008 u22 22) u106 106),Z1209⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u101 (R u65 Z1692 65) 101),Z2907,(R Z4135 u106 106)⟩,⟨Z579,Z2035,Z3318,Z579⟩,⟨Z922,Z2346,Z3916,Z922⟩,⟨(R (R Z1362 u28 28) u155 155),(R u60 Z2652 60),Z4042,(R (R Z1362 u28 28) u155 155)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1799,(R u60 (R u57 Z3001 57) 60),Z4164⟩,⟨(R u7 Z707 7),Z2188,Z3424,(R u7 Z707 7)⟩,⟨(R (R Z994 u28 28) u148 148),Z2411,Z3943,(R (R Z994 u28 28) u148 148)⟩,⟨(R (R Z1471 u30 30) u157 157),(R u37 Z2703 37),Z4065,(R (R Z1471 u30 30) u157 157)⟩⟩,⟨⟨Z386,(R u37 Z1880 37),(R u57 Z3123 57),Z386⟩,⟨(R u14 Z759 14),(R u60 Z2231 60),Z3661,(R u14 Z759 14)⟩,⟨(R u7 Z1139 7),Z2486,Z3985,(R u7 Z1139 7)⟩,⟨Z1563,(R Z2777 u22 22),(R Z4086 u106 106),Z1563⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2862,Z4116⟩,⟨Z522,(R u37 (R u7 Z1974 7) 37),(R Z3262 u123 123),Z522⟩,⟨(R u1 Z817 1),(R u101 Z2311 101),Z3895,(R u1 Z817 1)⟩,⟨Z1220,(R Z2618 u179 179),(R Z4012 u22 22),Z1220⟩⟩,⟨⟨Z161,Z1726,(R u57 Z2919 57),(R Z4141 u114 114)⟩,⟨(R (R Z596 u74 74) u92 92),Z2056,Z3324,(R (R Z596 u74 74) u92 92)⟩,⟨Z940,(R (R (R Z2378 u78 78) u106 106) u126 126),(R Z3922 u106 106),Z940⟩,⟨(R (R Z1366 u28 28) u155 155),(R u60 Z2658 60),Z4050,(R (R Z1366 u28 28) u155 155)⟩⟩,⟨⟨(R u71 Z328 71),Z1818,(R u57 Z3011 57),(R u71 Z328 71)⟩,⟨(R u7 Z722 7),(R Z2195 u171 171),Z3488,(R u7 Z722 7)⟩,⟨(R (R Z1017 u82 82) u92 92),Z2427,Z3947,(R (R Z1017 u82 82) u92 92)⟩,⟨(R u94 (R u90 Z1531 90) 94),(R u37 Z2716 37),Z4069,(R u94 (R u90 Z1531 90) 94)⟩⟩,⟨⟨(R u14 Z441 14),(R u101 Z1895 101),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),(R u14 Z441 14)⟩,⟨(R u14 Z770 14),(R u60 Z2237 60),Z3668,(R u14 Z770 14)⟩,⟨(R u71 Z1163 71),(R u57 Z2497 57),(R Z3993 u114 114),(R u71 Z1163 71)⟩,⟨Z1584,Z2807,(R Z4091 u114 114),Z1584⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2247888 ok2247888)
